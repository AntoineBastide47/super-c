// LIR optimizer tests for scalar algebraic, bitwise, and GVN rewrites.
import tests::codegen::lir_opt_test::helpers as *;
import lir::ir as *;
import lir::print as lprint;
import lir::parse as lparse;
import lir::eval as leval;
import lir::opt as lopt;
import lir::run as lrun;
import lir::inline as il;
import lir::loops as lu;
import tests::harness as h;
import tests::cli_harness as cli;

// An `Option` built on each side of a join and taken apart after it (`o.map(f).unwrap_or(0)`): each jump into
// the join returns what the join would along it, its tag and payload folded (`Opt::ret_folded`), and the
// two returns are one select (`ret_diamond`).
@test
fn an_option_built_and_taken_apart_across_a_join_folds() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (i64) -> i32
b0(v0: i64):
  v1 = iconst.i32 0
  v2 = iconst.i64 32
  v3 = trunc.i8 v0
  v4 = zext.i32 v3
  v5 = icmp.eq v4, v1
  br v5, b2, b1
b1:
  v6 = iconst.i64 1
  jmp b3(v6)
b2:
  v7 = lshr.i64 v0, v2
  v8 = trunc.i32 v7
  v9 = iconst.i32 1
  v10 = add.i32 v8, v9
  v11 = zext.i64 v10
  v12 = shl.i64 v11, v2
  jmp b3(v12)
b3(v13: i64):
  v14 = trunc.i8 v13
  v15 = zext.i32 v14
  v16 = lshr.i64 v13, v2
  v17 = trunc.i32 v16
  v18 = icmp.eq v15, v1
  v19 = select.i32 v18, v17, v1
  ret v19
)",
    );
    let t = text_of(&a, "f");
    assert(t.contains("select.i32") && !t.contains("b1") && !t.contains("shl"), t.as_str());
    let some: []u64 = [41u64 << 32];
    same_result(&b, &a, "f", some, 42);
    let none: []u64 = [41u64 << 32 | 1];
    same_result(&b, &a, "f", none, 0);
}

// A difference and the unsigned comparison of its operands right after it (`x < y`, or `y <= x` its
// negation) test its borrow (`borrow_of`): the difference becomes `subo` and the comparison its flag, as a
// sum's carry test makes the sum `addo` (`flag_of`), which the backends' carry chains read
// (`lv::FOLD_ADC`).
@test
fn a_comparison_of_a_differences_operands_is_its_borrow() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @lt fn global
sym @ge fn global
fn @lt
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = sub.i64 v0, v1
  v3 = icmp.ult v0, v1
  v4 = zext.i64 v3
  v5 = add.i64 v2, v4
  ret v5
fn @ge
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = sub.i64 v0, v1
  v3 = icmp.ule v1, v0
  v4 = zext.i64 v3
  v5 = add.i64 v2, v4
  ret v5
)",
    );
    for name in ["lt", "ge"] {
        let t = text_of(&a, name);
        assert(t.contains("subo.u.i64") && !t.contains("icmp.ult") && !t.contains("icmp.ule"), t.as_str());
    }
    let xy: []u64 = [5, 7];
    let yx: []u64 = [7, 5];
    same_result(&b, &a, "lt", xy, u64::MAX);
    same_result(&b, &a, "lt", yx, 2);
    same_result(&b, &a, "ge", xy, 0xFFFFFFFFFFFFFFFE);
    same_result(&b, &a, "ge", yx, 3);
}

// std's 128-bit shifts compute in the words with no call (`IntBits`' 128-bit paths), and `i128`'s `/` and
// `%` divide once each, `udiv` alone or `urem` alone (`Int::divmod` inlines into them); an `i128`
// parameter's layout is one i128 leaf, which the calling conventions pass as C's `__int128`
// (`abi::int128`).
@test
fn std_128_bit_shifts_and_divisions_reach_native_operations() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(@export("shl128")
fn shl128(a: i128, n: usize) i128 {
    return a << n;
}

@export("ashr128")
fn ashr128(a: i128, n: usize) i128 {
    return a >> n;
}

@export("lshr128")
fn lshr128(a: u128, n: usize) u128 {
    return a >> n;
}

@export("quo128")
fn quo128(a: i128, b: i128) i128 {
    return a / b;
}

@export("rem128")
fn rem128(a: i128, b: i128) i128 {
    return a % b;
}

fn main() i32 {
    let x = shl128(3, 70) + ashr128(-5, 1) + lshr128(9, 2) as i128 + quo128(9, 2) + rem128(-9, 2);
    return (x == (3i128 << 70) - 3 + 2 + 4 - 1) as i32 - 1;
}
)",
    );
    let r = cli::superc_env_in(p.dir(), "SC_LIR_PRINT", "128", "build --profile=release main.spc -o bin");
    if !r.ok() {
        r.show();
    }
    assert(r.ok(), "the program builds");
    assert_eq(p.run_bin(), 0);
    let out = r.text();
    for name in ["shl128", "ashr128", "lshr128"] {
        let t = printed(out, name);
        assert(t.len() != 0 && !t.contains("call @"), t);
    }
    assert(printed(out, "shl128").contains("[0 i128]"), "an i128 leaf");
    let q = format("{}{}", printed(out, "quo128"), printed(out, "Int__128__div"));
    assert(q.contains("udiv.i128") && !q.contains("urem.i128") && !q.contains("divmod"), q.as_str());
    let m = format("{}{}", printed(out, "rem128"), printed(out, "Int__128__rem"));
    assert(m.contains("urem.i128") && !m.contains("udiv.i128") && !m.contains("divmod"), m.as_str());
}

// A 128-bit integer splits into its two 64-bit words (`Package.pairs`): sums and differences carry
// between the words, products take the high half of the low words' product, shifts move bits within and
// across the words (amounts 0, 1, 63, 64, 65, 100 and 127), orders of both signs compare the high words
// first, and selects, a store, a load and a block parameter take the words; a call's argument and result
// stay whole. Each result is the one of the body before.
@test
fn an_i128_splits_into_its_words() {
    let (b, a) = optimized_split(
        M"(lir ptr 8
sym @wide fn global noinline
sym @mix fn global
fn @wide
  sig (i128) -> i128
b0(v0: i128):
  v1 = wconst.i128 0x9e3779b97f4a7c15, 0x123456789abcdef
  v2 = mul.i128 v0, v1
  ret v2
fn @mix
  sig (i64, i64, i64) -> i64
  slot s0 size 16 align 4
b0(v0: i64, v1: i64, v2: i64):
  v3 = sext.i128 v0
  v4 = zext.i128 v1
  v5 = add.i128 v3, v4
  v6 = sub.i128 v3, v4
  v7 = mul.i128 v5, v6
  v8 = iconst.i64 127
  v9 = and.i64 v2, v8
  v10 = zext.i128 v9
  v11 = shl.i128 v7, v10
  v12 = lshr.i128 v7, v10
  v13 = ashr.i128 v7, v10
  v14 = icmp.slt v11, v13
  v15 = icmp.ult v12, v5
  v16 = icmp.eq v6, v7
  v17 = select.i128 v14, v11, v12
  v18 = select.i128 v15, v17, v13
  v19 = neg.i128 v18
  v20 = not.i128 v19
  v21 = xor.i128 v20, v5
  v22 = slotaddr s0
  store v21, v22 align 4
  v23 = load.i128 v22 align 4
  v24 = call.i128 @wide(v23) : (i128) -> i128
  v25 = trunc.i64 v24
  v26 = wconst.i128 0x40, 0x0
  v27 = lshr.i128 v24, v26
  v28 = trunc.i64 v27
  v29 = xor.i64 v25, v28
  v30 = zext.i64 v16
  v31 = add.i64 v29, v30
  v32 = icmp.sge v21, v5
  v33 = zext.i64 v32
  v34 = add.i64 v31, v33
  jmp b1(v24, v34)
b1(v35: i128, v36: i64):
  v37 = trunc.i32 v35
  v38 = zext.i64 v37
  v39 = add.i64 v36, v38
  ret v39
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
        true,
        false,
    );
    let t = text_of(&a, "mix");
    // Only the call's argument joins the words again (`hi << 64 | lo`).
    assert(
        t.as_str().find("mul.i128") < 0 && t.as_str().find("ashr.i128") < 0 && t.as_str().find("load.i128") < 0,
        t.as_str(),
    );
    assert(t.as_str().find("mulhu.i64") >= 0 && t.as_str().find("call.i128 @wide") >= 0, t.as_str());
    // (a, b, the shift amount) per run.
    let args: []u64 = [
        5,
        9,
        3,
        0xFFFFFFFFFFFFFFF9,
        0xFFFFFFFFFFFFFFFF,
        64,
        0x8000000000000000,
        1,
        127,
        123456789,
        987654321,
        0,
        0xFFFFFFFFFFFFFFFF,
        0xFFFFFFFFFFFFFFFF,
        65,
        0x7FFFFFFFFFFFFFFF,
        0x8000000000000000,
        100,
        0,
        0,
        63,
        0x0123456789ABCDEF,
        0xFEDCBA9876543210,
        1,
    ];
    for k in 0..args.len() / 3 {
        let x = args[3 * k..3 * k + 3];
        let mut e = leval::Eval::new(&b);
        let o = e.run(b.find_symbol("mix"), x);
        let mut e2 = leval::Eval::new(&a);
        let o2 = e2.run(a.find_symbol("mix"), x);
        assert_eq(o.kind, leval::EV_OK);
        assert_eq(o2.kind, leval::EV_OK);
        assert_eq(o2.value, o.value);
    }
}

// A truncated sum, difference, product or bitwise operation of extended values is that operation in the
// narrow type; a quotient is not, nor an operand extended from another type, nor a sum another
// instruction reads too (`sat`: the truncation is free, a narrow sum another instruction).
@test
fn a_truncated_operation_of_extensions_narrows() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f fn global
sym @sat fn global
fn @sat
  sig (i8, i8) -> i8
b0(v0: i8, v1: i8):
  v2 = iconst.i32 255
  v3 = iconst.i8 -1
  v4 = zext.i32 v0
  v5 = zext.i32 v1
  v6 = add.i32 v4, v5
  v7 = icmp.ugt v6, v2
  v8 = trunc.i8 v6
  v9 = select.i8 v7, v3, v8
  ret v9
fn @f
  sig (i32, i32, i16) -> i32
b0(v0: i32, v1: i32, v2: i16):
  v3 = zext.i64 v0
  v4 = sext.i64 v1
  v5 = mul.i64 v3, v4
  v6 = trunc.i32 v5
  v7 = udiv.i64 v3, v4
  v8 = trunc.i32 v7
  v9 = zext.i64 v2
  v10 = sub.i64 v3, v9
  v11 = trunc.i32 v10
  v12 = xor.i32 v6, v8
  v13 = add.i32 v12, v11
  ret v13
)",
    );
    let t = text_of(&a, "f");
    assert(t.as_str().find("mul.i32 v0, v1") >= 0 && t.as_str().find("mul.i64") < 0, t.as_str());
    assert(t.as_str().find("udiv.i64") >= 0 && t.as_str().find("sub.i64") >= 0, t.as_str());
    let args: []u64 = [0xFFFFFFF7, 0x80000003, 0xFFFE];
    let mut e = leval::Eval::new(&b);
    let o = e.run(b.find_symbol("f"), args);
    same_result(&b, &a, "f", args, o.value);
    let s = text_of(&a, "sat");
    assert(count_of(&s, "add.") == 1 && s.contains("trunc.i8"), s.as_str());
    let low: []u64 = [100, 55];
    same_result(&b, &a, "sat", low, 155);
    let high: []u64 = [200, 56];
    same_result(&b, &a, "sat", high, 255);
}

// A choice between a flag and another flag on the first is their `and` or `or` (`&&`, `||` of flags), and
// two comparisons of one value with constants are one unsigned comparison of its distance to the lower
// bound: inside the range for an `and` (`lower`, a signed `sin`), outside for an `or` (`out`); an empty
// intersection is a constant (`none`).
@test
fn flag_choices_and_range_checks_fold() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @lower fn global
sym @sin fn global
sym @out fn global
sym @none fn global
sym @both fn global
fn @lower
  sig (i8) -> i8
b0(v0: i8):
  v1 = iconst.i8 97
  v2 = iconst.i8 122
  v3 = icmp.uge v0, v1
  v4 = icmp.ule v0, v2
  v5 = select.i8 v3, v4, v3
  ret v5
fn @sin
  sig (i32) -> i8
b0(v0: i32):
  v1 = iconst.i32 -5
  v2 = iconst.i32 7
  v3 = icmp.sgt v0, v1
  v4 = icmp.slt v0, v2
  v5 = and.i8 v3, v4
  ret v5
fn @out
  sig (i32) -> i8
b0(v0: i32):
  v1 = iconst.i32 10
  v2 = iconst.i32 20
  v3 = icmp.ult v0, v1
  v4 = icmp.ugt v0, v2
  v5 = or.i8 v3, v4
  ret v5
fn @none
  sig (i32) -> i8
b0(v0: i32):
  v1 = iconst.i32 10
  v2 = iconst.i32 5
  v3 = icmp.ugt v0, v1
  v4 = icmp.ult v0, v2
  v5 = and.i8 v3, v4
  ret v5
fn @both
  sig (i32, i32) -> i8
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = icmp.eq v0, v2
  v4 = icmp.eq v1, v2
  v5 = select.i8 v3, v3, v4
  ret v5
)",
    );
    let l = text_of(&a, "lower");
    assert(l.contains("sub.i8") && l.contains("icmp.ule") && !l.contains("select"), l.as_str());
    let s = text_of(&a, "sin");
    assert(s.contains("sub.i32") && s.contains("icmp.ule") && !s.contains("and."), s.as_str());
    let o = text_of(&a, "out");
    assert(o.contains("icmp.ugt") && !o.contains("or."), o.as_str());
    let n = text_of(&a, "none");
    assert(!n.contains("icmp"), n.as_str());
    let x = text_of(&a, "both");
    assert(x.contains("or.i8") && !x.contains("select"), x.as_str());
    let cs: []u64 = [0, 96, 97, 100, 122, 123, 255];
    let lw: []u64 = [0, 0, 1, 1, 1, 0, 0];
    for k in 0..cs.len() {
        let v: []u64 = [cs[k]];
        same_result(&b, &a, "lower", v, lw[k]);
    }
    let xs: []u64 = [0xFFFFFFFB, 0xFFFFFFFC, 0, 6, 7, 9, 10, 15, 20, 21, 0x80000000];
    let si: []u64 = [0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0];
    let ou: []u64 = [1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1];
    for k in 0..xs.len() {
        let v: []u64 = [xs[k]];
        same_result(&b, &a, "sin", v, si[k]);
        same_result(&b, &a, "out", v, ou[k]);
        same_result(&b, &a, "none", v, 0);
    }
    let p: []u64 = [3, 0];
    same_result(&b, &a, "both", p, 1);
    let q: []u64 = [3, 4];
    same_result(&b, &a, "both", q, 0);
}

// A remainder by the divisor of a dominating quotient is a product and a difference (`dm`); a signed
// remainder by 2^s compared with a constant is a mask of the low bits and the sign (`odd`, `neg`), or a
// constant when no remainder equals it (`never`); a bit count of a zero extension counts at the narrow
// type, and the truncations of its sums back to that type drop their extensions (`clz`, `ctz`); a
// population count of an extension another instruction reads stays wide, as the narrow one would extend
// its operand a second time (`pop2`), one of an extension it alone reads counts narrow (`pop`).
@test
fn quotient_remainders_and_narrow_counts_simplify() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @dm fn global
sym @odd fn global
sym @neg fn global
sym @never fn global
sym @clz fn global
sym @ctz fn global
sym @pop fn global
sym @pop2 fn global
fn @dm
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = icmp.eq v1, v2
  br v3, b1, b2
b1: cold
  ret v2
b2:
  v4 = udiv.i32 v0, v1
  v5 = urem.i32 v0, v1
  v6 = add.i32 v4, v5
  ret v6
fn @odd
  sig (i32) -> i8
b0(v0: i32):
  v1 = iconst.i32 2
  v2 = srem.i32 v0, v1
  v3 = iconst.i32 1
  v4 = icmp.eq v2, v3
  ret v4
fn @neg
  sig (i64) -> i8
b0(v0: i64):
  v1 = iconst.i64 8
  v2 = srem.i64 v0, v1
  v3 = iconst.i64 -5
  v4 = icmp.ne v2, v3
  ret v4
fn @never
  sig (i32) -> i8
b0(v0: i32):
  v1 = iconst.i32 4
  v2 = srem.i32 v0, v1
  v3 = iconst.i32 4
  v4 = icmp.eq v2, v3
  ret v4
fn @clz
  sig (i32) -> i32
b0(v0: i32):
  v1 = zext.i64 v0
  v2 = clz.i64 v1
  v3 = trunc.i32 v2
  v4 = zext.i64 v3
  v5 = iconst.i64 32
  v6 = sub.i64 v4, v5
  v7 = trunc.i32 v6
  ret v7
fn @ctz
  sig (i16) -> i32
b0(v0: i16):
  v1 = zext.i64 v0
  v2 = iconst.i64 65536
  v3 = or.i64 v1, v2
  v4 = ctz.i64 v3
  v5 = trunc.i32 v4
  ret v5
fn @pop
  sig (i16) -> i64
b0(v0: i16):
  v1 = zext.i64 v0
  v2 = popcnt.i64 v1
  ret v2
fn @pop2
  sig (i16) -> i64
b0(v0: i16):
  v1 = zext.i64 v0
  v2 = popcnt.i64 v1
  v3 = iconst.i64 8
  v4 = shl.i64 v1, v3
  v5 = add.i64 v2, v4
  ret v5
)",
    );
    let d = text_of(&a, "dm");
    assert(d.contains("udiv") && !d.contains("urem"), d.as_str());
    let names: []str = ["odd", "neg"];
    for k in 0..names.len() {
        let s = text_of(&a, names[k]);
        assert(!s.contains("srem") && !s.contains("ashr") && !s.contains("lshr"), s.as_str());
    }
    let n = text_of(&a, "never");
    assert(!n.contains("srem") && !n.contains("icmp"), n.as_str());
    let c = text_of(&a, "clz");
    assert(c.contains("clz.i32") && !c.contains("i64"), c.as_str());
    let z = text_of(&a, "ctz");
    assert(z.contains("ctz.i16") && !z.contains("i64"), z.as_str());
    let pc = text_of(&a, "pop");
    assert(pc.contains("popcnt.i16"), pc.as_str());
    let pw = text_of(&a, "pop2");
    assert(pw.contains("popcnt.i64") && !pw.contains("popcnt.i16"), pw.as_str());
    let x: []u64 = [100, 7];
    same_result(&b, &a, "dm", x, 16);
    let o: []u64 = [0xFFFFFFFF];
    same_result(&b, &a, "odd", o, 0);
    let p: []u64 = [7];
    same_result(&b, &a, "odd", p, 1);
    let q: []u64 = [0xFFFFFFFFFFFFFFFB];
    same_result(&b, &a, "neg", q, 0);
    let r: []u64 = [3];
    same_result(&b, &a, "neg", r, 1);
    let s: []u64 = [0x8000];
    same_result(&b, &a, "clz", s, 16);
    let u: []u64 = [0];
    same_result(&b, &a, "clz", u, 32);
    same_result(&b, &a, "ctz", u, 16);
    let v: []u64 = [0x40];
    same_result(&b, &a, "ctz", v, 6);
    let w: []u64 = [0xF0F1];
    same_result(&b, &a, "pop", w, 9);
    same_result(&b, &a, "pop2", w, 9 + 0xF0F100);
}

// An `or` of whole bytes of one value through shifts and byte masks is the value when each byte keeps its
// place (`keep`) and its byte reversal when each takes the mirrored one (`swap`); bytes loaded one by one
// into a big-endian word are one load reversed (`be`). A permutation of another order stays (`rot`).
@test
fn byte_permutations_are_byte_swaps() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @swap fn global
sym @keep fn global
sym @be fn global
sym @rot fn global
fn @swap
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 24
  v2 = iconst.i32 8
  v3 = iconst.i32 65280
  v4 = iconst.i32 16711680
  v5 = lshr.i32 v0, v1
  v6 = lshr.i32 v0, v2
  v7 = and.i32 v6, v3
  v8 = or.i32 v5, v7
  v9 = shl.i32 v0, v2
  v10 = and.i32 v9, v4
  v11 = or.i32 v8, v10
  v12 = shl.i32 v0, v1
  v13 = or.i32 v11, v12
  ret v13
fn @keep
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 -71777214294589696
  v2 = iconst.i64 71777214294589695
  v3 = and.i64 v0, v1
  v4 = and.i64 v2, v0
  v5 = or.i64 v3, v4
  ret v5
fn @be
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.i8 v0 align 0
  v2 = load.i8 v0+1 align 0
  v3 = load.i8 v0+2 align 0
  v4 = load.i8 v0+3 align 0
  v5 = zext.i32 v1
  v6 = zext.i32 v2
  v7 = zext.i32 v3
  v8 = zext.i32 v4
  v9 = iconst.i32 24
  v10 = iconst.i32 16
  v11 = iconst.i32 8
  v12 = shl.i32 v5, v9
  v13 = shl.i32 v6, v10
  v14 = shl.i32 v7, v11
  v15 = or.i32 v12, v13
  v16 = or.i32 v15, v14
  v17 = or.i32 v16, v8
  ret v17
fn @rot
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 8
  v2 = iconst.i32 24
  v3 = shl.i32 v0, v1
  v4 = lshr.i32 v0, v2
  v5 = or.i32 v3, v4
  ret v5
)",
    );
    let s = text_of(&a, "swap");
    assert(s.contains("bswap.i32 v0") && !s.contains("or."), s.as_str());
    let k = text_of(&a, "keep");
    assert(!k.contains("or.") && k.contains("ret v0"), k.as_str());
    let e = text_of(&a, "be");
    assert(e.contains("load.i32") && e.contains("bswap.i32") && !e.contains("load.i8"), e.as_str());
    let r = text_of(&a, "rot");
    assert(r.contains("or.") && !r.contains("bswap"), r.as_str());
    let x: []u64 = [0x12345678];
    same_result(&b, &a, "swap", x, 0x78563412);
    same_result(&b, &a, "rot", x, 0x34567812);
    let y: []u64 = [0x0123456789ABCDEF];
    same_result(&b, &a, "keep", y, 0x0123456789ABCDEF);
}

// Whether an integer is a power of two, `x != 0 && (x & (x - 1)) == 0` in either order, is one unsigned
// comparison `(x ^ (x - 1)) >u x - 1`, and its negation `x == 0 || (x & (x - 1)) != 0` the opposite one
// (`pow2_test`); where the target counts bits in one instruction (`Package.popcnt`), `popcnt(x) == 1` and
// `!= 1`. Each result is the one of the body before.
@test
fn power_of_two_tests_compare_once() {
    let src = M"(lir ptr 8
sym @is fn global
sym @isnt fn global
fn @is
  sig (i32) -> i8
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 -1
  v3 = icmp.ne v0, v1
  v4 = add.i32 v0, v2
  v5 = and.i32 v0, v4
  v6 = icmp.eq v5, v1
  v7 = and.i8 v6, v3
  ret v7
fn @isnt
  sig (i64) -> i8
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = icmp.eq v0, v1
  v4 = sub.i64 v0, v2
  v5 = and.i64 v4, v0
  v6 = icmp.ne v5, v1
  v7 = or.i8 v3, v6
  ret v7
)";
    let (b, a) = optimized(src);
    let s = text_of(&a, "is");
    assert(s.contains("xor.i32") && s.contains("icmp.ugt") && !s.contains(" and."), s.as_str());
    let n = text_of(&a, "isnt");
    assert(n.contains("xor.i64") && n.contains("icmp.ule") && !n.contains(" or."), n.as_str());
    let xs: [u64; 8] = [0, 1, 2, 3, 64, 96, 0x80000000, 0xFFFFFFFF];
    for k in 0..8 {
        let x: []u64 = [xs[k]];
        let p = xs[k] != 0 && (xs[k] & xs[k] - 1) == 0;
        same_result(&b, &a, "is", x, p as u64);
        same_result(&b, &a, "isnt", x, (!p) as u64);
    }
    let mut err = String::new();
    let mut c = lparse::parse(src, &mut err).unwrap();
    c.cpu.popcnt = true;
    let none = Vector::<bool>::new();
    lrun::optimize(
        &mut c,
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
    verified(&c);
    let cs = text_of(&c, "is");
    let cn = text_of(&c, "isnt");
    assert(cs.contains("popcnt.i32") && cs.contains("icmp.eq") && !cs.contains("xor"), cs.as_str());
    assert(cn.contains("popcnt.i64") && cn.contains("icmp.ne") && !cn.contains("xor"), cn.as_str());
    for k in 0..8 {
        let x: []u64 = [xs[k]];
        let p = xs[k] != 0 && (xs[k] & xs[k] - 1) == 0;
        same_result(&b, &c, "is", x, p as u64);
        same_result(&b, &c, "isnt", x, (!p) as u64);
    }
}

// A chain of additions whose leaves are all at hand regroups into a balanced tree (`reassociate`): the
// pairs of parameters add first, and the sum is the same. A partial sum used twice (`v9`) is a leaf, its own
// chain too short to regroup.
@test
fn a_chain_of_additions_regroups_into_a_tree() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @sum8 fn global noinline
sym @drive fn global
fn @sum8
  sig (i64, i64, i64, i64, i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64, v6: i64, v7: i64):
  v8 = add.i64 v0, v1
  v9 = add.i64 v8, v2
  v10 = add.i64 v9, v3
  v11 = add.i64 v10, v4
  v12 = add.i64 v11, v5
  v13 = add.i64 v12, v6
  v14 = add.i64 v13, v7
  v15 = mul.i64 v14, v9
  ret v15
fn @drive
  sig () -> i64
b0:
  v0 = iconst.i64 1
  v1 = iconst.i64 2
  v2 = iconst.i64 3
  v3 = iconst.i64 4
  v4 = iconst.i64 5
  v5 = iconst.i64 6
  v6 = iconst.i64 7
  v7 = iconst.i64 -9
  v8 = call.i64 @sum8(v0, v1, v2, v3, v4, v5, v6, v7) : (i64, i64, i64, i64, i64, i64, i64, i64) -> i64
  ret v8
)",
    );
    let t = text_of(&a, "sum8");
    assert(t.contains("add.i64 v7, v6") && t.contains("add.i64 v5, v4") && t.contains("add.i64 v8, v2"), t.as_str());
    let none: []u64 = [];
    same_result(&b, &a, "drive", none, 114);
}

// An unsigned compare with a constant folds when the largest value of its other side settles it: a shift
// amount masked below 32 is below 32 (its overflow check goes), a bit count of a 32-bit value is at most 32,
// a value shifted right by 28 is below 16 (with the constant on the left too). A compare the bound does not settle
// stays: a bit count against 32 can be equal.
@test
fn compares_the_largest_value_settles_fold() {
    let text = M"(lir ptr 8
sym @shmask fn global
fn @shmask
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 31
  v3 = iconst.i32 32
  v4 = iconst.i32 16
  v5 = iconst.i32 0
  v6 = iconst.i32 28
  v7 = and.i32 v1, v2
  v8 = icmp.uge v7, v3
  br v8, b3, b1
b1:
  v9 = clz.i32 v0
  v10 = icmp.ugt v9, v3
  br v10, b3, b2
b2:
  v11 = lshr.i32 v0, v6
  v12 = icmp.ugt v4, v11
  v13 = icmp.uge v9, v3
  v14 = zext.i32 v13
  v15 = shl.i32 v0, v7
  v16 = add.i32 v15, v14
  br v12, b4(v16), b3
b3:
  ret v5
b4(v17: i32):
  ret v17
)";
    let (b, a) = optimized(text);
    let s = text_of(&a, "shmask");
    assert(!s.contains("icmp.ugt") && s.contains("icmp.uge") && !s.contains("select") && !s.contains("br "), s.as_str());
    same_result(&b, &a, "shmask", [3, 33], 6);
    same_result(&b, &a, "shmask", [0, 2], 1);
}

// A reference is never null (`nonnull`, through `ptrtoint`): a test of `select(c, 0, p)` against null, an
// `Option` of the reference, is the test of `c`, and the `Some` side reads `p` itself. Without the fact
// the select stays.
@test
fn a_null_test_of_a_selected_reference_tests_the_condition() {
    let text = M"(lir ptr 8
sym @last fn global noinline
sym @plain fn global noinline
sym @drive fn global
fn @last
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = iconst.i64 0
  v2 = iconst.i32 0
  v3 = load.i64 v0+8 align 3
  v4 = load.ptr v0 align 3
  v5 = ptradd v4, v3 * 4-4 nonnull
  v6 = ptrtoint.i64 v5
  v7 = icmp.eq v3, v1
  v8 = select.i64 v7, v1, v6
  v9 = icmp.ne v8, v1
  br v9, b1, b2
b1:
  v10 = inttoptr.ptr v8
  v11 = load.i32 v10 align 2
  ret v11
b2:
  ret v2
fn @plain
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = iconst.i64 0
  v2 = iconst.i32 0
  v3 = load.i64 v0+8 align 3
  v4 = load.ptr v0 align 3
  v5 = ptradd v4, v3 * 4-4
  v6 = ptrtoint.i64 v5
  v7 = icmp.eq v3, v1
  v8 = select.i64 v7, v1, v6
  v9 = icmp.ne v8, v1
  br v9, b1, b2
b1:
  v10 = inttoptr.ptr v8
  v11 = load.i32 v10 align 2
  ret v11
b2:
  ret v2
fn @drive
  sig () -> i32
  slot s0 size 16 align 3
  slot s1 size 8 align 2
b0:
  v0 = slotaddr s0
  v1 = slotaddr s1
  v2 = iconst.i32 5
  v3 = iconst.i32 7
  v4 = iconst.i64 2
  v5 = iconst.i64 0
  store v2, v1 align 2
  store v3, v1+4 align 2
  store v1, v0 align 3
  store v4, v0+8 align 3
  v6 = call.i32 @last(v0) : (ptr) -> i32
  v7 = call.i32 @plain(v0) : (ptr) -> i32
  store v5, v0+8 align 3
  v8 = call.i32 @last(v0) : (ptr) -> i32
  v9 = add.i32 v6, v7
  v10 = add.i32 v9, v8
  ret v10
)";
    let (b, a) = optimized(text);
    let l = text_of(&a, "last");
    assert(!l.contains("select"), l.as_str());
    let p = text_of(&a, "plain");
    assert(p.contains("select"), p.as_str());
    // A plain address equal to a reference's takes its place without the fact: its null test stays.
    let (_, a2) = optimized(
        M"(lir ptr 8
sym @twin fn global
fn @twin
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = ptradd v0, v1 * 4 nonnull
  v4 = ptrtoint.i64 v3
  v5 = ptradd v0, v1 * 4
  v6 = ptrtoint.i64 v5
  v7 = icmp.eq v6, v2
  v8 = zext.i64 v7
  v9 = add.i64 v4, v8
  ret v9
)",
    );
    let w = text_of(&a2, "twin");
    assert(w.contains("icmp.eq"), w.as_str());
    let none: []u64 = [];
    same_result(&b, &a, "drive", none, 14);
}

// Arithmetic rewrites: a product, quotient or remainder by a power of two is a shift or a mask; a quotient
// or remainder by another constant is a high product (`mulhu`, with the fix-up of a multiplier wider
// than the type for 7; of 32 bits, the 64-bit product shifted once); a flag picked as 1 or 0 is the flag, as 0 or 1 or negated the opposite
// comparison; an ordering a `cmp` gives, compared with 0, is the comparison; a pointer turned into an
// integer and back is the pointer.
@test
fn constants_turn_arithmetic_into_cheaper_forms() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @p2 fn global
sym @digits fn global
sym @flags fn global
sym @lt fn global
sym @round fn global
fn @p2
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 8
  v2 = mul.i64 v0, v1
  v3 = udiv.i64 v0, v1
  v4 = urem.i64 v0, v1
  v5 = add.i64 v2, v3
  v6 = add.i64 v5, v4
  ret v6
fn @digits
  sig (i64, i32, i8) -> i64
b0(v0: i64, v1: i32, v2: i8):
  v3 = iconst.i64 10
  v4 = iconst.i32 1000
  v5 = iconst.i8 7
  v6 = iconst.i64 7
  v7 = udiv.i64 v0, v3
  v8 = urem.i32 v1, v4
  v9 = urem.i8 v2, v5
  v10 = udiv.i64 v0, v6
  v11 = zext.i64 v8
  v12 = zext.i64 v9
  v13 = add.i64 v7, v11
  v14 = add.i64 v13, v12
  v15 = add.i64 v14, v10
  ret v15
fn @flags
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i8 1
  v3 = iconst.i8 0
  v4 = icmp.ult v0, v1
  v5 = select.i8 v4, v2, v3
  v6 = select.i8 v4, v3, v2
  v7 = xor.i8 v4, v2
  v8 = zext.i64 v5
  v9 = zext.i64 v6
  v10 = zext.i64 v7
  v11 = add.i64 v8, v9
  v12 = add.i64 v11, v10
  ret v12
fn @lt
  sig (i64, i64) -> i8
b0(v0: i64, v1: i64):
  v2 = iconst.i32 -1
  v3 = iconst.i32 1
  v4 = iconst.i32 0
  v5 = icmp.ult v0, v1
  v6 = icmp.ugt v0, v1
  v7 = select.i32 v6, v3, v4
  v8 = select.i32 v5, v2, v7
  v9 = icmp.slt v8, v4
  ret v9
fn @round
  sig (ptr) -> ptr
b0(v0: ptr):
  v1 = ptrtoint.i64 v0
  v2 = inttoptr.ptr v1
  ret v2
)",
    );
    let p = text_of(&a, "p2");
    assert(!p.contains("mul.") && !p.contains("udiv") && !p.contains("urem"), p.as_str());
    let x: []u64 = [100];
    same_result(&b, &a, "p2", x, 816);
    let d = text_of(&a, "digits");
    assert(
        !d.contains("udiv") && !d.contains("urem") && count_of(&d, "mulhu") == 3 && d.contains("iconst.i64 38"),
        d.as_str(),
    );
    let small: []u64 = [12345, 123456, 200];
    same_result(&b, &a, "digits", small, 1234 + 456 + 4 + 1763);
    let top: []u64 = [0xFFFFFFFFFFFFFFFF, 0xFFFFFFFF, 0xFF];
    same_result(&b, &a, "digits", top, 1844674407370955161 + 295 + 3 + 2635249153387078802);
    let f = text_of(&a, "flags");
    assert(!f.contains("select") && !f.contains("xor"), f.as_str());
    let below: []u64 = [1, 2];
    same_result(&b, &a, "flags", below, 1);
    let above: []u64 = [2, 1];
    same_result(&b, &a, "flags", above, 2);
    let o = text_of(&a, "lt");
    assert(!o.contains("select"), o.as_str());
    same_result(&b, &a, "lt", below, 1);
    same_result(&b, &a, "lt", above, 0);
    let equal: []u64 = [2, 2];
    same_result(&b, &a, "lt", equal, 0);
    assert(!text_of(&a, "round").contains("inttoptr"), text_of(&a, "round").as_str());
}

// A quotient or remainder by a constant is a high product (`mulhu`; signed, `mulhs` by the multiplier of
// the divisor's magnitude, plus the dividend where that multiplier is negative) or, signed by a power of
// two, shifts. The magic-number formulas are universally proved in `src/lir/opt.spc` (`magic_holds`,
// `magic_add_holds`, `smagic_holds`), so this samples representative divisors of each lowering path
// across 8, 16, 32 and 64 bits and checks edge dividends. By 0, and signed by -1, it stays a division.
@test
fn quotients_by_constants_give_the_division() {
    let ops: [str; 4] = ["sdiv", "srem", "udiv", "urem"];
    let mut src = String::from_str("lir ptr 8\n");
    let mut body = String::new();
    // Per function: the operation << 8 | the width, and the divisor sign-extended.
    let mut kind = Vector::<u32>::new();
    let mut divs = Vector::<i64>::new();
    for wi in 0..4u32 {
        let w = 8u32 << wi;
        let mut ds = Vector::<i64>::new();
        let base: [i64; 14] = [-1, 1, 2, -2, 3, -3, 4, -4, 6, 7, -7, 10, 100, -100];
        for q in 0..14usize {
            ds.push(unsafe base[q]);
        }
        if w > 8 {
            ds.push(1i64 << (w / 2) as i64);
            ds.push((1i64 << (w - 2) as i64) - 1);
            ds.push((1i64 << (w - 2) as i64) + 1);
            ds.push(641);
            ds.push(-641);
        }
        ds.push(wmin(w));
        ds.push(wmin(w) + 1);
        ds.push(wmax(w));
        ds.push(wmax(w) - 1);
        for op in 0..4u32 {
            for q in 0..ds.len() {
                let d = ds[q];
                if d == 0 || op < 2 && d == -1 {
                    continue;
                }
                let n = kind.len();
                src.push_str(format("sym @d{} fn global\n", n).as_str());
                body.push_str(
                    format(
                        "fn @d{}\n  sig (i{}) -> i{}\nb0(v0: i{}):\n  v1 = iconst.i{} {}\n  v2 = {}.i{} v0, v1\n  ret v2\n",
                        n,
                        w,
                        w,
                        w,
                        w,
                        d,
                        unsafe ops[op as usize],
                        w,
                    ).as_str(),
                );
                kind.push(op << 8 | w);
                divs.push(d);
            }
        }
    }
    // The two that stay divisions.
    src.push_str("sym @zero fn global\nsym @minus fn global\n");
    body.push_str("fn @zero\n  sig (i32) -> i32\nb0(v0: i32):\n  v1 = iconst.i32 0\n  v2 = udiv.i32 v0, v1\n  ret v2\n");
    body.push_str(
        "fn @minus\n  sig (i64) -> i64\nb0(v0: i64):\n  v1 = iconst.i64 -1\n  v2 = sdiv.i64 v0, v1\n  ret v2\n",
    );
    src.push_str(&body);
    let a = optimized_only(&src);
    assert(text_of(&a, "zero").contains("udiv") && text_of(&a, "minus").contains("sdiv"), "0 and -1 stay");
    // Those two alone divide.
    let mut all = String::new();
    lprint::print_package(&a, &mut all);
    let n = count_of(&all, "div.") + count_of(&all, "rem.");
    assert(n == 2, all.as_str());
    let mut e = leval::Eval::new(&a);
    let mut xs = Vector::<i64>::new();
    let mut args: [u64; 1] = [0];
    for f in 0..kind.len() {
        let w = kind[f] & 0xFF;
        let op = kind[f] >> 8;
        let d = divs[f];
        let name = format("d{}", f);
        xs.truncate(0);
        let lo = wmin(w);
        let hi = wmax(w);
        let edges: [i64; 9] = [0, 1, 2, 3, -1, -2, lo, lo + 1, hi];
        for q in 0..9usize {
            xs.push(unsafe edges[q]);
        }
        let ad = if d < 0 && d != lo {
            -d
        } else {
            d
        };
        if ad > 0 {
            let m = hi - hi % ad;
            let near: [i64; 5] = [m - 1, m, -m - 1, -m, -m + 1];
            for q in 0..5usize {
                xs.push(unsafe near[q]);
            }
            if m < hi {
                xs.push(m + 1);
            }
        }
        let mask = if w == 64 {
            ~0u64
        } else {
            (1u64 << w as u64) - 1
        };
        for q in 0..xs.len() {
            let x = xs[q];
            // The evaluator's values are their bits under the width.
            args[0] = x as u64 & mask;
            let o = e.run(a.find_symbol(&name), args);
            assert(o.kind == leval::EV_OK, o.msg.as_str());
            let want = divided(op, x, d, mask);
            if ((o.value ^ want) & mask) != 0 {
                eprint(
                    "{} {} by {} at {} bits: {} for {}\n",
                    unsafe ops[op as usize],
                    x,
                    d,
                    w,
                    o.value & mask,
                    want & mask,
                );
                assert(false, text_of(&a, &name).as_str());
            }
        }
    }
}

// Without a one-instruction high product (`Package.mul_high` off: wasm32, whose engines divide by a
// constant themselves) a scalar quotient or remainder by a constant stays a division, a signed one by a
// power of two too.
@test
fn quotients_by_constants_stay_without_a_high_product() {
    let src = M"(lir ptr 8
sym @q fn global
fn @q
  sig (i32, i64) -> i64
b0(v0: i32, v1: i64):
  v2 = iconst.i32 4
  v3 = sdiv.i32 v0, v2
  v4 = iconst.i64 7
  v5 = urem.i64 v1, v4
  v6 = sext.i64 v3
  v7 = add.i64 v5, v6
  ret v7
)";
    let mut err = String::new();
    let mut p = lparse::parse(src, &mut err).unwrap();
    p.mul_high = false;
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
    lrun::optimize(&mut p, &none, lopt::Config { inline: il::SPEED, loops: bu });
    let tq = text_of(&p, "q");
    assert(tq.contains("sdiv.i32") && tq.contains("urem.i64") && !tq.contains("mulh"), tq.as_str());
    let b = lparse::parse(src, &mut err).unwrap();
    let xs: [i64; 4] = [-9, 13, 1000003, -2147483648];
    for k in 0..4usize {
        let x = unsafe xs[k];
        let args: [u64; 2] = [x as u64 & 0xFFFFFFFF, x as u64];
        let want = (x as u64 % 7).wrapping_add(((x as i32 / 4) as i64) as u64);
        same_result(&b, &p, "q", args, want);
    }
}

// Operation `op` of `quotients_by_constants_give_the_division` (`sdiv`, `srem`, `udiv`, `urem`) of `x` by
// `d`, both sign-extended; unsigned, their bits under `mask`.
const fn divided(op: u32, x: i64, d: i64, mask: u64) u64 {
    if op == 0 {
        return (x / d) as u64;
    }
    if op == 1 {
        return (x % d) as u64;
    }
    let ux = x as u64 & mask;
    let ud = d as u64 & mask;
    return if op == 2 {
        ux / ud
    } else {
        ux % ud
    };
}

// The least value of `w` signed bits.
const fn wmin(w: u32) i64 {
    return i64::MIN >> (64 - w) as i64;
}

// The greatest value of `w` signed bits.
const fn wmax(w: u32) i64 {
    return i64::MAX >> (64 - w) as i64;
}

// A value's bits read as another type and back are the value.
@test
fn a_bitcast_round_trip_is_the_value() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (f64) -> f64
b0(v0: f64):
  v1 = bitcast.i64 v0
  v2 = bitcast.f64 v1
  ret v2
)",
    );
    let t = text_of(&a, "f");
    assert(!t.contains("bitcast"), t.as_str());
    let x: []u64 = [0x4009_21FB_5444_2D18];
    same_result(&b, &a, "f", x, 0x4009_21FB_5444_2D18);
}

// A comparison with its constant first reads with the constant second (unsigned `0 < x` is `x != 0`); a
// shift left and right by one constant (either order) is a mask.
@test
fn compares_put_constants_second_and_shift_pairs_mask() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.ult v2, v0
  v4 = iconst.i64 8
  v5 = shl.i64 v1, v4
  v6 = lshr.i64 v5, v4
  v7 = lshr.i64 v1, v4
  v8 = shl.i64 v7, v4
  v9 = add.i64 v6, v8
  v10 = select.i64 v3, v9, v2
  ret v10
)",
    );
    let t = text_of(&a, "f");
    assert(
        t.contains("icmp.ne v0,") && !t.contains("shl") && !t.contains("lshr") && count_of(&t, "and.i64 v1") == 2,
        t.as_str(),
    );
    let x: []u64 = [1, 0x0102030405060708];
    same_result(&b, &a, "f", x, 73190125542837768);
    let z: []u64 = [0, 0x0102030405060708];
    same_result(&b, &a, "f", z, 0);
}

// A choice between the sides of an equality on them is one side: `x != y ? x : y` is `x`.
@test
fn a_select_of_an_equalitys_sides_is_one_side() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.ne v0, v1
  v3 = select.i64 v2, v0, v1
  v4 = icmp.eq v0, v1
  v5 = select.i64 v4, v0, v1
  v6 = add.i64 v3, v5
  ret v6
)",
    );
    let t = text_of(&a, "f");
    assert(!t.contains("select"), t.as_str());
    let x: []u64 = [5, 7];
    same_result(&b, &a, "f", x, 12);
}

// Folds of comparisons and addresses: an unsigned order against 0 is a constant; a select of 1 or 0 on a
// comparison is the comparison widened; a widened comparison against 0 is the opposite comparison; on
// the edge where `x == y` holds, `y - x` is 0; a constant offset or a constant added to an index joins
// the access's offset; the bytes of a word loaded one by one are one load; two stores of constants side
// by side are one; a call of a forwarder on a failure path is the call it forwards to; a select of a
// constant 0 or 1 or another flag on a flag is one operation on the flags; a narrower load of a stored
// integer is its bytes shifted down.
@test
fn comparisons_addresses_and_neighbouring_accesses_fold() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @sunk data global
sym @order0 fn global
sym @widen fn global
sym @negated fn global
sym @room fn global
sym @field fn global
sym @next fn global
sym @word fn global
sym @zeros fn global
sym @fwd fn global
sym @sink fn global
sym @guard fn global
sym @iszero fn global
sym @flagsel fn global
sym @narrow fn global
fn @order0
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.ult v0, v1
  v3 = icmp.uge v0, v1
  v4 = zext.i64 v2
  v5 = zext.i64 v3
  v6 = add.i64 v4, v5
  ret v6
fn @widen
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = iconst.i64 0
  v4 = icmp.ult v0, v1
  v5 = select.i64 v4, v2, v3
  ret v5
fn @negated
  sig (i64, i64) -> i8
b0(v0: i64, v1: i64):
  v2 = iconst.i32 0
  v3 = icmp.ult v0, v1
  v4 = zext.i32 v3
  v5 = icmp.eq v4, v2
  ret v5
fn @room
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = iconst.i64 7
  v4 = icmp.eq v0, v1
  br v4, b1, b3
b1:
  v5 = sub.i64 v1, v0
  v6 = icmp.uge v5, v2
  br v6, b3, b2
b2:
  ret v3
b3:
  ret v2
fn @field
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = ptradd v0+8
  v2 = load.i64 v1 align 3
  ret v2
fn @next
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 1
  v3 = add.i64 v1, v2
  v4 = ptradd v0, v3 * 8
  v5 = load.i64 v4 align 3
  ret v5
fn @word
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = iconst.i64 8
  v2 = iconst.i64 16
  v3 = iconst.i64 24
  v4 = iconst.i64 32
  v5 = iconst.i64 40
  v6 = iconst.i64 48
  v7 = iconst.i64 56
  v8 = load.i8 v0 align 0
  v9 = load.i8 v0+1 align 0
  v10 = load.i8 v0+2 align 0
  v11 = load.i8 v0+3 align 0
  v12 = load.i8 v0+4 align 0
  v13 = load.i8 v0+5 align 0
  v14 = load.i8 v0+6 align 0
  v15 = load.i8 v0+7 align 0
  v16 = zext.i64 v8
  v17 = zext.i64 v9
  v18 = zext.i64 v10
  v19 = zext.i64 v11
  v20 = zext.i64 v12
  v21 = zext.i64 v13
  v22 = zext.i64 v14
  v23 = zext.i64 v15
  v24 = shl.i64 v17, v1
  v25 = shl.i64 v18, v2
  v26 = shl.i64 v19, v3
  v27 = shl.i64 v20, v4
  v28 = shl.i64 v21, v5
  v29 = shl.i64 v22, v6
  v30 = shl.i64 v23, v7
  v31 = or.i64 v16, v24
  v32 = or.i64 v31, v25
  v33 = or.i64 v32, v26
  v34 = or.i64 v33, v27
  v35 = or.i64 v34, v28
  v36 = or.i64 v35, v29
  v37 = or.i64 v36, v30
  ret v37
fn @zeros
  sig (ptr) -> void
b0(v0: ptr):
  v1 = iconst.i32 0
  v2 = iconst.i32 -1
  store v2, v0 align 2
  store v1, v0+4 align 2
  ret
fn @fwd
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0) -> void
b0(v0: ptr):
  v1 = load.ptr v0 align 3
  v2 = load.i64 v0+8 align 3
  call @sink(v1, v2) : (ptr, i64) -> void
  unreachable
fn @sink
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = symaddr @sunk
  store v1, v2 align 3
  ret
fn @guard
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (i64, ptr) -> i64
  slot s0 size 16 align 3
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 9
  v3 = icmp.ult v0, v2
  br v3, b2, b1
b1: cold
  v4 = slotaddr s0
  store v1, v4 align 3
  store v0, v4+8 align 3
  call @fwd(v4) : (l0) -> void
  unreachable
b2:
  ret v0
fn @iszero
  sig (ptr) -> i8
  ref p0 16
b0(v0: ptr):
  v1 = iconst.i64 0
  v2 = load.i64 v0 align 3
  v3 = icmp.ne v2, v1
  br v3, b2, b1
b1:
  v4 = load.i64 v0+8 align 3
  v5 = icmp.eq v4, v1
  jmp b3(v5)
b2:
  v6 = iconst.i8 0
  jmp b3(v6)
b3(v7: i8):
  ret v7
fn @flagsel
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i8 0
  v4 = iconst.i8 1
  v5 = icmp.ne v0, v2
  v6 = icmp.eq v1, v2
  v7 = select.i8 v5, v3, v6
  v8 = select.i8 v5, v4, v6
  v9 = select.i8 v5, v6, v3
  v10 = select.i8 v5, v6, v4
  v11 = zext.i64 v7
  v12 = zext.i64 v8
  v13 = zext.i64 v9
  v14 = zext.i64 v10
  v15 = iconst.i64 1
  v16 = iconst.i64 2
  v17 = iconst.i64 3
  v18 = shl.i64 v12, v15
  v19 = shl.i64 v13, v16
  v20 = shl.i64 v14, v17
  v21 = or.i64 v11, v18
  v22 = or.i64 v21, v19
  v23 = or.i64 v22, v20
  ret v23
fn @narrow
  sig (i64) -> i64
  slot s0 size 8 align 3
b0(v0: i64):
  v1 = slotaddr s0
  store v0, v1 align 3
  v2 = load.i32 v1+4 align 2 tbaa 3
  v3 = load.i16 v1+1 align 0
  v4 = zext.i64 v2
  v5 = zext.i64 v3
  v6 = add.i64 v4, v5
  ret v6
data @sunk size 8 align 3
)",
    );
    let iz = text_of(&a, "iszero");
    assert(!iz.contains("select") && !iz.contains("br "), iz.as_str());
    let nw = text_of(&a, "narrow");
    assert(!nw.contains("load") && !nw.contains("slot"), nw.as_str());
    let word: []u64 = [0x1122334455667788];
    same_result(&b, &a, "narrow", word, 0x11223344 + 0x6677);
    let fs = text_of(&a, "flagsel");
    assert(!fs.contains("select"), fs.as_str());
    // Bits: `c ? 0 : f`, `c ? 1 : f`, `c ? f : 0`, `c ? f : 1`, with c = v0 != 0 and f = v1 == 0.
    let c0f0: []u64 = [0, 1];
    same_result(&b, &a, "flagsel", c0f0, 8);
    let c0f1: []u64 = [0, 0];
    same_result(&b, &a, "flagsel", c0f1, 1 | 2 | 8);
    let c1f0: []u64 = [5, 1];
    same_result(&b, &a, "flagsel", c1f0, 2);
    let c1f1: []u64 = [5, 0];
    same_result(&b, &a, "flagsel", c1f1, 2 | 4 | 8);
    let o = text_of(&a, "order0");
    assert(!o.contains("icmp"), o.as_str());
    let x: []u64 = [5];
    same_result(&b, &a, "order0", x, 1);
    let w = text_of(&a, "widen");
    assert(!w.contains("select") && w.contains("zext"), w.as_str());
    let lo: []u64 = [1, 2];
    let hi: []u64 = [2, 1];
    same_result(&b, &a, "widen", lo, 1);
    same_result(&b, &a, "widen", hi, 0);
    let n = text_of(&a, "negated");
    assert(!n.contains("zext") && n.contains("icmp.uge"), n.as_str());
    same_result(&b, &a, "negated", lo, 0);
    same_result(&b, &a, "negated", hi, 1);
    let r = text_of(&a, "room");
    assert(!r.contains("sub."), r.as_str());
    same_result(&b, &a, "room", lo, 1);
    let eq: []u64 = [3, 3];
    same_result(&b, &a, "room", eq, 7);
    let f = text_of(&a, "field");
    assert(!f.contains("ptradd") && f.contains("load.i64 v0+8"), f.as_str());
    let nx = text_of(&a, "next");
    assert(!nx.contains("add.") && nx.contains("+8"), nx.as_str());
    let wd = text_of(&a, "word");
    assert(!wd.contains("load.i8") && !wd.contains("or.") && wd.contains("load.i64 v0"), wd.as_str());
    let z = text_of(&a, "zeros");
    assert(z.contains("store") && !z.contains("v0+4"), z.as_str());
    let g = text_of(&a, "guard");
    assert(g.contains("call @sink") && !g.contains("call @fwd"), g.as_str());
    let small: []u64 = [4, 0];
    same_result(&b, &a, "guard", small, 4);
}

// Addresses in bounds of one base (`inbounds`) compare as their offsets: `p + i * 4 <u p + n * 4` is
// `i <s n`, and two constant offsets decide the comparison. Without the flag, or through a step that may
// leave the object (`p + 8` not in bounds, then in bounds of that), the comparison stays.
@test
fn in_bounds_addresses_compare_as_their_offsets() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @cmp fn global
sym @plain fn global
sym @consts fn global
sym @mixed fn global
fn @cmp
  sig (ptr, i64, i64) -> i8
b0(v0: ptr, v1: i64, v2: i64):
  v3 = ptradd v0, v1 * 4 inbounds
  v4 = ptradd v0, v2 * 4 inbounds
  v5 = icmp.ult v3, v4
  ret v5
fn @plain
  sig (ptr, i64, i64) -> i8
b0(v0: ptr, v1: i64, v2: i64):
  v3 = ptradd v0, v1 * 4
  v4 = ptradd v0, v2 * 4
  v5 = icmp.ult v3, v4
  ret v5
fn @consts
  sig (ptr) -> i8
b0(v0: ptr):
  v1 = ptradd v0+8 inbounds
  v2 = ptradd v0+4 inbounds
  v3 = icmp.ugt v1, v2
  ret v3
fn @mixed
  sig (ptr) -> i8
b0(v0: ptr):
  v1 = ptradd v0+8
  v2 = ptradd v1+8 inbounds
  v3 = ptradd v0+4 inbounds
  v4 = icmp.ugt v2, v3
  ret v4
)",
    );
    let tc = text_of(&a, "cmp");
    assert(tc.contains("icmp.slt v1, v2") && !tc.contains("ptradd"), tc.as_str());
    let tp = text_of(&a, "plain");
    assert(tp.contains("icmp.ult") && tp.contains("ptradd"), tp.as_str());
    let tk = text_of(&a, "consts");
    assert(!tk.contains("icmp"), tk.as_str());
    let tm = text_of(&a, "mixed");
    assert(tm.contains("icmp.ugt"), tm.as_str());
    let xs: [u64; 3] = [4096, 3, 9];
    same_result(&b, &a, "cmp", xs, 1);
    same_result(&b, &a, "plain", xs, 1);
    let ys: [u64; 3] = [4096, 9, 3];
    same_result(&b, &a, "cmp", ys, 0);
    let p: [u64; 1] = [4096];
    same_result(&b, &a, "consts", p, 1);
    same_result(&b, &a, "mixed", p, 1);
}

// A sum or difference of a constant and another of a constant is one sum (`(x + 1) + 1` is `x + 2`).
@test
fn chained_constant_sums_combine() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 1
  v2 = iconst.i32 3
  v3 = iconst.i32 5
  v4 = add.i32 v0, v1
  v5 = add.i32 v4, v1
  v6 = sub.i32 v5, v2
  v7 = add.i32 v6, v3
  ret v7
)",
    );
    let t = text_of(&a, "f");
    assert(count_of(&t, "add.") + count_of(&t, "sub.") == 1 && t.contains("iconst.i32 4"), t.as_str());
    let x: []u64 = [10];
    same_result(&b, &a, "f", x, 14);
    let y: []u64 = [0xFFFFFFFE];
    same_result(&b, &a, "f", y, 2);
}

// A reference parameter (`ref`) is never null: its equality with 0 folds. A pointer parameter's stays.
@test
fn a_reference_parameter_is_not_null() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (ptr, ptr) -> i8
  ref p0 4 readonly
b0(v0: ptr, v1: ptr):
  v2 = iconst.ptr 0
  v3 = icmp.eq v0, v2
  v4 = icmp.ne v2, v0
  v5 = icmp.eq v1, v2
  v6 = and.i8 v4, v5
  v7 = or.i8 v3, v6
  ret v7
)",
    );
    let t = text_of(&a, "f");
    assert(count_of(&t, "icmp.") == 1 && t.contains("icmp.eq v1"), t.as_str());
    let x: []u64 = [16, 0];
    same_result(&b, &a, "f", x, 1);
    let y: []u64 = [16, 32];
    same_result(&b, &a, "f", y, 0);
}

// The bits a truncation, a shift or a mask reads: an `or` operand of none of them goes; `x << c >> c` of an
// `x` whose top `c` bits are 0 is `x`; a mask that keeps every bit its operand may have goes; an `or` with
// a value of no possible bit is the other operand. A mask that drops a possible bit stays.
@test
fn bits_no_reader_takes_go() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @lo fn global
sym @hi fn global
sym @mask fn global
sym @kept fn global
fn @lo
  sig (i8, i32) -> i8
b0(v0: i8, v1: i32):
  v2 = iconst.i64 32
  v3 = zext.i64 v0
  v4 = zext.i64 v1
  v5 = shl.i64 v4, v2
  v6 = or.i64 v3, v5
  v7 = trunc.i8 v6
  ret v7
fn @hi
  sig (i8, i32) -> i32
b0(v0: i8, v1: i32):
  v2 = iconst.i64 32
  v3 = zext.i64 v0
  v4 = zext.i64 v1
  v5 = shl.i64 v4, v2
  v6 = xor.i64 v3, v5
  v7 = lshr.i64 v6, v2
  v8 = trunc.i32 v7
  ret v8
fn @mask
  sig (i16) -> i64
b0(v0: i16):
  v1 = iconst.i64 65535
  v2 = iconst.i64 0
  v3 = zext.i64 v0
  v4 = and.i64 v3, v1
  v5 = or.i64 v4, v2
  ret v5
fn @kept
  sig (i16) -> i64
b0(v0: i16):
  v1 = iconst.i64 255
  v2 = zext.i64 v0
  v3 = and.i64 v2, v1
  ret v3
)",
    );
    let l = text_of(&a, "lo");
    assert(!l.contains("or.") && !l.contains("shl"), l.as_str());
    let h = text_of(&a, "hi");
    assert(!h.contains("xor") && !h.contains("shl") && !h.contains("lshr"), h.as_str());
    let m = text_of(&a, "mask");
    assert(!m.contains("and") && !m.contains("or."), m.as_str());
    let k = text_of(&a, "kept");
    assert(k.contains("and"), k.as_str());
    let x: []u64 = [0xAB, 0x12345678];
    same_result(&b, &a, "lo", x, 0xAB);
    same_result(&b, &a, "hi", x, 0x12345678);
    let y: []u64 = [0xBEEF];
    same_result(&b, &a, "mask", y, 0xBEEF);
    same_result(&b, &a, "kept", y, 0xEF);
}

// A three-way comparison `(x > y) - (x < y)` compared with -1, 0 or 1 is one comparison of `x` and `y` (or
// a constant), signed or unsigned as its parts; a select of such values compared is a select of the
// comparisons. A byte swap or bit count of a constant is a constant.
@test
fn three_way_comparisons_fold() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @neg fn global
sym @pos fn global
sym @never fn global
sym @pick fn global
sym @consts fn global
fn @neg
  sig (i32, i32) -> i8
b0(v0: i32, v1: i32):
  v2 = icmp.sgt v0, v1
  v3 = icmp.slt v0, v1
  v4 = zext.i32 v2
  v5 = zext.i32 v3
  v6 = sub.i32 v4, v5
  v7 = iconst.i32 -1
  v8 = icmp.eq v6, v7
  ret v8
fn @pos
  sig (i64, i64) -> i8
b0(v0: i64, v1: i64):
  v2 = icmp.ugt v0, v1
  v3 = icmp.ugt v1, v0
  v4 = zext.i32 v2
  v5 = zext.i32 v3
  v6 = sub.i32 v4, v5
  v7 = iconst.i32 0
  v8 = icmp.sge v6, v7
  ret v8
fn @never
  sig (i32, i32) -> i8
b0(v0: i32, v1: i32):
  v2 = icmp.sgt v0, v1
  v3 = icmp.slt v0, v1
  v4 = zext.i32 v2
  v5 = zext.i32 v3
  v6 = sub.i32 v4, v5
  v7 = iconst.i32 2
  v8 = icmp.sge v6, v7
  ret v8
fn @pick
  sig (i32, i32, i8) -> i8
b0(v0: i32, v1: i32, v2: i8):
  v3 = icmp.sgt v0, v1
  v4 = icmp.slt v0, v1
  v5 = zext.i32 v3
  v6 = zext.i32 v4
  v7 = sub.i32 v5, v6
  v8 = iconst.i32 5
  v9 = select.i32 v2, v7, v8
  v10 = iconst.i32 0
  v11 = icmp.sgt v9, v10
  ret v11
fn @consts
  sig () -> i32
b0:
  v0 = iconst.i32 287454020
  v1 = bswap.i32 v0
  v2 = popcnt.i32 v1
  v3 = add.i32 v1, v2
  ret v3
)",
    );
    let n = text_of(&a, "neg");
    assert(count_of(&n, "icmp") == 1 && n.contains("icmp.slt v0, v1") && !n.contains("sub"), n.as_str());
    let p = text_of(&a, "pos");
    assert(count_of(&p, "icmp") == 1 && p.contains("icmp.uge v0, v1"), p.as_str());
    let v = text_of(&a, "never");
    assert(!v.contains("icmp"), v.as_str());
    let k = text_of(&a, "pick");
    assert(count_of(&k, "icmp") == 1 && !k.contains("sub"), k.as_str());
    let c = text_of(&a, "consts");
    assert(!c.contains("bswap") && !c.contains("popcnt"), c.as_str());
    let args: [[u64; 2]; 3] = [[1, 2], [2, 2], [3, 0xFFFFFFFF]];
    for q in 0..3 {
        let x: []u64 = [args[q][0], args[q][1]];
        same_result(&b, &a, "neg", x, run_of(&b, "neg", x));
        same_result(&b, &a, "pos", x, run_of(&b, "pos", x));
        same_result(&b, &a, "never", x, 0);
        let y: []u64 = [args[q][0], args[q][1], 1];
        same_result(&b, &a, "pick", y, run_of(&b, "pick", y));
        let z: []u64 = [args[q][0], args[q][1], 0];
        same_result(&b, &a, "pick", z, 1);
    }
    let none: []u64 = [];
    same_result(&b, &a, "consts", none, 0x44332211 + 10);
}

// A sum compared below one of its addends (either order) is the unsigned addition's carry, and at or above
// it the carry's absence: the addition becomes `addo`, a select on the negated flag swaps its arms. A
// compare with a value that is not an addend stays.
@test
fn sums_below_an_addend_are_carries() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @carry fn global
sym @fits fn global
sym @other fn global
fn @carry
  sig (i32, i32) -> i8
b0(v0: i32, v1: i32):
  v2 = add.i32 v0, v1
  v3 = icmp.ugt v1, v2
  ret v3
fn @fits
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = add.i64 v0, v1
  v4 = icmp.uge v3, v0
  v5 = select.i64 v4, v3, v2
  ret v5
fn @other
  sig (i32, i32, i32) -> i8
b0(v0: i32, v1: i32, v2: i32):
  v3 = add.i32 v0, v1
  v4 = icmp.ult v3, v2
  ret v4
)",
    );
    let c = text_of(&a, "carry");
    assert(c.contains("addo.u.i32") && !c.contains("icmp"), c.as_str());
    let f = text_of(&a, "fits");
    assert(f.contains("addo.u.i64") && !f.contains("icmp"), f.as_str());
    let o = text_of(&a, "other");
    assert(!o.contains("addo") && o.contains("icmp"), o.as_str());
    let x: []u64 = [0xFFFFFFF0, 0x20];
    let y: []u64 = [5, 7];
    same_result(&b, &a, "carry", x, 1);
    same_result(&b, &a, "carry", y, 0);
    let p: []u64 = [0xFFFFFFFFFFFFFFF0, 0x20];
    same_result(&b, &a, "fits", p, 0);
    same_result(&b, &a, "fits", y, 12);
}

// An `or` tree of shifts, masks and byte swaps that puts the bits of one value in reverse order is that
// value's `bitrev` (`u8` and `u32` `reverse_bits`); one that swaps nibbles only stays.
@test
fn bit_reversals_are_one_operation() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @r8 fn global
sym @r32 fn global
sym @nib fn global
fn @r8
  sig (i8) -> i8
b0(v0: i8):
  v1 = iconst.i8 4
  v2 = iconst.i8 2
  v3 = iconst.i8 1
  v4 = iconst.i8 51
  v5 = iconst.i8 85
  v6 = lshr.i8 v0, v1
  v7 = shl.i8 v0, v1
  v8 = or.i8 v6, v7
  v9 = lshr.i8 v8, v2
  v10 = and.i8 v9, v4
  v11 = and.i8 v8, v4
  v12 = shl.i8 v11, v2
  v13 = or.i8 v10, v12
  v14 = lshr.i8 v13, v3
  v15 = and.i8 v14, v5
  v16 = and.i8 v13, v5
  v17 = shl.i8 v16, v3
  v18 = or.i8 v15, v17
  ret v18
fn @r32
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 4
  v2 = iconst.i32 2
  v3 = iconst.i32 1
  v4 = iconst.i32 252645135
  v5 = iconst.i32 858993459
  v6 = iconst.i32 1431655765
  v7 = bswap.i32 v0
  v8 = lshr.i32 v7, v1
  v9 = and.i32 v8, v4
  v10 = and.i32 v7, v4
  v11 = shl.i32 v10, v1
  v12 = or.i32 v9, v11
  v13 = lshr.i32 v12, v2
  v14 = and.i32 v13, v5
  v15 = and.i32 v12, v5
  v16 = shl.i32 v15, v2
  v17 = or.i32 v14, v16
  v18 = lshr.i32 v17, v3
  v19 = and.i32 v18, v6
  v20 = and.i32 v17, v6
  v21 = shl.i32 v20, v3
  v22 = or.i32 v21, v19
  ret v22
fn @nib
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 4
  v2 = iconst.i32 252645135
  v3 = lshr.i32 v0, v1
  v4 = and.i32 v3, v2
  v5 = and.i32 v0, v2
  v6 = shl.i32 v5, v1
  v7 = or.i32 v4, v6
  ret v7
)",
    );
    let e = text_of(&a, "r8");
    assert(e.contains("bitrev.i8 v0") && !e.contains("or."), e.as_str());
    let f = text_of(&a, "r32");
    assert(f.contains("bitrev.i32 v0") && !f.contains("bswap"), f.as_str());
    let n = text_of(&a, "nib");
    assert(!n.contains("bitrev"), n.as_str());
    let x: []u64 = [0x01];
    same_result(&b, &a, "r8", x, 0x80);
    let y: []u64 = [0x12345678];
    same_result(&b, &a, "r32", y, 0x1E6A2C48);
}

// Differences that cancel a term: `(x - y) - x` and `x - (x + y)` are `-y` (a constant for a constant
// `y`), `x - (x - y)` is `y`; a product by -1 is a negation, and a sum with a negation a difference.
@test
fn differences_that_cancel_a_term_fold() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 5
  v3 = sub.i32 v0, v2
  v4 = sub.i32 v3, v0
  v5 = add.i32 v0, v1
  v6 = sub.i32 v0, v5
  v7 = sub.i32 v0, v1
  v8 = sub.i32 v0, v7
  v9 = iconst.i32 -1
  v10 = mul.i32 v8, v9
  v11 = add.i32 v4, v6
  v12 = add.i32 v11, v10
  v13 = add.i32 v12, v8
  ret v13
)",
    );
    let t = text_of(&a, "f");
    assert(!t.contains("mul") && count_of(&t, "sub") + count_of(&t, "add") <= 2, t.as_str());
    let xs: [u64; 3] = [0, 7, 0xFFFFFFF0];
    for p in 0..3 {
        for q in 0..3 {
            let args: []u64 = [xs[p], xs[q]];
            let want = 0xFFFFFFFBu64.wrapping_sub(xs[q]) & 0xFFFFFFFF;
            same_result(&b, &a, "f", args, want);
        }
    }
}

// A comparison of an extended value with a constant its narrow type holds compares the narrow value
// (`narrow_cmp`): equalities and unsigned orders of a zero extension, signed orders of a sign extension,
// two values extended alike. `kept` keeps its extensions: a signed order of a zero extension, a constant
// past the narrow type.
@test
fn comparisons_of_extended_values_compare_them_narrow() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @narrow fn global
sym @kept fn global
fn @narrow
  sig (i8, i8, i16) -> i32
b0(v0: i8, v1: i8, v2: i16):
  v3 = zext.i32 v0
  v4 = iconst.i32 200
  v5 = icmp.ugt v3, v4
  v6 = sext.i32 v2
  v7 = iconst.i32 -5
  v8 = icmp.slt v6, v7
  v9 = zext.i32 v1
  v10 = icmp.eq v3, v9
  v11 = zext.i32 v5
  v12 = zext.i32 v8
  v13 = zext.i32 v10
  v14 = iconst.i32 2
  v15 = mul.i32 v12, v14
  v16 = iconst.i32 4
  v17 = mul.i32 v13, v16
  v18 = add.i32 v11, v15
  v19 = add.i32 v18, v17
  ret v19
fn @kept
  sig (i8) -> i32
b0(v0: i8):
  v1 = zext.i32 v0
  v2 = iconst.i32 -5
  v3 = icmp.slt v1, v2
  v4 = iconst.i32 300
  v5 = icmp.ult v1, v4
  v6 = zext.i32 v3
  v7 = zext.i32 v5
  v8 = add.i32 v6, v7
  ret v8
)",
    );
    let tn = text_of(&a, "narrow");
    assert(tn.contains("iconst.i8") && tn.contains("iconst.i16"), tn.as_str());
    let tk = text_of(&a, "kept");
    assert(!tk.contains("iconst.i8"), tk.as_str());
    let c1: [u64; 3] = [201, 201, 0xFFF0];
    let c2: [u64; 3] = [7, 9, 3];
    let c3: [u64; 3] = [255, 3, 0xFFFB];
    same_result(&b, &a, "narrow", c1[0..3], 7);
    same_result(&b, &a, "narrow", c2[0..3], 0);
    same_result(&b, &a, "narrow", c3[0..3], 1);
    let k1: [u64; 1] = [255];
    same_result(&b, &a, "kept", k1[0..1], 1);
}

// A comparison the branches decide is a constant where they decide it: `@eq3` (three fields compared, each
// load after the test before it) returns its first test on that test's false edge and passes its second
// along the second's false edge: both 0 (`iconst.i8 0`); `@ret1` has the return alone, `@edge1` the edges
// alone (both false ones into one block). The results stay.
@test
fn decided_comparisons_are_constants() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @eq3 fn global noinline
sym @ret1 fn global noinline
sym @edge1 fn global noinline
sym @same fn global
sym @differ fn global
sym @x data global
sym @y data global
fn @eq3
  sig (ptr, ptr) -> i8
b0(v0: ptr, v1: ptr):
  v2 = load.i32 v0 align 2
  v3 = load.i32 v1 align 2
  v4 = icmp.eq v2, v3
  br v4, b1, b4
b1:
  v5 = load.i32 v0+4 align 2
  v6 = load.i32 v1+4 align 2
  v7 = icmp.eq v5, v6
  br v7, b2, b3(v7)
b2:
  v8 = load.i32 v0+8 align 2
  v9 = load.i32 v1+8 align 2
  v10 = icmp.eq v8, v9
  ret v10
b3(v11: i8):
  ret v11
b4:
  ret v4
fn @ret1
  sig (ptr, ptr) -> i8
b0(v0: ptr, v1: ptr):
  v2 = load.i32 v0 align 2
  v3 = load.i32 v1 align 2
  v4 = icmp.eq v2, v3
  br v4, b1, b2
b1:
  v5 = load.i32 v0+4 align 2
  v6 = load.i32 v1+4 align 2
  v7 = icmp.eq v5, v6
  ret v7
b2:
  ret v4
fn @edge1
  sig (ptr, ptr) -> i8
b0(v0: ptr, v1: ptr):
  v2 = load.i32 v0 align 2
  v3 = load.i32 v1 align 2
  v4 = icmp.eq v2, v3
  br v4, b1, b3(v4)
b1:
  v5 = load.i32 v0+4 align 2
  v6 = load.i32 v1+4 align 2
  v7 = icmp.eq v5, v6
  br v7, b2, b3(v7)
b2:
  v8 = load.i32 v0+8 align 2
  v9 = load.i32 v1+8 align 2
  v10 = icmp.eq v8, v9
  ret v10
b3(v11: i8):
  ret v11
fn @same
  sig () -> i64
b0:
  v0 = symaddr @x
  v1 = call.i8 @eq3(v0, v0) : (ptr, ptr) -> i8
  v2 = zext.i64 v1
  ret v2
fn @differ
  sig () -> i64
b0:
  v0 = symaddr @x
  v1 = symaddr @y
  v2 = call.i8 @eq3(v0, v1) : (ptr, ptr) -> i8
  v3 = zext.i64 v2
  ret v3
data @x size 12 align 2 bytes 010000000200000003000000
data @y size 12 align 2 bytes 010000000500000003000000
)",
    );
    for name in ["eq3", "ret1", "edge1"] {
        let e = text_of(&a, name);
        assert(e.contains("iconst.i8 0"), e.as_str());
    }
    let none: []u64 = [];
    same_result(&b, &a, "same", none, 1);
    same_result(&b, &a, "differ", none, 0);
}

// Outside loops, an operation of truncations from one wider type (or constants) is the truncation of the
// wide operation: `@sum2`'s `add.i32` of two truncated `i64`s an `add.i64`, `@pick`'s `select.i32` of one and
// a constant a `select.i64`, `@flip`'s `sub.i16` from -1 an operation of the `i32`, whose constant has the
// `i32`'s bits and no more (the package verifies). `@narrow`'s `select.i8` and the `add.i32` in `@loop`'s
// loop stay. The results stay.
@test
fn operations_of_truncations_outside_loops_are_wide() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @sum2 fn global noinline
sym @pick fn global noinline
sym @narrow fn global noinline
sym @loop fn global noinline
sym @flip fn global noinline
sym @run fn global
sym @arr data global
fn @flip
  sig (i32) -> i16
b0(v0: i32):
  v1 = trunc.i16 v0
  v2 = iconst.i16 -1
  v3 = sub.i16 v2, v1
  ret v3
fn @sum2
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = trunc.i32 v0
  v3 = trunc.i32 v1
  v4 = add.i32 v2, v3
  v5 = zext.i64 v4
  v6 = xor.i64 v5, v0
  ret v6
fn @pick
  sig (i8, i64) -> i32
b0(v0: i8, v1: i64):
  v2 = trunc.i32 v1
  v3 = iconst.i32 -7
  v4 = select.i32 v0, v2, v3
  ret v4
fn @narrow
  sig (i8, i32) -> i8
b0(v0: i8, v1: i32):
  v2 = trunc.i8 v1
  v3 = iconst.i8 3
  v4 = select.i8 v0, v2, v3
  ret v4
fn @loop
  sig (i64, ptr) -> i32
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 0
  v3 = iconst.i32 0
  jmp b1(v2, v3)
b1(v4: i64, v5: i32): novec
  v6 = icmp.ult v4, v0
  br v6, b2, b3
b2:
  v7 = trunc.i32 v4
  v8 = ptradd v1, v4 * 8
  v9 = load.i64 v8 align 3
  v10 = trunc.i32 v9
  v11 = add.i32 v7, v10
  v12 = add.i32 v5, v11
  v13 = iconst.i64 1
  v14 = add.i64 v4, v13
  jmp b1(v14, v12)
b3:
  ret v5
fn @run
  sig () -> i64
b0:
  v0 = iconst.i64 4294967301
  v1 = iconst.i64 8589934599
  v2 = iconst.i64 12884901897
  v3 = iconst.i8 1
  v4 = iconst.i8 0
  v5 = iconst.i32 511
  v6 = iconst.i64 4
  v7 = symaddr @arr
  v8 = call.i64 @sum2(v0, v1) : (i64, i64) -> i64
  v9 = call.i32 @pick(v3, v2) : (i8, i64) -> i32
  v10 = call.i32 @pick(v4, v2) : (i8, i64) -> i32
  v11 = call.i8 @narrow(v3, v5) : (i8, i32) -> i8
  v12 = call.i32 @loop(v6, v7) : (i64, ptr) -> i32
  v13 = zext.i64 v9
  v14 = zext.i64 v10
  v15 = zext.i64 v11
  v16 = zext.i64 v12
  v17 = add.i64 v8, v13
  v18 = add.i64 v17, v14
  v19 = add.i64 v18, v15
  v20 = add.i64 v19, v16
  ret v20
data @arr size 32 align 3 bytes 0100000000000000020000000000000003000000000000000400000000000000
)",
    );
    let s = text_of(&a, "sum2");
    let p = text_of(&a, "pick");
    let n = text_of(&a, "narrow");
    let l = text_of(&a, "loop");
    assert(s.contains("add.i64") && !s.contains("add.i32"), s.as_str());
    assert(p.contains("select.i64"), p.as_str());
    assert(n.contains("select.i8"), n.as_str());
    assert(l.find("add.i32") != l.rfind("add.i32"), l.as_str());
    let f = text_of(&a, "flip");
    assert(f.contains("sub.i32") && !f.contains("sub.i16"), f.as_str());
    let none: []u64 = [];
    same_result(&b, &a, "run", none, 8589934874);
    same_result(&b, &a, "flip", [0x12345u64], 0xDCBA);
}

// A pointer's constant index, an index plus a constant, and an index times a constant whose product with
// the scale does not fit 64 bits fold without overflow (`simplify`): each address is the same modulo 2^64.
@test
fn huge_index_constants_fold_without_overflow() {
    let (before, after) = optimized(
        M"(lir ptr 8
sym @at_const fn global
sym @at_sum fn global
sym @at_product fn global
fn @at_const
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = iconst.i64 4611686018427387905
  v2 = ptradd v0, v1 * 4
  v3 = ptrtoint.i64 v2
  ret v3
fn @at_sum
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 4611686018427387905
  v3 = add.i64 v1, v2
  v4 = ptradd v0, v3 * 4
  v5 = ptrtoint.i64 v4
  ret v5
fn @at_product
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 9223372036854775807
  v3 = mul.i64 v1, v2
  v4 = ptradd v0, v3 * 4
  v5 = ptrtoint.i64 v4
  ret v5
)",
    );
    same_result(&before, &after, "at_const", [1000], 1004);
    same_result(&before, &after, "at_sum", [1000, 3], 1016);
    same_result(&before, &after, "at_product", [1000, 3], 988);
}

// A call's `bool` result (`i8.b` in its signature) is 0 or 1: a branch on its inversion (`xor` with 1)
// is a branch on the result with the sides exchanged. The result of a call whose signature does not say
// so may be any byte, so its `xor` stays.
@test
fn a_calls_bool_result_is_zero_or_one() {
    for flagged in 0..2 {
        let mark = if flagged == 1 {
            ".b"
        } else {
            ""
        };
        let pred_body = if flagged == 1 {
            "  v1 = iconst.i64 3\n  v2 = icmp.ugt v0, v1\n  ret v2"
        } else {
            "  v1 = iconst.i64 3\n  v2 = icmp.ugt v0, v1\n  v3 = zext.i64 v2\n  v4 = symaddr @btab\n  v5 = ptradd v4, v3 * 1\n  v6 = load.i8 v5 align 0 volatile\n  ret v6"
        };
        let text = format(
            M"(lir ptr 8
sym @btab data global
sym @pred fn global noinline
sym @use fn global
data @btab size 2 align 0 bytes 0001
fn @pred
  sig (i64) -> i8{}
b0(v0: i64):
{}
fn @use
  sig (i64) -> i64
b0(v0: i64):
  v1 = call.i8 @pred(v0) : (i64) -> i8{}
  v2 = iconst.i8 1
  v3 = xor.i8 v1, v2
  v4 = iconst.i64 10
  v5 = iconst.i64 20
  br v3, b1, b2
b1:
  ret v4
b2:
  ret v5
)",
            mark,
            pred_body,
            mark,
        );
        let (b, a) = optimized(&text);
        let s = text_of(&a, "use");
        assert_eq(s.contains("xor"), flagged == 0);
        let cases: [u64; 2] = [1, 9];
        let want: [u64; 2] = [10, 20];
        for c in 0..2 {
            let x: [u64; 1] = [cases[c]];
            same_result(&b, &a, "use", x[0..1], want[c]);
        }
    }
}

// A float comparison of an integer's bits against a parameter: the sign-test rewrite (`sign_test`)
// reads its second operand's instruction only when it is one. The comparison stays.
@test
fn a_bit_comparison_against_a_parameter_stays() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (i64, f64) -> i64
b0(v0: i64, v1: f64):
  v2 = bitcast.f64 v0
  v3 = fcmp.olt v2, v1
  v4 = zext.i64 v3
  ret v4
)",
    );
    let t = text_of(&a, "f");
    assert(t.contains("fcmp.olt"), t.as_str());
    // 1.0 < 2.0 and 3.0 < 2.0, the second argument as its bits.
    let lt: []u64 = [0x3FF0000000000000, 0x4000000000000000];
    same_result(&b, &a, "f", lt, 1);
    let ge: []u64 = [0x4008000000000000, 0x4000000000000000];
    same_result(&b, &a, "f", ge, 0);
}

// `icmp.eq/ne (trunc a), 0` drops the truncation when `a`'s high bits are already known zero, and
// `lshr(trunc(lshr(x, 32)), 16)` folds into one `lshr.i64 x, 48`.
@test
fn trunc_zero_and_chained_lshr_simplify() {
    let src = M"(lir ptr 8
sym @bit31 fn global
sym @byte6 fn global
fn @bit31
  sig (i64) -> i8
b0(v0: i64):
  v1 = iconst.i64 2147483648
  v2 = and.i64 v0, v1
  v3 = trunc.i32 v2
  v4 = iconst.i32 0
  v5 = icmp.ne v3, v4
  ret v5
fn @byte6
  sig (i64) -> i8
b0(v0: i64):
  v1 = iconst.i64 32
  v2 = lshr.i64 v0, v1
  v3 = trunc.i32 v2
  v4 = iconst.i32 16
  v5 = lshr.i32 v3, v4
  v6 = trunc.i8 v5
  ret v6
)";
    let (before, after) = optimized(src);
    let b31 = text_of(&after, "bit31");
    assert(b31.as_str().find("trunc.") < 0, b31.as_str());
    let b6 = text_of(&after, "byte6");
    assert_eq(count_of(&b6, "lshr."), 1);
    assert(b6.as_str().find("iconst.i64 48") >= 0, b6.as_str());
    let vals: [u64; 4] = [0, 0x80000000u64, 0x005d_0000_0000_0000u64, 0xFFAB_CDEF_8000_0001u64];
    for v in vals {
        let mut e = leval::Eval::new(&before);
        let args: [u64; 1] = [v];
        same_result(&before, &after, "bit31", args[0..1], e.run(before.find_symbol("bit31"), args[0..1]).value);
        same_result(&before, &after, "byte6", args[0..1], e.run(before.find_symbol("byte6"), args[0..1]).value);
    }
}

@test
fn nonneg_sdiv_srem_ashr_sext_and_disjoint_range_cmp_fold() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @sdiv8 fn global
sym @srem8 fn global
sym @sdiv_neg1 fn global
sym @ashr_nn fn global
sym @sext_nn fn global
sym @disjoint fn global
fn @sdiv8
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 1023
  v2 = and.i32 v0, v1
  v3 = iconst.i32 8
  v4 = sdiv.i32 v2, v3
  ret v4
fn @srem8
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 1023
  v2 = and.i32 v0, v1
  v3 = iconst.i32 8
  v4 = srem.i32 v2, v3
  ret v4
fn @sdiv_neg1
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 255
  v2 = and.i32 v0, v1
  v3 = iconst.i32 4294967295
  v4 = sdiv.i32 v2, v3
  ret v4
fn @ashr_nn
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 255
  v2 = and.i32 v0, v1
  v3 = iconst.i32 3
  v4 = ashr.i32 v2, v3
  ret v4
fn @sext_nn
  sig (i8) -> i64
b0(v0: i8):
  v1 = iconst.i8 127
  v2 = and.i8 v0, v1
  v3 = sext.i64 v2
  ret v3
fn @disjoint
  sig (i32, i32) -> i8
b0(v0: i32, v1: i32):
  v2 = iconst.i32 7
  v3 = and.i32 v0, v2
  v4 = iconst.i32 16
  v5 = or.i32 v1, v4
  v6 = icmp.ult v3, v5
  ret v6
)",
    );
    let td = text_of(&a, "sdiv8");
    assert(!td.contains("sdiv") && td.contains("lshr.i32"), td.as_str());
    let tr = text_of(&a, "srem8");
    assert(!tr.contains("srem") && tr.contains("and.i32"), tr.as_str());
    let tn = text_of(&a, "sdiv_neg1");
    assert(!tn.contains("sdiv") && tn.contains("neg.i32"), tn.as_str());
    let ta = text_of(&a, "ashr_nn");
    assert(!ta.contains("ashr") && ta.contains("lshr.i32"), ta.as_str());
    let ts = text_of(&a, "sext_nn");
    assert(!ts.contains("sext") && ts.contains("zext.i64"), ts.as_str());
    let tc = text_of(&a, "disjoint");
    assert(!tc.contains("icmp"), tc.as_str());
    let x1: [u64; 1] = [999];
    same_result(&b, &a, "sdiv8", x1, 999 / 8);
    same_result(&b, &a, "srem8", x1, 999 % 8);
    same_result(&b, &a, "sdiv_neg1", x1, 0u32.wrapping_sub(999 & 255));
    same_result(&b, &a, "ashr_nn", x1, (999 & 255) >> 3);
    let x2: [u64; 1] = [200];
    same_result(&b, &a, "sext_nn", x2, 200 & 127);
    let x3: [u64; 2] = [5, 0];
    same_result(&b, &a, "disjoint", x3, 1);
}

@test
fn algebraic_bitwise_reassoc_ext_shift_and_mask_cmp_fold() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @ident fn global
sym @reassoc fn global
sym @extchain fn global
sym @ashr_shl fn global
sym @mask_eq fn global
fn @ident
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = neg.i64 v0
  v3 = neg.i64 v2
  v4 = not.i64 v3
  v5 = not.i64 v4
  v6 = xor.i64 v5, v1
  v7 = xor.i64 v6, v1
  v8 = and.i64 v7, v1
  v9 = or.i64 v8, v7
  v10 = and.i64 v9, v4
  v11 = or.i64 v9, v10
  ret v11
fn @reassoc
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 255
  v2 = and.i64 v0, v1
  v3 = iconst.i64 15
  v4 = and.i64 v2, v3
  v5 = iconst.i64 3
  v6 = mul.i64 v4, v5
  v7 = iconst.i64 5
  v8 = mul.i64 v6, v7
  ret v8
fn @extchain
  sig (i8) -> i64
b0(v0: i8):
  v1 = zext.i32 v0
  v2 = sext.i64 v1
  ret v2
fn @ashr_shl
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 4
  v2 = ashr.i64 v0, v1
  v3 = shl.i64 v2, v1
  ret v3
fn @mask_eq
  sig (i64, i64) -> i8
b0(v0: i64, v1: i64):
  v2 = iconst.i64 3
  v3 = and.i64 v0, v2
  v4 = iconst.i64 5
  v5 = icmp.eq v3, v4
  v6 = not.i64 v0
  v7 = not.i64 v1
  v8 = icmp.eq v6, v7
  v9 = or.i8 v5, v8
  ret v9
)",
    );
    let ti = text_of(&a, "ident");
    assert(
        !ti.contains("neg") && !ti.contains("not") && !ti.contains("xor") && !ti.contains("and") && !ti.contains("or"),
        ti.as_str(),
    );
    let tr = text_of(&a, "reassoc");
    assert(tr.contains("iconst.i64 15") && !tr.contains("iconst.i64 255") && !tr.contains("iconst.i64 3"), tr.as_str());
    let te = text_of(&a, "extchain");
    assert(!te.contains("sext") && te.contains("zext.i64 v0"), te.as_str());
    let ts = text_of(&a, "ashr_shl");
    assert(!ts.contains("ashr") && !ts.contains("shl") && ts.contains("and.i64"), ts.as_str());
    let tm = text_of(&a, "mask_eq");
    assert(!tm.contains("not.i64") && !tm.contains("and.i64") && tm.contains("icmp.eq v0, v1"), tm.as_str());
    let xs: [u64; 2] = [0x123456789ABCDEF5, 0x9876543210];
    same_result(&b, &a, "ident", xs, xs[0]);
    same_result(&b, &a, "reassoc", xs[0..1], (xs[0] & 15) * 15);
    let xb: [u64; 1] = [0xF0];
    same_result(&b, &a, "extchain", xb, 0xF0);
    same_result(&b, &a, "ashr_shl", xs[0..1], xs[0] & ~15u64);
    same_result(&b, &a, "mask_eq", xs, 0);
    let eqs: [u64; 2] = [42, 42];
    same_result(&b, &a, "mask_eq", eqs, 1);
}

@test
fn wide_i128_pow2_identities_and_pairs_zero_word_const_shift() {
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
sym @udiv16 fn global
sym @urem16 fn global
sym @wmul64 fn global
sym @eq0 fn global
fn @udiv16
  sig (i128) -> i128
b0(v0: i128):
  v1 = wconst.i128 0x10, 0x0
  v2 = udiv.i128 v0, v1
  ret v2
fn @urem16
  sig (i128) -> i128
b0(v0: i128):
  v1 = wconst.i128 0x10, 0x0
  v2 = urem.i128 v0, v1
  ret v2
fn @wmul64
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = zext.i128 v0
  v3 = zext.i128 v1
  v4 = mul.i128 v2, v3
  v5 = wconst.i128 0x40, 0x0
  v6 = lshr.i128 v4, v5
  v7 = trunc.i64 v6
  ret v7
fn @eq0
  sig (i128) -> i8
b0(v0: i128):
  v1 = wconst.i128 0x0, 0x0
  v2 = icmp.eq v0, v1
  ret v2
)",
        0,
        false,
        il::SPEED,
        none,
        true,
        false,
    );
    let td = text_of(&a, "udiv16");
    assert(!td.contains("udiv") && !td.contains("select"), td.as_str());
    let tr = text_of(&a, "urem16");
    assert(!tr.contains("urem") && tr.contains("and.i64"), tr.as_str());
    let tm = text_of(&a, "wmul64");
    assert(tm.contains("mulhu.i64") && !tm.contains("select") && !tm.contains("add.i64"), tm.as_str());
    let te = text_of(&a, "eq0");
    assert(te.contains("or.i64") && !te.contains("xor.i64"), te.as_str());
    let p: [u64; 2] = [0xFFFFFFFFFFFFFF00, 0x1000000000000001];
    same_result(&b, &a, "wmul64", p, (p[0] as u128 * p[1] >> 64usize) as u64);
}

// Gap 1: critical-path reassociation over integer `min` (compare+select) and bitwise `or` chains
// places the loop-carried self-recurrence leaf last, including across a 1-hop latch block.
@test
fn reassociate_min_and_bitwise_recurrence() {
    let lir = M"(lir ptr 8
sym @min_chain fn global
sym @or_chain fn global
fn @min_chain
  sig (ptr, ptr, i64, i32) -> i32
b0(v0: ptr, v1: ptr, v2: i64, v3: i32):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i32 1
  jmp b1(v4, v3)
b1(v7: i64, v8: i32):
  v9 = icmp.ult v7, v2
  br v9, b2, b4
b2:
  v10 = ptradd v0, v7 * 4
  v11 = load.i32 v10 align 2
  v12 = ptradd v1, v7 * 4
  v13 = load.i32 v12 align 2
  v14 = add.i32 v8, v6
  v15 = icmp.ult v14, v11
  v16 = select.i32 v15, v14, v11
  v17 = icmp.ult v16, v13
  v18 = select.i32 v17, v16, v13
  jmp b3
b3:
  v19 = add.i64 v7, v5
  jmp b1(v19, v18)
b4:
  ret v8
fn @or_chain
  sig (ptr, ptr, i64, i64) -> i64
b0(v0: ptr, v1: ptr, v2: i64, v3: i64):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  jmp b1(v4, v3)
b1(v6: i64, v7: i64):
  v8 = icmp.ult v6, v2
  br v8, b2, b3
b2:
  v9 = ptradd v0, v6 * 8
  v10 = load.i64 v9 align 3
  v11 = ptradd v1, v6 * 8
  v12 = load.i64 v11 align 3
  v13 = or.i64 v7, v10
  v14 = or.i64 v13, v12
  v15 = add.i64 v6, v5
  jmp b1(v15, v14)
b3:
  ret v7
)";
    let after = optimized_only(lir);
    verified(&after);
    // In `min_chain`, the independent loads `v11` and `v13` must be compared/min'd before combining
    // with `left + 1`, and in `or_chain` the two loads must be OR'd before OR'ing with the carried param.
    let bm = body_of(&after, "min_chain");
    let mut found_indep_min = false;
    for i in 0..bm.insts.len() {
        let t = bm.insts[i];
        if t.op == O_SELECT && (t.a & (VPARAM | VFLAG)) == 0 {
            let c = bm.insts[t.a as usize];
            if c.op == O_ICMP && (c.a & (VPARAM | VFLAG)) == 0 && (c.b & (VPARAM | VFLAG)) == 0 && bm.insts[c.a as usize].op == O_LOAD && bm.insts[c.b as usize].op == O_LOAD {
                found_indep_min = true;
            }
        }
    }
    assert(found_indep_min, "reassociate groups independent loads in min chain before loop-carried leaf");
    let bo = body_of(&after, "or_chain");
    let mut found_indep_or = false;
    for i in 0..bo.insts.len() {
        let t = bo.insts[i];
        if t.op == O_OR && (t.a & (VPARAM | VFLAG)) == 0 && (t.b & (VPARAM | VFLAG)) == 0 && bo.insts[t.a as usize].op == O_LOAD && bo.insts[t.b as usize].op == O_LOAD {
            found_indep_or = true;
        }
    }
    assert(found_indep_or, "reassociate groups independent loads in bitwise OR chain before loop-carried leaf");
}

// `Opt::reassociate` balances bitwise chains, folds multiple constants before regrouping, recovers and
// preserves arm64 `FOLD_SHOP` shift pairing (never pairing two shifts or a shift with a constant), and
// hides 3-leaf latency behind loads.
@test
fn reassociate_bitwise_folds_constants_preserves_shifts_and_hides_latency() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @or_tree4 fn global
sym @or_fold_consts fn global
sym @or_recover_shift fn global
sym @or_keep_shifts fn global
sym @add_3leaf_load fn global
fn @or_tree4
  sig (i32, i32, i32, i32) -> i32
b0(v0: i32, v1: i32, v2: i32, v3: i32):
  v4 = or.i32 v0, v1
  v5 = or.i32 v4, v2
  v6 = or.i32 v5, v3
  ret v6
fn @or_fold_consts
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 721420288
  v3 = iconst.i32 3221226464
  v4 = or.i32 v0, v2
  v5 = or.i32 v4, v1
  v6 = or.i32 v5, v3
  ret v6
fn @or_recover_shift
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 721420288
  v3 = iconst.i32 5
  v4 = shl.i32 v1, v3
  v5 = or.i32 v4, v2
  v6 = or.i32 v5, v0
  ret v6
fn @or_keep_shifts
  sig (i32, i32, i32) -> i32
b0(v0: i32, v1: i32, v2: i32):
  v3 = iconst.i32 721420288
  v4 = iconst.i32 5
  v5 = iconst.i32 16
  v6 = shl.i32 v1, v4
  v7 = shl.i32 v2, v5
  v8 = or.i32 v0, v3
  v9 = or.i32 v8, v6
  v10 = or.i32 v9, v7
  ret v10
fn @add_3leaf_load
  sig (ptr, i64, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64):
  v3 = load.i64 v0 align 3
  v4 = add.i64 v3, v1
  v5 = add.i64 v4, v2
  ret v5
)",
    );
    verified(&a);
    // 4-leaf `or` balances into `(v0 | v1) | (v2 | v3)`: `v2` and `v3` combine directly.
    let t4 = text_of(&a, "or_tree4");
    assert(t4.contains("or.i32 v2, v3") || t4.contains("or.i32 v3, v2"), t4.as_str());
    // Constant folding inside `or` chain: `0x2b000000 | 0xc00003e0 = 0xeb0003e0` (`-352320544` as signed i32).
    let tf = text_of(&a, "or_fold_consts");
    assert(tf.contains("-352320544"), tf.as_str());
    // Shift fold recovery: `v0` pairs with `shl` (`v4`) first, constant (`v2`) stays in second operand of root.
    let tr = text_of(&a, "or_recover_shift");
    assert(tr.contains("or.i32 v0, v4") && tr.contains(", v2"), tr.as_str());
    // Both shifts stay separated from each other and from the constant.
    let tk = text_of(&a, "or_keep_shifts");
    assert(!tk.contains("or.i32 v6, v7") && !tk.contains("or.i32 v7, v6"), tk.as_str());
    assert(!tk.contains("or.i32 v6, v3") && !tk.contains("or.i32 v3, v6"), tk.as_str());
    assert(!tk.contains("or.i32 v7, v3") && !tk.contains("or.i32 v3, v7"), tk.as_str());
    // 3-leaf load latency hiding: `v1` and `v2` add first, independent of `load`.
    let tl = text_of(&a, "add_3leaf_load");
    assert(tl.contains("add.i64 v1, v2") || tl.contains("add.i64 v2, v1"), tl.as_str());
    let q4: []u64 = [0x11, 0x220, 0x3300, 0x44000];
    same_result(&b, &a, "or_tree4", q4, 0x47331);
    let q2: []u64 = [0x15, 0x2a0];
    same_result(&b, &a, "or_fold_consts", q2, 0xeb0003e0u64 | 0x15 | 0x2a0);
    let qr: []u64 = [7, 9];
    same_result(&b, &a, "or_recover_shift", qr, 0x2b000000u64 | 9u64 << 5 | 7);
    let qk: []u64 = [7, 9, 11];
    same_result(&b, &a, "or_keep_shifts", qk, 0x2b000000u64 | 7 | 9u64 << 5 | 11u64 << 16);
}

@test
fn mul_high_constant_and_identity_folds() {
    let lir = M"(lir ptr 8
sym @f fn global
fn @f
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = mulhu.i64 v0, v1
  v4 = mulhu.i64 v1, v0
  v5 = mulhu.i64 v0, v2
  v6 = mulhs.i64 v0, v1
  v7 = iconst.i64 18446744073709551615
  v8 = mulhu.i64 v7, v7
  v9 = iconst.i64 -2
  v10 = iconst.i64 3
  v11 = mulhs.i64 v9, v10
  v12 = add.i64 v3, v4
  v13 = add.i64 v12, v5
  v14 = add.i64 v13, v6
  v15 = add.i64 v14, v8
  v16 = add.i64 v15, v11
  ret v16
)";
    let (before, after) = optimized(lir);
    let txt = text_of(&after, "f");
    assert(!txt.contains("mulhu"), "mulhu with 0, 1, or constants must fold away");
    assert(!txt.contains("mulhs"), "mulhs with 0 or constants must fold away");
    // u64::MAX * u64::MAX high = u64::MAX - 1 (0xFFFFFFFFFFFFFFFE); (-2i64) * 3i64 high = -1 (0xFFFFFFFFFFFFFFFF)
    // sum = 0xFFFFFFFFFFFFFFFD.
    let xs: []u64 = [0, 1, 42, 0x8000000000000000, 0xFFFFFFFFFFFFFFFF];
    for i in 0..xs.len() {
        let args: []u64 = [xs[i]];
        same_result(&before, &after, "f", args, 0xFFFFFFFFFFFFFFFDu64);
    }
}

@test
fn consumer_aware_mask_lowering_opt() {
    let src = M"(lir ptr 8
sym @m_any fn global
fn @m_any
  sig (ptr, ptr) -> i32
b0(v0: ptr, v1: ptr):
  v2 = load.v16i8 v0 align 0
  v3 = load.v16i8 v1 align 0
  v4 = vop.eq.i16 (v2, v3)
  v5 = iconst.i16 0
  v6 = icmp.ne v4, v5
  v7 = zext.i32 v6
  ret v7

sym @m_all16 fn global
fn @m_all16
  sig (ptr, ptr) -> i32
b0(v0: ptr, v1: ptr):
  v2 = load.v16i8 v0 align 0
  v3 = load.v16i8 v1 align 0
  v4 = vop.eq.i16 (v2, v3)
  v5 = iconst.i16 65535
  v6 = icmp.eq v4, v5
  v7 = zext.i32 v6
  ret v7

sym @m_first16 fn global
fn @m_first16
  sig (ptr, ptr) -> i32
b0(v0: ptr, v1: ptr):
  v2 = load.v16i8 v0 align 0
  v3 = load.v16i8 v1 align 0
  v4 = vop.eq.i16 (v2, v3)
  v5 = iconst.i16 0
  v6 = icmp.eq v4, v5
  br v6, b1, b2
b1:
  v7 = iconst.i32 -1
  ret v7
b2:
  v8 = zext.i64 v4
  v9 = ctz.nz.i64 v8
  v10 = trunc.i32 v9
  ret v10

sym @m_last16 fn global
fn @m_last16
  sig (ptr, ptr) -> i32
b0(v0: ptr, v1: ptr):
  v2 = load.v16i8 v0 align 0
  v3 = load.v16i8 v1 align 0
  v4 = vop.eq.i16 (v2, v3)
  v5 = iconst.i16 0
  v6 = icmp.eq v4, v5
  br v6, b1, b2
b1:
  v7 = iconst.i32 -1
  ret v7
b2:
  v8 = zext.i64 v4
  v9 = clz.i64 v8
  v10 = iconst.i64 63
  v11 = sub.i64 v10, v9
  v12 = trunc.i32 v11
  ret v12

sym @m_bits16 fn global
fn @m_bits16
  sig (ptr, ptr) -> i32
b0(v0: ptr, v1: ptr):
  v2 = load.v16i8 v0 align 0
  v3 = load.v16i8 v1 align 0
  v4 = vop.eq.i16 (v2, v3)
  v5 = zext.i32 v4
  ret v5
)";
    let (_, after) = optimized(src);
    let t_any = text_of(&after, "m_any");
    assert(t_any.contains("vop.reduce_or.i8") && !t_any.contains("vop.eq.i16"), t_any.as_str());
    let t_all = text_of(&after, "m_all16");
    assert(t_all.contains("vop.reduce_and.i8") && !t_all.contains("vop.eq.i16"), t_all.as_str());
    let t_first = text_of(&after, "m_first16");
    assert(
        t_first.contains("lshr.v8i16") && t_first.contains("trunc.v8i8") && !t_first.contains("vop.eq.i16"),
        t_first.as_str(),
    );
    let t_last = text_of(&after, "m_last16");
    assert(
        t_last.contains("lshr.v8i16") && t_last.contains("trunc.v8i8") && !t_last.contains("vop.eq.i16"),
        t_last.as_str(),
    );
    // 16x i8 general bitmask stays vop.eq.i16 (not widened to 32-byte v16i16 sum).
    let t_bits = text_of(&after, "m_bits16");
    assert(t_bits.contains("vop.eq.i16") && !t_bits.contains("sext.v16i16"), t_bits.as_str());
}

// `fold_mask_bitscans` packs `vop.eq` masks feeding `while m != 0 { ctz(m); m &= m - 1; }` loops into
// single-bit-per-nibble `i64` masks (`0x1111111111111111`) when `!pk.cmp_bits`.
@test
fn mask_clear_lsb_loop_folds_to_packed_nibbles() {
    let src = M"(lir ptr 8
sym @ga data global
sym @gb data global
data @ga size 16 align 0 bytes 0102030405060708090a0b0c0d0e0f10
data @gb size 16 align 0 bytes 01000300000600000000000000000010
sym @sum_eq16 fn global
fn @sum_eq16
  sig () -> i64
b0:
  v0 = symaddr @ga
  v1 = symaddr @gb
  v2 = load.v16i8 v0 align 0
  v3 = load.v16i8 v1 align 0
  v4 = vop.eq.i16 (v2, v3)
  v5 = zext.i64 v4
  v6 = iconst.i64 0
  jmp b1(v5, v6)
b1(v7: i64, v8: i64):
  v9 = iconst.i64 0
  v10 = icmp.ne v7, v9
  br v10, b2, b3
b2:
  v11 = ctz.nz.i64 v7
  v12 = add.i64 v8, v11
  v13 = iconst.i64 1
  v14 = sub.i64 v7, v13
  v15 = and.i64 v7, v14
  jmp b1(v15, v12)
b3:
  ret v8
)";
    let mut err = String::new();
    let pb = lparse::parse(src, &mut err).unwrap();
    let mut pa = lparse::parse(src, &mut err).unwrap();
    pa.cmp_bits = false;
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
    lrun::optimize(&mut pa, &none, lopt::Config { inline: il::SPEED, loops: bu });
    verified(&pa);
    let t = text_of(&pa, "sum_eq16");
    assert(!t.contains("vop.eq") && t.contains("1229782938247303441") && t.contains("lshr.i64"), t.as_str());
    let empty: [u64; 0] = [];
    // Matching lanes: 0, 2, 5, 15 -> sum = 22.
    same_result(&pb, &pa, "sum_eq16", empty[0..0], 22);
}

// `fold_mask_bitscans` lowers plain `ctz` (including zero input), `popcnt`, and all-ones comparisons
// (`== 0xFFFF`) alongside bitscans to `SHRN.8B #4` nibble-masks when `!pk.cmp_bits`.
@test
fn mask_nibble_ctz_popcnt_all_ones() {
    let src = M"(lir ptr 8
sym @ga data global
sym @gb data global
sym @gc data global
data @ga size 16 align 0 bytes 0102030405060708090a0b0c0d0e0f10
data @gb size 16 align 0 bytes 01000300000600000000000000000010
data @gc size 16 align 0 bytes 00000000000000000000000000000000
sym @ctz_plain_u16 fn global
fn @ctz_plain_u16
  sig (i64) -> i64
b0(v0: i64):
  v1 = symaddr @ga
  v2 = symaddr @gb
  v3 = symaddr @gc
  v4 = iconst.i64 0
  v5 = icmp.eq v0, v4
  v6 = select.ptr v5, v3, v2
  v7 = load.v16i8 v1 align 0
  v8 = load.v16i8 v6 align 0
  v9 = vop.eq.i16 (v7, v8)
  v10 = ctz.i16 v9
  v11 = zext.i64 v10
  ret v11

sym @ctz_plain_u64 fn global
fn @ctz_plain_u64
  sig (i64) -> i64
b0(v0: i64):
  v1 = symaddr @ga
  v2 = symaddr @gb
  v3 = symaddr @gc
  v4 = iconst.i64 0
  v5 = icmp.eq v0, v4
  v6 = select.ptr v5, v3, v2
  v7 = load.v16i8 v1 align 0
  v8 = load.v16i8 v6 align 0
  v9 = vop.eq.i16 (v7, v8)
  v10 = zext.i64 v9
  v11 = ctz.i64 v10
  ret v11

sym @ctz_and_all fn global
fn @ctz_and_all
  sig (i64) -> i64
b0(v0: i64):
  v1 = symaddr @ga
  v2 = symaddr @gb
  v3 = iconst.i64 0
  v4 = icmp.eq v0, v3
  v5 = select.ptr v4, v1, v2
  v6 = load.v16i8 v1 align 0
  v7 = load.v16i8 v5 align 0
  v8 = vop.eq.i16 (v6, v7)
  v9 = zext.i64 v8
  v10 = iconst.i64 65535
  v11 = icmp.eq v9, v10
  br v11, b1, b2
b1:
  v12 = iconst.i64 100
  ret v12
b2:
  v13 = ctz.i64 v9
  ret v13

sym @popcnt_after_clear fn global
fn @popcnt_after_clear
  sig (i64) -> i64
b0(v0: i64):
  v1 = symaddr @ga
  v2 = symaddr @gb
  v3 = iconst.i64 0
  v4 = icmp.eq v0, v3
  v5 = select.ptr v4, v1, v2
  v6 = load.v16i8 v1 align 0
  v7 = load.v16i8 v5 align 0
  v8 = vop.eq.i16 (v6, v7)
  v9 = zext.i64 v8
  v10 = iconst.i64 1
  v11 = sub.i64 v9, v10
  v12 = and.i64 v9, v11
  v13 = popcnt.i64 v12
  ret v13
)";
    let mut err = String::new();
    let pb = lparse::parse(src, &mut err).unwrap();
    let mut pa = lparse::parse(src, &mut err).unwrap();
    pa.cmp_bits = false;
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
    lrun::optimize(&mut pa, &none, lopt::Config { inline: il::SPEED, loops: bu });
    verified(&pa);
    for nm in ["ctz_plain_u16", "ctz_plain_u64", "ctz_and_all", "popcnt_after_clear"] {
        let t = text_of(&pa, nm);
        assert(!t.contains("vop.eq") && t.contains("lshr.v8i16") && t.contains("trunc.v8i8"), t.as_str());
    }
    let z: [u64; 1] = [0];
    let o: [u64; 1] = [1];
    same_result(&pb, &pa, "ctz_plain_u16", z[0..1], 16);
    same_result(&pb, &pa, "ctz_plain_u16", o[0..1], 0);
    same_result(&pb, &pa, "ctz_plain_u64", z[0..1], 64);
    same_result(&pb, &pa, "ctz_plain_u64", o[0..1], 0);
    same_result(&pb, &pa, "ctz_and_all", z[0..1], 100);
    same_result(&pb, &pa, "ctz_and_all", o[0..1], 0);
    same_result(&pb, &pa, "popcnt_after_clear", z[0..1], 15);
    same_result(&pb, &pa, "popcnt_after_clear", o[0..1], 3);
}

// Full tristate `Tnum` (`known_zero` + `known_one` + carry-aware `tnum_add`) and `StridedCong`
// alignment propagation across `O_AND`/`O_OR`/`O_ICMP` folds and `ptradd` load alignment upgrades.
@test
fn tnum_known_bits_and_strided_align_fold() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @kone_and_or fn global
sym @tnum_add_align fn global
sym @kone_icmp_impossible fn global
sym @strided_slot_align fn global
fn @kone_and_or
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 15
  v2 = and.i64 v0, v1
  v3 = iconst.i64 5
  v4 = icmp.eq v2, v3
  assume v4
  v5 = or.i64 v0, v3
  v6 = and.i64 v5, v3
  v7 = add.i64 v5, v6
  ret v7
fn @tnum_add_align
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 2
  v3 = shl.i64 v0, v2
  v4 = iconst.i64 1
  v5 = or.i64 v3, v4
  v6 = shl.i64 v1, v2
  v7 = iconst.i64 3
  v8 = or.i64 v6, v7
  v9 = add.i64 v5, v8
  v10 = and.i64 v9, v7
  ret v10
fn @kone_icmp_impossible
  sig (i64) -> i8
b0(v0: i64):
  v1 = iconst.i64 8
  v2 = or.i64 v0, v1
  v3 = iconst.i64 7
  v4 = icmp.eq v2, v3
  ret v4
fn @strided_slot_align
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = ptrtoint.i64 v0
  v3 = iconst.i64 15
  v4 = and.i64 v2, v3
  v5 = iconst.i64 0
  v6 = icmp.eq v4, v5
  assume v6
  v7 = iconst.i64 2
  v8 = shl.i64 v1, v7
  v9 = ptradd v0, v8 * 4
  v10 = load.i32 v9 align 0
  ret v10
)",
    );
    verified(&a);
    // `(x & 15) == 5` proves bits 0,2 known-one: `x | 5` folds to `x`, `(x | 5) & 5` folds to `5`.
    let t_ko = text_of(&a, "kone_and_or");
    assert(!t_ko.contains("or.i64"), t_ko.as_str());
    assert(t_ko.contains("add.i64 v0, "), t_ko.as_str());
    // `(4a + 1) + (4b + 3)` has bits 0..1 known-zero via carry-aware `tnum_add`: `sum & 3` folds to `0`.
    let t_add = text_of(&a, "tnum_add_align");
    assert(t_add.contains("ret ") && !t_add.contains("and.i64"), t_add.as_str());
    // `(x | 8) == 7` is impossible because bit 3 is known-one on LHS and 0 on RHS: folds to `0`.
    let t_imp = text_of(&a, "kone_icmp_impossible");
    assert(!t_imp.contains("icmp.eq"), t_imp.as_str());
    // `ptradd(p(align 4), (i << 2) * 4)` has 16-byte alignment (`align 4`) upgraded from `align 0`.
    let t_al = text_of(&a, "strided_slot_align");
    assert(t_al.contains("load.i32") && t_al.contains("align 4"), t_al.as_str());
    // Exact runtime equivalence.
    let a1: []u64 = [0x1235];
    same_result(&b, &a, "kone_and_or", a1, 0x123A);
    let a2: []u64 = [17, 29];
    same_result(&b, &a, "tnum_add_align", a2, 0);
    let a3: []u64 = [7];
    same_result(&b, &a, "kone_icmp_impossible", a3, 0);
}

// `sub(x, zext(trunc(x)))` and `sub(x, and(x, mask))` clear the low bits in one `and` without the
// intermediate `trunc`/`zext`/`sub` dependency chain.
@test
fn sub_zext_trunc_and_mask_folds_to_and() {
    let src = M"(lir ptr 8
sym @clear_lo32 fn global
fn @clear_lo32
  sig (i64) -> i64
b0(v0: i64):
  v1 = trunc.i32 v0
  v2 = zext.i64 v1
  v3 = sub.i64 v0, v2
  ret v3

sym @clear_mask fn global
fn @clear_mask
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 255
  v2 = and.i64 v0, v1
  v3 = sub.i64 v0, v2
  ret v3
)";
    let (before, after) = optimized(src);
    let t1 = text_of(&after, "clear_lo32");
    assert(t1.contains("and.i64") && !t1.contains("sub.i64") && !t1.contains("trunc.i32"), t1.as_str());
    let t2 = text_of(&after, "clear_mask");
    assert(t2.contains("and.i64") && !t2.contains("sub.i64"), t2.as_str());
    let a1: [u64; 1] = [0x123456789abcdef0];
    let a0: [u64; 1] = [0];
    same_result(&before, &after, "clear_lo32", a1[0..1], 0x1234567800000000);
    same_result(&before, &after, "clear_lo32", a0[0..1], 0);
    same_result(&before, &after, "clear_mask", a1[0..1], 0x123456789abcde00);
}
