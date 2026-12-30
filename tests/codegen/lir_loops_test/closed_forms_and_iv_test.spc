// LIR loop closed-form elimination, stepped pointers, induction variable rewrites,
// and division/remainder strength reduction tests.
import tests::codegen::lir_loops_test::helpers as *;
import lir::ir as *;
import lir::verify as verify;
import lir::parse as lparse;
import lir::eval as leval;
import lir::opt as lopt;
import lir::run as lrun;
import lir::inline as il;
import lir::loops as lu;

// A loop of quotients or remainders by a constant vectorizes: the lanes' high products (`mulhs`, `mulhu`)
// or, by a power of two, shifts; signed and unsigned, of 8, 16 and 32 bits, by positive and negative
// divisors. Each kernel's driver fills its input (the type's extremes, -1 and 0, then a sequence that
// covers both signs), runs it on the first `n` elements and sums them; the sums match the scalar loop's.
@test
fn a_loop_dividing_by_a_constant_vectorizes() {
    // (operation, lane bits, divisor, what the vector loop computes with)
    let cases: [(str, u32, i64, str); 11] = [
        ("sdiv", 32, 7, "mulhs.v4i32"),
        ("sdiv", 32, -7, "mulhs.v4i32"),
        ("srem", 32, -7, "mulhs.v4i32"),
        ("udiv", 32, 7, "mulhu.v4i32"),
        ("urem", 32, 10, "mulhu.v4i32"),
        ("sdiv", 32, 8, "ashr.v4i32"),
        ("sdiv", 16, -3, "mulhs.v8i16"),
        ("udiv", 16, 7, "mulhu.v8i16"),
        ("srem", 8, 5, "mulhs.v16i8"),
        ("udiv", 8, 3, "mulhu.v16i8"),
        ("sdiv", 8, 127, "mulhs.v16i8"),
    ];
    let mut src = String::from_str("lir ptr 8\n");
    let mut body = String::new();
    for c in 0..11usize {
        let (op, w, d, _) = unsafe cases[c];
        let eb = w / 8;
        let al = eb.trailing_zeros();
        src.push_str(format("sym @k{} fn global noinline\nsym @drive{} fn global\n", c, c).as_str());
        body.push_str(
            format(
                "fn @k{}\n  sig (ptr, ptr, i64) -> void\nb0(v0: ptr, v1: ptr, v2: i64):\n  v3 = iconst.i64 0\n  v4 = iconst.i64 1\n  v5 = iconst.i{} {}\n  jmp b1(v3)\nb1(v6: i64):\n  v7 = icmp.ult v6, v2\n  br v7, b2, b3\nb2:\n  v8 = ptradd v1, v6 * {}\n  v9 = load.i{} v8 align {}\n  v10 = {}.i{} v9, v5\n  v11 = ptradd v0, v6 * {}\n  store v10, v11 align {}\n  v12 = add.i64 v6, v4\n  jmp b1(v12)\nb3:\n  ret\n",
                c,
                w,
                d,
                eb,
                w,
                al,
                op,
                w,
                eb,
                al,
            ).as_str(),
        );
        // The driver: the extremes, -1 and 0 in elements 0 to 3, then `x * 0x9E3779B97F4A7C15 + seed`
        // truncated; the kernel on the first `n`; their sum, each zero-extended, times 31 each step.
        let lo = i64::MIN >> (64 - w) as i64;
        let hi = i64::MAX >> (64 - w) as i64;
        body.push_str(
            format(
                "fn @drive{}\n  sig (i64, i64) -> i64\n  slot s0 size 512 align 4\n  slot s1 size 512 align 4\nb0(v0: i64, v1: i64):\n  v2 = slotaddr s0\n  v3 = slotaddr s1\n  v4 = iconst.i64 0\n  v5 = iconst.i64 1\n  v6 = iconst.i64 128\n  v7 = iconst.i64 -7046029254386353131\n  v8 = iconst.i64 31\n  jmp b1(v4, v1)\nb1(v9: i64, v10: i64):\n  v11 = icmp.ult v9, v6\n  br v11, b2, b3\nb2:\n  v12 = mul.i64 v10, v7\n  v13 = add.i64 v12, v1\n  v14 = trunc.i{} v13\n  v15 = ptradd v2, v9 * {}\n  store v14, v15 align {}\n  v16 = add.i64 v9, v5\n  jmp b1(v16, v13)\nb3:\n  v17 = iconst.i{} {}\n  store v17, v2 align {}\n  v18 = iconst.i{} {}\n  store v18, v2+{} align {}\n  v19 = iconst.i{} -1\n  store v19, v2+{} align {}\n  v20 = iconst.i{} 0\n  store v20, v2+{} align {}\n  call @k{}(v3, v2, v0) : (ptr, ptr, i64) -> void\n  jmp b4(v4, v4)\nb4(v21: i64, v22: i64):\n  v23 = icmp.ult v21, v0\n  br v23, b5, b6\nb5:\n  v24 = ptradd v3, v21 * {}\n  v25 = load.i{} v24 align {}\n  v26 = zext.i64 v25\n  v27 = mul.i64 v22, v8\n  v28 = add.i64 v27, v26\n  v29 = add.i64 v21, v5\n  jmp b4(v29, v28)\nb6:\n  ret v22\n",
                c,
                w,
                eb,
                al,
                w,
                lo,
                al,
                w,
                hi,
                eb,
                al,
                w,
                2 * eb,
                al,
                w,
                3 * eb,
                al,
                c,
                eb,
                w,
                al,
            ).as_str(),
        );
    }
    src.push_str(&body);
    let (b, a) = optimized(&src, VECTOR);
    let lens: [u64; 6] = [0, 1, 4, 17, 33, 128];
    let seeds: [u64; 2] = [1, 0x5DEECE66D];
    for c in 0..11usize {
        let (_, _, _, want) = unsafe cases[c];
        let k = text_of(&a, format("k{}", c).as_str());
        assert(k.contains(want), k.as_str());
        for n in lens {
            for s in seeds {
                let args: []u64 = [n, s];
                let name = format("drive{}", c);
                same_as(&b, &a, &name, args);
            }
        }
    }
}

// A loop of a 32-bit counter vectorizes where it indexes through its extension to 64 bits, which does not
// wrap in the loop: a zero extension under `i <s n` from 0 or under `i <u n`, a sign extension under
// `i <s n`. A sign extension under `i <u n` and a start below 0 keep the loop scalar. Each kernel adds 7 to
// the first `n` elements (the last adds the counter's truncated extension, the counter itself: its lanes);
// the drivers sum them.
@test
fn a_narrow_counter_indexes_through_its_extension() {
    // (start, comparison, extension, an extra use of the extension, vectorizes)
    let cases: [(i64, str, str, bool, bool); 6] = [
        (0, "slt", "zext", false, true),
        (0, "slt", "sext", false, true),
        (0, "ult", "zext", false, true),
        (0, "ult", "sext", false, false),
        (-4, "slt", "sext", false, false),
        (0, "slt", "zext", true, true),
    ];
    let mut src = String::from_str("lir ptr 8\n");
    let mut body = String::new();
    for c in 0..6usize {
        let (st, cmp, ext, extra, _) = unsafe cases[c];
        src.push_str(format("sym @n{} fn global noinline\nsym @dn{} fn global\n", c, c).as_str());
        // The stored value and the step: `v10` or `v11`, then the next value.
        let (val, sv, nx) = if extra {
            ("  v10 = trunc.i32 v7\n  v11 = add.i32 v9, v10\n", 11, 12)
        } else {
            ("  v10 = add.i32 v9, v4\n", 10, 11)
        };
        body.push_str(
            format(
                "fn @n{}\n  sig (ptr, i32) -> void\nb0(v0: ptr, v1: i32):\n  v2 = iconst.i32 {}\n  v3 = iconst.i32 1\n  v4 = iconst.i32 7\n  jmp b1(v2)\nb1(v5: i32):\n  v6 = icmp.{} v5, v1\n  br v6, b2, b3\nb2:\n  v7 = {}.i64 v5\n  v8 = ptradd v0, v7 * 4\n  v9 = load.i32 v8 align 2\n{}  store v{}, v8 align 2\n  v{} = add.i32 v5, v3\n  jmp b1(v{})\nb3:\n  ret\n",
                c,
                st,
                cmp,
                ext,
                val,
                sv,
                nx,
                nx,
            ).as_str(),
        );
        // The driver: 64 elements from 64 bytes into its slot (a start below 0 indexes back to the slot's
        // first), the kernel on `n` of them, their sum.
        body.push_str(
            format(
                "fn @dn{}\n  sig (i32) -> i64\n  slot s0 size 512 align 4\nb0(v0: i32):\n  v1 = slotaddr s0\n  v2 = ptradd v1+64\n  v3 = iconst.i64 0\n  v4 = iconst.i64 1\n  v5 = iconst.i64 112\n  jmp b1(v3)\nb1(v6: i64):\n  v7 = icmp.ult v6, v5\n  br v7, b2, b3\nb2:\n  v8 = ptradd v1, v6 * 4\n  v9 = trunc.i32 v6\n  store v9, v8 align 2\n  v10 = add.i64 v6, v4\n  jmp b1(v10)\nb3:\n  call @n{}(v2, v0) : (ptr, i32) -> void\n  jmp b4(v3, v3)\nb4(v11: i64, v12: i64):\n  v13 = icmp.ult v11, v5\n  br v13, b5, b6\nb5:\n  v14 = ptradd v1, v11 * 4\n  v15 = load.i32 v14 align 2\n  v16 = sext.i64 v15\n  v17 = mul.i64 v16, v11\n  v18 = add.i64 v12, v17\n  v19 = add.i64 v11, v4\n  jmp b4(v19, v18)\nb6:\n  ret v12\n",
                c,
                c,
            ).as_str(),
        );
    }
    src.push_str(&body);
    let (b, a) = optimized(&src, VECTOR);
    let ns: [u64; 5] = [0, 3, 8, 13, 64];
    for c in 0..6usize {
        let (_, _, _, _, vec) = unsafe cases[c];
        let k = text_of(&a, format("n{}", c).as_str());
        assert(k.contains("v4i32") == vec, k.as_str());
        for n in ns {
            let args: []u64 = [n];
            let name = format("dn{}", c);
            same_as(&b, &a, &name, args);
        }
    }
}

// With 128-bit integers split into words (`Package.pairs`, as on the native targets), the closed form a
// sum takes in 128 bits after that split splits too: no 128-bit value is left. The product's cross term by
// the high word of `n - 1`, 0 unless `n` is 0, goes, and the halving joins the words: one product, its
// high half and shifts. Each result is the loop's.
@test
fn closed_forms_split_into_words() {
    let src = M"(lir ptr 8
sym @sum fn global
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
)";
    let mut err = String::new();
    let qb = lparse::parse(src, &mut err);
    assert(qb.is_some(), err.as_str());
    let b = qb.unwrap();
    let mut a = lparse::parse(src, &mut err).unwrap();
    a.pairs = true;
    let none = Vector::<bool>::new();
    lrun::optimize(&mut a, &none, lopt::Config { inline: il::SPEED, loops: FIN });
    let mut v = verify::Verifier::new();
    assert(v.check(&a, "sum", &a.bodies[a.syms[a.find_symbol("sum") as usize].def as usize]), v.err.as_str());
    let s = text_of(&a, "sum");
    assert(!s.contains("br ") && !s.contains("i128"), s.as_str());
    assert(s.contains("mulhu.i64") && s.find("mul.i64") == s.rfind("mul.i64"), s.as_str());
    let x0: []u64 = [0];
    same_outcome(&b, &a, "sum", x0, 0, false);
    let x1: []u64 = [1];
    same_outcome(&b, &a, "sum", x1, 0, false);
    let x2: []u64 = [10];
    same_outcome(&b, &a, "sum", x2, 45, false);
    let x3: []u64 = [100000];
    same_outcome(&b, &a, "sum", x3, 4999950000, false);
}

// Sums of the counter, of its square through a second accumulator, of a nested loop's sums: each
// accumulator steps by itself plus what does not read it, so their degrees resolve in turn. The nested
// loop's closed form reads the outer counter as a polynomial (a start past the bound never happens: the
// counter's interval decides it), so the outer loop goes too: the sum of the triangle numbers below `n`.
@test
fn nested_and_chained_sums_take_their_closed_forms() {
    let src = M"(lir ptr 8
sym @tri fn global
sym @chain fn global
fn @tri
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  jmp b1(v1, v1)
b1(v3: i64, v4: i64):
  v5 = icmp.slt v3, v0
  br v5, b3(v1, v4), b2
b2:
  ret v4
b3(v6: i64, v7: i64):
  v8 = icmp.slt v6, v3
  br v8, b4, b5
b4:
  v9 = add.i64 v7, v6
  v10 = add.i64 v6, v2
  jmp b3(v10, v9)
b5:
  v11 = add.i64 v3, v2
  jmp b1(v11, v7)
fn @chain
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 1
  v3 = iconst.i32 7
  jmp b1(v1, v3, v2)
b1(v4: i32, v5: i32, v6: i32):
  v7 = icmp.slt v4, v0
  br v7, b2, b3
b2:
  v8 = mul.i32 v4, v4
  v9 = add.i32 v5, v8
  v10 = sub.i32 v6, v9
  v11 = add.i32 v4, v2
  jmp b1(v11, v9, v10)
b3:
  v12 = mul.i32 v6, v3
  v13 = add.i32 v12, v5
  ret v13
)";
    let (b, a) = closed(src, "tri");
    let (cb, ca) = closed(src, "chain");
    let xs: []u64 = [0, 1, 2, 3, 10, 1000, 0xFFFFFFFFFFFFFFFB];
    let tri: []u64 = [0, 0, 0, 1, 120, 166167000, 0];
    for k in 0..xs.len() {
        let x: []u64 = [xs[k]];
        same_outcome(&b, &a, "tri", x, tri[k], false);
    }
    // The chain's values wrap in 32 bits; the evaluator of the loop is the reference.
    let ns: []u64 = [0, 1, 5, 100, 70000, 0xFFFFFFFB];
    for k in 0..ns.len() {
        let x: []u64 = [ns[k]];
        let mut e = leval::Eval::new(&cb);
        let want = e.run(cb.find_symbol("chain"), x).value;
        same_outcome(&cb, &ca, "chain", x, want, false);
    }
}

// Counters that step down by 2 (behind a guard that the bound leaves room for the last step), test
// inequality, or test in the latch, accumulators that wrap through wider arithmetic (`zext`, `trunc`) or
// pick a side on a flag the loop does not change: all go.
@test
fn counters_and_accumulators_of_every_shape_take_their_closed_forms() {
    let src = M"(lir ptr 8
sym @down fn global
sym @ne fn global
sym @latch fn global
sym @wrap fn global
sym @pick fn global
fn @down
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 2
  jmp b1(v0, v2)
b1(v4: i64, v5: i64):
  v6 = icmp.sgt v4, v1
  br v6, b2, b3
b2:
  v7 = sub.i64 v4, v3
  v8 = mul.i64 v7, v7
  v9 = add.i64 v5, v8
  jmp b1(v7, v9)
b3:
  v10 = add.i64 v5, v4
  ret v10
fn @ne
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jmp b1(v0, v2)
b1(v4: i64, v5: i64):
  v6 = icmp.ne v4, v1
  br v6, b2, b3
b2:
  v7 = add.i64 v4, v3
  v8 = add.i64 v5, v7
  jmp b1(v7, v8)
b3:
  ret v5
fn @latch
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = iconst.i64 5
  jmp b1(v1, v1)
b1(v4: i64, v5: i64):
  v6 = mul.i64 v4, v3
  v7 = add.i64 v5, v6
  v8 = add.i64 v4, v2
  v9 = icmp.slt v8, v0
  br v9, b1(v8, v7), b2
b2:
  v10 = mul.i64 v7, v3
  v11 = add.i64 v10, v8
  ret v11
fn @wrap
  sig (i32) -> i8
b0(v0: i32):
  v1 = iconst.i8 0
  v2 = iconst.i32 0
  v3 = iconst.i64 3
  v4 = iconst.i32 1
  jmp b1(v2, v1)
b1(v5: i32, v6: i8):
  v7 = icmp.slt v5, v0
  br v7, b2, b3
b2:
  v8 = trunc.i8 v5
  v9 = zext.i64 v8
  v10 = mul.i64 v9, v3
  v11 = zext.i64 v6
  v12 = add.i64 v11, v10
  v13 = trunc.i8 v12
  v14 = add.i32 v5, v4
  jmp b1(v14, v13)
b3:
  ret v6
fn @pick
  sig (i64, i8) -> i64
b0(v0: i64, v1: i8):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jmp b1(v2, v2)
b1(v4: i64, v5: i64):
  v6 = icmp.slt v4, v0
  br v6, b2, b3
b2:
  v7 = shl.i64 v4, v3
  v8 = select.i64 v1, v4, v7
  v9 = add.i64 v5, v8
  v10 = add.i64 v4, v3
  jmp b1(v10, v9)
b3:
  ret v5
)";
    let names: []str = ["down", "ne", "latch", "wrap", "pick"];
    let (b, a) = optimized(src, FIN);
    for f in 1..names.len() {
        let t = text_of(&a, names[f]);
        assert(!t.contains("br ") && !t.contains("jmp "), t.as_str());
    }
    let d = text_of(&a, "down");
    assert(d.contains("icmp.sge v1, v") && d.contains("iconst.i64 -9223372036854775807"), d.as_str());
    // Argument pairs; the one-argument functions take the first.
    let args: []u64 = [20, 0, 7, 0xFFFFFFFFFFFFFFF7, 3, 3, 0xFFFFFFFFFFFFFFFE, 9, 0xFFFFFFFFFFFFFFFB, 4, 1000, 1, 0, 1];
    for f in 0..names.len() {
        for k in 0..args.len() / 2 {
            let x: []u64 = [args[2 * k], args[2 * k + 1]];
            let one: []u64 = [x[0]];
            let use_one = names[f] == "latch" || names[f] == "wrap";
            if names[f] == "ne" && x[1].wrapping_sub(x[0]) > 10000 {
                // Wrapping `@ne` takes 2^64 - (x[0] - x[1]) steps; verify the closed form against the modular sum.
                let n = x[1].wrapping_sub(x[0]);
                let tri = if (n & 1) == 0 {
                    (n >> 1).wrapping_mul(n.wrapping_add(1))
                } else {
                    n.wrapping_mul((n >> 1).wrapping_add(1))
                };
                let want = n.wrapping_mul(x[0]).wrapping_add(tri);
                assert_eq(run_value(&a, "ne", x), want);
                let rev: []u64 = [x[1], x[0]];
                same_as(&b, &a, "ne", rev);
                continue;
            }
            same_as(
                &b,
                &a,
                names[f],
                if use_one {
                    one
                } else {
                    x
                },
            );
        }
    }
}

// A counter stepping by 4 to a bound whose bits keep it 4 below the type's top (`n & -4`, `n >> 2`, `n &
// 1023`): no guard, the closed form alone, unsigned and signed.
@test
fn a_bound_its_bits_keep_off_the_top_takes_no_guard() {
    let src = M"(lir ptr 8
sym @mask fn global
sym @shr fn global
sym @low fn global
fn @mask
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 4
  v3 = iconst.i64 -4
  v4 = and.i64 v0, v3
  jmp b1(v1, v1)
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v4
  br v7, b2, b3
b2:
  v8 = add.i64 v6, v5
  v9 = add.i64 v5, v2
  jmp b1(v9, v8)
b3:
  ret v6
fn @shr
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 4
  v3 = iconst.i64 2
  v4 = lshr.i64 v0, v3
  jmp b1(v1, v1)
b1(v5: i64, v6: i64):
  v7 = icmp.slt v5, v4
  br v7, b2, b3
b2:
  v8 = add.i64 v6, v5
  v9 = add.i64 v5, v2
  jmp b1(v9, v8)
b3:
  ret v6
fn @low
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 4
  v3 = iconst.i32 1023
  v4 = and.i32 v0, v3
  jmp b1(v1, v1)
b1(v5: i32, v6: i32):
  v7 = icmp.sle v5, v4
  br v7, b2, b3
b2:
  v8 = add.i32 v6, v5
  v9 = add.i32 v5, v2
  jmp b1(v9, v8)
b3:
  ret v6
)";
    let (b, a) = optimized(src, FIN);
    let names: []str = ["mask", "shr", "low"];
    for n in 0..names.len() {
        let t = text_of(&a, names[n]);
        assert(!t.contains("br ") && !t.contains("jmp "), t.as_str());
    }
    // Bounds the evaluator runs the loops to; `low`'s mask keeps all ones small.
    let ns: []u64 = [0, 1, 3, 4, 5, 100, 1001, 4099, 0xFFFFFFFF];
    for n in 0..names.len() {
        for k in 0..ns.len() - (n != 2) as usize {
            let x: []u64 = [ns[k]];
            let mut e = leval::Eval::new(&b);
            let want = e.run(b.find_symbol(names[n]), x).value;
            same_outcome(&b, &a, names[n], x, want, false);
        }
    }
}

// A counter stepping by 3 to a bound the loop does not know could wrap past it: a guard runs the closed
// form when the bound leaves room for one more step, the loop otherwise. A constant bound decides it.
@test
fn a_stepped_counter_takes_a_guard_on_its_bound() {
    let src = M"(lir ptr 8
sym @step fn global
fn @step
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 3
  jmp b1(v1, v1)
b1(v3: i64, v4: i64):
  v5 = icmp.slt v3, v0
  br v5, b2, b3
b2:
  v6 = add.i64 v4, v3
  v7 = add.i64 v3, v2
  jmp b1(v7, v6)
b3:
  v8 = add.i64 v4, v3
  ret v8
)";
    let (b, a) = optimized(src, FIN);
    let t = text_of(&a, "step");
    assert(t.contains("icmp.sle v0") && t.contains("udiv") || t.contains("mulhu"), t.as_str());
    let ns: []u64 = [0, 1, 3, 4, 100, 1001, (-7i64) as u64];
    for k in 0..ns.len() {
        let x: []u64 = [ns[k]];
        let mut e = leval::Eval::new(&b);
        let want = e.run(b.find_symbol("step"), x).value;
        same_outcome(&b, &a, "step", x, want, false);
    }
}

// A header parameter that steps by an exclusive or with an invariant alternates between two values: the
// loop leaves with its value on the iteration the trip count's parity gives, and a value of it and
// invariants (`sel`) alternates too.
@test
fn a_value_toggled_by_an_invariant_exclusive_or_takes_its_closed_form() {
    let src = M"(lir ptr 8
sym @tog fn global
sym @sel fn global
fn @tog
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 5
  jmp b1(v2, v4)
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v0
  br v7, b2, b3
b2:
  v8 = xor.i64 v6, v1
  v9 = add.i64 v5, v3
  jmp b1(v9, v8)
b3:
  ret v6
fn @sel
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 1
  v3 = iconst.i8 1
  v4 = iconst.i8 0
  v5 = iconst.i32 10
  v6 = iconst.i32 20
  jmp b1(v0, v4)
b1(v7: i32, v8: i8):
  v9 = icmp.ne v8, v4
  v10 = select.i32 v9, v6, v5
  v11 = icmp.ne v7, v1
  br v11, b2, b3
b2:
  v12 = xor.i8 v8, v3
  v13 = sub.i32 v7, v2
  jmp b1(v13, v12)
b3:
  v14 = zext.i32 v8
  v15 = add.i32 v14, v10
  ret v15
)";
    let (b, a) = closed(src, "tog");
    let (sb, sa) = closed(src, "sel");
    let ns: []u64 = [0, 1, 2, 7, 1000];
    let tog: []u64 = [5, 5 ^ 0x36, 5, 5 ^ 0x36, 5];
    let sel: []u64 = [10, 21, 10, 21, 10];
    for k in 0..ns.len() {
        let x: []u64 = [ns[k], 0x36];
        same_outcome(&b, &a, "tog", x, tog[k], false);
        let y: []u64 = [ns[k]];
        same_outcome(&sb, &sa, "sel", y, sel[k], false);
    }
}

// A loop that runs while a value is not 0, the value losing its lowest set bit (`pop`, tested at the
// header) or shifting right by 1 (`len`, tested at the latch on the shifted value, a counter from 5 beside
// it), counts its iterations by `popcnt` or `clz`; an arithmetic shift (`neg`, which never reaches 0 from a
// negative value) stays.
@test
fn a_loop_counting_bits_takes_popcnt_or_clz() {
    let src = M"(lir ptr 8
sym @pop fn global
sym @len fn global
sym @neg fn global
fn @pop
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  jmp b1(v0, v1)
b1(v3: i64, v4: i64):
  v5 = icmp.ne v3, v1
  br v5, b2, b3
b2:
  v6 = sub.i64 v3, v2
  v7 = and.i64 v3, v6
  v8 = add.i64 v4, v2
  jmp b1(v7, v8)
b3:
  ret v4
fn @len
  sig (i8) -> i32
b0(v0: i8):
  v1 = iconst.i8 0
  v2 = iconst.i8 1
  v3 = iconst.i32 5
  v4 = iconst.i32 1
  jmp b1(v0, v3)
b1(v5: i8, v6: i32):
  v7 = lshr.i8 v5, v2
  v8 = add.i32 v6, v4
  v9 = icmp.ne v7, v1
  br v9, b1(v7, v8), b2
b2:
  ret v8
fn @neg
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 1
  v3 = icmp.sgt v0, v1
  br v3, b1(v0, v1), b2(v1)
b1(v4: i32, v5: i32):
  v6 = ashr.i32 v4, v2
  v7 = add.i32 v5, v2
  v8 = icmp.ne v6, v1
  br v8, b1(v6, v7), b2(v7)
b2(v9: i32):
  ret v9
)";
    let (b, a) = closed(src, "pop");
    assert(text_of(&a, "pop").contains("popcnt.i64"), text_of(&a, "pop").as_str());
    let (lb, la) = closed(src, "len");
    assert(text_of(&la, "len").contains("clz.i8"), text_of(&la, "len").as_str());
    let (_, na) = optimized(src, FIN);
    assert(text_of(&na, "neg").contains("br "), text_of(&na, "neg").as_str());
    let xs: []u64 = [0, 1, 6, 0x8000000000000000, 0xFFFFFFFFFFFFFFFF, 0x123456789];
    let pop: []u64 = [0, 1, 2, 1, 64, 15];
    for k in 0..xs.len() {
        let x: []u64 = [xs[k]];
        same_outcome(&b, &a, "pop", x, pop[k], false);
    }
    // The latch tests the shifted value: the body runs once for 0 and 1, then once per bit.
    let ys: []u64 = [0, 1, 2, 3, 0x40, 0x80, 0xFF];
    let len: []u64 = [6, 6, 7, 7, 12, 13, 13];
    for k in 0..ys.len() {
        let y: []u64 = [ys[k]];
        same_outcome(&lb, &la, "len", y, len[k], false);
    }
}

// A loop stays when a value it leaves with is no polynomial (an exclusive or, a product of itself), or
// when it reads memory.
@test
fn a_loop_without_a_closed_form_stays() {
    let src = M"(lir ptr 8
sym @xor fn global
sym @geo fn global
sym @mem fn global
fn @xor
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  jmp b1(v1, v1)
b1(v3: i64, v4: i64):
  v5 = icmp.slt v3, v0
  br v5, b2, b3
b2:
  v6 = xor.i64 v4, v3
  v7 = add.i64 v3, v2
  jmp b1(v7, v6)
b3:
  ret v4
fn @geo
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = iconst.i64 3
  jmp b1(v1, v2)
b1(v4: i64, v5: i64):
  v6 = icmp.slt v4, v0
  br v6, b2, b3
b2:
  v7 = mul.i64 v5, v3
  v8 = add.i64 v4, v2
  jmp b1(v8, v7)
b3:
  ret v5
fn @mem
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jmp b1(v2, v2)
b1(v4: i64, v5: i64):
  v6 = icmp.slt v4, v1
  br v6, b2, b3
b2:
  v7 = load.i64 v0 align 3
  v8 = add.i64 v5, v7
  v9 = add.i64 v4, v3
  jmp b1(v9, v8)
b3:
  ret v5
)";
    let (b, a) = optimized(src, FIN);
    // Each loop keeps its blocks too: the tests that fail leave no block behind (`close_plan`).
    let (_, z) = optimized(
        src,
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
    );
    let names: []str = ["xor", "geo", "mem"];
    for f in 0..names.len() {
        let t = text_of(&a, names[f]);
        assert(t.contains("br "), t.as_str());
        let k = text_of(&z, names[f]);
        assert(t.equals(&k), t.as_str());
    }
    let x: []u64 = [10];
    same_outcome(&b, &a, "xor", x, 1, false);
    same_outcome(&b, &a, "geo", x, 59049, false);
}

// A counter whose constant bound is the type's greatest (or least) value: its last step reaches the
// bound exactly, and its interval is computed without passing it.
@test
fn a_counter_up_to_the_type_extremes_takes_its_closed_form() {
    let src = M"(lir ptr 8
sym @top fn global
sym @bottom fn global
fn @top
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 9223372036854775757
  v2 = iconst.i64 9223372036854775807
  v3 = iconst.i64 1
  jmp b1(v1, v0)
b1(v4: i64, v5: i64):
  v6 = icmp.slt v4, v2
  br v6, b2, b3
b2:
  v7 = add.i64 v5, v4
  v8 = add.i64 v4, v3
  jmp b1(v8, v7)
b3:
  ret v5
fn @bottom
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 -9223372036854775758
  v2 = iconst.i64 -9223372036854775808
  v3 = iconst.i64 1
  jmp b1(v1, v0)
b1(v4: i64, v5: i64):
  v6 = icmp.sgt v4, v2
  br v6, b2, b3
b2:
  v7 = add.i64 v5, v4
  v8 = sub.i64 v4, v3
  jmp b1(v8, v7)
b3:
  ret v5
)";
    let (b, a) = closed(src, "top");
    let (bb, ba) = closed(src, "bottom");
    let xs: []u64 = [0, 7, 0xFFFFFFFFFFFFFFFF];
    for k in 0..xs.len() {
        let x: []u64 = [xs[k]];
        let mut e = leval::Eval::new(&b);
        let want = e.run(b.find_symbol("top"), x).value;
        same_outcome(&b, &a, "top", x, want, false);
        let mut e2 = leval::Eval::new(&bb);
        let want2 = e2.run(bb.find_symbol("bottom"), x).value;
        same_outcome(&bb, &ba, "bottom", x, want2, false);
    }
}

// A loop that stores stays, but the sum it leaves with goes: the block its exit enters computes it from
// the trip count, so the loop no longer adds.
@test
fn a_loop_with_effects_leaves_its_sums_to_its_exit() {
    let src = M"(lir ptr 8
sym @f fn global noinline
sym @run fn global
fn @f
  sig (ptr, i64, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3, v3)
b1(v5: i64, v6: i64):
  v7 = icmp.slt v5, v1
  br v7, b2, b3
b2:
  v8 = ptradd v0, v5 * 8
  store v5, v8 align 3
  v9 = mul.i64 v5, v2
  v10 = add.i64 v6, v9
  v11 = add.i64 v5, v4
  jmp b1(v11, v10)
b3:
  ret v6
fn @run
  sig (i64, i64) -> i64
  slot s0 size 80 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = call.i64 @f(v2, v0, v1) : (ptr, i64, i64) -> i64
  v4 = load.i64 v2+0 align 3
  v5 = add.i64 v3, v4
  ret v5
)";
    let (b, a) = optimized(src, FIN);
    let tb = text_of(&b, "f");
    let t = text_of(&a, "f");
    assert(t.contains("store") && count(&t, "add.i64") < count(&tb, "add.i64"), t.as_str());
    let a1: []u64 = [5, 7];
    same_outcome(&b, &a, "run", a1, 70, false);
    let a2: []u64 = [10, 3];
    same_outcome(&b, &a, "run", a2, 135, false);
}

// A loop over a slot's 4 elements of 16 bytes, its accesses at 0 and 8 of each apart (no pair): its pointer
// to the access at 8 steps, but its value past the last iteration, 72, would lie past the slot's 64 bytes
// (a constant address of a slot lies in it): the counter keeps its exit test. Each body verifies.
@test
fn a_stepped_pointer_leaves_no_slot() {
    let (b, a) = optimized_stepping(
        M"(lir ptr 8
sym @slotpair fn global
fn @slotpair
  sig (i64) -> i64
  slot s0 size 64 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 4
  store v0, v1 align 3
  store v0, v1+8 align 3
  store v0, v1+16 align 3
  store v0, v1+24 align 3
  store v0, v1+32 align 3
  store v0, v1+40 align 3
  store v0, v1+48 align 3
  store v0, v1+56 align 3
  jmp b1(v2, v2)
b1(v5: i64, v6: i64):
  v7 = ptradd v1, v5 * 16
  v8 = load.i64 v7 align 3
  v9 = add.i64 v6, v8
  v10 = load.i64 v7+8 align 3
  v11 = add.i64 v9, v10
  v12 = add.i64 v5, v3
  v13 = icmp.ult v12, v4
  br v13, b1(v12, v11), b2
b2:
  ret v11
)",
        NO_LOOPS,
    );
    let t = text_of(&a, "slotpair");
    // The counter keeps the exit test, counted down to 0 (`lu::down_counts`).
    assert(t.contains("+16") && t.contains("sub.i64") && t.contains("icmp.ne"), t.as_str());
    let five: []u64 = [5];
    same_outcome(&b, &a, "slotpair", five, 40, false);
}

// A loop of several blocks whose counter indexes a base in its first block for two accesses carries a
// pointer too: the first block's accesses read it and step it, and the block that jumps back passes the
// stepped pointer; the counter keeps the exit test. Each count returns as before.
@test
fn a_loop_of_several_blocks_steps_its_first_blocks_pointer() {
    let src = M"(lir ptr 8
sym @sum2 fn global noinline
sym @drive fn global
fn @sum2
  sig (ptr, i64, ptr) -> i64
b0(v0: ptr, v1: i64, v2: ptr):
  v3 = iconst.i64 0
  v4 = iconst.i64 2
  v5 = iconst.i64 1
  v6 = icmp.ult v3, v1
  br v6, b1(v3, v3), b4(v3)
b1(v7: i64, v8: i64):
  v9 = ptradd v0, v7 * 8
  v10 = load.i64 v9 align 3
  v11 = load.i64 v9+8 align 3
  v12 = add.i64 v10, v11
  v13 = add.i64 v8, v12
  v14 = and.i64 v12, v5
  v15 = icmp.ne v14, v3
  br v15, b2, b3
b2:
  store v13, v2 align 3
  jmp b3
b3:
  v16 = add.i64 v7, v4
  v17 = icmp.ult v16, v1
  br v17, b1(v16, v13), b4(v13)
b4(v18: i64):
  ret v18
fn @drive
  sig (i64) -> i64
  slot s0 size 128 align 3
  slot s1 size 8 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 16
  v6 = iconst.i64 3
  store v3, v2 align 3
  jmp b1(v3)
b1(v7: i64):
  v8 = icmp.ult v7, v5
  br v8, b2, b3
b2:
  v9 = mul.i64 v7, v6
  v10 = add.i64 v9, v4
  v11 = ptradd v1, v7 * 8
  store v10, v11 align 3
  v12 = add.i64 v7, v4
  jmp b1(v12)
b3:
  v13 = call.i64 @sum2(v1, v0, v2) : (ptr, i64, ptr) -> i64
  v14 = load.i64 v2 align 3
  v15 = iconst.i64 20
  v16 = shl.i64 v14, v15
  v17 = xor.i64 v13, v16
  ret v17
)";
    let (b, a) = optimized_stepping(src, NO_LOOPS);
    let t = text_of(&a, "sum2");
    assert(t.contains(": ptr)") && !t.contains("* 8"), t.as_str());
    for n in [0u64, 1, 2, 3, 8, 15, 16] {
        let args: []u64 = [n];
        same_as(&b, &a, "drive", args);
    }
}

// A loop of one block whose counter indexes a base with one scale for two or more accesses carries a
// pointer to the last access or pair instead, stepped before the back edge: `pairs` (a pair of loads, a
// counter that only meets its bound, which the pointer's exit test then takes, and goes), `spread` (two
// accesses 16 bytes apart, a counter the sum reads, which stays), `down` (a counter that steps down, its
// exit test on the counter itself), `sum` (one load, a counter that only meets its bound: the pointer
// takes its exit test). `fill`'s one store, through a counter its value reads, keeps its indexed address.
@test
fn counted_addresses_become_stepped_pointers() {
    let src = M"(lir ptr 8
sym @fill fn global noinline
sym @pairs fn global noinline
sym @spread fn global noinline
sym @down fn global noinline
sym @sum fn global noinline
sym @drive fn global
fn @fill
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.eq v1, v2
  br v3, b2, b1(v2)
b1(v4: i64):
  v5 = iconst.i64 7
  v6 = mul.i64 v4, v5
  v7 = iconst.i64 3
  v8 = add.i64 v6, v7
  v9 = ptradd v0, v4 * 8
  store v8, v9 align 3
  v10 = iconst.i64 1
  v11 = add.i64 v4, v10
  v12 = icmp.ult v11, v1
  br v12, b1(v11), b2
b2:
  ret
fn @pairs
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.eq v1, v2
  br v3, b2(v2), b1(v2, v2)
b1(v4: i64, v5: i64):
  v6 = ptradd v0, v4 * 16
  v7 = load.i64 v6 align 3
  v8 = load.i64 v6+8 align 3
  v9 = mul.i64 v7, v8
  v10 = add.i64 v5, v9
  v11 = iconst.i64 1
  v12 = add.i64 v4, v11
  v13 = icmp.ne v12, v1
  br v13, b1(v12, v10), b2(v10)
b2(v14: i64):
  ret v14
fn @spread
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.eq v1, v2
  br v3, b2(v2), b1(v2, v2)
b1(v4: i64, v5: i64):
  v6 = ptradd v0, v4 * 8
  v7 = load.i64 v6 align 3
  v8 = load.i64 v6+16 align 3
  v9 = sub.i64 v8, v7
  v10 = mul.i64 v9, v4
  v11 = add.i64 v5, v10
  v12 = iconst.i64 1
  v13 = add.i64 v4, v12
  v14 = icmp.ult v13, v1
  br v14, b1(v13, v11), b2(v11)
b2(v15: i64):
  ret v15
fn @down
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 1
  v3 = sub.i64 v1, v2
  v4 = iconst.i64 0
  jmp b1(v3, v4)
b1(v5: i64, v6: i64):
  v7 = ptradd v0, v5 * 16
  v8 = load.i64 v7 align 3
  v9 = load.i64 v7+8 align 3
  v10 = mul.i64 v8, v6
  v11 = add.i64 v10, v9
  v12 = sub.i64 v5, v2
  v13 = icmp.ne v5, v4
  br v13, b1(v12, v11), b2(v11)
b2(v14: i64):
  ret v14
fn @sum
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.eq v1, v2
  br v3, b2(v2), b1(v2, v2)
b1(v4: i64, v5: i64):
  v6 = ptradd v0, v4 * 8
  v7 = load.i64 v6 align 3
  v8 = add.i64 v5, v7
  v9 = iconst.i64 1
  v10 = add.i64 v4, v9
  v11 = icmp.ult v10, v1
  br v11, b1(v10, v8), b2(v8)
b2(v12: i64):
  ret v12
fn @drive
  sig (i64) -> i64
  slot s0 size 1024 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 128
  call @fill(v1, v2) : (ptr, i64) -> void
  v3 = call.i64 @pairs(v1, v0) : (ptr, i64) -> i64
  v4 = call.i64 @spread(v1, v0) : (ptr, i64) -> i64
  v5 = call.i64 @down(v1, v0) : (ptr, i64) -> i64
  v6 = iconst.i64 3
  v7 = mul.i64 v4, v6
  v8 = add.i64 v3, v7
  v9 = iconst.i64 5
  v10 = mul.i64 v5, v9
  v11 = add.i64 v8, v10
  v12 = call.i64 @sum(v1, v0) : (ptr, i64) -> i64
  v13 = iconst.i64 7
  v14 = mul.i64 v12, v13
  v15 = add.i64 v11, v14
  ret v15
)";
    let (b, a) = optimized_stepping(src, NO_LOOPS);
    let tf = text_of(&a, "fill");
    let tp = text_of(&a, "pairs");
    let ts = text_of(&a, "spread");
    let td = text_of(&a, "down");
    // A loop parameter that is a pointer; the counters `pairs` dropped and `spread` kept.
    assert(!tf.contains("ptr):") && tf.contains(" * 8"), tf.as_str());
    assert(tp.contains("ptr):") && count(&tp, "add.i64") == 1 && tp.contains("+16\n"), tp.as_str());
    assert(ts.contains("ptr):") && count(&ts, "add.i64") == 2 && ts.contains("-16 align"), ts.as_str());
    assert(td.contains("ptr):") && td.contains("-16\n"), td.as_str());
    let tu = text_of(&a, "sum");
    assert(tu.contains("ptr):") && count(&tu, "add.i64") == 1 && tu.contains("+8\n"), tu.as_str());
    let ns: [u64; 5] = [1, 2, 5, 31, 63];
    for k in 0..5usize {
        let args: []u64 = [unsafe ns[k]];
        same_as(&b, &a, "drive", args);
    }
}

// A u32 counter tested through its extension against a 64-bit bound, `while (i as usize) < n`: where `n`
// fits the counter (`n <=u 4294967295`) a copy tests `i <u trunc(n)` (`narrow_head`), which vectorizes;
// the loop as it was runs where it does not. Each count runs as before.
@test
fn a_narrow_counter_against_a_wide_bound_vectorizes_in_a_copy() {
    let src = M"(lir ptr 8
sym @twice fn global noinline
sym @drive fn global
fn @twice
  sig (ptr, i64) -> void
  ref p0 512 noalias
b0(v0: ptr, v1: i64):
  v2 = iconst.i32 0
  v3 = iconst.i32 1
  jmp b1(v2)
b1(v4: i32):
  v5 = zext.i64 v4
  v6 = icmp.ult v5, v1
  br v6, b2, b3
b2:
  v7 = add.i32 v4, v4
  v8 = ptradd v0, v5 * 4
  store v7, v8 align 2
  v9 = add.i32 v4, v3
  jmp b1(v9)
b3:
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 512 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 128
  call @twice(v1, v0) : (ptr, i64) -> void
  jmp b1(v2, v2)
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v0
  br v7, b2, b3
b2:
  v8 = ptradd v1, v5 * 4
  v9 = load.i32 v8 align 2
  v10 = sext.i64 v9
  v11 = mul.i64 v6, v4
  v12 = add.i64 v11, v10
  v13 = add.i64 v5, v3
  jmp b1(v13, v12)
b3:
  ret v6
)";
    let (b, a) = optimized_for(
        src,
        lu::Budgets {
            peel: 0,
            partial: 0,
            version: 200,
            version_checks: u32::MAX,
            unswitch: 0,
            rotate: 0,
            vector: 2,
            interleave: 2,
            fin: 0,
        },
        16,
        VOPS_ALL,
    );
    let t = text_of(&a, "twice");
    assert(t.contains("4294967295") && t.contains("add.v4i32"), t.as_str());
    let ns: [u64; 6] = [0, 1, 3, 4, 37, 128];
    for k in 0..6usize {
        let args: []u64 = [unsafe ns[k]];
        same_as(&b, &a, "drive", args);
    }
}

// A counter that steps by a power of 2 vectorizes: through `base + i * size` its loads read every k-th
// element (`vunzip`), and through a byte offset stepping by the element's size they read in a row. The
// vectors run the iterations below the bound, the loop the rest. Each count runs as before.
@test
fn a_counter_stepping_by_k_vectorizes() {
    let src = M"(lir ptr 8
sym @evens fn global noinline
sym @words fn global noinline
sym @drive fn global
fn @evens
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 2
  v4 = iconst.i32 0
  jmp b1(v2, v4)
b1(v5: i64, v6: i32):
  v7 = icmp.ult v5, v1
  br v7, b2, b3
b2:
  v8 = ptradd v0, v5 * 4
  v9 = load.i32 v8 align 2
  v10 = add.i32 v6, v9
  v11 = add.i64 v5, v3
  jmp b1(v11, v10)
b3:
  ret v6
fn @words
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 4
  v5 = iconst.i32 3
  jmp b1(v3)
b1(v6: i64):
  v7 = icmp.ult v6, v2
  br v7, b2, b3
b2:
  v8 = ptradd v1, v6 * 1
  v9 = load.i32 v8 align 2
  v10 = mul.i32 v9, v5
  v11 = ptradd v0, v6 * 1
  store v10, v11 align 2
  v12 = add.i64 v6, v4
  jmp b1(v12)
b3:
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 256 align 3
  slot s1 size 260 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 65
  v6 = iconst.i32 7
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
  v13 = call.i32 @evens(v2, v0) : (ptr, i64) -> i32
  v14 = iconst.i64 2
  v15 = shl.i64 v0, v14
  call @words(v1, v2, v15) : (ptr, ptr, i64) -> void
  v16 = sext.i64 v13
  jmp b4(v3, v16)
b4(v17: i64, v18: i64):
  v19 = icmp.ult v17, v0
  br v19, b5, b6
b5:
  v20 = ptradd v1, v17 * 4
  v21 = load.i32 v20 align 2
  v22 = sext.i64 v21
  v23 = mul.i64 v22, v17
  v24 = add.i64 v18, v23
  v25 = add.i64 v17, v4
  jmp b4(v25, v24)
b6:
  ret v18
)";
    let (b, a) = optimized(src, VECTOR);
    let e = text_of(&a, "evens");
    assert(e.contains("vunzip.v4i32") && e.contains("add.v4i32"), e.as_str());
    let w = text_of(&a, "words");
    assert(w.contains("mul.v4i32"), w.as_str());
    let lens: [u64; 7] = [0, 1, 2, 9, 16, 33, 64];
    for k in 0..7usize {
        let args: []u64 = [unsafe lens[k]];
        same_as(&b, &a, "drive", args);
    }
}

// A loop whose header tests a counter carries a pointer the body steps by the element size: the pointer is
// its start plus the iterations done times that size, and a counter down to 0 counts up, so the loop
// vectorizes (a tail recursion over a slice); a pointer the exit reads stays carried.
@test
fn pointers_stepped_with_a_counter_index_the_loop() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @w data global
sym @down fn global
sym @up fn global
sym @kept fn global
fn @down
  sig (i64) -> i32
b0(v0: i64):
  v1 = symaddr @w
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i32 0
  jmp b1(v1, v0, v4)
b1(v5: ptr, v6: i64, v7: i32):
  v8 = icmp.ne v6, v2
  br v8, b2, b3
b2:
  v9 = load.i32 v5 align 2
  v10 = add.i32 v7, v9
  v11 = ptradd v5+4
  v12 = sub.i64 v6, v3
  jmp b1(v11, v12, v10)
b3:
  ret v7
fn @up
  sig (i64) -> i32
b0(v0: i64):
  v1 = symaddr @w
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i32 0
  jmp b1(v1, v2, v4)
b1(v5: ptr, v6: i64, v7: i32):
  v8 = icmp.ult v6, v0
  br v8, b2, b3
b2:
  v9 = load.i32 v5 align 2
  v10 = add.i32 v7, v9
  v11 = ptradd v5+4
  v12 = add.i64 v6, v3
  jmp b1(v11, v12, v10)
b3:
  ret v7
fn @kept
  sig (i64) -> i64
b0(v0: i64):
  v1 = symaddr @w
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jmp b1(v1, v0)
b1(v4: ptr, v5: i64):
  v6 = icmp.ne v5, v2
  br v6, b2, b3
b2:
  v7 = ptradd v4+4
  v8 = sub.i64 v5, v3
  jmp b1(v7, v8)
b3:
  v9 = ptrtoint.i64 v4
  v10 = ptrtoint.i64 v1
  v11 = sub.i64 v9, v10
  ret v11
data @w size 100 align 2 bytes 0100000002000000030000000400000005000000060000000700000008000000090000000a0000000b0000000c0000000d0000000e0000000f00000010000000110000001200000013000000140000001500000016000000170000001800000019000000
)",
        VECTOR,
    );
    let d = text_of(&a, "down");
    assert(d.contains("v4i32"), d.as_str());
    let u = text_of(&a, "up");
    assert(u.contains("v4i32"), u.as_str());
    let ns: [u64; 4] = [0, 3, 17, 25];
    let sums: [u64; 4] = [0, 6, 153, 325];
    for q in 0..4 {
        let x: []u64 = [ns[q]];
        same_outcome(&b, &a, "down", x, sums[q], false);
        same_outcome(&b, &a, "up", x, sums[q], false);
        same_outcome(&b, &a, "kept", x, 4 * ns[q], false);
    }
}

// A counter stepping by a power of 2 is a lane value too (`vector_ctr`: its lanes `i + k * step`): sums of
// every 2nd element combined with the counter's truncation, and with the counter itself from 1.
const STEPPED: str = M"(lir ptr 8
sym @two fn global noinline
sym @four fn global noinline
sym @drive fn global
fn @two
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 2
  v4 = iconst.i32 0
  jmp b1(v2, v4)
b1(v5: i64, v6: i32):
  v7 = icmp.ult v5, v1
  br v7, b2, b3
b2:
  v8 = ptradd v0, v5 * 4
  v9 = load.i32 v8 align 2
  v10 = trunc.i32 v5
  v11 = xor.i32 v9, v10
  v12 = add.i32 v6, v11
  v13 = add.i64 v5, v3
  jmp b1(v13, v12)
b3:
  ret v6
fn @four
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 1
  v3 = iconst.i64 2
  v4 = iconst.i64 0
  jmp b1(v2, v4)
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v1
  br v7, b2, b3
b2:
  v8 = ptradd v0, v5 * 8
  v9 = load.i64 v8 align 3
  v10 = xor.i64 v9, v5
  v11 = add.i64 v6, v10
  v12 = add.i64 v5, v3
  jmp b1(v12, v11)
b3:
  ret v6
fn @drive
  sig (i64) -> i64
  slot s0 size 1024 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 128
  v5 = iconst.i64 -7046029254386353131
  jmp b1(v2)
b1(v6: i64):
  v7 = icmp.ult v6, v4
  br v7, b2, b3
b2:
  v8 = mul.i64 v6, v5
  v9 = ptradd v1, v6 * 8
  store v8, v9 align 3
  v10 = add.i64 v6, v3
  jmp b1(v10)
b3:
  v11 = call.i32 @two(v1, v0) : (ptr, i64) -> i32
  v12 = call.i64 @four(v1, v0) : (ptr, i64) -> i64
  v13 = sext.i64 v11
  v14 = iconst.i64 17
  v15 = shl.i64 v12, v14
  v16 = xor.i64 v13, v15
  ret v16
)";

@test
fn a_counter_stepping_by_a_power_of_two_is_a_lane_value() {
    let (b, a) = optimized(STEPPED, VECTOR);
    let t = text_of(&a, "two");
    assert(t.contains("vunzip.v4i32") && t.contains("xor.v4i32"), t.as_str());
    let f = text_of(&a, "four");
    assert(f.contains("xor.v2i64") && f.contains("reduce_add"), f.as_str());
    let lens: [u64; 10] = [0, 1, 2, 3, 8, 9, 16, 17, 33, 128];
    for k in 0..10usize {
        let args: []u64 = [unsafe lens[k]];
        same_as(&b, &a, "drive", args);
    }
}

// A value stepping by a constant beside the counter (an induction, `j += k`) is a lane value: its value
// at the counter's iteration plus each lane's iterations times the step (`ind_at`, `vector_ramp`), and
// the loop that runs the rest starts from its value where the vectors stop: before and after its update,
// stepping down, wrapping, and with the counter stepping by 2.
const INDUCTIONS: str = M"(lir ptr 8
sym @up fn global noinline
sym @down fn global noinline
sym @every2 fn global noinline
sym @drive fn global
fn @up
  sig (ptr, ptr, i64, i32) -> i32
b0(v0: ptr, v1: ptr, v2: i64, v3: i32):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i32 3
  jmp b1(v4, v3)
b1(v7: i64, v8: i32):
  v9 = icmp.ult v7, v2
  br v9, b2, b3
b2:
  v10 = ptradd v1, v7 * 4
  v11 = load.i32 v10 align 2
  v12 = xor.i32 v11, v8
  v13 = ptradd v0, v7 * 4
  store v12, v13 align 2
  v14 = add.i32 v8, v6
  v15 = add.i64 v7, v5
  jmp b1(v15, v14)
b3:
  ret v8
fn @down
  sig (ptr, i64) -> i16
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i16 7
  v5 = iconst.i16 -32760
  jmp b1(v2, v5)
b1(v6: i64, v7: i16):
  v8 = icmp.ult v6, v1
  br v8, b2, b3
b2:
  v9 = sub.i16 v7, v4
  v10 = ptradd v0, v6 * 2
  store v9, v10 align 1
  v11 = add.i64 v6, v3
  jmp b1(v11, v9)
b3:
  ret v7
fn @every2
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 2
  v4 = iconst.i32 0
  v5 = iconst.i32 5
  v6 = iconst.i32 1000
  jmp b1(v2, v4, v6)
b1(v7: i64, v8: i32, v9: i32):
  v10 = icmp.ult v7, v1
  br v10, b2, b3
b2:
  v11 = ptradd v0, v7 * 4
  v12 = load.i32 v11 align 2
  v13 = xor.i32 v12, v9
  v14 = add.i32 v8, v13
  v15 = add.i32 v9, v5
  v16 = add.i64 v7, v3
  jmp b1(v16, v14, v15)
b3:
  v17 = xor.i32 v8, v9
  ret v17
fn @drive
  sig (i64, i32) -> i64
  slot s0 size 512 align 3
  slot s1 size 512 align 3
  slot s2 size 256 align 3
b0(v0: i64, v1: i32):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = slotaddr s2
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  v7 = iconst.i64 128
  v8 = iconst.i32 -1640531535
  jmp b1(v5)
b1(v9: i64):
  v10 = icmp.ult v9, v7
  br v10, b2, b3
b2:
  v11 = trunc.i32 v9
  v12 = mul.i32 v11, v8
  v13 = ptradd v2, v9 * 4
  store v12, v13 align 2
  v14 = add.i64 v9, v6
  jmp b1(v14)
b3:
  v15 = call.i32 @up(v3, v2, v0, v1) : (ptr, ptr, i64, i32) -> i32
  v16 = call.i16 @down(v4, v0) : (ptr, i64) -> i16
  v17 = call.i32 @every2(v2, v0) : (ptr, i64) -> i32
  v18 = sext.i64 v15
  v19 = zext.i64 v16
  v20 = iconst.i64 32
  v21 = shl.i64 v19, v20
  v22 = xor.i64 v18, v21
  v23 = sext.i64 v17
  v24 = iconst.i64 11
  v25 = shl.i64 v23, v24
  v26 = xor.i64 v22, v25
  jmp b4(v5, v26)
b4(v27: i64, v28: i64):
  v29 = icmp.ult v27, v7
  br v29, b5, b6
b5:
  v30 = ptradd v3, v27 * 4
  v31 = load.i32 v30 align 2
  v32 = ptradd v4, v27 * 2
  v33 = load.i16 v32 align 1
  v34 = sext.i64 v31
  v35 = zext.i64 v33
  v36 = iconst.i64 1000003
  v37 = mul.i64 v28, v36
  v38 = xor.i64 v37, v34
  v39 = xor.i64 v38, v35
  v40 = add.i64 v27, v6
  jmp b4(v40, v39)
b6:
  ret v28
)";

@test
fn inductions_beside_the_counter_vectorize() {
    let (b, a) = optimized(INDUCTIONS, VECTOR);
    let u = text_of(&a, "up");
    assert(u.contains("xor.v4i32") && u.contains("splat.v4i32"), u.as_str());
    let d = text_of(&a, "down");
    assert(d.contains("v8i16"), d.as_str());
    let e = text_of(&a, "every2");
    assert(e.contains("vunzip.v4i32") && e.contains("reduce_add"), e.as_str());
    let lens: [u64; 10] = [0, 1, 2, 3, 8, 9, 16, 17, 33, 128];
    let starts: [u64; 3] = [0, 0x7FFFFFFF, 0xFFFFFFF0];
    for k in 0..10usize {
        for q in 0..3usize {
            let args: []u64 = [unsafe lens[k], unsafe starts[q]];
            same_as(&b, &a, "drive", args);
        }
    }
}

// An induction that steps by a parameter, `a[i] = j; j -= k`: its lanes from the counter's iterations
// times `k`, the lane offsets built from `k` per bit of the lane index (`vector_ramp_by`). Each count and
// step gives the elements it gave.
@test
fn an_induction_by_a_value_from_before_the_loop_vectorizes() {
    let src = M"(lir ptr 8
sym @ramp fn global noinline
sym @drive fn global
fn @ramp
  sig (ptr, i64, i32) -> void
  ref p0 512 noalias
b0(v0: ptr, v1: i64, v2: i32):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 11
  jmp b1(v3, v5)
b1(v6: i64, v7: i32):
  v8 = icmp.ult v6, v1
  br v8, b2, b3
b2:
  v9 = ptradd v0, v6 * 4
  store v7, v9 align 2
  v10 = sub.i32 v7, v2
  v11 = add.i64 v6, v4
  jmp b1(v11, v10)
b3:
  ret
fn @drive
  sig (i64, i64) -> i64
  slot s0 size 512 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 131
  v6 = trunc.i32 v1
  call @ramp(v2, v0, v6) : (ptr, i64, i32) -> void
  jmp b1(v3, v3)
b1(v7: i64, v8: i64):
  v9 = icmp.ult v7, v0
  br v9, b2, b3
b2:
  v10 = ptradd v2, v7 * 4
  v11 = load.i32 v10 align 2
  v12 = sext.i64 v11
  v13 = mul.i64 v8, v5
  v14 = add.i64 v13, v12
  v15 = add.i64 v7, v4
  jmp b1(v15, v14)
b3:
  ret v8
)";
    let (b, a) = optimized_for(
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
    );
    let t = text_of(&a, "ramp");
    assert(t.contains("splat.v4i32"), t.as_str());
    let ns: [u64; 6] = [0, 1, 4, 7, 8, 37];
    let ks: [u64; 4] = [0, 3, 0xFFFFFFFB, 0x7FFFFFFF];
    for k in 0..6usize {
        for q in 0..4usize {
            let args: []u64 = [unsafe ns[k], unsafe ks[q]];
            same_as(&b, &a, "drive", args);
        }
    }
}

// A counter that counts down and whose next value the body reads (`i -= 1; c[i] = 3 * i`) vectorizes: the
// lanes, in the elements' order, the counter's from copy c's lowest up (`vector_ctr`), stepped. A truncated
// next value counts in its own lanes (`vector_ind`), a 64-bit one in the counter's (`vstepv`). Each count
// runs as before.
@test
fn a_counter_counting_down_is_a_lane_value() {
    let src = M"(lir ptr 8
sym @down fn global noinline
sym @down64 fn global noinline
sym @drive fn global
fn @down
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i32 3
  jmp b1(v1)
b1(v5: i64):
  v6 = icmp.ne v5, v2
  br v6, b2, b3
b2:
  v7 = sub.i64 v5, v3
  v8 = trunc.i32 v7
  v9 = mul.i32 v8, v4
  v10 = ptradd v0, v7 * 4
  store v9, v10 align 2
  jmp b1(v7)
b3:
  ret
fn @down64
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 5
  jmp b1(v1)
b1(v5: i64):
  v6 = icmp.ne v5, v2
  br v6, b2, b3
b2:
  v7 = sub.i64 v5, v3
  v8 = xor.i64 v7, v4
  v9 = ptradd v0, v7 * 8
  store v8, v9 align 3
  jmp b1(v7)
b3:
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 1024 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  call @down64(v1, v0) : (ptr, i64) -> void
  call @down(v1, v0) : (ptr, i64) -> void
  v4 = iconst.i64 1000003
  jmp b1(v2, v2)
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v0
  br v7, b2, b3
b2:
  v8 = ptradd v1, v5 * 4
  v9 = load.i32 v8 align 2
  v10 = sext.i64 v9
  v11 = mul.i64 v6, v4
  v12 = xor.i64 v11, v10
  v13 = add.i64 v5, v3
  jmp b1(v13, v12)
b3:
  ret v6
)";
    let (b, a) = optimized_for(src, VECTOR, 16, VOPS_ALL);
    let d = text_of(&a, "down");
    assert(d.contains("mul.v4i32") && d.contains("sub.v4i32"), d.as_str());
    let e = text_of(&a, "down64");
    assert(e.contains("xor.v2i64") && e.contains("sub.v2i64"), e.as_str());
    let lens: [u64; 7] = [0, 1, 2, 5, 8, 17, 128];
    for k in 0..7usize {
        let args: []u64 = [unsafe lens[k]];
        same_as(&b, &a, "drive", args);
    }
    let args: []u64 = [127];
    same_as(&b, &a, "drive", args);
}

// `while p < end`, `while end > p` and `while p != end`: loops that step pointers and no counter take one
// and vectorize: an end the pointer reaches by whole elements (`p + n`), an end some bytes past the start
// that are no whole number of elements, a start past the end, which runs no iteration (also an end
// `p + m` with `m` negative), and a search that leaves with the pointer at the match.
@test
fn loops_that_step_pointers_take_a_counter_and_vectorize() {
    let src = M"(lir ptr 8
sym @psum fn global noinline
sym @pxor fn global noinline
sym @pbytes fn global noinline
sym @pnear fn global noinline
sym @pfind fn global noinline
sym @drive fn global
fn @psum
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = iconst.i32 0
  v3 = ptradd v0, v1 * 4 inbounds
  jmp b1(v0, v2)
b1(v4: ptr, v5: i32):
  v6 = icmp.ult v4, v3
  br v6, b2, b3
b2:
  v7 = load.i32 v4 align 2
  v8 = add.i32 v5, v7
  v9 = ptradd v4+4 inbounds
  jmp b1(v9, v8)
b3:
  ret v5
fn @pxor
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = ptradd v0, v2 * 4 inbounds
  v4 = iconst.i32 1365
  jmp b1(v0, v1)
b1(v5: ptr, v6: ptr):
  v7 = icmp.ne v5, v3
  br v7, b2, b3
b2:
  v8 = load.i32 v6 align 2
  v9 = xor.i32 v8, v4
  store v9, v5 align 2
  v10 = ptradd v5+4 inbounds
  v11 = ptradd v6+4 inbounds
  jmp b1(v10, v11)
b3:
  ret
fn @pbytes
  sig (ptr, i64, i64) -> i32
b0(v0: ptr, v1: i64, v2: i64):
  v3 = iconst.i32 0
  v4 = ptradd v0, v1 * 4 inbounds
  v5 = ptradd v0, v2 * 1 inbounds
  jmp b1(v4, v3)
b1(v6: ptr, v7: i32):
  v8 = icmp.ugt v5, v6
  br v8, b2, b3
b2:
  v9 = load.i32 v6 align 2
  v10 = add.i32 v7, v9
  v11 = ptradd v6+4 inbounds
  jmp b1(v11, v10)
b3:
  ret v7
fn @pnear
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = iconst.i32 0
  v3 = ptradd v0, v1 * 2+2 inbounds
  jmp b1(v0, v2)
b1(v4: ptr, v5: i32):
  v6 = icmp.ult v4, v3
  br v6, b2, b3
b2:
  v7 = load.i32 v4 align 2
  v8 = xor.i32 v5, v7
  v9 = ptradd v4+4 inbounds
  jmp b1(v9, v8)
b3:
  ret v5
fn @pfind
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0, i32) -> i64
b0(v0: ptr, v1: i32):
  v2 = load.ptr v0 align 3
  v3 = load.i64 v0+8 align 3
  v4 = ptradd v2, v3 * 4 inbounds
  v5 = iconst.i64 2
  v6 = iconst.i64 -1
  jmp b1(v2)
b1(v7: ptr):
  v8 = icmp.ult v7, v4
  br v8, b2, b5
b2:
  v9 = load.i32 v7 align 2
  v10 = icmp.eq v9, v1
  br v10, b4, b3
b3:
  v11 = ptradd v7+4 inbounds
  jmp b1(v11)
b4:
  v12 = ptrtoint.i64 v7
  v13 = ptrtoint.i64 v2
  v14 = sub.i64 v12, v13
  v15 = lshr.i64 v14, v5
  ret v15
b5:
  ret v6
fn @drive
  sig (i64) -> i64
  slot s0 size 1024 align 3
  slot s1 size 1024 align 3
  slot s2 size 16 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 256
  v6 = iconst.i64 9
  v7 = iconst.i64 4
  v8 = iconst.i64 7
  v9 = iconst.i64 3
  jmp b1(v3)
b1(v10: i64):
  v11 = icmp.ult v10, v5
  br v11, b2, b3
b2:
  v12 = mul.i64 v10, v8
  v13 = urem.i64 v12, v6
  v14 = sub.i64 v13, v7
  v15 = trunc.i32 v14
  v16 = ptradd v1, v10 * 4
  store v15, v16 align 2
  v17 = add.i64 v10, v4
  jmp b1(v17)
b3:
  v18 = call.i32 @psum(v1, v0) : (ptr, i64) -> i32
  call @pxor(v2, v1, v0) : (ptr, ptr, i64) -> void
  v19 = call.i32 @psum(v2, v0) : (ptr, i64) -> i32
  v20 = urem.i64 v0, v8
  v21 = mul.i64 v0, v7
  v22 = urem.i64 v0, v9
  v23 = sub.i64 v21, v22
  v24 = call.i32 @pbytes(v1, v20, v23) : (ptr, i64, i64) -> i32
  v25 = zext.i64 v18
  v26 = zext.i64 v19
  v27 = zext.i64 v24
  v28 = mul.i64 v25, v8
  v29 = xor.i64 v28, v26
  v30 = mul.i64 v29, v8
  v31 = xor.i64 v30, v27
  v32 = trunc.i32 v20
  v33 = slotaddr s2
  store v1, v33 align 3
  store v0, v33+8 align 3
  v34 = call.i64 @pfind(v33, v32) : (ptr, i32) -> i64
  v35 = mul.i64 v31, v8
  v36 = xor.i64 v35, v34
  v37 = ptradd v1+16
  v38 = iconst.i64 -2
  v39 = call.i32 @psum(v37, v38) : (ptr, i64) -> i32
  v40 = zext.i64 v39
  v41 = mul.i64 v36, v8
  v42 = xor.i64 v41, v40
  v43 = iconst.i64 2
  v44 = mul.i64 v0, v43
  v45 = sub.i64 v44, v22
  v46 = call.i32 @pnear(v1, v45) : (ptr, i64) -> i32
  v47 = zext.i64 v46
  v48 = mul.i64 v42, v8
  v49 = xor.i64 v48, v47
  ret v49
)";
    let (b, a) = optimized_for(src, VECTOR, 16, VOPS_ALL);
    for f in ["psum", "pxor", "pbytes", "pfind", "pnear"] {
        let t = text_of(&a, f);
        assert(t.contains("load.v4i32"), t.as_str());
    }
    for n in 0..90u64 {
        let args: []u64 = [n];
        same_as(&b, &a, "drive", args);
    }
}

// `while p > begin { p -= 1; .. }` and `while p != begin`: loops that step pointers down take a counter
// down to 0 and vectorize: a sum from `begin + n`, a copy through two pointers stepping down, and a start
// some bytes from an unrelated base, which may lie below `begin` (no iteration) or not a whole number of
// elements above it.
@test
fn loops_that_step_pointers_down_take_a_counter_and_vectorize() {
    let src = M"(lir ptr 8
sym @dsum fn global noinline
sym @dcopy fn global noinline
sym @dgen fn global noinline
sym @drive fn global
fn @dsum
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = iconst.i32 0
  v3 = ptradd v0, v1 * 4 inbounds
  jmp b1(v3, v2)
b1(v4: ptr, v5: i32):
  v6 = icmp.ugt v4, v0
  br v6, b2, b3
b2:
  v7 = ptradd v4-4 inbounds
  v8 = load.i32 v7 align 2
  v9 = add.i32 v5, v8
  jmp b1(v7, v9)
b3:
  ret v5
fn @dcopy
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = ptradd v0, v2 * 4 inbounds
  v4 = ptradd v1, v2 * 4 inbounds
  v5 = iconst.i32 1365
  jmp b1(v3, v4)
b1(v6: ptr, v7: ptr):
  v8 = icmp.ne v6, v0
  br v8, b2, b3
b2:
  v9 = ptradd v6-4 inbounds
  v10 = ptradd v7-4 inbounds
  v11 = load.i32 v10 align 2
  v12 = xor.i32 v11, v5
  store v12, v9 align 2
  jmp b1(v9, v10)
b3:
  ret
fn @dgen
  sig (ptr, i64, i64) -> i32
b0(v0: ptr, v1: i64, v2: i64):
  v3 = iconst.i32 0
  v4 = ptradd v0, v1 * 1 inbounds
  v5 = ptradd v0, v2 * 4+8 inbounds
  jmp b1(v4, v3)
b1(v6: ptr, v7: i32):
  v8 = icmp.ult v5, v6
  br v8, b2, b3
b2:
  v9 = ptradd v6-4 inbounds
  v10 = load.i32 v9 align 2
  v11 = xor.i32 v7, v10
  jmp b1(v9, v11)
b3:
  ret v7
fn @drive
  sig (i64) -> i64
  slot s0 size 1024 align 3
  slot s1 size 1024 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 256
  v6 = iconst.i64 9
  v7 = iconst.i64 4
  v8 = iconst.i64 7
  v9 = iconst.i64 3
  jmp b1(v3)
b1(v10: i64):
  v11 = icmp.ult v10, v5
  br v11, b2, b3
b2:
  v12 = mul.i64 v10, v8
  v13 = urem.i64 v12, v6
  v14 = sub.i64 v13, v7
  v15 = trunc.i32 v14
  v16 = ptradd v1, v10 * 4
  store v15, v16 align 2
  v17 = add.i64 v10, v4
  jmp b1(v17)
b3:
  v18 = call.i32 @dsum(v1, v0) : (ptr, i64) -> i32
  call @dcopy(v2, v1, v0) : (ptr, ptr, i64) -> void
  v19 = call.i32 @dsum(v2, v0) : (ptr, i64) -> i32
  v20 = mul.i64 v0, v7
  v21 = urem.i64 v0, v9
  v22 = add.i64 v20, v21
  v23 = urem.i64 v0, v6
  v24 = call.i32 @dgen(v1, v22, v23) : (ptr, i64, i64) -> i32
  v25 = zext.i64 v18
  v26 = zext.i64 v19
  v27 = zext.i64 v24
  v28 = mul.i64 v25, v8
  v29 = xor.i64 v28, v26
  v30 = mul.i64 v29, v8
  v31 = xor.i64 v30, v27
  ret v31
)";
    let (b, a) = optimized_for(src, VECTOR, 16, VOPS_ALL);
    for f in ["dsum", "dcopy", "dgen"] {
        let t = text_of(&a, f);
        assert(t.contains("load.v4i32"), t.as_str());
    }
    for n in 0..90u64 {
        let args: []u64 = [n];
        same_as(&b, &a, "drive", args);
    }
}

// A 32-bit counter that indexes memory extended is carried extended where that is free
// (`Package.wide_ivs`, `lu::wide_ivs`): the header's parameter is 64 bits wide, its 32-bit step reads its
// truncation, and the back edge passes the step's result extended; the sums are the same, by any stride.
@test
fn a_32_bit_counter_that_indexes_is_carried_extended() {
    let src = M"(lir ptr 8
sym @strided fn global
fn @strided
  sig (i32, i32) -> i64
  slot s0 size 64 align 3
b0(v0: i32, v1: i32):
  v2 = slotaddr s0
  v3 = iconst.i64 1
  store v3, v2 align 3
  v4 = iconst.i64 2
  store v4, v2+8 align 3
  v5 = iconst.i64 3
  store v5, v2+16 align 3
  v6 = iconst.i64 4
  store v6, v2+24 align 3
  v7 = iconst.i64 5
  store v7, v2+32 align 3
  v8 = iconst.i64 6
  store v8, v2+40 align 3
  v9 = iconst.i64 7
  store v9, v2+48 align 3
  v10 = iconst.i64 8
  store v10, v2+56 align 3
  v11 = iconst.i32 0
  v12 = iconst.i64 0
  v13 = icmp.ne v0, v11
  br v13, b1(v11, v12), b3
b1(v14: i32, v15: i64):
  v16 = zext.i64 v14
  v17 = ptradd v2, v16 * 8
  v18 = load.i64 v17 align 3
  v19 = add.i64 v15, v18
  v20 = add.i32 v14, v1
  v21 = icmp.ult v20, v0
  br v21, b1(v20, v19), b2(v19)
b2(v22: i64):
  ret v22
b3:
  ret v12
)";
    let (b, a) = optimized_flagged(src, NO_LOOPS, false, true);
    let t = text_of(&a, "strided");
    let at = t.as_str().find("\nb1(");
    let head = t.as_str().slice(at as usize, t.len());
    let params = head.slice(0, head.find(")") as usize);
    assert(at > 0 && t.as_str().contains("trunc.i32") && !params.contains("i32"), t.as_str());
    let cases: [u64; 10] = [0, 1, 8, 1, 8, 3, 5, 2, 7, 7];
    for c in 0..5 {
        let (n, k) = (cases[2 * c], cases[2 * c + 1]);
        let mut want: u64 = 0;
        let mut i: u64 = 0;
        while i < n {
            want += i + 1;
            i += k;
        }
        let args = cases[2 * c..2 * c + 2];
        same_outcome(&b, &a, "strided", args, want, false);
    }
}

// Signed countdown (`i >s 0`) and signed ascending loops with non-constant non-negative start (`start & mask`)
// vectorize cleanly and return exact results including for negative / zero counts.
@test
fn signed_countdown_and_nonneg_signed_start_vectorize() {
    let src = M"(lir ptr 8
sym @down_s fn global
sym @up_nonneg fn global
sym @drive fn global
fn @down_s
  sig (ptr, ptr, i64) -> void
  ref p0 0 noalias
  ref p1 0 noalias
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 5
  jmp b1(v2)
b1(v6: i64):
  v7 = icmp.sgt v6, v3
  br v7, b2, b3
b2:
  v8 = sub.i64 v6, v4
  v9 = ptradd v1, v8 * 4
  v10 = load.i32 v9 align 2
  v11 = add.i32 v10, v5
  v12 = ptradd v0, v8 * 4
  store v11, v12 align 2
  jmp b1(v8)
b3:
  ret
fn @up_nonneg
  sig (ptr, ptr, i64, i64) -> void
  ref p0 0 noalias
  ref p1 0 noalias
b0(v0: ptr, v1: ptr, v2: i64, v3: i64):
  v4 = iconst.i64 15
  v5 = and.i64 v2, v4
  v6 = iconst.i64 1
  v7 = iconst.i32 3
  jmp b1(v5)
b1(v8: i64):
  v9 = icmp.slt v8, v3
  br v9, b2, b3
b2:
  v10 = ptradd v1, v8 * 4
  v11 = load.i32 v10 align 2
  v12 = add.i32 v11, v7
  v13 = ptradd v0, v8 * 4
  store v12, v13 align 2
  v14 = add.i64 v8, v6
  jmp b1(v14)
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
  v10 = ptradd v3, v7 * 4
  store v9, v10 align 2
  v11 = iconst.i32 100
  v12 = ptradd v2, v7 * 4
  store v11, v12 align 2
  v13 = add.i64 v7, v5
  jmp b1(v13)
b3:
  call @down_s(v2, v3, v0) : (ptr, ptr, i64) -> void
  call @up_nonneg(v2, v3, v1, v6) : (ptr, ptr, i64, i64) -> void
  jmp b4(v4, v4)
b4(v14: i64, v15: i64):
  v16 = icmp.ult v14, v6
  br v16, b5, b6
b5:
  v17 = ptradd v2, v14 * 4
  v18 = load.i32 v17 align 2
  v19 = zext.i64 v18
  v20 = iconst.i64 17
  v21 = mul.i64 v15, v20
  v22 = add.i64 v21, v19
  v23 = add.i64 v14, v5
  jmp b4(v23, v22)
b6:
  ret v15
)";
    let (b, a) = optimized(src, VECTOR);
    let td = text_of(&a, "down_s");
    let tu = text_of(&a, "up_nonneg");
    assert(td.contains("add.v4i32"), td.as_str());
    assert(tu.contains("add.v4i32"), tu.as_str());
    for n in [0xFFFFFFFFFFFFFFFBu64, 0, 1, 3, 4, 15, 29] {
        for st in [0u64, 3, 12, 15] {
            let args: []u64 = [n, st];
            same_as(&b, &a, "drive", args);
        }
    }
}

// `j % u` over a unit-stepped induction variable with loop-invariant `u` is strength-reduced to
// increment-and-wrap and the `u == 0` guard is hoisted out of the loop while preserving zero-trip safety.
@test
fn gap4_strength_reduce_urem_and_hoist_div_zero() {
    let src = M"(lir ptr 8
sym @sum_rem_const fn global
sym @sum_rem fn global
fn @sum_rem_const
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 1
  v3 = iconst.i32 100
  jmp b1(v1, v1)
b1(v4: i32, v5: i32):
  v6 = icmp.ult v4, v3
  br v6, b2, b5(v5)
b2:
  v7 = icmp.eq v0, v1
  br v7, b4, b3
b3:
  v8 = urem.i32 v4, v0
  v9 = add.i32 v5, v8
  v10 = add.i32 v4, v2
  jmp b1(v10, v9)
b4: cold
  panic "div0"
b5(v11: i32):
  ret v11
fn @sum_rem
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = iconst.i32 1
  jmp b1(v2, v2)
b1(v4: i32, v5: i32):
  v6 = icmp.ult v4, v0
  br v6, b2, b5(v5)
b2:
  v7 = icmp.eq v1, v2
  br v7, b4, b3
b3:
  v8 = urem.i32 v4, v1
  v9 = add.i32 v5, v8
  v10 = add.i32 v4, v3
  jmp b1(v10, v9)
b4: cold
  panic "div0"
b5(v11: i32):
  ret v11
)";
    let bu = lu::Budgets {
        peel: 0,
        partial: 0,
        version: 0,
        version_checks: u32::MAX,
        unswitch: 50,
        rotate: 8,
        vector: 0,
        interleave: 0,
        fin: 1,
    };
    let (b, a) = optimized(src, bu);
    let tc = text_of(&a, "sum_rem_const");
    let td = text_of(&a, "sum_rem");
    // Strength reduction replaces loop-body `urem` with increment-and-wrap `select.i32` (at most one
    // preheader `urem`, never in the loop block `b1:`).
    assert(count(&tc, "select.i32") >= 1 && count(&tc, "urem.i32") <= 1, tc.as_str());
    assert(count(&td, "select.i32") >= 1 && count(&td, "urem.i32") <= 1, td.as_str());
    let b1c = tc.as_str().find("b1(");
    let b2c = tc.as_str().find("b2:");
    assert(b1c >= 0 && b2c > b1c && !tc.as_str().slice(b1c as usize, b2c as usize).contains("urem.i32"), tc.as_str());
    for u in [1u64, 7, 40, 100, 137] {
        let au: []u64 = [u];
        same_as(&b, &a, "sum_rem_const", au);
    }
    let bad0: []u64 = [0];
    same_outcome(&b, &a, "sum_rem_const", bad0, 0, true);
    let pairs: [](u64, u64) = [(0, 0), (0, 7), (1, 1), (10, 1), (100, 7), (250, 40), (17, 40)];
    for k in 0..pairs.len() {
        let args: []u64 = [pairs[k].0, pairs[k].1];
        same_as(&b, &a, "sum_rem", args);
    }
    let bad: []u64 = [5, 0];
    same_outcome(&b, &a, "sum_rem", bad, 0, true);
}

// L1+L2: outer-loop `memset 0` load folding (`outer_memset_val`), bounded unsigned `O_ADDO` overflow
// proof (`prove_bounded_addo`), and modular-step IV vectorization (`VK_MOD`, 4x interleave + 4-wide
// epilogue + scalar fallback), plus a negative test keeping `addo` when the initial value can overflow.
@test
fn outer_memset_bounded_addo_and_mod_iv_vectorized() {
    let src = M"(lir ptr 8
sym @mod_sum_safe fn global
sym @mod_sum_ovf fn global
fn @mod_sum_safe
  sig (i32) -> i32
  slot s0 size 32 align 4
b0(v0: i32):
  v1 = slotaddr s0
  v2 = iconst.i8 0
  v3 = iconst.i64 32
  memset v1, v2, v3
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i64 8
  v7 = iconst.i32 0
  v8 = iconst.i32 1
  v9 = iconst.i32 100
  jmp b1(v4)
b1(v10: i64):
  v11 = icmp.ult v10, v6
  br v11, b2, b6
b2:
  v12 = ptradd v1, v10 * 4
  jmp b3(v7)
b3(v13: i32):
  v14 = icmp.ult v13, v9
  br v14, b4, b5
b4:
  v15 = urem.i32 v13, v0
  v16 = load.i32 v12 align 2
  v17, v18 = addo.u.i32 v16, v15
  br v18, b7, b8
b5:
  v19 = add.i64 v10, v5
  jmp b1(v19)
b6:
  v20 = ptradd v1, v5 * 4
  v21 = load.i32 v20 align 2
  ret v21
b7: cold
  panic "ovf"
b8:
  store v17, v12 align 2
  v22 = add.i32 v13, v8
  jmp b3(v22)
fn @mod_sum_ovf
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = iconst.i32 1
  v4 = iconst.i32 100
  jmp b1(v2, v1)
b1(v5: i32, v6: i32):
  v7 = icmp.ult v5, v4
  br v7, b2, b4
b2:
  v8 = urem.i32 v5, v0
  v9, v10 = addo.u.i32 v6, v8
  br v10, b5, b3
b3:
  v11 = add.i32 v5, v3
  jmp b1(v11, v9)
b4:
  ret v6
b5: cold
  panic "ovf"
)";
    let (b, a) = optimized(src, VECTOR);
    let ts = text_of(&a, "mod_sum_safe");
    let to = text_of(&a, "mod_sum_ovf");
    // Safe nested loop folds outer memset load to 0, discharges `addo`, strength-reduces `urem`, and vectorizes `VK_MOD`.
    assert(count(&ts, "addo.") == 0, ts.as_str());
    assert(ts.contains("v4i32"), ts.as_str());
    // Unknown initial value keeps `addo` so overflow still traps.
    assert(count(&to, "addo.") >= 1, to.as_str());
    for u in [1u64, 2, 3, 4, 5, 15, 16, 17, 40, 100, 4294967280, 4294967295] {
        let a_s: []u64 = [u];
        same_as(&b, &a, "mod_sum_safe", a_s);
        let a_ok: []u64 = [u, 10];
        same_as(&b, &a, "mod_sum_ovf", a_ok);
    }
    let a_trap: []u64 = [40, 4294967290];
    same_outcome(&b, &a, "mod_sum_ovf", a_trap, 0, true);
}

// L2 Form 2: hand-written `rem = (rem + 1 == u) ? 0 : rem + 1` modular-step IV vectorizes and
// matches scalar evaluation across scalar, 4-wide epilogue, 16-wide main, and upper-bound regimes.
@test
fn mod_iv_form2_vectorized() {
    let src = M"(lir ptr 8
sym @mod_hand fn global
fn @mod_hand
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = iconst.i32 1
  jmp b1(v2, v2, v2)
b1(v4: i32, v5: i32, v6: i32):
  v7 = icmp.ult v4, v0
  br v7, b2, b3
b2:
  v8 = add.i32 v5, v6
  v9 = add.i32 v6, v3
  v10 = icmp.eq v9, v1
  v11 = select.i32 v10, v2, v9
  v12 = add.i32 v4, v3
  jmp b1(v12, v8, v11)
b3:
  ret v5
)";
    let (b, a) = optimized(src, VECTOR);
    let tf = text_of(&a, "mod_hand");
    assert(tf.contains("v4i32"), tf.as_str());
    for n in [0u64, 1, 3, 4, 15, 16, 17, 35, 100] {
        for u in [1u64, 2, 3, 4, 15, 16, 40, 4294967280, 4294967295] {
            let args: []u64 = [n, u];
            same_as(&b, &a, "mod_hand", args);
        }
    }
}

// Loop pointer rebasing (`bump_loop_ptrs`) and pointer-IV `carry_forward`:
// 1. A loop that increments `n = ptradd p, 8` before loading `p+0` rebases the load onto `n-8` so `p`
//    dies at the increment with no back-edge copy.
// 2. A pointer-IV recurrence (`*p = *(p - 4) + 1`, `p += 4`) forwards `*(p - 4)` into a header param.
@test
fn bump_loop_ptrs_and_ptr_iv_carry_forward() {
    let src = M"(lir ptr 8
sym @sum_bumped fn global
sym @prefix_ptr fn global

fn @sum_bumped
  sig (ptr, ptr) -> i64
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 0
  jmp b1(v0, v2)
b1(v3: ptr, v4: i64):
  v5 = ptradd v3+8
  v6 = load.i64 v3 align 3
  v7 = add.i64 v4, v6
  v8 = icmp.ult v5, v1
  br v8, b1(v5, v7), b2
b2:
  ret v7

fn @prefix_ptr
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  jmp b1(v0)
b1(v2: ptr):
  v3 = load.i32 v2-4 align 2
  v4 = iconst.i32 1
  v5 = add.i32 v3, v4
  store v5, v2 align 2
  v6 = ptradd v2+4
  v7 = icmp.ult v6, v1
  br v7, b1(v6), b2
b2:
  ret
)";
    let (b, a) = optimized(
        src,
        lu::Budgets {
            peel: 0,
            partial: 0,
            version: 0,
            version_checks: u32::MAX,
            unswitch: 0,
            rotate: 0,
            vector: 0,
            interleave: 0,
            fin: 1,
        },
    );
    let ts = text_of(&a, "sum_bumped");
    assert(ts.contains("-8"), ts.as_str());
    let tp = text_of(&a, "prefix_ptr");
    // Pointer-IV carry_forward removes the loop-body `load.i32` (only the preheader preload remains).
    assert(count(&tp, "load.i32") == 1, tp.as_str());
    let _ = b;
}

@test
fn hoist_div_reciprocal_u32_and_u64() {
    let src = M"(lir ptr 8
sym @sum_divmod_u32 fn global
fn @sum_divmod_u32
  sig (i32, i32, i32) -> i32
b0(v0: i32, v1: i32, v2: i32):
  v3 = iconst.i32 0
  v4 = iconst.i32 1
  v5 = iconst.i32 1664525
  v6 = iconst.i32 1013904223
  jmp b1(v3, v0, v3)
b1(v7: i32, v8: i32, v9: i32):
  v10 = icmp.ult v7, v1
  br v10, b2, b3
b2:
  v11 = mul.i32 v8, v5
  v12 = add.i32 v11, v6
  v13 = udiv.i32 v12, v2
  v14 = urem.i32 v12, v2
  v15 = add.i32 v9, v13
  v16 = add.i32 v15, v14
  v17 = add.i32 v7, v4
  jmp b1(v17, v12, v16)
b3:
  ret v9

sym @sum_divmod_u64 fn global
fn @sum_divmod_u64
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 6364136223846793005
  v6 = iconst.i64 1442695040888963407
  jmp b1(v3, v0, v3)
b1(v7: i64, v8: i64, v9: i64):
  v10 = icmp.ult v7, v1
  br v10, b2, b3
b2:
  v11 = mul.i64 v8, v5
  v12 = add.i64 v11, v6
  v13 = udiv.i64 v12, v2
  v14 = urem.i64 v12, v2
  v15 = add.i64 v9, v13
  v16 = add.i64 v15, v14
  v17 = add.i64 v7, v4
  jmp b1(v17, v12, v16)
b3:
  ret v9

sym @const_trips_u64 fn global
fn @const_trips_u64
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 16
  v5 = iconst.i64 6364136223846793005
  v6 = icmp.eq v1, v2
  br v6, b4, b1
b1:
  jmp b2(v2, v0, v2)
b2(v7: i64, v8: i64, v9: i64):
  v10 = mul.i64 v8, v5
  v11 = add.i64 v10, v3
  v12 = udiv.i64 v11, v1
  v13 = add.i64 v9, v12
  v14 = add.i64 v7, v3
  v15 = icmp.ult v14, v4
  br v15, b2(v14, v11, v13), b3
b3:
  ret v13
b4: cold
  ret v2

sym @short_trips_u64 fn global
fn @short_trips_u64
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 4
  v5 = iconst.i64 6364136223846793005
  v6 = icmp.eq v1, v2
  br v6, b4, b1
b1:
  jmp b2(v2, v0, v2)
b2(v7: i64, v8: i64, v9: i64):
  v10 = mul.i64 v8, v5
  v11 = add.i64 v10, v3
  v12 = udiv.i64 v11, v1
  v13 = add.i64 v9, v12
  v14 = add.i64 v7, v3
  v15 = icmp.ult v14, v4
  br v15, b2(v14, v11, v13), b3
b3:
  ret v13
b4: cold
  ret v2
)";
    let (before, after) = optimized_for(src, VECTOR, 16, VOPS_ALL);
    let t32 = text_of(&after, "sum_divmod_u32");
    assert(t32.contains("mulhu.i32"), t32.as_str());
    let t64 = text_of(&after, "sum_divmod_u64");
    assert(t64.contains("mulhu.i64"), t64.as_str());
    let tc = text_of(&after, "const_trips_u64");
    assert(tc.contains("mulhu.i64"), tc.as_str());
    let ts = text_of(&after, "short_trips_u64");
    assert(!ts.contains("mulhu.i64"), ts.as_str());
    // Exhaustive semantic equivalence on edge divisors and trip counts for u32.
    let divs32: []u64 = [1, 2, 3, 5, 7, 10, 255, 0x80000000u64, 0x80000001u64];
    let trips: []u64 = [0, 1, 7, 8, 17];
    for di in 0..divs32.len() {
        for ti in 0..trips.len() {
            let args: []u64 = [0xFFFFFFFFu64, trips[ti], divs32[di]];
            same_as(&before, &after, "sum_divmod_u32", args);
        }
    }
    let max32_args: []u64 = [0xFFFFFFFEu64, 16, 0xFFFFFFFFu64];
    same_as(&before, &after, "sum_divmod_u32", max32_args);
    // Exhaustive semantic equivalence on edge divisors and trip counts for u64.
    let divs64: []u64 = [
        1,
        2,
        3,
        5,
        7,
        10,
        255,
        0xFFFFFFFFu64,
        0x100000000u64,
        0x8000000000000000u64,
        0x8000000000000001u64,
        0xFFFFFFFFFFFFFFFFu64,
    ];
    for di in 0..divs64.len() {
        for ti in 0..trips.len() {
            let args: []u64 = [0xFFFFFFFFFFFFFFFEu64, trips[ti], divs64[di]];
            same_as(&before, &after, "sum_divmod_u64", args);
        }
        let cargs: []u64 = [0xFFFFFFFFFFFFFFFEu64, divs64[di]];
        same_as(&before, &after, "const_trips_u64", cargs);
        same_as(&before, &after, "short_trips_u64", cargs);
    }
    // Zero divisor with 0 trips must not trap; with >= 1 trips must preserve trap.
    let z0: []u64 = [42, 0, 0];
    same_as(&before, &after, "sum_divmod_u64", z0);
    let z1: []u64 = [42, 10, 0];
    let mut eb = leval::Eval::new(&before);
    let ob = eb.run(before.find_symbol("sum_divmod_u64"), z1);
    let mut ea = leval::Eval::new(&after);
    let oa = ea.run(after.find_symbol("sum_divmod_u64"), z1);
    assert(ob.kind != leval::EV_OK, "expected before to trap on div-by-zero");
    assert_eq(ob.kind, oa.kind);
}

// Generalized `prove_bounded_addo` (all integer widths, signed & unsigned, narrow-IV type ceiling,
// signed `O_ADDO`/`O_SUBO` interval bounds) and monotone checked `O_ADDO`/`O_SUBO` closed forms
// in `final_values` (including rotated mid-chain inclusive loops and runtime `init`).
@test
fn bounded_addo_and_checked_closed_forms() {
    let src = M"(lir ptr 8
sym @sum_i32_to_i64 fn global
sym @sum_u32_to_u64 fn global
sym @sum_i8_mixed_to_i32 fn global
sym @sub_i32_to_i64 fn global
sym @sum_i8_can_ovf fn global
sym @sum_i64_incl_ck fn global
sym @sum_i64_init_ck fn global
sym @sub_i64_const_ck fn global
sym @sum_u64_incl_ck fn global
fn @sum_i32_to_i64
  sig (i32) -> i64
b0(v0: i32):
  v1 = iconst.i32 1
  v2 = iconst.i64 0
  v3 = icmp.slt v1, v0
  br v3, b1, b4(v2)
b1:
  jmp b2(v1, v2)
b2(v4: i32, v5: i64):
  v6 = sext.i64 v4
  v7, v8 = addo.s.i64 v5, v6
  br v8, b5, b3
b3:
  v9 = add.i32 v4, v1
  v10 = icmp.slt v9, v0
  br v10, b2(v9, v7), b4(v7)
b4(v11: i64):
  ret v11
b5:
  panic "ovf"
fn @sum_u32_to_u64
  sig (i32) -> i64
b0(v0: i32):
  v1 = iconst.i32 1
  v2 = iconst.i64 0
  v3 = icmp.ult v1, v0
  br v3, b1, b4(v2)
b1:
  jmp b2(v1, v2)
b2(v4: i32, v5: i64):
  v6 = zext.i64 v4
  v7, v8 = addo.u.i64 v5, v6
  br v8, b5, b3
b3:
  v9 = add.i32 v4, v1
  v10 = icmp.ult v9, v0
  br v10, b2(v9, v7), b4(v7)
b4(v11: i64):
  ret v11
b5:
  panic "ovf"
fn @sum_i8_mixed_to_i32
  sig (i8) -> i32
b0(v0: i8):
  v1 = iconst.i8 -50
  v2 = iconst.i8 1
  v3 = iconst.i32 0
  v4 = icmp.slt v1, v0
  br v4, b1, b4(v3)
b1:
  jmp b2(v1, v3)
b2(v5: i8, v6: i32):
  v7 = sext.i32 v5
  v8, v9 = addo.s.i32 v6, v7
  br v9, b5, b3
b3:
  v10 = add.i8 v5, v2
  v11 = icmp.slt v10, v0
  br v11, b2(v10, v8), b4(v8)
b4(v12: i32):
  ret v12
b5:
  panic "ovf"
fn @sub_i32_to_i64
  sig (i32) -> i64
b0(v0: i32):
  v1 = iconst.i32 1
  v2 = iconst.i64 100
  v3 = icmp.slt v1, v0
  br v3, b1, b4(v2)
b1:
  jmp b2(v1, v2)
b2(v4: i32, v5: i64):
  v6 = sext.i64 v4
  v7, v8 = subo.s.i64 v5, v6
  br v8, b5, b3
b3:
  v9 = add.i32 v4, v1
  v10 = icmp.slt v9, v0
  br v10, b2(v9, v7), b4(v7)
b4(v11: i64):
  ret v11
b5:
  panic "ovf"
fn @sum_i8_can_ovf
  sig (i8) -> i8
b0(v0: i8):
  v1 = iconst.i8 0
  v2 = iconst.i8 1
  v3 = icmp.slt v1, v0
  br v3, b1, b4(v1)
b1:
  jmp b2(v1, v1)
b2(v4: i8, v5: i8):
  v6, v7 = addo.s.i8 v5, v4
  br v7, b5, b3
b3:
  v8 = add.i8 v4, v2
  v9 = icmp.slt v8, v0
  br v9, b2(v8, v6), b4(v6)
b4(v10: i8):
  ret v10
b5:
  panic "ovf"
fn @sum_i64_incl_ck
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = iconst.i64 0
  v3 = icmp.sle v1, v0
  br v3, b1, b5(v2)
b1:
  jmp b2(v1, v2)
b2(v4: i64, v5: i64):
  v6, v7 = addo.s.i64 v5, v4
  br v7, b6, b3
b3:
  v8 = icmp.slt v4, v0
  br v8, b4, b5(v6)
b4:
  v9 = add.i64 v4, v1
  jmp b2(v9, v6)
b5(v10: i64):
  ret v10
b6:
  panic "ovf"
fn @sum_i64_init_ck
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = icmp.sle v2, v1
  br v3, b1, b5(v0)
b1:
  jmp b2(v2, v0)
b2(v4: i64, v5: i64):
  v6, v7 = addo.s.i64 v5, v4
  br v7, b6, b3
b3:
  v8 = icmp.slt v4, v1
  br v8, b4, b5(v6)
b4:
  v9 = add.i64 v4, v2
  jmp b2(v9, v6)
b5(v10: i64):
  ret v10
b6:
  panic "ovf"
fn @sub_i64_const_ck
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 5
  jmp b1(v2, v0)
b1(v5: i64, v6: i64):
  v7 = icmp.slt v5, v1
  br v7, b2, b4(v6)
b2:
  v8, v9 = subo.s.i64 v6, v4
  br v9, b5, b3
b3:
  v10 = add.i64 v5, v3
  jmp b1(v10, v8)
b4(v11: i64):
  ret v11
b5:
  panic "ovf"
fn @sum_u64_incl_ck
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = iconst.i64 0
  v3 = icmp.ule v1, v0
  br v3, b1, b5(v2)
b1:
  jmp b2(v1, v2)
b2(v4: i64, v5: i64):
  v6, v7 = addo.u.i64 v5, v4
  br v7, b6, b3
b3:
  v8 = icmp.ult v4, v0
  br v8, b4, b5(v6)
b4:
  v9 = add.i64 v4, v1
  jmp b2(v9, v6)
b5(v10: i64):
  ret v10
b6:
  panic "ovf"
)";
    let (b, a) = optimized(src, FIN);

    // Narrow-IV bounded loops: zero `addo`/`subo`, zero `panic`, zero backedge!
    for nm in ["sum_i32_to_i64", "sum_u32_to_u64", "sum_i8_mixed_to_i32", "sub_i32_to_i64"] {
        let t = text_of(&a, nm);
        assert(!t.contains("addo") && !t.contains("subo"), t.as_str());
        assert(!t.contains("panic"), t.as_str());
        assert(!t.contains("b2("), t.as_str());
    }
    same_outcome(&b, &a, "sum_i32_to_i64", [((-5i32) as u32) as u64], 0, false);
    same_outcome(&b, &a, "sum_i32_to_i64", [1u64], 0, false);
    same_outcome(&b, &a, "sum_i32_to_i64", [10u64], 45, false);
    same_outcome(&b, &a, "sum_u32_to_u64", [0u64], 0, false);
    same_outcome(&b, &a, "sum_u32_to_u64", [10u64], 45, false);
    same_outcome(&b, &a, "sum_i8_mixed_to_i32", [((-60i8) as u8) as u64], 0, false);
    same_outcome(&b, &a, "sum_i8_mixed_to_i32", [10u64], (-1230i32) as u32, false);
    same_outcome(&b, &a, "sub_i32_to_i64", [10u64], 55, false);

    // i8 overflowable loop: closed form must STILL keep `panic` and trap on overflow!
    let t_ovf = text_of(&a, "sum_i8_can_ovf");
    assert(t_ovf.contains("panic"), t_ovf.as_str());
    assert(!t_ovf.contains("addo"), t_ovf.as_str());
    same_outcome(&b, &a, "sum_i8_can_ovf", [15u64], 105, false);
    same_outcome(&b, &a, "sum_i8_can_ovf", [20u64], 0, true);

    // Checked i64/u64 closed forms: no `addo`/`subo`, keeps exact `panic` guard.
    for nm in ["sum_i64_incl_ck", "sum_i64_init_ck", "sub_i64_const_ck", "sum_u64_incl_ck"] {
        let t = text_of(&a, nm);
        assert(!t.contains("addo") && !t.contains("subo"), t.as_str());
        assert(t.contains("panic"), t.as_str());
    }
    same_outcome(&b, &a, "sum_i64_incl_ck", [(-5i64) as u64], 0, false);
    same_outcome(&b, &a, "sum_i64_incl_ck", [0u64], 0, false);
    same_outcome(&b, &a, "sum_i64_incl_ck", [1u64], 1, false);
    same_outcome(&b, &a, "sum_i64_incl_ck", [10u64], 55, false);
    // Exact i64 triangular overflow boundary evaluated directly on the O(1) optimized IR:
    let mut ea = leval::Eval::new(&a);
    let r_ok = ea.run(a.find_symbol("sum_i64_incl_ck"), [4_294_967_295u64]);
    assert(r_ok.kind == leval::EV_OK, r_ok.msg.as_str());
    assert_eq(r_ok.value, 9_223_372_034_707_292_160u64);
    let r_ov = ea.run(a.find_symbol("sum_i64_incl_ck"), [4_294_967_296u64]);
    assert(r_ov.kind != leval::EV_OK, "n=2^32 must panic");

    // Runtime `init` signed triangular overflow boundaries:
    same_outcome(&b, &a, "sum_i64_init_ck", [(-100i64) as u64, 10u64], (-45i64) as u64, false);
    same_outcome(&b, &a, "sum_i64_init_ck", [(i64::MAX - 6) as u64, 3u64], i64::MAX as u64, false);
    same_outcome(&b, &a, "sum_i64_init_ck", [(i64::MAX - 5) as u64, 3u64], 0, true);
    let r_min_ok = ea.run(a.find_symbol("sum_i64_init_ck"), [i64::MIN as u64, 6_074_000_999u64]);
    assert(r_min_ok.kind == leval::EV_OK, r_min_ok.msg.as_str());
    let r_min_ov = ea.run(a.find_symbol("sum_i64_init_ck"), [i64::MIN as u64, 6_074_001_000u64]);
    assert(r_min_ov.kind != leval::EV_OK, "i64::MIN + tri(6074001000) must panic");

    // Runtime `init` degree-1 `O_SUBO` boundaries:
    same_outcome(&b, &a, "sub_i64_const_ck", [10u64, 0u64], 10, false);
    same_outcome(&b, &a, "sub_i64_const_ck", [10u64, 3u64], (-5i64) as u64, false);
    same_outcome(&b, &a, "sub_i64_const_ck", [(i64::MIN + 10) as u64, 2u64], i64::MIN as u64, false);
    same_outcome(&b, &a, "sub_i64_const_ck", [(i64::MIN + 10) as u64, 3u64], 0, true);

    // Exact u64 triangular overflow boundary:
    same_outcome(&b, &a, "sum_u64_incl_ck", [0u64], 0, false);
    same_outcome(&b, &a, "sum_u64_incl_ck", [10u64], 55, false);
    let ru_ok = ea.run(a.find_symbol("sum_u64_incl_ck"), [6_074_000_999u64]);
    assert(ru_ok.kind == leval::EV_OK, ru_ok.msg.as_str());
    assert_eq(ru_ok.value, 18_446_744_070_963_499_500u64);
    let ru_ov = ea.run(a.find_symbol("sum_u64_incl_ck"), [6_074_001_000u64]);
    assert(ru_ov.kind != leval::EV_OK, "u64 n=6074001000 must panic");
}
