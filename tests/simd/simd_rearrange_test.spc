// Lane rearrangement (std/simd.spc): `swizzle` and `shuffle` over constant index lists and the
// compositions written over them, the run-time `swizzle_or_zero` and `swizzle_checked`, and `compress`
// and `expand`. Each runs against a scalar lane loop in one program, and the index list's rules are
// diagnosed at compile time or, over a generic parameter, per instance; `interleave_rows4` against
// its byte rule.
import tests::harness as h;
import tests::cli_harness as cli;

const REARRANGEMENTS: str = M"(import std::simd;
// Constant lists: identity, reverse, broadcast, the last lane of each operand, results narrower and
// wider than the operands (a list past 16 lanes is a table loop), and every composition against the
// lane rule it is defined by.
fn ck<T: SimdElement, const N: usize>(got: Simd<T, N>, want: [T; N]) bool {
    return got.equal(Simd::<T, N>::from_array(want)).all();
}
fn same<T: SimdElement, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) bool {
    return a.equal(b).all();
}
fn ab<T: SimdElement, const N: usize>(a: Simd<T, N>, b: Simd<T, N>, i: usize) T {
    if i < N {
        return a[i];
    }
    return b[i - N];
}
fn comp<T: SimdElement, const N: usize>(a: Simd<T, N>, b: Simd<T, N>) i32 {
    let mut rev = a;
    let mut rl = a;
    let mut rr = a;
    let mut lo = a;
    let mut hi = a;
    let mut ev = a;
    let mut od = a;
    for i in 0..N {
        rev[i] = a[N - 1 - i];
        rl[i] = a[(i + 3) % N];
        rr[i] = a[(i + N - 3 % N) % N];
        lo[i] = ab(a, b, i / 2 + i % 2 * N);
        hi[i] = ab(a, b, N / 2 + i / 2 + i % 2 * N);
        ev[i] = ab(a, b, 2 * i);
        od[i] = ab(a, b, 2 * i + 1);
    }
    let (z0, z1) = simd::zip(a, b);
    let (u0, u1) = simd::unzip(a, b);
    if !same(simd::reverse(a), rev) || !same(simd::rotate_lanes_left::<3>(a), rl) || !same(simd::rotate_lanes_right::<3>(a), rr) {
        return 1;
    }
    if !same(simd::interleave_low(a, b), lo) || !same(simd::interleave_high(a, b), hi) || !same(z0, lo) || !same(z1, hi) {
        return 2;
    }
    if !same(simd::deinterleave_even(a, b), ev) || !same(simd::deinterleave_odd(a, b), od) || !same(u0, ev) || !same(u1, od) {
        return 3;
    }
    return 0;
}
fn main_0(args: Vector<str>) i32 {
    let k = args.len() as i32;
    let v = simd::iota::<i32, 4>() + Simd::<i32, 4>::splat(k * 10);
    let w = simd::iota::<i32, 4>() + Simd::<i32, 4>::splat(k * 100);
    if !ck(simd::swizzle(v, [0, 1, 2, 3]), v.to_array()) || !ck(simd::swizzle(v, [3, 2, 1, 0]), [v[3], v[2], v[1], v[0]]) {
        return 10;
    }
    if !ck(simd::swizzle(v, [3, 3]), [v[3], v[3]]) || !ck(simd::shuffle(v, w, [7, 3, 4, 0]), [w[3], v[3], w[0], v[0]]) {
        return 11;
    }
    if !ck(simd::shuffle(v, w, [0, 4, 1, 5, 2, 6, 3, 7]), [v[0], w[0], v[1], w[1], v[2], w[2], v[3], w[3]]) {
        return 12;
    }
    let b = simd::iota::<u8, 16>() + Simd::<u8, 16>::splat(k as u8);
    let wide = simd::swizzle(b, [15, 0, 14, 1, 13, 2, 12, 3, 11, 4, 10, 5, 9, 6, 8, 7, 15, 0, 14, 1, 13, 2, 12, 3, 11, 4, 10, 5, 9, 6, 8, 7]);
    for i in 0..32usize {
        let j = i % 16;
        if wide[i] != b[if j % 2 == 0 {
            15 - j / 2
        } else {
            j / 2
        }] {
            return 13;
        }
    }
    let f8 = Simd::<f64, 8>::from_array([-0.5, 1.5, -2.5, 3.5, -4.5, 5.5, -6.5, 7.5]);
    let i2 = Simd::<i64, 2>::from_array([9, -13]);
    let r = comp(v, w) + comp(simd::iota::<f64, 8>(), f8) + comp(b, b + b);
    return r + comp(simd::iota::<i64, 2>(), i2);
}
// The run-time index vector: every index from 0 to N + 1 and the index type's maximum, for each
// unsigned index type; `swizzle_checked` reports exactly the lanes past `N`.
fn run<U: SimdInt, const M: usize>(idx: Simd<U, M>, top: u64) i32 {
    let v = simd::iota::<i16, 8>() + Simd::<i16, 8>::splat(7);
    let (r, oob) = simd::swizzle_checked(v, idx);
    if !simd::swizzle_or_zero(v, idx).equal(r).all() {
        return 1;
    }
    for i in 0..M {
        let k = idx[i] as u64;
        let want = if k < 8 {
            v[k as usize]
        } else {
            0
        };
        if r[i] != want || oob.get(i) != (k >= 8) || k > top {
            return 2;
        }
    }
    return 0;
}
fn main_1() i32 {
    let a = Simd::<u8, 16>::from_array([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 255, 0, 7, 8, 9, 1]);
    let b = Simd::<u16, 16>::from_array([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 65535, 0, 7, 8, 9, 1]);
    let c = Simd::<u32, 16>::from_array([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 4294967295, 0, 7, 8, 9, 1]);
    let d = Simd::<u64, 8>::from_array([0, 1, 7, 8, 9, 18446744073709551615, 3, 6]);
    return run(a, 255) + run(b, 65535) + run(c, 4294967295) + run(d, 18446744073709551615);
}
// Every mask of 2, 4 and 8 lanes: `compress` and `expand` against the lane rules, and `expand` of the
// compressed lanes gives back the active lanes.
fn all<const N: usize>(v: Simd<i32, N>, f: Simd<i32, N>) i32 {
    for bits in 0..(1u64 << N as u64) {
        let m = Mask::<N>::from_bits_truncate(bits);
        let c = simd::compress(m, v, f);
        let e = simd::expand(m, v, f);
        let mut k: usize = 0;
        for i in 0..N {
            if m.get(i) {
                if c[k] != v[i] || e[i] != v[k] {
                    return 1;
                }
                k += 1;
            } else if e[i] != f[i] {
                return 2;
            }
        }
        for i in k..N {
            if c[i] != f[i] {
                return 3;
            }
        }
        if !simd::expand(m, c, f).equal(m.choose(v, f)).all() {
            return 4;
        }
    }
    return 0;
}
fn main_2(args: Vector<str>) i32 {
    let k = args.len() as i32;
    let r = all(
        simd::iota::<i32, 2>() + Simd::<i32, 2>::splat(k),
        Simd::<i32, 2>::from_array([-k, -k - 10]),
    );
    return r + all(
        simd::iota::<i32, 4>() + Simd::<i32, 4>::splat(k),
        Simd::<i32, 4>::from_array([-k, -k - 10, -k - 20, -k - 30]),
    ) + all(
        simd::iota::<i32, 8>() + Simd::<i32, 8>::splat(k),
        Simd::<i32, 8>::from_array([-k, -k - 10, -k - 20, -k - 30, -k - 40, -k - 50, -k - 60, -k - 70]),
    );
}
// `interleave_rows4` against its byte rule: one to four rows, under, at and past a step of 16 columns and
// with an overlapping last step; the word past the columns keeps its value.
fn main_3(args: Vector<str>) i32 {
    let k = args.len();
    let mut src = Vector::<u8>::new();
    for q in 0..4 * 52usize {
        src.push((q * 37 + k * 11 + 5) as u8);
    }
    for rows in 1..5usize {
        for cols in [1usize, 15, 16, 17, 31, 32, 47] {
            let stride = cols + 5;
            let mut dst = Vector::<u32>::new();
            for _ in 0..cols + 1 {
                dst.push(0xDEADBEEF);
            }
            unsafe simd::interleave_rows4(dst.as_mut_ptr(), src.as_ptr(), stride, rows, cols);
            for j in 0..cols {
                let mut w: u32 = 0;
                for r in 0..rows {
                    w |= (src[r * stride + j] as u32) << (8 * r) as u32;
                }
                if dst[j] != w {
                    return (rows * 100 + cols) as i32 % 250 + 1;
                }
            }
            if dst[cols] != 0xDEADBEEF {
                return 251;
            }
        }
    }
    return 0;
}
// The case is the last argument; the case's own arguments come before it.
fn main(args: Vector<str>) i32 {
    let mut a = args;
    let k = a.pop().unwrap().parse_i64().unwrap();
    if k == 0 {
        return main_0(a);
    }
    if k == 1 {
        return main_1();
    }
    if k == 2 {
        return main_2(a);
    }
    if k == 3 {
        return main_3(a);
    }
    return 255;
}
)";

// The programs above, each a case of one build: its last argument selects it.
@test
fn run_cases() {
    h::expect_runs("rearrangements", REARRANGEMENTS, ["0", "1", "2", "3"], ["", "", "", ""]);
}

// A list must be a constant, its indexes below the operands' lanes, and its length a valid lane
// count; a list over a generic parameter is checked per instance; and the operation has no value.
@test
fn index_list_rules_are_diagnosed() {
    let pre = "import std::simd;\nconst fn mk<T: Copy>(x: usize) [usize; 2] {\n    return [x, 0];\n}\nfn f(v: Simd<i32, 4>, k: usize) {\n    ";
    let cases: [[str; 2]; 8] = [
        ["let _ = simd::swizzle(v, [k, 0]);", "the index list of `swizzle` must be a compile-time constant"],
        ["let _ = simd::swizzle(v, mk::<u8>(k));", "the index list of `swizzle` must be a compile-time constant"],
        ["let _ = simd::swizzle(v, [0, 4]);", "names lane 4 at position 1, past the 4 lanes of its operands"],
        ["let _ = simd::shuffle(v, v, [0, 8]);", "names lane 8 at position 1, past the 8 lanes of its operands"],
        ["let _ = simd::swizzle(v, [0, 1, 2]);", "`Simd<i32, 3>` needs a power-of-two lane count"],
        ["let _ = simd::swizzle(v, [0; 32]);", "is 1024 bits wide; the limit is 512 bits"],
        [
            "let e: [usize; 0] = []; let _ = simd::swizzle(v, e);",
            "the index list of `swizzle` must be a compile-time constant",
        ],
        ["let _ = simd::swizzle::<i32, 4, 2>;", "`swizzle` takes a constant index list and cannot be named as a value"],
    ];
    for c in cases {
        let mut src = String::from_str(pre);
        src.format_into("{}\n}}\nfn main() i32 {{\n    return 0;\n}}\n", c[0]);
        h::expect_err_msg(c[1], &src, c[1]);
    }
    h::expect_err_msg(
        "a constant list of no lanes",
        "import std::simd;\nfn main() i32 {\n    return simd::swizzle(Simd::<i32, 4>::splat(1), [])[0];\n}\n",
        "`Simd<i32, 0>` needs a power-of-two lane count",
    );
    h::expect_err_msg(
        "a generic list beside a run-time value",
        "import std::simd;\nfn g<const K: usize>(v: Simd<u32, 4>, x: usize) u32 {\n    return simd::swizzle(v, [K, x])[0];\n}\nfn main(a: Vector<str>) i32 {\n    return g::<1>(Simd::<u32, 4>::splat(1), a.len()) as i32;\n}\n",
        "the index list of `swizzle` must be a compile-time constant",
    );
    h::expect_err_msg(
        "a list past the lanes in a constant's instance",
        "import std::simd;\nconst fn g<const K: usize>(v: Simd<u32, 4>) u32 {\n    return simd::swizzle(v, [K, 0, 0, 0])[0];\n}\nconst C: u32 = g::<5>(Simd::<u32, 4>::splat(1));\nfn main() i32 {\n    return C as i32;\n}\n",
        "constant 'C' cannot be evaluated at compile time: the index list names a lane past the lanes of its operands",
    );
    // Instance-lowered diagnostics batched into one build: OOB generic index list and signed runtime indexes.
    let mut errs = cli::Batch::new("", "");
    errs.add(
        "a list past the lanes of one instance",
        M"(import std::simd;
const fn up<const N: usize>() [usize; 2] {
    return [N - 1, N];
}
fn pick2<const N: usize>(v: Simd<i32, N>) Simd<i32, 2> {
    return simd::swizzle(v, up::<N>());
}
fn main() i32 {
    return pick2(Simd::<i32, 4>::splat(1))[0];
}
)",
        "the index list names a lane past the lanes of its operands",
    );
    errs.add(
        "signed indexes for swizzle_or_zero",
        "import std::simd;\nfn main() i32 {\n    return simd::swizzle_or_zero(Simd::<i32, 4>::splat(1), Simd::<i32, 4>::splat(0))[0];\n}\n",
        "swizzle_or_zero: the indexes must be unsigned",
    );
    errs.add(
        "signed indexes for swizzle_checked",
        "import std::simd;\nfn main() i32 {\n    let (v, _) = simd::swizzle_checked(Simd::<i32, 4>::splat(1), Simd::<i32, 4>::splat(0));\n    return v[0];\n}\n",
        "swizzle_checked: the indexes must be unsigned",
    );
    h::expect_build_errs(errs);
}
