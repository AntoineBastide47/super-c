// Runtime tests for algebraic `Monoid` and ordered chunked `reduce_monoid` / `map_reduce_monoid`.
// Verifies non-commutative associative monoids (`MssSummary` and 2x2 matrices) match sequential left-to-right
// folds bit-for-bit across edge lengths and schedule overrides.
import std::parallel::data as parallel;
import std::parallel::runtime as rt;

struct MssSummary {
    sum: i64,
    pref: i64,
    suff: i64,
    best: i64,
}

const fn max_i64(a: i64, b: i64) i64 {
    return if a > b {
        a
    } else {
        b
    };
}

extend MssSummary as parallel::Monoid {
    fn empty() MssSummary {
        return MssSummary { sum: 0, pref: 0, suff: 0, best: 0 };
    }

    fn combine(self: MssSummary, other: MssSummary) MssSummary {
        return MssSummary {
            sum: self.sum + other.sum,
            pref: max_i64(self.pref, self.sum + other.pref),
            suff: max_i64(other.suff, other.sum + self.suff),
            best: max_i64(max_i64(self.best, other.best), self.suff + other.pref),
        };
    }
}

const fn mss_singleton(x: i64) MssSummary {
    let pos = max_i64(0, x);
    return MssSummary { sum: x, pref: pos, suff: pos, best: pos };
}

const fn mss_fold(acc: MssSummary, x: &i64) MssSummary {
    let v = *x;
    let ns = acc.sum + v;
    let np = max_i64(acc.pref, ns);
    let nf = max_i64(0, acc.suff + v);
    let nb = max_i64(acc.best, nf);
    return MssSummary { sum: ns, pref: np, suff: nf, best: nb };
}

struct Mat2 {
    a00: u64,
    a01: u64,
    a10: u64,
    a11: u64,
}

extend Mat2 as parallel::Monoid {
    fn empty() Mat2 {
        return Mat2 { a00: 1, a01: 0, a10: 0, a11: 1 };
    }

    fn combine(self: Mat2, other: Mat2) Mat2 {
        return Mat2 {
            a00: self.a00.wrapping_mul(other.a00).wrapping_add(self.a01.wrapping_mul(other.a10)),
            a01: self.a00.wrapping_mul(other.a01).wrapping_add(self.a01.wrapping_mul(other.a11)),
            a10: self.a10.wrapping_mul(other.a00).wrapping_add(self.a11.wrapping_mul(other.a10)),
            a11: self.a10.wrapping_mul(other.a01).wrapping_add(self.a11.wrapping_mul(other.a11)),
        };
    }
}

const fn mat_from_seed(x: &u64) Mat2 {
    let v = *x;
    return Mat2 {
        a00: v.wrapping_mul(3).wrapping_add(1),
        a01: v.wrapping_mul(7).wrapping_add(2),
        a10: v.wrapping_mul(5).wrapping_add(3),
        a11: v.wrapping_mul(11).wrapping_add(5),
    };
}

@test
fn monoid_mss_and_matrix_ordered_parallel_reductions() {
    let lens: [usize; 8] = [0, 1, 2, 7, 16, 17, 513, 4096];
    for li in 0..8 {
        let n = lens[li];
        let mut xs = Vector::<i64>::new();
        let mut state: u64 = 0x9E37_79B9_7F4A_7C15u64 ^ n as u64 + 1;
        for _ in 0..n {
            state = state.wrapping_mul(6364136223846793005u64).wrapping_add(1442695040888963407u64);
            let v = ((state >> 32) as i32 % 201) as i64 - 100;
            xs.push(v);
        }
        let mut seq = MssSummary::empty();
        for i in 0..n {
            seq = mss_fold(seq, &xs[i]);
        }
        let par_fold = parallel::reduce_monoid::<i64, MssSummary, _>(&xs, mss_fold);
        assert(
            par_fold.sum == seq.sum && par_fold.pref == seq.pref && par_fold.suff == seq.suff && par_fold.best == seq.best,
            "reduce_monoid MssSummary mismatch",
        );
        let par_map = parallel::map_reduce_monoid::<i64, MssSummary, _>(&xs, |x: &i64| mss_singleton(*x));
        assert(
            par_map.sum == seq.sum && par_map.pref == seq.pref && par_map.suff == seq.suff && par_map.best == seq.best,
            "map_reduce_monoid MssSummary mismatch",
        );
    }

    // Non-commutative 2x2 matrix product: A*B != B*A, so any out-of-order dynamic combining fails immediately.
    let a = mat_from_seed(&1u64);
    let b = mat_from_seed(&2u64);
    let ab = a.combine(b);
    let ba = b.combine(a);
    assert(ab.a00 != ba.a00 || ab.a01 != ba.a01, "sanity: 2x2 matrices are non-commutative");

    let mut seeds = Vector::<u64>::new();
    for i in 0..2048usize {
        seeds.push(i as u64 + 1);
    }
    let mut seq_m = Mat2::empty();
    for i in 0..seeds.len() {
        seq_m = seq_m.combine(mat_from_seed(&seeds[i]));
    }
    // Even if caller passes `Schedule::Dynamic` or `Schedule::Guided` with small grain, `*_monoid_with`
    // forces `Schedule::Static` and preserves exact left-to-right order.
    let dyn_opts = parallel::Options { schedule: parallel::Schedule::Dynamic, grain_size: 16, max_workers: 4 };
    let par_m1 = parallel::map_reduce_monoid_with::<u64, Mat2, _>(&seeds, dyn_opts, mat_from_seed);
    assert(
        par_m1.a00 == seq_m.a00 && par_m1.a01 == seq_m.a01 && par_m1.a10 == seq_m.a10 && par_m1.a11 == seq_m.a11,
        "map_reduce_monoid_with Dynamic override mismatch",
    );
    let guided_opts = parallel::Options { schedule: parallel::Schedule::Guided, grain_size: 16, max_workers: 4 };
    let par_m2 = parallel::reduce_monoid_with::<u64, Mat2, _>(
        &seeds,
        guided_opts,
        |acc: Mat2, s: &u64| acc.combine(mat_from_seed(s)),
    );
    assert(
        par_m2.a00 == seq_m.a00 && par_m2.a01 == seq_m.a01 && par_m2.a10 == seq_m.a10 && par_m2.a11 == seq_m.a11,
        "reduce_monoid_with Guided override mismatch",
    );
    rt::shutdown();
}
