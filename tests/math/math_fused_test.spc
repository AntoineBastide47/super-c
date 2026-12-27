// std::math::fused: each function is the fused sum of squares in index order, bit for bit, at run time and
// in constants; exact results stay exact; and over a fixed sample its mean error against an f64 reference
// is no larger than the unfused function's. `LargeVec` and `LargeMat`: the dot product is its strided
// definition and every product the fused chain, bit for bit, over edge shapes; the element-wise operations,
// access and shapes; `mul_fused` on both of its paths; the machine's kernels against the portable ones;
// and a length or shape mismatch panics.
import std::math::scalar as *;
import std::math::vec as *;
import std::math::geometric as *;
import std::math::mat as *;
import std::math::fused as *;
import std::float as fl;
import tests::cli_harness as cli;

// A fixed sequence of values in [-1, 1).
const fn next(r: &mut u64) f32 {
    *r = r.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    return (*r >> 40 & 0xFFFFFF) as f32 / 8388608.0 - 1.0;
}

// The error of `x` in units in the last place of the f32 nearest to the reference `r`.
const fn ulps(x: f32, r: f64) f64 {
    let n = (r as f32).abs();
    let up = fl::f32_from_bits(fl::f32_bits(n) + 1) as f64 - n as f64;
    return (x as f64 - r).abs() / up;
}

@test
fn length2_is_the_fused_chain() {
    let mut r: u64 = 7;
    for _ in 0..1000 {
        let v = vec4::new(next(&mut r), next(&mut r), next(&mut r), next(&mut r));
        let chain = v.e[3].mul_add(v.e[3], v.e[2].mul_add(v.e[2], v.e[1].mul_add(v.e[1], v.e[0] * v.e[0])));
        assert(fl::f32_bits(length2_fused(v)) == fl::f32_bits(chain));
        let d = dvec2::new(next(&mut r), next(&mut r));
        assert(length2_fused(d) == d.e[1].mul_add(d.e[1], d.e[0] * d.e[0]));
    }
}

@test
fn every_size() {
    assert(length2_fused(vec1::new(-3.0)) == 9.0);
    let v = Vec::<f32, 7>::splat(2.0);
    assert(length2_fused(v) == 28.0);
    assert(length_fused(Vec::<f64, 9>::splat(1.0)) == 3.0);
}

@test
fn exact_results_stay_exact() {
    assert(length_fused(vec3::new(3.0, 4.0, 0.0)) == 5.0);
    assert(length_fused(vec3::new(0.0, -2.0, 0.0)) == 2.0);
    assert(normalize_fused(vec3::new(0.0, 0.0, -7.0)) == vec3::new(0.0, 0.0, -1.0));
    assert(distance_fused(vec2::new(1.0, 1.0), vec2::new(4.0, 5.0)) == 5.0);
    assert(distance2_fused(vec2::new(1.0, 1.0), vec2::new(4.0, 5.0)) == 25.0);
    let z = normalize_fused(vec3::zero());
    assert(z.e[0].is_nan() && z.e[1].is_nan() && z.e[2].is_nan());
}

const L: f32 = length_fused(vec3::new(0.1, 0.7, -0.3));
const N3: vec3 = normalize_fused(vec3::new(0.1, 0.7, -0.3));

@noinline
const fn opaque(v: vec3) vec3 {
    return v;
}

@test
fn constants_equal_the_run_time() {
    let v = opaque(vec3::new(0.1, 0.7, -0.3));
    assert(fl::f32_bits(L) == fl::f32_bits(length_fused(v)));
    let n = normalize_fused(v);
    for i in 0..N3.len() {
        assert(fl::f32_bits(N3[i]) == fl::f32_bits(n[i]));
    }
}

@test
fn at_least_as_accurate_as_unfused() {
    let mut r: u64 = 0x2545F4914F6CDD1D;
    let mut eu: f64 = 0.0;
    let mut ef: f64 = 0.0;
    for _ in 0..20000 {
        let v = vec3::new(next(&mut r), next(&mut r), next(&mut r));
        let x = v.e[0] as f64 * v.e[0] as f64 + v.e[1] as f64 * v.e[1] as f64 + v.e[2] as f64 * v.e[2] as f64;
        eu += ulps(length2(v), x);
        ef += ulps(length2_fused(v), x);
    }
    assert(ef <= eu, "the fused squared length is at least as accurate on average");
}

// ---- LargeVec and LargeMat ---------------------------------------------------------------------------

// `n` values of `next` as f64, every 13th a signed zero.
fn values(r: &mut u64, n: usize) Vector<f64> {
    let mut v = Vector::<f64>::with_capacity(n);
    for i in 0..n {
        let x = next(r) as f64 * 3.0;
        v.push(
            if i % 13 == 5 {
                -0.0
            } else {
                x
            },
        );
    }
    return v;
}

// The dot product's definition: 16 partial sums by fused multiply-add from +0.0, lane j holding
// elements j, j + 16, .., then summed by halves.
const fn dot_def(a: []f64, b: []f64) f64 {
    let mut acc: [f64; 16] = [0.0; 16];
    for i in 0..a.len() {
        unsafe {
            acc[i % 16] = a[i].mul_add(b[i], acc[i % 16]);
        }
    }
    let mut w: usize = 8;
    while w >= 1 {
        for j in 0..w {
            unsafe {
                acc[j] = acc[j] + acc[j + w];
            }
        }
        w /= 2;
    }
    return acc[0];
}

@test
fn large_dot_is_the_strided_fused_sum() {
    let mut r: u64 = 11;
    for n in [0usize, 1, 15, 16, 17, 100, 1000] {
        let a = LargeVec::<f64>::from_slice(values(&mut r, n)[0..n]);
        let b = LargeVec::<f64>::from_slice(values(&mut r, n)[0..n]);
        assert(fl::f64_bits(a.dot(&b)) == fl::f64_bits(dot_def(a.as_slice(), b.as_slice())));
        assert(fl::f64_bits(a.length2()) == fl::f64_bits(dot_def(a.as_slice(), a.as_slice())));
    }
    let e = LargeVec::<f32>::zeros(0);
    assert(fl::f32_bits(e.dot(&e)) == 0, "an empty dot product is +0.0");
}

@test
fn large_vector_arithmetic() {
    let a = LargeVec::<f64>::from_vec(dvec3::new(3.0, 0.0, 4.0));
    let b = LargeVec::<f64>::splat(3, 1.0);
    assert(a.length() == 5.0);
    assert(a.distance(&a) == 0.0);
    let s = &a + &b;
    let d = &a - &b;
    let m = &a * &2.0;
    assert(s[0] == 4.0 && s[1] == 1.0 && s[2] == 5.0);
    assert(d[0] == 2.0 && d[1] == -1.0 && d[2] == 3.0);
    assert(m[0] == 6.0 && m[2] == 8.0);
    let u = a.normalized();
    assert(u[0] == 3.0 * (1.0 / 5.0) && u[2] == 4.0 * (1.0 / 5.0));
    let mut y = LargeVec::<f32>::splat(37, 0.1);
    let x = LargeVec::<f32>::splat(37, 0.3);
    y.axpy(0.7, &x);
    for i in 0..y.len() {
        assert(fl::f32_bits(y[i]) == fl::f32_bits(0.7f32.mul_add(0.3, 0.1)));
    }
    let mut c = y.clone();
    c[3] = 2.0;
    assert(c[3] == 2.0 && y[3] != 2.0);
    // Element-wise SIMD paths across non-multiple vector lengths (0, 1, 15, 16, 17, 67) for f32 and f64.
    let mut r: u64 = 99;
    for n in [0usize, 1, 15, 16, 17, 67] {
        let va64 = LargeVec::<f64>::from_slice(values(&mut r, n)[0..n]);
        let vb64 = LargeVec::<f64>::from_slice(values(&mut r, n)[0..n]);
        let s64 = &va64 + &vb64;
        let d64 = &va64 - &vb64;
        let m64 = &va64 * &-1.25;
        for i in 0..n {
            assert(fl::f64_bits(s64[i]) == fl::f64_bits(va64[i] + vb64[i]));
            assert(fl::f64_bits(d64[i]) == fl::f64_bits(va64[i] - vb64[i]));
            assert(fl::f64_bits(m64[i]) == fl::f64_bits(va64[i] * -1.25));
        }
        let mut a32 = LargeVec::<f32>::zeros(n);
        let mut b32 = LargeVec::<f32>::zeros(n);
        for i in 0..n {
            a32[i] = va64[i] as f32;
            b32[i] = vb64[i] as f32;
        }
        let s32 = &a32 + &b32;
        let d32 = &a32 - &b32;
        let m32 = &a32 * &2.75f32;
        for i in 0..n {
            assert(fl::f32_bits(s32[i]) == fl::f32_bits(a32[i] + b32[i]));
            assert(fl::f32_bits(d32[i]) == fl::f32_bits(a32[i] - b32[i]));
            assert(fl::f32_bits(m32[i]) == fl::f32_bits(a32[i] * 2.75f32));
        }
    }
}

// Column-major `rows` x `cols` elements of `next`.
fn large_mat(r: &mut u64, rows: usize, cols: usize) LargeMat<f64> {
    return LargeMat::<f64>::from_slice(rows, cols, values(r, rows * cols)[0..rows * cols]);
}

// Element (i, j) of `a * b` by its definition: the fused chain over p in order from +0.0.
const fn chain(a: &LargeMat<f64>, b: &LargeMat<f64>, i: usize, j: usize) f64 {
    let mut s: f64 = 0.0;
    for p in 0..a.cols() {
        s = a.get(i, p).mul_add(b.get(p, j), s);
    }
    return s;
}

@test
fn large_products_are_the_fused_chain() {
    let mut r: u64 = 23;
    let shapes: [[usize; 3]; 8] = [
        [1, 1, 1],
        [3, 5, 7],
        [16, 16, 16],
        [33, 17, 40],
        [64, 64, 64],
        [40, 1, 3],
        [1, 70, 35],
        [70, 35, 45],
    ];
    for s in shapes {
        let (m, k, n) = (s[0], s[1], s[2]);
        let a = large_mat(&mut r, m, k);
        let b = large_mat(&mut r, k, n);
        let c = &a * &b;
        assert(c.rows() == m && c.cols() == n);
        for i in 0..m {
            for j in 0..n {
                assert(fl::f64_bits(c.get(i, j)) == fl::f64_bits(chain(&a, &b, i, j)));
            }
        }
        // Matrix times vector: below 32 rows the lanes, from 32 on the matrix kernel.
        let x = LargeVec::<f64>::from_slice(values(&mut r, k)[0..k]);
        let y = &a * &x;
        let xm = LargeMat::<f64>::from_slice(k, 1, x.as_slice());
        for i in 0..m {
            assert(fl::f64_bits(y[i]) == fl::f64_bits(chain(&a, &xm, i, 0)));
        }
    }
}

@test
fn large_matrix_shape_and_access() {
    let m = LargeMat::<f32>::from_mat(mat2x3::cols(vec3::new(1.0, 2.0, 3.0), vec3::new(4.0, 5.0, 6.0)));
    assert(m.rows() == 3 && m.cols() == 2);
    assert(m.get(2, 0) == 3.0 && m.get(0, 1) == 4.0);
    assert(m.column(1)[2] == 6.0);
    let t = m.transpose();
    assert(t.rows() == 2 && t.cols() == 3 && t.get(1, 2) == 6.0 && t.get(0, 1) == 2.0);
    let mut i = LargeMat::<f32>::identity(3);
    let p = &i * &m;
    for k in 0..m.as_slice().len() {
        assert(p.as_slice()[k] == m.as_slice()[k]);
    }
    i.set(1, 1, 5.0);
    assert(i.get(1, 1) == 5.0 && i.clone().get(1, 1) == 5.0);
    // Blocked SIMD transpose above tile sizes, with non-multiple edges in both dimensions, for f32 and f64.
    let mut big = LargeMat::<f64>::zeros(70, 45);
    let mut big32 = LargeMat::<f32>::zeros(70, 45);
    for r in 0..70usize {
        for c in 0..45usize {
            big.set(r, c, (r * 100 + c) as f64);
            big32.set(r, c, (r * 100 + c) as f32);
        }
    }
    let big_t = big.transpose();
    let big32_t = big32.transpose();
    assert(big_t.rows() == 45 && big_t.cols() == 70);
    assert(big32_t.rows() == 45 && big32_t.cols() == 70);
    for r in 0..70usize {
        for c in 0..45usize {
            assert(big_t.get(c, r) == big.get(r, c));
            assert(big32_t.get(c, r) == big32.get(r, c));
        }
    }
}

@test
fn mul_fused_is_the_fused_chain() {
    let mut r: u64 = 31;
    let mut a = Mat::<f32, 5, 3>::zero();
    let mut b = Mat::<f32, 4, 5>::zero();
    for j in 0..5usize {
        for i in 0..3usize {
            a[j][i] = next(&mut r);
        }
        for q in 0..4usize {
            b[q][j] = next(&mut r);
        }
    }
    let c = mul_fused(a, b);
    for q in 0..4usize {
        for i in 0..3usize {
            let mut s: f32 = 0.0;
            for p in 0..5usize {
                s = a[p][i].mul_add(b[q][p], s);
            }
            assert(fl::f32_bits(c[q][i]) == fl::f32_bits(s));
        }
    }
    let x = mat2::cols(vec2::new(2.0, -3.0), vec2::new(0.5, 7.0));
    assert(mul_fused(mat2::identity(), x) == x);
    // Medium shapes crossing the 1,024 multiply-add threshold (8x8 inline, 16x16 matrix kernel).
    let mut m8 = Mat::<f32, 8, 8>::zero();
    for j in 0..8usize {
        for i in 0..8usize {
            m8[j][i] = next(&mut r);
        }
    }
    let f8 = mul_fused(m8, m8);
    for q in 0..8usize {
        for i in 0..8usize {
            let mut s: f32 = 0.0;
            for p in 0..8usize {
                s = m8[p][i].mul_add(m8[q][p], s);
            }
            assert(fl::f32_bits(f8[q][i]) == fl::f32_bits(s));
        }
    }
    let mut m16 = Mat::<f32, 16, 16>::zero();
    for j in 0..16usize {
        for i in 0..16usize {
            m16[j][i] = next(&mut r);
        }
    }
    let f16 = mul_fused(m16, m16);
    for q in 0..16usize {
        for i in 0..16usize {
            let mut s: f32 = 0.0;
            for p in 0..16usize {
                s = m16[p][i].mul_add(m16[q][p], s);
            }
            assert(fl::f32_bits(f16[q][i]) == fl::f32_bits(s));
        }
    }
    // Larger matrices dispatch to the matrix kernel: the same chain as `LargeMat`'s product.
    let mut big = Mat::<f64, 32, 32>::zero();
    for j in 0..32usize {
        for i in 0..32usize {
            big[j][i] = next(&mut r);
        }
    }
    let f = mul_fused(big, big);
    let lb = LargeMat::<f64>::from_mat(big);
    let lp = &lb * &lb;
    for j in 0..32usize {
        for i in 0..32usize {
            assert(fl::f64_bits(f[j][i]) == fl::f64_bits(lp.get(i, j)));
            assert(fl::f64_bits(lp.get(i, j)) == fl::f64_bits(chain(&lb, &lb, i, j)));
        }
    }
}

// A dot product of different lengths panics ("LargeVec::dot: the lengths differ"); nothing else in the
// body can.
@test(should_panic)
fn large_dot_of_different_lengths_panics() {
    let a = LargeVec::<f32>::zeros(3);
    let b = LargeVec::<f32>::zeros(4);
    let _ = a.dot(&b);
}

// A product whose left column count is not the right row count panics.
@test(should_panic)
fn large_product_of_mismatched_shapes_panics() {
    let a = LargeMat::<f64>::zeros(2, 3);
    let b = LargeMat::<f64>::zeros(2, 3);
    let _ = &a * &b;
}

// Matrix products and dot products of the large types, checked against the fused chain and hashed.
const LARGE_KERNELS: str<'static> = M"(import std::math::fused as *;
import std::float as fl;

fn next(r: &mut u64) u64 {
    *r ^= *r << 13;
    *r ^= *r >> 7;
    *r ^= *r << 17;
    return *r;
}

fn val(r: &mut u64) f64 {
    return ((next(r) >> 11) as f64 / 9007199254740992.0 - 0.5) * 8.0;
}

fn mix(h: u64, v: u64) u64 {
    return (h ^ v).wrapping_mul(0x100000001b3);
}

fn main() i32 {
    let mut r: u64 = 0x9E3779B97F4A7C15;
    let shapes: [[usize; 3]; 5] = [[3, 5, 7], [33, 17, 65], [64, 64, 64], [100, 31, 1], [129, 3, 130]];
    let mut bad: u64 = 0;
    let mut hash: u64 = 0xcbf29ce484222325;
    for s in shapes {
        let (m, k, n) = (s[0], s[1], s[2]);
        let mut a = LargeMat::<f64>::zeros(m, k);
        let mut b = LargeMat::<f32>::zeros(k, n);
        let mut x = LargeVec::<f64>::zeros(k);
        for i in 0..m {
            for p in 0..k {
                a.set(i, p, val(&mut r));
            }
        }
        for p in 0..k {
            x[p] = val(&mut r);
            for j in 0..n {
                b.set(p, j, val(&mut r) as f32);
            }
        }
        let b2 = b.transpose();
        let c = &b2 * &b;
        let y = &a * &x;
        for i in 0..n {
            for j in 0..n {
                let mut s32: f32 = 0.0;
                for p in 0..k {
                    s32 = b2.get(i, p).mul_add(b.get(p, j), s32);
                }
                if fl::f32_bits(c.get(i, j)) != fl::f32_bits(s32) {
                    bad += 1;
                }
                hash = mix(hash, fl::f32_bits(c.get(i, j)));
            }
        }
        for i in 0..m {
            let mut s64: f64 = 0.0;
            for p in 0..k {
                s64 = a.get(i, p).mul_add(x[p], s64);
            }
            if fl::f64_bits(y[i]) != fl::f64_bits(s64) {
                bad += 1;
            }
            hash = mix(hash, fl::f64_bits(y[i]));
        }
        hash = mix(hash, fl::f64_bits(x.dot(&x)));
    }
    println("mismatches {} hash {}", bad, hash);
    return bad as i32;
}
)";

// The run of `p`'s program with `env` (NAME=VALUE pairs): its output, or "fail".
fn kernels_run(p: &cli::Proj, env: str) String {
    let root = p.dir();
    let mut cmd = format("\"{}/app\"", root);
    let mut out = format("{}/.out", root);
    let mut err = format("{}/.err", root);
    let rc = cli::run_with(cmd.cstr(), null, out.cstr(), err.cstr(), env);
    if rc != 0 {
        eprintln("[{}]: exit {}: {}", env, rc, cli::read_text(&err).as_str());
        return String::from_str("fail");
    }
    return cli::read_text(&out);
}

// The machine's kernels (SME where the CPU has them) and the portable ones (`SC_CPU_OFF`) give the
// fused chain, so the same bits.
@test
fn large_kernels_agree() {
    let p = cli::proj_new();
    p.mkfile("main.spc", LARGE_KERNELS);
    let root = p.dir();
    let b = p.run_raw(format("build \"{}/main.spc\" -o \"{}/app\"", root, root).as_str());
    if !b.ok() {
        b.show();
    }
    assert(b.ok(), "the program builds");
    let with = kernels_run(&p, "");
    let without = kernels_run(&p, "SC_CPU_OFF=0xFFFFFFFFFFFFFFFF");
    assert(with.starts_with("mismatches 0 "), "the products equal the fused chain");
    assert(with == without, "the machine's kernels and the portable ones agree");
}
