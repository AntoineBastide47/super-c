// Tests for x86-64 AVX2 (x86-64-v3) and AVX-512 (x86-64-v4) vector lowering.
// Verifies runtime (-O3) behavior and `inspect` output across targets.
import tests::cli_harness as cli;

const SUITE_SRC: str = M"(import std::math as math;
import std::simd as simd;

@noinline
@export("extract_f32x8")
fn extract_f32x8(a: &[f32; 8], b: &[f32; 8]) f32 {
    let v = simd::Simd::<f32, 8>::from_array(*a) * simd::Simd::<f32, 8>::from_array(*b);
    return v.extract::<0>() + v.extract::<1>() + v.extract::<2>() + v.extract::<3>() + v.extract::<4>() + v.extract::<5>() + v.extract::<6>() + v.extract::<7>();
}

@noinline
@export("extract_f32x16")
fn extract_f32x16(a: &[f32; 16], b: &[f32; 16]) f32 {
    let v = simd::Simd::<f32, 16>::from_array(*a) * simd::Simd::<f32, 16>::from_array(*b);
    return v.extract::<0>() + v.extract::<1>() + v.extract::<2>() + v.extract::<3>() + v.extract::<4>() + v.extract::<5>() + v.extract::<6>() + v.extract::<7>() + v.extract::<8>() + v.extract::<9>() + v.extract::<10>() + v.extract::<11>() + v.extract::<12>() + v.extract::<13>() + v.extract::<14>() + v.extract::<15>();
}

@noinline
@export("extract_i32x8")
fn extract_i32x8(a: &[i32; 8], b: &[i32; 8]) i32 {
    let v = simd::Simd::<i32, 8>::from_array(*a).wrapping_add(simd::Simd::<i32, 8>::from_array(*b));
    return v.extract::<0>().wrapping_add(v.extract::<1>()).wrapping_add(v.extract::<2>()).wrapping_add(v.extract::<3>()).wrapping_add(v.extract::<4>()).wrapping_add(v.extract::<5>()).wrapping_add(v.extract::<6>()).wrapping_add(v.extract::<7>());
}

@noinline
@export("extract_lane0_f32x8")
fn extract_lane0_f32x8(a: &[f32; 8], b: &[f32; 8]) f32 {
    let v = simd::Simd::<f32, 8>::from_array(*a) + simd::Simd::<f32, 8>::from_array(*b);
    return v.extract::<0>();
}

@noinline
@export("fmax_f32_fn")
fn fmax_f32_fn(a: f32, b: f32) f32 {
    return if a > b {
        a
    } else {
        b
    };
}

@noinline
@export("fmin_f64_fn")
fn fmin_f64_fn(a: f64, b: f64) f64 {
    return if a < b {
        a
    } else {
        b
    };
}

@noinline
@export("fsub_pair")
fn fsub_pair(a: f32, b: f32, out: &mut [f32; 2]) {
    out[0] = a - b;
    out[1] = b - a;
}

@noinline
@export("fma_loop_f32")
fn fma_loop_f32(a: []f32, b: []f32, c: []f32, dst: []mut f32) {
    let n = a.len().min(b.len()).min(c.len()).min(dst.len());
    for i in 0..n {
        dst[i] = math::fma(a[i], b[i], c[i]);
    }
}

@noinline
@export("fma_loop_f64")
fn fma_loop_f64(a: []f64, b: []f64, c: []f64, dst: []mut f64) {
    let n = a.len().min(b.len()).min(c.len()).min(dst.len());
    for i in 0..n {
        dst[i] = math::fma(a[i], b[i], c[i]);
    }
}

@noinline
@export("fma_const_c_f64")
fn fma_const_c_f64(a: f64, b: f64, c: f64, out: &mut [f64; 2]) {
    out[0] = math::fma(a, b, c);
    out[1] = c;
}

@noinline
@export("sqrt_loop_f64")
fn sqrt_loop_f64(src: []f64, dst: []mut f64) {
    let n = src.len().min(dst.len());
    for i in 0..n {
        dst[i] = math::sqrt(src[i]);
    }
}

@noinline
@export("abs_loop_f64")
fn abs_loop_f64(src: []f64, dst: []mut f64) {
    let n = src.len().min(dst.len());
    for i in 0..n {
        dst[i] = math::abs(src[i]);
    }
}

@noinline
@export("cvt_f32_to_f64")
fn cvt_f32_to_f64(src: []f32, dst: []mut f64) {
    let n = src.len().min(dst.len());
    for i in 0..n {
        dst[i] = src[i];
    }
}

@noinline
@export("str_trim_eq")
fn str_trim_eq(a: str, b: str) bool {
    return a.trim() == b.trim();
}

@noinline
@export("count_eq")
fn count_eq(a: []u8, target: u8) usize {
    let mut c: usize = 0;
    for i in 0..a.len() {
        if a[i] == target {
            c += 1;
        }
    }
    return c;
}

@noinline
@export("sum_if_gt_i32")
fn sum_if_gt_i32(a: []i32, b: []i32, x: []i32) i32 {
    let n = a.len().min(b.len()).min(x.len());
    let mut s: i32 = 0;
    for i in 0..n {
        if a[i] > b[i] {
            s = s.wrapping_add(x[i]);
        }
    }
    return s;
}

@noinline
@export("axpy_f64")
fn axpy_f64(y: []mut f64, x: []f64, a: f64) {
    let n = y.len().min(x.len());
    for i in 0..n {
        y[i] = a * x[i] + y[i];
    }
}

@noinline
@export("vsel_u8x32")
fn vsel_u8x32(a: &[u8; 32], b: &[u8; 32], t: &[u8; 32], f: &[u8; 32], out: &mut [u8; 32]) {
    let va = simd::Simd::<u8, 32>::from_array(*a);
    let vb = simd::Simd::<u8, 32>::from_array(*b);
    let vt = simd::Simd::<u8, 32>::from_array(*t);
    let vf = simd::Simd::<u8, 32>::from_array(*f);
    *out = va.equal(vb).choose(vt, vf).to_array();
}

@noinline
@export("vsel_i32x8_add")
fn vsel_i32x8_add(a: &[i32; 8], b: &[i32; 8], acc: &[i32; 8], x: &[i32; 8], out: &mut [i32; 8]) {
    let va = simd::Simd::<i32, 8>::from_array(*a);
    let vb = simd::Simd::<i32, 8>::from_array(*b);
    let vacc = simd::Simd::<i32, 8>::from_array(*acc);
    let vx = simd::Simd::<i32, 8>::from_array(*x);
    *out = va.greater_than(vb).choose(vacc.wrapping_add(vx), vacc).to_array();
}

@noinline
@export("vsel_i32x4_add")
fn vsel_i32x4_add(a: &[i32; 4], b: &[i32; 4], acc: &[i32; 4], x: &[i32; 4], out: &mut [i32; 4]) {
    let va = simd::Simd::<i32, 4>::from_array(*a);
    let vb = simd::Simd::<i32, 4>::from_array(*b);
    let vacc = simd::Simd::<i32, 4>::from_array(*acc);
    let vx = simd::Simd::<i32, 4>::from_array(*x);
    *out = va.greater_than(vb).choose(vacc.wrapping_add(vx), vacc).to_array();
}

@noinline
@export("choose_f32x2_v3")
fn choose_f32x2_v3(a: &[f32; 2], b: &[f32; 2], m: &[i32; 2], out: &mut [f32; 2]) {
    let va = simd::Simd::<f32, 2>::from_array(*a);
    let vb = simd::Simd::<f32, 2>::from_array(*b);
    let vm = simd::Simd::<i32, 2>::from_array(*m);
    let z = simd::Simd::<i32, 2>::splat(0);
    let c0 = vm.equal(z);
    let c1 = vm.greater_than(z);
    let r = c0.choose(va, vb);
    *out = c1.choose(r + va, r + vb).to_array();
}

fn check_f32_bits(a: f32, b: f32) bool {
    return a.to_bits() == b.to_bits();
}

fn check_f64_bits(a: f64, b: f64) bool {
    return a.to_bits() == b.to_bits();
}

fn main() i32 {
    // extracts
    let a8: [f32; 8] = [1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0];
    let b8: [f32; 8] = [2.0, 0.5, 1.0, 2.0, 3.0, 4.0, 5.0, 6.0];
    if !check_f32_bits(extract_f32x8(&a8, &b8), 136.0f32) {
        return 1;
    }
    if !check_f32_bits(extract_lane0_f32x8(&a8, &b8), 3.0f32) {
        return 2;
    }
    let a16: [f32; 16] = [1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0, 9.0, 10.0, 11.0, 12.0, 13.0, 14.0, 15.0, 16.0];
    let b16: [f32; 16] = [1.0; 16];
    if !check_f32_bits(extract_f32x16(&a16, &b16), 136.0f32) {
        return 3;
    }
    let ia8: [i32; 8] = [1, 2, 3, 4, 5, 6, 7, 8];
    let ib8: [i32; 8] = [10, 20, 30, 40, 50, 60, 70, 80];
    if extract_i32x8(&ia8, &ib8) != 396 {
        return 4;
    }

    // IEEE-754 fmax/fmin (+0.0, -0.0, NaN), fsub_pair, FMA
    let pz32: f32 = 0.0;
    let nz32: f32 = -0.0;
    let nan32 = f32::from_bits(0x7FC00001u32);
    if !check_f32_bits(fmax_f32_fn(3.0, 5.0), 5.0) {
        return 5;
    }
    if !check_f32_bits(fmax_f32_fn(pz32, nz32), nz32) {
        return 6;
    }
    if !check_f32_bits(fmax_f32_fn(nz32, pz32), pz32) {
        return 7;
    }
    if !check_f32_bits(fmax_f32_fn(nan32, 2.0), 2.0) {
        return 8;
    }
    if !check_f32_bits(fmax_f32_fn(2.0, nan32), nan32) {
        return 9;
    }
    let pz64: f64 = 0.0;
    let nz64: f64 = -0.0;
    let nan64 = f64::from_bits(0x7FF8000000000001u64);
    if !check_f64_bits(fmin_f64_fn(3.0, 5.0), 3.0) {
        return 10;
    }
    if !check_f64_bits(fmin_f64_fn(pz64, nz64), nz64) {
        return 11;
    }
    if !check_f64_bits(fmin_f64_fn(nz64, pz64), pz64) {
        return 12;
    }
    if !check_f64_bits(fmin_f64_fn(nan64, 2.0), 2.0) {
        return 13;
    }
    if !check_f64_bits(fmin_f64_fn(2.0, nan64), nan64) {
        return 14;
    }

    let mut sub_out: [f32; 2] = [0.0; 2];
    fsub_pair(7.5, 2.5, &mut sub_out);
    if !check_f32_bits(sub_out[0], 5.0) || !check_f32_bits(sub_out[1], -5.0) {
        return 15;
    }

    let mut fma_c_out: [f64; 2] = [0.0; 2];
    fma_const_c_f64(3.0, 4.0, 5.0, &mut fma_c_out);
    if !check_f64_bits(fma_c_out[0], 17.0) || !check_f64_bits(fma_c_out[1], 5.0) {
        return 16;
    }

    let mut fa = [0.0f32; 37];
    let mut fb = [0.0f32; 37];
    let mut fc = [0.0f32; 37];
    let mut fd = [0.0f32; 37];
    for i in 0..37 {
        fa[i] = i as f32 + 1.0;
        fb[i] = 2.0;
        fc[i] = 0.5;
    }
    fma_loop_f32(&fa[0..37], &fb[0..37], &fc[0..37], &mut fd[0..37]);
    for i in 0..37 {
        if !check_f32_bits(fd[i], (i as f32 + 1.0) * 2.0 + 0.5) {
            return 17;
        }
    }

    let mut da = [0.0f64; 19];
    let mut db = [0.0f64; 19];
    let mut dc = [0.0f64; 19];
    let mut dd = [0.0f64; 19];
    for i in 0..19 {
        da[i] = (i + 1) as f64;
        db[i] = 3.0;
        dc[i] = 0.25;
    }
    fma_loop_f64(&da[0..19], &db[0..19], &dc[0..19], &mut dd[0..19]);
    for i in 0..19 {
        if !check_f64_bits(dd[i], (i + 1) as f64 * 3.0 + 0.25) {
            return 18;
        }
    }

    // sqrt, abs, cvt
    let mut sq_in = [0.0f64; 19];
    let mut sq_out = [0.0f64; 19];
    for i in 0..19 {
        sq_in[i] = ((i + 1) * (i + 1)) as f64;
    }
    sqrt_loop_f64(&sq_in[0..19], &mut sq_out[0..19]);
    for i in 0..19 {
        if !check_f64_bits(sq_out[i], (i + 1) as f64) {
            return 19;
        }
    }
    let mut ab_in = [0.0f64; 19];
    let mut ab_out = [0.0f64; 19];
    for i in 0..19 {
        let v = (i + 1) as f64;
        ab_in[i] = if (i & 1) == 0 {
            -v
        } else {
            v
        };
    }
    abs_loop_f64(&ab_in[0..19], &mut ab_out[0..19]);
    for i in 0..19 {
        if !check_f64_bits(ab_out[i], (i + 1) as f64) {
            return 20;
        }
    }
    let mut cv_out = [0.0f64; 37];
    cvt_f32_to_f64(&fa[0..37], &mut cv_out[0..37]);
    for i in 0..37 {
        if !check_f64_bits(cv_out[i], fa[i]) {
            return 21;
        }
    }

    // str_trim_eq across > 128B leading/trailing whitespace
    let s1 = "                                                                \t\n\rhello world   \r\n";
    let s2 = "\t\t\t                                                                hello world\n";
    let s3 = "                                                                hello other   ";
    if !str_trim_eq(s1, s2) || str_trim_eq(s1, s3) {
        return 22;
    }

    // count_eq, sum_if_gt_i32, axpy_f64, vsel_u8x32, vsel_i32x8_add, vsel_i32x4_add
    let mut buf = [0u8; 213];
    for i in 0..213 {
        buf[i] = if (i % 7) == 0 {
            42u8
        } else {
            (i & 31) as u8
        };
    }
    for n in 0..214 {
        let mut ref_c: usize = 0;
        for i in 0..n {
            if buf[i] == 42u8 {
                ref_c += 1;
            }
        }
        if count_eq(&buf[0..n], 42u8) != ref_c {
            return 23;
        }
    }

    let mut sa = [0i32; 73];
    let mut sb = [0i32; 73];
    let mut sx = [0i32; 73];
    for i in 0..73 {
        sa[i] = (i * 3) % 11;
        sb[i] = (i * 5) % 11;
        sx[i] = i + 1;
    }
    for n in 0..74 {
        let mut ref_s: i32 = 0;
        for i in 0..n {
            if sa[i] > sb[i] {
                ref_s = ref_s.wrapping_add(sx[i]);
            }
        }
        if sum_if_gt_i32(&sa[0..n], &sb[0..n], &sx[0..n]) != ref_s {
            return 24;
        }
    }

    let mut ay = [1.0f64; 23];
    let mut ax = [0.0f64; 23];
    for i in 0..23 {
        ax[i] = i as f64;
    }
    axpy_f64(&mut ay[0..23], &ax[0..23], 2.5);
    for i in 0..23 {
        if !check_f64_bits(ay[i], 2.5 * i as f64 + 1.0) {
            return 25;
        }
    }

    let mut u8a = [0u8; 32];
    let mut u8b = [0u8; 32];
    let mut u8t = [0u8; 32];
    let mut u8f = [0u8; 32];
    let mut u8o = [0u8; 32];
    for i in 0..32 {
        u8a[i] = (i & 3) as u8;
        u8b[i] = 2u8;
        u8t[i] = 100u8 + i as u8;
        u8f[i] = 10u8 + i as u8;
    }
    vsel_u8x32(&u8a, &u8b, &u8t, &u8f, &mut u8o);
    for i in 0..32 {
        let exp = if u8a[i] == u8b[i] {
            u8t[i]
        } else {
            u8f[i]
        };
        if u8o[i] != exp {
            return 26;
        }
    }

    let v8a: [i32; 8] = [5, 1, 9, 2, 8, 3, 7, 4];
    let v8b: [i32; 8] = [3, 4, 5, 6, 7, 8, 9, 1];
    let v8acc: [i32; 8] = [10, 20, 30, 40, 50, 60, 70, 80];
    let v8x: [i32; 8] = [1, 2, 3, 4, 5, 6, 7, 8];
    let mut v8o: [i32; 8] = [0; 8];
    vsel_i32x8_add(&v8a, &v8b, &v8acc, &v8x, &mut v8o);
    for i in 0..8 {
        let exp = if v8a[i] > v8b[i] {
            v8acc[i] + v8x[i]
        } else {
            v8acc[i]
        };
        if v8o[i] != exp {
            return 27;
        }
    }

    let v4a: [i32; 4] = [5, 1, 9, 2];
    let v4b: [i32; 4] = [3, 4, 5, 6];
    let v4acc: [i32; 4] = [10, 20, 30, 40];
    let v4x: [i32; 4] = [1, 2, 3, 4];
    let mut v4o: [i32; 4] = [0; 4];
    vsel_i32x4_add(&v4a, &v4b, &v4acc, &v4x, &mut v4o);
    for i in 0..4 {
        let exp = if v4a[i] > v4b[i] {
            v4acc[i] + v4x[i]
        } else {
            v4acc[i]
        };
        if v4o[i] != exp {
            return 28;
        }
    }

    let c2a: [f32; 2] = [10.0, 20.0];
    let c2b: [f32; 2] = [3.0, 4.0];
    let c2m: [i32; 2] = [0, 1];
    let mut c2o: [f32; 2] = [0.0; 2];
    choose_f32x2_v3(&c2a, &c2b, &c2m, &mut c2o);
    if !check_f32_bits(c2o[0], 13.0) || !check_f32_bits(c2o[1], 24.0) {
        return 29;
    }

    return 0;
}
)";

fn fn_asm_exact<'a>(out: str<'a>, name: str) str<'a> {
    let hdr = format("\n{}:\n", name);
    let mut start: usize = 0;
    let mut found = false;
    let first = format("{}:\n", name);
    if out.starts_with(&first) {
        start = 0;
        found = true;
    } else {
        let pos = out.find(&hdr);
        if pos >= 0 {
            start = pos as usize + 1;
            found = true;
        }
    }
    assert(found, format("missing asm for {}", name).as_str());
    let mut i = start;
    while i < out.len() && out[i] != '\n' as u8 {
        i += 1;
    }
    let mut end = out.len();
    while i + 1 < out.len() {
        if out[i] == '\n' as u8 && out[i + 1] == '\n' as u8 {
            end = i + 1;
            break;
        }
        i += 1;
    }
    return out.slice(start, end);
}

fn fn_asm_prefix<'a>(out: str<'a>, prefix: str) str<'a> {
    let first = format("{}__fs", prefix);
    let hdr = format("\n{}__fs", prefix);
    let mut start: usize = 0;
    if out.starts_with(&first) {
        start = 0;
    } else {
        let pos = out.find(&hdr);
        if pos < 0 {
            return fn_asm_exact(out, prefix);
        }
        start = pos as usize + 1;
    }
    let mut i = start;
    while i < out.len() && out[i] != '\n' as u8 {
        i += 1;
    }
    let mut end = out.len();
    while i + 1 < out.len() {
        if out[i] == '\n' as u8 && out[i + 1] == '\n' as u8 {
            end = i + 1;
            break;
        }
        i += 1;
    }
    return out.slice(start, end);
}

fn count_substr(hay: str, needle: str) usize {
    if needle.len() == 0 || needle.len() > hay.len() {
        return 0;
    }
    let mut c: usize = 0;
    let mut pos: usize = 0;
    while pos + needle.len() <= hay.len() {
        let off = hay.slice(pos, hay.len()).find(needle);
        if off >= 0 {
            c += 1;
            pos += off as usize + needle.len();
        } else {
            break;
        }
    }
    return c;
}

fn check_v1_invariants(out: str) {
    let fmax_a = fn_asm_exact(out, "fmax_f32_fn");
    assert(fmax_a.contains("maxss") && !fmax_a.contains("ucomiss"), fmax_a);
    let fmin_a = fn_asm_exact(out, "fmin_f64_fn");
    assert(fmin_a.contains("minsd") && !fmin_a.contains("ucomisd"), fmin_a);
}

fn check_v3_invariants(out: str) {
    // lane 0 coalesces directly with zero extract; upper 128-bit chunk extracted ONCE in FP domain.
    let l0 = fn_asm_prefix(out, "extract_lane0_f32x8");
    assert(!l0.contains("vextract"), l0);
    let e8f = fn_asm_prefix(out, "extract_f32x8");
    assert_eq(count_substr(e8f, "vextractf128"), 1);
    assert_eq(count_substr(e8f, "vextracti128"), 0);
    let e8i = fn_asm_prefix(out, "extract_i32x8");
    // Chunk 1 extract after `vpaddd`: exactly 1 `vextracti128` after `vpaddd`.
    let p_add = e8i.find("vpaddd");
    assert(p_add >= 0, e8i);
    let tail = e8i.slice(p_add as usize, e8i.len());
    assert_eq(count_substr(tail, "vextracti128"), 1);

    // 3-op AVX scalar ALU + FMA231/213 with zero redundant vmovaps.
    let fmax_a = fn_asm_exact(out, "fmax_f32_fn");
    assert(fmax_a.contains("vmaxss") && !fmax_a.contains("vmovaps"), fmax_a);
    let fmin_a = fn_asm_exact(out, "fmin_f64_fn");
    assert(fmin_a.contains("vminsd") && !fmin_a.contains("vmovaps"), fmin_a);
    let fsub_a = fn_asm_exact(out, "fsub_pair");
    assert(fsub_a.contains("vsubss") && !fsub_a.contains("vmovaps"), fsub_a);
    let fma32 = fn_asm_exact(out, "fma_loop_f32");
    assert(!fma32.contains("vmovaps"), fma32);
    let fma64 = fn_asm_exact(out, "fma_loop_f64");
    assert(!fma64.contains("vmovaps"), fma64);
    let fmac = fn_asm_exact(out, "fma_const_c_f64");
    assert(!fmac.contains("vmovaps"), fmac);
    let axpy = fn_asm_exact(out, "axpy_f64");
    assert(!axpy.contains("vmovaps"), axpy);

    // vsqrtsd/vcvtss2sd set vvvv=src (no false dep on dst), and no %ymm copy on scalar FP.
    let sq = fn_asm_exact(out, "sqrt_loop_f64");
    assert(sq.contains("vsqrtsd %xmm"), sq);
    assert(!sq.contains("vmovaps %ymm"), sq);
    // Verify `vsqrtsd %xmmS, %xmmS, %xmmD` has matching first two operands.
    let p_sq = sq.find("vsqrtsd %xmm");
    assert(p_sq >= 0, sq);
    let ps = p_sq as usize;
    let nl = sq.slice(ps, sq.len()).find("\n");
    let line_end = if nl >= 0 {
        ps + nl as usize
    } else {
        sq.len()
    };
    let line = sq.slice(ps, line_end);
    assert(
        line.contains("%xmm0, %xmm0") || line.contains("%xmm1, %xmm1") || line.contains("%xmm2, %xmm2") || line.contains(
            "%xmm3, %xmm3",
        ) || line.contains("%xmm4, %xmm4") || line.contains("%xmm5, %xmm5") || line.contains("%xmm6, %xmm6") || line.contains(
            "%xmm7, %xmm7",
        ),
        line,
    );
    let ab = fn_asm_exact(out, "abs_loop_f64");
    assert(!ab.contains("vmovaps %ymm"), ab);
    let cv = fn_asm_exact(out, "cvt_f32_to_f64");
    assert(!cv.contains("vmovaps %ymm"), cv);

    // str_trim_eq folds 32B constants into vpcmpeqb (%rip), no stack spills, reduced vpcmpeqd.
    let trim = fn_asm_exact(out, "str_trim_eq");
    assert_eq(count_substr(trim, "vmovdqu (%rip)"), 0);
    assert(!trim.contains("vmovdqu (%rsp)"), trim);
    assert(count_substr(trim, "vpcmpeqb (%rip)") >= 8, trim);
    assert(count_substr(trim, "vpcmpeqd") <= 4, trim);

    // Sub-256-bit integer compares on AVX use 3-op VEX forms without clobbering SV2 (%xmm5).
    let cf2 = fn_asm_prefix(out, "choose_f32x2_v3");
    assert(cf2.contains("vpcmpeqd %xmm"), cf2);
    assert(cf2.contains("vpcmpgtd %xmm"), cf2);
    assert(!cf2.contains("vmovaps "), cf2);
}

fn check_v4_invariants(out: str) {
    // lane 0 coalesces; 32B uses 1 vextractf128; 64B uses 3 FP-domain vextractf32x4 (0 vextracti32x4).
    let l0 = fn_asm_prefix(out, "extract_lane0_f32x8");
    assert(!l0.contains("vextract"), l0);
    let e8f = fn_asm_prefix(out, "extract_f32x8");
    assert_eq(count_substr(e8f, "vextractf128"), 1);
    assert_eq(count_substr(e8f, "vextracti128"), 0);
    let e16f = fn_asm_prefix(out, "extract_f32x16");
    assert_eq(count_substr(e16f, "vextracti32x4"), 0);
    assert_eq(count_substr(e16f, ".byte 0x62"), 3);

    // & on v4:
    let fmax_a = fn_asm_exact(out, "fmax_f32_fn");
    assert(fmax_a.contains("vmaxss") && !fmax_a.contains("vmovaps"), fmax_a);
    let fma32 = fn_asm_exact(out, "fma_loop_f32");
    assert(!fma32.contains("vmovdqa64"), fma32);
    let fma64 = fn_asm_exact(out, "fma_loop_f64");
    assert(!fma64.contains("vmovdqa64"), fma64);
    let ab = fn_asm_exact(out, "abs_loop_f64");
    assert(!ab.contains("vmovdqa64 %zmm"), ab);

    // on v4: 64B constants folded directly into vpcmpb (%rip).
    let trim = fn_asm_exact(out, "str_trim_eq");
    assert_eq(count_substr(trim, "vmovdqu64 (%rip)"), 0);
    assert(count_substr(trim, "vpcmpb $4, (%rip)") >= 8, trim);

    // no 512b latch copies in count_eq / sum_if_gt_i32, single tail vpcmpub/vpcmpud -> %k1,
    // fused masked vpaddb/vpaddd {%k1}, and AVX-512VL 256b vpblendmb / vpaddd {%k1}.
    let ceq = fn_asm_exact(out, "count_eq");
    assert_eq(count_substr(ceq, "vpcmpub $1,"), 1);
    assert(ceq.contains("vpaddb ") && ceq.contains("{%k1}"), ceq);
    assert(!ceq.contains("vpblendmb"), ceq);
    let sgt = fn_asm_exact(out, "sum_if_gt_i32");
    assert_eq(count_substr(sgt, "vpcmpud $1,"), 1);
    assert(sgt.contains("vpaddd ") && sgt.contains("{%k1}"), sgt);
    let vu8 = fn_asm_prefix(out, "vsel_u8x32");
    assert(vu8.contains("vpblendmb %ymm") && vu8.contains("{%k1}"), vu8);
    let vi8 = fn_asm_prefix(out, "vsel_i32x8_add");
    assert(vi8.contains("vpaddd %ymm") && vi8.contains("{%k1}"), vi8);
}

@test
fn x64_avx_runtime_o3() {
    let p = cli::proj_new();
    p.mkfile("main.spc", SUITE_SRC);
    let b = p.native_build("--profile=release", "main.spc");
    assert(b.ok(), b.text());
    let rc = p.run_bin();
    assert_eq(rc, 0);
}

@test
fn x64_avx_inspect_targets() {
    let p = cli::proj_new();
    p.mkfile("main.spc", SUITE_SRC);

    let r_v1 = cli::superc_in(p.dir(), "inspect -O3 --asm --target=linux --arch=x86_64 main.spc");
    assert(r_v1.ok(), r_v1.text());
    check_v1_invariants(r_v1.text());

    let r_v3 = cli::superc_in(p.dir(), "inspect -O3 --asm --target=linux --arch=x86_64 --target-cpu=x86-64-v3 main.spc");
    assert(r_v3.ok(), r_v3.text());
    check_v3_invariants(r_v3.text());

    let r_v4 = cli::superc_in(p.dir(), "inspect -O3 --asm --target=linux --arch=x86_64 --target-cpu=x86-64-v4 main.spc");
    assert(r_v4.ok(), r_v4.text());
    check_v4_invariants(r_v4.text());

    let r_win = cli::superc_in(
        p.dir(),
        "inspect -O3 --asm --target=windows --arch=x86_64 --target-cpu=x86-64-v3 main.spc",
    );
    assert(r_win.ok(), r_win.text());
    check_v3_invariants(r_win.text());
}
