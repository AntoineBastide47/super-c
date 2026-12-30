// Tests for ARM64 and Wasm32 codegen optimizations (NEON movi/rodata dedup,
// sparse switch binary search, mask reductions, checked multiply, subs fusion).
import stdio;
import lir::ir as *;
import lir::parse as lparse;
import lir::verify as verify;
import target::native as nat;
import target::table as tgt;
import target::a64asm as aa;
import tests::cli_harness as cli;

const SUITE_SRC: str = M"(import std::simd as simd;

// ---- ARM64 SIMD O_WCONST movi patterns, deduplication, and loop hoisting ----
@noinline
@export("wconst_arr_byte")
fn wconst_arr_byte(a: &[i8; 16]) [i8; 16] {
    let k = simd::Simd::<i8, 16>::from_array([
        0x5A, 0x5A, 0x5A, 0x5A, 0x5A, 0x5A, 0x5A, 0x5A,
        0x5A, 0x5A, 0x5A, 0x5A, 0x5A, 0x5A, 0x5A, 0x5A,
    ]);
    return (simd::Simd::<i8, 16>::from_array(*a) ^ k).to_array();
}

@noinline
@export("wconst_arr_half")
fn wconst_arr_half(a: &[u16; 8]) [u16; 8] {
    let k = simd::Simd::<u16, 8>::from_array([0x1200, 0x1200, 0x1200, 0x1200, 0x1200, 0x1200, 0x1200, 0x1200]);
    return (simd::Simd::<u16, 8>::from_array(*a) ^ k).to_array();
}

@noinline
@export("wconst_arr_word")
fn wconst_arr_word(a: &[u32; 4]) [u32; 4] {
    let k = simd::Simd::<u32, 4>::from_array([0x12000000, 0x12000000, 0x12000000, 0x12000000]);
    return (simd::Simd::<u32, 4>::from_array(*a) ^ k).to_array();
}

@noinline
@export("wconst_arr_mvni")
fn wconst_arr_mvni(a: &[u32; 4]) [u32; 4] {
    let k = simd::Simd::<u32, 4>::from_array([0xFFFFFEFF, 0xFFFFFEFF, 0xFFFFFEFF, 0xFFFFFEFF]);
    return (simd::Simd::<u32, 4>::from_array(*a) ^ k).to_array();
}

@noinline
@export("wconst_arr_mask64")
fn wconst_arr_mask64(a: &[u64; 2]) [u64; 2] {
    let k = simd::Simd::<u64, 2>::from_array([0xFF00FF00FF00FF00u64, 0xFF00FF00FF00FF00u64]);
    return (simd::Simd::<u64, 2>::from_array(*a) ^ k).to_array();
}

@noinline
@export("wconst_arr_f32")
fn wconst_arr_f32(a: &[f32; 4]) [f32; 4] {
    let k = simd::Simd::<f32, 4>::from_array([1.0, 1.0, 1.0, 1.0]);
    return (simd::Simd::<f32, 4>::from_array(*a) + k).to_array();
}

@noinline
@export("wconst_arr_f64")
fn wconst_arr_f64(a: &[f64; 2]) [f64; 2] {
    let k = simd::Simd::<f64, 2>::from_array([2.0, 2.0]);
    return (simd::Simd::<f64, 2>::from_array(*a) + k).to_array();
}

@noinline
@export("wconst_dup_in_fn")
fn wconst_dup_in_fn(a: &[u32; 4], b: &[u32; 4]) [u32; 4] {
    let k1 = simd::Simd::<u32, 4>::from_array([0x11223344, 0x55667788, 0x99AABBCC, 0xDDEEFF00]);
    let k2 = simd::Simd::<u32, 4>::from_array([0x11223344, 0x55667788, 0x99AABBCC, 0xDDEEFF00]);
    let t = simd::Simd::<u32, 4>::from_array(*a) ^ k1;
    let u = simd::Simd::<u32, 4>::from_array(*b).wrapping_add(k2);
    return (t ^ u).to_array();
}

@noinline
@export("wconst_rodata_loop")
fn wconst_rodata_loop(xs: [][u32; 4], out: []mut [u32; 4]) {
    let k = simd::Simd::<u32, 4>::from_array([0x11223344, 0x55667788, 0x99AABBCC, 0xDDEEFF00]);
    let n = xs.len().min(out.len());
    for i in 0..n {
        let v = simd::Simd::<u32, 4>::from_array(xs[i]);
        out[i] = (v ^ k).to_array();
    }
}

@noinline
fn xor_fold_arr(v: [u32; 4]) u32 {
    return v[0] ^ v[1] ^ v[2] ^ v[3];
}

@noinline
@export("wconst_rodata_loop_call")
fn wconst_rodata_loop_call(xs: [][u32; 4]) u32 {
    let k = simd::Simd::<u32, 4>::from_array([0x11223344, 0x55667788, 0x99AABBCC, 0xDDEEFF00]);
    let mut acc: u32 = 0;
    for i in 0..xs.len() {
        let v = simd::Simd::<u32, 4>::from_array(xs[i]);
        acc ^= xor_fold_arr((v ^ k).to_array());
    }
    return acc;
}

// ---- Mask<N>::any() and all() ----
@noinline
@export("mask_comb_all")
fn mask_comb_all(a: &[i32; 4], b: &[i32; 4], c: &[i32; 4]) bool {
    let va = simd::Simd::<i32, 4>::from_array(*a);
    let vb = simd::Simd::<i32, 4>::from_array(*b);
    let vc = simd::Simd::<i32, 4>::from_array(*c);
    return (va.equal(vb) & va.less_than(vc)).all();
}

@noinline
@export("mask_comb_any")
fn mask_comb_any(a: &[i32; 4], b: &[i32; 4], c: &[i32; 4]) bool {
    let va = simd::Simd::<i32, 4>::from_array(*a);
    let vb = simd::Simd::<i32, 4>::from_array(*b);
    let vc = simd::Simd::<i32, 4>::from_array(*c);
    return (va.equal(vb) & va.less_than(vc)).any();
}

@noinline
@export("mask_8b_any")
fn mask_8b_any(a: &[i8; 8], b: &[i8; 8]) bool {
    return simd::Simd::<i8, 8>::from_array(*a).equal(simd::Simd::<i8, 8>::from_array(*b)).any();
}

@noinline
@export("mask_8b_all")
fn mask_8b_all(a: &[i8; 8], b: &[i8; 8]) bool {
    return simd::Simd::<i8, 8>::from_array(*a).equal(simd::Simd::<i8, 8>::from_array(*b)).all();
}

@noinline
@export("mask_2s_any")
fn mask_2s_any(a: &[i32; 2], b: &[i32; 2]) bool {
    return simd::Simd::<i32, 2>::from_array(*a).equal(simd::Simd::<i32, 2>::from_array(*b)).any();
}

@noinline
@export("mask_2s_all")
fn mask_2s_all(a: &[i32; 2], b: &[i32; 2]) bool {
    return simd::Simd::<i32, 2>::from_array(*a).equal(simd::Simd::<i32, 2>::from_array(*b)).all();
}

@noinline
@export("mask_2d_all")
fn mask_2d_all(a: &[i64; 2], b: &[i64; 2]) bool {
    return simd::Simd::<i64, 2>::from_array(*a).equal(simd::Simd::<i64, 2>::from_array(*b)).all();
}

// ---- checked 64-bit / 32-bit multiply constants & LICM ----
@noinline @export("mulo_s64_2") fn mulo_s64_2(x: i64) Option<i64> { return x.checked_mul(2); }
@noinline @export("mulo_s64_4") fn mulo_s64_4(x: i64) Option<i64> { return x.checked_mul(4); }
@noinline @export("mulo_s64_m2") fn mulo_s64_m2(x: i64) Option<i64> { return x.checked_mul(-2); }
@noinline @export("mulo_s64_m4") fn mulo_s64_m4(x: i64) Option<i64> { return x.checked_mul(-4); }
@noinline @export("mulo_s64_3") fn mulo_s64_3(x: i64) Option<i64> { return x.checked_mul(3); }
@noinline @export("mulo_s64_m3") fn mulo_s64_m3(x: i64) Option<i64> { return x.checked_mul(-3); }
@noinline @export("mulo_s64_m1") fn mulo_s64_m1(x: i64) Option<i64> { return x.checked_mul(-1); }
@noinline @export("mulo_s64_min") fn mulo_s64_min(x: i64) Option<i64> { return x.checked_mul(i64::MIN); }
@noinline @export("mulo_s64_big") fn mulo_s64_big(x: i64) Option<i64> { return x.checked_mul(1000000000000000); }
@noinline @export("mulo_u64_3") fn mulo_u64_3(x: u64) Option<u64> { return x.checked_mul(3); }
@noinline @export("mulo_u64_8") fn mulo_u64_8(x: u64) Option<u64> { return x.checked_mul(8); }
@noinline @export("mulo_s32_3") fn mulo_s32_3(x: i32) Option<i32> { return x.checked_mul(3); }
@noinline @export("mulo_s32_m2") fn mulo_s32_m2(x: i32) Option<i32> { return x.checked_mul(-2); }

@noinline
@export("panic_mul_s32_3")
fn panic_mul_s32_3(x: i32) i32 {
    return x * 3;
}

@noinline
@export("ovf_mul_s32_3")
fn ovf_mul_s32_3(x: i32) (i32, bool) {
    return x.overflowing_mul(3);
}

@noinline
@export("ovf_mul_s64_3")
fn ovf_mul_s64_3(x: i64) (i64, bool) {
    return x.overflowing_mul(3);
}

@noinline
@export("ovf_mul_s64_m2")
fn ovf_mul_s64_m2(x: i64) (i64, bool) {
    return x.overflowing_mul(-2);
}

// ---- sub + cmp -> subs fusion (and negative checks) ----
@noinline
@export("clamp_sub_u32")
fn clamp_sub_u32(x: u32) u32 {
    return if x >= 1 { x - 1 } else { 0 };
}

@noinline
@export("sub5_cmp_s32")
fn sub5_cmp_s32(x: i32) i32 {
    let y = x.wrapping_sub(5);
    if x < 5 { return -1; }
    return y;
}

@noinline
@export("sub1_cmp_csel_s64")
fn sub1_cmp_csel_s64(x: i64, alt: i64) i64 {
    let y = x.wrapping_sub(1);
    return if x > 1 { y } else { alt };
}

@noinline
@export("sub1_branch_u64")
fn sub1_branch_u64(x: u64) u64 {
    let y = x.wrapping_sub(1);
    if x < 1 {
        return xor_fold_arr([10, 20, 30, 40]) as u64;
    }
    return y;
}

@noinline
@export("sat_sub1_u32_nofuse")
fn sat_sub1_u32_nofuse(x: u32) u32 {
    return if x > 0 { x - 1 } else { 0 };
}

@noinline
@export("sub_self_cmp_nofuse")
fn sub_self_cmp_nofuse(mut x: u32) u32 {
    x = x.wrapping_sub(1);
    if x == 1 { return 77; }
    return x;
}

fn main() i32 {
    // checks
    let b_in: [i8; 16] = [1, 2, 3, 4, 5, 6, 7, 8, -1, -2, -3, -4, 0, 127, -128, 0x5A];
    let b_out = wconst_arr_byte(&b_in);
    for i in 0..16usize {
        assert_eq(b_out[i], b_in[i] ^ 0x5A);
    }
    let h_in: [u16; 8] = [0, 1, 0x1200, 0xFFFF, 0x55AA, 0x1234, 0x8000, 0x00FF];
    let h_out = wconst_arr_half(&h_in);
    for i in 0..8usize {
        assert_eq(h_out[i], h_in[i] ^ 0x1200u16);
    }
    let w_in: [u32; 4] = [0, 0x12000000, 0xFFFFFFFF, 0x12345678];
    let w_out = wconst_arr_word(&w_in);
    for i in 0..4usize {
        assert_eq(w_out[i], w_in[i] ^ 0x12000000u32);
    }
    let m_out = wconst_arr_mvni(&w_in);
    for i in 0..4usize {
        assert_eq(m_out[i], w_in[i] ^ 0xFFFFFEFFu32);
    }
    let q_in: [u64; 2] = [0x0123456789ABCDEFu64, 0xFF00FF00FF00FF00u64];
    let q_out = wconst_arr_mask64(&q_in);
    assert_eq(q_out[0], q_in[0] ^ 0xFF00FF00FF00FF00u64);
    assert_eq(q_out[1], 0u64);
    let f32_in: [f32; 4] = [0.0, -1.0, 2.5, 10.0];
    let f32_out = wconst_arr_f32(&f32_in);
    assert_eq(f32_out[0], 1.0f32);
    assert_eq(f32_out[2], 3.5f32);
    let f64_in: [f64; 2] = [1.5, -2.0];
    let f64_out = wconst_arr_f64(&f64_in);
    assert_eq(f64_out[0], 3.5);
    assert_eq(f64_out[1], 0.0);

    let d_out = wconst_dup_in_fn(&w_in, &w_in);
    assert_eq(d_out[0], (w_in[0] ^ 0x11223344u32) ^ w_in[0].wrapping_add(0x11223344u32));
    assert_eq(d_out[3], (w_in[3] ^ 0xDDEEFF00u32) ^ w_in[3].wrapping_add(0xDDEEFF00u32));

    let mut xs: [[u32; 4]; 3] = [[1, 2, 3, 4], [5, 6, 7, 8], [9, 10, 11, 12]];
    let mut ys: [[u32; 4]; 3] = [[0; 4]; 3];
    wconst_rodata_loop(xs[0..3], ys[0..3]);
    assert_eq(ys[0][0], 1 ^ 0x11223344u32);
    assert_eq(ys[2][3], 12 ^ 0xDDEEFF00u32);
    let fold_res = wconst_rodata_loop_call(xs[0..3]);
    let mut exp_fold: u32 = 0;
    for i in 0..3usize {
        exp_fold ^= (xs[i][0] ^ 0x11223344u32) ^ (xs[i][1] ^ 0x55667788u32) ^ (xs[i][2] ^ 0x99AABBCCu32) ^ (xs[i][3] ^ 0xDDEEFF00u32);
    }
    assert_eq(fold_res, exp_fold);

    // checks
    let a4: [i32; 4] = [1, 2, 3, 4];
    let b4_eq: [i32; 4] = [1, 2, 3, 4];
    let b4_one: [i32; 4] = [9, 2, 9, 9];
    let c4_gt: [i32; 4] = [2, 3, 4, 5];
    let c4_part: [i32; 4] = [2, 1, 4, 5];
    assert(mask_comb_all(&a4, &b4_eq, &c4_gt));
    assert(!mask_comb_all(&a4, &b4_eq, &c4_part));
    assert(mask_comb_any(&a4, &b4_one, &c4_gt));
    assert(!mask_comb_any(&a4, &b4_one, &c4_part));

    let a8: [i8; 8] = [1, 2, 3, 4, 5, 6, 7, 8];
    let b8_none: [i8; 8] = [0, 0, 0, 0, 0, 0, 0, 0];
    let b8_one: [i8; 8] = [0, 0, 3, 0, 0, 0, 0, 0];
    assert(!mask_8b_any(&a8, &b8_none));
    assert(mask_8b_any(&a8, &b8_one));
    assert(mask_8b_all(&a8, &a8));
    assert(!mask_8b_all(&a8, &b8_one));

    let a2s: [i32; 2] = [10, 20];
    let b2s_one: [i32; 2] = [10, 99];
    let b2s_none: [i32; 2] = [0, 0];
    assert(mask_2s_any(&a2s, &b2s_one));
    assert(!mask_2s_any(&a2s, &b2s_none));
    assert(mask_2s_all(&a2s, &a2s));
    assert(!mask_2s_all(&a2s, &b2s_one));

    let a2d: [i64; 2] = [100, -200];
    let b2d_one: [i64; 2] = [100, 0];
    assert(mask_2d_all(&a2d, &a2d));
    assert(!mask_2d_all(&a2d, &b2d_one));

    // checks
    assert_eq(mulo_s64_2(i64::MAX / 2).unwrap(), i64::MAX - 1);
    assert(mulo_s64_2(i64::MAX / 2 + 1).is_none());
    assert_eq(mulo_s64_2(i64::MIN / 2).unwrap(), i64::MIN);
    assert(mulo_s64_2(i64::MIN / 2 - 1).is_none());

    assert_eq(mulo_s64_4(i64::MAX / 4).unwrap(), (i64::MAX / 4) * 4);
    assert(mulo_s64_4(i64::MAX / 4 + 1).is_none());
    assert_eq(mulo_s64_4(i64::MIN / 4).unwrap(), i64::MIN);
    assert(mulo_s64_4(i64::MIN / 4 - 1).is_none());

    assert_eq(mulo_s64_m2(1i64 << 62).unwrap(), i64::MIN);
    assert(mulo_s64_m2((1i64 << 62) + 1).is_none());
    assert_eq(mulo_s64_m2(-(1i64 << 62) + 1).unwrap(), i64::MAX - 1);
    assert(mulo_s64_m2(-(1i64 << 62)).is_none());
    assert(mulo_s64_m2(i64::MIN).is_none());

    assert_eq(mulo_s64_m4(1i64 << 61).unwrap(), i64::MIN);
    assert(mulo_s64_m4((1i64 << 61) + 1).is_none());
    assert(mulo_s64_m4(-(1i64 << 61)).is_none());

    assert_eq(mulo_s64_3(i64::MAX / 3).unwrap(), (i64::MAX / 3) * 3);
    assert(mulo_s64_3(i64::MAX / 3 + 1).is_none());
    assert_eq(mulo_s64_3(i64::MIN / 3).unwrap(), (i64::MIN / 3) * 3);
    assert(mulo_s64_3(i64::MIN / 3 - 1).is_none());

    assert_eq(mulo_s64_m3(-(i64::MAX / 3)).unwrap(), (i64::MAX / 3) * 3);
    assert(mulo_s64_m3(-(i64::MAX / 3) - 1).is_none());
    assert_eq(mulo_s64_m3(-(i64::MIN / 3)).unwrap(), (i64::MIN / 3) * 3);
    assert(mulo_s64_m3(-(i64::MIN / 3) + 1).is_none());

    assert_eq(mulo_s64_m1(-i64::MAX).unwrap(), i64::MAX);
    assert(mulo_s64_m1(i64::MIN).is_none());

    assert_eq(mulo_s64_min(0).unwrap(), 0);
    assert_eq(mulo_s64_min(1).unwrap(), i64::MIN);
    assert(mulo_s64_min(-1).is_none());
    assert(mulo_s64_min(2).is_none());

    assert_eq(mulo_s64_big(9223).unwrap(), 9223000000000000000);
    assert_eq(mulo_s64_big(-9223).unwrap(), -9223000000000000000);
    assert(mulo_s64_big(9224).is_none());
    assert(mulo_s64_big(-9224).is_none());

    assert_eq(mulo_u64_3(u64::MAX / 3).unwrap(), (u64::MAX / 3) * 3);
    assert(mulo_u64_3(u64::MAX / 3 + 1).is_none());
    assert_eq(mulo_u64_8(u64::MAX / 8).unwrap(), (u64::MAX / 8) * 8);
    assert(mulo_u64_8(u64::MAX / 8 + 1).is_none());

    assert_eq(mulo_s32_3(i32::MAX / 3).unwrap(), (i32::MAX / 3) * 3);
    assert(mulo_s32_3(i32::MAX / 3 + 1).is_none());
    assert_eq(mulo_s32_m2(1i32 << 30).unwrap(), i32::MIN);
    assert(mulo_s32_m2(-(1i32 << 30)).is_none());

    let (w3, o3) = ovf_mul_s64_3(i64::MAX / 3 + 1);
    assert(o3);
    assert_eq(w3, (i64::MAX / 3 + 1).wrapping_mul(3));
    let (w32, o32) = ovf_mul_s32_3(i32::MAX / 3 + 1);
    assert(o32);
    assert_eq(w32, (i32::MAX / 3 + 1).wrapping_mul(3));
    assert_eq(panic_mul_s32_3(100), 300);
    let (wm2, om2) = ovf_mul_s64_m2(-(1i64 << 62));
    assert(om2);
    assert_eq(wm2, i64::MIN);

    // checks (including signed/unsigned extremes and negative cases)
    assert_eq(clamp_sub_u32(0), 0);
    assert_eq(clamp_sub_u32(1), 0);
    assert_eq(clamp_sub_u32(2), 1);
    assert_eq(clamp_sub_u32(u32::MAX), u32::MAX - 1);

    assert_eq(sub5_cmp_s32(i32::MIN), -1);
    assert_eq(sub5_cmp_s32(4), -1);
    assert_eq(sub5_cmp_s32(5), 0);
    assert_eq(sub5_cmp_s32(i32::MAX), i32::MAX - 5);

    assert_eq(sub1_cmp_csel_s64(i64::MIN, 99), 99);
    assert_eq(sub1_cmp_csel_s64(1, 99), 99);
    assert_eq(sub1_cmp_csel_s64(2, 99), 1);
    assert_eq(sub1_cmp_csel_s64(i64::MAX, 99), i64::MAX - 1);

    assert_eq(sub1_branch_u64(0), (10 ^ 20 ^ 30 ^ 40) as u64);
    assert_eq(sub1_branch_u64(1), 0);
    assert_eq(sub1_branch_u64(5), 4);

    assert_eq(sat_sub1_u32_nofuse(0), 0);
    assert_eq(sat_sub1_u32_nofuse(1), 0);
    assert_eq(sat_sub1_u32_nofuse(9), 8);

    assert_eq(sub_self_cmp_nofuse(1), 0);
    assert_eq(sub_self_cmp_nofuse(2), 77);
    assert_eq(sub_self_cmp_nofuse(3), 2);
    return 0;
}
)";

fn fn_asm_exact<'a>(out: str<'a>, name: str) str<'a> {
    let mut needle = String::new();
    needle.push_str("\n");
    needle.push_str(name);
    needle.push_str(":\n");
    let mut pos = out.find(&needle);
    let start = if pos >= 0 {
        pos as usize + 1
    } else {
        let mut head = String::new();
        head.push_str(name);
        head.push_str(":\n");
        pos = out.find(&head);
        assert(pos >= 0, name);
        pos as usize
    };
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

const fn count_substr(hay: str, needle: str) usize {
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

@test
fn a64_wasm_runtime_o3() {
    let p = cli::proj_new();
    p.mkfile("main.spc", SUITE_SRC);
    let b = p.native_build("--profile=release", "main.spc");
    assert(b.ok(), b.text());
    let rc = p.run_bin();
    assert_eq(rc, 0);
}

@test
fn a64_inspect_o3() {
    let p = cli::proj_new();
    p.mkfile("main.spc", SUITE_SRC);
    let r = cli::superc_in(p.dir(), "inspect -O3 --asm --target=macos --arch=aarch64 main.spc");
    assert(r.ok(), r.text());
    let out = r.text();

    // 1-instruction NEON movi/mvni/fmov without .rodata loads
    for name in [
        "wconst_arr_byte",
        "wconst_arr_half",
        "wconst_arr_word",
        "wconst_arr_mvni",
        "wconst_arr_mask64",
        "wconst_arr_f32",
        "wconst_arr_f64",
    ] {
        let a = fn_asm_exact(out, name);
        assert(!a.contains("adrp"), a);
        assert(!a.contains("__sc_vc"), a);
    }

    // deduplicated .rodata load and hoisted out of loops (only 1 adrp)
    let dup_a = fn_asm_exact(out, "wconst_dup_in_fn");
    assert_eq(count_substr(dup_a, "adrp "), 1);
    let lp_a = fn_asm_exact(out, "wconst_rodata_loop");
    assert_eq(count_substr(lp_a, "adrp "), 1);
    let lpc_a = fn_asm_exact(out, "wconst_rodata_loop_call");
    assert_eq(count_substr(lpc_a, "adrp "), 1);

    // Mask any/all use uminv/umaxv/umaxp instead of scalarized lane loops
    let ca = fn_asm_exact(out, "mask_comb_all");
    assert(ca.contains("uminv "), ca);
    assert(!ca.contains("ext "), ca);
    let b8 = fn_asm_exact(out, "mask_8b_any");
    assert(b8.contains("umaxv "), b8);
    assert(!b8.contains("orr "), b8);
    let d2 = fn_asm_exact(out, "mask_2d_all");
    assert(d2.contains("uminv "), d2);

    // signed O_MULO fast paths without redundant moves
    let m2 = fn_asm_exact(out, "mulo_s64_m2");
    assert(m2.contains("neg ") && m2.contains("cmn ") && !m2.contains("mul ") && !m2.contains("smulh "), m2);
    let s4 = fn_asm_exact(out, "mulo_s64_4");
    assert(s4.contains("lsl ") && s4.contains("asr #2") && !s4.contains("mul ") && !s4.contains("smulh "), s4);
    let smin = fn_asm_exact(out, "mulo_s64_min");
    assert(smin.contains("cmp x0, #1") && !smin.contains("smulh "), smin);
    let s3 = fn_asm_exact(out, "mulo_s64_3");
    assert(s3.contains("smulh ") && s3.contains("mul "), s3);
    let o3_64 = fn_asm_exact(out, "ovf_mul_s64_3");
    assert(o3_64.contains("smulh ") && o3_64.contains("mul x0, x0, "), o3_64);
    let p32 = fn_asm_exact(out, "panic_mul_s32_3");
    assert(p32.contains("smull x0, w0, ") && p32.contains("cmp x0, w0, sxtw"), p32);

    // sub + cmp -> subs fusion (and negative non-fusion checks)
    let csub = fn_asm_exact(out, "clamp_sub_u32");
    assert(csub.contains("subs ") && !csub.contains("cmp "), csub);
    let s5 = fn_asm_exact(out, "sub5_cmp_s32");
    assert(s5.contains("subs ") && !s5.contains("cmp "), s5);
    let scs = fn_asm_exact(out, "sub1_cmp_csel_s64");
    assert(scs.contains("subs ") && !scs.contains("cmp "), scs);
    let sbr = fn_asm_exact(out, "sub1_branch_u64");
    assert(sbr.contains("subs ") && !sbr.contains("cmp "), sbr);
    let nf0 = fn_asm_exact(out, "sat_sub1_u32_nofuse");
    assert(nf0.contains("sub ") && nf0.contains("cmp "), nf0);
    let nf_self = fn_asm_exact(out, "sub_self_cmp_nofuse");
    assert(nf_self.contains("sub ") && nf_self.contains("cmp "), nf_self);
}

@test
fn wasm_inspect_o3() {
    let p = cli::proj_new();
    p.mkfile("main.spc", SUITE_SRC);
    let r = cli::superc_in(p.dir(), "inspect -O3 --asm --target=wasm --arch=wasm32 main.spc");
    assert(r.ok(), r.text());
    let out = r.text();

    // mulo64 constant fast paths avoid i64.div_s / i64.div_u
    for name in [
        "mulo_s64_2",
        "mulo_s64_4",
        "mulo_s64_m2",
        "mulo_s64_m4",
        "mulo_s64_3",
        "mulo_s64_m3",
        "mulo_s64_m1",
        "mulo_s64_min",
        "mulo_s64_big",
        "mulo_u64_3",
        "mulo_u64_8",
    ] {
        let a = fn_asm_exact(out, name);
        assert(!a.contains("i64.div_s"), a);
        assert(!a.contains("i64.div_u"), a);
    }
    let s2 = fn_asm_exact(out, "mulo_s64_2");
    assert(s2.contains("i64.shl") && s2.contains("i64.shr_s"), s2);
    let s3 = fn_asm_exact(out, "mulo_s64_3");
    assert(s3.contains("i64.gt_u"), s3);
    let u3 = fn_asm_exact(out, "mulo_u64_3");
    assert(u3.contains("i64.gt_u"), u3);
}

@test
fn a64_sparse_switch_binary_search() {
    let lir = M"(lir ptr 8
sym @sparse_sw fn global
fn @sparse_sw
  sig (i64) -> i32
b0(v0: i64):
  v1 = iconst.i32 0
  v2 = iconst.i32 1
  v3 = iconst.i32 2
  v4 = iconst.i32 3
  v5 = iconst.i32 4
  v6 = iconst.i32 5
  v7 = iconst.i32 6
  v8 = iconst.i32 7
  v9 = iconst.i32 8
  v10 = iconst.i32 9
  switch v0 [100000007 -> b8, 103 -> b2, 1000000007 -> b9, 11 -> b1, 100003 -> b5, 1009 -> b3, 10000019 -> b7, 10007 -> b4, 1000003 -> b6] else b10
b1:
  ret v2
b2:
  ret v3
b3:
  ret v4
b4:
  ret v5
b5:
  ret v6
b6:
  ret v7
b7:
  ret v8
b8:
  ret v9
b9:
  ret v10
b10:
  ret v1
)";
    let mut err = String::new();
    let q = lparse::parse(lir, &mut err);
    assert(q.is_some(), err.as_str());
    let mut p = q.unwrap();
    let os = tgt::axis_index("macos", false);
    let isa = tgt::axis_index("aarch64", true);
    p.tail = true;
    p.cpu.vec_bits = tgt::isa(isa).vector_bits;
    p.arg_copy = tgt::isa(isa).arg_copy;
    let mut v = verify::Verifier::new();
    for i in 0..p.syms.len() {
        let s = p.syms[i];
        if s.def != NONE && s.kind == SK_FUNC {
            assert(v.check(&p, p.spell(s.name), &p.bodies[s.def as usize]), v.err.as_str());
        }
    }
    assert(nat::prepare(&mut p, os, isa, &mut err), err.as_str());
    let mut fs_ = Vector::<u32>::new();
    let ds = Vector::<u32>::new();
    for i in 0..p.syms.len() {
        if p.syms[i].def != NONE && p.syms[i].kind == SK_FUNC {
            fs_.push(i as u32);
        }
    }
    let mut obj = Vector::<u8>::new();
    assert(nat::object(&p, os, isa, fs_[0..fs_.len()], ds[0..ds.len()], "", &mut obj, &mut err), err.as_str());

    // Disassemble `.text` words and verify balanced binary search (`b.lo` pivots present).
    let mut n_blo: u32 = 0;
    let mut k: usize = 0;
    while k + 4 <= obj.len() {
        let w = obj[k] as u32 | obj[k + 1] as u32 << 8 | obj[k + 2] as u32 << 16 | obj[k + 3] as u32 << 24;
        if (w & 0xFF00001F) == 0x54000003 {
            let mut s = String::new();
            if aa::disassemble(w, &mut s) && s.starts_with("b.lo") {
                n_blo += 1;
            }
        }
        k += 4;
    }
    assert(n_blo >= 2, format("expected balanced binary search b.lo pivots, got {}", n_blo).as_str());

    // Link and run every sparse switch arm + boundary neighbors on ARM64 hosts.
    if cli::has_cc() && tgt::isa(tgt::host_isa()).name == "aarch64" && !cli::on_wasm() {
        let pr = cli::proj_new();
        let obj_path = format("{}/sw.o", pr.dir());
        let f = stdio::fopen(&obj_path, "wb");
        assert(f != null, "open sw.o");
        unsafe stdio::fwrite(obj.as_ptr(), 1, obj.len(), f);
        unsafe stdio::fclose(f);
        pr.mkfile(
            "drv.c",
            M"(#include <stdint.h>
int32_t sparse_sw(int64_t x);
int main(void) {
  int64_t keys[9] = {11, 103, 1009, 10007, 100003, 1000003, 10000019, 100000007, 1000000007};
  for (int i = 0; i < 9; i++) {
    if (sparse_sw(keys[i]) != i + 1) return 1 + i;
    if (sparse_sw(keys[i] - 1) != 0) return 20 + i;
    if (sparse_sw(keys[i] + 1) != 0) return 40 + i;
  }
  if (sparse_sw(0) != 0 || sparse_sw(-1) != 0 || sparse_sw(0x7fffffffffffffffLL) != 0) return 99;
  return 0;
}
)",
        );
        let mut bin_path = format("{}/sw_bin", pr.dir());
        let mut cmd = format(
            "{} \"{}\" \"{}/drv.c\" -o \"{}\"",
            unsafe str::from_cstr(cli::cc_name()),
            obj_path,
            pr.dir(),
            bin_path,
        );
        assert_eq(cli::run_quiet(cmd.cstr()), 0);
        assert_eq(cli::run_quiet(bin_path.cstr()), 0);
    }
}
