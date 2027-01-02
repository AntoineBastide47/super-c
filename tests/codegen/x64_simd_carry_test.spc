// Tests for x86-64 SIMD lowering (RIP-relative fneg, in-register minNum/maxNum,
// hoisted vsumw zero, AVX2/AVX-512 broadcasts) and 128-bit carry-chain fusion.
import lir::ir as *;
import lir::parse as lparse;
import stdio;
import stdlib;
import target::native as nat;
import target::table as tgt;
import tests::cli_harness as cli;

const SUITE_SRC: str = M"(import std::map as map;
import std::simd as simd;

@noinline
@export("fneg_f32_loop")
fn fneg_f32_loop(src: []f32, dst: []mut f32) {
    let n = src.len().min(dst.len());
    for i in 0..n {
        dst[i] = -src[i];
    }
}

@noinline
@export("fneg_f64_loop")
fn fneg_f64_loop(src: []f64, dst: []mut f64) {
    let n = src.len().min(dst.len());
    for i in 0..n {
        dst[i] = -src[i];
    }
}

@noinline
@export("reduce_min_num_f32x4")
fn reduce_min_num_f32x4(a: &[f32; 4]) f32 {
    return simd::reduce_min_num(simd::Simd::<f32, 4>::from_array(*a));
}

@noinline
@export("reduce_max_num_f32x4")
fn reduce_max_num_f32x4(a: &[f32; 4]) f32 {
    return simd::reduce_max_num(simd::Simd::<f32, 4>::from_array(*a));
}

@noinline
@export("reduce_min_num_f64x2")
fn reduce_min_num_f64x2(a: &[f64; 2]) f64 {
    return simd::reduce_min_num(simd::Simd::<f64, 2>::from_array(*a));
}

@noinline
@export("reduce_max_num_f64x2")
fn reduce_max_num_f64x2(a: &[f64; 2]) f64 {
    return simd::reduce_max_num(simd::Simd::<f64, 2>::from_array(*a));
}

@noinline
@export("reduce_min_num_f32x8")
fn reduce_min_num_f32x8(a: &[f32; 8]) f32 {
    return simd::reduce_min_num(simd::Simd::<f32, 8>::from_array(*a));
}

@noinline
@export("reduce_max_num_f32x8")
fn reduce_max_num_f32x8(a: &[f32; 8]) f32 {
    return simd::reduce_max_num(simd::Simd::<f32, 8>::from_array(*a));
}

@noinline
@export("reduce_min_num_f64x4")
fn reduce_min_num_f64x4(a: &[f64; 4]) f64 {
    return simd::reduce_min_num(simd::Simd::<f64, 4>::from_array(*a));
}

@noinline
@export("reduce_max_num_f64x4")
fn reduce_max_num_f64x4(a: &[f64; 4]) f64 {
    return simd::reduce_max_num(simd::Simd::<f64, 4>::from_array(*a));
}

@noinline
@export("reduce_min_num_f32x16")
fn reduce_min_num_f32x16(a: &[f32; 16]) f32 {
    return simd::reduce_min_num(simd::Simd::<f32, 16>::from_array(*a));
}

@noinline
@export("reduce_max_num_f32x16")
fn reduce_max_num_f32x16(a: &[f32; 16]) f32 {
    return simd::reduce_max_num(simd::Simd::<f32, 16>::from_array(*a));
}

@noinline
@export("reduce_min_num_f64x8")
fn reduce_min_num_f64x8(a: &[f64; 8]) f64 {
    return simd::reduce_min_num(simd::Simd::<f64, 8>::from_array(*a));
}

@noinline
@export("reduce_max_num_f64x8")
fn reduce_max_num_f64x8(a: &[f64; 8]) f64 {
    return simd::reduce_max_num(simd::Simd::<f64, 8>::from_array(*a));
}

@noinline
@export("sum_u8_loop")
fn sum_u8_loop(a: []u8) u64 {
    let mut s: u64 = 0;
    for i in 0..a.len() {
        s += a[i];
    }
    return s;
}

@noinline
@export("add_u128_fn")
fn add_u128_fn(a: u128, b: u128) u128 {
    return a.wrapping_add(&b);
}

@noinline
@export("sub_u128_fn")
fn sub_u128_fn(a: u128, b: u128) u128 {
    return a.wrapping_sub(&b);
}

@noinline
@export("checked_plus_u128")
fn checked_plus_u128(a: u128, b: u128) u128 {
    return a + b;
}

@noinline
@export("checked_minus_u128")
fn checked_minus_u128(a: u128, b: u128) u128 {
    return a - b;
}

@noinline
@export("sat_add_u128_fn")
fn sat_add_u128_fn(a: u128, b: u128) u128 {
    return a.saturating_add(&b);
}

@noinline
@export("sat_sub_u128_fn")
fn sat_sub_u128_fn(a: u128, b: u128) u128 {
    return a.saturating_sub(&b);
}

@noinline
@export("splat_u8x16_loop")
fn splat_u8x16_loop(arr: [][u8; 16], key: u8) usize {
    let mut c: usize = 0;
    for i in 0..arr.len() {
        let v = simd::Simd::<u8, 16>::from_array(arr[i]);
        let s = simd::Simd::<u8, 16>::splat(key);
        if v.equal(s).any() {
            c += 1;
        }
    }
    return c;
}

@noinline
@export("splat_u16x8_loop")
fn splat_u16x8_loop(arr: [][u16; 8], key: u16) usize {
    let mut c: usize = 0;
    for i in 0..arr.len() {
        let v = simd::Simd::<u16, 8>::from_array(arr[i]);
        let s = simd::Simd::<u16, 8>::splat(key);
        if v.equal(s).any() {
            c += 1;
        }
    }
    return c;
}

@noinline
@export("splat_u32x4_loop")
fn splat_u32x4_loop(arr: [][u32; 4], key: u32) usize {
    let mut c: usize = 0;
    for i in 0..arr.len() {
        let v = simd::Simd::<u32, 4>::from_array(arr[i]);
        let s = simd::Simd::<u32, 4>::splat(key);
        if v.equal(s).any() {
            c += 1;
        }
    }
    return c;
}

@noinline
@export("splat_u64x2_loop")
fn splat_u64x2_loop(arr: [][u64; 2], key: u64) usize {
    let mut c: usize = 0;
    for i in 0..arr.len() {
        let v = simd::Simd::<u64, 2>::from_array(arr[i]);
        let s = simd::Simd::<u64, 2>::splat(key);
        if v.equal(s).any() {
            c += 1;
        }
    }
    return c;
}

@noinline
@export("splat_const_u8x16_loop")
fn splat_const_u8x16_loop(arr: [][u8; 16]) usize {
    let mut c: usize = 0;
    for i in 0..arr.len() {
        let v = simd::Simd::<u8, 16>::from_array(arr[i]);
        let s = simd::Simd::<u8, 16>::splat(0x80u8);
        if v.equal(s).any() {
            c += 1;
        }
    }
    return c;
}

@noinline
@export("map_probe_fn")
fn map_probe_fn(m: &map::Map<i64, i64>, k: i64) i64 {
    return switch m.get(&k) {
        Some(v) => *v,
        None => -1,
    };
}

fn check_f32_bits(a: f32, b: f32) bool {
    return a.to_bits() == b.to_bits();
}

fn check_f64_bits(a: f64, b: f64) bool {
    return a.to_bits() == b.to_bits();
}

fn main() i32 {
    let nan32 = 0.0f32 / 0.0f32;
    let nan64 = 0.0 / 0.0;

    // fneg loops (normal, +-0, inf, NaN sign flip)
    let mut f32_in = [0.0f32; 35];
    let mut f32_out = [0.0f32; 35];
    for i in 0..35 {
        f32_in[i] = i as f32 - 12.5f32;
    }
    f32_in[0] = 0.0f32;
    f32_in[1] = -0.0f32;
    f32_in[2] = nan32;
    fneg_f32_loop(f32_in, f32_out);
    if !check_f32_bits(f32_out[0], -0.0f32) || !check_f32_bits(f32_out[1], 0.0f32) {
        return 1;
    }
    if (f32_out[2].to_bits() & 0x80000000u32) == (f32_in[2].to_bits() & 0x80000000u32) {
        return 2;
    }
    for i in 3..35 {
        if !check_f32_bits(f32_out[i], -f32_in[i]) {
            return 3;
        }
    }

    let mut f64_in = [0.0f64; 19];
    let mut f64_out = [0.0f64; 19];
    for i in 0..19 {
        f64_in[i] = i as f64 * 1.5 - 7.0;
    }
    f64_in[0] = 0.0;
    f64_in[1] = -0.0;
    f64_in[2] = nan64;
    fneg_f64_loop(f64_in, f64_out);
    if !check_f64_bits(f64_out[0], -0.0) || !check_f64_bits(f64_out[1], 0.0) {
        return 4;
    }
    if (f64_out[2].to_bits() >> 63) == (f64_in[2].to_bits() >> 63) {
        return 5;
    }
    for i in 3..19 {
        if !check_f64_bits(f64_out[i], -f64_in[i]) {
            return 6;
        }
    }

    // reduce_min_num / reduce_max_num across 16B, 32B, 64B (NaN + +-0.0)
    let f4_nan_first: [f32; 4] = [nan32, 3.0f32, -2.0f32, nan32];
    let f4_nan_last: [f32; 4] = [3.0f32, -2.0f32, 1.0f32, nan32];
    let f4_zeros_a: [f32; 4] = [0.0f32, -0.0f32, nan32, 0.0f32];
    let f4_zeros_b: [f32; 4] = [-0.0f32, 0.0f32, 0.0f32, nan32];
    let f4_all_nan: [f32; 4] = [nan32, nan32, nan32, nan32];
    if reduce_min_num_f32x4(&f4_nan_first) != -2.0f32 || reduce_max_num_f32x4(&f4_nan_first) != 3.0f32 {
        return 10;
    }
    if reduce_min_num_f32x4(&f4_nan_last) != -2.0f32 || reduce_max_num_f32x4(&f4_nan_last) != 3.0f32 {
        return 11;
    }
    if !check_f32_bits(reduce_min_num_f32x4(&f4_zeros_a), -0.0f32) || !check_f32_bits(reduce_max_num_f32x4(&f4_zeros_a), 0.0f32) {
        return 12;
    }
    if !check_f32_bits(reduce_min_num_f32x4(&f4_zeros_b), -0.0f32) || !check_f32_bits(reduce_max_num_f32x4(&f4_zeros_b), 0.0f32) {
        return 13;
    }
    if !reduce_min_num_f32x4(&f4_all_nan).is_nan() || !reduce_max_num_f32x4(&f4_all_nan).is_nan() {
        return 14;
    }

    let d2_a: [f64; 2] = [nan64, -0.0];
    let d2_b: [f64; 2] = [-0.0, 0.0];
    let d2_c: [f64; 2] = [0.0, -0.0];
    let d2_n: [f64; 2] = [nan64, nan64];
    if !check_f64_bits(reduce_min_num_f64x2(&d2_a), -0.0) || !check_f64_bits(reduce_max_num_f64x2(&d2_a), -0.0) {
        return 15;
    }
    if !check_f64_bits(reduce_min_num_f64x2(&d2_b), -0.0) || !check_f64_bits(reduce_max_num_f64x2(&d2_b), 0.0) {
        return 16;
    }
    if !check_f64_bits(reduce_min_num_f64x2(&d2_c), -0.0) || !check_f64_bits(reduce_max_num_f64x2(&d2_c), 0.0) {
        return 17;
    }
    if !reduce_min_num_f64x2(&d2_n).is_nan() || !reduce_max_num_f64x2(&d2_n).is_nan() {
        return 18;
    }

    let f8_a: [f32; 8] = [nan32, 0.0f32, -0.0f32, nan32, 4.5f32, nan32, -9.25f32, 1.0f32];
    let f8_z: [f32; 8] = [0.0f32, 0.0f32, 0.0f32, nan32, -0.0f32, 0.0f32, nan32, 0.0f32];
    let f8_n: [f32; 8] = [nan32; 8];
    if reduce_min_num_f32x8(&f8_a) != -9.25f32 || reduce_max_num_f32x8(&f8_a) != 4.5f32 {
        return 19;
    }
    if !check_f32_bits(reduce_min_num_f32x8(&f8_z), -0.0f32) || !check_f32_bits(reduce_max_num_f32x8(&f8_z), 0.0f32) {
        return 20;
    }
    if !reduce_min_num_f32x8(&f8_n).is_nan() || !reduce_max_num_f32x8(&f8_n).is_nan() {
        return 21;
    }

    let d4_a: [f64; 4] = [nan64, -7.5, nan64, 12.25];
    let d4_z: [f64; 4] = [-0.0, 0.0, nan64, 0.0];
    let d4_n: [f64; 4] = [nan64; 4];
    if reduce_min_num_f64x4(&d4_a) != -7.5 || reduce_max_num_f64x4(&d4_a) != 12.25 {
        return 22;
    }
    if !check_f64_bits(reduce_min_num_f64x4(&d4_z), -0.0) || !check_f64_bits(reduce_max_num_f64x4(&d4_z), 0.0) {
        return 23;
    }
    if !reduce_min_num_f64x4(&d4_n).is_nan() || !reduce_max_num_f64x4(&d4_n).is_nan() {
        return 24;
    }

    let f16_a: [f32; 16] = [
        nan32, 1.0f32, nan32, -3.5f32, 0.0f32, -0.0f32, 8.25f32, nan32,
        nan32, 2.0f32, -11.5f32, nan32, 19.0f32, nan32, 0.0f32, nan32,
    ];
    let f16_z: [f32; 16] = [
        0.0f32, nan32, 0.0f32, 0.0f32, 0.0f32, 0.0f32, 0.0f32, 0.0f32,
        nan32, 0.0f32, 0.0f32, 0.0f32, 0.0f32, 0.0f32, -0.0f32, nan32,
    ];
    let f16_n: [f32; 16] = [nan32; 16];
    if reduce_min_num_f32x16(&f16_a) != -11.5f32 || reduce_max_num_f32x16(&f16_a) != 19.0f32 {
        return 25;
    }
    if !check_f32_bits(reduce_min_num_f32x16(&f16_z), -0.0f32) || !check_f32_bits(reduce_max_num_f32x16(&f16_z), 0.0f32) {
        return 26;
    }
    if !reduce_min_num_f32x16(&f16_n).is_nan() || !reduce_max_num_f32x16(&f16_n).is_nan() {
        return 27;
    }

    let d8_a: [f64; 8] = [nan64, 5.0, nan64, -44.25, 31.5, nan64, -0.0, 0.0];
    let d8_z: [f64; 8] = [0.0, 0.0, nan64, 0.0, -0.0, 0.0, nan64, 0.0];
    let d8_n: [f64; 8] = [nan64; 8];
    if reduce_min_num_f64x8(&d8_a) != -44.25 || reduce_max_num_f64x8(&d8_a) != 31.5 {
        return 28;
    }
    if !check_f64_bits(reduce_min_num_f64x8(&d8_z), -0.0) || !check_f64_bits(reduce_max_num_f64x8(&d8_z), 0.0) {
        return 29;
    }
    if !reduce_min_num_f64x8(&d8_n).is_nan() || !reduce_max_num_f64x8(&d8_n).is_nan() {
        return 30;
    }

    // psadbw sum_u8_loop across lengths and >127 bytes
    let mut bytes = [0u8; 260];
    let mut expected_sum: u64 = 0;
    for i in 0..260 {
        bytes[i] = ((i * 13 + 200) & 0xFF) as u8;
    }
    let lens: [usize; 9] = [0, 1, 15, 16, 31, 32, 64, 131, 260];
    for li in 0..9 {
        let ln = lens[li];
        expected_sum = 0;
        for j in 0..ln {
            expected_sum += bytes[j];
        }
        if sum_u8_loop(bytes[0..ln]) != expected_sum {
            return 31 + li;
        }
    }

    // u128 add/sub/checked/sat_add/sat_sub carry chains
    let u_lo_max: u128 = 0xFFFFFFFFFFFFFFFFu128;
    let u_one: u128 = 1u128;
    let u_max: u128 = u128::max();
    if add_u128_fn(u_lo_max, u_one) != (1u128 << 64) {
        return 40;
    }
    if sub_u128_fn(1u128 << 64, u_one) != u_lo_max {
        return 41;
    }
    if checked_plus_u128(u_lo_max, u_one) != (1u128 << 64) {
        return 42;
    }
    if checked_minus_u128(1u128 << 64, u_one) != u_lo_max {
        return 43;
    }
    if sat_add_u128_fn(u_lo_max, u_one) != (1u128 << 64) {
        return 44;
    }
    if sat_add_u128_fn(u_max, u_one) != u_max {
        return 45;
    }
    if sat_sub_u128_fn(u_lo_max, 1u128 << 64) != 0u128 {
        return 46;
    }
    if sat_sub_u128_fn(1u128 << 64, u_one) != u_lo_max {
        return 47;
    }

    // 16B splat + Map probe
    let arr8: [[u8; 16]; 3] = [[1; 16], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0x80, 16], [0; 16]];
    if splat_u8x16_loop(arr8, 0x80u8) != 1 || splat_const_u8x16_loop(arr8) != 1 {
        return 50;
    }
    let arr16: [[u16; 8]; 2] = [[1, 2, 3, 4, 5, 6, 7, 8], [9, 10, 11, 12, 13, 14, 15, 42]];
    if splat_u16x8_loop(arr16, 42u16) != 1 {
        return 51;
    }
    let arr32: [[u32; 4]; 2] = [[1, 2, 3, 4], [5, 6, 777, 8]];
    if splat_u32x4_loop(arr32, 777u32) != 1 {
        return 52;
    }
    let arr64: [[u64; 2]; 2] = [[1, 2], [3, 0x123456789ABCDEF0u64]];
    if splat_u64x2_loop(arr64, 0x123456789ABCDEF0u64) != 1 {
        return 53;
    }
    let mut m = map::Map::<i64, i64>::new();
    for k in 0..40i64 {
        m.insert(k * 7, k * 100 + 3);
    }
    if map_probe_fn(&m, 14) != 203 || map_probe_fn(&m, 999) != -1 {
        return 54;
    }
    return 0;
}
)";

const MAP_PROBE_SRC: str = M"(import std::map as map;

@noinline
@export("map_probe_fn")
pub fn map_probe_fn(m: &map::Map<i64, i64>, k: i64) i64 {
    return switch m.get(&k) {
        Some(v) => *v,
        None => -1,
    };
}
)";

fn fn_asm_exact<'a>(out: str<'a>, name: str) str<'a> {
    let base_needle = format("{}.base:\n", name);
    let bpos = out.find(&base_needle);
    let (pos, nlen) = if bpos >= 0 {
        (bpos, base_needle.len())
    } else {
        let needle = format("{}:\n", name);
        let p = out.find(&needle);
        assert(p >= 0, needle.as_str());
        (p, needle.len())
    };
    let start = pos as usize;
    let mut i = start + nlen;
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
    let needle = if prefix.contains("__") {
        format("\n{}", prefix)
    } else {
        format("\n{}__", prefix)
    };
    let pos = out.find(&needle);
    if pos < 0 {
        return fn_asm_exact(out, prefix);
    }
    let start = pos as usize + 1;
    let mut i = start + needle.len();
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

fn check_common_carry(out: str) {
    let a128 = fn_asm_exact(out, "add_u128_fn");
    assert(a128.contains("adcq") && !a128.contains("setb"), a128);
    let s128 = fn_asm_exact(out, "sub_u128_fn");
    assert(s128.contains("sbbq") && !s128.contains("setb"), s128);
    let cp = fn_asm_exact(out, "checked_plus_u128");
    assert(cp.contains("adcq") && !cp.contains("orb"), cp);
    let cm = fn_asm_exact(out, "checked_minus_u128");
    assert(cm.contains("sbbq") && !cm.contains("orb"), cm);
    let sa = fn_asm_exact(out, "sat_add_u128_fn");
    assert(sa.contains("adcq") && !sa.contains("orb"), sa);
    let ss = fn_asm_exact(out, "sat_sub_u128_fn");
    assert(ss.contains("sbbq") && !ss.contains("orb"), ss);
}

fn check_v1_invariants(out: str) {
    check_common_carry(out);

    // RIP-relative xorps/xorpd, zero GPR->XMM ping-pong.
    let f32 = fn_asm_exact(out, "fneg_f32_loop");
    assert(f32.contains("xorps (%rip)") && !f32.contains("movabsq"), f32);
    let f64 = fn_asm_exact(out, "fneg_f64_loop");
    assert((f64.contains("xorpd (%rip)") || f64.contains("xorps (%rip)")) && !f64.contains("movabsq"), f64);

    // 16B float minNum/maxNum reduced in vector regs without stack spills or ucomis*.
    let r4_min = fn_asm_prefix(out, "reduce_min_num_f32x4__fs00000000007f");
    assert(r4_min.contains("minps") && !r4_min.contains("ucomiss") && !r4_min.contains("subq"), r4_min);
    let r4_max = fn_asm_prefix(out, "reduce_max_num_f32x4__fs00000000007f");
    assert(r4_max.contains("maxps") && !r4_max.contains("ucomiss") && !r4_max.contains("subq"), r4_max);
    let r2_min = fn_asm_prefix(out, "reduce_min_num_f64x2__fs00000000007f");
    assert(
        (r2_min.contains("minpd") || r2_min.contains("minps")) && !r2_min.contains("ucomisd") && !r2_min.contains(
            "subq",
        ),
        r2_min,
    );
    let r2_max = fn_asm_prefix(out, "reduce_max_num_f64x2__fs00000000007f");
    assert(
        (r2_max.contains("maxpd") || r2_max.contains("maxps")) && !r2_max.contains("ucomisd") && !r2_max.contains(
            "subq",
        ),
        r2_max,
    );
}

fn check_v3_invariants(out: str, is_win: bool) {
    check_common_carry(out);

    // RIP-relative vxorps/vxorpd, zero movabsq.
    let f32 = fn_asm_exact(out, "fneg_f32_loop");
    assert(f32.contains("vxorps (%rip)") && !f32.contains("movabsq"), f32);
    let f64 = fn_asm_exact(out, "fneg_f64_loop");
    assert((f64.contains("vxorpd (%rip)") || f64.contains("vxorps (%rip)")) && !f64.contains("movabsq"), f64);

    // 16B and 32B f32/f64 minNum/maxNum in vector regs.
    let r4_min = fn_asm_prefix(out, "reduce_min_num_f32x4");
    assert(
        r4_min.contains("vminps") && r4_min.contains("vblendvps") && !r4_min.contains("vucomiss") && (is_win || !r4_min.contains(
            "subq",
        )),
        r4_min,
    );
    let r8_max = fn_asm_prefix(out, "reduce_max_num_f32x8");
    assert(
        r8_max.contains("vmaxps") && r8_max.contains("vblendvps") && !r8_max.contains("vucomiss") && (is_win || !r8_max.contains(
            "subq",
        )),
        r8_max,
    );
    let r4d_min = fn_asm_prefix(out, "reduce_min_num_f64x4");
    assert(
        r4d_min.contains("vminpd") && r4d_min.contains("vblendvpd") && !r4d_min.contains("vucomisd") && (is_win || !r4d_min.contains(
            "subq",
        )),
        r4d_min,
    );

    // sum_u8_loop hoists zero vreg outside loop, zero vpxor and zero loop-body vmovaps.
    let su8 = fn_asm_exact(out, "sum_u8_loop");
    assert(!su8.contains("vpxor"), su8);
    assert_eq(count_substr(su8, "vpsadbw"), 3);
    let p_sad = su8.find("vpsadbw");
    assert(p_sad >= 0, su8);
    let p_jb = su8.slice(p_sad as usize, su8.len()).find("jb ");
    assert(p_jb >= 0, su8);
    let loop_body = su8.slice(p_sad as usize, p_sad as usize + p_jb as usize);
    assert(!loop_body.contains("vmovaps"), loop_body);

    // AVX2 128-bit vpbroadcast* + rematerializable constant splat + Map probe.
    let sp8 = fn_asm_prefix(out, "splat_u8x16_loop");
    assert(sp8.contains("vpbroadcastb %") && !sp8.contains("vpunpcklbw") && !sp8.contains("vpshuflw"), sp8);
    let sp16 = fn_asm_prefix(out, "splat_u16x8_loop");
    assert(sp16.contains("vpbroadcastw %") && !sp16.contains("vpshuflw"), sp16);
    let sp32 = fn_asm_prefix(out, "splat_u32x4_loop");
    assert(sp32.contains("vpbroadcastd %") && !sp32.contains("vpshufd"), sp32);
    let sp64 = fn_asm_prefix(out, "splat_u64x2_loop");
    assert(sp64.contains("vpbroadcastq %") && !sp64.contains("vpunpcklqdq"), sp64);
    let spc = fn_asm_prefix(out, "splat_const_u8x16_loop");
    assert(!spc.contains("vpunpcklbw") && !spc.contains("vpbroadcastb"), spc);
    let mp = fn_asm_exact(out, "map_probe_fn");
    assert(mp.contains("vpbroadcastb %xmm") || mp.contains("Table__i64__i64__slot_h"), mp);
    if !mp.contains("Table__i64__i64__slot_h") {
        assert(!mp.contains("vpunpcklbw") && !mp.contains("vmovdqu (%rsp)"), mp);
    }
}

fn check_v3_map_probe(out: str) {
    let mp = fn_asm_exact(out, "map_probe_fn");
    assert(mp.contains("vpbroadcastb %xmm") && !mp.contains("vpunpcklbw") && !mp.contains("vmovdqu (%rsp)"), mp);
}

fn check_v4_invariants(out: str) {
    check_common_carry(out);

    // 64B zmm vxorps/vxorpd (%rip), zero movabsq.
    let f32 = fn_asm_exact(out, "fneg_f32_loop");
    assert(f32.contains("vxorps (%rip), %zmm") && !f32.contains("movabsq"), f32);
    let f64 = fn_asm_exact(out, "fneg_f64_loop");
    assert(f64.contains("vxorpd (%rip), %zmm") && !f64.contains("movabsq"), f64);

    // 64B zmm minNum/maxNum reduced in vector regs.
    let r16_min = fn_asm_prefix(out, "reduce_min_num_f32x16");
    assert(
        r16_min.contains("vextractf64x4") && r16_min.contains("vminps") && !r16_min.contains("vucomiss") && !r16_min.contains(
            "subq",
        ),
        r16_min,
    );
    let r8d_max = fn_asm_prefix(out, "reduce_max_num_f64x8");
    assert(
        r8d_max.contains("vextractf64x4") && r8d_max.contains("vmaxpd") && !r8d_max.contains("vucomisd") && !r8d_max.contains(
            "subq",
        ),
        r8d_max,
    );

    // zero vpxor in sum_u8_loop.
    let su8 = fn_asm_exact(out, "sum_u8_loop");
    assert(!su8.contains("vpxor"), su8);

    // AVX-512 single-instruction GPR->XMM vpbroadcast* without vpunpcklbw/vpshuflw.
    let sp8 = fn_asm_prefix(out, "splat_u8x16_loop");
    assert(sp8.contains("vpbroadcastb %") && !sp8.contains("vpunpcklbw") && !sp8.contains("vpshuflw"), sp8);
    let sp16 = fn_asm_prefix(out, "splat_u16x8_loop");
    assert(sp16.contains("vpbroadcastw %") && !sp16.contains("vpshuflw"), sp16);
    let sp32 = fn_asm_prefix(out, "splat_u32x4_loop");
    assert(sp32.contains("vpbroadcastd %") && !sp32.contains("vpshufd"), sp32);
    let sp64 = fn_asm_prefix(out, "splat_u64x2_loop");
    assert(sp64.contains("vpbroadcastq %") && !sp64.contains("vpunpcklqdq"), sp64);
    let mp = fn_asm_exact(out, "map_probe_fn");
    assert(mp.contains("vpbroadcastb %") || mp.contains("Table__i64__i64__slot_h"), mp);
    if !mp.contains("Table__i64__i64__slot_h") {
        assert(!mp.contains("vpunpcklbw") && !mp.contains("vmovdqu (%rsp)"), mp);
    }
}

fn check_v4_map_probe(out: str) {
    let mp = fn_asm_exact(out, "map_probe_fn");
    assert(mp.contains("vpbroadcastb %") && !mp.contains("vpunpcklbw") && !mp.contains("vmovdqu (%rsp)"), mp);
}

@test
fn x64_simd_runtime_o3() {
    let p = cli::proj_new();
    p.mkfile("main.spc", SUITE_SRC);
    let b = p.native_build("--profile=release", "main.spc");
    assert(b.ok(), b.text());
    let rc = p.run_bin();
    assert_eq(rc, 0);
}

@test
fn x64_simd_inspect_targets() {
    let p = cli::proj_new();
    p.mkfile("main.spc", SUITE_SRC);
    p.mkfile("map_probe.spc", MAP_PROBE_SRC);

    let r_v1 = cli::superc_in(p.dir(), "inspect -O3 --asm --target=linux --arch=x86_64 main.spc");
    assert(r_v1.ok(), r_v1.text());
    check_v1_invariants(r_v1.text());

    let r_v3 = cli::superc_in(p.dir(), "inspect -O3 --asm --target=linux --arch=x86_64 --target-cpu=x86-64-v3 main.spc");
    assert(r_v3.ok(), r_v3.text());
    check_v3_invariants(r_v3.text(), false);

    let r_v3_map = cli::superc_in(
        p.dir(),
        "inspect -O3 --asm --target=linux --arch=x86_64 --target-cpu=x86-64-v3 map_probe.spc",
    );
    assert(r_v3_map.ok(), r_v3_map.text());
    check_v3_map_probe(r_v3_map.text());

    let r_v4 = cli::superc_in(p.dir(), "inspect -O3 --asm --target=linux --arch=x86_64 --target-cpu=x86-64-v4 main.spc");
    assert(r_v4.ok(), r_v4.text());
    check_v4_invariants(r_v4.text());

    let r_v4_map = cli::superc_in(
        p.dir(),
        "inspect -O3 --asm --target=linux --arch=x86_64 --target-cpu=x86-64-v4 map_probe.spc",
    );
    assert(r_v4_map.ok(), r_v4_map.text());
    check_v4_map_probe(r_v4_map.text());

    let r_win = cli::superc_in(
        p.dir(),
        "inspect -O3 --asm --target=windows --arch=x86_64 --target-cpu=x86-64-v3 main.spc",
    );
    assert(r_win.ok(), r_win.text());
    check_v3_invariants(r_win.text(), true);

    let r_win_map = cli::superc_in(
        p.dir(),
        "inspect -O3 --asm --target=windows --arch=x86_64 --target-cpu=x86-64-v3 map_probe.spc",
    );
    assert(r_win_map.ok(), r_win_map.text());
    check_v3_map_probe(r_win_map.text());
}

const X64_LIR_SRC: str = M"(lir ptr 8
sym @fneg_f32x4 fn global used
sym @fneg_f64x2 fn global used
sym @rmin_f32x4 fn global used
sym @rmax_f32x4 fn global used
sym @rmin_f64x2 fn global used
sym @rmax_f64x2 fn global used
sym @vsumw_loop fn global used
sym @add_u128_or8 fn global used
sym @sub_u128_or8 fn global used
sym @sat_add_u128_or8 fn global used
sym @splat_v16i8 fn global used

fn @fneg_f32x4
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v4f32 v0 align 0
  v3 = fneg.v4f32 v2
  store v3, v1 align 0
  ret

fn @fneg_f64x2
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v2f64 v0 align 0
  v3 = fneg.v2f64 v2
  store v3, v1 align 0
  ret

fn @rmin_f32x4
  sig (ptr) -> f32
b0(v0: ptr):
  v1 = load.v4f32 v0 align 0
  v2 = vop.reduce_min_num.f32 (v1)
  ret v2

fn @rmax_f32x4
  sig (ptr) -> f32
b0(v0: ptr):
  v1 = load.v4f32 v0 align 0
  v2 = vop.reduce_max_num.f32 (v1)
  ret v2

fn @rmin_f64x2
  sig (ptr) -> f64
b0(v0: ptr):
  v1 = load.v2f64 v0 align 0
  v2 = vop.reduce_min_num.f64 (v1)
  ret v2

fn @rmax_f64x2
  sig (ptr) -> f64
b0(v0: ptr):
  v1 = load.v2f64 v0 align 0
  v2 = vop.reduce_max_num.f64 (v1)
  ret v2

fn @vsumw_loop
  sig (ptr, i64, ptr) -> void
b0(v0: ptr, v1: i64, v2: ptr):
  v3 = iconst.i64 0
  v4 = wconst.v2i64 0x0, 0x0
  v5 = iconst.i64 1
  jmp b1(v3, v4)
b1(v6: i64, v7: v2i64):
  v8 = icmp.ult v6, v1
  br v8, b2, b3
b2:
  v9 = ptradd v0, v6 * 16
  v10 = load.v16i8 v9 align 0
  v11 = vsumw.v2i64 v7, v10
  v12 = add.i64 v6, v5
  jmp b1(v12, v11)
b3:
  store v7, v2 align 0
  ret

fn @add_u128_or8
  sig (i64, i64, i64, i64, ptr) -> i8
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: ptr):
  v5, v6 = addo.u.i64 v0, v2
  v7 = zext.i64 v6
  v8, v9 = addo.u.i64 v1, v3
  v10, v11 = addo.u.i64 v8, v7
  v12 = or.i8 v9, v11
  store v5, v4 align 0
  store v10, v4+8 align 0
  ret v12

fn @sub_u128_or8
  sig (i64, i64, i64, i64, ptr) -> i8
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: ptr):
  v5, v6 = subo.u.i64 v0, v2
  v7 = zext.i64 v6
  v8, v9 = subo.u.i64 v1, v3
  v10, v11 = subo.u.i64 v8, v7
  v12 = or.i8 v9, v11
  store v5, v4 align 0
  store v10, v4+8 align 0
  ret v12

fn @sat_add_u128_or8
  sig (i64, i64, i64, i64, ptr) -> void
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: ptr):
  v5, v6 = addo.u.i64 v0, v2
  v7 = zext.i64 v6
  v8, v9 = addo.u.i64 v1, v3
  v10, v11 = addo.u.i64 v8, v7
  v12 = or.i8 v9, v11
  v13 = iconst.i64 -1
  v14 = select.i64 v12, v13, v5
  v15 = select.i64 v12, v13, v10
  store v14, v4 align 0
  store v15, v4+8 align 0
  ret

fn @splat_v16i8
  sig (i8, ptr) -> void
b0(v0: i8, v1: ptr):
  v2 = splat.v16i8 v0
  store v2, v1 align 0
  ret
)";

const X64_C_DRV: str = M"(#include <stdint.h>
#include <string.h>

void fneg_f32x4(const float *, float *);
void fneg_f64x2(const double *, double *);
float rmin_f32x4(const float *);
float rmax_f32x4(const float *);
double rmin_f64x2(const double *);
double rmax_f64x2(const double *);
void vsumw_loop(const uint8_t *, uint64_t, uint64_t *);
uint8_t add_u128_or8(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
uint8_t sub_u128_or8(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
void sat_add_u128_or8(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
void splat_v16i8(uint8_t, uint8_t *);

static uint32_t f2u(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
static float u2f(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static uint64_t d2u(double d) { uint64_t u; memcpy(&u, &d, 8); return u; }
static double u2d(uint64_t u) { double d; memcpy(&d, &u, 8); return d; }

int main(void) {
    uint32_t fneg_in[4] = {0x00000000u, 0x80000000u, 0x3f800000u, 0xbf800000u};
    float f_in[4], f_out[4];
    for (int i = 0; i < 4; i++) f_in[i] = u2f(fneg_in[i]);
    fneg_f32x4(f_in, f_out);
    for (int i = 0; i < 4; i++) {
        if (f2u(f_out[i]) != (fneg_in[i] ^ 0x80000000u)) return 10 + i;
    }
    uint64_t dneg_in[2] = {0x0000000000000000ull, 0x8000000000000000ull};
    double d_in[2], d_out[2];
    for (int i = 0; i < 2; i++) d_in[i] = u2d(dneg_in[i]);
    fneg_f64x2(d_in, d_out);
    for (int i = 0; i < 2; i++) {
        if (d2u(d_out[i]) != (dneg_in[i] ^ 0x8000000000000000ull)) return 20 + i;
    }

    uint32_t qnan32 = 0x7fc00000u, snan32 = 0x7f800001u, p0_32 = 0x00000000u, n0_32 = 0x80000000u;
    for (int lane = 0; lane < 4; lane++) {
        float v[4];
        for (int j = 0; j < 4; j++) v[j] = u2f(j % 2 ? snan32 : qnan32);
        v[lane] = -4.5f;
        if (rmin_f32x4(v) != -4.5f || rmax_f32x4(v) != -4.5f) return 30 + lane;
    }
    {
        float z1[4] = {u2f(p0_32), u2f(n0_32), u2f(qnan32), u2f(p0_32)};
        float z2[4] = {u2f(n0_32), u2f(p0_32), u2f(snan32), u2f(p0_32)};
        float z3[4] = {u2f(n0_32), u2f(qnan32), u2f(snan32), u2f(n0_32)};
        float alln[4] = {u2f(qnan32), u2f(snan32), u2f(qnan32), u2f(snan32)};
        if (f2u(rmin_f32x4(z1)) != n0_32 || f2u(rmax_f32x4(z1)) != p0_32) return 40;
        if (f2u(rmin_f32x4(z2)) != n0_32 || f2u(rmax_f32x4(z2)) != p0_32) return 41;
        if (f2u(rmin_f32x4(z3)) != n0_32 || f2u(rmax_f32x4(z3)) != n0_32) return 42;
        float r1 = rmin_f32x4(alln), r2 = rmax_f32x4(alln);
        if (r1 == r1 || r2 == r2) return 43;
    }

    uint64_t qnan64 = 0x7ff8000000000000ull, snan64 = 0x7ff0000000000001ull, p0_64 = 0x0ull, n0_64 = 0x8000000000000000ull;
    for (int lane = 0; lane < 2; lane++) {
        double v[2] = {u2d(qnan64), u2d(snan64)};
        v[lane] = 7.25;
        if (rmin_f64x2(v) != 7.25 || rmax_f64x2(v) != 7.25) return 50 + lane;
    }
    {
        double z1[2] = {u2d(p0_64), u2d(n0_64)};
        double z2[2] = {u2d(n0_64), u2d(p0_64)};
        double z3[2] = {u2d(n0_64), u2d(qnan64)};
        double z4[2] = {u2d(snan64), u2d(p0_64)};
        double alln[2] = {u2d(qnan64), u2d(snan64)};
        if (d2u(rmin_f64x2(z1)) != n0_64 || d2u(rmax_f64x2(z1)) != p0_64) return 60;
        if (d2u(rmin_f64x2(z2)) != n0_64 || d2u(rmax_f64x2(z2)) != p0_64) return 61;
        if (d2u(rmin_f64x2(z3)) != n0_64 || d2u(rmax_f64x2(z3)) != n0_64) return 62;
        if (d2u(rmin_f64x2(z4)) != p0_64 || d2u(rmax_f64x2(z4)) != p0_64) return 63;
        double r1 = rmin_f64x2(alln), r2 = rmax_f64x2(alln);
        if (r1 == r1 || r2 == r2) return 64;
    }

    uint8_t bytes[64];
    uint64_t wlo = 0, whi = 0, got[2] = {0, 0};
    for (int i = 0; i < 64; i++) {
        bytes[i] = (uint8_t)(i * 19 + 100);
        if ((i & 15) < 8) wlo += bytes[i]; else whi += bytes[i];
    }
    vsumw_loop(bytes, 4, got);
    if (got[0] != wlo || got[1] != whi) return 70;

    uint64_t out[2];
    if (add_u128_or8(~0ull, 0ull, 1ull, 0ull, out) != 0 || out[0] != 0 || out[1] != 1) return 80;
    if (add_u128_or8(~0ull, ~0ull, 1ull, 0ull, out) != 1 || out[0] != 0 || out[1] != 0) return 81;
    if (sub_u128_or8(0ull, 1ull, 1ull, 0ull, out) != 0 || out[0] != ~0ull || out[1] != 0) return 82;
    if (sub_u128_or8(0ull, 0ull, 1ull, 0ull, out) != 1) return 83;
    sat_add_u128_or8(~0ull, ~0ull - 1ull, 1ull, 1ull, out);
    if (out[0] != ~0ull || out[1] != ~0ull) return 84;
    sat_add_u128_or8(~0ull, 0ull, 1ull, 0ull, out);
    if (out[0] != 0ull || out[1] != 1ull) return 85;

    uint8_t sp[16];
    splat_v16i8(0xA5, sp);
    for (int i = 0; i < 16; i++) if (sp[i] != 0xA5) return 90 + i;

    return 0;
}
)";

fn emit_x64_obj(os: i32, isa: i32, sse41: bool, vec: u32, macho: bool, obj: &mut Vector<u8>) {
    let mut err = String::new();
    let q = lparse::parse(X64_LIR_SRC, &mut err);
    assert(q.is_some(), err.as_str());
    let mut p = q.unwrap();
    p.cpu.vec_bits = tgt::isa(isa).vector_bits;
    p.cpu.sse41 = sse41;
    p.cpu.vtbl = sse41;
    p.cpu.addsub = sse41;
    p.cpu.vector = vec;
    if vec == 64 {
        p.cpu.vec_bits |= 0x0C;
    }
    let prep_os = if macho {
        tgt::axis_index("linux", false)
    } else {
        os
    };
    assert(nat::prepare(&mut p, prep_os, isa, &mut err), err.as_str());
    let mut fs_ = Vector::<u32>::new();
    let mut ds = Vector::<u32>::new();
    for i in 0..p.syms.len() {
        let s = p.syms[i];
        if s.def != NONE {
            if s.kind == SK_FUNC {
                fs_.push(i as u32);
            } else {
                ds.push(i as u32);
            }
        }
    }
    let ok = if macho {
        nat::object_x64_macho(&p, fs_[0..fs_.len()], ds[0..ds.len()], "", obj, &mut err)
    } else {
        nat::object(&p, os, isa, fs_[0..fs_.len()], ds[0..ds.len()], "", obj, &mut err)
    };
    assert(ok, err.as_str());
}

@test
fn x64_simd_lir_x64_and_rosetta() {
    let x64 = tgt::axis_index("x86_64", true);
    let linux = tgt::axis_index("linux", false);
    for mode in 0..4 {
        let mut obj = Vector::<u8>::new();
        let sse41 = mode >= 1;
        let vec: u32 = if mode == 3 {
            64
        } else if mode == 2 {
            32
        } else {
            16
        };
        emit_x64_obj(linux, x64, sse41, vec, false, &mut obj);
        assert(obj.len() > 0);
    }

    if !cli::has_cc() {
        return;
    }
    let is_rosetta = tgt::host_os() == tgt::axis_index("macos", false) && tgt::host_isa() == tgt::axis_index(
        "aarch64",
        true,
    );
    if is_rosetta {
        let e = stdlib::getenv("SC_TEST_ROSETTA");
        if e == null || unsafe *e == 0 as char || unsafe *e == '0' as char {
            return;
        }
    } else if tgt::host_isa() != x64 {
        return;
    }

    let p = cli::proj_new();
    p.mkfile("main.c", X64_C_DRV);
    let cp = format("{}/main.c", p.dir());
    let run_os = if is_rosetta {
        tgt::axis_index("macos", false)
    } else {
        tgt::host_os()
    };
    let cc = if is_rosetta {
        format("{} -arch x86_64", unsafe str::from_cstr(cli::cc_name()))
    } else {
        format("{}", unsafe str::from_cstr(cli::cc_name()))
    };
    let runner = if is_rosetta {
        "arch -x86_64 "
    } else {
        ""
    };
    for sse41 in 0..2 {
        let mut obj = Vector::<u8>::new();
        emit_x64_obj(run_os, x64, sse41 == 1, 16, is_rosetta, &mut obj);
        let op = format("{}/lir_{}.o", p.dir(), sse41);
        let bp = format("{}/prog_{}", p.dir(), sse41);
        let f = stdio::fopen(&op, "wb");
        assert(f != null);
        unsafe stdio::fwrite(obj.as_ptr(), 1, obj.len(), f);
        unsafe stdio::fclose(f);
        let mut cmd = format("{} -o \"{}\" \"{}\" \"{}\" {}", &cc, &bp, &cp, &op, tgt::os(run_os).libm);
        assert_eq(cli::run_with(cmd.cstr(), null, null, null, ""), 0);
        let mut run = format("{}\"{}\"", runner, &bp);
        assert_eq(cli::run_with(run.cstr(), null, null, null, ""), 0);
    }
}
