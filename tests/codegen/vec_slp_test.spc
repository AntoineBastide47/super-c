// Tests for LIR loop vectorization, cost modeling, masked stores, and SLP.
// Verifies runtime (-O3) behavior and `inspect` output across targets.
import tests::cli_harness as cli;

const SUITE_SRC: str = M"(import std::simd as simd;

@noinline
@export("conv_loop_f64_to_i32")
fn conv_loop_f64_to_i32(src: []f64, dst: []mut i32) {
    let n = src.len().min(dst.len());
    for i in 0..n {
        dst[i] = src[i] as i32;
    }
}

@noinline
@export("dot_f32")
fn dot_f32(a: []f32, b: []f32) f32 {
    let n = a.len().min(b.len());
    let mut sum: f32 = 0.0;
    for i in 0..n {
        sum += a[i] * b[i];
    }
    return sum;
}

@noinline
@export("dot_f64")
fn dot_f64(a: []f64, b: []f64) f64 {
    let n = a.len().min(b.len());
    let mut sum: f64 = 0.0;
    for i in 0..n {
        sum += a[i] * b[i];
    }
    return sum;
}

@noinline
@export("dist_sq_f64")
fn dist_sq_f64(a: []f64, b: []f64) f64 {
    let n = a.len().min(b.len());
    let mut sum: f64 = 0.0;
    for i in 0..n {
        let d = a[i] - b[i];
        sum += d * d;
    }
    return sum;
}

struct S24 {
    a: i64,
    b: i64,
    c: i64,
}

@noinline
@export("id_s24")
fn id_s24(s: S24) S24 {
    return s;
}

@noinline
@export("fill_array4")
fn fill_array4(x: i64) [i64; 4] {
    return [x.wrapping_add(1), x.wrapping_add(2), x.wrapping_add(3), x.wrapping_add(4)];
}

@noinline
@export("fill_array_out")
fn fill_array_out(x: i64, out: &mut [i64; 4]) {
    out[0] = x.wrapping_add(1);
    out[1] = x.wrapping_add(2);
    out[2] = x.wrapping_add(3);
    out[3] = x.wrapping_add(4);
}

@noinline
@export("ascii_lower_bitwise")
fn ascii_lower_bitwise(s: []mut u8) {
    for i in 0..s.len() {
        let b = s[i];
        if b >= 65u8 && b <= 90u8 {
            s[i] = b | 32u8;
        }
    }
}

@noinline
@export("cond_store_no_read")
fn cond_store_no_read(src: []u8, dst: []mut u8) {
    let n = src.len().min(dst.len());
    for i in 0..n {
        if src[i] != 0u8 {
            dst[i] = src[i];
        }
    }
}

@noinline
@export("simd_saxpy")
fn simd_saxpy(a: f32, x: []f32, y: []mut f32) {
    let n = x.len().min(y.len());
    let va = simd::Simd::<f32, 4>::splat(a);
    let mut i: usize = 0;
    while i + 4 <= n {
        let vx = simd::load::<f32, 4>(x, i);
        let vy = simd::load::<f32, 4>(y, i);
        let r = va * vx + vy;
        simd::store::<f32, 4>(y, i, r);
        i += 4;
    }
    while i < n {
        y[i] = a * x[i] + y[i];
        i += 1;
    }
}

@noinline
@export("simd_sum_i32")
fn simd_sum_i32(x: []i32) i32 {
    let n = x.len();
    let mut acc = simd::Simd::<i32, 4>::splat(0);
    let mut i: usize = 0;
    while i + 4 <= n {
        let v = simd::load::<i32, 4>(x, i);
        acc = acc.wrapping_add(v);
        i += 4;
    }
    let mut sum = simd::reduce_add::<i32, 4>(acc);
    while i < n {
        sum = sum.wrapping_add(x[i]);
        i += 1;
    }
    return sum;
}

@noinline
@export("cond_simd_fallback")
fn cond_simd_fallback(flag: bool, x: []i32) i32 {
    let n = x.len();
    let mut i: usize = 0;
    let mut sum: i32 = 0;
    if flag {
        let mut acc = simd::Simd::<i32, 4>::splat(0);
        while i + 4 <= n {
            let v = simd::load::<i32, 4>(x, i);
            acc = acc.wrapping_add(v);
            i += 4;
        }
        sum = simd::reduce_add::<i32, 4>(acc);
    }
    while i < n {
        sum = sum.wrapping_add(x[i]);
        i += 1;
    }
    return sum;
}

@noinline
@export("opt_pair_i64_wrap")
fn opt_pair_i64_wrap(x: Option<(i32, i32)>, out: &mut (i64, i64)) {
    switch x {
        Some((a, b)) => {
            out.0 = (a as i64).wrapping_add(1);
            out.1 = (b as i64).wrapping_add(2);
        },
        None => {},
    }
}

struct BigMix {
    pad: i32,
    a: i32,
    b: i32,
    c: i64,
    d: i64,
    e: i64,
}

@noinline
@export("big_mix_i64_wrap")
fn big_mix_i64_wrap(x: BigMix, out: &mut (i64, i64)) {
    out.0 = (x.a as i64).wrapping_add(1);
    out.1 = (x.b as i64).wrapping_add(2);
}

@noinline
@export("find_byte_u8")
fn find_byte_u8(s: []u8, needle: u8) usize {
    for i in 0..s.len() {
        if s[i] == needle {
            return i;
        }
    }
    return s.len();
}

@noinline
@export("linear_search")
fn linear_search(s: []i32, target: i32) usize {
    for i in 0..s.len() {
        if s[i] == target {
            return i;
        }
    }
    return s.len();
}

@noinline
@export("str_scan_count")
fn str_scan_count(s: []u8, needle: u8) usize {
    let mut c: usize = 0;
    for i in 0..s.len() {
        if s[i] == needle {
            c += 1;
        }
    }
    return c;
}

@noinline
@export("count_u8_with_u16")
fn count_u8_with_u16(src: []u8, dst: []mut u16, k: u8) usize {
    let n = src.len().min(dst.len());
    let mut c: usize = 0;
    for i in 0..n {
        let b = src[i];
        dst[i] = b;
        if b == k {
            c += 1;
        }
    }
    return c;
}

@noinline
@export("swar_string_special_u64")
fn swar_string_special_u64(w: u64) u64 {
    let ones = 0x0101_0101_0101_0101u64;
    let highs = 0x8080_8080_8080_8080u64;
    let mc = w.wrapping_sub(0x2020_2020_2020_2020u64) & ~w & highs;
    let xq = w ^ 0x2222_2222_2222_2222u64;
    let mq = xq.wrapping_sub(ones) & ~xq & highs;
    let xb = w ^ 0x5C5C_5C5C_5C5C_5C5Cu64;
    let mb = xb.wrapping_sub(ones) & ~xb & highs;
    return (mq | mb) | mc;
}

fn check_f32_bits(a: f32, b: f32) bool {
    return a.to_bits() == b.to_bits();
}

fn check_f64_bits(a: f64, b: f64) bool {
    return a.to_bits() == b.to_bits();
}

fn main() i32 {
    let lens: [usize; 12] = [0, 1, 3, 7, 8, 15, 16, 17, 31, 32, 33, 65];

    // f64 -> i32 conversion across all edge lengths.
    let mut f64_buf: [f64; 65] = [0.0; 65];
    let mut i32_dst: [i32; 65] = [0; 65];
    for i in 0..65usize {
        let sign = if (i & 1) == 0 { 1.0 } else { -1.0 };
        f64_buf[i] = sign * ((i as f64) * 3.75 + 0.5);
    }
    for li in 0..12usize {
        let n = lens[li];
        for i in 0..65usize {
            i32_dst[i] = -999999;
        }
        conv_loop_f64_to_i32(&f64_buf[0..n], &mut i32_dst[0..n]);
        for i in 0..n {
            if i32_dst[i] != (f64_buf[i] as i32) {
                return 1;
            }
        }
        for i in n..65usize {
            if i32_dst[i] != -999999 {
                return 2;
            }
        }
    }

    // exact IEEE-754 ordered FP reductions (order sensitivity, -0.0, NaN).
    let mut fa: [f32; 65] = [0.0f32; 65];
    let mut fb: [f32; 65] = [0.0f32; 65];
    let mut da: [f64; 65] = [0.0; 65];
    let mut db: [f64; 65] = [0.0; 65];
    for i in 0..65usize {
        fa[i] = if i == 0 { 1.0e7f32 } else if (i & 1) == 1 { 0.3f32 } else { -0.2f32 };
        fb[i] = 1.0f32 + (i as f32) * 0.125f32;
        da[i] = if i == 0 { 1.0e15 } else if (i & 1) == 1 { 0.3 } else { -0.2 };
        db[i] = 1.0 + (i as f64) * 0.125;
    }
    for li in 0..12usize {
        let n = lens[li];
        let mut ref_f32: f32 = 0.0;
        let mut ref_f64: f64 = 0.0;
        let mut ref_dist: f64 = 0.0;
        for i in 0..n {
            ref_f32 += fa[i] * fb[i];
            ref_f64 += da[i] * db[i];
            let d = da[i] - db[i];
            ref_dist += d * d;
        }
        if !check_f32_bits(dot_f32(&fa[0..n], &fb[0..n]), ref_f32) {
            return 3;
        }
        if !check_f64_bits(dot_f64(&da[0..n], &db[0..n]), ref_f64) {
            return 4;
        }
        if !check_f64_bits(dist_sq_f64(&da[0..n], &db[0..n]), ref_dist) {
            return 5;
        }
    }
    // Check -0.0 and NaN propagation.
    let neg_z_a: [f64; 4] = [-0.0, -0.0, -0.0, -0.0];
    let pos_z_b: [f64; 4] = [1.0, 1.0, 1.0, 1.0];
    if !check_f64_bits(dot_f64(&neg_z_a[0..4], &pos_z_b[0..4]), 0.0) {
        return 6;
    }
    let nan_a: [f64; 4] = [1.0, 0.0 / 0.0, 2.0, 3.0];
    if !dot_f64(&nan_a[0..4], &pos_z_b[0..4]).is_nan() {
        return 7;
    }

    // GP-register aggregates and Win64 Option<(i32, i32)>.
    let s24 = id_s24(S24 { a: 11, b: -22, c: 33 });
    if s24.a != 11 || s24.b != -22 || s24.c != 33 {
        return 8;
    }
    let arr4 = fill_array4(100);
    if arr4[0] != 101 || arr4[1] != 102 || arr4[2] != 103 || arr4[3] != 104 {
        return 9;
    }
    let mut arr4_out: [i64; 4] = [0; 4];
    fill_array_out(200, &mut arr4_out);
    if arr4_out[0] != 201 || arr4_out[1] != 202 || arr4_out[2] != 203 || arr4_out[3] != 204 {
        return 10;
    }
    let mut pair_out: (i64, i64) = (-1, -1);
    opt_pair_i64_wrap(Some((10, -20)), &mut pair_out);
    if pair_out.0 != 11 || pair_out.1 != -18 {
        return 11;
    }
    opt_pair_i64_wrap(None, &mut pair_out);
    if pair_out.0 != 11 || pair_out.1 != -18 {
        return 12;
    }
    big_mix_i64_wrap(BigMix { pad: 9, a: 30, b: -40, c: 1, d: 2, e: 3 }, &mut pair_out);
    if pair_out.0 != 31 || pair_out.1 != -38 {
        return 13;
    }

    // ascii_lower_bitwise (blend-store) and cond_store_no_read across all edge lengths.
    let mut txt: [u8; 65] = [0; 65];
    let mut csrc: [u8; 65] = [0; 65];
    let mut cdst: [u8; 65] = [0; 65];
    for li in 0..12usize {
        let n = lens[li];
        for i in 0..65usize {
            txt[i] = (60u8 + (i % 40) as u8);
            csrc[i] = if (i % 3) == 0 { 0u8 } else { (i + 1) as u8 };
            cdst[i] = 0xAAu8;
        }
        ascii_lower_bitwise(&mut txt[0..n]);
        for i in 0..n {
            let orig = 60u8 + (i % 40) as u8;
            let want = if orig >= 65u8 && orig <= 90u8 { orig | 32u8 } else { orig };
            if txt[i] != want {
                return 14;
            }
        }
        for i in n..65usize {
            if txt[i] != 60u8 + (i % 40) as u8 {
                return 15;
            }
        }
        cond_store_no_read(&csrc[0..n], &mut cdst[0..n]);
        for i in 0..n {
            let want = if (i % 3) == 0 { 0xAAu8 } else { (i + 1) as u8 };
            if cdst[i] != want {
                return 16;
            }
        }
    }

    // explicit SIMD + scalar tail AND conditional fallback.
    let mut sx: [f32; 65] = [0.0f32; 65];
    let mut sy: [f32; 65] = [0.0f32; 65];
    let mut ix: [i32; 65] = [0; 65];
    for i in 0..65usize {
        sx[i] = (i as f32) * 0.5f32;
        ix[i] = (i as i32) * 3 - 50;
    }
    for li in 0..12usize {
        let n = lens[li];
        for i in 0..65usize {
            sy[i] = (i as f32) + 1.0f32;
        }
        simd_saxpy(2.5f32, &sx[0..n], &mut sy[0..n]);
        for i in 0..n {
            let want = 2.5f32 * sx[i] + ((i as f32) + 1.0f32);
            if !check_f32_bits(sy[i], want) {
                return 17;
            }
        }
        let mut ref_sum: i32 = 0;
        for i in 0..n {
            ref_sum = ref_sum.wrapping_add(ix[i]);
        }
        if simd_sum_i32(&ix[0..n]) != ref_sum {
            return 18;
        }
        if cond_simd_fallback(true, &ix[0..n]) != ref_sum || cond_simd_fallback(false, &ix[0..n]) != ref_sum {
            return 19;
        }
    }

    // first_lane early-exit byte & i32 search (boundary matches, multiple matches, no match).
    let mut hay_u8: [u8; 65] = [1u8; 65];
    let mut hay_i32: [i32; 65] = [1; 65];
    for li in 0..12usize {
        let n = lens[li];
        for i in 0..65usize {
            hay_u8[i] = 1u8;
            hay_i32[i] = 1;
        }
        if find_byte_u8(&hay_u8[0..n], 99u8) != n || linear_search(&hay_i32[0..n], 99) != n {
            return 20;
        }
        for pos in 0..n {
            hay_u8[pos] = 99u8;
            hay_i32[pos] = 99;
            if pos + 1 < n {
                hay_u8[pos + 1] = 99u8;
                hay_i32[pos + 1] = 99;
            }
            if find_byte_u8(&hay_u8[0..n], 99u8) != pos {
                return 21;
            }
            if linear_search(&hay_i32[0..n], 99) != pos {
                return 22;
            }
            hay_u8[pos] = 1u8;
            hay_i32[pos] = 1;
            if pos + 1 < n {
                hay_u8[pos + 1] = 1u8;
                hay_i32[pos + 1] = 1;
            }
        }
    }

    // str_scan_count (epilogue bounds + vsumw) and count_u8_with_u16 (pack8 vsumw).
    let mut u16_dst: [u16; 65] = [0; 65];
    for li in 0..12usize {
        let n = lens[li];
        let mut ref_cnt: usize = 0;
        for i in 0..n {
            hay_u8[i] = if (i % 5) == 0 { 42u8 } else { (i & 31) as u8 };
            if hay_u8[i] == 42u8 {
                ref_cnt += 1;
            }
        }
        if str_scan_count(&hay_u8[0..n], 42u8) != ref_cnt {
            return 23;
        }
        if count_u8_with_u16(&hay_u8[0..n], &mut u16_dst[0..n], 42u8) != ref_cnt {
            return 24;
        }
        for i in 0..n {
            if u16_dst[i] != hay_u8[i] as u16 {
                return 25;
            }
        }
    }

    // pure-GPR 2x u64 SWAR special-byte mask (`"`, `\`, < 0x20).
    let plain_w: u64 = 0x6162_6364_6566_6768u64; // "hgfedcba"
    if swar_string_special_u64(plain_w) != 0u64 {
        return 26;
    }
    let quote_w: u64 = 0x6162_2264_6566_6768u64; // '"' at byte 5
    if swar_string_special_u64(quote_w) != 0x0000_8000_0000_0000u64 {
        return 27;
    }
    let slash_w: u64 = 0x6162_6364_655C_6768u64; // '\\' at byte 2
    if swar_string_special_u64(slash_w) != 0x0000_0000_0080_0000u64 {
        return 28;
    }
    let ctrl_w: u64 = 0x6162_6364_6566_670Au64; // '\n' at byte 0
    if swar_string_special_u64(ctrl_w) != 0x0000_0000_0000_0080u64 {
        return 29;
    }
    return 0;
}
)";

fn fn_lir<'a>(out: str<'a>, name: str) str<'a> {
    let mut hdr = String::from("fn @");
    hdr.push_str(name);
    hdr.push('\n');
    let hs = hdr.as_str();
    let mut start = out.len();
    for i in 0..out.len() {
        if i + hs.len() <= out.len() && (i == 0 || out.byte_at(i - 1) == b'\n') {
            let mut eq = true;
            for j in 0..hs.len() {
                if out.byte_at(i + j) != hs.byte_at(j) {
                    eq = false;
                    break;
                }
            }
            if eq {
                start = i;
                break;
            }
        }
    }
    assert(start < out.len(), name);
    let mut end = out.len();
    let mut i = start + hs.len();
    while i < out.len() {
        if out.byte_at(i - 1) == b'\n' {
            if i + 4 <= out.len() && out.byte_at(i) == b'f' && out.byte_at(i + 1) == b'n' && out.byte_at(i + 2) == b' ' && out.byte_at(
                i + 3,
            ) == b'@' {
                end = i;
                break;
            }
            if i + 4 <= out.len() && out.byte_at(i) == b'=' && out.byte_at(i + 1) == b'=' && out.byte_at(i + 2) == b'=' && out.byte_at(
                i + 3,
            ) == b' ' {
                end = i;
                break;
            }
        }
        i += 1;
    }
    return out.slice(start, end);
}

fn fn_asm<'a>(out: str<'a>, name: str) str<'a> {
    let marker = "=== Assembly ";
    let mut asm_at = out.len();
    for i in 0..out.len() {
        if i + marker.len() <= out.len() {
            let mut eq = true;
            for j in 0..marker.len() {
                if out.byte_at(i + j) != marker.byte_at(j) {
                    eq = false;
                    break;
                }
            }
            if eq {
                asm_at = i;
                break;
            }
        }
    }
    assert(asm_at < out.len(), "missing Assembly section");
    let mut start = out.len();
    let mut hdr_len: usize = 0;
    for pass in 0..2 {
        let mut lbl = String::from(name);
        if pass == 0 {
            lbl.push_str(".base:\n");
        } else {
            lbl.push(':');
            lbl.push('\n');
        }
        let ls = lbl.as_str();
        for i in asm_at..out.len() {
            if i + ls.len() <= out.len() && out.byte_at(i - 1) == b'\n' {
                let mut eq = true;
                for j in 0..ls.len() {
                    if out.byte_at(i + j) != ls.byte_at(j) {
                        eq = false;
                        break;
                    }
                }
                if eq {
                    start = i;
                    hdr_len = ls.len();
                    break;
                }
            }
        }
        if start < out.len() {
            break;
        }
    }
    assert(start < out.len(), name);
    let mut end = out.len();
    let mut i = start + hdr_len;
    while i < out.len() {
        if out.byte_at(i - 1) == b'\n' && out.byte_at(i) != b' ' && out.byte_at(i) != b'\n' && out.byte_at(i) != b'\r' {
            end = i;
            break;
        }
        i += 1;
    }
    return out.slice(start, end);
}

fn check_target_invariants(out: str, is_x64: bool, is_v4: bool, is_win64: bool) {
    // direct f64 -> i32 vector conversion with no v2i64/v4i64 intermediate scalarization.
    let conv = fn_lir(out, "conv_loop_f64_to_i32");
    assert(conv.contains("fptosi.v"), conv);
    assert(!conv.contains("v2i64") && !conv.contains("v4i64"), conv);

    // single-accumulator ordered FP reductions do not vectorize into serial lane extraction.
    let d32 = fn_lir(out, "dot_f32");
    let d64 = fn_lir(out, "dot_f64");
    let dist = fn_lir(out, "dist_sq_f64");
    assert(!d32.contains("fmul.v") && !d32.contains("vextract"), d32);
    assert(!d64.contains("fmul.v") && !d64.contains("vextract"), d64);
    assert(!dist.contains("fmul.v") && !dist.contains("vextract"), dist);

    // <= 32B GP-register aggregates do not SLP-pack into v2i64; memory &mut [i64; 4] still does.
    let s24 = fn_lir(out, "id_s24");
    let fa4 = fn_lir(out, "fill_array4");
    let fa_out = fn_lir(out, "fill_array_out");
    assert(!s24.contains("v2i64") && !s24.contains("v4i64"), s24);
    assert(!fa4.contains("v2i64") && !fa4.contains("v4i64"), fa4);
    if is_x64 {
        assert(fa_out.contains("v2i64") || fa_out.contains("v4i64"), fa_out);
    }

    // masked stores gated on hardware support; exclusive mutable slices blend branchlessly.
    let lower = fn_lir(out, "ascii_lower_bitwise");
    let no_read = fn_lir(out, "cond_store_no_read");
    if is_v4 {
        assert(lower.contains("store_masked_ptr"), lower);
        let lower_a = fn_asm(out, "ascii_lower_bitwise");
        assert(lower_a.contains("vmovdqu8"), lower_a);
    } else {
        assert(!lower.contains("store_masked_ptr") && lower.contains("vsel"), lower);
        assert(!no_read.contains("store_masked_ptr"), no_read);
    }

    // scalar tail after explicit SIMD loop is not re-vectorized; conditional fallback still vectorizes.
    let saxpy = fn_lir(out, "simd_saxpy");
    let ssum = fn_lir(out, "simd_sum_i32");
    assert(!saxpy.contains("load.v8f32") && !saxpy.contains("load.v16f32"), saxpy);
    assert(!ssum.contains("load.v8i32") && !ssum.contains("load.v16i32") && !ssum.contains("reduce_add.i32"), ssum);
    let cfb = fn_lir(out, "cond_simd_fallback");
    assert(cfb.contains("load.v8i32") || cfb.contains("load.v16i32") || cfb.contains("reduce_add.i32"), cfb);

    // Win64 Option<(i32, i32)> does not pack load.v2i32 across 8B register-part boundary;
    // >32B memory aggregate BigMix still SLP-packs load.v2i32.
    let opair = fn_lir(out, "opt_pair_i64_wrap");
    let bmix = fn_lir(out, "big_mix_i64_wrap");
    assert(!opair.contains("load.v2i32"), opair);
    assert(bmix.contains("load.v2i32"), bmix);
    let _ = is_win64;

    // early-exit first_lane uses bitmask + ctz, never reduce_min.
    let fbu8 = fn_lir(out, "find_byte_u8");
    let lsrc = fn_lir(out, "linear_search");
    assert(!fbu8.contains("reduce_min") && fbu8.contains("ctz.nz"), fbu8);
    assert(!lsrc.contains("reduce_min") && lsrc.contains("ctz.nz"), lsrc);
    if is_x64 {
        let fbu8_a = fn_asm(out, "find_byte_u8");
        let lsrc_a = fn_asm(out, "linear_search");
        assert(fbu8_a.contains("bsf") || fbu8_a.contains("tzcnt"), fbu8_a);
        assert(lsrc_a.contains("bsf") || lsrc_a.contains("tzcnt"), lsrc_a);
    }

    // str_scan_count has no unreachable 4080 chunked epilogue loop and uses vsumw;
    // count_u8_with_u16 packs 2x v8i8 via concat + vsumw on 16B targets.
    let ssc = fn_lir(out, "str_scan_count");
    assert(!ssc.contains("iconst.i64 4080"), ssc);
    assert(ssc.contains("vsumw.v"), ssc);
    let c816 = fn_lir(out, "count_u8_with_u16");
    assert(c816.contains("vsumw.v"), c816);

    // pure-GPR 2x u64 SWAR reduction stays in GPRs (no dup/splat + reduce_or + fmov).
    let swar = fn_lir(out, "swar_string_special_u64");
    assert(!swar.contains("v2i64") && !swar.contains("splat.v") && !swar.contains("reduce_or"), swar);
    if !is_x64 {
        let swar_a = fn_asm(out, "swar_string_special_u64");
        assert(!swar_a.contains("dup ") && !swar_a.contains("fmov "), swar_a);
    }
}

@test
fn vec_slp_runtime_o3() {
    let p = cli::proj_new();
    p.mkfile("main.spc", SUITE_SRC);
    let b = p.native_build("--profile=release", "main.spc");
    assert(b.ok(), b.text());
    let rc = p.run_bin();
    assert_eq(rc, 0);
}

@test
fn vec_slp_inspect_targets() {
    let p = cli::proj_new();
    p.mkfile("main.spc", SUITE_SRC);

    let r_mac = cli::superc_in(p.dir(), "inspect -O3 --opt-lir --asm --target=macos --arch=aarch64 main.spc");
    assert(r_mac.ok(), r_mac.text());
    check_target_invariants(r_mac.text(), false, false, false);

    let r_v1 = cli::superc_in(p.dir(), "inspect -O3 --opt-lir --asm --target=linux --arch=x86_64 main.spc");
    assert(r_v1.ok(), r_v1.text());
    check_target_invariants(r_v1.text(), true, false, false);

    let r_v3 = cli::superc_in(
        p.dir(),
        "inspect -O3 --opt-lir --asm --target=linux --arch=x86_64 --target-cpu=x86-64-v3 main.spc",
    );
    assert(r_v3.ok(), r_v3.text());
    check_target_invariants(r_v3.text(), true, false, false);

    let r_win = cli::superc_in(p.dir(), "inspect -O3 --opt-lir --asm --target=windows --arch=x86_64 main.spc");
    assert(r_win.ok(), r_win.text());
    check_target_invariants(r_win.text(), true, false, true);

    let r_v4 = cli::superc_in(
        p.dir(),
        "inspect -O3 --opt-lir --asm --target=linux --arch=x86_64 --target-cpu=x86-64-v4 main.spc",
    );
    assert(r_v4.ok(), r_v4.text());
    check_target_invariants(r_v4.text(), true, true, false);
}
