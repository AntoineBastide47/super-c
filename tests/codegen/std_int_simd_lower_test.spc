// Tests for stdlib integer/SIMD lowering (non-returning panic terminators,
// widening 128-bit multiply, direct 128-bit comparisons, narrow clz/ctz,
// and full-width 256/512-bit Simd::splat/repeat lowering).
import tests::cli_harness as cli;
import tests::harness as h;

const SUITE_SRC: str = M"(import std::simd as simd;

@noinline
@export("div_i128_fn")
fn div_i128_fn(a: i128, b: i128) i128 {
    return a / b;
}

@noinline
@export("rem_i128_fn")
fn rem_i128_fn(a: i128, b: i128) i128 {
    return a % b;
}

@noinline
@export("div_u128_fn")
fn div_u128_fn(a: u128, b: u128) u128 {
    return a / b;
}

@noinline
@export("rem_u128_fn")
fn rem_u128_fn(a: u128, b: u128) u128 {
    return a % b;
}

@noinline
@export("mul_i64_widen")
fn mul_i64_widen(a: i64, b: i64) i128 {
    return (a as i128) * (b as i128);
}

@noinline
@export("mul_u64_widen")
fn mul_u64_widen(a: u64, b: u64) u128 {
    return (a as u128) * (b as u128);
}

@noinline
@export("mul_i256_widen")
fn mul_i256_widen(a: i64, b: i64) i256 {
    return (a as i256) * (b as i256);
}

@noinline
fn take_a() i32 {
    return 1;
}

@noinline
fn take_b() i32 {
    return 2;
}

@noinline
@export("cmp_i128_branch")
fn cmp_i128_branch(a: i128, b: i128) i32 {
    if a < b {
        return take_a();
    }
    return take_b();
}

@noinline
@export("cmp_u128_branch")
fn cmp_u128_branch(a: u128, b: u128) i32 {
    if a < b {
        return take_a();
    }
    return take_b();
}

@noinline
@export("cmp_i128_eq")
fn cmp_i128_eq(a: i128, b: i128) bool {
    return a == b;
}

@noinline
@export("cmp_u128_ne")
fn cmp_u128_ne(a: u128, b: u128) bool {
    return a != b;
}

@noinline
@export("clz_u8_fn")
fn clz_u8_fn(x: u8) usize {
    return x.leading_zeros();
}

@noinline
@export("clz_u16_fn")
fn clz_u16_fn(x: u16) usize {
    return x.leading_zeros();
}

@noinline
@export("clz_u32_fn")
fn clz_u32_fn(x: u32) usize {
    return x.leading_zeros();
}

@noinline
@export("ctz_usize_fn")
fn ctz_usize_fn(x: usize) usize {
    return x.trailing_zeros();
}

@noinline
@export("splat_mul_f32x8")
fn splat_mul_f32x8(x: f32, a: &[f32; 8]) [f32; 8] {
    let va = simd::Simd::<f32, 8>::from_array(*a);
    let vb = simd::Simd::<f32, 8>::splat(x);
    return (va * vb).to_array();
}

@noinline
@export("splat_add_i32x16")
fn splat_add_i32x16(x: i32, a: &[i32; 16]) [i32; 16] {
    let va = simd::Simd::<i32, 16>::from_array(*a);
    let vb = simd::Simd::<i32, 16>::splat(x);
    return va.wrapping_add(vb).to_array();
}

@noinline
@export("repeat_u8x32")
fn repeat_u8x32(x: u8) [u8; 32] {
    return [x; 32];
}

@noinline
@export("repeat_f64x8")
fn repeat_f64x8(x: f64) [f64; 8] {
    return [x; 8];
}

fn main() i32 {
    // i128 & u128 div/rem/divmod/checked/euclid
    assert_eq(div_i128_fn(100, 7), 14);
    assert_eq(rem_i128_fn(100, 7), 2);
    assert_eq(div_i128_fn(-100, 7), -14);
    assert_eq(rem_i128_fn(-100, 7), -2);
    let z128: i128 = 0;
    let mn64: i128 = i64::MIN;
    let neg_mn64: i128 = z128 - mn64;
    assert_eq(div_i128_fn(mn64, -1), neg_mn64);
    assert_eq(rem_i128_fn(mn64, -1), 0);
    let big_a: i128 = (1i128 << 100) + 12345;
    let big_b: i128 = (1i128 << 40) + 3;
    let q = div_i128_fn(big_a, big_b);
    let r = rem_i128_fn(big_a, big_b);
    assert_eq(q * big_b + r, big_a);
    assert_eq(div_u128_fn(1u128 << 100, 1u128 << 40), 1u128 << 60);
    assert_eq(rem_u128_fn((1u128 << 100) + 99, 1u128 << 40), 99u128);
    let n1_128: i128 = -1;
    let p4_128: i128 = 4;
    let mn128 = i128::min();
    let mx128 = i128::max();
    let umx128 = u128::max();
    assert_eq(big_a.checked_div(&z128), None);
    assert_eq(mn128.checked_div(&n1_128), None);
    assert_eq(big_a.checked_rem(&z128), None);
    assert_eq(mn128.checked_rem(&n1_128), None);
    assert_eq(div_i128_fn(-7, 4), -1);
    assert_eq((-7i128).div_euclid(&p4_128), -2);
    assert_eq((-7i128).rem_euclid(&p4_128), 1);

    // i64*i64 -> i128, u64*u64 -> u128, i64*i64 -> i256
    assert_eq(mul_i64_widen(0, i64::MIN), 0);
    assert_eq(mul_i64_widen(-1, i64::MIN), neg_mn64);
    assert_eq(mul_i64_widen(i64::MIN, i64::MIN), 1i128 << 126);
    assert_eq(mul_i64_widen(i64::MIN, i64::MAX), z128 - ((1i128 << 126) - (1i128 << 63)));
    assert_eq(mul_i64_widen(i64::MAX, i64::MAX), (1i128 << 126) - (1i128 << 64) + 1);
    assert_eq(mul_i64_widen(-7, 6), -42);
    assert_eq(mul_u64_widen(u64::MAX, u64::MAX), umx128 - (u64::MAX as u128) * 2);
    assert_eq(mul_i256_widen(i64::MIN, i64::MIN), 1i256 << 126);
    assert_eq(mul_i256_widen(-7, 6), -42);

    // i128/u128 comparisons & equality
    assert_eq(cmp_i128_branch(-1, 0), 1);
    assert_eq(cmp_i128_branch(0, -1), 2);
    assert_eq(cmp_i128_branch(1i128 << 80, (1i128 << 80) + 1), 1);
    let neg_pow80 = z128 - (1i128 << 80);
    assert_eq(cmp_i128_branch(neg_pow80 - 1, neg_pow80), 1);
    assert_eq(cmp_i128_branch(mn128, mx128), 1);
    assert_eq(cmp_u128_branch(1u128 << 80, (1u128 << 80) + 1), 1);
    assert_eq(cmp_u128_branch((1u128 << 80) + 1, 1u128 << 80), 2);
    assert(cmp_i128_eq(-42i128 << 64, -42i128 << 64));
    assert(!cmp_i128_eq(-42i128 << 64, (-42i128 << 64) + 1));
    assert(cmp_u128_ne(1u128 << 70, 1u128 << 71));
    assert(!cmp_u128_ne(1u128 << 70, 1u128 << 70));
    assert(-1i128 <= -1i128 && -2i128 <= -1i128 && 5i128 > -5i128 && 5i128 >= 5i128);
    assert(umx128 > 0u128 && 0u128 <= 0u128 && umx128 >= umx128);

    // leading_zeros / trailing_zeros
    assert_eq(clz_u8_fn(0), 8);
    assert_eq(clz_u8_fn(1), 7);
    assert_eq(clz_u8_fn(0x80), 0);
    assert_eq(clz_u16_fn(0), 16);
    assert_eq(clz_u16_fn(0x0100), 7);
    assert_eq(clz_u32_fn(0), 32);
    assert_eq(clz_u32_fn(1), 31);
    assert_eq(clz_u32_fn(0x0010_0000), 11);
    assert_eq(clz_u32_fn(0x8000_0000), 0);
    assert_eq((0u8).trailing_zeros(), 8);
    assert_eq((0x40u8).trailing_zeros(), 6);
    assert_eq((0u16).trailing_zeros(), 16);
    assert_eq((0x0200u16).trailing_zeros(), 9);
    assert_eq((0u32).trailing_zeros(), 32);
    assert_eq((0x0008_0000u32).trailing_zeros(), 19);
    assert_eq(ctz_usize_fn(0), usize::BITS as usize);
    assert_eq(ctz_usize_fn(1usize << 20), 20);
    assert_eq((0usize).leading_zeros(), usize::BITS as usize);

    // Simd::splat & 16/32/64B repeat
    let af32: [f32; 8] = [1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0];
    let rf32 = splat_mul_f32x8(2.5, &af32);
    for i in 0..8 {
        assert_eq(rf32[i], af32[i] * 2.5);
    }
    let rf32_z = splat_mul_f32x8(0.0, &af32);
    for i in 0..8 {
        assert_eq(rf32_z[i], 0.0);
    }
    let ai32: [i32; 16] = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16];
    let ri32 = splat_add_i32x16(100, &ai32);
    for i in 0..16 {
        assert_eq(ri32[i], ai32[i] + 100);
    }
    let ru8 = repeat_u8x32(0x5A);
    for i in 0..32 {
        assert_eq(ru8[i], 0x5A);
    }
    let rf64 = repeat_f64x8(-3.25);
    for i in 0..8 {
        assert_eq(rf64[i], -3.25);
    }
    return 0;
}
)";

fn fn_lir<'a>(out: str<'a>, name: str) str<'a> {
    let mut hdr = String::from("fn @");
    hdr.push_str(name);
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
            if eq && (i + hs.len() == out.len() || out.byte_at(i + hs.len()) == b'\n' || out.byte_at(i + hs.len()) == b'\r') {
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
    let mut lbl = String::from(name);
    lbl.push(':');
    lbl.push('\n');
    let ls = lbl.as_str();
    let mut start = out.len();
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
                break;
            }
        }
    }
    assert(start < out.len(), name);
    let mut end = out.len();
    let mut i = start + ls.len();
    while i < out.len() {
        if out.byte_at(i - 1) == b'\n' && out.byte_at(i) != b' ' && out.byte_at(i) != b'\n' && out.byte_at(i) != b'\r' {
            end = i;
            break;
        }
        i += 1;
    }
    return out.slice(start, end);
}

const fn count_substr(hay: str, needle: str) usize {
    let mut n: usize = 0;
    if needle.len() == 0 || hay.len() < needle.len() {
        return 0;
    }
    for i in 0..=hay.len() - needle.len() {
        let mut eq = true;
        for j in 0..needle.len() {
            if hay.byte_at(i + j) != needle.byte_at(j) {
                eq = false;
                break;
            }
        }
        if eq {
            n += 1;
        }
    }
    return n;
}

fn check_invariants(out: str, is_x64: bool, is_v3: bool) {
    // non-returning `panic` terminators (no returning `call @__sc_panic`) and no duplicate div-by-zero check.
    let di = fn_lir(out, "div_i128_fn");
    let ri = fn_lir(out, "rem_i128_fn");
    let du = fn_lir(out, "div_u128_fn");
    let ru = fn_lir(out, "rem_u128_fn");
    assert(!di.contains("call @__sc_panic"), di);
    assert(!ri.contains("call @__sc_panic"), ri);
    assert(!du.contains("call @__sc_panic"), du);
    assert(!ru.contains("call @__sc_panic"), ru);
    assert_eq(count_substr(di, "panic \"attempt to divide by zero\""), 1);
    assert_eq(count_substr(ri, "panic \"attempt to calculate the remainder with a divisor of zero\""), 1);
    assert_eq(count_substr(du, "panic \"attempt to divide by zero\""), 1);
    assert_eq(count_substr(ru, "panic \"attempt to calculate the remainder with a divisor of zero\""), 1);

    // i64*i64 -> i128 and u64*u64 -> u128 lower natively with zero branches, zero panics, zero loops.
    let mi = fn_lir(out, "mul_i64_widen");
    let mu = fn_lir(out, "mul_u64_widen");
    assert(!mi.contains("panic") && !mi.contains("br ") && !mi.contains("call "), mi);
    assert(mi.contains("mulhu.i64"), mi);
    assert(!mu.contains("panic") && !mu.contains("br ") && !mu.contains("call "), mu);
    assert(mu.contains("mulhu.i64"), mu);
    let mi_a = fn_asm(out, "mul_i64_widen");
    let mu_a = fn_asm(out, "mul_u64_widen");
    if is_x64 {
        assert((mi_a.contains("mulq") || mi_a.contains("mulxq")) && !mi_a.contains("call "), mi_a);
        assert((mu_a.contains("mulq") || mu_a.contains("mulxq")) && !mu_a.contains("call "), mu_a);
    } else {
        assert(mi_a.contains("umulh") && !mi_a.contains("bl "), mi_a);
        assert(mu_a.contains("umulh") && !mu_a.contains("bl "), mu_a);
    }

    // direct 128-bit compare/branch and XOR+OR equality without `is_negative` or loop.
    let ci_b = fn_lir(out, "cmp_i128_branch");
    let cu_b = fn_lir(out, "cmp_u128_branch");
    assert(!ci_b.contains("lshr.i64") && !ci_b.contains("select."), ci_b);
    assert(ci_b.contains("icmp.slt") && ci_b.contains("icmp.sgt") && ci_b.contains("icmp.ult"), ci_b);
    assert(!cu_b.contains("select."), cu_b);
    let ceq = fn_lir(out, "cmp_i128_eq");
    let cne = fn_lir(out, "cmp_u128_ne");
    assert(ceq.contains("xor.i64") && ceq.contains("or.i64") && ceq.contains("icmp.eq"), ceq);
    assert(cne.contains("xor.i64") && cne.contains("or.i64") && cne.contains("icmp.ne"), cne);

    // narrow leading_zeros / trailing_zeros emit no dead +32/-32 or select.
    let c8 = fn_lir(out, "clz_u8_fn");
    let c16 = fn_lir(out, "clz_u16_fn");
    let c32 = fn_lir(out, "clz_u32_fn");
    let tzp = fn_lir(out, "ctz_usize_fn");
    assert(c8.contains("clz.i8") && !c8.contains("add.") && !c8.contains("sub."), c8);
    assert(c16.contains("clz.i16") && !c16.contains("add.") && !c16.contains("sub."), c16);
    assert(c32.contains("clz.i32") && !c32.contains("add.") && !c32.contains("sub."), c32);
    assert(tzp.contains("ctz.i64") && !tzp.contains("select."), tzp);

    // Simd::<f32, 8>::splat, Simd::<i32, 16>::splat, and 32/64B repeat emit
    // full-width splats without a 16B stack-store relay (`slot s1`).
    let sf8 = fn_lir(out, "splat_mul_f32x8");
    let si16 = fn_lir(out, "splat_add_i32x16");
    let ru8 = fn_lir(out, "repeat_u8x32");
    let rf64 = fn_lir(out, "repeat_f64x8");
    assert(!sf8.contains("slot s1"), sf8);
    assert(!si16.contains("slot s1"), si16);
    if is_v3 {
        assert(sf8.contains("splat.v8f32") && !sf8.contains("splat.v4f32"), sf8);
        assert(ru8.contains("splat.v32i8") && !ru8.contains("splat.v16i8"), ru8);
        assert(rf64.contains("splat.v4f64") && !rf64.contains("splat.v2f64"), rf64);
    } else if !is_x64 {
        assert(sf8.contains("splat.v4f32"), sf8);
        assert(rf64.contains("splat.v2f64"), rf64);
        let si16_a = fn_asm(out, "splat_add_i32x16");
        assert(si16_a.contains("dup "), si16_a);
    } else {
        let _ = ru8;
        let _ = rf64;
    }
}

@test
fn std_lower_runtime_o3() {
    let p = cli::proj_new();
    p.mkfile("main.spc", SUITE_SRC);
    let b = p.native_build("--profile=release", "main.spc");
    assert(b.ok(), b.text());
    let rc = p.run_bin();
    assert_eq(rc, 0);
}

@test
fn std_lower_traps() {
    let mut b = h::ExitBatch::new();
    b.add_trap(
        "i128 div by zero",
        "fn main() i32 { let a: i128 = 7; let z: i128 = 0; let q = a / z; return q as i32; }",
        "attempt to divide by zero",
    );
    b.add_trap(
        "i128 rem by zero",
        "fn main() i32 { let a: i128 = 7; let z: i128 = 0; let r = a % z; return r as i32; }",
        "attempt to calculate the remainder with a divisor of zero",
    );
    b.add_trap(
        "i128 min div -1",
        "fn main() i32 { let a: i128 = i128::min(); let n: i128 = -1; let q = a / n; return q as i32; }",
        "attempt to divide with overflow",
    );
    b.add_trap(
        "i128 min rem -1",
        "fn main() i32 { let a: i128 = i128::min(); let n: i128 = -1; let r = a % n; return r as i32; }",
        "attempt to calculate the remainder with overflow",
    );
    b.add_trap(
        "u128 div by zero",
        "fn main() i32 { let a: u128 = 7; let z: u128 = 0; let q = a / z; return q as i32; }",
        "attempt to divide by zero",
    );
    b.add_trap(
        "u128 rem by zero",
        "fn main() i32 { let a: u128 = 7; let z: u128 = 0; let r = a % z; return r as i32; }",
        "attempt to calculate the remainder with a divisor of zero",
    );
    b.run();
}

@test
fn std_lower_inspect_targets() {
    let p = cli::proj_new();
    p.mkfile("main.spc", SUITE_SRC);

    let r_mac = cli::superc_in(p.dir(), "inspect -O3 --opt-lir --asm --target=macos --arch=aarch64 main.spc");
    assert(r_mac.ok(), r_mac.text());
    check_invariants(r_mac.text(), false, false);

    let r_v1 = cli::superc_in(p.dir(), "inspect -O3 --opt-lir --asm --target=linux --arch=x86_64 main.spc");
    assert(r_v1.ok(), r_v1.text());
    check_invariants(r_v1.text(), true, false);

    let r_v3 = cli::superc_in(
        p.dir(),
        "inspect -O3 --opt-lir --asm --target=linux --arch=x86_64 --target-cpu=x86-64-v3 main.spc",
    );
    assert(r_v3.ok(), r_v3.text());
    check_invariants(r_v3.text(), true, true);

    let r_win = cli::superc_in(p.dir(), "inspect -O3 --opt-lir --asm --target=windows --arch=x86_64 main.spc");
    assert(r_win.ok(), r_win.text());
    check_invariants(r_win.text(), true, false);
}
