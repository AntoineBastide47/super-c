// Tests for LIR switch lowering, algebraic simplification, constant folding,
// SSO folding, loop tail deduplication, SIMD iota, and vector compare CSE.
import tests::cli_harness as cli;

const SUITE_SRC: str = M"(
import std::simd as simd;

enum Kind { A, B, C, D }

enum Color {
    Red,
    Green,
    Blue,
    Yellow,
}

@noinline
fn sink(x: i32) i32 {
    return x.wrapping_mul(3).wrapping_add(1);
}

// O_SWITCH on (zext)?(O_SELECT(cond, C1, C2)) folds into O_BR, pruning unreachable arms.
@noinline
@export("sw_select_arms")
fn sw_select_arms(flag: bool, x: i32) i32 {
    let k = if flag { Kind::A } else { Kind::C };
    return switch k {
        Kind::A => sink(x.wrapping_add(1)),
        Kind::B => sink(x.wrapping_add(20)),
        Kind::C => sink(x.wrapping_add(300)),
        Kind::D => sink(x.wrapping_add(4000)),
    };
}

// Exhaustive enum affine switch with d_same_const matching sw.top folds out cmp+csel/cmov.
@noinline
@export("color_to_int")
fn color_to_int(c: Color) i32 {
    return switch c {
        Color::Red => 10,
        Color::Green => 20,
        Color::Blue => 30,
        Color::Yellow => 40,
    };
}

// Constant udiv/urem shares a single mulhu/umulh/mulq + shift.
@noinline
@export("udiv_rem_const")
fn udiv_rem_const(x: u64) (u64, u64) {
    return (x / 10, x % 10);
}

@noinline
@export("sdiv_rem_const")
fn sdiv_rem_const(x: i64) (i64, i64) {
    return (x / 10, x % 10);
}

// eq_u128 avoids icmp.ugt(eq, ne), cmp_u128/cmp_i128 fold through three-way compare.
@noinline
@export("eq_u128")
fn eq_u128(a: u128, b: u128) bool {
    return a == b;
}

@noinline
@export("cmp_u128")
fn cmp_u128(a: u128, b: u128) bool {
    return a < b;
}

@noinline
@export("cmp_i128")
fn cmp_i128(a: i128, b: i128) bool {
    return a < b;
}

@noinline
@export("three_way_cmp")
fn three_way_cmp(a: i32, b: i32) bool {
    let tw = (a >= b) as i32 - (a <= b) as i32;
    return tw < 0;
}

@noinline
@export("bool_cmp_ugt")
fn bool_cmp_ugt(a: u64, b: u64, c: u64, d: u64) bool {
    return ((a == b) as u8) > ((c != d) as u8);
}

// (zext.i64(clz.i32(x) + 32)) - 32 cancels across O_ZEXT using ubound.
@noinline
@export("clz_u32")
fn clz_u32(x: u32) usize {
    return x.leading_zeros();
}

@noinline
@export("zext_add_sub_cancel")
fn zext_add_sub_cancel(x: u32) u64 {
    let n = x & 0xFFFF;
    return ((n + 32) as u64).wrapping_sub(32);
}

// is_nan simplifies to canonical fcmp.uno.
@noinline
@export("is_nan_f64")
fn is_nan_f64(x: f64) bool {
    return x.is_nan();
}

@noinline
@export("is_nan_f32")
fn is_nan_f32(x: f32) bool {
    return x.is_nan();
}

// Short SSO builders fold known SSO length/tag across push_byte/push_str and fold out drops.
@noinline
@export("build_sso_and_drop")
fn build_sso_and_drop() usize {
    let mut s = String::new();
    s.push_byte(b'h');
    s.push_str("ello");
    return s.len();
}

@noinline
@export("sso_push_and_drop")
fn sso_push_and_drop(b: u8) usize {
    let mut s = String::new();
    s.push_byte(b);
    s.push_str("xy");
    return s.len();
}

@noinline
@export("sso_content_check")
fn sso_content_check(b: u8) bool {
    let mut s = String::new();
    s.push_byte(b);
    s.push_str("abc");
    return s.len() == 4 && s.as_str().byte_at(0) == b && s.as_str().byte_at(3) == b'c';
}

// dedup_tails merges identical tails inside loop bodies.
@noinline
@export("dedup_loop_tails")
fn dedup_loop_tails(n: usize, flag: bool) usize {
    let mut acc: usize = 0;
    let mut i: usize = 0;
    while i < n {
        if flag {
            acc = acc.wrapping_add(i * 3 + 7);
            i += 1;
        } else {
            acc = acc.wrapping_add(i * 3 + 7);
            i += 1;
        }
    }
    return acc;
}

// SIMD_IOTA constant-folds to O_WCONST for both int and float vectors.
@noinline
pub fn simd_iota_i32() simd::Simd<i32, 4> {
    return simd::iota::<i32, 4>();
}

@noinline
pub fn simd_iota_f32() simd::Simd<f32, 4> {
    return simd::iota::<f32, 4>();
}

// Mask<N> count() + any() / choose() share a single vector compare.
@noinline
pub fn mask_count_any(a: simd::Simd<i32, 4>, b: simd::Simd<i32, 4>) (usize, bool) {
    let m = a.equal(b);
    return (m.count(), m.any());
}

@noinline
pub fn mask_count_choose(a: simd::Simd<i32, 4>, b: simd::Simd<i32, 4>) (usize, simd::Simd<i32, 4>) {
    let m = a.equal(b);
    return (m.count(), m.choose(a, b));
}

// 16B/32B/64B uniform splat stores fold cleanly to O_SPLAT without a stack slot.
@noinline
pub fn splat_i32x8(x: i32) simd::Simd<i32, 8> {
    return simd::Simd::<i32, 8>::splat(x);
}

@noinline
pub fn splat_f32x8_zero() simd::Simd<f32, 8> {
    return simd::Simd::<f32, 8>::splat(0.0f32);
}

@noinline
fn dyn_i32(x: i32) i32 {
    return x;
}

@noinline
fn dyn_u64(x: u64) u64 {
    return x;
}

@noinline
fn dyn_u128(hi: u64, lo: u64) u128 {
    return (hi as u128) << 64 | lo;
}

@noinline
fn dyn_f64(x: f64) f64 {
    return x;
}

fn main() i32 {
    let x = dyn_i32(5);
    if sw_select_arms(true, x) != 19 || sw_select_arms(false, x) != 916 {
        return 1;
    }
    if color_to_int(Color::Red) != 10 || color_to_int(Color::Green) != 20 || color_to_int(Color::Blue) != 30 || color_to_int(
        Color::Yellow,
    ) != 40 {
        return 2;
    }
    let u = dyn_u64(123456789);
    let (uq, ur) = udiv_rem_const(u);
    if uq != 12345678 || ur != 9 {
        return 3;
    }
    let (sq, sr) = sdiv_rem_const(-(u as i64));
    if sq != -12345678 || sr != -9 {
        return 4;
    }
    let u1 = dyn_u128(10, 20);
    let u2 = dyn_u128(10, 20);
    let u3 = dyn_u128(10, 21);
    if !eq_u128(u1, u2) || eq_u128(u1, u3) || !cmp_u128(u1, u3) || cmp_u128(u3, u1) {
        return 5;
    }
    let s1 = dyn_i32(-1) as i128;
    let s2 = dyn_i32(0) as i128;
    if !cmp_i128(s1, s2) || cmp_i128(s2, s1) || !three_way_cmp(-5, 3) || three_way_cmp(3, 3) || !bool_cmp_ugt(
        u,
        u,
        u,
        u,
    ) || bool_cmp_ugt(u, u, u, u + 1) || bool_cmp_ugt(u, u + 1, u, u) {
        return 6;
    }
    if clz_u32(dyn_i32(0) as u32) != 32 || clz_u32(dyn_i32(16) as u32) != 27 || zext_add_sub_cancel(0x12345) != 0x2345 {
        return 7;
    }
    let zf = dyn_f64(0.0);
    let nf = zf / zf;
    if is_nan_f64(zf) || !is_nan_f64(nf) || is_nan_f32(0.0f32) || !is_nan_f32(nf as f32) {
        return 8;
    }
    if build_sso_and_drop() != 5 || sso_push_and_drop(b'A') != 3 || !sso_content_check(b'Z') {
        return 9;
    }
    if dedup_loop_tails(6, true) != dedup_loop_tails(6, false) || dedup_loop_tails(4, true) != 46 {
        return 10;
    }
    let ii = simd_iota_i32();
    let fi = simd_iota_f32();
    if ii.get(0) != 0 || ii.get(3) != 3 || fi.get(0) != 0.0f32 || fi.get(3) != 3.0f32 {
        return 11;
    }
    let va = simd::Simd::<i32, 4>::from_array([1, 2, 3, 4]);
    let vb = simd::Simd::<i32, 4>::from_array([1, 9, 3, 8]);
    let (mc, ma) = mask_count_any(va, vb);
    let (mc2, mv) = mask_count_choose(va, vb);
    if mc != 2 || !ma || mc2 != 2 || mv.get(0) != 1 || mv.get(1) != 9 || mv.get(2) != 3 || mv.get(3) != 8 {
        return 12;
    }
    let (zc, za) = mask_count_any(va, simd::Simd::<i32, 4>::splat(99));
    if zc != 0 || za {
        return 13;
    }
    let sp = splat_i32x8(x);
    let sz = splat_f32x8_zero();
    if sp.get(0) != 5 || sp.get(7) != 5 || sz.get(0) != 0.0f32 || sz.get(7) != 0.0f32 {
        return 14;
    }
    return 0;
}
)";

/// Extract the Optimized LIR body block starting at `fn @<name>` from `inspect` output.
fn fn_lir<'a>(out: str<'a>, name: str) str<'a> {
    let mut start = out.len();
    let mut i: usize = 0;
    while i < out.len() {
        let mut eol = i;
        while eol < out.len() && out.byte_at(eol) != b'\n' {
            eol += 1;
        }
        let line = out.slice(i, eol);
        if line.starts_with("fn @") && line.contains(name) && !line.contains("__fs") {
            start = i;
            break;
        }
        i = eol + 1;
    }
    assert(start < out.len(), name);
    let mut end = out.len();
    let mut j = start + 4;
    while j < out.len() {
        if out.byte_at(j - 1) == b'\n' {
            let tail = out.slice(j, out.len());
            if tail.starts_with("fn @") || tail.starts_with("===") {
                end = j;
                break;
            }
        }
        j += 1;
    }
    return out.slice(start, end);
}

/// Extract a function's disassembled body from `inspect --asm` output.
fn fn_asm<'a>(out: str<'a>, name: str) str<'a> {
    let asm_at = out.find("=== Assembly");
    let hay = if asm_at >= 0 {
        out.slice(asm_at as usize, out.len())
    } else {
        out
    };
    let mut start = hay.len();
    let mut i: usize = 0;
    while i < hay.len() {
        let mut eol = i;
        while eol < hay.len() && hay.byte_at(eol) != b'\n' {
            eol += 1;
        }
        let line = hay.slice(i, eol);
        if line.len() > name.len() && line.byte_at(line.len() - 1) == b':' && !line.ends_with(".msabi:") && !line.ends_with(
            ".cabi:",
        ) {
            if line.starts_with(name) && (line.byte_at(name.len()) == b':' || line.byte_at(name.len()) == b'.') {
                start = i;
                break;
            }
            let at = line.find(name);
            if at >= 2 && line.slice(at as usize - 2, at as usize) == "__" {
                let end_k = at as usize + name.len();
                if end_k < line.len() && (line.byte_at(end_k) == b':' || line.byte_at(end_k) == b'.') {
                    start = i;
                    break;
                }
            }
        }
        i = eol + 1;
    }
    assert(start < hay.len(), name);
    let mut end = hay.len();
    let mut j = start;
    while j < hay.len() && hay.byte_at(j) != b'\n' {
        j += 1;
    }
    j += 1;
    while j < hay.len() {
        if hay.byte_at(j - 1) == b'\n' && hay.byte_at(j) != b' ' {
            end = j;
            break;
        }
        j += 1;
    }
    return hay.slice(start, end);
}

fn count_substr(hay: str, needle: str) usize {
    let mut n: usize = 0;
    let mut pos: usize = 0;
    while pos + needle.len() <= hay.len() {
        let found = hay.slice(pos, hay.len()).find(needle);
        if found < 0 {
            break;
        }
        n += 1;
        pos += found as usize + needle.len();
    }
    return n;
}

fn check_common_lir(out: str) {
    // switch on select folds to br, pruning B (+20) and D (+4000).
    let sws = fn_lir(out, "sw_select_arms");
    assert(!sws.contains("switch "), sws);
    assert(sws.contains("br "), sws);
    assert(!sws.contains("iconst.i32 20"), sws);
    assert(!sws.contains("iconst.i32 4000"), sws);

    // affine enum switch folds without compare/select guard.
    let cti = fn_lir(out, "color_to_int");
    assert(!cti.contains("icmp."), cti);
    assert(!cti.contains("select."), cti);
    assert(cti.contains("mul.i32"), cti);

    // udiv_rem_const computes mulhu at most once.
    let udr = fn_lir(out, "udiv_rem_const");
    assert_eq(count_substr(udr, "mulhu.i64"), 1);

    // eq_u128 uses direct xor+or+icmp.eq (no icmp.ugt), bool_cmp_ugt folds icmp.ugt(eq, ne) to and.i8,
    // and three_way_cmp folds directly to icmp.slt.
    let equ = fn_lir(out, "eq_u128");
    assert(!equ.contains("icmp.ugt"), equ);
    assert(equ.contains("xor.i64") && equ.contains("or.i64") && equ.contains("icmp.eq"), equ);
    let bcu = fn_lir(out, "bool_cmp_ugt");
    assert(!bcu.contains("icmp.ugt"), bcu);
    assert(bcu.contains("and.i8"), bcu);
    let twc = fn_lir(out, "three_way_cmp");
    assert(twc.contains("icmp.slt"), twc);
    assert(!twc.contains("select."), twc);

    // clz_u32 and zext_add_sub_cancel cancel add/sub across O_ZEXT.
    let clz = fn_lir(out, "clz_u32");
    assert(clz.contains("clz.i32"), clz);
    assert(!clz.contains("add.i32"), clz);
    assert(!clz.contains("sub.i64"), clz);
    let zas = fn_lir(out, "zext_add_sub_cancel");
    assert(!zas.contains("sub.i64"), zas);
    assert(!zas.contains("add.i32"), zas);

    // is_nan_f64 / is_nan_f32 canonicalize to fcmp.uno.
    let nan64 = fn_lir(out, "is_nan_f64");
    assert(nan64.contains("fcmp.uno"), nan64);
    assert(!nan64.contains("fcmp.une"), nan64);

    // SSO builders fold length & drop away cleanly.
    let bsd = fn_lir(out, "build_sso_and_drop");
    assert(bsd.contains("iconst.i64 5"), bsd);
    assert(!bsd.contains("call "), bsd);
    let spd = fn_lir(out, "sso_push_and_drop");
    assert(spd.contains("iconst.i64 3"), spd);
    assert(!spd.contains("call "), spd);

    // dedup_tails merges identical branches inside the loop body (flag v1 is unused).
    let dlt = fn_lir(out, "dedup_loop_tails");
    assert(!dlt.contains("br v1,"), dlt);
    assert_eq(count_substr(dlt, "panic \"attempt to multiply with overflow\""), 1);

    // SIMD_IOTA folds to O_WCONST for int and float vectors.
    let ii = fn_lir(out, "simd_iota_i32");
    assert(ii.contains("wconst.v4i32"), ii);
    assert(!ii.contains("vop.iota"), ii);
    let fi = fn_lir(out, "simd_iota_f32");
    assert(fi.contains("wconst.v4f32"), fi);
    assert(!fi.contains("vop.iota"), fi);

    // mask_count_any emits a single vector comparison.
    let mca = fn_lir(out, "mask_count_any");
    assert_eq(count_substr(mca, "vcmp.eq"), 1);

    // splat_i32x8 folds directly to O_SPLAT without a stack slot.
    let sp8 = fn_lir(out, "splat_i32x8");
    assert(sp8.contains("splat.v8i32"), sp8);
    assert(!sp8.contains("slot "), sp8);
    assert(!sp8.contains("store "), sp8);
    let spz = fn_lir(out, "splat_f32x8_zero");
    assert(spz.contains("wconst.v8f32") || spz.contains("splat.v8f32"), spz);
    assert(!spz.contains("slot "), spz);
}

fn check_arm64_asm(out: str) {
    let cti = fn_asm(out, "color_to_int");
    assert(!cti.contains("cmp "), cti);
    assert(!cti.contains("csel "), cti);

    let udr = fn_asm(out, "udiv_rem_const");
    assert_eq(count_substr(udr, "umulh "), 1);

    let equ = fn_asm(out, "eq_u128");
    assert_eq(count_substr(equ, "cset "), 1);
    let bcu = fn_asm(out, "bool_cmp_ugt");
    assert(bcu.contains("ccmp "), bcu);
    assert_eq(count_substr(bcu, "cset "), 1);
}

fn check_x64_asm(out: str) {
    let cti = fn_asm(out, "color_to_int");
    assert(!cti.contains("cmp"), cti);
    assert(!cti.contains("cmov"), cti);

    let udr = fn_asm(out, "udiv_rem_const");
    assert_eq(count_substr(udr, "  mulq ") + count_substr(udr, "  mulxq "), 1);
    assert_eq(count_substr(udr, "  imulq "), 1);

    let equ = fn_asm(out, "eq_u128");
    assert(!equ.contains("seta "), equ);
    let bcu = fn_asm(out, "bool_cmp_ugt");
    assert(!bcu.contains("seta "), bcu);

    let nan64 = fn_asm(out, "is_nan_f64");
    assert(nan64.contains("setp "), nan64);
    assert(!nan64.contains("setne "), nan64);

    let fi = fn_asm(out, "simd_iota_f32");
    assert(!fi.contains("cvtdq2ps"), fi);
}

@test
fn lir_opt_runtime_o3() {
    let p = cli::proj_new();
    p.mkfile("main.spc", SUITE_SRC);
    let b = p.native_build("--profile=release", "main.spc");
    assert(b.ok(), b.text());
    let rc = p.run_bin();
    assert_eq(rc, 0);
}

@test
fn lir_opt_inspect_targets() {
    let p = cli::proj_new();
    p.mkfile("main.spc", SUITE_SRC);

    let r_mac = cli::superc_in(p.dir(), "inspect -O3 --opt-lir --asm --target=macos --arch=aarch64 main.spc");
    assert(r_mac.ok(), r_mac.text());
    check_common_lir(r_mac.text());
    check_arm64_asm(r_mac.text());

    let r_x64 = cli::superc_in(p.dir(), "inspect -O3 --opt-lir --asm --target=linux --arch=x86_64 main.spc");
    assert(r_x64.ok(), r_x64.text());
    check_common_lir(r_x64.text());
    check_x64_asm(r_x64.text());
}
