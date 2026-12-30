// Tests for x86-64 emission, post-RA peepholes, layout, and relaxation.
import tests::cli_harness as cli;

const SUITE_SRC: str = M"(// b8_clean across cmov + multi-pred join block, b16_clean across join,
// and MI_JTBL direct indexing (4B wide table + 16..256 compact byte table + u64 bounds check).
@noinline
@export("x3_b8_cmov_join")
fn x3_b8_cmov_join(c: bool, x: u64, y: u64) u64 {
    let mut b: bool = false;
    if c {
        b = if x < y { x > 3 } else { y > 5 };
    } else {
        b = x == y;
    }
    return b as u64;
}

@noinline
@export("x3_b16_join")
fn x3_b16_join(c: bool, p: &u16, q: &u16) u32 {
    let v: u16 = if c { *p } else { *q };
    return v as u32;
}

@noinline
@export("x3_jtbl_wide_z32")
fn x3_jtbl_wide_z32(tag_in: u32, a: i32, b: i32) i32 {
    let tag = tag_in & 15;
    return switch tag {
        0 => a.wrapping_add(b).wrapping_mul(3).wrapping_add(1),
        1 => a.wrapping_sub(b).wrapping_mul(5).wrapping_add(2),
        2 => (a ^ b).wrapping_mul(7).wrapping_add(3),
        3 => (a | b).wrapping_mul(11).wrapping_add(4),
        4 => (a & b).wrapping_mul(13).wrapping_add(5),
        5 => a.wrapping_mul(17).wrapping_sub(b).wrapping_add(6),
        6 => b.wrapping_mul(19).wrapping_sub(a).wrapping_add(7),
        7 => a.wrapping_add(b).wrapping_mul(23).wrapping_sub(8),
        8 => a.wrapping_sub(b).wrapping_mul(29).wrapping_sub(9),
        _ => -1,
    };
}

@noinline
@export("x3_jtbl_wide_u64")
fn x3_jtbl_wide_u64(tag: u64, a: i32, b: i32) i32 {
    return switch tag {
        0 => a.wrapping_add(b).wrapping_mul(3).wrapping_add(1),
        1 => a.wrapping_sub(b).wrapping_mul(5).wrapping_add(2),
        2 => (a ^ b).wrapping_mul(7).wrapping_add(3),
        3 => (a | b).wrapping_mul(11).wrapping_add(4),
        4 => (a & b).wrapping_mul(13).wrapping_add(5),
        5 => a.wrapping_mul(17).wrapping_sub(b).wrapping_add(6),
        6 => b.wrapping_mul(19).wrapping_sub(a).wrapping_add(7),
        7 => a.wrapping_add(b).wrapping_mul(23).wrapping_sub(8),
        8 => a.wrapping_sub(b).wrapping_mul(29).wrapping_sub(9),
        _ => -1,
    };
}

@noinline
@export("x3_jtbl_span20_z32")
fn x3_jtbl_span20_z32(a: u64, b: u64, c: u64, d: u64, e: u64, tag_in: u32) i32 {
    let tag = tag_in & 31;
    let x = a.wrapping_add(b).wrapping_add(c).wrapping_add(d).wrapping_add(e) as i32;
    return switch tag {
        0 => x.wrapping_add(1),
        1 => x.wrapping_mul(3),
        2 => x.wrapping_sub(7),
        3 => x ^ 0x11,
        4 => x.wrapping_add(19),
        5 => x.wrapping_mul(5),
        6 => x.wrapping_sub(23),
        7 => x ^ 0x29,
        8 => x.wrapping_add(31),
        9 => x.wrapping_mul(7),
        10 => x.wrapping_sub(37),
        11 => x ^ 0x41,
        12 => x.wrapping_add(43),
        13 => x.wrapping_mul(9),
        14 => x.wrapping_sub(47),
        15 => x ^ 0x53,
        16 => x.wrapping_add(59),
        17 => x.wrapping_mul(11),
        18 => x.wrapping_sub(61),
        _ => -1,
    };
}

@noinline
@export("x3_jtbl_span20_param")
fn x3_jtbl_span20_param(tag: u32, x: i32) i32 {
    return switch tag {
        0 => x.wrapping_add(1),
        1 => x.wrapping_mul(3),
        2 => x.wrapping_sub(7),
        3 => x ^ 0x11,
        4 => x.wrapping_add(19),
        5 => x.wrapping_mul(5),
        6 => x.wrapping_sub(23),
        7 => x ^ 0x29,
        8 => x.wrapping_add(31),
        9 => x.wrapping_mul(7),
        10 => x.wrapping_sub(37),
        11 => x ^ 0x41,
        12 => x.wrapping_add(43),
        13 => x.wrapping_mul(9),
        14 => x.wrapping_sub(47),
        15 => x ^ 0x53,
        16 => x.wrapping_add(59),
        17 => x.wrapping_mul(11),
        18 => x.wrapping_sub(61),
        _ => -1,
    };
}

// BIT_CLZ_NZ (`lzcnt` on v3 vs `bsr+xor` on v1) + BMI2 `mulx` (while preserving overflow flags)
@noinline
@export("x9_clz_nz")
fn x9_clz_nz(x: u64) u32 {
    if x == 0 {
        return 64;
    }
    return x.leading_zeros() as u32;
}

@noinline
@export("x9_mulhu_div10")
fn x9_mulhu_div10(x: u64) u64 {
    return x / 10;
}

@noinline
@export("x9_mulo_checked")
fn x9_mulo_checked(a: u64, b: u64, out: &mut u64) bool {
    let ov = a.checked_mul(b);
    return switch ov {
        Some(v) => {
            *out = v;
            true
        },
        None => {
            *out = 0;
            false
        },
    };
}

// fold MI_LOAD -> callq *mem / jmpq *mem, plus Win64 SEH REX.W jmp r64 rules
struct VTable {
    f1: fn(u64) u64,
    f2: fn(u64, u64) u64,
}

@noinline
@export("vt_inc")
fn vt_inc(x: u64) u64 {
    return x.wrapping_add(13);
}

@noinline
@export("vt_mix")
fn vt_mix(x: u64, y: u64) u64 {
    return x.wrapping_mul(7).wrapping_add(y ^ 0x33);
}

@noinline
@export("x19_call_mem2")
fn x19_call_mem2(x: u64, y: u64, vt: &VTable) u64 {
    let a = (vt.f2)(x, y);
    return a.wrapping_add(7);
}

@noinline
@export("x19_tail_mem")
fn x19_tail_mem(x: u64, y: u64, vt: &VTable) u64 {
    return (vt.f2)(x, y);
}

@noinline
@export("x19_win_tail_framed")
fn x19_win_tail_framed(x: u64, vt: &VTable) u64 {
    let h = x9_clz_nz(x) as u64;
    return (vt.f1)(h);
}

@noinline
@export("x19_win_tail_frameless")
fn x19_win_tail_frameless(x: u64, fp: fn(u64) u64) u64 {
    return fp(x);
}

// epilogue inlining cuts 4 dead bytes instead of padding 0xCC int3
@noinline
@export("x22_side_callee")
fn x22_side_callee(x: i32) i32 {
    return x.wrapping_add(11);
}

@noinline
@export("x22_cut_epi")
fn x22_cut_epi(a: i32, b: i32, out: &mut i32) i32 {
    if a == 1 {
        *out = 100;
        return 1;
    }
    let v = x22_side_callee(b);
    if v == 0 {
        *out = 200;
        return 2;
    }
    *out = v;
    return v.wrapping_add(a);
}

@noinline
@export("x22_no_shrink_ret")
fn x22_no_shrink_ret(a: i32, b: i32, out: &mut i32) i32 {
    let v = a.wrapping_mul(3);
    if v < 0 {
        *out = 1;
        return 1;
    }
    *out = v;
    if b == 0 {
        return 2;
    }
    return v.wrapping_add(b);
}

// preserve dec/sub ZF over leaq -1 + test, and keep entry edge-copy blocks
// out of the fallthrough slot immediately before 16B-aligned inner loop headers.
@noinline
@export("x24_sub_zf_noclose")
fn x24_sub_zf_noclose(mut n: u64, p: &mut u64) u64 {
    let mut s = *p;
    while n > 0 {
        n -= 1;
        *p = s;
        s = s.wrapping_mul(3).wrapping_add(n);
    }
    return s;
}

@noinline
@export("x24_edge_loop")
fn x24_edge_loop(flag: bool, a: u64, b: u64, n: u64, sink: &mut u64) u64 {
    let mut acc: u64 = 0;
    let mut step: u64 = 0;
    if flag {
        *sink = a ^ 11;
        acc = a.wrapping_add(1);
        step = 3;
    } else {
        *sink = b ^ 29;
        acc = b.wrapping_add(2);
        step = 7;
    }
    let mut i: u64 = 0;
    while i < n {
        acc = acc.wrapping_add(step).wrapping_mul(5);
        step ^= i;
        i += 1;
    }
    return acc;
}

//-emit: clean fallthrough branches (no jump over next block)
@noinline
@export("x36_if_else_branch")
fn x36_if_else_branch(x: u32, out: &mut u32) i32 {
    if x < 10 {
        *out = 1;
        return 10;
    } else if x < 200 {
        *out = 2;
        return 20;
    } else {
        *out = 3;
        return 30;
    }
}

@noinline
@export("x36_sparse_switch")
fn x36_sparse_switch(x: u32) i32 {
    return switch x {
        10 => 100,
        200 => 201,
        3000 => 3002,
        40000 => 40003,
        _ => -1,
    };
}

// leal -1 + cmpl $1 -> cmpl $2; dup zero; shrdq $k
@noinline
@export("x50_lea_sub_cmp_dead")
fn x50_lea_sub_cmp_dead(a: u32) u32 {
    if a.wrapping_sub(1) == 1 {
        return 42;
    }
    return 99;
}

@noinline
@export("x50_dup_zero_ret")
fn x50_dup_zero_ret(cond: bool, x: u64, p: &mut u64) u64 {
    let r: u64 = 0;
    if cond {
        *p = x;
        return r;
    }
    return 0;
}

@noinline
@export("x50_shrd64_13")
fn x50_shrd64_13(lo: u64, hi: u64) u64 {
    return (lo >> 13) | (hi << 51);
}

@noinline
@export("x50_shrd64_1")
fn x50_shrd64_1(lo: u64, hi: u64) u64 {
    return (lo >> 1) | (hi << 63);
}

@noinline
@export("x50_shrd64_63")
fn x50_shrd64_63(lo: u64, hi: u64) u64 {
    return (lo >> 63) | (hi << 1);
}

fn main() i32 {
    // runtime checks
    if x3_b8_cmov_join(false, 9, 9) != 1 || x3_b8_cmov_join(false, 9, 8) != 0 {
        return 1;
    }
    if x3_b8_cmov_join(true, 4, 10) != 1 || x3_b8_cmov_join(true, 2, 10) != 0 {
        return 2;
    }
    if x3_b8_cmov_join(true, 10, 6) != 1 || x3_b8_cmov_join(true, 10, 4) != 0 {
        return 3;
    }
    let u16_a: u16 = 0xCAFE;
    let u16_b: u16 = 0x1234;
    if x3_b16_join(true, &u16_a, &u16_b) != 0xCAFE || x3_b16_join(false, &u16_a, &u16_b) != 0x1234 {
        return 4;
    }
    if x3_jtbl_wide_z32(0x100, 10, 3) != 40 || x3_jtbl_wide_z32(0x105, 2, 5) != 35 || x3_jtbl_wide_z32(0x10F, 1, 1) != -1 {
        return 5;
    }
    if x3_jtbl_wide_u64(0, 10, 3) != 40 || x3_jtbl_wide_u64(8, 20, 4) != 455 || x3_jtbl_wide_u64(9, 1, 1) != -1 {
        return 6;
    }
    if x3_jtbl_span20_z32(1, 2, 3, 4, 5, 0x20 | 17) != 165 || x3_jtbl_span20_z32(1, 2, 3, 4, 5, 0x20 | 25) != -1 {
        return 7;
    }
    if x3_jtbl_span20_param(10, 100) != 63 || x3_jtbl_span20_param(99, 100) != -1 {
        return 8;
    }

    // runtime checks
    if x9_clz_nz(0) != 64 || x9_clz_nz(1) != 63 || x9_clz_nz(0x8000_0000_0000_0000u64) != 0 || x9_clz_nz(0x000F_0000_0000u64) != 28 {
        return 9;
    }
    if x9_mulhu_div10(0) != 0 || x9_mulhu_div10(123_456_789_012_345u64) != 12_345_678_901_234u64 || x9_mulhu_div10(0xFFFF_FFFF_FFFF_FFFFu64) != 1_844_674_407_370_955_161u64 {
        return 10;
    }
    let mut mul_out: u64 = 123;
    if !x9_mulo_checked(1_000_000_000u64, 2_000_000_000u64, &mut mul_out) || mul_out != 2_000_000_000_000_000_000u64 {
        return 11;
    }
    if x9_mulo_checked(0x1_0000_0000u64, 0x1_0000_0000u64, &mut mul_out) || mul_out != 0 {
        return 12;
    }

    // runtime checks
    let vt = VTable { f1: vt_inc, f2: vt_mix };
    if x19_call_mem2(5, 9, &vt) != ((5 * 7 + (9 ^ 0x33)) + 7) {
        return 13;
    }
    if x19_tail_mem(5, 9, &vt) != (5 * 7 + (9 ^ 0x33)) {
        return 14;
    }
    if x19_win_tail_framed(0x0100_0000_0000_0000u64, &vt) != 20 {
        return 15;
    }
    if x19_win_tail_frameless(30, vt_inc) != 43 {
        return 16;
    }

    // runtime checks
    let mut out22: i32 = 0;
    if x22_cut_epi(1, 5, &mut out22) != 1 || out22 != 100 {
        return 17;
    }
    if x22_cut_epi(2, -11, &mut out22) != 2 || out22 != 200 {
        return 18;
    }
    if x22_cut_epi(4, 9, &mut out22) != 24 || out22 != 20 {
        return 19;
    }
    if x22_no_shrink_ret(-2, 5, &mut out22) != 1 || out22 != 1 {
        return 20;
    }
    if x22_no_shrink_ret(4, 0, &mut out22) != 2 || out22 != 12 {
        return 21;
    }
    if x22_no_shrink_ret(4, 7, &mut out22) != 19 || out22 != 12 {
        return 22;
    }

    // runtime checks
    let mut p24: u64 = 5;
    let r24 = x24_sub_zf_noclose(4, &mut p24);
    // step0: p=5, n=3, s=18; step1: p=18, n=2, s=56; step2: p=56, n=1, s=169; step3: p=169, n=0, s=507
    if r24 != 507 || p24 != 169 {
        return 23;
    }
    let mut sink24: u64 = 0;
    if x24_edge_loop(true, 10, 20, 3, &mut sink24) != 1835 || sink24 != 1 {
        return 24;
    }
    if x24_edge_loop(false, 10, 20, 2, &mut sink24) != 760 || sink24 != 9 {
        return 25;
    }

    // runtime checks
    let mut out36: u32 = 0;
    if x36_if_else_branch(5, &mut out36) != 10 || out36 != 1 {
        return 26;
    }
    if x36_if_else_branch(100, &mut out36) != 20 || out36 != 2 {
        return 27;
    }
    if x36_if_else_branch(999, &mut out36) != 30 || out36 != 3 {
        return 28;
    }
    if x36_sparse_switch(10) != 100 || x36_sparse_switch(200) != 201 || x36_sparse_switch(3000) != 3002 || x36_sparse_switch(40000) != 40003 || x36_sparse_switch(42) != -1 {
        return 29;
    }

    // runtime checks
    if x50_lea_sub_cmp_dead(2) != 42 || x50_lea_sub_cmp_dead(0) != 99 || x50_lea_sub_cmp_dead(3) != 99 {
        return 30;
    }
    let mut p50: u64 = 77;
    if x50_dup_zero_ret(true, 123, &mut p50) != 0 || p50 != 123 {
        return 31;
    }
    if x50_dup_zero_ret(false, 456, &mut p50) != 0 || p50 != 123 {
        return 32;
    }
    let lo: u64 = 0x1122_3344_5566_7788u64;
    let hi: u64 = 0x99AA_BBCC_DDEE_FF01u64;
    if x50_shrd64_13(lo, hi) != ((lo >> 13) | (hi << 51)) {
        return 33;
    }
    if x50_shrd64_1(lo, hi) != ((lo >> 1) | (hi << 63)) {
        return 34;
    }
    if x50_shrd64_63(lo, hi) != ((lo >> 63) | (hi << 1)) {
        return 35;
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

fn check_common_invariants(out: str, is_linux: bool) {
    // b8_clean / b16_clean propagated through cmov and join blocks (no redundant movzbl).
    let x3_b8 = fn_asm_exact(out, "x3_b8_cmov_join");
    assert(!x3_b8.contains("movzbl"), x3_b8);
    let x3_b16 = fn_asm_exact(out, "x3_b16_join");
    assert(!x3_b16.contains("movzwl %"), x3_b16);

    // MI_JTBL omits `movl %src, %r10d` when index already has z32 or 64-bit bounds check.
    let jw_z32 = fn_asm_exact(out, "x3_jtbl_wide_z32");
    assert(!jw_z32.contains(", %r10d"), jw_z32);
    assert(jw_z32.contains("(%r11,%rdi,4)") || jw_z32.contains("(%r11,%rcx,4)"), jw_z32);
    let jw_u64 = fn_asm_exact(out, "x3_jtbl_wide_u64");
    assert(!jw_u64.contains(", %r10d"), jw_u64);
    assert(jw_u64.contains("(%r11,%rdi,4)") || jw_u64.contains("(%r11,%rcx,4)"), jw_u64);
    let js_z32 = fn_asm_exact(out, "x3_jtbl_span20_z32");
    if is_linux {
        assert_eq(count_substr(js_z32, ", %r10d\n"), 1);
        assert(js_z32.contains("movzbl (%r11,%r9,1), %r10d"), js_z32);
    } else {
        assert(js_z32.contains("movzbl (%r11,%r10,1), %r10d") && !js_z32.contains("movl %r10d, %r10d"), js_z32);
    }
    let js_par = fn_asm_exact(out, "x3_jtbl_span20_param");
    assert_eq(count_substr(js_par, ", %r10d\n"), 2);
    assert(js_par.contains("movzbl (%r11,%r10,1), %r10d"), js_par);

    // fold MI_LOAD -> callq *mem (and jmpq *mem on SysV Linux).
    let cmem = fn_asm_exact(out, "x19_call_mem2");
    assert(cmem.contains("callq *8(%"), cmem);
    if is_linux {
        let tmem = fn_asm_exact(out, "x19_tail_mem");
        assert(tmem.contains("jmpq *8(%"), tmem);
        assert(!tmem.contains("%r11"), tmem);
    }

    // epilogue inlining records dead cut instead of padding int3 (`0xCC`).
    let cut1 = fn_asm_exact(out, "x22_cut_epi");
    assert(!cut1.contains("int3"), cut1);
    let cut2 = fn_asm_exact(out, "x22_no_shrink_ret");
    assert(!cut2.contains("int3"), cut2);

    // preserve dec/sub ZF and drop redundant testq when loop latch consumes ZF directly.
    let subzf = fn_asm_exact(out, "x24_sub_zf_noclose");
    assert(subzf.contains("decq %"), subzf);
    assert(!subzf.contains("leaq -1("), subzf);

    //-emit: no redundant fallthrough jumps in if-else ladder.
    let ie = fn_asm_exact(out, "x36_if_else_branch");
    assert(!ie.contains("\n  jmp "), ie);

    // leal -1 + cmpl $1 -> cmpl $2; shrdq $k.
    let lsc = fn_asm_exact(out, "x50_lea_sub_cmp_dead");
    assert(lsc.contains("cmpl $2, %"), lsc);
    assert(!lsc.contains("leal -1("), lsc);
    let s13 = fn_asm_exact(out, "x50_shrd64_13");
    assert(s13.contains("shrdq $13, %"), s13);
    let s1 = fn_asm_exact(out, "x50_shrd64_1");
    assert(s1.contains("shrdq $1, %"), s1);
    let s63 = fn_asm_exact(out, "x50_shrd64_63");
    assert(s63.contains("shrdq $63, %"), s63);
}

fn check_v1_invariants(out: str) {
    check_common_invariants(out, true);
    let clz = fn_asm_exact(out, "x9_clz_nz");
    assert(!clz.contains("lzcnt"), clz);
    let div10 = fn_asm_exact(out, "x9_mulhu_div10");
    assert(div10.contains("mulq %") && !div10.contains("mulxq"), div10);
}

fn check_v3_invariants(out: str, is_linux: bool) {
    check_common_invariants(out, is_linux);
    // BIT_CLZ_NZ emits lzcntq and BMI2 DIV_UMUL emits mulxq; checked mulo keeps overflow flags via mulq.
    let clz = fn_asm_exact(out, "x9_clz_nz");
    assert(clz.contains("lzcntq %"), clz);
    assert(!clz.contains("bsrq"), clz);
    let div10 = fn_asm_exact(out, "x9_mulhu_div10");
    assert(div10.contains("mulxq %"), div10);
    let mulo = fn_asm_exact(out, "x9_mulo_checked");
    assert(mulo.contains("mulq %") && mulo.contains("jo "), mulo);
    assert(!mulo.contains("mulxq"), mulo);

    // Win64 SEH REX.W (`rex64 jmpq *`) emitted ONLY for framed unwind epilogue tailcalls.
    if !is_linux {
        let tf = fn_asm_exact(out, "x19_win_tail_framed");
        assert(tf.contains("rex64 jmpq *%r11"), tf);
        let tfl = fn_asm_exact(out, "x19_win_tail_frameless");
        assert(tfl.contains("jmpq *%r11") && !tfl.contains("rex64"), tfl);
    }
}

@test
fn x64_emit_runtime_o3() {
    let p = cli::proj_new();
    p.mkfile("main.spc", SUITE_SRC);
    let b = p.native_build("--profile=release", "main.spc");
    assert(b.ok(), b.text());
    let rc = p.run_bin();
    assert_eq(rc, 0);
}

@test
fn x64_emit_inspect_targets() {
    let p = cli::proj_new();
    p.mkfile("main.spc", SUITE_SRC);

    let r_v1 = cli::superc_in(p.dir(), "inspect -O3 --asm --target=linux --arch=x86_64 main.spc");
    assert(r_v1.ok(), r_v1.text());
    check_v1_invariants(r_v1.text());

    let r_v3 = cli::superc_in(p.dir(), "inspect -O3 --asm --target=linux --arch=x86_64 --target-cpu=x86-64-v3 main.spc");
    assert(r_v3.ok(), r_v3.text());
    check_v3_invariants(r_v3.text(), true);

    let r_win = cli::superc_in(
        p.dir(),
        "inspect -O3 --asm --target=windows --arch=x86_64 --target-cpu=x86-64-v3 main.spc",
    );
    assert(r_win.ok(), r_win.text());
    check_v3_invariants(r_win.text(), false);
}
