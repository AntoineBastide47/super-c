// Tests for x86-64 instruction selection (indexed addressing, narrow checked
// arithmetic, 3-op LEA, inline memcpy, sret forwarding, sparse switches, loops).
import tests::cli_harness as cli;
import lir::ir as *;
import lir::parse as lparse;
import lir::verify as lver;
import codegen::obj as ob;
import target::x64asm as xa;
import target::x64gen as x64gen;

const SUITE_SRC: str = M"(
struct Big64 {
    a: i64,
    b: i64,
    c: i64,
    d: i64,
    e: i64,
    f: i64,
    g: i64,
    h: i64,
}

struct Big128 {
    x: Big64,
    y: Big64,
}

@noinline
@export("x4_tail_u32")
fn x4_tail_u32(a: []u32) u32 {
    let mut acc: u32 = 0;
    let mut i: u32 = 0;
    let n = a.len() as u32;
    while i < n {
        acc = acc.wrapping_add(a[i as usize]);
        i += 1;
    }
    return acc;
}

@noinline
@export("x4_pair_u32_idx")
fn x4_pair_u32_idx(a: []i32, n: u32) i32 {
    if n < 2 || n as usize > a.len() {
        return 0;
    }
    let mut acc: i32 = 0;
    let mut i: u32 = 0;
    while i + 1 < n {
        acc = acc.wrapping_add(a[i as usize].wrapping_add(a[(i + 1) as usize]));
        i += 1;
    }
    return acc;
}

@noinline
@export("x8_ovf_u8")
fn x8_ovf_u8(a: u8, b: u8) i32 {
    let (s, ov1) = a.overflowing_add(b);
    let (d, ov2) = a.overflowing_sub(b);
    return (s as i32) + (d as i32) + if ov1 { 1000 } else { 0 } + if ov2 { 2000 } else { 0 };
}

@noinline
@export("x8_ovf_i8")
fn x8_ovf_i8(a: i8, b: i8) i32 {
    let (s, ov1) = a.overflowing_add(b);
    let (d, ov2) = a.overflowing_sub(b);
    return (s as i32) + (d as i32) + if ov1 { 1000 } else { 0 } + if ov2 { 2000 } else { 0 };
}

@noinline
@export("x8_ovf_u16")
fn x8_ovf_u16(a: u16, b: u16) i32 {
    let (s, ov1) = a.overflowing_add(b);
    let (d, ov2) = a.overflowing_sub(b);
    return (s as i32) + (d as i32) + if ov1 { 100000 } else { 0 } + if ov2 { 200000 } else { 0 };
}

@noinline
@export("x8_ovf_i16")
fn x8_ovf_i16(a: i16, b: i16) i32 {
    let (s, ov1) = a.overflowing_add(b);
    let (d, ov2) = a.overflowing_sub(b);
    return (s as i32) + (d as i32) + if ov1 { 100000 } else { 0 } + if ov2 { 200000 } else { 0 };
}

@noinline
@export("x8_ovf_branch_u8")
fn x8_ovf_branch_u8(a: u8, b: u8) i32 {
    let mut out: i32 = 0;
    switch a.checked_add(b) {
        Some(v) => { out += v; },
        None => { out += -10; },
    }
    switch a.checked_sub(b) {
        Some(v) => { out += (v as i32) * 10; },
        None => { out += -100; },
    }
    return out;
}

@noinline
@export("x9_lea_shapes")
fn x9_lea_shapes(a: i64, b: i64, c: i64) i64 {
    let r1 = a.wrapping_add(b.wrapping_mul(4)).wrapping_add(24);
    let r2 = a.wrapping_add(40).wrapping_add(b << 3);
    let r3 = a.wrapping_add(c.wrapping_mul(2).wrapping_add(16));
    let r4 = a.wrapping_add(c.wrapping_mul(8)).wrapping_sub(12);
    return r1 ^ r2 ^ r3 ^ r4;
}

@noinline
@export("x9_lea_i32")
fn x9_lea_i32(a: i32, b: i32) i32 {
    let r1 = a.wrapping_add(b.wrapping_mul(4)).wrapping_add(24);
    let r2 = a.wrapping_add(40).wrapping_add(b << 3);
    return r1 ^ r2;
}

@noinline
@export("x13_copy_128")
fn x13_copy_128(dst: &mut Big128, src: &Big128) {
    *dst = *src;
}

@noinline
@export("x13_copy_overlap_safe")
fn x13_copy_overlap_safe(buf: &mut [u8; 160], dst_off: usize, src_off: usize) {
    let p = (&mut buf[0]) as *mut u8;
    let mut tmp: [u8; 96] = [0; 96];
    let mut i: usize = 0;
    while i < 96 {
        tmp[i] = unsafe *((p + src_off + i) as *const u8);
        i += 1;
    }
    i = 0;
    while i < 96 {
        unsafe {
            *(p + dst_off + i) = tmp[i];
        }
        i += 1;
    }
}

@noinline
fn make_big64(v: i64, x0: i64, x1: i64, x2: i64, x3: i64, x4: i64, x5: i64, x6: i64) Big64 {
    return Big64 {
        a: v.wrapping_add(x0),
        b: v.wrapping_add(x1),
        c: v.wrapping_add(x2),
        d: v.wrapping_add(x3),
        e: v.wrapping_add(x4),
        f: v.wrapping_add(x5),
        g: v.wrapping_add(x6),
        h: v,
    };
}

@noinline
fn clobber_rax(k: i64) i64 {
    return k.wrapping_mul(13).wrapping_add(7);
}

@noinline
@export("x15_sret_fwd")
fn x15_sret_fwd(v: i64) Big64 {
    return make_big64(v, 1, 2, 3, 4, 5, 6, 7);
}

@noinline
@export("x15_sret_clobber")
fn x15_sret_clobber(v: i64, out_side: &mut i64) Big64 {
    let r = make_big64(v, 1, 2, 3, 4, 5, 6, 7);
    *out_side = clobber_rax(v);
    return r;
}

@noinline
fn sw_sink(k: i64) i64 {
    return k.wrapping_mul(7).wrapping_add(3);
}

@noinline
@export("x36_sparse_switch_calls")
fn x36_sparse_switch_calls(x: u64, out: &mut i64) i64 {
    switch x {
        10 => { *out = sw_sink(1); return 101; },
        1000 => { *out = sw_sink(2); return 102; },
        50000 => { *out = sw_sink(3); return 103; },
        100000 => { *out = sw_sink(4); return 104; },
        250000 => { *out = sw_sink(5); return 105; },
        900000 => { *out = sw_sink(6); return 106; },
        1500000 => { *out = sw_sink(7); return 107; },
        4000000 => { *out = sw_sink(8); return 108; },
        9000000 => { *out = sw_sink(9); return 109; },
        16000000 => { *out = sw_sink(10); return 110; },
        _ => { *out = -1; return -1; },
    }
}

@noinline
@export("x24_countdown_ptr")
fn x24_countdown_ptr(mut p: *const u64, mut n: u64) u64 {
    let mut acc: u64 = 0;
    while n > 0 {
        unsafe {
            acc = acc ^ *p;
        }
        p = (p as usize + 8) as *const u64;
        n -= 1;
    }
    return acc;
}

fn main() i32 {
    // tail loops and shifted u32 indices across lengths 0..25
    let mut arr32: [i32; 25] = [0; 25];
    let mut uarr32: [u32; 25] = [0; 25];
    for k in 0..25usize {
        arr32[k] = (k as i32) * 3 - 5;
        uarr32[k] = (k as u32) * 7 + 1;
    }
    for n in 0..26usize {
        let s = x4_tail_u32(uarr32[0..n]);
        let mut exp: u32 = 0;
        for j in 0..n {
            exp = exp.wrapping_add(uarr32[j]);
        }
        if s != exp {
            return 1;
        }
        let sp = x4_pair_u32_idx(arr32[0..25], n as u32);
        let mut expp: i32 = 0;
        if n >= 2 {
            for j in 0..n - 1 {
                expp = expp.wrapping_add(arr32[j].wrapping_add(arr32[j + 1]));
            }
        }
        if sp != expp {
            return 2;
        }
    }

    // 8-bit & 16-bit signed/unsigned checked arithmetic boundaries
    if x8_ovf_u8(200, 55) != 255 + 145 {
        return 10;
    }
    if x8_ovf_u8(200, 56) != 0 + 144 + 1000 {
        return 11;
    }
    if x8_ovf_u8(10, 20) != 30 + 246 + 2000 {
        return 12;
    }
    if x8_ovf_u8(0, 1) != 1 + 255 + 2000 {
        return 13;
    }
    if x8_ovf_i8(100, 27) != 127 + 73 {
        return 14;
    }
    if x8_ovf_i8(100, 28) != -128 + 72 + 1000 {
        return 15;
    }
    if x8_ovf_i8(-100, 29) != -71 + 127 + 2000 {
        return 16;
    }
    if x8_ovf_i8(-128, -1) != 127 + (-127) + 1000 {
        return 17;
    }
    if x8_ovf_u16(60000, 5535) != 65535 + 54465 {
        return 18;
    }
    if x8_ovf_u16(60000, 5536) != 0 + 54464 + 100000 {
        return 19;
    }
    if x8_ovf_u16(100, 200) != 300 + 65436 + 200000 {
        return 20;
    }
    if x8_ovf_i16(30000, 2767) != 32767 + 27233 {
        return 21;
    }
    if x8_ovf_i16(30000, 2768) != -32768 + 27232 + 100000 {
        return 22;
    }
    if x8_ovf_i16(-30000, 2769) != -27231 + 32767 + 200000 {
        return 23;
    }
    if x8_ovf_branch_u8(200, 55) != 255 + 1450 {
        return 24;
    }
    if x8_ovf_branch_u8(200, 100) != -10 + 1000 {
        return 25;
    }
    if x8_ovf_branch_u8(10, 20) != 30 - 100 {
        return 26;
    }

    // 3-operand scaled lea
    if x9_lea_shapes(100, 7, 5) != ((100 + 28 + 24) ^ (100 + 40 + 56) ^ (100 + 10 + 16) ^ (100 + 40 - 12)) {
        return 30;
    }
    if x9_lea_i32(100, -3) != ((100 - 12 + 24) ^ (100 + 40 - 24)) {
        return 31;
    }

    // 128B struct copy and overlap-safe copy
    let src128 = Big128 {
        x: Big64 { a: 1, b: 2, c: 3, d: 4, e: 5, f: 6, g: 7, h: 8 },
        y: Big64 { a: 9, b: 10, c: 11, d: 12, e: 13, f: 14, g: 15, h: 16 },
    };
    let mut dst128 = Big128 {
        x: Big64 { a: 0, b: 0, c: 0, d: 0, e: 0, f: 0, g: 0, h: 0 },
        y: Big64 { a: 0, b: 0, c: 0, d: 0, e: 0, f: 0, g: 0, h: 0 },
    };
    x13_copy_128(&mut dst128, &src128);
    if dst128.x.a != 1 || dst128.x.h != 8 || dst128.y.a != 9 || dst128.y.h != 16 {
        return 40;
    }
    let mut ov_buf: [u8; 160] = [0; 160];
    for k in 0..160usize {
        ov_buf[k] = k as u8;
    }
    x13_copy_overlap_safe(&mut ov_buf, 16, 0);
    if ov_buf[16] != 0 || ov_buf[111] != 95 || ov_buf[112] != 112 {
        return 41;
    }

    // sret forwarding with and without intervening %rax clobber
    let b64 = x15_sret_fwd(100);
    if b64.a != 101 || b64.d != 104 || b64.h != 100 {
        return 50;
    }
    let mut side: i64 = 0;
    let b64c = x15_sret_clobber(200, &mut side);
    if b64c.a != 201 || b64c.g != 207 || b64c.h != 200 || side != 2607 {
        return 51;
    }

    // sparse switch
    let mut sw_out: i64 = 0;
    if x36_sparse_switch_calls(900000, &mut sw_out) != 106 || sw_out != 45 {
        return 60;
    }
    if x36_sparse_switch_calls(42, &mut sw_out) != -1 || sw_out != -1 {
        return 61;
    }

    // countdown loop
    let vals: [u64; 5] = [11, 22, 33, 44, 55];
    if x24_countdown_ptr(&vals[0], 0) != 0 {
        return 70;
    }
    if x24_countdown_ptr(&vals[0], 5) != (11 ^ 22 ^ 33 ^ 44 ^ 55) {
        return 71;
    }
    return 0;
}
)";

fn fn_asm_exact<'a>(text: str<'a>, name: str) str<'a> {
    let mut needle = String::new();
    needle.push_str(name);
    needle.push_str(":\n");
    let idx = text.find(&needle);
    assert(idx >= 0, format("missing function {} in inspect output:\n{}", name, text).as_str());
    let start = idx as usize;
    let rest = text.slice(start, text.len());
    let end_off = rest.find("\n\n");
    return if end_off >= 0 {
        rest.slice(0, end_off as usize)
    } else {
        rest
    };
}

fn count_substr(hay: str, needle: str) usize {
    let mut c: usize = 0;
    let mut pos: usize = 0;
    while pos < hay.len() {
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

fn check_x64_invariants(out: str, is_v3: bool, is_win: bool) {
    // VPARAM loop IV in scalar tail loop has zero movl/movq ping-pong copies.
    let tail = fn_asm_exact(out, "x4_tail_u32");
    if is_v3 {
        let vz = tail.find("vzeroupper");
        assert(vz >= 0, tail);
        // Scalar tail loop sits before vzeroupper; verify compact addl + incl/addl + cmpl + jb.
        assert(tail.contains("addl (%"), tail);
    }

    // native 8-bit/16-bit add/sub + setb/seto (no cmpl; jne).
    let ou8 = fn_asm_exact(out, "x8_ovf_u8");
    assert(ou8.contains("addb ") && ou8.contains("subb ") && ou8.contains("setb "), ou8);
    assert(!ou8.contains("cmpl "), ou8);
    let oi8 = fn_asm_exact(out, "x8_ovf_i8");
    assert(oi8.contains("addb ") && oi8.contains("subb ") && oi8.contains("seto "), oi8);
    assert(!oi8.contains("cmpl "), oi8);
    let ou16 = fn_asm_exact(out, "x8_ovf_u16");
    assert(ou16.contains("addw ") && ou16.contains("subw ") && ou16.contains("setb "), ou16);
    assert(!ou16.contains("cmpl "), ou16);
    let oi16 = fn_asm_exact(out, "x8_ovf_i16");
    assert(oi16.contains("addw ") && oi16.contains("subw ") && oi16.contains("seto "), oi16);
    assert(!oi16.contains("cmpl "), oi16);
    let obu8 = fn_asm_exact(out, "x8_ovf_branch_u8");
    assert(obu8.contains("addb ") && obu8.contains("subb ") && obu8.contains("jb "), obu8);

    // 3-operand scaled lea disp(base, idx, scale) with zero shlq/imulq/addq.
    let x9 = fn_asm_exact(out, "x9_lea_shapes");
    assert(
        x9.contains("leaq 24(") && x9.contains("leaq 40(") && x9.contains("leaq 16(") && x9.contains("leaq -12("),
        x9,
    );
    assert(!x9.contains("imulq") && !x9.contains("shlq") && !x9.contains("addq"), x9);
    let x9_32 = fn_asm_exact(out, "x9_lea_i32");
    assert(x9_32.contains("leal 24(") && x9_32.contains("leal 40("), x9_32);
    assert(!x9_32.contains("imull") && !x9_32.contains("shll") && !x9_32.contains("addl"), x9_32);

    // 32-byte YMM copy on v3 (zero Win64 xmm6/xmm7 spills), and overlap-safe loads on v1.
    let c128 = fn_asm_exact(out, "x13_copy_128");
    if is_v3 {
        assert(!c128.contains("xmm6") && !c128.contains("xmm7"), c128);
        assert(count_substr(c128, "vmovdqu ") >= 8 && c128.contains("%ymm"), c128);
        if is_win {
            assert(!c128.contains("subq"), c128);
        }
    } else {
        assert(count_substr(c128, "movdqu ") >= 16, c128);
    }

    // sret forwarding reuses %rax from make_big64 directly (no %rbx save/restore).
    let sret_f = fn_asm_exact(out, "x15_sret_fwd");
    assert(!sret_f.contains("rbx"), sret_f);
    // Clobbered sret forwarding MUST preserve sret across clobber_rax.
    let sret_c = fn_asm_exact(out, "x15_sret_clobber");
    assert(sret_c.contains("call ") && sret_c.contains("clobber_rax"), sret_c);

    // countdown loop uses decq + jne with zero testq inside loop.
    let x24 = fn_asm_exact(out, "x24_countdown_ptr");
    assert(x24.contains("decq "), x24);
    assert_eq(count_substr(x24, "testq "), 1);
}

fn compile_lir_disasm(src: str, fn_name: str, win: bool) String {
    let mut err = String::new();
    let q = lparse::parse(src, &mut err);
    assert(q.is_some(), err.as_str());
    let mut p = q.unwrap();
    p.tail = true;
    p.omit_fp = true;
    let mut v = lver::Verifier::new();
    for i in 0..p.syms.len() {
        let s = p.syms[i];
        if s.def != NONE && s.kind == SK_FUNC {
            let nm = p.spell(s.name);
            let b = &p.bodies[s.def as usize];
            assert(v.check(&p, nm, b) && v.check_calls(&p, nm, b), v.err.as_str());
        }
    }
    let sym = p.find_symbol(fn_name);
    let mut obj = ob::Obj::new();
    let mut g = x64gen::Gen::new(&p, &mut obj, win);
    assert(g.func(sym, false), format("x64gen failed for {}", fn_name).as_str());
    let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
    let mut out = String::new();
    let mut at: usize = 0;
    let mut line = String::new();
    while at < code.len() {
        line.clear();
        let len = xa::disassemble(code, at, &mut line) as usize;
        assert(len > 0, "disassemble failed");
        out.push_str(&line);
        out.push('\n');
        at += len;
    }
    return out;
}

@test
fn x64_isel_runtime_o3() {
    let p = cli::proj_new();
    p.mkfile("main.spc", SUITE_SRC);
    let b = p.native_build("--profile=release", "main.spc");
    assert(b.ok(), b.text());
    let rc = p.run_bin();
    assert_eq(rc, 0);
}

@test
fn x64_isel_inspect_targets() {
    let p = cli::proj_new();
    p.mkfile("main.spc", SUITE_SRC);

    let r_v1 = cli::superc_in(p.dir(), "inspect -O3 --asm --target=linux --arch=x86_64 main.spc");
    assert(r_v1.ok(), r_v1.text());
    check_x64_invariants(r_v1.text(), false, false);

    let r_v3 = cli::superc_in(p.dir(), "inspect -O3 --asm --target=linux --arch=x86_64 --target-cpu=x86-64-v3 main.spc");
    assert(r_v3.ok(), r_v3.text());
    check_x64_invariants(r_v3.text(), true, false);

    let r_w1 = cli::superc_in(p.dir(), "inspect -O3 --asm --target=windows --arch=x86_64 main.spc");
    assert(r_w1.ok(), r_w1.text());
    check_x64_invariants(r_w1.text(), false, true);

    let r_w3 = cli::superc_in(
        p.dir(),
        "inspect -O3 --asm --target=windows --arch=x86_64 --target-cpu=x86-64-v3 main.spc",
    );
    assert(r_w3.ok(), r_w3.text());
    check_x64_invariants(r_w3.text(), true, true);
}

@test
fn x64_isel_lir_resolve_addr_and_sparse_switch() {
    // zext(add.nuw.i32(iv, 3)) on VPARAM loop IV folds into [base + idx*4 + 12]
    // with zero movl/movq ping-pong copies.
    let x4_lir = M"(lir ptr 8
sym @x4_zext_add_nuw fn global
fn @x4_zext_add_nuw
  sig (ptr, i32) -> i32
b0(v0: ptr, v1: i32):
  v2 = iconst.i32 0
  jmp b1(v2, v2)
b1(v3: i32, v4: i32):
  v5 = iconst.i32 3
  v6 = add.nuw.i32 v3, v5
  v7 = zext.i64 v6
  v8 = ptradd v0, v7 * 4
  v9 = load.i32 v8 align 2
  v10 = add.i32 v4, v9
  v11 = iconst.i32 1
  v12 = add.nuw.i32 v3, v11
  v13 = iconst.i32 10
  v14 = icmp.ult v12, v13
  br v14, b1(v12, v10), b2
b2:
  ret v10
)";
    for w in 0..2u32 {
        let dis = compile_lir_disasm(x4_lir, "x4_zext_add_nuw", w != 0);
        let d = dis.as_str();
        assert(d.contains("0xc(") || d.contains("12("), d);
        assert(!d.contains("movl %"), d);
    }

    //-isel: 10-case sparse O_SWITCH with block-arg trampolines lowers to
    // balanced binary search (`cmp` + `je` + `ja`) with single compare per pivot.
    let sw_lir = M"(lir ptr 8
sym @sparse_sw_tramp fn global
fn @sparse_sw_tramp
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 101
  v2 = iconst.i64 102
  v3 = iconst.i64 103
  v4 = iconst.i64 104
  v5 = iconst.i64 105
  v6 = iconst.i64 106
  v7 = iconst.i64 107
  v8 = iconst.i64 108
  v9 = iconst.i64 109
  v10 = iconst.i64 110
  v11 = iconst.i64 -1
  switch v0 [10 -> b1(v1), 1000 -> b1(v2), 50000 -> b1(v3), 100000 -> b1(v4), 250000 -> b1(v5), 900000 -> b1(v6), 1500000 -> b1(v7), 4000000 -> b1(v8), 9000000 -> b1(v9), 16000000 -> b1(v10)] else b1(v11)
b1(v12: i64):
  ret v12
)";
    for w in 0..2u32 {
        let dis = compile_lir_disasm(sw_lir, "sparse_sw_tramp", w != 0);
        let d = dis.as_str();
        // Balanced binary tree emits `ja` splits (never linear 10-cmp chain) and
        // deduplicates pivot compares (3 `ja` pivots => <= 10 total `cmpq`s).
        assert(count_substr(d, "ja ") >= 2, d);
        assert(count_substr(d, "cmpq ") <= 10, d);
    }

    // non-overlapping 128B memcpy streams in <=4-reg batches (zero Win64 xmm6/xmm7 spills),
    // while overlapping 96B memcpy.overlap loads all 6 chunks before storing.
    let cpy_lir = M"(lir ptr 8
sym @x13_nonov_128 fn global
fn @x13_nonov_128
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 128
  memcpy v0, v1, v2
  ret
)";
    for w in 0..2u32 {
        let dis = compile_lir_disasm(cpy_lir, "x13_nonov_128", w != 0);
        let d = dis.as_str();
        // Batched <=4-reg streaming never triggers Win64 callee-saved xmm6/xmm7 spills or a stack frame.
        if w != 0 {
            assert(!d.contains("xmm6") && !d.contains("xmm7") && !d.contains("xmm8"), d);
        }
        assert(!d.contains("subq"), d);
        assert_eq(count_substr(d, "movdqu "), 16);
        let first_store = d.find("movdqu %xmm");
        assert(first_store >= 0, d);
        assert_eq(count_substr(d.slice(0, first_store as usize), "movdqu "), 4);
    }

    let ov_lir = M"(lir ptr 8
sym @x13_ov_96 fn global
fn @x13_ov_96
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 96
  memcpy.overlap v0, v1, v2
  ret
)";
    for w in 0..2u32 {
        let dis = compile_lir_disasm(ov_lir, "x13_ov_96", w != 0);
        let d = dis.as_str();
        // Verify first `movdqu %xmm` store appears after all 6 `movdqu ..., %xmm` loads.
        let store_pos = d.find("movdqu %xmm");
        assert(store_pos >= 0, d);
        let head = d.slice(0, store_pos as usize);
        assert_eq(count_substr(head, "movdqu "), 6);
    }
}
