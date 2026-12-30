// Tests for aggregate ABI lowering, parts_taken/ret_stores, SROA, and MEM_RSP.
// Verifies runtime (-O3) behavior and `inspect` output across targets.
import tests::cli_harness as cli;

const SUITE_SRC: str = M"(
enum BigMsg {
    Ping(i32),
    Data(i64, i64, i64, i64, i64, i64),
    Quit,
}

enum Inner {
    Zero,
    One(i64),
    Two(i64, i64),
    Four(i64, i64, i64, i64),
}

enum Outer {
    Empty,
    Tag(i64),
    Wrap(Inner),
    Raw(i64, i64, i64, i64, i64),
}

enum SmallEnum {
    Empty,
    Byte(u8),
    Half(u16),
    Pair(i32, i32),
}

struct Mixed16 {
    a: i8,
    b: i16,
    c: i32,
    d: i64,
}

struct Gap8 {
    a: u8,
    b: u16,
    c: u8,
}

struct Big40 {
    a: i64,
    b: i64,
    c: i64,
    d: i64,
    e: i64,
}

struct Vec4 {
    x: f32,
    y: f32,
    z: f32,
    w: f32,
}

struct F64x2 {
    a: f64,
    b: f64,
}

struct F64x3 {
    a: f64,
    b: f64,
    c: f64,
}

struct F64x4 {
    a: f64,
    b: f64,
    c: f64,
    d: f64,
}

struct Mix32 {
    a: i64,
    b: f64,
    c: i64,
    d: f64,
}

// switch *m on &Enum must not eagerly load payload variants in b0 before checking tag.
@noinline
fn sink_i64(x: i64) i64 {
    return x.wrapping_add(1);
}

@noinline
@export("handle_big_msg")
fn handle_big_msg(m: &BigMsg) i64 {
    return switch *m {
        BigMsg::Ping(n) => sink_i64(n as i64),
        BigMsg::Data(a, b, c, d, e, f) => sink_i64(a.wrapping_add(b).wrapping_add(c).wrapping_add(d).wrapping_add(e).wrapping_add(f)),
        BigMsg::Quit => 0,
    };
}

@noinline
@export("eval_outer")
fn eval_outer(o: &Outer) i64 {
    return switch *o {
        Outer::Empty => 0,
        Outer::Tag(x) => x,
        Outer::Wrap(inner) => switch inner {
            Inner::Zero => 0,
            Inner::One(a) => a,
            Inner::Two(a, b) => a.wrapping_add(b),
            Inner::Four(a, b, c, d) => a.wrapping_add(b).wrapping_add(c).wrapping_add(d),
        },
        Outer::Raw(a, b, c, d, e) => a.wrapping_add(b).wrapping_add(c).wrapping_add(d).wrapping_add(e),
    };
}

// <= 16B enum/sub-word return packing without stack round-tripping.
@noinline
@export("pass_through_small")
fn pass_through_small(e: SmallEnum) SmallEnum {
    return switch e {
        SmallEnum::Empty => SmallEnum::Empty,
        SmallEnum::Byte(x) => SmallEnum::Byte(x.wrapping_add(1)),
        SmallEnum::Half(x) => SmallEnum::Half(x.wrapping_add(2)),
        SmallEnum::Pair(a, b) => SmallEnum::Pair(a.wrapping_add(1), b.wrapping_add(2)),
    };
}

@noinline
@export("mixed_make")
fn mixed_make(a: i8, b: i16, c: i32, d: i64) Mixed16 {
    return Mixed16 { a: a, b: b, c: c, d: d };
}

@noinline
@export("make_gap8")
fn make_gap8(a: u8, b: u16, c: u8) Gap8 {
    return Gap8 { a: a, b: b, c: c };
}

@noinline
@export("res_string_chain")
fn res_string_chain(s: String, flag: bool) Result<usize, i32> {
    if !flag {
        return Err(-7);
    }
    return Ok(s.len());
}

// <4B niche enums, mixed sub-word params, overlapping TBAA loads.
@noinline
@export("opt_bool_check")
fn opt_bool_check(o: Option<bool>) i32 {
    return switch o {
        Some(true) => 2,
        Some(false) => 1,
        None => 0,
    };
}

@noinline
fn mixed_pass_sum_int(m: Mixed16) i64 {
    return (m.a as i64).wrapping_add(m.b as i64).wrapping_add(m.c as i64).wrapping_add(m.d);
}

@noinline
fn opt_i64_switch_int(o: Option<i64>) i64 {
    return switch o {
        Some(v) => v.wrapping_add(1),
        None => -1,
    };
}

@noinline
fn opt_opt_i64_int(o: Option<Option<i64>>) i64 {
    return switch o {
        Some(Some(v)) => v,
        Some(None) => -2,
        None => -1,
    };
}

@noinline
fn res_early_return_int(r: Result<i64, i32>) Result<i64, i32> {
    let v = switch r {
        Ok(x) => x,
        Err(e) => {
            return Err(e);
        }
    };
    return Ok(v.wrapping_add(10));
}

@noinline
fn unwrap_or_else_res_int(r: Result<i64, i32>, def: i64) i64 {
    return switch r {
        Ok(v) => v,
        Err(e) => def.wrapping_add(e as i64),
    };
}

// Option<f64> mixed GP+XMM register parts without spilling to stack.
@noinline
fn opt_f64_or_int(o: Option<f64>, def: f64) f64 {
    return switch o {
        Some(v) => v,
        None => def,
    };
}

// >16B / >32B aggregate pass without redundant staging copy.
@noinline
@export("consume_big40")
fn consume_big40(b: Big40) i64 {
    return b.a.wrapping_add(b.b).wrapping_add(b.c).wrapping_add(b.d).wrapping_add(b.e);
}

@noinline
@export("call_big40")
fn call_big40(x: i64) i64 {
    let b = Big40 {
        a: x,
        b: x.wrapping_add(1),
        c: x.wrapping_add(2),
        d: x.wrapping_add(3),
        e: x.wrapping_add(4),
    };
    return consume_big40(b);
}

@noinline
fn call_big40_live_after(x: i64) i64 {
    let b = Big40 {
        a: x,
        b: x.wrapping_add(1),
        c: x.wrapping_add(2),
        d: x.wrapping_add(3),
        e: x.wrapping_add(4),
    };
    let r = consume_big40(b);
    return r.wrapping_add(b.e);
}

// packed f32x2 Vec4 lane reads, Float4 make_vec4, F64x3, F64x4, Mix32.
@noinline
fn vec4_get_y_int(v: Vec4) f32 {
    return v.y;
}

@noinline
fn vec4_dot_int(a: Vec4, b: Vec4) f32 {
    return a.x * b.x + a.y * b.y + a.z * b.z + a.w * b.w;
}

@noinline
fn take_vec4_int(v: Vec4) f32 {
    return v.x + v.y + v.z + v.w;
}

@noinline
fn make_vec4_int(x: f32, y: f32, z: f32, w: f32) Vec4 {
    return Vec4 { x: x, y: y, z: z, w: w };
}

@noinline
fn sum_triple_int(t: F64x3) f64 {
    return t.a + t.b + t.c;
}

@noinline
fn make_f64x4_int(a: f64, b: f64, c: f64, d: f64) F64x4 {
    return F64x4 { a: a, b: b, c: c, d: d };
}

@noinline
fn sum_f64x4_int(v: F64x4) f64 {
    return v.a + v.b + v.c + v.d;
}

@noinline
fn mix32_roundtrip(m: Mix32) Mix32 {
    return Mix32 { a: m.a + 1, b: m.b + 2.0, c: m.c + 3, d: m.d + 4.0 };
}

// SLP store.v2f64 / store.v4f64 arg relay without stack spill+reload.
@noinline
fn sum2_int(v: F64x2) f64 {
    return v.a + v.b;
}

@noinline
@export("roundtrip_f64x2")
fn roundtrip_f64x2(p: &F64x2) f64 {
    let v = F64x2 { a: p.a + 1.0, b: p.b + 2.0 };
    return sum2_int(v);
}

@noinline
@export("roundtrip_f64x4")
fn roundtrip_f64x4(p: &F64x4) f64 {
    let v = F64x4 { a: p.a + 1.0, b: p.b + 2.0, c: p.c + 3.0, d: p.d + 4.0 };
    return sum_f64x4_int(v);
}

// C-ABI exported functions to ensure external C ABI remains intact.
@noinline
@export("c_mixed_id")
fn c_mixed_id(m: Mixed16) Mixed16 {
    return m;
}

@noinline
@export("c_f64x4_sum")
fn c_f64x4_sum(v: F64x4) f64 {
    return v.a + v.b + v.c + v.d;
}

@noinline
fn invoke_vec4_fn(f: fn(Vec4) f32, v: Vec4) f32 {
    return f(v);
}

@noinline
fn invoke_f64x4_fn(f: fn(F64x4) f64, v: F64x4) f64 {
    return f(v);
}

struct Ret32 {
    a: u64,
    b: u64,
    lo: u32,
    hi: u32,
    tag: u8,
}

@noinline
fn ret32_dirty_u32(p: &u64) u32 {
    return (*p & 0xFFFFFFFFu64) as u32;
}

@noinline
fn ret32_multi(p: &u64, q: &u64, ok: bool) Ret32 {
    if !ok {
        return Ret32 { a: 0, b: 0, lo: 0, hi: 0, tag: 0 };
    }
    let x = ret32_dirty_u32(p);
    let y = ret32_dirty_u32(q);
    return Ret32 { a: 0, b: 0, lo: x, hi: y, tag: 1 };
}

@noinline
fn ret32_caller(p: &u64, q: &u64, ok: bool) u64 {
    let r = ret32_multi(p, q, ok);
    return *p + *q + r.lo as u64 + r.hi as u64 + r.tag as u64;
}

fn main() i32 {
    let m0 = BigMsg::Quit;
    let m1 = BigMsg::Ping(41);
    let m2 = BigMsg::Data(1, 2, 3, 4, 5, 6);
    if handle_big_msg(&m0) != 0 { return 1; }
    if handle_big_msg(&m1) != 42 { return 2; }
    if handle_big_msg(&m2) != 22 { return 3; }

    let o0 = Outer::Empty;
    let o1 = Outer::Tag(99);
    let o2 = Outer::Wrap(Inner::Four(10, 20, 30, 40));
    let o3 = Outer::Raw(1, 2, 3, 4, 5);
    if eval_outer(&o0) != 0 { return 4; }
    if eval_outer(&o1) != 99 { return 5; }
    if eval_outer(&o2) != 100 { return 6; }
    if eval_outer(&o3) != 15 { return 7; }

    let e0 = pass_through_small(SmallEnum::Empty);
    let e1 = pass_through_small(SmallEnum::Byte(250));
    let e2 = pass_through_small(SmallEnum::Half(1000));
    let e3 = pass_through_small(SmallEnum::Pair(-5, 7));
    if (switch e0 { SmallEnum::Empty => 0, _ => 1 }) != 0 { return 8; }
    if (switch e1 { SmallEnum::Byte(x) => x as i32, _ => -1 }) != 251 { return 9; }
    if (switch e2 { SmallEnum::Half(x) => x as i32, _ => -1 }) != 1002 { return 10; }
    if (switch e3 { SmallEnum::Pair(a, b) => a + b, _ => -99 }) != 5 { return 11; }

    let mm = mixed_make(-3i8, -500i16, -70000i32, 1000000i64);
    if mm.a != -3i8 || mm.b != -500i16 || mm.c != -70000i32 || mm.d != 1000000i64 { return 12; }
    let g8 = make_gap8(0xFFu8, 0xABCDu16, 0x5Au8);
    if g8.a != 0xFFu8 || g8.b != 0xABCDu16 || g8.c != 0x5Au8 { return 13; }

    // Drop paths (both SSO short string and heap-allocated long string)
    let rs0 = res_string_chain(String::from("hi"), true);
    let rs1 = res_string_chain(String::from("hi"), false);
    let rs2 = res_string_chain(String::from("a much longer heap allocated string exceeding sso"), true);
    let rs3 = res_string_chain(String::from("another heap string that must be freed on err path"), false);
    if (switch rs0 { Ok(n) => n as i32, Err(_) => -1 }) != 2 { return 14; }
    if (switch rs1 { Ok(_) => 0, Err(e) => e }) != -7 { return 15; }
    if (switch rs2 { Ok(n) => n as i32, Err(_) => -1 }) != 49 { return 16; }
    if (switch rs3 { Ok(_) => 0, Err(e) => e }) != -7 { return 17; }

    if opt_bool_check(None) != 0 || opt_bool_check(Some(false)) != 1 || opt_bool_check(Some(true)) != 2 { return 18; }
    if mixed_pass_sum_int(mm) != 929497i64 { return 19; }
    if opt_i64_switch_int(Some(41)) != 42 || opt_i64_switch_int(None) != -1 { return 20; }
    if opt_opt_i64_int(Some(Some(123))) != 123 || opt_opt_i64_int(Some(None)) != -2 || opt_opt_i64_int(None) != -1 { return 21; }
    let r_ok = res_early_return_int(Ok(32));
    let r_err = res_early_return_int(Err(-9));
    if (switch r_ok { Ok(x) => x, Err(_) => -1 }) != 42 { return 22; }
    if (switch r_err { Ok(_) => 0, Err(e) => e }) != -9 { return 23; }
    if unwrap_or_else_res_int(Ok(15), 100) != 15 || unwrap_or_else_res_int(Err(-4), 100) != 96 { return 24; }

    if opt_f64_or_int(Some(-3.5), 2.5) != -3.5 || opt_f64_or_int(None, 2.5) != 2.5 { return 25; }

    if call_big40(10) != 60 { return 26; }
    if call_big40_live_after(10) != 74 { return 27; }

    let v4 = make_vec4_int(1.5f32, -2.25f32, 3.75f32, 4.0f32);
    if vec4_get_y_int(v4) != -2.25f32 { return 28; }
    if take_vec4_int(v4) != 7.0f32 { return 29; }
    let v4b = make_vec4_int(2.0f32, 4.0f32, 4.0f32, 0.5f32);
    if vec4_dot_int(v4, v4b) != 11.0f32 { return 30; }

    let t3 = F64x3 { a: 1.5, b: 2.5, c: 3.5 };
    if sum_triple_int(t3) != 7.5 { return 31; }
    let q4 = make_f64x4_int(1.0, 2.0, 3.0, 4.0);
    if sum_f64x4_int(q4) != 10.0 { return 32; }
    let mx = mix32_roundtrip(Mix32 { a: 10, b: 1.5, c: 20, d: 2.5 });
    if mx.a != 11 || mx.b != 3.5 || mx.c != 23 || mx.d != 6.5 { return 33; }

    let f2 = F64x2 { a: 10.0, b: 20.0 };
    if roundtrip_f64x2(&f2) != 33.0 { return 34; }
    if roundtrip_f64x4(&q4) != 20.0 { return 35; }

    // C ABI & indirect function pointer thunks
    let cm = c_mixed_id(mm);
    if cm.a != mm.a || cm.b != mm.b || cm.c != mm.c || cm.d != mm.d { return 36; }
    if c_f64x4_sum(q4) != 10.0 { return 37; }
    if invoke_vec4_fn(take_vec4_int, v4) != 7.0f32 { return 38; }
    if invoke_f64x4_fn(sum_f64x4_int, q4) != 10.0 { return 39; }

    // Regression: 32B multi-branch return with zero-init AI_MEMSET + 32-bit packing
    let p_val: u64 = 0x1EAD_BEEF_0000_0007u64;
    let q_val: u64 = 0x2AFE_BABE_0000_0009u64;
    if ret32_caller(&p_val, &q_val, false) != p_val + q_val { return 40; }
    if ret32_caller(&p_val, &q_val, true) != p_val + q_val + 17u64 { return 41; }

    return 0;
}
)";

/// Extract the assembly block for function `name` (exact or symbol-prefix match, e.g. `foo.cp2:`).
fn fn_asm<'a>(out: str<'a>, name: str) str<'a> {
    let mut start = out.len();
    let mut i: usize = 0;
    while i < out.len() {
        let mut eol = i;
        while eol < out.len() && out.byte_at(eol) != b'\n' {
            eol += 1;
        }
        let mut lend = eol;
        if lend > i && out.byte_at(lend - 1) == b'\r' {
            lend -= 1;
        }
        let line = out.slice(i, lend);
        if line.len() > name.len() && line.byte_at(line.len() - 1) == b':' && line.starts_with(name) {
            let sep = line.byte_at(name.len());
            if sep == b':' || sep == b'.' {
                // Skip .msabi / .cabi thunks when looking up the internal body.
                if !line.ends_with(".msabi:") && !line.ends_with(".cabi:") {
                    start = i;
                    break;
                }
            }
        }
        i = eol + 1;
    }
    assert(start < out.len(), name);
    let mut end = out.len();
    let mut j = start;
    while j < out.len() && out.byte_at(j) != b'\n' {
        j += 1;
    }
    j += 1;
    while j < out.len() {
        if out.byte_at(j - 1) == b'\n' && out.byte_at(j) != b' ' {
            end = j;
            break;
        }
        j += 1;
    }
    return out.slice(start, end);
}

/// Count instructions referencing stack memory (`(%rsp)` on x86-64 or `[sp` on ARM64).
fn count_stack_mem_ops(text: str, is_x64: bool) usize {
    let needle = if is_x64 {
        "(%rsp)"
    } else {
        "[sp"
    };
    let mut n: usize = 0;
    let mut i: usize = 0;
    while i < text.len() {
        let mut eol = i;
        while eol < text.len() && text.byte_at(eol) != b'\n' {
            eol += 1;
        }
        let line = text.slice(i, eol);
        if line.contains(needle) {
            n += 1;
        }
        i = eol + 1;
    }
    return n;
}

/// Count load instructions in the entry block (before the first branch/jump).
fn count_b0_loads(text: str, is_x64: bool) usize {
    let mut n: usize = 0;
    let mut i: usize = 0;
    let mut first = true;
    while i < text.len() {
        let mut eol = i;
        while eol < text.len() && text.byte_at(eol) != b'\n' {
            eol += 1;
        }
        let line = text.slice(i, eol);
        if first {
            first = false;
            i = eol + 1;
            continue;
        }
        if is_x64 {
            if line.contains("  je ") || line.contains("  jne ") || line.contains("  jb ") || line.contains("  ja ") || line.contains(
                "  jg ",
            ) || line.contains("  jl ") || line.contains("  jmp ") {
                break;
            }
            if line.contains("(%rdi)") || line.contains("(%rcx)") {
                n += 1;
            }
        } else {
            if line.contains("  cbz ") || line.contains("  cbnz ") || line.contains("  b.") || line.contains("  b ") || line.contains(
                "  tbz ",
            ) || line.contains("  tbnz ") {
                break;
            }
            if line.contains("  ldr") || line.contains("  ldp") || line.contains("  ldur") {
                n += 1;
            }
        }
        i = eol + 1;
    }
    return n;
}

fn check_arm64_invariants(out: str) {
    // switch *m on &Enum loads only the tag in b0 (<= 1 load before first branch).
    let hbm = fn_asm(out, "handle_big_msg");
    assert(count_b0_loads(hbm, false) <= 1, hbm);
    let eo = fn_asm(out, "eval_outer");
    assert(count_b0_loads(eo, false) <= 1, eo);

    // pass_through_small, mixed_make, make_gap8 pack sub-word returns with zero stack ops.
    let pts = fn_asm(out, "pass_through_small");
    assert_eq(count_stack_mem_ops(pts, false), 0);
    assert(!pts.contains("sub sp, sp"), pts);
    let mm = fn_asm(out, "mixed_make");
    assert_eq(count_stack_mem_ops(mm, false), 0);
    let g8 = fn_asm(out, "make_gap8");
    assert_eq(count_stack_mem_ops(g8, false), 0);
    assert(!g8.contains("sub sp, sp"), g8);

    // call_big40 lends local slot directly (48B frame, not 96B with staging copy).
    let cb40 = fn_asm(out, "call_big40");
    assert(!cb40.contains("sub sp, sp, #96"), cb40);
    assert(cb40.contains("sub sp, sp, #48"), cb40);

    // Regression: 32B zero-return AI_MEMSET eliminated cleanly by try_pack_ret_block (no stp q31).
    let r32 = fn_asm(out, "ret32_multi");
    assert(!r32.contains("stp q31, q31"), r32);
}

fn check_x64_invariants(out: str, is_v3: bool, is_win64: bool) {
    // switch *m on &Enum loads only the tag in b0 (<= 1 load before first branch).
    let hbm = fn_asm(out, "handle_big_msg");
    assert(count_b0_loads(hbm, true) <= 1, hbm);
    let eo = fn_asm(out, "eval_outer");
    assert(count_b0_loads(eo, true) <= 1, eo);

    // <4B niche enum, mixed sub-word params, overlapping TBAA loads have 0 stack ops.
    let ob = fn_asm(out, "opt_bool_check");
    assert_eq(count_stack_mem_ops(ob, true), 0);
    assert(!ob.contains("subq"), ob);
    let mps = fn_asm(out, "mixed_pass_sum_int");
    assert_eq(count_stack_mem_ops(mps, true), 0);
    assert(!mps.contains("subq"), mps);
    let oi = fn_asm(out, "opt_i64_switch_int");
    assert_eq(count_stack_mem_ops(oi, true), 0);
    let ooi = fn_asm(out, "opt_opt_i64_int");
    assert_eq(count_stack_mem_ops(ooi, true), 0);
    let rer = fn_asm(out, "res_early_return_int");
    assert_eq(count_stack_mem_ops(rer, true), 0);
    let uoe = fn_asm(out, "unwrap_or_else_res_int");
    assert_eq(count_stack_mem_ops(uoe, true), 0);

    // Option<f64> uses mixed GP+XMM register parts with 0 stack ops.
    let of64 = fn_asm(out, "opt_f64_or_int");
    assert_eq(count_stack_mem_ops(of64, true), 0);
    assert(!of64.contains("subq"), of64);

    // SysV/v3 L_STACK call_big40 builds directly into MEM_OUT (56B frame, not 104B).
    if !is_win64 {
        let cb40 = fn_asm(out, "call_big40");
        assert(!cb40.contains("subq $104"), cb40);
        assert(cb40.contains("subq $56"), cb40);
    }

    // Vec4 lane reads (vec4_get_y, vec4_dot, take_vec4) have 0 stack memory ops.
    let vgy = fn_asm(out, "vec4_get_y_int");
    assert_eq(count_stack_mem_ops(vgy, true), 0);
    let vdot = fn_asm(out, "vec4_dot_int");
    assert_eq(count_stack_mem_ops(vdot, true), 0);
    let tv4 = fn_asm(out, "take_vec4_int");
    assert_eq(count_stack_mem_ops(tv4, true), 0);

    // make_vec4 packs via punpckldq/vpunpckldq with 0 stack ops;
    // sum_triple, make_f64x4, sum_f64x4 use XMM regs with 0 stack ops (including Win64).
    let mv4 = fn_asm(out, "make_vec4_int");
    assert_eq(count_stack_mem_ops(mv4, true), 0);
    assert(mv4.contains("punpckldq"), mv4);
    let st3 = fn_asm(out, "sum_triple_int");
    assert_eq(count_stack_mem_ops(st3, true), 0);
    assert(!st3.contains("subq"), st3);
    let mf4 = fn_asm(out, "make_f64x4_int");
    assert_eq(count_stack_mem_ops(mf4, true), 0);
    assert(!mf4.contains("subq"), mf4);
    let sf4 = fn_asm(out, "sum_f64x4_int");
    assert_eq(count_stack_mem_ops(sf4, true), 0);
    assert(!sf4.contains("subq"), sf4);

    // SLP store.v2f64 / store.v4f64 arg relay has 0 stack spill/reload ops.
    let rt2 = fn_asm(out, "roundtrip_f64x2");
    assert_eq(count_stack_mem_ops(rt2, true), 0);
    let rt4 = fn_asm(out, "roundtrip_f64x4");
    assert_eq(count_stack_mem_ops(rt4, true), 0);
    if is_v3 {
        assert(rt4.contains("vextractf128"), rt4);
        assert(!rt4.contains("vmovdqu %ymm"), rt4);
    } else {
        assert(rt4.contains("pshufd"), rt4);
        assert(!rt4.contains("(%rsp)"), rt4);
    }
}

@test
fn abi_sroa_runtime_o3() {
    let p = cli::proj_new();
    p.mkfile("main.spc", SUITE_SRC);
    let b = p.native_build("--profile=release", "main.spc");
    assert(b.ok(), b.text());
    let rc = p.run_bin();
    assert_eq(rc, 0);
}

@test
fn abi_sroa_inspect_targets() {
    let p = cli::proj_new();
    p.mkfile("main.spc", SUITE_SRC);

    let r_mac = cli::superc_in(p.dir(), "inspect -O3 --asm --target=macos --arch=aarch64 main.spc");
    assert(r_mac.ok(), r_mac.text());
    check_arm64_invariants(r_mac.text());

    let r_v1 = cli::superc_in(p.dir(), "inspect -O3 --asm --target=linux --arch=x86_64 main.spc");
    assert(r_v1.ok(), r_v1.text());
    check_x64_invariants(r_v1.text(), false, false);

    let r_v3 = cli::superc_in(p.dir(), "inspect -O3 --asm --target=linux --arch=x86_64 --target-cpu=x86-64-v3 main.spc");
    assert(r_v3.ok(), r_v3.text());
    check_x64_invariants(r_v3.text(), true, false);

    let r_win = cli::superc_in(p.dir(), "inspect -O3 --asm --target=windows --arch=x86_64 main.spc");
    assert(r_win.ok(), r_win.text());
    check_x64_invariants(r_win.text(), false, true);
}
