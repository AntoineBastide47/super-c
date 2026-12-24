// Range-driven integer narrowing (`lir::narrow`) and wide-integer (`UInt<N>` / `Int<N>`) limb
// collapse: every narrowed body verifies, evaluates identically to the unoptimized body across
// boundary values, respects constant-time (`secret`) and overflow soundness hazards, and produces
// the expected narrow operations, doubled SIMD lanes, halved stack slots, and collapsed limbs.
import lir::ir as *;
import lir::verify as verify;
import lir::print as lprint;
import lir::parse as lparse;
import lir::eval as leval;
import lir::opt as lopt;
import lir::run as lrun;
import lir::inline as il;
import lir::loops as lu;
import lir::ct as lct;
import tests::harness as h;
import tests::cli_harness as cli;

fn verified(p: &Package) {
    let mut v = verify::Verifier::new();
    for i in 0..p.syms.len() {
        let s = p.syms[i];
        if s.def != NONE && s.kind == SK_FUNC {
            assert(v.check(p, p.spell(s.name), &p.bodies[s.def as usize]), v.err.as_str());
        }
    }
}

fn opt_with_vec(text: str, vector: u32) (Package, Package) {
    let mut err = String::new();
    let q = lparse::parse(text, &mut err);
    assert(q.is_some(), err.as_str());
    let before = q.unwrap();
    verified(&before);
    let mut after = lparse::parse(text, &mut err).unwrap();
    let none = Vector::<bool>::new();
    let bu = lu::Budgets {
        peel: 0,
        partial: 0,
        version: 0,
        version_checks: u32::MAX,
        unswitch: 0,
        rotate: if vector != 0 {
            8
        } else {
            0
        },
        vector: vector,
        interleave: vector,
        fin: 0,
    };
    lrun::optimize(&mut after, &none, lopt::Config { inline: il::SPEED, loops: bu });
    verified(&after);
    return (before, after);
}

fn opt_plain(text: str) (Package, Package) {
    return opt_with_vec(text, 0);
}

fn print_fn(p: &Package, name: str) String {
    let si = p.find_symbol(name);
    assert(si != NONE, name);
    let bi = p.syms[si as usize].def;
    assert(bi != NONE, name);
    let mut out = String::new();
    lprint::print_body(p, name, &p.bodies[bi as usize], &mut out);
    return out;
}

fn same_eval(before: &Package, after: &Package, name: str, args: []u64, want: u64) {
    let mut e1 = leval::Eval::new(before);
    let r1 = e1.run(before.find_symbol(name), args);
    let mut e2 = leval::Eval::new(after);
    let r2 = e2.run(after.find_symbol(name), args);
    assert_eq(r1.kind, leval::EV_OK);
    assert_eq(r2.kind, leval::EV_OK);
    assert_eq(r1.value, want);
    assert_eq(r2.value, want);
}

fn same_and_printed(label: str, src: str, name: str) String {
    let print = format("SC_LIR_PRINT={}", name);
    let a = h::diff_build(src, ["--profile=debug"]);
    let b = h::diff_build(src, ["--profile=release", print.as_str()]);
    if !a.built || !b.built {
        eprintln("{}: {}{}", label, a.diag.as_str(), b.diag.as_str());
    }
    assert(a.built && b.built, label);
    let d = h::same_runs(&a, &b, [""]);
    if d.len() != 0 {
        eprintln("{}: {}", label, d.as_str());
    }
    assert(d.len() == 0, label);
    if !h::simd_lane() {
        return String::from_str(&b.diag);
    }
    let p = cli::proj_new();
    p.mkfile("main.spc", src);
    let r = cli::superc_env_in(p.dir(), "SC_LIR_PRINT", name, "build --profile=release main.spc -o app");
    if !r.ok() {
        r.show();
    }
    assert(r.ok(), label);
    return String::from_str(r.text());
}

fn printed<'a>(out: str<'a>, name: str) str<'a> {
    let head = format("fn @{}\n", name);
    let at = out.find(&head);
    if at < 0 {
        return "";
    }
    let rest = out.slice(at as usize, out.len());
    let end = rest.slice(1, rest.len()).find("\nfn @");
    if end < 0 {
        return rest;
    }
    return rest.slice(0, end as usize + 1);
}

// Unsigned division/remainder narrowing: u32 -> u16, u32 -> u8, u64 -> u32.
@test
fn narrow_unsigned_div_rem() {
    let src = M"(lir ptr 8
sym @div_u16 fn global
sym @rem_u16 fn global
sym @div_u8 fn global
sym @div_u64_to_u32 fn global
fn @div_u16
  sig (i32, i32) -> i32
  range p0 u 0 65535
  range p1 u 1 65535
b0(v0: i32, v1: i32):
  v2 = udiv.i32 v0, v1
  ret v2
fn @rem_u16
  sig (i32, i32) -> i32
  range p0 u 0 65535
  range p1 u 1 65535
b0(v0: i32, v1: i32):
  v2 = urem.i32 v0, v1
  ret v2
fn @div_u8
  sig (i32, i32) -> i32
  range p0 u 0 255
  range p1 u 1 255
b0(v0: i32, v1: i32):
  v2 = udiv.i32 v0, v1
  ret v2
fn @div_u64_to_u32
  sig (i64, i64) -> i64
  range p0 u 0 4294967295
  range p1 u 1 4294967295
b0(v0: i64, v1: i64):
  v2 = udiv.i64 v0, v1
  ret v2
)";
    let (before, after) = opt_plain(src);
    let p16 = print_fn(&after, "div_u16");
    let pr16 = print_fn(&after, "rem_u16");
    let p8 = print_fn(&after, "div_u8");
    let p32 = print_fn(&after, "div_u64_to_u32");
    assert(p16.as_str().find("udiv.i16") >= 0, p16.as_str());
    assert(pr16.as_str().find("urem.i16") >= 0, pr16.as_str());
    assert(p8.as_str().find("udiv.i8") >= 0, p8.as_str());
    assert(p32.as_str().find("udiv.i32") >= 0, p32.as_str());

    same_eval(&before, &after, "div_u16", [0, 1], 0);
    same_eval(&before, &after, "div_u16", [65535, 1], 65535);
    same_eval(&before, &after, "div_u16", [65535, 255], 257);
    same_eval(&before, &after, "div_u16", [40000, 30000], 1);
    same_eval(&before, &after, "rem_u16", [40000, 30000], 10000);
    same_eval(&before, &after, "rem_u16", [65535, 255], 0);
    same_eval(&before, &after, "div_u8", [255, 7], 36);
    same_eval(&before, &after, "div_u8", [0, 255], 0);
    same_eval(&before, &after, "div_u64_to_u32", [4294967295, 65535], 65537);
    same_eval(&before, &after, "div_u64_to_u32", [1000000000, 13], 76923076);
}

// Signed narrowing (i32 -> i16, i64 -> i32) and cross-sign narrowing (non-negative i32 in
// 0..=65535 lowered to unsigned i16 with `udiv.i16` and `icmp.ult`).
@test
fn narrow_signed_and_cross_sign() {
    let src = M"(lir ptr 8
sym @sdiv_i16 fn global
sym @sdiv_i64_to_i32 fn global
sym @cross_sign_i32_to_u16 fn global
fn @sdiv_i16
  sig (i32, i32) -> i32
  range p0 s -32768 32767
  range p1 s 1 100
b0(v0: i32, v1: i32):
  v2 = sdiv.i32 v0, v1
  ret v2
fn @sdiv_i64_to_i32
  sig (i64, i64) -> i64
  range p0 s -100000 100000
  range p1 s -100 -2
b0(v0: i64, v1: i64):
  v2 = sdiv.i64 v0, v1
  ret v2
fn @cross_sign_i32_to_u16
  sig (i32, i32) -> i32
  range p0 s 0 65535
  range p1 s 1 65535
b0(v0: i32, v1: i32):
  v2 = sdiv.i32 v0, v1
  v3 = icmp.slt v2, v1
  v4 = select.i32 v3, v2, v1
  ret v4
)";
    let (before, after) = opt_plain(src);
    let ps16 = print_fn(&after, "sdiv_i16");
    let ps32 = print_fn(&after, "sdiv_i64_to_i32");
    let pcs = print_fn(&after, "cross_sign_i32_to_u16");
    assert(ps16.as_str().find("sdiv.i16") >= 0, ps16.as_str());
    assert(ps32.as_str().find("sdiv.i32") >= 0, ps32.as_str());
    // 0..=65535 does not fit in signed i16 (-32768..=32767) and must cross-sign narrow to unsigned i16.
    assert(pcs.as_str().find("udiv.i16") >= 0, pcs.as_str());
    assert(pcs.as_str().find("icmp.ult") >= 0, pcs.as_str());

    same_eval(&before, &after, "sdiv_i16", [((-32768i32) as u32) as u64, 1], (-32768i32) as u32);
    same_eval(&before, &after, "sdiv_i16", [((-32768i32) as u32) as u64, 7], (-4681i32) as u32);
    same_eval(&before, &after, "sdiv_i16", [32767, 100], 327);
    same_eval(&before, &after, "sdiv_i64_to_i32", [(-100000i64) as u64, (-7i64) as u64], 14285);
    same_eval(&before, &after, "sdiv_i64_to_i32", [100000, (-3i64) as u64], (-33333i64) as u64);
    // Boundary > i16::MAX (32767): verifies cross-sign unsigned comparison & division are exact.
    same_eval(&before, &after, "cross_sign_i32_to_u16", [60000, 1], 1);
    same_eval(&before, &after, "cross_sign_i32_to_u16", [65535, 2], 2);
    same_eval(&before, &after, "cross_sign_i32_to_u16", [35000, 50000], 0);
    same_eval(&before, &after, "cross_sign_i32_to_u16", [65535, 32768], 1);
}

// 128-bit scalar narrowing (`T_I128` -> `T_I64` / `T_I32` / `T_I16`) removes all 128-bit arithmetic.
@test
fn narrow_i128_scalar_ops() {
    let src = M"(lir ptr 8
sym @u128_arith fn global
sym @i128_div fn global
fn @u128_arith
  sig (i64, i64) -> i64
  range p0 u 0 1000
  range p1 u 1 1000
b0(v0: i64, v1: i64):
  v2 = zext.i128 v0
  v3 = zext.i128 v1
  v4 = add.i128 v2, v3
  v5 = mul.i128 v4, v2
  v6 = udiv.i128 v5, v3
  v7 = trunc.i64 v6
  ret v7
fn @i128_div
  sig (i64, i64) -> i64
  range p0 s -100000 100000
  range p1 s 1 500
b0(v0: i64, v1: i64):
  v2 = sext.i128 v0
  v3 = sext.i128 v1
  v4 = add.i128 v2, v3
  v5 = sdiv.i128 v4, v3
  v6 = trunc.i64 v5
  ret v6
)";
    let (before, after) = opt_plain(src);
    let pu = print_fn(&after, "u128_arith");
    let ps = print_fn(&after, "i128_div");
    assert(pu.as_str().find(".i128") < 0, pu.as_str());
    assert(ps.as_str().find(".i128") < 0, ps.as_str());

    same_eval(&before, &after, "u128_arith", [1000, 7], 143857);
    same_eval(&before, &after, "u128_arith", [0, 1000], 0);
    same_eval(&before, &after, "u128_arith", [999, 1000], 1997);
    same_eval(&before, &after, "i128_div", [(-100000i64) as u64, 7], (-14284i64) as u64);
    same_eval(&before, &after, "i128_div", [100000, 500], 201);
}

// Counted loop with a u32 accumulator proved <= u16::MAX narrows the accumulator to i16, enabling
// doubled-lane v8i16 vectorization.
@test
fn narrow_counted_loop_accumulator_doubles_simd_lanes() {
    let src = M"(lir ptr 8
sym @sum_u16_in_u32 fn global noinline
sym @driver fn global
fn @sum_u16_in_u32
  sig (ptr, i64) -> i32
  ref p0 400 readonly
  range p1 u 0 200
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i32 0
  v4 = iconst.i64 1
  v5 = iconst.i16 255
  jmp b1(v2, v3)
b1(v6: i64, v7: i32):
  v8 = icmp.ult v6, v1
  br v8, b2, b3(v7)
b2:
  v9 = ptradd v0, v6 * 2 inbounds
  v10 = load.i16 v9 align 1
  v11 = and.i16 v10, v5
  v12 = zext.i32 v11
  v13 = add.i32 v7, v12
  v14 = add.nuw.i64 v6, v4
  jmp b1(v14, v13)
b3(v15: i32):
  ret v15
fn @driver
  sig (i64) -> i32
  range p0 u 0 200
  slot s0 size 400 align 1
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 200
  jmp b1(v2)
b1(v5: i64):
  v6 = ptradd v1, v5 * 2 inbounds
  v7 = trunc.i16 v5
  store v7, v6 align 1
  v8 = add.nuw.i64 v5, v3
  v9 = icmp.ult v8, v4
  br v9, b1(v8), b2
b2:
  v10 = call.i32 @sum_u16_in_u32(v1, v0) : (ptr, i64) -> i32
  ret v10
)";
    let (before, after) = opt_with_vec(src, 4);
    let ps = print_fn(&after, "sum_u16_in_u32");
    assert(ps.as_str().find("v8i16") >= 0, ps.as_str());
    assert(ps.as_str().find("reduce_add.i16") >= 0, ps.as_str());
    assert(ps.as_str().find("v4i32") < 0, ps.as_str());

    same_eval(&before, &after, "driver", [0], 0);
    same_eval(&before, &after, "driver", [1], 0);
    same_eval(&before, &after, "driver", [7], 21);
    same_eval(&before, &after, "driver", [35], 595);
    same_eval(&before, &after, "driver", [200], 19900);
}

// Private stack-slot array narrowing: [u32; 32] (128 bytes) zero-initialized with memset and
// storing values <= 3100 shrinks to [u16; 32] (64 bytes) with rescaled memset and stride 2.
@test
fn narrow_private_stack_slot_array_with_memset() {
    let src = M"(lir ptr 8
sym @buf_sum fn global
fn @buf_sum
  sig (i64) -> i32
  range p0 u 0 32
  slot s0 size 128 align 2
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i8 0
  v3 = iconst.i64 128
  memset v1, v2, v3
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i32 100
  v7 = icmp.ult v4, v0
  br v7, b1(v4), b2
b1(v8: i64):
  v9 = trunc.i32 v8
  v10 = mul.i32 v9, v6
  v11 = ptradd v1, v8 * 4 inbounds
  store v10, v11 align 2
  v12 = add.nuw.i64 v8, v5
  v13 = icmp.ult v12, v0
  br v13, b1(v12), b2
b2:
  v14 = iconst.i32 0
  br v7, b3(v4, v14), b4(v14)
b3(v15: i64, v16: i32):
  v17 = ptradd v1, v15 * 4 inbounds
  v18 = load.i32 v17 align 2
  v19 = add.i32 v16, v18
  v20 = add.nuw.i64 v15, v5
  v21 = icmp.ult v20, v0
  br v21, b3(v20, v19), b4(v19)
b4(v22: i32):
  ret v22
)";
    let (before, after) = opt_plain(src);
    let ps = print_fn(&after, "buf_sum");
    assert(ps.as_str().find("slot s0 size 64 align 1") >= 0, ps.as_str());
    assert(ps.as_str().find("iconst.i64 64") >= 0, ps.as_str());
    assert(ps.as_str().find("load.i16") >= 0, ps.as_str());

    same_eval(&before, &after, "buf_sum", [0], 0);
    same_eval(&before, &after, "buf_sum", [1], 0);
    same_eval(&before, &after, "buf_sum", [10], 4500);
    same_eval(&before, &after, "buf_sum", [32], 49600);
}

// Negative soundness & profitability cases: narrowing must NOT fire on overflow/wraparound,
// `smin / -1` trap hazards, `secret` values, escaped stack slots, or unprofitable straight-line
// scalar arithmetic.
@test
fn narrow_rejects_unsound_and_unprofitable_cases() {
    let src = M"(lir ptr 8
sym @escape fn global
sym @exceeds_u16 fn global
sym @smin_div_neg1 fn global
sym @wrap_add fn global
sym @secret_val fn global
sym @escaped_slot fn global
sym @unprofitable_scalar_add fn global
sym @vflag_carry_join fn global
sym @signed_narrow_zext fn global
sym @i128_one_sided_slt fn global
fn @exceeds_u16
  sig (i32, i32) -> i32
  range p0 u 0 65536
  range p1 u 1 10
b0(v0: i32, v1: i32):
  v2 = udiv.i32 v0, v1
  ret v2
fn @smin_div_neg1
  sig (i32, i32) -> i32
  range p0 s -32768 32767
  range p1 s -10 -1
b0(v0: i32, v1: i32):
  v2 = sdiv.i32 v0, v1
  ret v2
fn @wrap_add
  sig (i32, i32) -> i32
  range p0 u 0 40000
  range p1 u 1 40000
b0(v0: i32, v1: i32):
  v2 = add.i32 v0, v1
  v3 = udiv.i32 v2, v1
  ret v3
fn @secret_val
  sig (i32, i32) -> i32
  range p0 u 0 255
  range p1 u 1 255
  ct
b0(v0: i32, v1: i32):
  v2 = secret.i32 v0
  v3 = add.i32 v2, v1
  v4 = public.i32 v3
  ret v4
fn @escaped_slot
  sig (i32) -> i32
  range p0 u 0 100
  slot s0 size 32 align 2
b0(v0: i32):
  v1 = slotaddr s0
  store v0, v1 align 2
  call @escape(v1) : (ptr) -> void
  v2 = load.i32 v1 align 2
  ret v2
fn @unprofitable_scalar_add
  sig (i32, i32) -> i32
  range p0 u 0 1000
  range p1 u 0 1000
b0(v0: i32, v1: i32):
  v2 = add.i32 v0, v1
  ret v2
fn @vflag_carry_join
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.eq v1, v2
  br v3, b2(v2), b1
b1:
  v4, v5 = addo.u.i64 v0, v1
  v6 = zext.i64 v5
  v7 = add.i64 v4, v6
  jmp b2(v7)
b2(v8: i64):
  v9 = iconst.i64 1
  v10 = or.i64 v1, v9
  v11 = udiv.i64 v8, v10
  ret v11
fn @signed_narrow_zext
  sig (i16) -> i64
  range p0 s -10 10
b0(v0: i16):
  v1 = iconst.i16 1
  v2 = add.i16 v0, v1
  v3 = zext.i64 v2
  v4 = iconst.i64 3
  v5 = udiv.i64 v3, v4
  ret v5
fn @i128_one_sided_slt
  sig (i128, i128) -> i128
b0(v0: i128, v1: i128):
  v2 = iconst.i64 10
  v3 = sext.i128 v2
  v4 = icmp.slt v0, v3
  br v4, b1, b2
b1:
  v5 = iconst.i64 3
  v6 = sext.i128 v5
  v7 = sdiv.i128 v0, v6
  ret v7
b2:
  ret v1
)";
    let (before, after) = opt_plain(src);
    let p_ex = print_fn(&after, "exceeds_u16");
    let p_sm = print_fn(&after, "smin_div_neg1");
    let p_wr = print_fn(&after, "wrap_add");
    let p_sc = print_fn(&after, "secret_val");
    let p_es = print_fn(&after, "escaped_slot");
    let p_un = print_fn(&after, "unprofitable_scalar_add");
    let p_vf = print_fn(&after, "vflag_carry_join");
    let p_i128 = print_fn(&after, "i128_one_sided_slt");

    assert(p_ex.as_str().find("udiv.i32") >= 0, p_ex.as_str());
    assert(p_sm.as_str().find("sdiv.i32") >= 0, p_sm.as_str());
    assert(p_wr.as_str().find("udiv.i32") >= 0, p_wr.as_str());
    assert(p_sc.as_str().find("add.i32") >= 0, p_sc.as_str());
    assert(p_es.as_str().find("slot s0 size 32") >= 0, p_es.as_str());
    assert(p_un.as_str().find("trunc.") < 0, p_un.as_str());
    assert(p_vf.as_str().find("udiv.i64") >= 0, p_vf.as_str());
    assert(p_i128.as_str().find("sdiv.i128") >= 0, p_i128.as_str());

    // Constant-time checker must still report zero violations on `secret_val`.
    let mut chk = lct::Check::new();
    let mut viols = Vector::<u64>::new();
    let sk = after.syms[after.find_symbol("secret_val") as usize].def;
    chk.violations(&after, sk, &mut viols);
    assert_eq(viols.len(), 0);

    // Exact boundary evaluations prove no wraparound or trap was introduced.
    same_eval(&before, &after, "exceeds_u16", [65536, 2], 32768);
    same_eval(&before, &after, "smin_div_neg1", [((-32768i32) as u32) as u64, ((-1i32) as u32) as u64], 32768);
    same_eval(&before, &after, "wrap_add", [40000, 40000], 2);
    same_eval(&before, &after, "vflag_carry_join", [5000000000000000000u64, 100u64], 49504950495049505u64);
    same_eval(&before, &after, "vflag_carry_join", [18446744073709551615u64, 11u64], 1u64);
    same_eval(&before, &after, "signed_narrow_zext", [((-2i16) as u16) as u64], 21845u64);
}

// Single batched end-to-end Super-C program verified debug vs release and inspected via `SC_LIR_PRINT`,
// covering fixed-width integers (unsigned, signed, cross-sign, loops, invariants, private arrays)
// and wide integers (`u128`/`UInt<128>`, `i128`/`Int<128>`, `UInt<256>`, `Int<256>`).
const E2E_NARROW_BATCH: str<'static> = M"(
@noinline
fn e2e_narrow_sum_u32(a: []u16, n: usize) u32
    requires n <= 200 && n <= a.len()
{
    let mut acc: u32 = 0;
    let mut i: usize = 0;
    while i < n {
        acc = acc.wrapping_add(a[i] & 255u16);
        i += 1;
    }
    return acc;
}

@noinline
fn e2e_narrow_inv_u32(a: []u16, n: usize) u32
    requires n <= 200 && n <= a.len()
{
    let mut acc: u32 = 0;
    let mut i: usize = 0;
    while i < n
        invariant i <= n
        invariant acc <= (i as u32) * 255
    {
        acc = acc.wrapping_add(a[i] & 255u16);
        i += 1;
    }
    return acc;
}

@noinline
fn e2e_narrow_div_u32(x: u32, y: u32) u32
    requires x <= 65535 && y >= 1 && y <= 65535
{
    return x / y;
}

@noinline
fn e2e_narrow_div_i32(x: i32, y: i32) i32
    requires x >= -32768 && x <= 32767 && y >= 1 && y <= 100
{
    return x / y;
}

@noinline
fn e2e_narrow_cross_i32(x: i32, y: i32) i32
    requires x >= 0 && x <= 65535 && y >= 1 && y <= 65535
{
    return x / y;
}

@noinline
fn e2e_narrow_div_u64(x: u64, y: u64) u64
    requires x <= 4294967295 && y >= 1 && y <= 4294967295
{
    return x / y;
}

@noinline
fn e2e_narrow_array_u32(n: usize) u32
    requires n <= 32
{
    let mut buf: [u32; 32] = [0; 32];
    let mut i: usize = 0;
    while i < n {
        buf[i] = (i as u32) * 100;
        i += 1;
    }
    let mut s: u32 = 0;
    let mut j: usize = 0;
    while j < n {
        s = s.wrapping_add(buf[j]);
        j += 1;
    }
    return s;
}

@noinline
fn e2e_narrow_u128(x: u128, y: u128) u128
    requires x <= 1000 && y <= 1000
{
    return (x + y) * (x + 1);
}

@noinline
fn e2e_narrow_i128(x: i128, y: i128) i128
    requires x >= -1000 && x <= 1000 && y >= 1 && y <= 100
{
    return (x + y) / y;
}

@noinline
fn e2e_narrow_u256(x: UInt<256>, y: UInt<256>) u64
    requires x <= UInt::<256>::from_u64(65535) && y <= UInt::<256>::from_u64(65535)
{
    let s = x + y;
    return s.to_u64();
}

@noinline
fn e2e_narrow_i256_neg(x: Int<256>, y: Int<256>) i64
    requires x >= -1000 && x <= -1 && y >= -1000 && y <= -1
{
    let s = x + y;
    return s.to_i64();
}

fn main() i32 {
    let mut arr: [u16; 40] = [0; 40];
    let mut k: usize = 0;
    while k < 40 {
        arr[k] = (k as u16) * 5;
        k += 1;
    }
    let r1 = e2e_narrow_sum_u32(arr, 40);
    let r2 = e2e_narrow_inv_u32(arr, 40);
    let r3 = e2e_narrow_div_u32(60000, 7);
    let r4 = e2e_narrow_div_i32(-32768, 7);
    let r5 = e2e_narrow_cross_i32(60000, 40000);
    let r6 = e2e_narrow_div_u64(4294967295, 65535);
    let r7 = e2e_narrow_array_u32(32);
    let r8 = e2e_narrow_u128(100, 200);
    let r9 = e2e_narrow_i128(-50, 7);
    let r10 = e2e_narrow_u256(UInt::<256>::from_u64(65535), UInt::<256>::from_u64(65535));
    let r11 = e2e_narrow_i256_neg(-300, -400);
    if r1 == 3900 && r2 == 3900 && r3 == 8571 && r4 == -4681 && r5 == 1 && r6 == 65537 && r7 == 49600 && r8 == 30300 && r9 == -6 && r10 == 131070 && r11 == -700 {
        return 0;
    }
    return 1;
}
)";

@test
fn narrow_e2e_batch() {
    let out = same_and_printed("narrow_e2e_batch", E2E_NARROW_BATCH, "e2e_narrow_");
    let s_sum = printed(&out, "e2e_narrow_sum_u32");
    let s_inv = printed(&out, "e2e_narrow_inv_u32");
    let s_divu = printed(&out, "e2e_narrow_div_u32");
    let s_divi = printed(&out, "e2e_narrow_div_i32");
    let s_cross = printed(&out, "e2e_narrow_cross_i32");
    let s_div64 = printed(&out, "e2e_narrow_div_u64");
    let s_arr = printed(&out, "e2e_narrow_array_u32");
    let s_u128 = printed(&out, "e2e_narrow_u128");
    let s_i128 = printed(&out, "e2e_narrow_i128");
    let s_u256 = printed(&out, "e2e_narrow_u256");
    let s_i256 = printed(&out, "e2e_narrow_i256_neg");

    assert(s_sum.find("v8i16") >= 0 && s_sum.find("reduce_add.i16") >= 0, s_sum);
    assert(s_inv.find("v8i16") >= 0 && s_inv.find("reduce_add.i16") >= 0, s_inv);
    assert(s_divu.find("udiv.i16") >= 0, s_divu);
    assert(s_divi.find("sdiv.i16") >= 0, s_divi);
    assert(s_cross.find("udiv.i16") >= 0, s_cross);
    assert(s_div64.find("udiv.i32") >= 0, s_div64);
    assert(s_arr.find("slot s0 size 64 align 1") >= 0 && s_arr.find("v8i16") >= 0, s_arr);
    // Wide-integer limb collapse: upper limbs pinned to constants and overflow panics eliminated.
    assert(
        s_u128.find("frange p0 +8 i64 u 0 0") >= 0 && s_u128.find("__sc_panic") < 0 && s_u128.find("mulhu.") < 0,
        s_u128,
    );
    assert(s_i128.find("frange p1 +8 i64 u 0 0") >= 0, s_i128);
    assert(
        s_u256.find("frange p0 +24 i64 u 0 0") >= 0 && s_u256.find("__sc_panic") < 0 && s_u256.find("addo.") < 0,
        s_u256,
    );
    assert(
        s_i256.find("frange p0 +24 i64 u 18446744073709551615 18446744073709551615") >= 0 && s_i256.find("v0+8") < 0 && s_i256.find(
            "v0+16",
        ) < 0 && s_i256.find("v0+24") < 0 && s_i256.find("v1+8") < 0,
        s_i256,
    );
}

const E2E_VEC_MAX_LEN_BATCH: str<'static> = M"(
pub struct Unit {}

@noinline
pub fn e2e_vec_u64_cap(v: &Vector<u64>) bool {
    return v.capacity() <= isize::MAX as usize / 8;
}

@noinline
pub fn e2e_vec_zst_cap(v: &Vector<Unit>) usize {
    return v.capacity();
}

@noinline
pub fn e2e_str_sso_len(s: &String) usize {
    return s.len();
}

@noinline
pub fn e2e_box_u64_new(x: u64) Box<u64> {
    return Box::<u64>::new(x);
}

pub fn main() i32 {
    let mut v = Vector::<u64>::new();
    v.push(42);
    let mut vz = Vector::<Unit>::new();
    vz.push(Unit {});
    let mut s = String::new();
    s.push_byte('h');
    s.push_byte('i');
    let b = e2e_box_u64_new(7);
    if e2e_vec_u64_cap(&v) && e2e_vec_zst_cap(&vz) > 0 && e2e_str_sso_len(&s) == 2 && *b == 7 {
        return 0;
    }
    return 1;
}
)";

@test
fn vector_max_len_and_alloc_idx_e2e() {
    let out = same_and_printed("vector_max_len_and_alloc_idx_e2e", E2E_VEC_MAX_LEN_BATCH, "e2e_");
    let s_u64 = printed(&out, "e2e_vec_u64_cap");
    let s_zst = printed(&out, "e2e_vec_zst_cap");
    let s_str = printed(&out, "e2e_str_sso_len");
    let s_box = printed(&out, "e2e_box_u64_new");

    // Non-ZST Vector<u64>: invariant `self.cap <= Vector::max_len()` emits `frange` and folds the check.
    assert(s_u64.find("frange p0 +16 i64 u 0 1152921504606846975") >= 0, s_u64);
    assert(s_u64.find("frel p0+8 p0+16 i64 u 3") >= 0, s_u64);
    assert(s_u64.find("icmp.") < 0 && s_u64.find("iconst.i8 1") >= 0, s_u64);

    // ZST Vector<Unit>: `sizeof(Unit) == 0` must NOT emit a non-ZST `frange` (cap can be usize::MAX).
    assert(s_zst.find("frange ") < 0, s_zst);
    assert(s_zst.find("frel p0+8 p0+16 i64 u 3") >= 0, s_zst);

    // String SSO: no bogus `frange` on `cap` word.
    assert(s_str.find("frange ") < 0, s_str);

    // Compile-time-constant small allocation takes the pre-indexed slab allocator fast path.
    assert(s_box.find("@sc_lk_malloc_idx") >= 0, s_box);
}

// `Narrow` seeds ranges from `MEM_RANGE` and `Body.refs` (`REF_INNER | REF_BYTES`) slice length loads.
@test
fn narrow_seeds_view_len_and_mem_range() {
    let src = M"(lir ptr 8
sym @range_load fn global
fn @range_load
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i64 v0 align 3 range 100
  v2 = load.i64 v0+8 align 3 range 100
  v3 = iconst.i64 1
  v4 = add.i64 v2, v3
  v5 = udiv.i64 v1, v4
  ret v5

sym @view_len_addo fn global
fn @view_len_addo
  sig (ptr) -> i64
  ref p0 4 inner readonly
b0(v0: ptr):
  v1 = load.i64 v0+8 align 3
  v2 = iconst.i64 1
  v3, v4 = addo.u.i64 v1, v2
  br v4, b1, b2
b1:
  panic "overflow"
b2:
  ret v3
)";
    let (before, after) = opt_plain(src);
    let t1 = print_fn(&after, "range_load");
    assert(t1.contains("udiv.i8") && !t1.contains("udiv.i64"), t1.as_str());
    let t2 = print_fn(&after, "view_len_addo");
    assert(!t2.contains("addo.") && !t2.contains("panic"), t2.as_str());
    let _ = before;
}

const E2E_SLICE_LEN_SEED: str = M"(
@noinline
pub fn e2e_slice_u32_idx(s: []u32) usize {
    let mut sum: usize = 0;
    for i in 0..s.len {
        let j = 2 * i + 1;
        sum = sum.wrapping_add(j ^ s[i] as usize);
    }
    return sum;
}

@noinline
pub fn e2e_vec_u32_idx(v: &Vector<u32>) usize {
    let mut sum: usize = 0;
    for i in 0..v.len() {
        let j = 2 * i + 1;
        sum = sum.wrapping_add(j ^ v[i] as usize);
    }
    return sum;
}

pub struct Empty {}

@noinline
pub fn e2e_slice_zst_len(s: []Empty) usize {
    return s.len;
}

pub fn main() i32 {
    let a: [u32; 4] = [10, 20, 30, 40];
    let mut v = Vector::<u32>::with_capacity(4);
    v.push(10);
    v.push(20);
    v.push(30);
    v.push(40);
    let z: [Empty; 3] = [Empty {}, Empty {}, Empty {}];
    let r = e2e_slice_u32_idx(a[0..4]);
    let rv = e2e_vec_u32_idx(&v);
    let want = (1usize ^ 10) + (3usize ^ 20) + (5usize ^ 30) + (7usize ^ 40);
    if r == want && rv == want && e2e_slice_zst_len(z[0..3]) == 3 {
        return 0;
    }
    return 1;
}
)";

@test
fn slice_len_range_seeded_without_prover() {
    let out = same_and_printed("slice_len_range_seeded_without_prover", E2E_SLICE_LEN_SEED, "e2e_");
    let s_u32 = printed(&out, "e2e_slice_u32_idx");
    let s_vec = printed(&out, "e2e_vec_u32_idx");
    let s_zst = printed(&out, "e2e_slice_zst_len");
    // By-value `[]u32` carries `ref p0 4 inner readonly` (zero-alloc) and folds checked `2 * i + 1`.
    assert(s_u32.find("ref p0 4 inner readonly") >= 0, s_u32);
    assert(s_u32.find("addo.") < 0 && s_u32.find("mulo.") < 0, s_u32);
    // `&Vector<u32>` seeds `frange p0 +8 i64 u 0 (isize::MAX / 4)` and folds checked `2 * i + 1`.
    assert(s_vec.find("frange p0 +8 i64 u 0 2305843009213693951") >= 0, s_vec);
    assert(s_vec.find("addo.") < 0 && s_vec.find("mulo.") < 0, s_vec);
    // ZST slice `[]Empty` must NOT emit a non-ZST `frange`.
    assert(s_zst.find("frange ") < 0, s_zst);
}
