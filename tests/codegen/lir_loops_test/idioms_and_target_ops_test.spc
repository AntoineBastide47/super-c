// LIR loop byte idioms, `vdot`, bit counts/bswap, widening/narrowing math,
// float intrinsics, saturation, `vminnum`, and target vector width tests.
import tests::codegen::lir_loops_test::helpers as *;
import lir::ir as *;
import lir::verify as verify;
import lir::parse as lparse;
import lir::opt as lopt;
import lir::run as lrun;
import lir::inline as il;
import lir::loops as lu;

// A loop's calls of C's `roundf`, which rounds halfway away from zero, widen where the target rounds lanes
// (`Package.vround`): no lane operation, but the truncation of `x + copysign(0.5 - ulp, x)`
// (`ROUND_AWAY`); where the backend rounds halfway away from zero in one instruction
// (`Package.vround_away`), that lane operation (`round_even` with `.num`). On halves of both signs, the
// largest float below 0.5, the halves next to 2^23, -0.0 and a large value, both vector loops give what
// `round` does (the driver sums the results' bits times 31 each step, wrapping; 16 elements, so the scalar
// rest, which calls `roundf`, does not run).
@test
fn calls_of_round_widen_to_a_truncation() {
    let src = M"(lir ptr 8
sym @roundf fn global
sym @rd fn global noinline
sym @drive fn global
fn @rd
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jmp b1(v2)
b1(v4: i64):
  v5 = icmp.ult v4, v1
  br v5, b2, b3
b2:
  v6 = ptradd v0, v4 * 4
  v7 = load.f32 v6 align 2
  v8 = call.f32 @roundf(v7) : (f32) -> f32
  store v8, v6 align 2
  v9 = add.i64 v4, v3
  jmp b1(v9)
b3:
  ret
fn @drive
  sig () -> i64
  slot s0 size 64 align 4
b0:
  v0 = iconst.i64 16
  v1 = iconst.i64 0
  v2 = slotaddr s0
  v3 = iconst.i64 1
  v4 = iconst.i64 31
  v5 = fconst.f32 0x3f000000
  store v5, v2+0 align 2
  v6 = fconst.f32 0xbf000000
  store v6, v2+4 align 2
  v7 = fconst.f32 0x3fc00000
  store v7, v2+8 align 2
  v8 = fconst.f32 0xbfc00000
  store v8, v2+12 align 2
  v9 = fconst.f32 0x40200000
  store v9, v2+16 align 2
  v10 = fconst.f32 0x3effffff
  store v10, v2+20 align 2
  v11 = fconst.f32 0xbeffffff
  store v11, v2+24 align 2
  v12 = fconst.f32 0x4affffff
  store v12, v2+28 align 2
  v13 = fconst.f32 0x4b000000
  store v13, v2+32 align 2
  v14 = fconst.f32 0xc0200000
  store v14, v2+36 align 2
  v15 = fconst.f32 0x40600000
  store v15, v2+40 align 2
  v16 = fconst.f32 0x80000000
  store v16, v2+44 align 2
  v17 = fconst.f32 0x7149f2ca
  store v17, v2+48 align 2
  v18 = fconst.f32 0x3e800000
  store v18, v2+52 align 2
  v19 = fconst.f32 0xbf400000
  store v19, v2+56 align 2
  v20 = fconst.f32 0x40f00000
  store v20, v2+60 align 2
  call @rd(v2, v0) : (ptr, i64) -> void
  jmp b1(v1, v1)
b1(v21: i64, v22: i64):
  v23 = icmp.ult v21, v0
  br v23, b2, b3
b2:
  v24 = ptradd v2, v21 * 4
  v25 = load.i32 v24 align 2
  v26 = zext.i64 v25
  v27 = mul.i64 v22, v4
  v28 = add.i64 v27, v26
  v29 = add.i64 v21, v3
  jmp b1(v29, v28)
b3:
  ret v22
)";
    let (_, a) = optimized(src, VECTOR);
    let k = text_of(&a, "rd");
    assert(k.contains("vop.trunc.v4f32") && k.contains("fadd.v4f32"), k.as_str());
    let ins: [u32; 16] = [
        0x3f000000,
        0xbf000000,
        0x3fc00000,
        0xbfc00000,
        0x40200000,
        0x3effffff,
        0xbeffffff,
        0x4affffff,
        0x4b000000,
        0xc0200000,
        0x40600000,
        0x80000000,
        0x7149f2ca,
        0x3e800000,
        0xbf400000,
        0x40f00000,
    ];
    let mut want: u64 = 0;
    for x in ins {
        want = want.wrapping_mul(31).wrapping_add(f32::from_bits(x).round().to_bits());
    }
    let none: []u64 = [];
    assert_eq(run_value(&a, "drive", none), want);
    let mut err = String::new();
    let mut away = lparse::parse(src, &mut err).unwrap();
    away.vround_away = true;
    let kept = Vector::<bool>::new();
    lrun::optimize(&mut away, &kept, lopt::Config { inline: il::SPEED, loops: VECTOR });
    let ka = text_of(&away, "rd");
    assert(ka.contains("vop.round_even.num.v4f32") && !ka.contains("vop.trunc"), ka.as_str());
    assert_eq(run_value(&away, "drive", none), want);
}

// A float's bits as an integer of one size and back (C's `copysign`: the magnitude's bits, the sign's
// bit) are the vector register's bits: the loop vectorizes. A call of `copysign` or `copysignf` becomes
// those bits (`copysign_bits`), so its loop vectorizes too, and computes what the bits do. Each driver fills 128
// doubles, copies the sign of `-1.0` onto the first `n`, and sums their bits times 31 each step.
@test
fn a_loop_of_float_bits_vectorizes() {
    let src = M"(lir ptr 8
sym @copysign fn global
sym @copysignf fn global
sym @cf fn global
sym @k fn global noinline
sym @kc fn global noinline
sym @drive fn global
sym @drivec fn global
fn @k
  sig (ptr, i64, f64) -> void
b0(v0: ptr, v1: i64, v2: f64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 9223372036854775807
  v6 = iconst.i64 -9223372036854775808
  v7 = bitcast.i64 v2
  v8 = and.i64 v7, v6
  jmp b1(v3)
b1(v9: i64):
  v10 = icmp.ult v9, v1
  br v10, b2, b3
b2:
  v11 = ptradd v0, v9 * 8
  v12 = load.f64 v11 align 3
  v13 = bitcast.i64 v12
  v14 = and.i64 v13, v5
  v15 = or.i64 v14, v8
  v16 = bitcast.f64 v15
  store v16, v11 align 3
  v17 = add.i64 v9, v4
  jmp b1(v17)
b3:
  ret
fn @kc
  sig (ptr, i64, f64) -> void
b0(v0: ptr, v1: i64, v2: f64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3)
b1(v5: i64):
  v6 = icmp.ult v5, v1
  br v6, b2, b3
b2:
  v7 = ptradd v0, v5 * 8
  v8 = load.f64 v7 align 3
  v9 = call.f64 @copysign(v8, v2) : (f64, f64) -> f64
  store v9, v7 align 3
  v10 = add.i64 v5, v4
  jmp b1(v10)
b3:
  ret
fn @drive
  sig (i64, i64) -> i64
  slot s0 size 1024 align 4
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 128
  v6 = iconst.i64 -7046029254386353131
  v7 = iconst.i64 31
  v8 = fconst.f64 0xbff0000000000000
  jmp b1(v3, v1)
b1(v9: i64, v10: i64):
  v11 = icmp.ult v9, v5
  br v11, b2, b3
b2:
  v12 = mul.i64 v10, v6
  v13 = add.i64 v12, v1
  v14 = ptradd v2, v9 * 8
  store v13, v14 align 3
  v15 = add.i64 v9, v4
  jmp b1(v15, v13)
b3:
  call @k(v2, v0, v8) : (ptr, i64, f64) -> void
  jmp b4(v3, v3)
b4(v16: i64, v17: i64):
  v18 = icmp.ult v16, v5
  br v18, b5, b6
b5:
  v19 = ptradd v2, v16 * 8
  v20 = load.i64 v19 align 3
  v21 = mul.i64 v17, v7
  v22 = add.i64 v21, v20
  v23 = add.i64 v16, v4
  jmp b4(v23, v22)
b6:
  ret v17
fn @cf
  sig (f32, f32) -> f32
b0(v0: f32, v1: f32):
  v2 = call.f32 @copysignf(v0, v1) : (f32, f32) -> f32
  ret v2
fn @drivec
  sig (i64, i64) -> i64
  slot s0 size 1024 align 4
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 128
  v6 = iconst.i64 -7046029254386353131
  v7 = iconst.i64 31
  v8 = fconst.f64 0xbff0000000000000
  jmp b1(v3, v1)
b1(v9: i64, v10: i64):
  v11 = icmp.ult v9, v5
  br v11, b2, b3
b2:
  v12 = mul.i64 v10, v6
  v13 = add.i64 v12, v1
  v14 = ptradd v2, v9 * 8
  store v13, v14 align 3
  v15 = add.i64 v9, v4
  jmp b1(v15, v13)
b3:
  call @kc(v2, v0, v8) : (ptr, i64, f64) -> void
  jmp b4(v3, v3)
b4(v16: i64, v17: i64):
  v18 = icmp.ult v16, v5
  br v18, b5, b6
b5:
  v19 = ptradd v2, v16 * 8
  v20 = load.i64 v19 align 3
  v21 = mul.i64 v17, v7
  v22 = add.i64 v21, v20
  v23 = add.i64 v16, v4
  jmp b4(v23, v22)
b6:
  ret v17
)";
    let (b, a) = optimized(src, VECTOR);
    for name in ["k", "kc"] {
        let k = text_of(&a, name);
        assert((k.contains("bitcast.v2i64") || k.contains("bitcast.v4i64")) && !k.contains("call"), k.as_str());
    }
    let lens: [u64; 5] = [0, 1, 5, 17, 128];
    for n in lens {
        let args: []u64 = [n, 0x5DEECE66D];
        let want = run_value(&b, "drive", args);
        same_outcome(&b, &a, "drive", args, want, false);
        assert_eq(run_value(&a, "drivec", args), want);
    }
    // `copysignf`: 1.5 with the sign of -0.0 is -1.5; -1.5 with the sign of 2.0 is 1.5.
    assert(!text_of(&a, "cf").contains("call"), text_of(&a, "cf").as_str());
    let neg: []u64 = [0x3FC00000, 0x80000000];
    let pos: []u64 = [0xBFC00000, 0x40000000];
    assert_eq(run_value(&a, "cf", neg) & 0xFFFFFFFF, 0xBFC00000);
    assert_eq(run_value(&a, "cf", pos) & 0xFFFFFFFF, 0x3FC00000);
}

// A target with 32-byte vectors (`Package.vector`, AVX2) takes 8 lanes of 4 bytes: the sum of selected
// values and the strided map vectorize as with 16 bytes, the strided loads 32 bytes apart.
@test
fn a_target_with_32_byte_vectors_takes_them() {
    let src = M"(lir ptr 8
sym @clamp fn global noinline
sym @mag fn global noinline
sym @fill fn global noinline
sym @drive fn global
fn @clamp
  sig (ptr, i64, i32) -> i32
b0(v0: ptr, v1: i64, v2: i32):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 0
  jmp b1(v3, v5)
b1(v6: i64, v7: i32):
  v8 = icmp.ult v6, v1
  br v8, b2, b3
b2:
  v9 = ptradd v0, v6 * 4
  v10 = load.i32 v9 align 2
  v11 = icmp.slt v10, v2
  v12 = select.i32 v11, v10, v2
  v13 = add.i32 v7, v12
  v14 = add.i64 v6, v4
  jmp b1(v14, v13)
b3:
  ret v7
fn @mag
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3)
b1(v5: i64):
  v6 = icmp.ult v5, v2
  br v6, b2, b3
b2:
  v7 = ptradd v1, v5 * 8
  v8 = load.i32 v7 align 2
  v9 = load.i32 v7+4 align 2
  v10 = mul.i32 v8, v9
  v11 = ptradd v0, v5 * 4
  store v10, v11 align 2
  v12 = add.i64 v5, v4
  jmp b1(v12)
b3:
  ret
fn @fill
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i32 7
  v5 = iconst.i32 300
  jmp b1(v2)
b1(v6: i64):
  v7 = icmp.ult v6, v1
  br v7, b2, b3
b2:
  v8 = trunc.i32 v6
  v9 = mul.i32 v8, v4
  v10 = sub.i32 v9, v5
  v11 = ptradd v0, v6 * 4
  store v10, v11 align 2
  v12 = add.i64 v6, v3
  jmp b1(v12)
b3:
  ret
fn @drive
  sig (i64, i32) -> i64
  slot s0 size 1024 align 3
  slot s1 size 512 align 3
b0(v0: i64, v1: i32):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = iconst.i64 256
  call @fill(v2, v4) : (ptr, i64) -> void
  v5 = call.i32 @clamp(v2, v0, v1) : (ptr, i64, i32) -> i32
  call @mag(v3, v2, v0) : (ptr, ptr, i64) -> void
  v6 = sext.i64 v5
  v7 = iconst.i64 0
  v8 = iconst.i64 1
  jmp b1(v7, v6)
b1(v9: i64, v10: i64):
  v11 = icmp.ult v9, v0
  br v11, b2, b3
b2:
  v12 = ptradd v3, v9 * 4
  v13 = load.i32 v12 align 2
  v14 = sext.i64 v13
  v15 = mul.i64 v14, v9
  v16 = add.i64 v10, v15
  v17 = add.i64 v9, v8
  jmp b1(v17, v16)
b3:
  ret v10
)";
    let mut err = String::new();
    let qb = lparse::parse(src, &mut err);
    assert(qb.is_some(), err.as_str());
    let b = qb.unwrap();
    let mut a = lparse::parse(src, &mut err).unwrap();
    a.cpu.vector = 32;
    let none = Vector::<bool>::new();
    lrun::optimize(&mut a, &none, lopt::Config { inline: il::SPEED, loops: VECTOR });
    let mut v = verify::Verifier::new();
    for i in 0..a.syms.len() {
        let s = a.syms[i];
        if s.def != NONE && s.kind == SK_FUNC {
            assert(v.check(&a, a.spell(s.name), &a.bodies[s.def as usize]), v.err.as_str());
        }
    }
    let c = text_of(&a, "clamp");
    assert(c.contains("vcmp.slt.v8i32") && c.contains("add.v8i32"), c.as_str());
    let m = text_of(&a, "mag");
    assert(m.contains("vunzip.v8i32") && m.contains("+32 align"), m.as_str());
    let lens: [u64; 5] = [0, 7, 16, 33, 128];
    for k in 0..5usize {
        let args: []u64 = [unsafe lens[k], 100];
        same_as(&b, &a, "drive", args);
    }
}

// With conversions and shifts in registers (`vops`): a narrower lane widened, a lane shifted by an
// invariant and an integer converted to a float vectorize in one plan, the narrow vectors half a register.
@test
fn conversions_and_shifts_vectorize_with_vops() {
    let src = M"(lir ptr 8
sym @mixw fn global noinline
sym @drive fn global
fn @mixw
  sig (ptr, ptr, i64, i32) -> void
b0(v0: ptr, v1: ptr, v2: i64, v3: i32):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  jmp b1(v4)
b1(v6: i64):
  v7 = icmp.ult v6, v2
  br v7, b2, b3
b2:
  v8 = ptradd v1, v6 * 2
  v9 = load.i16 v8 align 1
  v10 = zext.i32 v9
  v11 = shl.i32 v10, v3
  v12 = sitofp.f32 v11
  v13 = ptradd v0, v6 * 4
  store v12, v13 align 2
  v14 = add.i64 v6, v5
  jmp b1(v14)
b3:
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 256 align 3
  slot s1 size 512 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 128
  v6 = iconst.i16 -3
  jmp b1(v3)
b1(v7: i64):
  v8 = icmp.ult v7, v5
  br v8, b2, b3
b2:
  v9 = trunc.i16 v7
  v10 = mul.i16 v9, v6
  v11 = ptradd v1, v7 * 2
  store v10, v11 align 1
  v12 = add.i64 v7, v4
  jmp b1(v12)
b3:
  v13 = iconst.i32 3
  call @mixw(v2, v1, v0, v13) : (ptr, ptr, i64, i32) -> void
  v14 = load.f32 v2+20 align 2
  v15 = fptosi.i64 v14
  ret v15
)";
    let (b, a) = optimized_for(src, VECTOR, 16, VOPS_ALL);
    let t = text_of(&a, "mixw");
    assert(
        t.contains("zext.v4i32") && t.contains("shl.v4i32") && t.contains("sitofp.v4f32") && t.contains("load.v4i16"),
        t.as_str(),
    );
    let (_, n) = optimized_for(src, VECTOR, 16, 0);
    let u = text_of(&n, "mixw");
    assert(!u.contains("v4i32"), u.as_str());
    let lens: [u64; 4] = [6, 8, 33, 128];
    for k in 0..4usize {
        let args: []u64 = [unsafe lens[k]];
        same_as(&b, &a, "drive", args);
    }
}

// The minimumNumber and maximumNumber reductions a loop writes with branches (`x < lo || x == lo &&
// x.is_sign_negative()`, its sign test as `copysign(1.0, x) < 0.0` or as the bits' sign) if-convert into
// selects (`opt` `diamond`, in a loop up to SPEC_LOOP) and vectorize as `min_num`/`max_num` lanes (`loops`
// `num_red`): SIMD_MIN and SIMD_MAX (VMIN_EXACT), or C's of each lane quieted by its own C maximum
// (VMIN_QUIET), or C's as they are (VMIN_NUM); a target with none keeps the loop. Signed zeros, NaNs and
// infinities at any offset and length give the evaluator's bits.
@test
fn a_minimum_number_loop_vectorizes() {
    let src = M"(lir ptr 8
sym @mm fn global noinline
sym @mc fn global noinline
sym @drive fn global
sym @x data global
fn @mm
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = fconst.f32 0x7f800000
  v5 = fconst.f32 0xff800000
  v6 = iconst.i32 0
  jmp b1(v2, v4, v5)
b1(v7: i64, v8: f32, v9: f32):
  v10 = icmp.ult v7, v1
  br v10, b3, b2
b2:
  v11 = bitcast.i32 v8
  v12 = bitcast.i32 v9
  v13 = zext.i64 v11
  v14 = zext.i64 v12
  v15 = iconst.i64 32
  v16 = shl.i64 v13, v15
  v17 = or.i64 v16, v14
  ret v17
b3:
  v18 = ptradd v0, v7 * 4 inbounds
  v19 = load.f32 v18 align 2
  v20 = fcmp.olt v19, v8
  br v20, b6(v19), b4
b4:
  v21 = fcmp.oeq v19, v8
  br v21, b5, b6(v8)
b5:
  v22 = bitcast.i32 v19
  v23 = icmp.slt v22, v6
  v24 = select.f32 v23, v19, v8
  jmp b6(v24)
b6(v25: f32):
  v26 = fcmp.ogt v19, v9
  br v26, b9(v19), b7
b7:
  v27 = fcmp.oeq v19, v9
  br v27, b8, b9(v9)
b8:
  v28 = bitcast.i32 v19
  v29 = icmp.slt v28, v6
  v30 = select.f32 v29, v9, v19
  jmp b9(v30)
b9(v31: f32):
  v32 = add.i64 v7, v3
  jmp b1(v32, v25, v31)
fn @mc
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = fconst.f32 0x7f800000
  v5 = fconst.f32 0xff800000
  v6 = iconst.i32 -2147483648
  v7 = iconst.i32 1065353216
  v8 = fconst.f32 0x0
  jmp b1(v2, v4, v5)
b1(v9: i64, v10: f32, v11: f32):
  v12 = icmp.ult v9, v1
  br v12, b3, b2
b2:
  v13 = bitcast.i32 v10
  v14 = bitcast.i32 v11
  v15 = zext.i64 v13
  v16 = zext.i64 v14
  v17 = iconst.i64 32
  v18 = shl.i64 v15, v17
  v19 = or.i64 v18, v16
  ret v19
b3:
  v20 = ptradd v0, v9 * 4 inbounds
  v21 = load.f32 v20 align 2
  v22 = fcmp.olt v21, v10
  br v22, b6(v21), b4
b4:
  v23 = fcmp.oeq v21, v10
  br v23, b5, b6(v10)
b5:
  v24 = bitcast.i32 v21
  v25 = and.i32 v24, v6
  v26 = or.i32 v7, v25
  v27 = bitcast.f32 v26
  v28 = fcmp.olt v27, v8
  v29 = select.f32 v28, v21, v10
  jmp b6(v29)
b6(v30: f32):
  v31 = fcmp.ogt v21, v11
  br v31, b9(v21), b7
b7:
  v32 = fcmp.oeq v21, v11
  br v32, b8, b9(v11)
b8:
  v33 = bitcast.i32 v21
  v34 = and.i32 v33, v6
  v35 = or.i32 v7, v34
  v36 = bitcast.f32 v35
  v37 = fcmp.olt v36, v8
  v38 = select.f32 v37, v11, v21
  jmp b9(v38)
b9(v39: f32):
  v40 = add.i64 v9, v3
  jmp b1(v40, v30, v39)
fn @drive
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = symaddr @x
  v4 = ptradd v3, v1 * 4
  v5 = iconst.i64 0
  v6 = icmp.eq v2, v5
  br v6, b1, b2
b1:
  v7 = call.i64 @mm(v4, v0) : (ptr, i64) -> i64
  ret v7
b2:
  v8 = call.i64 @mc(v4, v0) : (ptr, i64) -> i64
  ret v8
data @x size 256 align 4 bytes 000030c10000a0c00000803f0000008000000000000080c00000004000000041000010c1000040c00000c07f00001041000000c1000000c000008040000020410000e0c00000008000000000000030410000c0c0000000000000c040000030c10000a0c00000807f000080ff000020c1000080c00000004000000041000010c1000040c00000404000001041000000c1000000c000008040000020410000e0c00100c07f00000080000030410000c0c0000000000000c040000030c10000a0c00000803f0000e040000020c1000080c00000004000000041000010c1000000000000404000001041000000c1000000c000008040000020410000e0c0000080bf
)";
    let (b, a) = optimized_with(src, VECTOR, 16, VOPS_ALL, 4, false);
    let (_, aq) = optimized_min(src, VECTOR, 16, VOPS_ALL, 4, false, VMIN_QUIET);
    let (_, an) = optimized_min(src, VECTOR, 16, VOPS_ALL, 4, false, 0);
    let (_, ac) = optimized_min(src, VECTOR, 16, VOPS_ALL, 4, false, VMIN_NUM);
    for f in ["mm", "mc"] {
        // The accumulators hold no NaN (`.number`: a target blends no lane for one).
        let t = text_of(&a, f);
        assert(
            t.contains("vop.min.number.v4f32") && t.contains("vop.max.number.v4f32") && !t.contains(".num."),
            t.as_str(),
        );
        let tq = text_of(&aq, f);
        assert(tq.contains("vop.min.num.number.v4f32") && count(&tq, "vop.max.num.v4f32") >= 2, tq.as_str());
        let tn = text_of(&an, f);
        assert(!tn.contains("v4f32"), tn.as_str());
        // No lane quieted: fewer C operations than VMIN_QUIET's.
        let tc = text_of(&ac, f);
        assert(tc.contains("vop.min.num.number.v4f32") && count(&tc, ".num.") < count(&tq, ".num."), tc.as_str());
        assert(!tc.contains(".num.v4f32"), tc.as_str());
    }
    // (n, offset): lengths around the vectors' and the copies' lanes, at offsets that move the zeros and NaNs.
    let cases: [(u64, u64); 12] = [
        (0, 0),
        (1, 3),
        (3, 2),
        (4, 0),
        (7, 1),
        (8, 9),
        (16, 2),
        (17, 3),
        (33, 0),
        (40, 24),
        (48, 16),
        (64, 0),
    ];
    for q in 0..12usize {
        for f in 0..2u64 {
            let (n, off) = unsafe cases[q];
            let args: []u64 = [n, off, f];
            same_as(&b, &a, "drive", args);
            same_as(&b, &aq, "drive", args);
            same_as(&b, &ac, "drive", args);
        }
    }
}

// A call of an intrinsic that is one lane-wise operation on whole vectors (`intrin::arith_form`: x86's
// `_mm_add_ps`, `_mm_add_epi32`) becomes that operation, on the lanes its name gives (casts around it when
// the vector type has other lanes), so the optimizer and the generator's operand forms see it; another
// intrinsic stays a call, and so does each without the target's instruction set.
@test
fn lane_wise_intrinsic_calls_become_vector_operations() {
    let src = M"(lir ptr 8
sym @_mm_add_ps fn global
sym @_mm_add_epi32 fn global
sym @_mm_min_ps fn global
sym @f fn global
fn @f
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v4f32 v0 align 0
  v3 = load.v4f32 v1 align 0
  v4 = call.v4f32 @_mm_add_ps(v2, v3) : (v4f32, v4f32) -> v4f32
  v5 = call.v4f32 @_mm_min_ps(v4, v3) : (v4f32, v4f32) -> v4f32
  store v5, v0 align 0
  v6 = load.v2i64 v0+16 align 0
  v7 = load.v2i64 v1+16 align 0
  v8 = call.v2i64 @_mm_add_epi32(v6, v7) : (v2i64, v2i64) -> v2i64
  store v8, v0+16 align 0
  ret
)";
    let mut err = String::new();
    for isa in ["x86_64", ""] {
        let mut after = lparse::parse(src, &mut err).unwrap();
        after.isa = isa;
        let none = Vector::<bool>::new();
        lrun::optimize(&mut after, &none, lopt::Config { inline: il::SPEED, loops: NO_LOOPS });
        let mut v = verify::Verifier::new();
        let fb = after.syms[after.find_symbol("f") as usize].def;
        assert(v.check(&after, "f", &after.bodies[fb as usize]), v.err.as_str());
        let t = text_of(&after, "f");
        let ops = t.contains("fadd.v4f32") && t.contains("add.v4i32") && !t.contains("@_mm_add_ps(") && !t.contains(
            "@_mm_add_epi32(",
        );
        assert_eq(ops, isa.len() != 0);
        assert(t.contains("@_mm_min_ps("), t.as_str());
    }
}

// `src` optimized for instruction set `isa`: function `f` holds each text of `made` and no call of a symbol
// of `gone`, and still calls each symbol of `kept`.
fn lane_calls_checked(src: str, isa: str<'static>, made: []str, gone: []str, kept: []str) {
    let mut err = String::new();
    let mut after = lparse::parse(src, &mut err).unwrap();
    after.isa = isa;
    let none = Vector::<bool>::new();
    lrun::optimize(&mut after, &none, lopt::Config { inline: il::SPEED, loops: NO_LOOPS });
    let mut v = verify::Verifier::new();
    let fb = after.syms[after.find_symbol("f") as usize].def;
    assert(v.check(&after, "f", &after.bodies[fb as usize]), v.err.as_str());
    let t = text_of(&after, "f");
    for m in made {
        assert(t.contains(m), m);
    }
    for g in gone {
        assert(!t.contains(format("@{}(", g).as_str()), g);
    }
    for k in kept {
        assert(t.contains(format("@{}(", k).as_str()), k);
    }
}

// The arm64 and wasm32 intrinsics that are one lane-wise operation (`intrin::arith_form`) become it on
// their own instruction set, as x86's do: a wrapping sum, difference and product at the lanes' size (an
// arm64 vector of 8 bytes too), a bitwise operation, a float quotient and square root. A saturating sum
// and a float minimum stay calls, and so does each on another instruction set.
@test
fn arm64_and_wasm_lane_intrinsics_become_vector_operations() {
    let neon = M"(lir ptr 8
sym @vaddq_u8 fn global
sym @veorq_u8 fn global
sym @vqaddq_u8 fn global
sym @vsub_s16 fn global
sym @vmulq_u16 fn global
sym @vandq_u32 fn global
sym @vorrq_u64 fn global
sym @vdivq_f32 fn global
sym @vminq_f32 fn global
sym @vsqrtq_f64 fn global
sym @f fn global
fn @f
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v16i8 v0 align 0
  v3 = load.v16i8 v1 align 0
  v4 = call.v16i8 @vaddq_u8(v2, v3) : (v16i8, v16i8) -> v16i8
  v5 = call.v16i8 @veorq_u8(v4, v3) : (v16i8, v16i8) -> v16i8
  v6 = call.v16i8 @vqaddq_u8(v5, v3) : (v16i8, v16i8) -> v16i8
  store v6, v0 align 0
  v7 = load.v4i16 v0+16 align 0
  v8 = load.v4i16 v1+16 align 0
  v9 = call.v4i16 @vsub_s16(v7, v8) : (v4i16, v4i16) -> v4i16
  store v9, v0+16 align 0
  v10 = load.v8i16 v0+32 align 0
  v11 = load.v8i16 v1+32 align 0
  v12 = call.v8i16 @vmulq_u16(v10, v11) : (v8i16, v8i16) -> v8i16
  store v12, v0+32 align 0
  v13 = load.v4i32 v0+48 align 0
  v14 = load.v4i32 v1+48 align 0
  v15 = call.v4i32 @vandq_u32(v13, v14) : (v4i32, v4i32) -> v4i32
  store v15, v0+48 align 0
  v16 = load.v2i64 v0+64 align 0
  v17 = load.v2i64 v1+64 align 0
  v18 = call.v2i64 @vorrq_u64(v16, v17) : (v2i64, v2i64) -> v2i64
  store v18, v0+64 align 0
  v19 = load.v4f32 v0+80 align 0
  v20 = load.v4f32 v1+80 align 0
  v21 = call.v4f32 @vdivq_f32(v19, v20) : (v4f32, v4f32) -> v4f32
  v22 = call.v4f32 @vminq_f32(v21, v20) : (v4f32, v4f32) -> v4f32
  store v22, v0+80 align 0
  v23 = load.v2f64 v0+96 align 0
  v24 = call.v2f64 @vsqrtq_f64(v23) : (v2f64) -> v2f64
  store v24, v0+96 align 0
  ret
)";
    let neon_ops: [str; 8] = [
        "= add.v16i8",
        "= xor.v16i8",
        "= sub.v4i16",
        "= mul.v8i16",
        "= and.v4i32",
        "= or.v2i64",
        "= fdiv.v4f32",
        "= fsqrt.v2f64",
    ];
    let neon_calls: [str; 8] = [
        "vaddq_u8",
        "veorq_u8",
        "vsub_s16",
        "vmulq_u16",
        "vandq_u32",
        "vorrq_u64",
        "vdivq_f32",
        "vsqrtq_f64",
    ];
    let neon_kept: [str; 2] = ["vqaddq_u8", "vminq_f32"];
    let no: [str; 0] = [];
    lane_calls_checked(neon, "aarch64", neon_ops, neon_calls, neon_kept);
    lane_calls_checked(neon, "wasm32", no, no, neon_calls);
    // A bitwise operation of wasm32 names no lanes: 8-byte ones, between casts.
    let wasm = M"(lir ptr 8
sym @wasm_i8x16_add fn global
sym @wasm_u8x16_add_sat fn global
sym @wasm_i16x8_sub fn global
sym @wasm_i32x4_mul fn global
sym @wasm_v128_xor fn global
sym @wasm_i64x2_add fn global
sym @wasm_f32x4_div fn global
sym @wasm_f32x4_min fn global
sym @wasm_f64x2_sqrt fn global
sym @f fn global
fn @f
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v16i8 v0 align 0
  v3 = load.v16i8 v1 align 0
  v4 = call.v16i8 @wasm_i8x16_add(v2, v3) : (v16i8, v16i8) -> v16i8
  v5 = call.v16i8 @wasm_u8x16_add_sat(v4, v3) : (v16i8, v16i8) -> v16i8
  store v5, v0 align 0
  v6 = load.v8i16 v0+16 align 0
  v7 = load.v8i16 v1+16 align 0
  v8 = call.v8i16 @wasm_i16x8_sub(v6, v7) : (v8i16, v8i16) -> v8i16
  store v8, v0+16 align 0
  v9 = load.v4i32 v0+32 align 0
  v10 = load.v4i32 v1+32 align 0
  v11 = call.v4i32 @wasm_i32x4_mul(v9, v10) : (v4i32, v4i32) -> v4i32
  v12 = call.v4i32 @wasm_v128_xor(v11, v10) : (v4i32, v4i32) -> v4i32
  store v12, v0+32 align 0
  v13 = load.v2i64 v0+48 align 0
  v14 = load.v2i64 v1+48 align 0
  v15 = call.v2i64 @wasm_i64x2_add(v13, v14) : (v2i64, v2i64) -> v2i64
  store v15, v0+48 align 0
  v16 = load.v4f32 v0+64 align 0
  v17 = load.v4f32 v1+64 align 0
  v18 = call.v4f32 @wasm_f32x4_div(v16, v17) : (v4f32, v4f32) -> v4f32
  v19 = call.v4f32 @wasm_f32x4_min(v18, v17) : (v4f32, v4f32) -> v4f32
  store v19, v0+64 align 0
  v20 = load.v2f64 v0+80 align 0
  v21 = call.v2f64 @wasm_f64x2_sqrt(v20) : (v2f64) -> v2f64
  store v21, v0+80 align 0
  ret
)";
    let wasm_ops: [str; 7] = [
        "= add.v16i8",
        "= sub.v8i16",
        "= mul.v4i32",
        "= xor.v2i64",
        "= add.v2i64",
        "= fdiv.v4f32",
        "= fsqrt.v2f64",
    ];
    let wasm_calls: [str; 7] = [
        "wasm_i8x16_add",
        "wasm_i16x8_sub",
        "wasm_i32x4_mul",
        "wasm_v128_xor",
        "wasm_i64x2_add",
        "wasm_f32x4_div",
        "wasm_f64x2_sqrt",
    ];
    let wasm_kept: [str; 2] = ["wasm_u8x16_add_sat", "wasm_f32x4_min"];
    lane_calls_checked(wasm, "wasm32", wasm_ops, wasm_calls, wasm_kept);
    lane_calls_checked(wasm, "aarch64", no, no, wasm_calls);
}

// A choice of `x - y` or `y - x` by their order is their absolute difference (`vop.abs_diff`: arm64 `uabd`,
// `sabd`) where the target computes it at the lanes' size (`Package.vec_absd`), unsigned or signed as the
// comparison; other choices stay. Each input runs as before.
@test
fn a_choice_of_both_differences_is_the_absolute_difference() {
    let src = M"(lir ptr 8
sym @absd fn global noinline
sym @drive fn global
fn @absd
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v16i8 v0 align 0
  v4 = load.v16i8 v1 align 0
  v5 = vcmp.ugt.v16i8 v3, v4
  v6 = sub.v16i8 v3, v4
  v7 = sub.v16i8 v4, v3
  v8 = vsel.v16i8 v5, v6, v7
  store v8, v2 align 0
  v9 = load.v8i16 v0 align 0
  v10 = load.v8i16 v1 align 0
  v11 = vcmp.slt.v8i16 v9, v10
  v12 = sub.v8i16 v10, v9
  v13 = sub.v8i16 v9, v10
  v14 = vsel.v8i16 v11, v12, v13
  store v14, v2+16 align 0
  v15 = vsel.v8i16 v11, v13, v12
  store v15, v2+32 align 0
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 16 align 4
  slot s1 size 16 align 4
  slot s2 size 48 align 4
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = iconst.i64 -7046029254386353131
  v5 = mul.i64 v0, v4
  store v5, v1 align 3
  v6 = xor.i64 v5, v0
  store v6, v1+8 align 3
  v7 = add.i64 v5, v4
  store v7, v2 align 3
  v8 = mul.i64 v6, v4
  store v8, v2+8 align 3
  call @absd(v1, v2, v3) : (ptr, ptr, ptr) -> void
  v9 = load.i64 v3 align 3
  v10 = load.i64 v3+8 align 3
  v11 = load.i64 v3+16 align 3
  v12 = load.i64 v3+24 align 3
  v13 = load.i64 v3+32 align 3
  v14 = xor.i64 v9, v10
  v15 = add.i64 v14, v11
  v16 = xor.i64 v15, v12
  v17 = add.i64 v16, v13
  ret v17
)";
    let mut err = String::new();
    let before = lparse::parse(src, &mut err).unwrap();
    // arm64's settings, then x86-64's (the operations SSE2 has in registers, differences of 1 and 2 bytes,
    // signed comparisons).
    for (vops, absd) in [(VOPS_ALL, 7u8), (1u8, 3u8)] {
        let mut after = lparse::parse(src, &mut err).unwrap();
        after.cpu.vector = 16;
        after.vops = vops;
        after.vec_absd = absd;
        // x86-64 compares lanes signed only: the unsigned comparison's operands have their sign bits flipped.
        after.vucmp = vops == VOPS_ALL;
        let none = Vector::<bool>::new();
        lrun::optimize(&mut after, &none, lopt::Config { inline: il::SPEED, loops: NO_LOOPS });
        let t = text_of(&after, "absd");
        assert(count(&t, "vop.abs_diff.v16i8") == 1 && count(&t, "vop.abs_diff.s.v8i16") == 1, t.as_str());
        assert(count(&t, "vsel") == 1, t.as_str());
        let ks: [u64; 4] = [0, 1, 12345, 987654321];
        for k in 0..4usize {
            let args: []u64 = [unsafe ks[k]];
            same_as(&before, &after, "drive", args);
        }
    }
}

// A target that converts an i64 to f64 lane by lane (`Package.vops` VOPS_SOME, x86-64) gains nothing from
// a loop of such conversions over two lanes, and the loop stays scalar; one that converts it in registers
// (VOPS_ALL) vectorizes it.
@test
fn lane_by_lane_conversions_cost_their_lanes() {
    let src = M"(lir ptr 8
sym @tof fn global noinline
fn @tof
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3)
b1(v5: i64):
  v6 = icmp.ult v5, v2
  br v6, b2, b3
b2:
  v7 = ptradd v1, v5 * 8
  v8 = load.i64 v7 align 3
  v9 = sitofp.f64 v8
  v10 = ptradd v0, v5 * 8
  store v9, v10 align 3
  v11 = add.i64 v5, v4
  jmp b1(v11)
b3:
  ret
)";
    let (_, all) = optimized_for(src, VECTOR, 16, VOPS_ALL);
    let ta = text_of(&all, "tof");
    assert(ta.contains("sitofp.v2f64"), ta.as_str());
    let (_, some) = optimized_for(src, VECTOR, 16, VOPS_SOME);
    let ts = text_of(&some, "tof");
    assert(!ts.contains("v2f64"), ts.as_str());
}

// Lanes of 4 times another's width: with conversions in registers (`vops`) the vectors hold 8 lanes, the
// bytes in 8, the 16-bit lanes in 16, the 32-bit ones in two registers, which `lir::wide` splits: a byte
// (times a constant past a byte's range: no widening product) widens through 16 bits (interleaved with its
// sign or zeros), a 32-bit lane narrows through 16 (even lanes), and a byte to a float extends, then
// converts. Each count runs as before.
@test
fn lanes_of_4_times_the_width_vectorize() {
    let src = M"(lir ptr 8
sym @widen fn global noinline
sym @narrow fn global noinline
sym @tofloat fn global noinline
sym @drive fn global
fn @widen
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 300
  jmp b1(v3)
b1(v6: i64):
  v7 = icmp.ult v6, v2
  br v7, b2, b3
b2:
  v8 = ptradd v1, v6 * 1
  v9 = load.i8 v8 align 0
  v10 = sext.i32 v9
  v11 = mul.i32 v10, v5
  v12 = ptradd v0, v6 * 4
  store v11, v12 align 2
  v13 = add.i64 v6, v4
  jmp b1(v13)
b3:
  ret
fn @narrow
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 7
  jmp b1(v3)
b1(v6: i64):
  v7 = icmp.ult v6, v2
  br v7, b2, b3
b2:
  v8 = ptradd v1, v6 * 4
  v9 = load.i32 v8 align 2
  v10 = add.i32 v9, v5
  v11 = trunc.i8 v10
  v12 = ptradd v0, v6 * 1
  store v11, v12 align 0
  v13 = add.i64 v6, v4
  jmp b1(v13)
b3:
  ret
fn @tofloat
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = fconst.f32 0x3f000000
  jmp b1(v3)
b1(v6: i64):
  v7 = icmp.ult v6, v2
  br v7, b2, b3
b2:
  v8 = ptradd v1, v6 * 1
  v9 = load.i8 v8 align 0
  v10 = uitofp.f32 v9
  v11 = fmul.f32 v10, v5
  v12 = ptradd v0, v6 * 4
  store v11, v12 align 2
  v13 = add.i64 v6, v4
  jmp b1(v13)
b3:
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 256 align 3
  slot s1 size 256 align 3
  slot s2 size 256 align 3
  slot s3 size 256 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = slotaddr s3
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  v7 = iconst.i64 64
  v8 = iconst.i64 2654435761
  jmp b1(v5)
b1(v9: i64):
  v10 = icmp.ult v9, v7
  br v10, b2, b3
b2:
  v11 = mul.i64 v9, v8
  v12 = trunc.i32 v11
  v13 = ptradd v1, v9 * 4
  store v12, v13 align 2
  v14 = add.i64 v9, v6
  jmp b1(v14)
b3:
  call @widen(v2, v1, v0) : (ptr, ptr, i64) -> void
  call @narrow(v3, v1, v0) : (ptr, ptr, i64) -> void
  call @tofloat(v4, v1, v0) : (ptr, ptr, i64) -> void
  jmp b4(v5, v5)
b4(v15: i64, v16: i64):
  v17 = icmp.ult v15, v0
  br v17, b5, b6
b5:
  v18 = ptradd v2, v15 * 4
  v19 = load.i32 v18 align 2
  v20 = ptradd v3, v15 * 1
  v21 = load.i8 v20 align 0
  v22 = ptradd v4, v15 * 4
  v23 = load.i32 v22 align 2
  v24 = mul.i64 v16, v8
  v25 = sext.i64 v19
  v26 = sext.i64 v21
  v27 = zext.i64 v23
  v28 = xor.i64 v24, v25
  v29 = add.i64 v28, v26
  v30 = xor.i64 v29, v27
  v31 = add.i64 v15, v6
  jmp b4(v31, v30)
b6:
  ret v16
)";
    let (b, a) = optimized_for(src, VECTOR, 16, VOPS_ALL);
    let w = text_of(&a, "widen");
    assert(w.contains("vziplo.v8i16") && w.contains("mul.v4i32") && !w.contains("v8i32"), w.as_str());
    let n = text_of(&a, "narrow");
    assert(n.contains("vunzip.v8i16") && n.contains("trunc.v8i8"), n.as_str());
    let f = text_of(&a, "tofloat");
    assert(f.contains("sitofp.v4f32") && f.contains("fmul.v4f32"), f.as_str());
    let lens: [u64; 7] = [0, 1, 7, 8, 9, 33, 61];
    for k in 0..7usize {
        let args: []u64 = [unsafe lens[k]];
        same_as(&b, &a, "drive", args);
    }
}

// Sums in 8-byte lanes of byte lanes: a count of matches adds its byte masks to byte accumulators, whose
// lanes negated the exit sums by a widening sum (`O_VSUMW`), or without them interleaved with zeros
// through 2-, 4- and 8-byte lanes; zero and sign extensions widen in the loop; each length runs as before.
@test
fn byte_lanes_widen_to_8_bytes() {
    let src = M"(lir ptr 8
sym @cnt fn global
sym @su fn global
sym @ss fn global
sym @w data local
fn @cnt
  sig (i64) -> i64
b0(v0: i64):
  v1 = symaddr @w
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i8 -36
  jmp b1(v2, v2)
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v0
  br v7, b2, b3
b2:
  v8 = ptradd v1, v5 * 1
  v9 = load.i8 v8 align 0
  v10 = icmp.eq v9, v4
  v11 = zext.i64 v10
  v12 = add.i64 v6, v11
  v13 = add.i64 v5, v3
  jmp b1(v13, v12)
b3:
  ret v6
fn @su
  sig (i64) -> i64
b0(v0: i64):
  v1 = symaddr @w
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i8 43
  jmp b1(v2, v2)
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v0
  br v7, b2, b3
b2:
  v8 = ptradd v1, v5 * 1
  v9 = load.i8 v8 align 0
  v10 = iconst.i8 0
  v11 = zext.i64 v9
  v12 = add.i64 v6, v11
  v13 = add.i64 v5, v3
  jmp b1(v13, v12)
b3:
  ret v6
fn @ss
  sig (i64) -> i64
b0(v0: i64):
  v1 = symaddr @w
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i8 43
  jmp b1(v2, v2)
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v0
  br v7, b2, b3
b2:
  v8 = ptradd v1, v5 * 1
  v9 = load.i8 v8 align 0
  v10 = iconst.i8 0
  v11 = sext.i64 v9
  v12 = add.i64 v6, v11
  v13 = add.i64 v5, v3
  jmp b1(v13, v12)
b3:
  ret v6
data @w size 200 align 3 bytes 21c0a9dc5920318c312059dca9c021ccc100895c79e0918cd160395cc98081cc614069dc99a0f18c71a019dce940e1cc0180495cb960518c11e0f95c090041cca1c029dcd920b18cb120d9dc29c0a1cc4100095cf9e0118c5160b95c498001cce140e9dc19a0718cf1a099dc694061cc8180c95c3960d18c91e0795c8900c1cc21c0a9dc5920318c312059dca9c021ccc100895c79e0918cd160395cc98081cc614069dc99a0f18c71a019dce940e1cc0180495cb960518c11e0f95c090041cca1c029dcd920b18c
)";
    for no_sumw in [false, true] {
        let (b, a) = optimized_with(src, VECTOR, 16, VOPS_ALL, 0, no_sumw);
        let c = text_of(&a, "cnt");
        assert(c.contains("add.v16i8") && c.contains("neg.v16i8") && !c.contains("vsel"), c.as_str());
        assert_eq(c.contains("vsumw.v2i64"), !no_sumw);
        assert_eq(c.contains("vziplo.v16i8"), no_sumw);
        for n in 0..67u64 {
            let args: []u64 = [n * 3];
            same_as(&b, &a, "cnt", args);
            same_as(&b, &a, "su", args);
            same_as(&b, &a, "ss", args);
        }
    }
}

// A sum whose 8-byte lanes take 4 registers per vector of byte lanes (no widening sums) interleaves as
// many copies as hold its accumulators in the target's registers for them (`Package.vec_accs`), a power of
// 2 (the vector
// iterations' count masks the length): 2 of 4 within 8 registers, 2 within 12, 1 within 4, all 4 without
// a bound; each length runs as before.
@test
fn wide_reductions_interleave_within_their_registers() {
    let src = M"(lir ptr 8
sym @cnt fn global
sym @w data local
fn @cnt
  sig (i64, i8) -> i64
b0(v0: i64, v1: i8):
  v2 = symaddr @w
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3, v3)
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v0
  br v7, b2, b3
b2:
  v8 = ptradd v2, v5 * 1
  v9 = load.i8 v8 align 0
  v10 = xor.i8 v9, v1
  v11 = zext.i64 v10
  v12 = add.i64 v6, v11
  v13 = add.i64 v5, v4
  jmp b1(v13, v12)
b3:
  ret v6
data @w size 64 align 3 bytes 21c0a9dc5920318c312059dca9c021ccc100895c79e0918cd160395cc98081cc614069dc99a0f18c71a019dce940e1cc0180495cb960518c11e0f95c090041cc
)";
    let four = lu::Budgets {
        peel: 0,
        partial: 0,
        version: 0,
        version_checks: u32::MAX,
        unswitch: 0,
        rotate: 0,
        vector: 4,
        interleave: 4,
        fin: 0,
    };
    // (registers, vector loads of the first vector loop)
    let cases: [(u32, u32); 4] = [(8, 2), (12, 2), (4, 1), (0, 4)];
    for k in 0..4usize {
        let (accs, loads) = unsafe cases[k];
        let (b, a) = optimized_with(src, four, 16, VOPS_SOME, accs, true);
        // The block of the first vector load, to its branch.
        let c = text_of(&a, "cnt");
        let at = c.find("load.v8i8");
        assert(at < c.len(), c.as_str());
        let rest = c.as_str().slice(at, c.len());
        let block = String::from_str(rest.slice(0, rest.find("br ") as usize));
        assert(count(&block, "load.v8i8") == loads, c.as_str());
        for n in 0..65u64 {
            let args: []u64 = [n, 0xdc];
            same_as(&b, &a, "cnt", args);
        }
    }
}

// A loop's calls of C's float functions (`floorf`, `fmaf`) widen to vector operations where the target computes
// them in registers (`lane_fn`, `Package.vfloat`; `fmaf` on a processor with a fused multiply-add,
// `Package.fma`); a call of another function stays.
@test
fn calls_of_float_functions_widen() {
    let src = M"(lir ptr 8
sym @floorf fn global
sym @fmaf fn global
sym @cosf fn global
sym @fl fn global
sym @fm fn global
sym @co fn global
fn @fl
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3)
b1(v5: i64):
  v6 = icmp.ult v5, v2
  br v6, b2, b3
b2:
  v7 = ptradd v1, v5 * 4
  v8 = load.f32 v7 align 2
  v9 = call.f32 @floorf(v8) : (f32) -> f32
  v10 = ptradd v0, v5 * 4
  store v9, v10 align 2
  v11 = add.i64 v5, v4
  jmp b1(v11)
b3:
  ret
fn @fm
  sig (ptr, ptr, f32, i64) -> void
b0(v0: ptr, v1: ptr, v2: f32, v3: i64):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  jmp b1(v4)
b1(v6: i64):
  v7 = icmp.ult v6, v3
  br v7, b2, b3
b2:
  v8 = ptradd v1, v6 * 4
  v9 = load.f32 v8 align 2
  v10 = call.f32 @fmaf(v9, v2, v9) : (f32, f32, f32) -> f32
  v11 = ptradd v0, v6 * 4
  store v10, v11 align 2
  v12 = add.i64 v6, v5
  jmp b1(v12)
b3:
  ret
fn @co
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3)
b1(v5: i64):
  v6 = icmp.ult v5, v2
  br v6, b2, b3
b2:
  v7 = ptradd v1, v5 * 4
  v8 = load.f32 v7 align 2
  v9 = call.f32 @cosf(v8) : (f32) -> f32
  v10 = ptradd v0, v5 * 4
  store v9, v10 align 2
  v11 = add.i64 v5, v4
  jmp b1(v11)
b3:
  ret
)";
    let (_, a) = optimized_fma(src, VECTOR, true);
    let f = text_of(&a, "fl");
    assert(f.contains("vop.floor.v4f32"), f.as_str());
    let m = text_of(&a, "fm");
    assert(m.contains("vop.fma.v4f32"), m.as_str());
    let c = text_of(&a, "co");
    assert(!c.contains("v4f32") && c.contains("call.f32 @cosf"), c.as_str());
    let (_, n) = optimized(src, VECTOR);
    let s = text_of(&n, "fm");
    assert(!s.contains("vop.fma") && s.contains("call.f32 @fmaf"), s.as_str());
}

// Package text `text` read, then optimized with loop budgets `bu` for a target of 16-byte registers that
// converts vectors in registers and computes the saturating sums and absolute differences of the lane sizes
// `sat` and `absd` and the widening sums `sumw` there (`Package.vec_sat`, `vec_absd`, `vec_sumw`).
fn optimized_idioms(text: str, bu: lu::Budgets, sat: u8, absd: u8, sumw: u16) (Package, Package) {
    let mut err = String::new();
    let q = lparse::parse(text, &mut err);
    assert(q.is_some(), err.as_str());
    let before = q.unwrap();
    let mut after = lparse::parse(text, &mut err).unwrap();
    after.cpu.vector = 16;
    after.vops = VOPS_SOME;
    after.vec_sat = sat;
    after.vec_absd = absd;
    after.vec_sumw = sumw;
    let none = Vector::<bool>::new();
    lrun::optimize(&mut after, &none, lopt::Config { inline: il::SPEED, loops: bu });
    let mut v = verify::Verifier::new();
    for i in 0..after.syms.len() {
        let s = after.syms[i];
        if s.def != NONE && s.kind == SK_FUNC {
            assert(v.check(&after, after.spell(s.name), &after.bodies[s.def as usize]), v.err.as_str());
        }
    }
    return (before, after);
}

// A byte saturating sum (`select(s >u 255, -1, trunc(s))` of the bytes' 16-bit sum, a constant or a value
// from before the loop) and absolute differences of zero- and sign-extended bytes (`select(d <s 0, -d, d)`)
// that a 32-bit sum reads or a truncation stores vectorize at the byte lanes: `saturating_add`, `abs_diff`
// and a widening sum (`vsumw`) into 4-byte lanes, or 8-byte ones where the target widens bytes there alone.
// Without the target's forms the loops vectorize as before, through wider lanes. Each count runs as before.
const IDIOMS: str = M"(lir ptr 8
sym @sat fn global noinline
sym @sat_k fn global noinline
sym @sad fn global noinline
sym @sads fn global noinline
sym @adiff fn global noinline
sym @drive fn global
fn @sat
  sig (ptr, i64, i8) -> void
b0(v0: ptr, v1: i64, v2: i8):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i16 255
  v6 = iconst.i8 -1
  v7 = zext.i16 v2
  jmp b1(v3)
b1(v8: i64):
  v9 = icmp.ult v8, v1
  br v9, b2, b3
b2:
  v10 = ptradd v0, v8 * 1
  v11 = load.i8 v10 align 0
  v12 = zext.i16 v11
  v13 = add.i16 v12, v7
  v14 = trunc.i8 v13
  v15 = icmp.ugt v13, v5
  v16 = select.i8 v15, v6, v14
  store v16, v10 align 0
  v17 = add.i64 v8, v4
  jmp b1(v17)
b3:
  ret
fn @sat_k
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i32 256
  v5 = iconst.i8 -1
  v6 = iconst.i32 200
  jmp b1(v2)
b1(v7: i64):
  v8 = icmp.ult v7, v1
  br v8, b2, b3
b2:
  v9 = ptradd v0, v7 * 1
  v10 = load.i8 v9 align 0
  v11 = zext.i32 v10
  v12 = add.i32 v6, v11
  v13 = trunc.i8 v12
  v14 = icmp.ult v12, v4
  v15 = select.i8 v14, v13, v5
  store v15, v9 align 0
  v16 = add.i64 v7, v3
  jmp b1(v16)
b3:
  ret
fn @sad
  sig (ptr, ptr, i64) -> i32
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 0
  jmp b1(v3, v5)
b1(v6: i64, v7: i32):
  v8 = icmp.ult v6, v2
  br v8, b2, b3
b2:
  v9 = ptradd v0, v6 * 1
  v10 = load.i8 v9 align 0
  v11 = zext.i32 v10
  v12 = ptradd v1, v6 * 1
  v13 = load.i8 v12 align 0
  v14 = zext.i32 v13
  v15 = sub.i32 v11, v14
  v16 = sub.i32 v5, v15
  v17 = icmp.slt v15, v5
  v18 = select.i32 v17, v16, v15
  v19 = add.i32 v7, v18
  v20 = add.i64 v6, v4
  jmp b1(v20, v19)
b3:
  ret v7
fn @sads
  sig (ptr, ptr, i64) -> i32
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 0
  v6 = iconst.i32 -1
  jmp b1(v3, v5)
b1(v7: i64, v8: i32):
  v9 = icmp.ult v7, v2
  br v9, b2, b3
b2:
  v10 = ptradd v0, v7 * 1
  v11 = load.i8 v10 align 0
  v12 = sext.i32 v11
  v13 = ptradd v1, v7 * 1
  v14 = load.i8 v13 align 0
  v15 = sext.i32 v14
  v16 = sub.i32 v12, v15
  v17 = neg.i32 v16
  v18 = icmp.sgt v16, v6
  v19 = select.i32 v18, v16, v17
  v20 = add.i32 v8, v19
  v21 = add.i64 v7, v4
  jmp b1(v21, v20)
b3:
  ret v8
fn @adiff
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i16 0
  jmp b1(v3)
b1(v6: i64):
  v7 = icmp.ult v6, v2
  br v7, b2, b3
b2:
  v8 = ptradd v0, v6 * 1
  v9 = load.i8 v8 align 0
  v10 = zext.i16 v9
  v11 = ptradd v1, v6 * 1
  v12 = load.i8 v11 align 0
  v13 = zext.i16 v12
  v14 = sub.i16 v10, v13
  v15 = sub.i16 v5, v14
  v16 = icmp.slt v14, v5
  v17 = select.i16 v16, v15, v14
  v18 = trunc.i8 v17
  store v18, v8 align 0
  v19 = add.i64 v6, v4
  jmp b1(v19)
b3:
  ret
fn @drive
  sig (i64, i8) -> i64
  slot s0 size 64 align 3
  slot s1 size 64 align 3
b0(v0: i64, v1: i8):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i64 64
  v7 = iconst.i8 37
  v8 = iconst.i8 11
  v9 = iconst.i8 -59
  jmp b1(v4)
b1(v10: i64):
  v11 = icmp.ult v10, v6
  br v11, b2, b3
b2:
  v12 = trunc.i8 v10
  v13 = mul.i8 v12, v7
  v14 = add.i8 v13, v8
  v15 = ptradd v2, v10 * 1
  store v14, v15 align 0
  v16 = mul.i8 v12, v9
  v17 = ptradd v3, v10 * 1
  store v16, v17 align 0
  v18 = add.i64 v10, v5
  jmp b1(v18)
b3:
  v19 = call.i32 @sad(v2, v3, v0) : (ptr, ptr, i64) -> i32
  v20 = call.i32 @sads(v2, v3, v0) : (ptr, ptr, i64) -> i32
  call @sat(v2, v0, v1) : (ptr, i64, i8) -> void
  call @sat_k(v3, v0) : (ptr, i64) -> void
  call @adiff(v2, v3, v0) : (ptr, ptr, i64) -> void
  jmp b4(v4, v4)
b4(v21: i64, v22: i64):
  v23 = icmp.ult v21, v6
  br v23, b5, b6
b5:
  v24 = ptradd v2, v21 * 1
  v25 = load.i8 v24 align 0
  v26 = zext.i64 v25
  v27 = ptradd v3, v21 * 1
  v28 = load.i8 v27 align 0
  v29 = zext.i64 v28
  v30 = iconst.i64 31
  v31 = mul.i64 v22, v30
  v32 = add.i64 v31, v26
  v33 = mul.i64 v32, v30
  v34 = add.i64 v33, v29
  v35 = add.i64 v21, v5
  jmp b4(v35, v34)
b6:
  v36 = zext.i64 v19
  v37 = zext.i64 v20
  v38 = iconst.i64 32
  v39 = shl.i64 v37, v38
  v40 = add.i64 v36, v39
  v41 = xor.i64 v40, v22
  ret v41
)";

@test
fn byte_idioms_vectorize_at_their_lanes() {
    let four = lu::Budgets {
        peel: 0,
        partial: 0,
        version: 0,
        version_checks: u32::MAX,
        unswitch: 0,
        rotate: 0,
        vector: 2,
        interleave: 2,
        fin: 0,
    };
    // (saturating sizes, difference sizes, widening sums, the text each loop's vectors take)
    let (b, a) = optimized_idioms(IDIOMS, four, 7, 7, lu::sumw_bit(1, 4) | lu::sumw_bit(1, 8));
    let wants: [(str, str); 5] = [
        ("sat", "vop.saturating_add.v16i8"),
        ("sat_k", "vop.saturating_add.v16i8"),
        ("sad", "vsumw.v4i32"),
        ("sads", "vop.abs_diff.s.v16i8"),
        ("adiff", "vop.abs_diff.v16i8"),
    ];
    for k in 0..5usize {
        let (f, want) = unsafe wants[k];
        let t = text_of(&a, f);
        assert(t.contains(want), t.as_str());
    }
    // Bytes widened into 8-byte lanes alone: the 32-bit sums take them.
    let (b8, a8) = optimized_idioms(IDIOMS, four, 7, 7, lu::sumw_bit(1, 8));
    let t8 = text_of(&a8, "sad");
    assert(t8.contains("vsumw.v2i64") && t8.contains("vop.abs_diff.v16i8"), t8.as_str());
    // Without the forms: no idiom, the wider lanes.
    let (b0, a0) = optimized_idioms(IDIOMS, four, 0, 0, 0);
    let fs: [str; 5] = ["sat", "sat_k", "sad", "sads", "adiff"];
    for k in 0..5usize {
        let t = text_of(&a0, unsafe fs[k]);
        assert(!t.contains("saturating_add") && !t.contains("abs_diff") && !t.contains("vsumw"), t.as_str());
    }
    assert(text_of(&a0, "sad").contains("load.v8i8"), text_of(&a0, "sad").as_str());
    for n in 0..65u64 {
        for kk in 0..4u64 {
            let args: []u64 = [n, kk * 85];
            let want = run_value(&b, "drive", args);
            same_outcome(&b, &a, "drive", args, want, false);
            same_outcome(&b8, &a8, "drive", args, want, false);
            same_outcome(&b0, &a0, "drive", args, want, false);
        }
    }
}

// Bit counts and byte swaps the target computes in registers (`Package.vec_bits`) vectorize as lane
// operations: a sum of 32-bit population counts, 16-bit leading zeros stored, 64-bit swapped bytes stored.
// Without the target's forms the loops stay scalar, but a count by bit-parallel sums or, where the target
// looks up bytes by indices (`Package.vtbl`), by a table of nibbles, and narrow leading zeros by a count of
// the bits below the top one where the target counts bits. Each count runs as before.
const BITS: str = M"(lir ptr 8
sym @pop fn global noinline
sym @lz fn global noinline
sym @swap fn global noinline
sym @drive fn global
fn @pop
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i32 0
  v4 = iconst.i64 1
  jmp b1(v2, v3)
b1(v5: i64, v6: i32):
  v7 = icmp.ult v5, v1
  br v7, b2, b3
b2:
  v8 = ptradd v0, v5 * 4
  v9 = load.i32 v8 align 2
  v10 = popcnt.i32 v9
  v11 = add.i32 v6, v10
  v12 = add.i64 v5, v4
  jmp b1(v12, v11)
b3:
  ret v6
fn @lz
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3)
b1(v5: i64):
  v6 = icmp.ult v5, v2
  br v6, b2, b3
b2:
  v7 = ptradd v1, v5 * 2
  v8 = load.i16 v7 align 1
  v9 = clz.i16 v8
  v10 = ptradd v0, v5 * 2
  store v9, v10 align 1
  v11 = add.i64 v5, v4
  jmp b1(v11)
b3:
  ret
fn @swap
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jmp b1(v2)
b1(v4: i64):
  v5 = icmp.ult v4, v1
  br v5, b2, b3
b2:
  v6 = ptradd v0, v4 * 8
  v7 = load.i64 v6 align 3
  v8 = bswap.i64 v7
  store v8, v6 align 3
  v9 = add.i64 v4, v3
  jmp b1(v9)
b3:
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 512 align 8
  slot s1 size 256 align 8
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 64
  v6 = iconst.i64 -7046029254386353131
  v7 = iconst.i64 31
  jmp b1(v3, v0)
b1(v8: i64, v9: i64):
  v10 = icmp.ult v8, v5
  br v10, b2, b3
b2:
  v11 = mul.i64 v9, v6
  v12 = lshr.i64 v11, v7
  v13 = ptradd v1, v8 * 8
  store v12, v13 align 3
  v14 = add.i64 v8, v4
  jmp b1(v14, v11)
b3:
  v15 = call.i32 @pop(v1, v0) : (ptr, i64) -> i32
  call @lz(v2, v1, v0) : (ptr, ptr, i64) -> void
  call @swap(v1, v0) : (ptr, i64) -> void
  jmp b4(v3, v3)
b4(v16: i64, v17: i64):
  v18 = icmp.ult v16, v0
  br v18, b5, b6
b5:
  v19 = ptradd v1, v16 * 8
  v20 = load.i64 v19 align 3
  v21 = ptradd v2, v16 * 2
  v22 = load.i16 v21 align 1
  v23 = zext.i64 v22
  v24 = mul.i64 v17, v7
  v25 = xor.i64 v24, v20
  v26 = add.i64 v25, v23
  v27 = add.i64 v16, v4
  jmp b4(v27, v26)
b6:
  v28 = zext.i64 v15
  v29 = xor.i64 v28, v17
  ret v29
)";

@test
fn bit_counts_and_byte_swaps_vectorize_where_the_target_has_them() {
    let four = lu::Budgets {
        peel: 0,
        partial: 0,
        version: 0,
        version_checks: u32::MAX,
        unswitch: 0,
        rotate: 0,
        vector: 2,
        interleave: 2,
        fin: 0,
    };
    let mut err = String::new();
    let b = lparse::parse(BITS, &mut err).unwrap();
    let mut a = lparse::parse(BITS, &mut err).unwrap();
    a.cpu.vector = 16;
    a.vops = VOPS_ALL;
    a.cpu.vec_bits = 0x0E0F07;
    let mut a0 = lparse::parse(BITS, &mut err).unwrap();
    a0.cpu.vector = 16;
    a0.vops = VOPS_ALL;
    a0.cpu.vec_bits = 0;
    // A target with a scalar count in one instruction (x86-64-v2's `popcnt`, wasm32's): a 4-byte count stays.
    let mut a1 = lparse::parse(BITS, &mut err).unwrap();
    a1.cpu.vector = 16;
    a1.vops = VOPS_ALL;
    a1.cpu.vec_bits = 0;
    a1.cpu.popcnt = true;
    // One that looks up bytes by indices (x86-64's SSSE3 `pshufb`): the counts by a table of nibbles,
    // also of 4-byte lanes beside the scalar count, where the cost model finds them cheaper.
    let mut a2 = lparse::parse(BITS, &mut err).unwrap();
    a2.cpu.vector = 16;
    a2.vops = VOPS_ALL;
    a2.cpu.vec_bits = 0;
    a2.cpu.popcnt = true;
    a2.cpu.vtbl = true;
    // One that counts set bits but no leading zeros in registers (wasm32): 16-bit leading zeros by the bits
    // below the top one set, then their count.
    let mut a3 = lparse::parse(BITS, &mut err).unwrap();
    a3.cpu.vector = 16;
    a3.vops = VOPS_ALL;
    a3.cpu.vec_bits = 0x000700;
    // One without the scalar count whose run-time copy level has it (`Package.copy_flags`): as `a1`, for
    // the copy.
    let mut a4 = lparse::parse(BITS, &mut err).unwrap();
    a4.cpu.vector = 16;
    a4.vops = VOPS_ALL;
    a4.cpu.vec_bits = 0;
    a4.copy_flags.push(CPU_POPCNT | CPU_LZCNT);
    let none = Vector::<bool>::new();
    lrun::optimize(&mut a, &none, lopt::Config { inline: il::SPEED, loops: four });
    lrun::optimize(&mut a0, &none, lopt::Config { inline: il::SPEED, loops: four });
    lrun::optimize(&mut a1, &none, lopt::Config { inline: il::SPEED, loops: four });
    lrun::optimize(&mut a2, &none, lopt::Config { inline: il::SPEED, loops: four });
    lrun::optimize(&mut a3, &none, lopt::Config { inline: il::SPEED, loops: four });
    lrun::optimize(&mut a4, &none, lopt::Config { inline: il::SPEED, loops: four });
    let tl3 = text_of(&a3, "lz");
    assert(
        tl3.contains("vop.count_ones.v8i16") && tl3.contains("or.v8i16") && !tl3.contains("leading_zeros"),
        tl3.as_str(),
    );
    let tp2 = text_of(&a2, "pop");
    assert(tp2.contains("vop.swizzle_or_zero.v16i8") && !tp2.contains("lshr.v2i64"), tp2.as_str());
    // Without one, the count of 4-byte lanes by shifts, masks and adds (`swar_count`).
    let tp = text_of(&a0, "pop");
    assert(tp.contains("lshr.v2i64") && tp.contains("lshr.v4i32") && !tp.contains("vop.count_ones"), tp.as_str());
    let tp1 = text_of(&a1, "pop");
    assert(!tp1.contains("vop.") && tp1.contains("popcnt"), tp1.as_str());
    let tp4 = text_of(&a4, "pop");
    assert(!tp4.contains("vop.") && tp4.contains("popcnt"), tp4.as_str());
    let wants: [(str, str); 3] = [
        ("pop", "vop.count_ones.v4i32"),
        ("lz", "vop.leading_zeros.v8i16"),
        ("swap", "vop.swap_bytes.v2i64"),
    ];
    for k in 0..3usize {
        let (f, want) = unsafe wants[k];
        let t = text_of(&a, f);
        assert(t.contains(want), t.as_str());
        let t0 = text_of(&a0, f);
        assert(k == 0 || !t0.contains("vop."), t0.as_str());
    }
    for n in 0..65u64 {
        let args: []u64 = [n];
        let want = run_value(&b, "drive", args);
        assert_eq(run_value(&a, "drive", args), want);
        assert_eq(run_value(&a0, "drive", args), want);
        assert_eq(run_value(&a1, "drive", args), want);
        assert_eq(run_value(&a2, "drive", args), want);
        assert_eq(run_value(&a3, "drive", args), want);
        assert_eq(run_value(&a4, "drive", args), want);
    }
}

// Products of two sign-extended or two zero-extended values (or of one and a constant its narrow type
// holds) vectorize as the narrow lanes' widening products (`O_VMULW`, `Package.vec_mulw`): a 64-bit sum of
// 32-bit products, a square of a 32-bit unsigned value, a 64-bit product of 16-bit values (a 32-bit
// widening product extended), and a product beside a byte extension, whose vectors split (`lir::wide`: the
// high halves' products). A sign extension times a zero extension stays scalar; without the target's forms
// the products stay as they were. Each runs as before.
const WIDENED: str = M"(lir ptr 8
sym @dot fn global noinline
sym @sq fn global noinline
sym @mixed fn global noinline
sym @mix8 fn global noinline
sym @wide4 fn global noinline
sym @fold fn global noinline
sym @drive fn global
fn @dot
  sig (ptr, ptr, i64) -> i64
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3, v3)
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v2
  br v7, b2, b3
b2:
  v8 = ptradd v0, v5 * 4
  v9 = load.i32 v8 align 2
  v10 = sext.i64 v9
  v11 = ptradd v1, v5 * 4
  v12 = load.i32 v11 align 2
  v13 = sext.i64 v12
  v14 = mul.i64 v10, v13
  v15 = add.i64 v6, v14
  v16 = add.i64 v5, v4
  jmp b1(v16, v15)
b3:
  ret v6
fn @sq
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3)
b1(v5: i64):
  v6 = icmp.ult v5, v2
  br v6, b2, b3
b2:
  v7 = ptradd v1, v5 * 4
  v8 = load.i32 v7 align 2
  v9 = zext.i64 v8
  v10 = mul.i64 v9, v9
  v11 = ptradd v0, v5 * 8
  store v10, v11 align 3
  v12 = add.i64 v5, v4
  jmp b1(v12)
b3:
  ret
fn @mixed
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3)
b1(v5: i64):
  v6 = icmp.ult v5, v2
  br v6, b2, b3
b2:
  v7 = ptradd v1, v5 * 4
  v8 = load.i32 v7 align 2
  v9 = zext.i64 v8
  v10 = sext.i64 v8
  v11 = mul.i64 v9, v10
  v12 = ptradd v0, v5 * 8
  store v11, v12 align 3
  v13 = add.i64 v5, v4
  jmp b1(v13)
b3:
  ret
fn @mix8
  sig (ptr, ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: ptr, v3: i64):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i64 -5
  jmp b1(v4)
b1(v7: i64):
  v8 = icmp.ult v7, v3
  br v8, b2, b3
b2:
  v9 = ptradd v1, v7 * 4
  v10 = load.i32 v9 align 2
  v11 = sext.i64 v10
  v12 = mul.i64 v11, v6
  v13 = ptradd v2, v7 * 1
  v14 = load.i8 v13 align 0
  v15 = zext.i64 v14
  v16 = add.i64 v12, v15
  v17 = ptradd v0, v7 * 8
  store v16, v17 align 3
  v18 = add.i64 v7, v5
  jmp b1(v18)
b3:
  ret
fn @wide4
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3)
b1(v5: i64):
  v6 = icmp.ult v5, v2
  br v6, b2, b3
b2:
  v7 = ptradd v1, v5 * 2
  v8 = load.i16 v7 align 1
  v9 = sext.i64 v8
  v10 = ptradd v1, v5 * 2
  v11 = load.i16 v10+128 align 1
  v12 = sext.i64 v11
  v13 = mul.i64 v9, v12
  v14 = ptradd v0, v5 * 8
  store v13, v14 align 3
  v15 = add.i64 v5, v4
  jmp b1(v15)
b3:
  ret
fn @fold
  sig (ptr, i64, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 31
  jmp b1(v3, v2)
b1(v6: i64, v7: i64):
  v8 = icmp.ult v6, v1
  br v8, b2, b3
b2:
  v9 = ptradd v0, v6 * 8
  v10 = load.i64 v9 align 3
  v11 = mul.i64 v7, v5
  v12 = xor.i64 v11, v10
  v13 = add.i64 v6, v4
  jmp b1(v13, v12)
b3:
  ret v7
fn @drive
  sig (i64) -> i64
  slot s0 size 512 align 8
  slot s1 size 512 align 8
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 64
  v6 = iconst.i64 -7046029254386353131
  v7 = iconst.i64 23
  jmp b1(v3, v0)
b1(v8: i64, v9: i64):
  v10 = icmp.ult v8, v5
  br v10, b2, b3
b2:
  v11 = mul.i64 v9, v6
  v12 = add.i64 v11, v8
  v13 = lshr.i64 v12, v7
  v14 = xor.i64 v12, v13
  v15 = ptradd v1, v8 * 8
  store v14, v15 align 3
  v16 = add.i64 v8, v4
  jmp b1(v16, v12)
b3:
  v17 = ptradd v1+256
  v18 = call.i64 @dot(v1, v17, v0) : (ptr, ptr, i64) -> i64
  call @sq(v2, v1, v0) : (ptr, ptr, i64) -> void
  v19 = call.i64 @fold(v2, v0, v18) : (ptr, i64, i64) -> i64
  call @mixed(v2, v17, v0) : (ptr, ptr, i64) -> void
  v20 = call.i64 @fold(v2, v0, v19) : (ptr, i64, i64) -> i64
  call @mix8(v2, v1, v17, v0) : (ptr, ptr, ptr, i64) -> void
  v21 = call.i64 @fold(v2, v0, v20) : (ptr, i64, i64) -> i64
  call @wide4(v2, v1, v0) : (ptr, ptr, i64) -> void
  v22 = call.i64 @fold(v2, v0, v21) : (ptr, i64, i64) -> i64
  ret v22
)";

@test
fn widening_products_vectorize_as_the_narrow_lanes_products() {
    let two = lu::Budgets {
        peel: 0,
        partial: 0,
        version: 0,
        version_checks: u32::MAX,
        unswitch: 0,
        rotate: 0,
        vector: 2,
        interleave: 2,
        fin: 0,
    };
    let mut err = String::new();
    let b = lparse::parse(WIDENED, &mut err).unwrap();
    let mut a = lparse::parse(WIDENED, &mut err).unwrap();
    a.cpu.vector = 16;
    a.vops = VOPS_ALL;
    a.cpu.vec_mulw = 0x707;
    let mut a0 = lparse::parse(WIDENED, &mut err).unwrap();
    a0.cpu.vector = 16;
    a0.vops = VOPS_ALL;
    a0.cpu.vec_mulw = 0;
    let none = Vector::<bool>::new();
    lrun::optimize(&mut a, &none, lopt::Config { inline: il::SPEED, loops: two });
    lrun::optimize(&mut a0, &none, lopt::Config { inline: il::SPEED, loops: two });
    let wants: [(str, str); 4] = [
        ("dot", "vmulw.s.v2i64"),
        ("sq", "vmulw.v2i64"),
        ("mix8", "vmulw.s.hi.v2i64"),
        ("wide4", "vmulw.s.v4i32"),
    ];
    for k in 0..4usize {
        let (f, want) = unsafe wants[k];
        let t = text_of(&a, f);
        assert(t.contains(want), t.as_str());
        let t0 = text_of(&a0, f);
        assert(!t0.contains("vmulw"), t0.as_str());
    }
    let tm = text_of(&a, "mixed");
    assert(!tm.contains("vmulw") && !tm.contains("mul.v"), tm.as_str());
    for n in 0..65u64 {
        let args: []u64 = [n];
        let want = run_value(&b, "drive", args);
        same_outcome(&b, &a, "drive", args, want, false);
        same_outcome(&b, &a0, "drive", args, want, false);
    }
}

// Sums into 4-byte lanes of products of two sign- or zero-extended bytes, of two sign-extended 2-byte values
// and of extended bytes and a constant vectorize as dot products (`vdot`) where the target computes them
// (`Package.vec_dot`, here without widening products); without them, no `vdot`. Each count runs as before.
const DOTS: str = M"(lir ptr 8
sym @dot8s fn global noinline
sym @dot8u fn global noinline
sym @dot16 fn global noinline
sym @dotk fn global noinline
sym @drive fn global
fn @dot8s
  sig (ptr, ptr, i64) -> i32
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 0
  jmp b1(v3, v5)
b1(v6: i64, v7: i32):
  v8 = icmp.ult v6, v2
  br v8, b2, b3
b2:
  v9 = ptradd v0, v6 * 1
  v10 = load.i8 v9 align 0
  v11 = sext.i32 v10
  v12 = ptradd v1, v6 * 1
  v13 = load.i8 v12 align 0
  v14 = sext.i32 v13
  v15 = mul.i32 v11, v14
  v16 = add.i32 v7, v15
  v17 = add.i64 v6, v4
  jmp b1(v17, v16)
b3:
  ret v7
fn @dot8u
  sig (ptr, ptr, i64) -> i32
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 0
  jmp b1(v3, v5)
b1(v6: i64, v7: i32):
  v8 = icmp.ult v6, v2
  br v8, b2, b3
b2:
  v9 = ptradd v0, v6 * 1
  v10 = load.i8 v9 align 0
  v11 = zext.i32 v10
  v12 = ptradd v1, v6 * 1
  v13 = load.i8 v12 align 0
  v14 = zext.i32 v13
  v15 = mul.i32 v11, v14
  v16 = add.i32 v7, v15
  v17 = add.i64 v6, v4
  jmp b1(v17, v16)
b3:
  ret v7
fn @dot16
  sig (ptr, ptr, i64) -> i32
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 0
  jmp b1(v3, v5)
b1(v6: i64, v7: i32):
  v8 = icmp.ult v6, v2
  br v8, b2, b3
b2:
  v9 = ptradd v0, v6 * 2
  v10 = load.i16 v9 align 0
  v11 = sext.i32 v10
  v12 = ptradd v1, v6 * 2
  v13 = load.i16 v12 align 0
  v14 = sext.i32 v13
  v15 = mul.i32 v11, v14
  v16 = add.i32 v7, v15
  v17 = add.i64 v6, v4
  jmp b1(v17, v16)
b3:
  ret v7
fn @dotk
  sig (ptr, ptr, i64) -> i32
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 0
  v6 = iconst.i32 -3
  jmp b1(v3, v5)
b1(v7: i64, v8: i32):
  v9 = icmp.ult v7, v2
  br v9, b2, b3
b2:
  v10 = ptradd v0, v7 * 1
  v11 = load.i8 v10 align 0
  v12 = sext.i32 v11
  v13 = mul.i32 v12, v6
  v14 = add.i32 v13, v8
  v15 = add.i64 v7, v4
  jmp b1(v15, v14)
b3:
  ret v8
fn @drive
  sig (i64) -> i64
  slot s0 size 512 align 8
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 64
  v5 = iconst.i64 -7046029254386353131
  v6 = iconst.i64 23
  jmp b1(v2, v0)
b1(v7: i64, v8: i64):
  v9 = icmp.ult v7, v4
  br v9, b2, b3
b2:
  v10 = mul.i64 v8, v5
  v11 = add.i64 v10, v7
  v12 = lshr.i64 v11, v6
  v13 = xor.i64 v11, v12
  v14 = ptradd v1, v7 * 8
  store v13, v14 align 3
  v15 = add.i64 v7, v3
  jmp b1(v15, v11)
b3:
  v16 = ptradd v1+256
  v17 = call.i32 @dot8s(v1, v16, v0) : (ptr, ptr, i64) -> i32
  v18 = call.i32 @dot8u(v1, v16, v0) : (ptr, ptr, i64) -> i32
  v19 = call.i32 @dot16(v1, v16, v0) : (ptr, ptr, i64) -> i32
  v20 = call.i32 @dotk(v16, v1, v0) : (ptr, ptr, i64) -> i32
  v21 = zext.i64 v17
  v22 = zext.i64 v18
  v23 = iconst.i64 32
  v24 = shl.i64 v22, v23
  v25 = xor.i64 v21, v24
  v26 = zext.i64 v19
  v27 = iconst.i64 17
  v28 = shl.i64 v26, v27
  v29 = xor.i64 v25, v28
  v30 = zext.i64 v20
  v31 = iconst.i64 7
  v32 = shl.i64 v30, v31
  v33 = add.i64 v29, v32
  ret v33
)";

@test
fn dot_product_sums_vectorize_as_vdot() {
    let two = lu::Budgets {
        peel: 0,
        partial: 0,
        version: 0,
        version_checks: u32::MAX,
        unswitch: 0,
        rotate: 0,
        vector: 2,
        interleave: 2,
        fin: 0,
    };
    let mut err = String::new();
    let q = lparse::parse(DOTS, &mut err);
    assert(q.is_some(), err.as_str());
    let b = q.unwrap();
    let mut a = lparse::parse(DOTS, &mut err).unwrap();
    a.cpu.vector = 16;
    a.vops = VOPS_ALL;
    a.cpu.vec_dot = 0x301;
    let mut a0 = lparse::parse(DOTS, &mut err).unwrap();
    a0.cpu.vector = 16;
    a0.vops = VOPS_ALL;
    a0.cpu.vec_mulw = 0x707;
    let none = Vector::<bool>::new();
    lrun::optimize(&mut a, &none, lopt::Config { inline: il::SPEED, loops: two });
    lrun::optimize(&mut a0, &none, lopt::Config { inline: il::SPEED, loops: two });
    let wants: [(str, str); 4] = [
        ("dot8s", "vdot.s.v4i32"),
        ("dot8u", "vdot.v4i32"),
        ("dot16", "vdot.s.v4i32"),
        ("dotk", "vdot.s.v4i32"),
    ];
    for k in 0..4usize {
        let (f, want) = unsafe wants[k];
        let t = text_of(&a, f);
        assert(t.contains(want) && !t.contains("vmulw"), t.as_str());
        let t0 = text_of(&a0, f);
        assert(!t0.contains("vdot"), t0.as_str());
    }
    for n in 0..65u64 {
        let args: []u64 = [n];
        let want = run_value(&b, "drive", args);
        same_outcome(&b, &a, "drive", args, want, false);
        same_outcome(&b, &a0, "drive", args, want, false);
    }
}

// Widening byte and i16 sums vectorize via `vdot` (`u8->u32` when `dot_sum` is set, `i8->i32` and `i16->i32`
// when signed `vec_dot` is set), with 8x interleaving for tiny single-reduction byte sums, while `u8->u32`
// without `dot_sum` keeps `vsumw`.
@test
fn widening_byte_and_i16_sums_vectorize_as_vdot() {
    let src = M"(lir ptr 8
sym @sum_u8 fn global noinline
sym @sum_i8 fn global noinline
sym @sum_i16 fn global noinline
sym @drive fn global
fn @sum_u8
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i32 0
  jmp b1(v2, v3)
b1(v4: i64, v5: i32):
  v6 = icmp.ult v4, v1
  br v6, b2, b3
b2:
  v7 = ptradd v0, v4 * 1
  v8 = load.i8 v7 align 1
  v9 = zext.i32 v8
  v10 = add.i32 v5, v9
  v11 = iconst.i64 1
  v12 = add.i64 v4, v11
  jmp b1(v12, v10)
b3:
  ret v5
fn @sum_i8
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i32 0
  jmp b1(v2, v3)
b1(v4: i64, v5: i32):
  v6 = icmp.ult v4, v1
  br v6, b2, b3
b2:
  v7 = ptradd v0, v4 * 1
  v8 = load.i8 v7 align 1
  v9 = sext.i32 v8
  v10 = add.i32 v5, v9
  v11 = iconst.i64 1
  v12 = add.i64 v4, v11
  jmp b1(v12, v10)
b3:
  ret v5
fn @sum_i16
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i32 0
  jmp b1(v2, v3)
b1(v4: i64, v5: i32):
  v6 = icmp.ult v4, v1
  br v6, b2, b3
b2:
  v7 = ptradd v0, v4 * 2
  v8 = load.i16 v7 align 2
  v9 = sext.i32 v8
  v10 = add.i32 v5, v9
  v11 = iconst.i64 1
  v12 = add.i64 v4, v11
  jmp b1(v12, v10)
b3:
  ret v5
fn @drive
  sig (i64) -> i64
  slot s0 size 320 align 8
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 0
  jmp b1(v2)
b1(v3: i64):
  v4 = icmp.ult v3, v0
  br v4, b2, b3
b2:
  v5 = iconst.i64 37
  v6 = mul.i64 v3, v5
  v7 = iconst.i64 13
  v8 = add.i64 v6, v7
  v9 = trunc.i8 v8
  v10 = ptradd v1, v3 * 1
  store v9, v10 align 1
  v11 = iconst.i64 1
  v12 = add.i64 v3, v11
  jmp b1(v12)
b3:
  v13 = call.i32 @sum_u8(v1, v0): (ptr, i64) -> i32
  v14 = call.i32 @sum_i8(v1, v0): (ptr, i64) -> i32
  v15 = iconst.i64 1
  v16 = lshr.i64 v0, v15
  v17 = call.i32 @sum_i16(v1, v16): (ptr, i64) -> i32
  v18 = add.i32 v13, v14
  v19 = add.i32 v18, v17
  v20 = zext.i64 v19
  ret v20
)";
    let four = lu::Budgets {
        peel: 0,
        partial: 0,
        version: 0,
        version_checks: u32::MAX,
        unswitch: 0,
        rotate: 0,
        vector: 4,
        interleave: 4,
        fin: 0,
    };
    let mut err = String::new();
    let qb = lparse::parse(src, &mut err);
    assert(qb.is_some(), err.as_str());
    let b = qb.unwrap();
    let mut a = lparse::parse(src, &mut err).unwrap();
    a.cpu.vector = 16;
    a.vops = VOPS_ALL;
    a.vec_accs = 8;
    a.cpu.vec_dot = 0x301;
    a.cpu.dot_sum = true;
    a.vec_sumw = 0x8CE;
    let mut a_no_dot_sum = lparse::parse(src, &mut err).unwrap();
    a_no_dot_sum.cpu.vector = 16;
    a_no_dot_sum.vops = VOPS_ALL;
    a_no_dot_sum.vec_accs = 8;
    a_no_dot_sum.cpu.vec_dot = 0x301;
    a_no_dot_sum.cpu.dot_sum = false;
    a_no_dot_sum.vec_sumw = 0x8;
    let none = Vector::<bool>::new();
    lrun::optimize(&mut a, &none, lopt::Config { inline: il::SPEED, loops: four });
    lrun::optimize(&mut a_no_dot_sum, &none, lopt::Config { inline: il::SPEED, loops: four });
    let tu = text_of(&a, "sum_u8");
    assert(tu.contains("vdot.v4i32") && !tu.contains("vsumw"), tu.as_str());
    // 8x interleaved vector loop + 1x epilogue = at least 8 vdot instructions.
    let mut cnt: u32 = 0;
    let mut pos: usize = 0;
    while pos + 10 <= tu.len() {
        if tu.as_str().slice(pos, pos + 10) == "vdot.v4i32" {
            cnt += 1;
            pos += 10;
        } else {
            pos += 1;
        }
    }
    assert(cnt >= 8, tu.as_str());
    let ts = text_of(&a, "sum_i8");
    assert(ts.contains("vdot.s.v4i32"), ts.as_str());
    let t16 = text_of(&a, "sum_i16");
    assert(t16.contains("vdot.s.v4i32"), t16.as_str());
    // Without `dot_sum`, `sum_u8` keeps `vsumw` (PSADBW on x86-64 without VNNI).
    let tu0 = text_of(&a_no_dot_sum, "sum_u8");
    assert(tu0.contains("vsumw") && !tu0.contains("vdot"), tu0.as_str());
    // `sum_i8` still uses `vdot.s.v4i32` even without `dot_sum`.
    let ts0 = text_of(&a_no_dot_sum, "sum_i8");
    assert(ts0.contains("vdot.s.v4i32"), ts0.as_str());
    for n in [0u64, 1, 7, 15, 16, 17, 31, 32, 63, 64, 127, 128, 129, 143, 144, 145, 255, 260] {
        let args: []u64 = [n];
        let want = run_value(&b, "drive", args);
        same_outcome(&b, &a, "drive", args, want, false);
        same_outcome(&b, &a_no_dot_sum, "drive", args, want, false);
    }
}

// 8-byte lanes multiply by a constant of one or two powers of 2 as shifts and an add or a subtraction
// (`mul_split`: 3 = 2 + 1, 2^62 - 8, 8): the targets have no 64-bit lane product. Each count runs as before.
@test
fn eight_byte_products_by_two_powers_vectorize() {
    let src = M"(lir ptr 8
sym @mk fn global noinline
sym @drive fn global
fn @mk
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 3
  v6 = iconst.i64 4611686018427387896
  v7 = iconst.i64 8
  jmp b1(v3)
b1(v8: i64):
  v9 = icmp.ult v8, v2
  br v9, b2, b3
b2:
  v10 = ptradd v1, v8 * 8
  v11 = load.i64 v10 align 3
  v12 = mul.i64 v11, v5
  v13 = mul.i64 v11, v6
  v14 = mul.i64 v11, v7
  v15 = xor.i64 v12, v13
  v16 = add.i64 v15, v14
  v17 = ptradd v0, v8 * 8
  store v16, v17 align 3
  v18 = add.i64 v8, v4
  jmp b1(v18)
b3:
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 1024 align 3
  slot s1 size 1024 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 128
  v6 = iconst.i64 -7046029254386353131
  jmp b1(v3)
b1(v7: i64):
  v8 = icmp.ult v7, v5
  br v8, b2, b3
b2:
  v9 = mul.i64 v7, v6
  v10 = ptradd v1, v7 * 8
  store v9, v10 align 3
  v11 = add.i64 v7, v4
  jmp b1(v11)
b3:
  call @mk(v2, v1, v0) : (ptr, ptr, i64) -> void
  v12 = iconst.i64 1000003
  jmp b4(v3, v3)
b4(v13: i64, v14: i64):
  v15 = icmp.ult v13, v0
  br v15, b5, b6
b5:
  v16 = ptradd v2, v13 * 8
  v17 = load.i64 v16 align 3
  v18 = mul.i64 v14, v12
  v19 = xor.i64 v18, v17
  v20 = add.i64 v13, v4
  jmp b4(v20, v19)
b6:
  ret v14
)";
    let (b, a) = optimized_for(src, VECTOR, 16, VOPS_ALL);
    let m = text_of(&a, "mk");
    assert(m.contains("shl.v2i64") && m.contains("sub.v2i64") && !m.contains("mul.v2i64"), m.as_str());
    let lens: [u64; 6] = [0, 1, 2, 5, 17, 128];
    for k in 0..6usize {
        let args: []u64 = [unsafe lens[k]];
        same_as(&b, &a, "drive", args);
    }
}

// A float to a narrower integer converts to the integer of its width (saturating, NaN 0), clamps to the
// narrow range by lane maximum and minimum, then cuts (`vconv`); f32 to i64 goes through f64. Out-of-range
// values, infinities and NaN saturate as the scalar loop's.
@test
fn floats_to_narrow_and_wide_integers_vectorize() {
    let src = M"(lir ptr 8
sym @cv fn global noinline
sym @drive fn global
fn @cv
  sig (ptr, ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: ptr, v3: i64):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  jmp b1(v4)
b1(v6: i64):
  v7 = icmp.ult v6, v3
  br v7, b2, b3
b2:
  v8 = ptradd v2, v6 * 4
  v9 = load.f32 v8 align 2
  v10 = fptosi.i8 v9
  v11 = ptradd v0, v6 * 1
  store v10, v11 align 0
  v12 = fptosi.i64 v9
  v13 = ptradd v1, v6 * 8
  store v12, v13 align 3
  v14 = add.i64 v6, v5
  jmp b1(v14)
b3:
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 512 align 3
  slot s1 size 128 align 3
  slot s2 size 1024 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i64 128
  v7 = iconst.i64 -7046029254386353131
  v8 = iconst.i64 40
  jmp b1(v4)
b1(v9: i64):
  v10 = icmp.ult v9, v6
  br v10, b2, b3
b2:
  v11 = mul.i64 v9, v7
  v12 = ashr.i64 v11, v8
  v13 = sitofp.f32 v12
  v14 = ptradd v1, v9 * 4
  store v13, v14 align 2
  v15 = add.i64 v9, v5
  jmp b1(v15)
b3:
  v16 = fconst.f32 0x7fc00000
  store v16, v1+8 align 2
  v17 = fconst.f32 0x7f800000
  store v17, v1+12 align 2
  v18 = fconst.f32 0xff800000
  store v18, v1+20 align 2
  call @cv(v2, v3, v1, v0) : (ptr, ptr, ptr, i64) -> void
  v19 = iconst.i64 1000003
  jmp b4(v4, v4)
b4(v20: i64, v21: i64):
  v22 = icmp.ult v20, v0
  br v22, b5, b6
b5:
  v23 = ptradd v2, v20 * 1
  v24 = load.i8 v23 align 0
  v25 = sext.i64 v24
  v26 = ptradd v3, v20 * 8
  v27 = load.i64 v26 align 3
  v28 = mul.i64 v21, v19
  v29 = xor.i64 v28, v25
  v30 = mul.i64 v29, v19
  v31 = xor.i64 v30, v27
  v32 = add.i64 v20, v5
  jmp b4(v32, v31)
b6:
  ret v21
)";
    let (b, a) = optimized_for(src, VECTOR, 16, VOPS_ALL);
    let c = text_of(&a, "cv");
    assert(
        c.contains("fptosi.v4i32") && c.contains("vop.max.s.v4i32") && c.contains("vop.min.s.v4i32") && c.contains(
            "fpext.v2f64",
        ) && !c.contains("slotaddr"),
        c.as_str(),
    );
    let lens: [u64; 6] = [0, 1, 6, 16, 33, 128];
    for k in 0..6usize {
        let args: []u64 = [unsafe lens[k]];
        same_as(&b, &a, "drive", args);
    }
}

// A checked sum or difference saturated on its overflow flag (`select(ovf, bound, r)` of `addo`, `subo`)
// is a saturating lane operation (`sat_ovf`): unsigned, the bound all ones or 0; signed, MAX or MIN by the
// second operand's sign (`(b >>s 15) ^ MAX`). Each count runs as before.
@test
fn checked_operations_saturated_on_overflow_vectorize() {
    let src = M"(lir ptr 8
sym @sat fn global noinline
sym @drive fn global
fn @sat
  sig (ptr, ptr, ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: ptr, v3: ptr, v4: i64):
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  v7 = iconst.i16 15
  v8 = iconst.i16 32767
  v9 = iconst.i16 0
  jmp b1(v5)
b1(v10: i64):
  v11 = icmp.ult v10, v4
  br v11, b2, b3
b2:
  v12 = ptradd v2, v10 * 2
  v13 = load.i16 v12 align 1
  v14 = ptradd v3, v10 * 2
  v15 = load.i16 v14 align 1
  v16 = ashr.i16 v15, v7
  v17 = xor.i16 v16, v8
  v18, v19 = addo.s.i16 v13, v15
  v20 = select.i16 v19, v17, v18
  v21 = ptradd v0, v10 * 2
  store v20, v21 align 1
  v22, v23 = subo.u.i16 v13, v15
  v24 = select.i16 v23, v9, v22
  v25 = ptradd v1, v10 * 2
  store v24, v25 align 1
  v26 = add.i64 v10, v6
  jmp b1(v26)
b3:
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 256 align 3
  slot s1 size 256 align 3
  slot s2 size 256 align 3
  slot s3 size 256 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = slotaddr s3
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  v7 = iconst.i64 128
  v8 = iconst.i64 -7046029254386353131
  v9 = iconst.i64 48
  jmp b1(v5)
b1(v10: i64):
  v11 = icmp.ult v10, v7
  br v11, b2, b3
b2:
  v12 = mul.i64 v10, v8
  v13 = trunc.i16 v12
  v14 = lshr.i64 v12, v9
  v15 = trunc.i16 v14
  v16 = ptradd v3, v10 * 2
  store v13, v16 align 1
  v17 = ptradd v4, v10 * 2
  store v15, v17 align 1
  v18 = add.i64 v10, v6
  jmp b1(v18)
b3:
  call @sat(v1, v2, v3, v4, v0) : (ptr, ptr, ptr, ptr, i64) -> void
  v19 = iconst.i64 1000003
  jmp b4(v5, v5)
b4(v20: i64, v21: i64):
  v22 = icmp.ult v20, v0
  br v22, b5, b6
b5:
  v23 = ptradd v1, v20 * 2
  v24 = load.i16 v23 align 1
  v25 = sext.i64 v24
  v26 = ptradd v2, v20 * 2
  v27 = load.i16 v26 align 1
  v28 = zext.i64 v27
  v29 = mul.i64 v21, v19
  v30 = xor.i64 v29, v25
  v31 = mul.i64 v30, v19
  v32 = xor.i64 v31, v28
  v33 = add.i64 v20, v6
  jmp b4(v33, v32)
b6:
  ret v21
)";
    let (b, a) = optimized_for(src, VECTOR, 16, VOPS_ALL);
    let s = text_of(&a, "sat");
    assert(s.contains("vop.saturating_add.s.v8i16") && s.contains("vop.saturating_sub.v8i16"), s.as_str());
    let lens: [u64; 6] = [0, 1, 7, 16, 33, 128];
    for k in 0..6usize {
        let args: []u64 = [unsafe lens[k]];
        same_as(&b, &a, "drive", args);
    }
}

// A 64-bit product by a constant of more than two powers of 2 vectorizes in 32-byte vectors of its 32-bit
// lanes' products (`mul_by_halves`): by 11 (a low word alone), by 11 << 32 (a high word alone) and by
// 0x9E3779B97F4A7C15 (both). Each count runs as before; in 16-byte vectors such a product alone costs more
// than its scalar iterations.
@test
fn eight_byte_products_by_any_constant_vectorize() {
    let src = M"(lir ptr 8
sym @mk fn global noinline
sym @drive fn global
fn @mk
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 11
  v6 = iconst.i64 47244640256
  v7 = iconst.i64 -7046029254386353131
  jmp b1(v3)
b1(v8: i64):
  v9 = icmp.ult v8, v2
  br v9, b2, b3
b2:
  v10 = ptradd v1, v8 * 8
  v11 = load.i64 v10 align 3
  v12 = mul.i64 v11, v5
  v13 = mul.i64 v11, v6
  v14 = mul.i64 v11, v7
  v15 = xor.i64 v12, v13
  v16 = add.i64 v15, v14
  v17 = ptradd v0, v8 * 8
  store v16, v17 align 3
  v18 = add.i64 v8, v4
  jmp b1(v18)
b3:
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 1024 align 3
  slot s1 size 1024 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 128
  v6 = iconst.i64 -4658895280553007687
  jmp b1(v3, v3)
b1(v7: i64, v8: i64):
  v9 = icmp.ult v7, v5
  br v9, b2, b3
b2:
  v10 = add.i64 v8, v6
  v11 = ptradd v1, v7 * 8
  store v10, v11 align 3
  v12 = add.i64 v7, v4
  v13 = mul.i64 v10, v6
  jmp b1(v12, v13)
b3:
  call @mk(v2, v1, v0) : (ptr, ptr, i64) -> void
  v14 = iconst.i64 1000003
  jmp b4(v3, v3)
b4(v15: i64, v16: i64):
  v17 = icmp.ult v15, v0
  br v17, b5, b6
b5:
  v18 = ptradd v2, v15 * 8
  v19 = load.i64 v18 align 3
  v20 = mul.i64 v16, v14
  v21 = xor.i64 v20, v19
  v22 = add.i64 v15, v4
  jmp b4(v22, v21)
b6:
  ret v16
)";
    let (b, a) = optimized_for(src, VECTOR, 32, VOPS_ALL);
    let m = text_of(&a, "mk");
    assert(m.contains("mulhu.v8i32") && m.contains("mul.v8i32") && m.contains("shl.v4i64"), m.as_str());
    let lens: [u64; 7] = [0, 1, 3, 4, 9, 64, 127];
    for k in 0..7usize {
        let args: []u64 = [unsafe lens[k]];
        same_as(&b, &a, "drive", args);
    }
    let (_, n) = optimized_for(src, VECTOR, 16, VOPS_ALL);
    let s = text_of(&n, "mk");
    assert(!s.contains("mulhu.v4i32"), s.as_str());
}

// Pairs of elements whose even one is one operation of two inputs' even elements and whose odd one another
// of their odd ones (`o[2i] = a[2i] - b[2i]`, `o[2i + 1] = a[2i + 1] + b[2i + 1]`) vectorize as both
// operations of the inputs' vectors, the lanes chosen by a constant mask (`vsel`), not as the even and
// odd lanes split and zipped again; a pair of one operation is that operation alone; a pair whose odd
// element reads other inputs keeps the split. Each runs as before, of 0 to 64 pairs.
const ALTERNATE: str = M"(lir ptr 8
sym @as fn global noinline
sym @asf fn global noinline
sym @same fn global noinline
sym @cross fn global noinline
sym @fill fn global noinline
sym @drive fn global
fn @as
  sig (ptr, ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: ptr, v3: i64):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  jmp b1(v4)
b1(v6: i64):
  v7 = icmp.ult v6, v3
  br v7, b2, b3
b2:
  v8 = ptradd v1, v6 * 8
  v9 = load.i32 v8 align 2
  v10 = load.i32 v8+4 align 2
  v11 = ptradd v2, v6 * 8
  v12 = load.i32 v11 align 2
  v13 = load.i32 v11+4 align 2
  v14 = sub.i32 v9, v12
  v15 = add.i32 v10, v13
  v16 = ptradd v0, v6 * 8
  store v14, v16 align 2
  store v15, v16+4 align 2
  v17 = add.i64 v6, v5
  jmp b1(v17)
b3:
  ret
fn @asf
  sig (ptr, ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: ptr, v3: i64):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  jmp b1(v4)
b1(v6: i64):
  v7 = icmp.ult v6, v3
  br v7, b2, b3
b2:
  v8 = ptradd v1, v6 * 16
  v9 = load.f64 v8 align 3
  v10 = load.f64 v8+8 align 3
  v11 = ptradd v2, v6 * 16
  v12 = load.f64 v11 align 3
  v13 = load.f64 v11+8 align 3
  v14 = fsub.f64 v9, v12
  v15 = fadd.f64 v10, v13
  v16 = ptradd v0, v6 * 16
  store v14, v16 align 3
  store v15, v16+8 align 3
  v17 = add.i64 v6, v5
  jmp b1(v17)
b3:
  ret
fn @same
  sig (ptr, ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: ptr, v3: i64):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  jmp b1(v4)
b1(v6: i64):
  v7 = icmp.ult v6, v3
  br v7, b2, b3
b2:
  v8 = ptradd v1, v6 * 8
  v9 = load.i32 v8 align 2
  v10 = load.i32 v8+4 align 2
  v11 = ptradd v2, v6 * 8
  v12 = load.i32 v11 align 2
  v13 = load.i32 v11+4 align 2
  v14 = xor.i32 v9, v12
  v15 = xor.i32 v10, v13
  v16 = ptradd v0, v6 * 8
  store v14, v16 align 2
  store v15, v16+4 align 2
  v17 = add.i64 v6, v5
  jmp b1(v17)
b3:
  ret
fn @cross
  sig (ptr, ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: ptr, v3: i64):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  jmp b1(v4)
b1(v6: i64):
  v7 = icmp.ult v6, v3
  br v7, b2, b3
b2:
  v8 = ptradd v1, v6 * 8
  v9 = load.i32 v8 align 2
  v10 = load.i32 v8+4 align 2
  v11 = ptradd v2, v6 * 8
  v12 = load.i32 v11 align 2
  v13 = load.i32 v11+4 align 2
  v14 = sub.i32 v9, v12
  v15 = add.i32 v10, v9
  v16 = ptradd v0, v6 * 8
  store v14, v16 align 2
  store v15, v16+4 align 2
  v17 = add.i64 v6, v5
  jmp b1(v17)
b3:
  ret
fn @fill
  sig (ptr, i64, i32) -> void
b0(v0: ptr, v1: i64, v2: i32):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 -7
  jmp b1(v3)
b1(v6: i64):
  v7 = icmp.ult v6, v1
  br v7, b2, b3
b2:
  v8 = trunc.i32 v6
  v9 = mul.i32 v8, v2
  v10 = xor.i32 v9, v5
  v11 = ptradd v0, v6 * 4
  store v10, v11 align 2
  v12 = add.i64 v6, v4
  jmp b1(v12)
b3:
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 1024 align 3
  slot s1 size 1024 align 3
  slot s2 size 1024 align 3
  slot s3 size 1024 align 3
  slot s4 size 2048 align 3
  slot s5 size 2048 align 3
  slot s6 size 2048 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = slotaddr s3
  v5 = slotaddr s4
  v6 = slotaddr s5
  v7 = slotaddr s6
  v8 = iconst.i64 256
  v9 = iconst.i32 1000003
  v10 = iconst.i32 -77777
  call @fill(v1, v8, v9) : (ptr, i64, i32) -> void
  call @fill(v2, v8, v10) : (ptr, i64, i32) -> void
  v11 = iconst.i64 0
  v12 = iconst.i64 1
  jmp b1(v11)
b1(v13: i64):
  v14 = icmp.ult v13, v8
  br v14, b2, b3
b2:
  v15 = ptradd v1, v13 * 4
  v16 = load.i32 v15 align 2
  v17 = sitofp.f64 v16
  v18 = ptradd v5, v13 * 8
  store v17, v18 align 3
  v19 = ptradd v2, v13 * 4
  v20 = load.i32 v19 align 2
  v21 = sitofp.f64 v20
  v22 = ptradd v6, v13 * 8
  store v21, v22 align 3
  v23 = add.i64 v13, v12
  jmp b1(v23)
b3:
  call @as(v3, v1, v2, v0) : (ptr, ptr, ptr, i64) -> void
  call @same(v4, v1, v2, v0) : (ptr, ptr, ptr, i64) -> void
  call @asf(v5, v5, v6, v0) : (ptr, ptr, ptr, i64) -> void
  call @cross(v7, v1, v2, v0) : (ptr, ptr, ptr, i64) -> void
  jmp b4(v11, v11)
b4(v24: i64, v25: i64):
  v26 = icmp.ult v24, v8
  br v26, b5, b6
b5:
  v27 = ptradd v3, v24 * 4
  v28 = load.i32 v27 align 2
  v29 = ptradd v4, v24 * 4
  v30 = load.i32 v29 align 2
  v31 = ptradd v5, v24 * 8
  v32 = load.i64 v31 align 3
  v33 = ptradd v7, v24 * 4
  v34 = load.i32 v33 align 2
  v35 = sext.i64 v28
  v36 = mul.i64 v25, v8
  v37 = add.i64 v36, v35
  v38 = sext.i64 v30
  v39 = xor.i64 v37, v38
  v40 = add.i64 v39, v32
  v41 = sext.i64 v34
  v42 = sub.i64 v40, v41
  v43 = add.i64 v24, v12
  jmp b4(v43, v42)
b6:
  ret v25
)";

@test
fn alternating_pairs_vectorize_as_both_operations_and_a_select() {
    let (b, a) = optimized(ALTERNATE, VECTOR);
    let ta = text_of(&a, "as");
    assert(
        ta.contains("vsel.v4i32") && ta.contains("sub.v4i32") && ta.contains("add.v4i32") && !ta.contains("vunzip") && !ta.contains(
            "vzip",
        ),
        ta.as_str(),
    );
    let tf = text_of(&a, "asf");
    assert(
        tf.contains("vsel.v2f64") && tf.contains("fsub.v2f64") && !tf.contains("vunzip") && !tf.contains("vzip"),
        tf.as_str(),
    );
    let ts = text_of(&a, "same");
    assert(ts.contains("xor.v4i32") && !ts.contains("vsel") && !ts.contains("vunzip"), ts.as_str());
    let tc = text_of(&a, "cross");
    assert(!tc.contains("vsel"), tc.as_str());
    for n in 0..65u64 {
        let args: []u64 = [n];
        same_as(&b, &a, "drive", args);
    }
}

// A float minimumNumber and maximumNumber as the lowering makes them for each target (`lir::lower`
// `min_num`): arm64's of the operands quieted (each one's `vop.max.num` with itself), x86-64's of the first
// quieted (its sum with -0.0), wasm32's own. An accumulator that starts as a number stays one in every
// iteration (`lir::opt` `fclass`): its quieting goes, a lane's quieting is one for both operations, and
// the operation takes the number first (`.number`). One that starts as a loaded value keeps the
// operations. The evaluator's values stay, over NaNs of both kinds and both zeros.
const MIN_NUMS: str = M"(lir ptr 8
sym @x data global
sym @quiet fn global
sym @quiet_any fn global
sym @first fn global
sym @first_any fn global
sym @exact fn global
sym @exact_any fn global
fn @quiet
  sig (i64) -> i64
b0(v0: i64):
  v1 = symaddr @x
  v2 = fconst.f32 0x7f800000
  v3 = splat.v4f32 v2
  v4 = fconst.f32 0xff800000
  v5 = splat.v4f32 v4
  v6 = iconst.i64 0
  v7 = iconst.i64 4
  v8 = wconst.v4f32 0x8000000080000000, 0x8000000080000000
  v9 = icmp.eq v0, v6
  br v9, b2(v3, v5), b1(v6, v3, v5)
b1(v10: i64, v11: v4f32, v12: v4f32):
  v13 = ptradd v1, v10 * 4
  v14 = load.v4f32 v13 align 0
  v15 = vop.max.num.v4f32 (v11, v11)
  v16 = vop.max.num.v4f32 (v14, v14)
  v17 = vop.min.num.first.v4f32 (v15, v16)
  v18 = vop.max.num.v4f32 (v12, v12)
  v19 = vop.max.num.v4f32 (v14, v14)
  v20 = vop.max.num.first.v4f32 (v18, v19)
  v21 = add.i64 v10, v7
  v22 = icmp.ult v21, v0
  br v22, b1(v21, v17, v20), b2(v17, v20)
b2(v23: v4f32, v24: v4f32):
  v25 = bitcast.v2i64 v23
  v26 = bitcast.v2i64 v24
  v27 = vextract.0.i64 v25
  v28 = vextract.1.i64 v25
  v29 = vextract.0.i64 v26
  v30 = vextract.1.i64 v26
  v31 = iconst.i64 31
  v32 = mul.i64 v27, v31
  v33 = add.i64 v32, v28
  v34 = mul.i64 v33, v31
  v35 = add.i64 v34, v29
  v36 = mul.i64 v35, v31
  v37 = add.i64 v36, v30
  ret v37
fn @quiet_any
  sig (i64) -> i64
b0(v0: i64):
  v1 = symaddr @x
  v2 = iconst.i64 0
  v3 = load.v4f32 v1+48 align 0
  v4 = iconst.i64 0
  v5 = load.v4f32 v1+32 align 0
  v6 = iconst.i64 0
  v7 = iconst.i64 4
  v8 = wconst.v4f32 0x8000000080000000, 0x8000000080000000
  v9 = icmp.eq v0, v6
  br v9, b2(v3, v5), b1(v6, v3, v5)
b1(v10: i64, v11: v4f32, v12: v4f32):
  v13 = ptradd v1, v10 * 4
  v14 = load.v4f32 v13 align 0
  v15 = vop.max.num.v4f32 (v11, v11)
  v16 = vop.max.num.v4f32 (v14, v14)
  v17 = vop.min.num.first.v4f32 (v15, v16)
  v18 = vop.max.num.v4f32 (v12, v12)
  v19 = vop.max.num.v4f32 (v14, v14)
  v20 = vop.max.num.first.v4f32 (v18, v19)
  v21 = add.i64 v10, v7
  v22 = icmp.ult v21, v0
  br v22, b1(v21, v17, v20), b2(v17, v20)
b2(v23: v4f32, v24: v4f32):
  v25 = bitcast.v2i64 v23
  v26 = bitcast.v2i64 v24
  v27 = vextract.0.i64 v25
  v28 = vextract.1.i64 v25
  v29 = vextract.0.i64 v26
  v30 = vextract.1.i64 v26
  v31 = iconst.i64 31
  v32 = mul.i64 v27, v31
  v33 = add.i64 v32, v28
  v34 = mul.i64 v33, v31
  v35 = add.i64 v34, v29
  v36 = mul.i64 v35, v31
  v37 = add.i64 v36, v30
  ret v37
fn @first
  sig (i64) -> i64
b0(v0: i64):
  v1 = symaddr @x
  v2 = fconst.f32 0x7f800000
  v3 = splat.v4f32 v2
  v4 = fconst.f32 0xff800000
  v5 = splat.v4f32 v4
  v6 = iconst.i64 0
  v7 = iconst.i64 4
  v8 = wconst.v4f32 0x8000000080000000, 0x8000000080000000
  v9 = icmp.eq v0, v6
  br v9, b2(v3, v5), b1(v6, v3, v5)
b1(v10: i64, v11: v4f32, v12: v4f32):
  v13 = ptradd v1, v10 * 4
  v14 = load.v4f32 v13 align 0
  v15 = fadd.v4f32 v11, v8
  v16 = iconst.i64 0
  v17 = vop.min.num.first.v4f32 (v15, v14)
  v18 = fadd.v4f32 v12, v8
  v19 = iconst.i64 0
  v20 = vop.max.num.first.v4f32 (v18, v14)
  v21 = add.i64 v10, v7
  v22 = icmp.ult v21, v0
  br v22, b1(v21, v17, v20), b2(v17, v20)
b2(v23: v4f32, v24: v4f32):
  v25 = bitcast.v2i64 v23
  v26 = bitcast.v2i64 v24
  v27 = vextract.0.i64 v25
  v28 = vextract.1.i64 v25
  v29 = vextract.0.i64 v26
  v30 = vextract.1.i64 v26
  v31 = iconst.i64 31
  v32 = mul.i64 v27, v31
  v33 = add.i64 v32, v28
  v34 = mul.i64 v33, v31
  v35 = add.i64 v34, v29
  v36 = mul.i64 v35, v31
  v37 = add.i64 v36, v30
  ret v37
fn @first_any
  sig (i64) -> i64
b0(v0: i64):
  v1 = symaddr @x
  v2 = iconst.i64 0
  v3 = load.v4f32 v1+48 align 0
  v4 = iconst.i64 0
  v5 = load.v4f32 v1+32 align 0
  v6 = iconst.i64 0
  v7 = iconst.i64 4
  v8 = wconst.v4f32 0x8000000080000000, 0x8000000080000000
  v9 = icmp.eq v0, v6
  br v9, b2(v3, v5), b1(v6, v3, v5)
b1(v10: i64, v11: v4f32, v12: v4f32):
  v13 = ptradd v1, v10 * 4
  v14 = load.v4f32 v13 align 0
  v15 = fadd.v4f32 v11, v8
  v16 = iconst.i64 0
  v17 = vop.min.num.first.v4f32 (v15, v14)
  v18 = fadd.v4f32 v12, v8
  v19 = iconst.i64 0
  v20 = vop.max.num.first.v4f32 (v18, v14)
  v21 = add.i64 v10, v7
  v22 = icmp.ult v21, v0
  br v22, b1(v21, v17, v20), b2(v17, v20)
b2(v23: v4f32, v24: v4f32):
  v25 = bitcast.v2i64 v23
  v26 = bitcast.v2i64 v24
  v27 = vextract.0.i64 v25
  v28 = vextract.1.i64 v25
  v29 = vextract.0.i64 v26
  v30 = vextract.1.i64 v26
  v31 = iconst.i64 31
  v32 = mul.i64 v27, v31
  v33 = add.i64 v32, v28
  v34 = mul.i64 v33, v31
  v35 = add.i64 v34, v29
  v36 = mul.i64 v35, v31
  v37 = add.i64 v36, v30
  ret v37
fn @exact
  sig (i64) -> i64
b0(v0: i64):
  v1 = symaddr @x
  v2 = fconst.f32 0x7f800000
  v3 = splat.v4f32 v2
  v4 = fconst.f32 0xff800000
  v5 = splat.v4f32 v4
  v6 = iconst.i64 0
  v7 = iconst.i64 4
  v8 = wconst.v4f32 0x8000000080000000, 0x8000000080000000
  v9 = icmp.eq v0, v6
  br v9, b2(v3, v5), b1(v6, v3, v5)
b1(v10: i64, v11: v4f32, v12: v4f32):
  v13 = ptradd v1, v10 * 4
  v14 = load.v4f32 v13 align 0
  v15 = iconst.i64 0
  v16 = iconst.i64 0
  v17 = vop.min.v4f32 (v11, v14)
  v18 = iconst.i64 0
  v19 = iconst.i64 0
  v20 = vop.max.v4f32 (v14, v12)
  v21 = add.i64 v10, v7
  v22 = icmp.ult v21, v0
  br v22, b1(v21, v17, v20), b2(v17, v20)
b2(v23: v4f32, v24: v4f32):
  v25 = bitcast.v2i64 v23
  v26 = bitcast.v2i64 v24
  v27 = vextract.0.i64 v25
  v28 = vextract.1.i64 v25
  v29 = vextract.0.i64 v26
  v30 = vextract.1.i64 v26
  v31 = iconst.i64 31
  v32 = mul.i64 v27, v31
  v33 = add.i64 v32, v28
  v34 = mul.i64 v33, v31
  v35 = add.i64 v34, v29
  v36 = mul.i64 v35, v31
  v37 = add.i64 v36, v30
  ret v37
fn @exact_any
  sig (i64) -> i64
b0(v0: i64):
  v1 = symaddr @x
  v2 = iconst.i64 0
  v3 = load.v4f32 v1+48 align 0
  v4 = iconst.i64 0
  v5 = load.v4f32 v1+32 align 0
  v6 = iconst.i64 0
  v7 = iconst.i64 4
  v8 = wconst.v4f32 0x8000000080000000, 0x8000000080000000
  v9 = icmp.eq v0, v6
  br v9, b2(v3, v5), b1(v6, v3, v5)
b1(v10: i64, v11: v4f32, v12: v4f32):
  v13 = ptradd v1, v10 * 4
  v14 = load.v4f32 v13 align 0
  v15 = iconst.i64 0
  v16 = iconst.i64 0
  v17 = vop.min.v4f32 (v11, v14)
  v18 = iconst.i64 0
  v19 = iconst.i64 0
  v20 = vop.max.v4f32 (v14, v12)
  v21 = add.i64 v10, v7
  v22 = icmp.ult v21, v0
  br v22, b1(v21, v17, v20), b2(v17, v20)
b2(v23: v4f32, v24: v4f32):
  v25 = bitcast.v2i64 v23
  v26 = bitcast.v2i64 v24
  v27 = vextract.0.i64 v25
  v28 = vextract.1.i64 v25
  v29 = vextract.0.i64 v26
  v30 = vextract.1.i64 v26
  v31 = iconst.i64 31
  v32 = mul.i64 v27, v31
  v33 = add.i64 v32, v28
  v34 = mul.i64 v33, v31
  v35 = add.i64 v34, v29
  v36 = mul.i64 v35, v31
  v37 = add.i64 v36, v30
  ret v37
data @x size 64 align 4 bytes 0000803f00000080000000000000c07f0100807f000080c00000004000000041000010c1000040400000807f000080ff0000a040000080bf2300a07f5604c07f
)";

@test
fn a_minimum_number_of_a_number_keeps_no_quieting() {
    let (b, aq) = optimized_min(MIN_NUMS, NO_LOOPS, 16, VOPS_ALL, 8, false, VMIN_QUIET);
    let (_, an) = optimized_min(MIN_NUMS, NO_LOOPS, 16, VOPS_ALL, 8, false, VMIN_NUM);
    let (_, ae) = optimized_min(MIN_NUMS, NO_LOOPS, 16, VOPS_ALL, 8, false, VMIN_EXACT);
    let q = text_of(&aq, "quiet");
    assert_eq(count(&q, "vop.max.num.v4f32"), 1);
    assert(q.contains("vop.min.num.number.first.v4f32") && q.contains("vop.max.num.number.first.v4f32"), q.as_str());
    let qa = text_of(&aq, "quiet_any");
    assert(count(&qa, "vop.max.num.v4f32") == 3 && !qa.contains(".number"), qa.as_str());
    let f = text_of(&an, "first");
    assert(!f.contains("fadd") && count(&f, ".num.number.first.v4f32") == 2, f.as_str());
    let fa = text_of(&an, "first_any");
    assert(count(&fa, "fadd.v4f32") == 2 && !fa.contains(".number"), fa.as_str());
    // The number operand goes first, also from the second place.
    let e = text_of(&ae, "exact");
    assert(count(&e, ".number.v4f32") == 2, e.as_str());
    let ea = text_of(&ae, "exact_any");
    assert(!ea.contains(".number"), ea.as_str());
    for name in ["quiet", "quiet_any", "first", "first_any", "exact", "exact_any"] {
        for n in [0u64, 4, 8, 12, 16] {
            let args: []u64 = [n];
            let want = run_value(&b, name, args);
            same_outcome(&b, &aq, name, args, want, false);
            same_outcome(&b, &an, name, args, want, false);
            same_outcome(&b, &ae, name, args, want, false);
        }
    }
    // Each form gives the minimumNumber's bits.
    for n in [0u64, 4, 8, 12, 16] {
        let args: []u64 = [n];
        assert_eq(run_value(&b, "quiet", args), run_value(&b, "exact", args));
        assert_eq(run_value(&b, "first", args), run_value(&b, "exact", args));
    }
}

// A body compiled for more processor features than the build's holds its own facts (`Body.cpu`, the
// text's `cpu` line): its 32-byte vectors stay whole where the build's bodies split theirs into 16-byte
// parts, and only a caller with those facts inlines a copy of it. A function that chooses its run-time
// copies before its own code (`lir::inline::dispatch_of`) runs that code for the build's features: the
// copy of a callee with such a choice takes the callee's own code alone (`strip_checks`), where a plain
// caller keeps the choice. A body that reads the level and branches on another value (`odd`: a call's
// result) holds no choice. A body of the build's features with a wider vector gives its callers its form
// before the split into parts.
const LEVELS: str = M"(lir ptr 8
sym @__sc_simd_lv data global
sym @flag fn global
sym @odd fn global
sym @whole fn global
sym @halves fn global
sym @leaf__fs fn global
sym @top__fs fn global
sym @leaf fn global
sym @top fn global
sym @plain fn global
sym @wide fn global
sym @same fn global
sym @base fn global
sym @parts fn global
fn @leaf
  sig (i64) -> i64
b0(v0: i64):
  v1 = symaddr @__sc_simd_lv
  v2 = aload.i8 v1 relaxed
  v3 = iconst.i8 1
  v4 = icmp.uge v2, v3
  br v4, b1, b2
b1:
  v5 = call.i64 @leaf__fs(v0) : (i64) -> i64
  ret v5
b2:
  v6 = iconst.i64 3
  v7 = add.i64 v0, v6
  ret v7
fn @top
  sig (i64) -> i64
b0(v0: i64):
  v1 = symaddr @__sc_simd_lv
  v2 = aload.i8 v1 relaxed
  v3 = iconst.i8 1
  v4 = icmp.uge v2, v3
  br v4, b1, b2
b1:
  v5 = call.i64 @top__fs(v0) : (i64) -> i64
  ret v5
b2:
  v6 = call.i64 @leaf(v0) : (i64) -> i64
  v7 = mul.i64 v6, v6
  ret v7
fn @plain
  sig (i64) -> i64
b0(v0: i64):
  v1 = call.i64 @leaf(v0) : (i64) -> i64
  v2 = mul.i64 v1, v1
  ret v2
fn @wide
  sig (ptr, ptr) -> void
  cpu 32 917504 9 1028 0 319 1
b0(v0: ptr, v1: ptr):
  v2 = load.v8f32 v0 align 0
  v3 = load.v8f32 v1 align 0
  v4 = fadd.v8f32 v2, v3
  store v4, v1 align 0
  ret
fn @same
  sig (ptr, ptr) -> void
  cpu 32 917504 9 1028 0 319 1
b0(v0: ptr, v1: ptr):
  call @wide(v0, v1) : (ptr, ptr) -> void
  ret
fn @base
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  call @wide(v0, v1) : (ptr, ptr) -> void
  ret
fn @parts
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v8f32 v0 align 0
  v3 = load.v8f32 v1 align 0
  v4 = fadd.v8f32 v2, v3
  store v4, v1 align 0
  ret
fn @whole
  sig (ptr, ptr) -> void
  cpu 32 921351 9 1799 0 319 1
b0(v0: ptr, v1: ptr):
  call @parts(v0, v1) : (ptr, ptr) -> void
  ret
fn @halves
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  call @parts(v0, v1) : (ptr, ptr) -> void
  ret
fn @odd
  sig (i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64, v6: i64, v7: i64, v8: i64, v9: i64, v10: i64, v11: i64):
  v12 = symaddr @__sc_simd_lv
  v13 = aload.i8 v12 relaxed
  v14 = call.i8 @flag(v0, v1) : (i64, i64) -> i8
  br v14, b1, b2
b1:
  v15 = call.i64 @leaf(v0) : (i64) -> i64
  ret v15
b2:
  v16 = zext.i64 v13
  ret v16
data @__sc_simd_lv size 1 align 0
)";

@test
fn a_body_for_more_features_keeps_its_registers_and_its_callers() {
    let (_, a) = optimized(LEVELS, NO_LOOPS);
    let w = text_of(&a, "wide");
    assert(w.contains("cpu 32 917504 9 1028 0 319 1") && w.contains("fadd.v8f32") && !w.contains("v4f32"), w.as_str());
    let s = text_of(&a, "same");
    assert(s.contains("cpu 32") && s.contains("fadd.v8f32") && !s.contains("call"), s.as_str());
    let b = text_of(&a, "base");
    assert(b.contains("call @wide") && !b.contains("cpu") && !b.contains("fadd"), b.as_str());
    let p = text_of(&a, "parts");
    assert(!p.contains("v8f32") && p.contains("fadd.v4f32") && !p.contains("cpu"), p.as_str());
    // Its callers inline its form before the split (`Package.vec_max`): whole in 32-byte registers (of
    // facts that hold the build's, `Cpu::within`), in parts in the build's.
    let h = text_of(&a, "whole");
    assert(h.contains("fadd.v8f32") && !h.contains("v4f32") && !h.contains("call"), h.as_str());
    let l = text_of(&a, "halves");
    assert(!l.contains("v8f32") && l.contains("fadd.v4f32") && !l.contains("call"), l.as_str());
    // The choice of the caller alone; the callee's own code after it.
    let t = text_of(&a, "top");
    assert(t.contains("@top__fs") && !t.contains("@leaf") && t.contains("mul.i64"), t.as_str());
    assert_eq(count(&t, "aload"), 1);
    let q = text_of(&a, "plain");
    assert(q.contains("aload") && q.contains("@leaf__fs"), q.as_str());
    let o = text_of(&a, "odd");
    assert(o.contains("aload") && o.contains("call.i8 @flag"), o.as_str());
}

// Blocked split-16 widening reductions (`VDR_HALF16`, `u32 -> u64`) on targets lacking native
// `O_VSUMW(4, 8)` (x86-64 / wasm32), conditional widening (`if c { acc += x as u64 }`), and
// `select(c, zext(x), 0)` -> `zext(select(c, x, 0))` canonicalization.
@test
fn blocked_split16_and_cond_widening_u32_to_u64() {
    let src = M"(lir ptr 8
sym @sum_u32_u64 fn global noinline
sym @cond_add_u32_u64 fn global noinline
sym @cond_sel_zext_u32_u64 fn global noinline
sym @drive fn global
fn @sum_u32_u64
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jmp b1(v2, v2)
b1(v4: i64, v5: i64):
  v6 = icmp.ult v4, v1
  br v6, b2, b3
b2:
  v7 = ptradd v0, v4 * 4 inbounds
  v8 = load.i32 v7 align 2
  v9 = zext.i64 v8
  v10 = add.i64 v5, v9
  v11 = add.i64 v4, v3
  jmp b1(v11, v10)
b3:
  ret v5
fn @cond_add_u32_u64
  sig (ptr, i64, i32) -> i64
b0(v0: ptr, v1: i64, v2: i32):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3, v3)
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v1
  br v7, b2, b3
b2:
  v8 = ptradd v0, v5 * 4 inbounds
  v9 = load.i32 v8 align 2
  v10 = icmp.ugt v9, v2
  v11 = zext.i64 v9
  v12 = add.i64 v6, v11
  v13 = select.i64 v10, v12, v6
  v14 = add.i64 v5, v4
  jmp b1(v14, v13)
b3:
  ret v6
fn @cond_sel_zext_u32_u64
  sig (ptr, i64, i32) -> i64
b0(v0: ptr, v1: i64, v2: i32):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3, v3)
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v1
  br v7, b2, b3
b2:
  v8 = ptradd v0, v5 * 4 inbounds
  v9 = load.i32 v8 align 2
  v10 = icmp.ugt v9, v2
  v11 = zext.i64 v9
  v12 = select.i64 v10, v11, v3
  v13 = add.i64 v6, v12
  v14 = add.i64 v5, v4
  jmp b1(v14, v13)
b3:
  ret v6
fn @drive
  sig (i64, i32, i32) -> i64
  slot s0 size 256 align 4
b0(v0: i64, v1: i32, v2: i32):
  v3 = slotaddr s0
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i32 100003
  jmp b1(v4)
b1(v7: i64):
  v8 = icmp.ult v7, v0
  br v8, b2, b3
b2:
  v9 = trunc.i32 v7
  v10 = mul.i32 v9, v6
  v11 = xor.i32 v10, v1
  v12 = ptradd v3, v7 * 4
  store v11, v12 align 2
  v13 = add.i64 v7, v5
  jmp b1(v13)
b3:
  v14 = call.i64 @sum_u32_u64(v3, v0) : (ptr, i64) -> i64
  v15 = call.i64 @cond_add_u32_u64(v3, v0, v2) : (ptr, i64, i32) -> i64
  v16 = call.i64 @cond_sel_zext_u32_u64(v3, v0, v2) : (ptr, i64, i32) -> i64
  v17 = add.i64 v14, v15
  v18 = xor.i64 v17, v16
  ret v18
)";
    // Target without `sumw_bit(4, 8)` (x86-64 `vec_sumw = 0x8` / wasm32 `0`): split-16 blocked widening.
    let (b_no, a_no) = optimized_with(src, VECTOR, 16, VOPS_ALL, 0, true);
    let ts_no = text_of(&a_no, "sum_u32_u64");
    assert(
        ts_no.contains("load.v4i32") && ts_no.contains("and.v4i32") && ts_no.contains("lshr.v4i32") && ts_no.contains(
            "add.v4i32",
        ) && ts_no.contains("shl.i64") && !ts_no.contains("vsumw"),
        ts_no.as_str(),
    );
    let tca_no = text_of(&a_no, "cond_add_u32_u64");
    assert(
        tca_no.contains("load.v4i32") && tca_no.contains("vcmp.ugt.v4i32") && tca_no.contains("lshr.v4i32") && tca_no.contains(
            "shl.i64",
        ) && !tca_no.contains("vsumw"),
        tca_no.as_str(),
    );
    let tcs_no = text_of(&a_no, "cond_sel_zext_u32_u64");
    assert(
        tcs_no.contains("load.v4i32") && tcs_no.contains("vcmp.ugt.v4i32") && tcs_no.contains("lshr.v4i32") && tcs_no.contains(
            "shl.i64",
        ) && !tcs_no.contains("vsumw"),
        tcs_no.as_str(),
    );
    // Target with native `sumw_bit(4, 8)` (arm64 `vec_sumw = 0x8CE`): uses native `vsumw.v2i64`.
    let (b_yes, a_yes) = optimized_with(src, VECTOR, 16, VOPS_ALL, 0, false);
    assert(text_of(&a_yes, "sum_u32_u64").contains("vsumw.v2i64"), text_of(&a_yes, "sum_u32_u64").as_str());
    assert(
        text_of(&a_yes, "cond_add_u32_u64").contains("vsumw.v2i64") && text_of(&a_yes, "cond_add_u32_u64").contains(
            "vcmp.ugt.v4i32",
        ),
        text_of(&a_yes, "cond_add_u32_u64").as_str(),
    );
    assert(
        text_of(&a_yes, "cond_sel_zext_u32_u64").contains("vsumw.v2i64") && text_of(&a_yes, "cond_sel_zext_u32_u64").contains(
            "vcmp.ugt.v4i32",
        ),
        text_of(&a_yes, "cond_sel_zext_u32_u64").as_str(),
    );
    // Exact equivalence across edge counts and near-`u32::MAX` values (testing low & high 16-bit carries).
    let seeds: []u64 = [0xFFFF_FFF0, 0x8000_0001, 0x0001_FFFF];
    for si in 0..seeds.len() {
        for n in [0u64, 1, 3, 4, 7, 8, 9, 15, 16, 17, 33, 64] {
            let args: []u64 = [n, seeds[si], 0x4000_0000];
            same_as(&b_no, &a_no, "drive", args);
            same_as(&b_yes, &a_yes, "drive", args);
        }
    }
}
