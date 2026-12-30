// Native backend tests for branches, switches, jump tables, and selects.
import tests::codegen::native_test::helpers as *;
import lir::ir as *;
import target::native as nat;
import target::table as tgt;
import target::a64 as a64;
import tests::cli_harness as cli;

// A comparison only branches and selects read, an `and` only tested against 0 (an 8-bit one with the
// bits above its width set in its register), a product added or subtracted, a shifted field masked:
// each folds into its user's instruction where the target has one, with the scalar results.
@test
fn folded_compares_and_fields_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @tst8 fn global\nsym @tst64 fn global\nsym @msub fn global\nsym @madd fn global\nsym @field fn global\nsym @field32 fn global\nsym @spread fn global\nfn @tst8\n  sig (i32, i32) -> i32\nb0(v0: i32, v1: i32):\n  v2 = trunc.i8 v0\n  v3 = trunc.i8 v1\n  v4 = and.i8 v2, v3\n  v5 = iconst.i8 0\n  v6 = icmp.eq v4, v5\n  v7 = iconst.i32 7\n  v8 = iconst.i32 9\n  v9 = select.i32 v6, v7, v8\n  ret v9\nfn @tst64\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n  v2 = and.i64 v0, v1\n  v3 = iconst.i64 0\n  v4 = icmp.ne v2, v3\n  br v4, b1, b2\nb1:\n  v5 = iconst.i64 1\n  ret v5\nb2:\n  v6 = iconst.i64 2\n  ret v6\nfn @msub\n  sig (i64, i64, i64) -> i64\nb0(v0: i64, v1: i64, v2: i64):\n  v3 = mul.i64 v1, v2\n  v4 = sub.i64 v0, v3\n  ret v4\nfn @madd\n  sig (i32, i32, i32) -> i32\nb0(v0: i32, v1: i32, v2: i32):\n  v3 = mul.i32 v1, v2\n  v4 = add.i32 v0, v3\n  ret v4\nfn @field\n  sig (i64) -> i64\nb0(v0: i64):\n  v1 = iconst.i64 12\n  v2 = lshr.i64 v0, v1\n  v3 = iconst.i64 255\n  v4 = and.i64 v2, v3\n  ret v4\nfn @field32\n  sig (i32) -> i32\nb0(v0: i32):\n  v1 = iconst.i32 28\n  v2 = lshr.i32 v0, v1\n  v3 = iconst.i32 15\n  v4 = and.i32 v2, v3\n  ret v4\nfn @spread\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n  v2 = icmp.slt v0, v1\n  v3 = select.i64 v2, v0, v1\n  v4 = select.i64 v2, v1, v0\n  v5 = sub.i64 v4, v3\n  ret v5\n";
    let drv = "#include <stdint.h>\nint32_t tst8(int32_t, int32_t);\nint64_t tst64(int64_t, int64_t);\nint64_t msub(int64_t, int64_t, int64_t);\nint32_t madd(int32_t, int32_t, int32_t);\nint64_t field(int64_t);\nint32_t field32(int32_t);\nint64_t spread(int64_t, int64_t);\nint main(void) {\n  if (tst8(0x100, 0x1FF) != 7 || tst8(0x101, 0x01) != 9) return 1;\n  if (tst64(INT64_C(1) << 40, INT64_C(1) << 40) != 1 || tst64(INT64_C(1) << 40, 1) != 2) return 2;\n  if (msub(100, 7, 9) != 37 || msub(0, -3, 5) != 15) return 3;\n  if (madd(1, 0x10000, 0x10000) != 1 || madd(-4, 3, 2) != 2) return 4;\n  if (field(INT64_C(0xABCDE123456)) != 0x23 || field(-1) != 255) return 5;\n  if (field32((int32_t)0xF0000000u) != 15 || field32(0x0FFFFFFF) != 0) return 6;\n  if (spread(3, -5) != 8 || spread(-5, 3) != 8) return 7;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// `and`s and `or`s of comparisons fold into chains of conditional comparisons (arm64 `ccmp`, `ccmn` for a
// negative constant): nested, mixed, of 8 and 64 bits, against registers, as a value, a branch's
// condition and a select's.
@test
fn chains_of_compared_flags_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @and3 fn global\nsym @mix fn global\nsym @small fn global\nsym @wide fn global\nsym @brc fn global\nsym @selc fn global\nfn @and3\n  sig (i32, i32, i32) -> i8\nb0(v0: i32, v1: i32, v2: i32):\n  v3 = iconst.i32 3\n  v4 = iconst.i32 9\n  v5 = iconst.i32 0\n  v6 = icmp.eq v0, v3\n  v7 = icmp.ult v1, v4\n  v8 = icmp.ne v2, v5\n  v9 = and.i8 v7, v8\n  v10 = and.i8 v6, v9\n  ret v10\nfn @mix\n  sig (i32, i32, i32) -> i8\nb0(v0: i32, v1: i32, v2: i32):\n  v3 = iconst.i32 -7\n  v4 = icmp.slt v0, v3\n  v5 = icmp.sgt v1, v2\n  v6 = or.i8 v4, v5\n  v7 = iconst.i32 100\n  v8 = icmp.ule v2, v7\n  v9 = and.i8 v6, v8\n  ret v9\nfn @small\n  sig (i8, i8) -> i8\nb0(v0: i8, v1: i8):\n  v2 = iconst.i8 -3\n  v3 = icmp.sge v0, v2\n  v4 = icmp.ult v1, v0\n  v5 = or.i8 v3, v4\n  ret v5\nfn @wide\n  sig (i64, i64) -> i8\nb0(v0: i64, v1: i64):\n  v2 = iconst.i64 1000000\n  v3 = icmp.ugt v0, v2\n  v4 = icmp.eq v1, v0\n  v5 = and.i8 v3, v4\n  ret v5\nfn @brc\n  sig (i32, i32) -> i32\nb0(v0: i32, v1: i32):\n  v2 = iconst.i32 0\n  v3 = icmp.eq v0, v2\n  v4 = icmp.eq v1, v2\n  v5 = or.i8 v3, v4\n  br v5, b1, b2\nb1:\n  v6 = iconst.i32 11\n  ret v6\nb2:\n  v7 = iconst.i32 22\n  ret v7\nfn @selc\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n  v2 = iconst.i64 5\n  v3 = icmp.sgt v0, v2\n  v4 = icmp.slt v1, v2\n  v5 = and.i8 v3, v4\n  v6 = select.i64 v5, v0, v1\n  ret v6\n";
    let drv = "#include <stdint.h>\nint8_t and3(int32_t, int32_t, int32_t);\nint8_t mix(int32_t, int32_t, int32_t);\nint8_t small(int8_t, int8_t);\nint8_t wide(int64_t, int64_t);\nint32_t brc(int32_t, int32_t);\nint64_t selc(int64_t, int64_t);\nint main(void) {\n  for (int32_t a = -12; a < 12; a++)\n    for (int32_t b = -12; b < 12; b++)\n      for (int32_t c = -2; c < 120; c += 7) {\n        if (and3(a, b, c) != (a == 3 && (uint32_t)b < 9 && c != 0)) return 1;\n        if (mix(a, b, c) != ((a < -7 || b > c) && (uint32_t)c <= 100)) return 2;\n      }\n  for (int32_t a = -128; a < 128; a++)\n    for (int32_t b = -128; b < 128; b += 3)\n      if (small((int8_t)a, (int8_t)b) != (a >= -3 || (uint8_t)b < (uint8_t)a)) return 3;\n  int64_t ws[5] = {0, 1000000, 1000001, INT64_C(1) << 40, -1};\n  for (int i = 0; i < 5; i++)\n    for (int j = 0; j < 5; j++)\n      if (wide(ws[i], ws[j]) != ((uint64_t)ws[i] > 1000000 && ws[j] == ws[i])) return 4;\n  for (int32_t a = -1; a < 2; a++)\n    for (int32_t b = -1; b < 2; b++)\n      if (brc(a, b) != ((a == 0 || b == 0) ? 11 : 22)) return 5;\n  for (int64_t a = 0; a < 10; a++)\n    for (int64_t b = 0; b < 10; b++)\n      if (selc(a, b) != ((a > 5 && b < 5) ? a : b)) return 6;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A chain of 8 comparisons of values loaded before a branch, 20 of them live across it, in a body that
// calls only in rare blocks, compiles: each comparison of the chain locks its operands' registers only
// until it is emitted (arm64 has 16 registers for values loaded at their use).
@test
fn long_chains_of_held_comparisons_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @boom fn global\nsym @ne9 fn global\nfn @ne9\n  sig (ptr, i64, i32, i32) -> i8\nb0(v0: ptr, v1: i64, v2: i32, v3: i32):\n  v4 = iconst.i8 1\n  v5 = iconst.i8 0\n  v6 = zext.i64 v2\n  v7 = icmp.uge v6, v1\n  br v7, b2, b1\nb1:\n  v8 = ptradd v0, v6 * 88 inbounds nonnull\n  v9 = load.i64 v8 align 0\n  v10 = load.i64 v8+8 align 0\n  v11 = load.i64 v8+16 align 0\n  v12 = load.i64 v8+24 align 0\n  v13 = load.i64 v8+32 align 0\n  v14 = load.i64 v8+40 align 0\n  v15 = load.i64 v8+48 align 0\n  v16 = load.i64 v8+56 align 0\n  v17 = load.i64 v8+64 align 0\n  v18 = load.i8 v8+82 align 0\n  v19 = zext.i64 v3\n  v20 = icmp.uge v19, v1\n  br v20, b4, b3\nb2: unlikely\n  call @boom() : () -> void\n  unreachable\nb3:\n  v21 = ptradd v0, v19 * 88 inbounds nonnull\n  v22 = load.i64 v21 align 0\n  v23 = load.i64 v21+8 align 0\n  v24 = load.i64 v21+16 align 0\n  v25 = load.i64 v21+24 align 0\n  v26 = load.i64 v21+32 align 0\n  v27 = load.i64 v21+40 align 0\n  v28 = load.i64 v21+48 align 0\n  v29 = load.i64 v21+56 align 0\n  v30 = load.i64 v21+64 align 0\n  v31 = load.i8 v21+82 align 0\n  v32 = icmp.ne v18, v31\n  v33 = icmp.ne v9, v22\n  v34 = or.i8 v32, v33\n  v35 = icmp.ne v10, v23\n  v36 = or.i8 v34, v35\n  v37 = icmp.ne v11, v24\n  v38 = or.i8 v36, v37\n  v39 = icmp.ne v12, v25\n  v40 = or.i8 v38, v39\n  v41 = icmp.ne v13, v26\n  v42 = or.i8 v40, v41\n  v43 = icmp.ne v14, v27\n  v44 = or.i8 v42, v43\n  v45 = icmp.ne v15, v28\n  v46 = or.i8 v44, v45\n  br v46, b6, b5\nb4: unlikely\n  call @boom() : () -> void\n  unreachable\nb5:\n  v47 = icmp.ne v16, v29\n  v48 = icmp.eq v17, v30\n  v49 = icmp.ule v48, v47\n  br v49, b6, b7\nb6:\n  ret v5\nb7:\n  ret v4\n";
    let drv = "#include <stdint.h>\n#include <stdlib.h>\n#include <string.h>\nstruct k { uint64_t l[9]; uint8_t pad[10]; uint8_t tag; uint8_t rest[5]; };\nvoid boom(void) { abort(); }\nint8_t ne9(const struct k *, uint64_t, int32_t, int32_t);\nint main(void) {\n  struct k v[2];\n  memset(v, 0, sizeof v);\n  for (int i = 0; i < 9; i++) v[0].l[i] = 0x0101010101010101ull * (i + 1);\n  v[0].tag = 3;\n  v[1] = v[0];\n  if (ne9(v, 2, 0, 1) != 1) return 1;\n  for (int i = 0; i < 9; i++) {\n    v[1] = v[0];\n    v[1].l[i] ^= 1ull << (i * 7);\n    if (ne9(v, 2, 0, 1) != 0) return 2 + i;\n  }\n  v[1] = v[0];\n  v[1].tag = 4;\n  return ne9(v, 2, 1, 0) != 0 ? 20 : 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// A branch on a float comparison whose sides each return a value returns a select (arm64 `fcmp` with
// `fcsel`, a comparison with zero against #0.0), for every ordered and unordered condition and NaN or
// signed zero operands.
@test
fn float_return_diamonds_select() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @s_olt fn global\nsym @s_ogt fn global\nsym @s_ole fn global\nsym @s_oge fn global\nsym @s_oeq fn global\nsym @s_une fn global\nsym @s_uno fn global\nsym @s_one fn global\nsym @s_ueq fn global\nsym @fneg_abs fn global\nfn @s_olt\n  sig (f64, f64, f64, f64) -> f64\nb0(v0: f64, v1: f64, v2: f64, v3: f64):\n  v4 = fcmp.olt v0, v1\n  br v4, b1, b2\nb1:\n  ret v2\nb2:\n  ret v3\nfn @s_ogt\n  sig (f64, f64, f64, f64) -> f64\nb0(v0: f64, v1: f64, v2: f64, v3: f64):\n  v4 = fcmp.ogt v0, v1\n  br v4, b1, b2\nb1:\n  ret v2\nb2:\n  ret v3\nfn @s_ole\n  sig (f64, f64, f64, f64) -> f64\nb0(v0: f64, v1: f64, v2: f64, v3: f64):\n  v4 = fcmp.ole v0, v1\n  br v4, b1, b2\nb1:\n  ret v2\nb2:\n  ret v3\nfn @s_oge\n  sig (f64, f64, f64, f64) -> f64\nb0(v0: f64, v1: f64, v2: f64, v3: f64):\n  v4 = fcmp.oge v0, v1\n  br v4, b1, b2\nb1:\n  ret v2\nb2:\n  ret v3\nfn @s_oeq\n  sig (f64, f64, f64, f64) -> f64\nb0(v0: f64, v1: f64, v2: f64, v3: f64):\n  v4 = fcmp.oeq v0, v1\n  br v4, b1, b2\nb1:\n  ret v2\nb2:\n  ret v3\nfn @s_une\n  sig (f64, f64, f64, f64) -> f64\nb0(v0: f64, v1: f64, v2: f64, v3: f64):\n  v4 = fcmp.une v0, v1\n  br v4, b1, b2\nb1:\n  ret v2\nb2:\n  ret v3\nfn @s_uno\n  sig (f64, f64, f64, f64) -> f64\nb0(v0: f64, v1: f64, v2: f64, v3: f64):\n  v4 = fcmp.uno v0, v1\n  br v4, b1, b2\nb1:\n  ret v2\nb2:\n  ret v3\nfn @s_one\n  sig (f64, f64, f64, f64) -> f64\nb0(v0: f64, v1: f64, v2: f64, v3: f64):\n  v4 = fcmp.one v0, v1\n  br v4, b1, b2\nb1:\n  ret v2\nb2:\n  ret v3\nfn @s_ueq\n  sig (f64, f64, f64, f64) -> f64\nb0(v0: f64, v1: f64, v2: f64, v3: f64):\n  v4 = fcmp.ueq v0, v1\n  br v4, b1, b2\nb1:\n  ret v2\nb2:\n  ret v3\nfn @fneg_abs\n  sig (f32) -> f32\nb0(v0: f32):\n  v1 = fconst.f32 0x0\n  v2 = fcmp.olt v0, v1\n  br v2, b1, b2\nb1:\n  v3 = fneg.f32 v0\n  ret v3\nb2:\n  ret v0\n";
    let drv = "#include <math.h>\ndouble s_olt(double, double, double, double);\ndouble s_ogt(double, double, double, double);\ndouble s_ole(double, double, double, double);\ndouble s_oge(double, double, double, double);\ndouble s_oeq(double, double, double, double);\ndouble s_une(double, double, double, double);\ndouble s_uno(double, double, double, double);\ndouble s_one(double, double, double, double);\ndouble s_ueq(double, double, double, double);\nfloat fneg_abs(float);\nint main(void) {\n  double v[6] = {0.0, -0.0, 1.0, -2.5, 1e300, NAN};\n  for (int i = 0; i < 6; i++)\n    for (int j = 0; j < 6; j++) {\n      double a = v[i], b = v[j];\n      if (s_olt(a, b, 1.0, 2.0) != ((a < b) ? 1.0 : 2.0)) return 1;\n      if (s_ogt(a, b, 1.0, 2.0) != ((a > b) ? 1.0 : 2.0)) return 2;\n      if (s_ole(a, b, 1.0, 2.0) != ((a <= b) ? 1.0 : 2.0)) return 3;\n      if (s_oge(a, b, 1.0, 2.0) != ((a >= b) ? 1.0 : 2.0)) return 4;\n      if (s_oeq(a, b, 1.0, 2.0) != ((a == b) ? 1.0 : 2.0)) return 5;\n      if (s_une(a, b, 1.0, 2.0) != ((!(a == b)) ? 1.0 : 2.0)) return 6;\n      if (s_uno(a, b, 1.0, 2.0) != ((a != a || b != b) ? 1.0 : 2.0)) return 7;\n      if (s_one(a, b, 1.0, 2.0) != ((a < b || a > b) ? 1.0 : 2.0)) return 8;\n      if (s_ueq(a, b, 1.0, 2.0) != (!(a < b || a > b) ? 1.0 : 2.0)) return 9;\n      float f = (float)a;\n      float w = f < 0.0f ? -f : f;\n      float g = fneg_abs(f);\n      if (!(g == w || (g != g && w != w)) || signbit(g) != signbit(w)) return 20;\n    }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A parameter of 8 or 16 bits that a loop compares and shifts, passed with other bits above its type (C
// passes a 32-bit value): the loop reads it extended (arm64 extends it once on entry).
@test
fn small_parameters_a_loop_compares_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @count fn global\nsym @below fn global\nfn @count\n  sig (ptr, i64, i8) -> i64\nb0(v0: ptr, v1: i64, v2: i8):\n  v3 = iconst.i64 0\n  v4 = iconst.i64 1\n  jmp b1(v3, v3)\nb1(v5: i64, v6: i64):\n  v7 = icmp.ult v5, v1\n  br v7, b2, b3\nb2:\n  v8 = ptradd v0, v5 * 1\n  v9 = load.i8 v8 align 0\n  v10 = icmp.eq v9, v2\n  v11 = zext.i64 v10\n  v12 = add.i64 v6, v11\n  v13 = add.i64 v5, v4\n  jmp b1(v13, v12)\nb3:\n  ret v6\nfn @below\n  sig (ptr, i64, i16) -> i64\nb0(v0: ptr, v1: i64, v2: i16):\n  v3 = iconst.i64 0\n  v4 = iconst.i64 1\n  v5 = iconst.i16 1\n  jmp b1(v3, v3)\nb1(v6: i64, v7: i64):\n  v8 = icmp.ult v6, v1\n  br v8, b2, b3\nb2:\n  v9 = ptradd v0, v6 * 1\n  v10 = load.i8 v9 align 0\n  v11 = zext.i16 v10\n  v12 = lshr.i16 v2, v5\n  v13 = icmp.ult v11, v12\n  v14 = zext.i64 v13\n  v15 = add.i64 v7, v14\n  v16 = add.i64 v6, v4\n  jmp b1(v16, v15)\nb3:\n  ret v7\n";
    let drv = "#include <stdint.h>\nuint64_t count(const uint8_t *, uint64_t, uint32_t);\nuint64_t below(const uint8_t *, uint64_t, uint32_t);\nint main(void) {\n  uint8_t s[256];\n  for (int i = 0; i < 256; i++) s[i] = (uint8_t)(i * 37);\n  for (uint32_t c = 0; c < 256; c += 17) {\n    uint64_t want = 0, under = 0;\n    for (int i = 0; i < 256; i++) {\n      want += s[i] == c;\n      under += s[i] < ((c * 3) >> 1);\n    }\n    if (count(s, 256, 0xABCD0000u | c) != want) return 1;\n    if (below(s, 256, 0xAB0000u | (c * 3)) != under) return 2;\n  }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// A float absolute value by a select (`x < 0 ? -x : x`, x86-64 `maxsd` of `-x` and `x`) keeps -0 and NaN as
// the select does; a trailing-zero count of 32 or 64 bits counts the width for 0 (x86-64 `tzcnt` into the
// width preset).
@test
fn float_absolute_selects_and_trailing_zero_counts_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @abs64 fn global\nsym @abs32 fn global\nsym @ctz32 fn global\nsym @ctz64 fn global\nfn @abs64\n  sig (f64) -> f64\nb0(v0: f64):\n  v1 = fconst.f64 0x0\n  v2 = fcmp.olt v0, v1\n  v3 = fneg.f64 v0\n  v4 = select.f64 v2, v3, v0\n  ret v4\nfn @abs32\n  sig (f32) -> f32\nb0(v0: f32):\n  v1 = fconst.f32 0x80000000\n  v2 = fcmp.olt v0, v1\n  v3 = fneg.f32 v0\n  v4 = select.f32 v2, v3, v0\n  ret v4\nfn @ctz32\n  sig (i32) -> i32\nb0(v0: i32):\n  v1 = ctz.i32 v0\n  ret v1\nfn @ctz64\n  sig (i64) -> i64\nb0(v0: i64):\n  v1 = ctz.i64 v0\n  ret v1\n";
    let drv = "#include <math.h>\n#include <string.h>\n#include <stdint.h>\ndouble abs64(double);\nfloat abs32(float);\nuint32_t ctz32(uint32_t);\nuint64_t ctz64(uint64_t);\nstatic int bits64(double x, double y) { uint64_t a, b; memcpy(&a, &x, 8); memcpy(&b, &y, 8); return a == b; }\nstatic int bits32(float x, float y) { uint32_t a, b; memcpy(&a, &x, 4); memcpy(&b, &y, 4); return a == b; }\nint main(void) {\n  double v[9] = {0.0, -0.0, 1.5, -1.5, INFINITY, -INFINITY, NAN, -NAN, -1e-310};\n  for (int i = 0; i < 9; i++) {\n    double x = v[i];\n    float f = (float)x;\n    if (!bits64(abs64(x), x < 0.0 ? -x : x)) return 1;\n    if (!bits32(abs32(f), f < -0.0f ? -f : f)) return 2;\n  }\n  if (ctz32(0) != 32 || ctz64(0) != 64) return 3;\n  for (int k = 0; k < 64; k++) {\n    uint64_t x = (0x8000000000000000ull >> k) | (0x8000000000000000ull >> (k / 2));\n    if (ctz64(x) != (uint64_t)__builtin_ctzll(x)) return 4;\n    if ((uint32_t)x != 0 && ctz32((uint32_t)x) != (uint32_t)__builtin_ctz((uint32_t)x)) return 5;\n  }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Branches on an `and` or `or` of two comparisons (x86-64: a jump after each comparison, `FOLD_BRCONJ`), one
// whose settled edge passes values (both conditions in bytes then), and comparisons of extended values with
// constants (compared narrow).
@test
fn branches_on_two_comparisons_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @inr fn global
sym @either fn global
sym @moved fn global
sym @tag fn global
fn @inr
  sig (i32, i32, i32) -> i32
b0(v0: i32, v1: i32, v2: i32):
  v3 = icmp.sge v0, v1
  v4 = icmp.sle v0, v2
  v5 = and.i8 v3, v4
  br v5, b1, b2
b1:
  v6 = iconst.i32 1
  ret v6
b2:
  v7 = iconst.i32 0
  ret v7
fn @either
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.eq v0, v2
  v4 = icmp.eq v1, v2
  v5 = or.i8 v3, v4
  br v5, b1, b2
b1:
  v6 = iconst.i64 7
  ret v6
b2:
  v7 = mul.i64 v0, v1
  ret v7
fn @moved
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 10
  v3 = icmp.ult v0, v2
  v4 = icmp.ugt v1, v0
  v5 = and.i8 v3, v4
  v6 = add.i64 v0, v1
  v7 = sub.i64 v1, v0
  br v5, b1(v6), b1(v7)
b1(v8: i64):
  ret v8
fn @tag
  sig (i64) -> i32
b0(v0: i64):
  v1 = trunc.i8 v0
  v2 = zext.i32 v1
  v3 = iconst.i32 200
  v4 = icmp.ugt v2, v3
  v5 = sext.i32 v1
  v6 = iconst.i32 -3
  v7 = icmp.eq v5, v6
  v8 = zext.i32 v4
  v9 = zext.i32 v7
  v10 = iconst.i32 2
  v11 = mul.i32 v9, v10
  v12 = add.i32 v8, v11
  ret v12
)";
    let drv = "#include <stdint.h>\nint32_t inr(int32_t, int32_t, int32_t);\nint64_t either(int64_t, int64_t);\nint64_t moved(uint64_t, uint64_t);\nint32_t tag(uint64_t);\nint main(void) {\n  for (int32_t x = -3; x < 4; x++)\n    for (int32_t lo = -2; lo < 2; lo++)\n      if (inr(x, lo, lo + 2) != (x >= lo && x <= lo + 2)) return 1;\n  for (int64_t a = -1; a < 2; a++)\n    for (int64_t b = -1; b < 2; b++)\n      if (either(a, b) != (a == 0 || b == 0 ? 7 : a * b)) return 2;\n  for (uint64_t a = 8; a < 12; a++)\n    for (uint64_t b = 7; b < 13; b++)\n      if (moved(a, b) != (a < 10 && b > a ? a + b : b - a)) return 3;\n  for (uint64_t v = 0; v < 512; v += 7) {\n    uint64_t x = v | 0xABCD00ull << 8;\n    uint8_t lo = (uint8_t)x;\n    if (tag(x) != (lo > 200) + 2 * ((int8_t)lo == -3)) return 4;\n  }\n  if (tag(0x1FDu) != 3) return 5;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A branch in a loop on an `and` of two comparisons whose edge passes views of 14 values (the low words of
// shifts): the conditions keep only the registers of what they read (x86-64 `cond_reads`), so the first
// comparison, of a parameter's low byte in its home, finds a register while the shifts fill the others.
@test
fn a_conjunction_passing_views_runs() {
    let lir = M"(lir ptr 8
sym @views fn global
fn @views
  sig (ptr, i64, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64):
  v3 = iconst.i64 8
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i8 3
  jmp b1(v1, v4, v4, v4)
b1(v7: i64, v8: i64, v9: i64, v10: i64):
  v11 = load.i64 v0 align 3
  v12 = load.i64 v0+8 align 3
  v13 = load.i64 v0+16 align 3
  v14 = load.i64 v0+24 align 3
  v15 = load.i64 v0+32 align 3
  v16 = load.i64 v0+40 align 3
  v17 = load.i64 v0+48 align 3
  v18 = load.i64 v0+56 align 3
  v19 = load.i64 v0+64 align 3
  v20 = load.i64 v0+72 align 3
  v21 = load.i64 v0+80 align 3
  v22 = load.i64 v0+88 align 3
  v23 = load.i64 v0+96 align 3
  v24 = load.i64 v0+104 align 3
  v25 = lshr.i64 v11, v3
  v26 = lshr.i64 v12, v3
  v27 = lshr.i64 v13, v3
  v28 = lshr.i64 v14, v3
  v29 = lshr.i64 v15, v3
  v30 = lshr.i64 v16, v3
  v31 = lshr.i64 v17, v3
  v32 = lshr.i64 v18, v3
  v33 = lshr.i64 v19, v3
  v34 = lshr.i64 v20, v3
  v35 = lshr.i64 v21, v3
  v36 = lshr.i64 v22, v3
  v37 = lshr.i64 v23, v3
  v38 = lshr.i64 v24, v3
  v39 = trunc.i32 v25
  v40 = trunc.i32 v26
  v41 = trunc.i32 v27
  v42 = trunc.i32 v28
  v43 = trunc.i32 v29
  v44 = trunc.i32 v30
  v45 = trunc.i32 v31
  v46 = trunc.i32 v32
  v47 = trunc.i32 v33
  v48 = trunc.i32 v34
  v49 = trunc.i32 v35
  v50 = trunc.i32 v36
  v51 = trunc.i32 v37
  v52 = trunc.i32 v38
  v53 = trunc.i8 v7
  v54 = icmp.eq v53, v6
  v55 = iconst.i64 40926266145
  v56 = icmp.ne v2, v55
  v57 = and.i8 v54, v56
  br v57, b2(v39, v40, v41, v42, v43, v44, v45, v46, v47, v48, v49, v50, v51, v52), b3
b2(v58: i32, v59: i32, v60: i32, v61: i32, v62: i32, v63: i32, v64: i32, v65: i32, v66: i32, v67: i32, v68: i32, v69: i32, v70: i32, v71: i32):
  v72 = zext.i64 v58
  v73 = zext.i64 v59
  v74 = add.i64 v72, v73
  v75 = zext.i64 v60
  v76 = add.i64 v74, v75
  v77 = zext.i64 v61
  v78 = add.i64 v76, v77
  v79 = zext.i64 v62
  v80 = add.i64 v78, v79
  v81 = zext.i64 v63
  v82 = add.i64 v80, v81
  v83 = zext.i64 v64
  v84 = add.i64 v82, v83
  v85 = zext.i64 v65
  v86 = add.i64 v84, v85
  v87 = zext.i64 v66
  v88 = add.i64 v86, v87
  v89 = zext.i64 v67
  v90 = add.i64 v88, v89
  v91 = zext.i64 v68
  v92 = add.i64 v90, v91
  v93 = zext.i64 v69
  v94 = add.i64 v92, v93
  v95 = zext.i64 v70
  v96 = add.i64 v94, v95
  v97 = zext.i64 v71
  v98 = add.i64 v96, v97
  ret v98
b3:
  v99 = add.i64 v8, v5
  v100 = add.i64 v7, v5
  v101 = iconst.i64 5
  v102 = add.i64 v9, v8
  v103 = add.i64 v10, v8
  v104 = icmp.ult v99, v101
  br v104, b1(v100, v99, v102, v103), b4
b4:
  v105 = add.i64 v4, v9
  v106 = add.i64 v105, v10
  ret v106
)";
    let mut x = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut x),
        "the x86-64 object",
    );
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int64_t views(const uint64_t *, int64_t, int64_t);
int main(void) {
  uint64_t w[14];
  int64_t s = 0;
  for (int k = 0; k < 14; k++) {
    w[k] = 0xF00000000ull + 0x1000000000ull * k + 0x100ull * (k + 1);
    s += (uint32_t)(w[k] >> 8);
  }
  if (views(w, 3, 0) != s || views(w, 1, 0) != s || views(w, 0x103, 0) != s) return 1;
  if (views(w, 3, 40926266145) != 12 || views(w, 10, 0) != 12) return 2;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A switch whose cases pass constants to one block and whose blocks after it pass constants to blocks
// that store and return, the arguments' homes dying at the edges: every register home ends with its value
// (`a64gen`'s check at the body's end).
@test
fn constant_edges_after_a_switch_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @__sc_panic fn global
sym @range fn global
fn @range
  sig (i32, i8, ptr, ptr) -> void
  ref p2 16 noalias
  ref p3 16 noalias
  bool p1
b0(v0: i32, v1: i8, v2: ptr, v3: ptr):
  v4 = iconst.i8 4
  v5 = iconst.i64 0
  v6 = iconst.i8 7
  v7 = iconst.i64 64
  v8 = iconst.i64 1
  v9 = iconst.i64 9223372036854775807
  v10 = iconst.i64 -1
  v11 = iconst.i32 0
  v12 = iconst.i32 64
  v13 = iconst.i32 32
  v14 = iconst.i32 16
  v15 = iconst.i32 8
  switch v0 [2 -> b2(v15), 7 -> b2(v15), 3 -> b2(v14), 8 -> b2(v14), 4 -> b2(v13), 9 -> b2(v13), 5 -> b2(v12), 10 -> b2(v12), 6 -> b1, 11 -> b1] else b2(v11)
b1:
  v16 = select.i32 v1, v13, v12
  jmp b3(v16)
b2(v17: i32):
  jmp b3(v17)
b3(v18: i32):
  v19 = zext.i64 v18
  v20 = trunc.i8 v0
  v21 = sub.i8 v20, v6
  v22 = icmp.ule v21, v4
  br v22, b7, b4
b4:
  v23 = icmp.eq v18, v12
  br v23, b6(v9), b5
b5:
  v24 = sub.i64 v19, v8
  v25 = icmp.uge v24, v7
  br v25, b10, b11
b6(v26: i64):
  v27 = sub.i64 v5, v26
  v28 = sub.i64 v27, v8
  v29 = iconst.i64 63
  v30 = ashr.i64 v28, v29
  store v28, v2 align 0
  store v30, v2+8 align 0
  v31 = ashr.i64 v26, v29
  store v26, v3 align 0
  store v31, v3+8 align 0
  ret
b7:
  v32 = icmp.eq v18, v12
  br v32, b9(v10), b8
b8:
  v33 = icmp.uge v18, v12
  br v33, b12, b13
b9(v34: i64):
  store v5, v2 align 0
  store v5, v2+8 align 0
  store v34, v3 align 0
  store v5, v3+8 align 0
  ret
b10: cold
  panic "attempt to shift left with overflow"
b11:
  v35 = shl.i64 v8, v24
  v36 = sub.i64 v35, v8
  jmp b6(v36)
b12: cold
  panic "attempt to shift left with overflow"
b13:
  v37 = shl.i64 v8, v19
  v38 = sub.i64 v37, v8
  jmp b9(v38)
)";
    let drv = M"(#include <stdint.h>
void range(int32_t, int8_t, int64_t *, int64_t *);
void __sc_panic(const char *m) { (void)m; __builtin_trap(); }
int main(void) {
  for (int32_t k = 2; k < 12; k++)
    for (int8_t b = 0; b < 2; b++) {
      int64_t lo[2], hi[2];
      range(k, b, lo, hi);
      int w = k == 2 || k == 7 ? 8 : k == 3 || k == 8 ? 16 : k == 4 || k == 9 ? 32 : k == 5 || k == 10 ? 64 : b ? 32 : 64;
      if (k >= 7) {
        uint64_t m = w == 64 ? ~0ull : (1ull << w) - 1;
        if (lo[0] != 0 || lo[1] != 0 || hi[0] != (int64_t)m || hi[1] != 0) return 1;
      } else {
        int64_t top = w == 64 ? INT64_MAX : (int64_t)((1ull << (w - 1)) - 1);
        if (lo[0] != -top - 1 || lo[1] != -1 || hi[0] != top || hi[1] != 0) return 2;
      }
    }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A loop's back edge copies its step (`i * i` reads `i` after `i + 1`) and its compare reads neither copy's
// register: the compare moves past the copy (`adjoin`), next to its branch, on arm64 and x86-64. It gives the
// C results.
@test
fn a_compare_moves_past_the_edge_copies_to_its_branch() {
    let lir = M"(lir ptr 8
sym @sumsq fn global
fn @sumsq
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  jmp b1(v1, v1)
b1(v3: i64, v4: i64):
  v5 = add.i64 v3, v2
  v6 = mul.i64 v3, v3
  v7 = add.i64 v4, v6
  v8 = icmp.ult v5, v0
  br v8, b1(v5, v7), b2
b2:
  ret v7
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj), "the object");
    let (off, size) = elf_text(&obj);
    let mut conds: u32 = 0;
    for w in 1..size / 4 {
        if (le_at(&obj, off + w * 4, 4) as u32 & 0xFF000010) == 0x54000000 {
            conds += 1;
            // `cmp` of two registers, either width.
            assert_eq(le_at(&obj, off + w * 4 - 4, 4) as u32 & 0x7F20001F, 0x6B00001F);
        }
    }
    assert_eq(conds, 1);
    obj.truncate(0);
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the x86-64 object",
    );
    // `mov rcx, rdx; cmp rdx, rdi; jb`: the copy of the step, then the compare and its jump.
    let xr: [u8; 7] = [0x48, 0x89, 0xD1, 0x48, 0x39, 0xFA, 0x72];
    assert(holds(&obj, xr[0..7]), "the compare next to its jump");
    let drv = M"(#include <stdint.h>
uint64_t sumsq(uint64_t);
int main(void) {
  for (uint64_t n = 0; n < 50; n++) {
    uint64_t s = 0;
    for (uint64_t i = 0; i == 0 || i < n; i++) s += i * i;
    if (sumsq(n) != s) return 1;
  }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// A branch on an `and` of two comparisons whose second operand lives in memory across a call, its false
// edge the next block: the jump after the first comparison does not take that block, which keeps the
// registers the second comparison leaves (x86-64 `branch_conj`).
@test
fn a_conjunction_past_a_call_runs() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @opq fn global
sym @conj fn global
fn @conj
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = mul.i64 v0, v2
  v4 = add.i64 v3, v1
  v5 = iconst.i64 4
  v6 = mul.i64 v0, v5
  v7 = add.i64 v6, v1
  v8 = iconst.i64 7
  v9 = mul.i64 v0, v8
  v10 = add.i64 v9, v1
  v11 = iconst.i64 10
  v12 = mul.i64 v0, v11
  v13 = add.i64 v12, v1
  v14 = iconst.i64 13
  v15 = mul.i64 v0, v14
  v16 = add.i64 v15, v1
  v17 = iconst.i64 16
  v18 = mul.i64 v0, v17
  v19 = add.i64 v18, v1
  v20 = iconst.i64 19
  v21 = mul.i64 v0, v20
  v22 = add.i64 v21, v1
  v23 = iconst.i64 22
  v24 = mul.i64 v0, v23
  v25 = add.i64 v24, v1
  v26 = iconst.i64 25
  v27 = mul.i64 v0, v26
  v28 = add.i64 v27, v1
  v29 = iconst.i64 28
  v30 = mul.i64 v0, v29
  v31 = add.i64 v30, v1
  v32 = iconst.i64 31
  v33 = mul.i64 v0, v32
  v34 = add.i64 v33, v1
  v35 = iconst.i64 34
  v36 = mul.i64 v0, v35
  v37 = add.i64 v36, v1
  v38 = iconst.i64 37
  v39 = mul.i64 v0, v38
  v40 = add.i64 v39, v1
  v41 = iconst.i64 40
  v42 = mul.i64 v0, v41
  v43 = add.i64 v42, v1
  call @opq() : () -> void
  v44 = iconst.i64 12
  v45 = icmp.eq v0, v44
  v46 = icmp.eq v43, v44
  v47 = and.i8 v45, v46
  br v47, b2, b1
b1:
  v48 = add.i64 v4, v7
  v49 = add.i64 v48, v10
  v50 = add.i64 v49, v13
  v51 = add.i64 v50, v16
  v52 = add.i64 v51, v19
  v53 = add.i64 v52, v22
  v54 = add.i64 v53, v25
  v55 = add.i64 v54, v28
  v56 = add.i64 v55, v31
  v57 = add.i64 v56, v34
  v58 = add.i64 v57, v37
  v59 = add.i64 v58, v40
  v60 = add.i64 v59, v43
  ret v60
b2:
  v61 = iconst.i64 77
  ret v61
)";
    let drv = "#include <stdint.h>\nvoid opq(void) {}\nint64_t conj(int64_t, int64_t);\nint main(void) {\n  static const int64_t c[14] = {1, 4, 7, 10, 13, 16, 19, 22, 25, 28, 31, 34, 37, 40};\n  for (int64_t a = 10; a < 14; a++)\n    for (int64_t b = -60; b < 60; b++) {\n      int64_t s = 0, last = 0;\n      for (int k = 0; k < 14; k++) { last = a * c[k] + b; s += last; }\n      int64_t want = a == 12 && last == 12 ? 77 : s;\n      if (conj(a, b) != want) return 1;\n    }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A branch on two comparisons (`branch_conj`) whose edge passes more values than x86-64 has registers,
// in a loop: the first comparison's operand takes a register of an edge argument (stored first, as a
// plain branch's would), not none of the locked ones.
@test
fn a_branch_on_two_comparisons_passing_many_values_compiles_on_x86() {
    let lir = M"(lir ptr 8
sym @wide fn global
fn @wide
  sig (ptr, i64, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64):
  v3 = iconst.i64 32
  v4 = iconst.i64 8
  v5 = iconst.i64 77
  v6 = iconst.i64 1
  jmp b1(v1)
b1(v7: i64):
  v8 = load.i64 v0+0 align 0
  v9 = load.i64 v0+8 align 0
  v10 = load.i64 v0+16 align 0
  v11 = load.i64 v0+24 align 0
  v12 = load.i64 v0+32 align 0
  v13 = load.i64 v0+40 align 0
  v14 = load.i64 v0+48 align 0
  v15 = load.i64 v0+56 align 0
  v16 = load.i64 v0+64 align 0
  v17 = trunc.i32 v16
  v18 = lshr.i64 v16, v3
  v19 = trunc.i32 v18
  v20 = trunc.i8 v8
  v21 = lshr.i64 v8, v4
  v22 = trunc.i16 v21
  v23 = trunc.i32 v14
  v24 = trunc.i32 v15
  v25 = zext.i64 v17
  v26 = zext.i64 v19
  v27 = shl.i64 v26, v3
  v28 = or.i64 v25, v27
  v29 = icmp.eq v7, v2
  v30 = icmp.eq v28, v5
  v31 = and.i8 v29, v30
  br v31, b2, b3(v8, v9, v10, v11, v12, v13, v14, v15, v17, v19, v20, v22, v23, v24, v9, v10, v11, v12, v13, v17, v19, v19)
b2:
  v32 = add.i64 v7, v6
  v33 = icmp.ult v32, v5
  br v33, b1(v32), b3(v8, v9, v10, v11, v12, v13, v14, v15, v17, v19, v20, v22, v23, v24, v9, v10, v11, v12, v13, v17, v19, v19)
b3(v34: i64, v35: i64, v36: i64, v37: i64, v38: i64, v39: i64, v40: i64, v41: i64, v42: i32, v43: i32, v44: i8, v45: i16, v46: i32, v47: i32, v48: i64, v49: i64, v50: i64, v51: i64, v52: i64, v53: i32, v54: i32, v55: i32):
  v56 = add.i64 v34, v35
  v57 = add.i64 v56, v36
  v58 = add.i64 v57, v37
  v59 = add.i64 v58, v38
  v60 = add.i64 v59, v39
  v61 = add.i64 v60, v40
  v62 = add.i64 v61, v41
  v63 = zext.i64 v42
  v64 = add.i64 v62, v63
  v65 = zext.i64 v43
  v66 = add.i64 v64, v65
  v67 = zext.i64 v44
  v68 = add.i64 v66, v67
  v69 = zext.i64 v45
  v70 = add.i64 v68, v69
  v71 = zext.i64 v46
  v72 = add.i64 v70, v71
  v73 = zext.i64 v47
  v74 = add.i64 v72, v73
  v75 = add.i64 v74, v48
  v76 = add.i64 v75, v49
  v77 = add.i64 v76, v50
  v78 = add.i64 v77, v51
  v79 = add.i64 v78, v52
  v80 = zext.i64 v53
  v81 = add.i64 v79, v80
  v82 = zext.i64 v54
  v83 = add.i64 v81, v82
  v84 = zext.i64 v55
  v85 = add.i64 v83, v84
  ret v85
)";
    let drv = "#include <stdint.h>\nint64_t wide(const uint64_t *, int64_t, int64_t);\nstatic uint64_t want(const uint64_t *m) {\n  uint64_t lo = (uint32_t)m[8], hi = (uint32_t)(m[8] >> 32), s = 0;\n  for (int q = 0; q < 8; q++) s += m[q];\n  for (int q = 1; q < 6; q++) s += m[q];\n  return s + 2 * lo + 3 * hi + (uint8_t)m[0] + (uint16_t)(m[0] >> 8) + (uint32_t)m[6] + (uint32_t)m[7];\n}\nint main(void) {\n  uint64_t m[9] = {0x8123456789ABCDEFu, 2, 3, 0xFFFFFFFFFFFFFFF0u, 5, 6, 0x1FFFFFFFFu, 8, 77};\n  if ((uint64_t)wide(m, 3, 3) != want(m)) return 1;\n  if ((uint64_t)wide(m, 3, 4) != want(m)) return 2;\n  m[8] = 0x500000004Du;\n  if ((uint64_t)wide(m, 9, 9) != want(m)) return 3;\n  return 0;\n}\n";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the x86-64 object",
    );
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_native(lir, drv), 0);
}

// A select of floats of one width on a comparison of floats of the other: the comparison's own width
// compares (on x86-64 a branch on the flags, not a mask of the select's width).
@test
fn float_selects_on_comparisons_of_the_other_width_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @s32on64 fn global\nsym @s64on32 fn global\nfn @s32on64\n  sig (f64, f64, f32, f32) -> f32\nb0(v0: f64, v1: f64, v2: f32, v3: f32):\n  v4 = fcmp.olt v0, v1\n  v5 = select.f32 v4, v2, v3\n  ret v5\nfn @s64on32\n  sig (f32, f32, f64, f64) -> f64\nb0(v0: f32, v1: f32, v2: f64, v3: f64):\n  v4 = fcmp.oge v0, v1\n  v5 = select.f64 v4, v2, v3\n  ret v5\n";
    let drv = "#include <math.h>\nfloat s32on64(double, double, float, float);\ndouble s64on32(float, float, double, double);\nint main(void) {\n  double v[5] = {0.0, -1.5, 2.0, 1e300, NAN};\n  for (int i = 0; i < 5; i++)\n    for (int j = 0; j < 5; j++) {\n      double a = v[i], b = v[j];\n      if (s32on64(a, b, 1.25f, -3.5f) != (a < b ? 1.25f : -3.5f)) return 1;\n      float fa = (float)a, fb = (float)b;\n      if (s64on32(fa, fb, 1e200, -2e-200) != (fa >= fb ? 1e200 : -2e-200)) return 2;\n    }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A select of the lesser or greater of two floats by `<` or `>`, either side first, in 64 and 32 bits
// (x86-64 `mins`, `maxs`: their unordered and equal cases give the second operand, as the select does),
// on NaN, infinities and signed zeros.
@test
fn float_minimum_and_maximum_selects_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @m_olt_ab_f64 fn global\nsym @m_olt_ba_f64 fn global\nsym @m_ogt_ab_f64 fn global\nsym @m_ogt_ba_f64 fn global\nsym @m_olt_ab_f32 fn global\nsym @m_olt_ba_f32 fn global\nsym @m_ogt_ab_f32 fn global\nsym @m_ogt_ba_f32 fn global\nfn @m_olt_ab_f64\n  sig (f64, f64) -> f64\nb0(v0: f64, v1: f64):\n  v2 = fcmp.olt v0, v1\n  v3 = select.f64 v2, v0, v1\n  ret v3\nfn @m_olt_ba_f64\n  sig (f64, f64) -> f64\nb0(v0: f64, v1: f64):\n  v2 = fcmp.olt v0, v1\n  v3 = select.f64 v2, v1, v0\n  ret v3\nfn @m_ogt_ab_f64\n  sig (f64, f64) -> f64\nb0(v0: f64, v1: f64):\n  v2 = fcmp.ogt v0, v1\n  v3 = select.f64 v2, v0, v1\n  ret v3\nfn @m_ogt_ba_f64\n  sig (f64, f64) -> f64\nb0(v0: f64, v1: f64):\n  v2 = fcmp.ogt v0, v1\n  v3 = select.f64 v2, v1, v0\n  ret v3\nfn @m_olt_ab_f32\n  sig (f32, f32) -> f32\nb0(v0: f32, v1: f32):\n  v2 = fcmp.olt v0, v1\n  v3 = select.f32 v2, v0, v1\n  ret v3\nfn @m_olt_ba_f32\n  sig (f32, f32) -> f32\nb0(v0: f32, v1: f32):\n  v2 = fcmp.olt v0, v1\n  v3 = select.f32 v2, v1, v0\n  ret v3\nfn @m_ogt_ab_f32\n  sig (f32, f32) -> f32\nb0(v0: f32, v1: f32):\n  v2 = fcmp.ogt v0, v1\n  v3 = select.f32 v2, v0, v1\n  ret v3\nfn @m_ogt_ba_f32\n  sig (f32, f32) -> f32\nb0(v0: f32, v1: f32):\n  v2 = fcmp.ogt v0, v1\n  v3 = select.f32 v2, v1, v0\n  ret v3\n";
    let drv = "#include <math.h>\n#include <string.h>\n#include <stdint.h>\ndouble m_olt_ab_f64(double, double);\ndouble m_olt_ba_f64(double, double);\ndouble m_ogt_ab_f64(double, double);\ndouble m_ogt_ba_f64(double, double);\nfloat m_olt_ab_f32(float, float);\nfloat m_olt_ba_f32(float, float);\nfloat m_ogt_ab_f32(float, float);\nfloat m_ogt_ba_f32(float, float);\nstatic int same64(double x, double y) { uint64_t a, b; memcpy(&a, &x, 8); memcpy(&b, &y, 8); return a == b || (x != x && y != y); }\nstatic int same32(float x, float y) { uint32_t a, b; memcpy(&a, &x, 4); memcpy(&b, &y, 4); return a == b || (x != x && y != y); }\nint main(void) {\n  double v[7] = {0.0, -0.0, 1.0, -2.5, 1e300, -INFINITY, NAN};\n  for (int i = 0; i < 7; i++)\n    for (int j = 0; j < 7; j++) {\n      double a = v[i], b = v[j];\n      float fa = (float)a, fb = (float)b;\n      if (!same64(m_olt_ab_f64(a, b), a < b ? a : b)) return 1;\n      if (!same64(m_olt_ba_f64(a, b), a < b ? b : a)) return 2;\n      if (!same64(m_ogt_ab_f64(a, b), a > b ? a : b)) return 3;\n      if (!same64(m_ogt_ba_f64(a, b), a > b ? b : a)) return 4;\n      if (!same32(m_olt_ab_f32(fa, fb), fa < fb ? fa : fb)) return 5;\n      if (!same32(m_olt_ba_f32(fa, fb), fa < fb ? fb : fa)) return 6;\n      if (!same32(m_ogt_ab_f32(fa, fb), fa > fb ? fa : fb)) return 7;\n      if (!same32(m_ogt_ba_f32(fa, fb), fa > fb ? fb : fa)) return 8;\n    }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A select of a value and that value plus 1 on an unsigned order comparison, the increment on either
// side, in 32 and 64 bits, a constant compared first (x86-64 `cmp` then `adc 0` or `sbb -1`), or on
// another comparison, of bytes or signed (x86-64 `setcc` into a zeroed register, then `add`); the bit
// length `width - clz(x)` (x86-64 `bsr`, `add 1`, `cmove` for 0); comparison values (x86-64 `xor` of the
// register before the compare, `setcc` after).
@test
fn carry_selects_bit_lengths_and_comparison_values_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @c_ult_t32 fn global\nsym @c_ult_t64 fn global\nsym @c_ult_f32 fn global\nsym @c_ult_f64 fn global\nsym @c_ugt_t32 fn global\nsym @c_ugt_t64 fn global\nsym @c_ugt_f32 fn global\nsym @c_ugt_f64 fn global\nsym @c_ule_t32 fn global\nsym @c_ule_t64 fn global\nsym @c_ule_f32 fn global\nsym @c_ule_f64 fn global\nsym @c_uge_t32 fn global\nsym @c_uge_t64 fn global\nsym @c_uge_f32 fn global\nsym @c_uge_f64 fn global\nsym @c_imm fn global\nsym @c_eq8 fn global\nsym @c_slt_f32 fn global\nsym @blen32 fn global\nsym @blen64 fn global\nsym @cmpv fn global\nfn @c_ult_t32\n  sig (i32, i32, i32) -> i32\nb0(v0: i32, v1: i32, v2: i32):\n  v3 = iconst.i32 1\n  v4 = add.i32 v2, v3\n  v5 = icmp.ult v0, v1\n  v6 = select.i32 v5, v4, v2\n  ret v6\nfn @c_ult_t64\n  sig (i64, i64, i64) -> i64\nb0(v0: i64, v1: i64, v2: i64):\n  v3 = iconst.i64 1\n  v4 = add.i64 v2, v3\n  v5 = icmp.ult v0, v1\n  v6 = select.i64 v5, v4, v2\n  ret v6\nfn @c_ult_f32\n  sig (i32, i32, i32) -> i32\nb0(v0: i32, v1: i32, v2: i32):\n  v3 = iconst.i32 1\n  v4 = add.i32 v2, v3\n  v5 = icmp.ult v0, v1\n  v6 = select.i32 v5, v2, v4\n  ret v6\nfn @c_ult_f64\n  sig (i64, i64, i64) -> i64\nb0(v0: i64, v1: i64, v2: i64):\n  v3 = iconst.i64 1\n  v4 = add.i64 v2, v3\n  v5 = icmp.ult v0, v1\n  v6 = select.i64 v5, v2, v4\n  ret v6\nfn @c_ugt_t32\n  sig (i32, i32, i32) -> i32\nb0(v0: i32, v1: i32, v2: i32):\n  v3 = iconst.i32 1\n  v4 = add.i32 v2, v3\n  v5 = icmp.ugt v0, v1\n  v6 = select.i32 v5, v4, v2\n  ret v6\nfn @c_ugt_t64\n  sig (i64, i64, i64) -> i64\nb0(v0: i64, v1: i64, v2: i64):\n  v3 = iconst.i64 1\n  v4 = add.i64 v2, v3\n  v5 = icmp.ugt v0, v1\n  v6 = select.i64 v5, v4, v2\n  ret v6\nfn @c_ugt_f32\n  sig (i32, i32, i32) -> i32\nb0(v0: i32, v1: i32, v2: i32):\n  v3 = iconst.i32 1\n  v4 = add.i32 v2, v3\n  v5 = icmp.ugt v0, v1\n  v6 = select.i32 v5, v2, v4\n  ret v6\nfn @c_ugt_f64\n  sig (i64, i64, i64) -> i64\nb0(v0: i64, v1: i64, v2: i64):\n  v3 = iconst.i64 1\n  v4 = add.i64 v2, v3\n  v5 = icmp.ugt v0, v1\n  v6 = select.i64 v5, v2, v4\n  ret v6\nfn @c_ule_t32\n  sig (i32, i32, i32) -> i32\nb0(v0: i32, v1: i32, v2: i32):\n  v3 = iconst.i32 1\n  v4 = add.i32 v2, v3\n  v5 = icmp.ule v0, v1\n  v6 = select.i32 v5, v4, v2\n  ret v6\nfn @c_ule_t64\n  sig (i64, i64, i64) -> i64\nb0(v0: i64, v1: i64, v2: i64):\n  v3 = iconst.i64 1\n  v4 = add.i64 v2, v3\n  v5 = icmp.ule v0, v1\n  v6 = select.i64 v5, v4, v2\n  ret v6\nfn @c_ule_f32\n  sig (i32, i32, i32) -> i32\nb0(v0: i32, v1: i32, v2: i32):\n  v3 = iconst.i32 1\n  v4 = add.i32 v2, v3\n  v5 = icmp.ule v0, v1\n  v6 = select.i32 v5, v2, v4\n  ret v6\nfn @c_ule_f64\n  sig (i64, i64, i64) -> i64\nb0(v0: i64, v1: i64, v2: i64):\n  v3 = iconst.i64 1\n  v4 = add.i64 v2, v3\n  v5 = icmp.ule v0, v1\n  v6 = select.i64 v5, v2, v4\n  ret v6\nfn @c_uge_t32\n  sig (i32, i32, i32) -> i32\nb0(v0: i32, v1: i32, v2: i32):\n  v3 = iconst.i32 1\n  v4 = add.i32 v2, v3\n  v5 = icmp.uge v0, v1\n  v6 = select.i32 v5, v4, v2\n  ret v6\nfn @c_uge_t64\n  sig (i64, i64, i64) -> i64\nb0(v0: i64, v1: i64, v2: i64):\n  v3 = iconst.i64 1\n  v4 = add.i64 v2, v3\n  v5 = icmp.uge v0, v1\n  v6 = select.i64 v5, v4, v2\n  ret v6\nfn @c_uge_f32\n  sig (i32, i32, i32) -> i32\nb0(v0: i32, v1: i32, v2: i32):\n  v3 = iconst.i32 1\n  v4 = add.i32 v2, v3\n  v5 = icmp.uge v0, v1\n  v6 = select.i32 v5, v2, v4\n  ret v6\nfn @c_uge_f64\n  sig (i64, i64, i64) -> i64\nb0(v0: i64, v1: i64, v2: i64):\n  v3 = iconst.i64 1\n  v4 = add.i64 v2, v3\n  v5 = icmp.uge v0, v1\n  v6 = select.i64 v5, v2, v4\n  ret v6\nfn @c_imm\n  sig (i32, i32) -> i32\nb0(v0: i32, v1: i32):\n  v2 = iconst.i32 1\n  v3 = add.i32 v1, v2\n  v4 = iconst.i32 100\n  v5 = icmp.ugt v4, v0\n  v6 = select.i32 v5, v3, v1\n  ret v6\nfn @c_eq8\n  sig (i8, i8, i64) -> i64\nb0(v0: i8, v1: i8, v2: i64):\n  v3 = iconst.i64 1\n  v4 = add.i64 v2, v3\n  v5 = icmp.eq v0, v1\n  v6 = select.i64 v5, v4, v2\n  ret v6\nfn @c_slt_f32\n  sig (i32, i32, i32) -> i32\nb0(v0: i32, v1: i32, v2: i32):\n  v3 = iconst.i32 1\n  v4 = add.i32 v2, v3\n  v5 = icmp.slt v0, v1\n  v6 = select.i32 v5, v2, v4\n  ret v6\nfn @blen32\n  sig (i32) -> i32\nb0(v0: i32):\n  v1 = clz.i32 v0\n  v2 = iconst.i32 32\n  v3 = sub.i32 v2, v1\n  ret v3\nfn @blen64\n  sig (i64) -> i64\nb0(v0: i64):\n  v1 = clz.i64 v0\n  v2 = iconst.i64 64\n  v3 = sub.i64 v2, v1\n  ret v3\nfn @cmpv\n  sig (i32, i32) -> i32\nb0(v0: i32, v1: i32):\n  v2 = icmp.slt v0, v1\n  v3 = zext.i32 v2\n  v4 = icmp.eq v0, v1\n  v5 = zext.i32 v4\n  v6 = add.i32 v3, v5\n  v7 = icmp.ne v6, v0\n  v8 = zext.i32 v7\n  v9 = add.i32 v6, v8\n  ret v9\n";
    let drv = "#include <stdint.h>\nuint32_t c_ult_t32(uint32_t, uint32_t, uint32_t);\nuint64_t c_ult_t64(uint64_t, uint64_t, uint64_t);\nuint32_t c_ult_f32(uint32_t, uint32_t, uint32_t);\nuint64_t c_ult_f64(uint64_t, uint64_t, uint64_t);\nuint32_t c_ugt_t32(uint32_t, uint32_t, uint32_t);\nuint64_t c_ugt_t64(uint64_t, uint64_t, uint64_t);\nuint32_t c_ugt_f32(uint32_t, uint32_t, uint32_t);\nuint64_t c_ugt_f64(uint64_t, uint64_t, uint64_t);\nuint32_t c_ule_t32(uint32_t, uint32_t, uint32_t);\nuint64_t c_ule_t64(uint64_t, uint64_t, uint64_t);\nuint32_t c_ule_f32(uint32_t, uint32_t, uint32_t);\nuint64_t c_ule_f64(uint64_t, uint64_t, uint64_t);\nuint32_t c_uge_t32(uint32_t, uint32_t, uint32_t);\nuint64_t c_uge_t64(uint64_t, uint64_t, uint64_t);\nuint32_t c_uge_f32(uint32_t, uint32_t, uint32_t);\nuint64_t c_uge_f64(uint64_t, uint64_t, uint64_t);\nuint32_t c_imm(uint32_t, uint32_t);\nuint64_t c_eq8(uint8_t, uint8_t, uint64_t);\nuint32_t c_slt_f32(int32_t, int32_t, uint32_t);\nuint32_t blen32(uint32_t);\nuint64_t blen64(uint64_t);\nint32_t cmpv(int32_t, int32_t);\nint main(void) {\n  uint64_t vs[7] = {0, 1, 2, 99, 100, 0xFFFFFFFFu, UINT64_MAX};\n  for (int i = 0; i < 7; i++)\n    for (int j = 0; j < 7; j++) {\n      uint64_t a = vs[i], b = vs[j], c = vs[(i + j) % 7];\n      uint32_t a32 = (uint32_t)a, b32 = (uint32_t)b, c32 = (uint32_t)c;\n      if (c_ult_t32(a32, b32, c32) != ((a32 < b32) ? (uint32_t)(c32 + 1) : c32)) return 1;\n      if (c_ult_t64(a, b, c) != ((a < b) ? c + 1 : c)) return 2;\n      if (c_ult_f32(a32, b32, c32) != ((a32 < b32) ? c32 : (uint32_t)(c32 + 1))) return 3;\n      if (c_ult_f64(a, b, c) != ((a < b) ? c : c + 1)) return 4;\n      if (c_ugt_t32(a32, b32, c32) != ((a32 > b32) ? (uint32_t)(c32 + 1) : c32)) return 5;\n      if (c_ugt_t64(a, b, c) != ((a > b) ? c + 1 : c)) return 6;\n      if (c_ugt_f32(a32, b32, c32) != ((a32 > b32) ? c32 : (uint32_t)(c32 + 1))) return 7;\n      if (c_ugt_f64(a, b, c) != ((a > b) ? c : c + 1)) return 8;\n      if (c_ule_t32(a32, b32, c32) != ((a32 <= b32) ? (uint32_t)(c32 + 1) : c32)) return 9;\n      if (c_ule_t64(a, b, c) != ((a <= b) ? c + 1 : c)) return 10;\n      if (c_ule_f32(a32, b32, c32) != ((a32 <= b32) ? c32 : (uint32_t)(c32 + 1))) return 11;\n      if (c_ule_f64(a, b, c) != ((a <= b) ? c : c + 1)) return 12;\n      if (c_uge_t32(a32, b32, c32) != ((a32 >= b32) ? (uint32_t)(c32 + 1) : c32)) return 13;\n      if (c_uge_t64(a, b, c) != ((a >= b) ? c + 1 : c)) return 14;\n      if (c_uge_f32(a32, b32, c32) != ((a32 >= b32) ? c32 : (uint32_t)(c32 + 1))) return 15;\n      if (c_uge_f64(a, b, c) != ((a >= b) ? c : c + 1)) return 16;\n      if (c_imm(a32, c32) != (100u > a32 ? c32 + 1 : c32)) return 17;\n      if (c_eq8((uint8_t)a, (uint8_t)b, c) != ((uint8_t)a == (uint8_t)b ? c + 1 : c)) return 21;\n      if (c_slt_f32((int32_t)a32, (int32_t)b32, c32) != ((int32_t)a32 < (int32_t)b32 ? c32 : c32 + 1)) return 22;\n      if (blen32(a32) != (a32 ? 32 - __builtin_clz(a32) : 0)) return 18;\n      if (blen64(a) != (a ? 64 - __builtin_clzll(a) : 0)) return 19;\n      int32_t x = (int32_t)a32, y = (int32_t)b32;\n      int32_t s = (x < y) + (x == y);\n      if (cmpv(x, y) != s + (s != x)) return 20;\n    }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// arm64: a select side that is another value plus 1, negated or inverted folds into the select
// (`lv::FOLD_CSEL`): `csinc` from that value (9A800400, mask FFE00C00), no `add` (91000000, mask
// FF800000), and `csneg` (DA800400) for a negation. They give the C results.
@test
fn a_select_side_stepped_from_any_value_is_one_conditional_step() {
    let lir = M"(lir ptr 8
sym @up fn global
sym @flip fn global
fn @up
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = icmp.ult v0, v1
  v4 = iconst.i64 1
  v5 = add.i64 v2, v4
  v6 = select.i64 v3, v5, v0
  ret v6
fn @flip
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = icmp.slt v0, v1
  v4 = neg.i64 v2
  v5 = select.i64 v3, v1, v4
  ret v5
)";
    let drv = "#include <stdint.h>\nint64_t up(int64_t, int64_t, int64_t);\nint64_t flip(int64_t, int64_t, int64_t);\nint main(void) {\n  return !(up(1, 2, 5) == 6 && up(3, 2, 5) == 3 && flip(1, 2, 7) == 2 && flip(3, 2, 7) == -7);\n}\n";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), OMIT_FP, &mut obj),
        "the object",
    );
    assert_eq(elf_text_count(&obj, 0xFFE00C00, 0x9A800400), 1);
    assert_eq(elf_text_count(&obj, 0xFFE00C00, 0xDA800400), 1);
    assert_eq(elf_text_count(&obj, 0xFF800000, 0x91000000), 0);
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// Two selects on one boolean in a block test it once when nothing between writes the flags: one arm64
// `tst wN, #0xff` (ANDS WZR, 7200001F with Rn, mask FFFFFC1F) and one x86-64 `test r, r` (84/85 /r).
// They give the C results.
@test
fn selects_on_one_boolean_test_it_once() {
    let lir = M"(lir ptr 8
sym @two fn global
fn @two
  sig (i8, i32, i32) -> i32
b0(v0: i8, v1: i32, v2: i32):
  v3 = iconst.i32 7
  v4 = select.i32 v0, v1, v3
  v5 = iconst.i32 9
  v6 = select.i32 v0, v2, v5
  v7 = add.i32 v4, v6
  ret v7
)";
    let drv = "#include <stdint.h>\nint32_t two(_Bool, int32_t, int32_t);\nint main(void) {\n  return !(two(1, 3, 4) == 7 && two(0, 3, 4) == 16);\n}\n";
    let mut a64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a64), "the object");
    assert_eq(elf_text_count(&a64, 0xFFFFFC1F, 0x72001C1F), 1);
    let mut x64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut x64), "the object");
    let (xoff, xsz) = elf_text(&x64);
    let mut tests = 0u32;
    for at in xoff..xoff + xsz - 1 {
        let m = x64[at + 1];
        tests += ((x64[at] == 0x84 || x64[at] == 0x85) && m >= 0xC0 && (m >> 3 & 7) == (m & 7)) as u32;
    }
    assert_eq(tests, 1);
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// x86-64: a select between two constants on a boolean in a register is `movzx` and `lea` when their
// difference is 1, 2, 3, 4, 5, 8 or 9: no `cmov` (0F 40 to 4F) nor `test` (84/85 /r) but `@back`'s (3 - 7
// wraps); `[4*r + 3]` takes the SIB form without a base (8D, ModRM 00 reg 100, SIB base 101). They give the
// C results.
@test
fn a_select_of_constants_on_a_boolean_is_a_scaled_sum() {
    let lir = M"(lir ptr 8
sym @pick4 fn global
sym @pick3 fn global
sym @back fn global
fn @pick4
  sig (i8) -> i32
b0(v0: i8):
  v1 = iconst.i32 7
  v2 = iconst.i32 3
  v3 = select.i32 v0, v1, v2
  ret v3
fn @pick3
  sig (i8) -> i64
b0(v0: i8):
  v1 = iconst.i64 -2
  v2 = iconst.i64 -5
  v3 = select.i64 v0, v1, v2
  ret v3
fn @back
  sig (i8) -> i32
b0(v0: i8):
  v1 = iconst.i32 3
  v2 = iconst.i32 7
  v3 = select.i32 v0, v1, v2
  ret v3
)";
    let drv = "#include <stdint.h>\nint32_t pick4(_Bool);\nint64_t pick3(_Bool);\nint32_t back(_Bool);\nint main(void) {\n  return !(pick4(1) == 7 && pick4(0) == 3 && pick3(1) == -2 && pick3(0) == -5 && back(1) == 3 && back(0) == 7);\n}\n";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), OMIT_FP, &mut obj),
        "the object",
    );
    let (toff, tsz) = elf_text(&obj);
    let mut cmovs = 0u32;
    let mut tests = 0u32;
    let mut nobase = 0u32;
    for at in toff..toff + tsz - 2 {
        cmovs += (obj[at] == 0x0F && (obj[at + 1] & 0xF0) == 0x40 && obj[at + 2] >= 0xC0) as u32;
        let m = obj[at + 1];
        tests += ((obj[at] == 0x84 || obj[at] == 0x85) && m >= 0xC0 && (m >> 3 & 7) == (m & 7)) as u32;
        nobase += (obj[at] == 0x8D && (obj[at + 1] & 0xC7) == 0x04 && (obj[at + 2] & 7) == 5) as u32;
    }
    assert(cmovs == 1 && tests == 1 && nobase == 1, "the scaled sums");
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// A select of a value plus 1 and the value under a test against 0 adds the test's 0 or 1, not the
// tested value (a quotient rounded up: `q + (r != 0)`). It gives the C results.
@test
fn selects_of_an_increment_add_their_condition_bit() {
    let lir = M"(lir ptr 8
sym @ceil fn global
fn @ceil
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = iconst.i32 1
  v4 = udiv.i32 v0, v1
  v5 = mul.i32 v4, v1
  v6 = sub.i32 v0, v5
  v7 = add.i32 v4, v3
  v8 = icmp.ne v6, v2
  v9 = select.i32 v8, v7, v4
  ret v9
)";
    let drv = M"(#include <stdint.h>
uint32_t ceil(uint32_t, uint32_t);
int main(void) {
  static const uint32_t v[6] = {0, 1, 2, 3, 8, 0xFFFFFFFFu};
  for (int i = 0; i < 6; i++)
    for (int k = 1; k < 6; k++)
      if (ceil(v[i], v[k]) != v[i] / v[k] + (v[i] % v[k] != 0)) return 1;
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// The address a reference takes is never null (`PTR_NONNULL`): a switch on `Vector::last`, a `None` test of
// an `Option` of a reference, tests the length, and the `Some` side reads the element through no select.
@test
fn a_switch_on_an_optional_reference_tests_the_length() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        "@noinline\nfn last(v: &Vector<u32>) u32 {\n    return switch v.last() { Some(x) => *x, None => 0 };\n}\n\nfn main() i32 {\n    let v = Vector::<u32>::new();\n    return last(&v) as i32;\n}\n",
    );
    let r = cli::superc_env_in(p.dir(), "SC_LIR_PRINT", "last", "build -O2 main.spc -o app");
    let ok = r.ok() && r.out_has("fn @") && !r.out_has("select");
    if !ok {
        r.show();
    }
    assert(ok, "no select");
}

// Switches: dense ones (a jump table; from 0, of 8 and 64 bits, the value's register its index), a sparse
// one, a wide one whose value less the lowest case does not fit 32 bits, and one that drives a loop.
@test
fn switches_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @dense fn global
sym @sparse fn global
sym @wide fn global
sym @machine fn global
sym @from0 fn global
sym @byte0 fn global
fn @from0
  sig (i64) -> i32
b0(v0: i64):
  switch v0 [0 -> b1, 1 -> b2, 2 -> b3, 3 -> b1, 4 -> b4] else b5
b1:
  v1 = iconst.i32 10
  ret v1
b2:
  v2 = iconst.i32 20
  ret v2
b3:
  v3 = iconst.i32 30
  ret v3
b4:
  v4 = iconst.i32 40
  ret v4
b5:
  v5 = iconst.i32 -1
  ret v5
fn @byte0
  sig (i8) -> i32
b0(v0: i8):
  switch v0 [0 -> b1, 1 -> b2, 2 -> b3, 3 -> b4] else b5
b1:
  v1 = iconst.i32 1
  ret v1
b2:
  v2 = iconst.i32 2
  ret v2
b3:
  v3 = iconst.i32 3
  ret v3
b4:
  v4 = iconst.i32 4
  ret v4
b5:
  v5 = iconst.i32 -1
  ret v5
fn @dense
  sig (i32) -> i32
b0(v0: i32):
  switch v0 [2 -> b1, 3 -> b2, 4 -> b3, 5 -> b2, 7 -> b4(v0), 8 -> b1] else b5
b1:
  v1 = iconst.i32 10
  ret v1
b2:
  v2 = iconst.i32 20
  ret v2
b3:
  v3 = iconst.i32 30
  ret v3
b4(v4: i32):
  v5 = iconst.i32 100
  v6 = add.i32 v4, v5
  ret v6
b5:
  v7 = iconst.i32 -1
  ret v7
fn @sparse
  sig (i64) -> i32
b0(v0: i64):
  switch v0 [0 -> b1, 1000 -> b2, -5 -> b3, 1099511627776 -> b2] else b4
b1:
  v1 = iconst.i32 1
  ret v1
b2:
  v2 = iconst.i32 2
  ret v2
b3:
  v3 = iconst.i32 3
  ret v3
b4:
  v4 = iconst.i32 4
  ret v4
fn @wide
  sig (i64) -> i32
b0(v0: i64):
  switch v0 [10 -> b1, 11 -> b2, 12 -> b1, 13 -> b2, 15 -> b1] else b3
b1:
  v1 = iconst.i32 1
  ret v1
b2:
  v2 = iconst.i32 2
  ret v2
b3:
  v3 = iconst.i32 3
  ret v3
fn @machine
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 1
  v3 = iconst.i32 2
  v4 = iconst.i32 10
  v5 = iconst.i32 100
  jmp b1(v1, v0)
b1(v6: i32, v7: i32):
  switch v7 [0 -> b2(v6), 1 -> b3, 2 -> b4, 3 -> b5] else b6
b2(v8: i32):
  ret v8
b3:
  v9 = add.i32 v6, v2
  jmp b1(v9, v3)
b4:
  v10 = add.i32 v6, v4
  jmp b1(v10, v1)
b5:
  v11 = add.i32 v6, v5
  jmp b1(v11, v2)
b6:
  v12 = iconst.i32 -1
  ret v12
)";
    // x86-64: each jump table is offsets from its start in the read-only data, each entry relocated through
    // the code's section symbol (a global function symbol there would need a dynamic relocation in a shared
    // object).
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    let (n, secs) = elf_rodata_rels(&obj);
    assert(n >= 6 && secs == n, "the tables' entries");
    let drv = "#include <stdint.h>\nint dense(int);\nint sparse(int64_t);\nint wide(int64_t);\nint machine(int);\nint from0(int64_t);\nint byte0(uint8_t);\nint main(void) {\n  int f[6] = {10, 20, 30, 10, 40, -1};\n  for (int i = 0; i < 6; i++) if (from0(i) != f[i]) return 7;\n  if (from0(-1) != -1 || from0((int64_t)1 << 32) != -1) return 8;\n  for (int i = 0; i < 256; i++) if (byte0((uint8_t)i) != (i < 4 ? i + 1 : -1)) return 9;\n  int d[10] = {-1, -1, 10, 20, 30, 20, -1, 107, 10, -1};\n  for (int i = 0; i < 10; i++) if (dense(i) != d[i]) return 1;\n  if (dense(-2) != -1 || dense(1 << 30) != -1) return 2;\n  if (sparse(0) != 1 || sparse(1000) != 2 || sparse(-5) != 3 || sparse((int64_t)1 << 40) != 2 || sparse(5) != 4) return 3;\n  int w[7] = {3, 1, 2, 1, 2, 3, 1};\n  for (int i = 0; i < 7; i++) if (wide(9 + i) != w[i]) return 4;\n  if (wide(((int64_t)1 << 33) + 10) != 3 || wide(-1) != 3) return 5;\n  if (machine(3) != 111 || machine(0) != 0 || machine(9) != -1) return 6;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A shrink-wrapped body whose jump table, in the warm code, enters the first framed block: the entry takes
// the prologue (a stub), as a jump into that block takes the prologue before it. Each case runs.
@test
fn a_jump_table_enters_framed_code_through_the_prologue() {
    let lir = M"(lir ptr 8
sym @pick fn global
sym @leaf fn global
fn @pick
  sig (i64) -> i64
b0(v0: i64):
  switch v0 [0 -> b1, 1 -> b2, 2 -> b3, 3 -> b4, 4 -> b5] else b6
b1:
  v1 = call.i64 @leaf(v0) : (i64) -> i64
  ret v1
b2:
  v2 = iconst.i64 20
  ret v2
b3:
  v3 = iconst.i64 30
  ret v3
b4:
  v4 = iconst.i64 40
  ret v4
b5:
  v5 = iconst.i64 50
  ret v5
b6:
  v6 = iconst.i64 -1
  ret v6
fn @leaf
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 7
  v2 = add.i64 v0, v1
  ret v2
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    let drv = "#include <stdint.h>\nint64_t pick(int64_t);\nint main(void) {\n  int64_t w[7] = { -1, 7, 20, 30, 40, 50, -1 };\n  for (int i = -1; i < 6; i++) if (pick(i) != w[i + 1]) return 1 + i + 1;\n  return 0;\n}\n";
    if cli::has_cc() && tgt::host_isa() == tgt::axis_index("x86_64", true) {
        assert_eq(run_native(lir, drv), 0);
    }
}

// A switch on a bounded load (an enum's tag, `range`) whose table holds every value up to the bound
// branches through it with no bound test, one whose bound passes the cases takes the default's entries up
// to it, and one without the bound keeps its test; the `xor` of a `bool` load with 1 returns as loaded,
// with no zero extension (arm64).
@test
fn bounded_switch_tables_take_no_bound_test() {
    let lir = M"(lir ptr 8
sym @op fn global
sym @past fn global
sym @plain fn global
sym @not fn global
fn @op
  sig (ptr, i32) -> i32
b0(v0: ptr, v1: i32):
  v2 = load.i8 v0 align 0 range 4
  switch v2 [0 -> b1, 1 -> b2, 2 -> b3, 3 -> b4, 4 -> b5] else b6
b1:
  v3 = add.i32 v1, v1
  ret v3
b2:
  v4 = mul.i32 v1, v1
  ret v4
b3:
  v5 = sub.i32 v1, v1
  ret v5
b4:
  v6 = iconst.i32 7
  v7 = xor.i32 v1, v6
  ret v7
b5:
  v8 = iconst.i32 3
  v9 = shl.i32 v1, v8
  ret v9
b6:
  v10 = iconst.i32 -1
  ret v10
fn @past
  sig (ptr, i32) -> i32
b0(v0: ptr, v1: i32):
  v2 = load.i8 v0 align 0 range 5
  switch v2 [0 -> b1, 1 -> b2, 2 -> b3, 3 -> b4] else b5
b1:
  v3 = add.i32 v1, v1
  ret v3
b2:
  v4 = mul.i32 v1, v1
  ret v4
b3:
  v5 = sub.i32 v1, v1
  ret v5
b4:
  v6 = iconst.i32 7
  v7 = xor.i32 v1, v6
  ret v7
b5:
  v8 = iconst.i32 3
  v9 = shl.i32 v1, v8
  ret v9
fn @plain
  sig (ptr, i32) -> i32
b0(v0: ptr, v1: i32):
  v2 = load.i8 v0 align 0
  switch v2 [0 -> b1, 1 -> b2, 2 -> b3, 3 -> b4] else b5
b1:
  v3 = add.i32 v1, v1
  ret v3
b2:
  v4 = mul.i32 v1, v1
  ret v4
b3:
  v5 = sub.i32 v1, v1
  ret v5
b4:
  v6 = iconst.i32 7
  v7 = xor.i32 v1, v6
  ret v7
b5:
  v8 = iconst.i32 3
  v9 = shl.i32 v1, v8
  ret v9
fn @not
  sig (ptr) -> i8
b0(v0: ptr):
  v1 = iconst.i8 1
  v2 = load.i8 v0 align 0 bool
  v3 = xor.i8 v2, v1
  ret v3
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the arm64 object",
    );
    // `b.hi` (the bound tests) and `uxtb` (`ubfm w, w, #0, #7`).
    assert_eq(elf_text_count(&obj, 0xFF00001F, 0x54000008), 1);
    assert_eq(elf_text_count(&obj, 0xFFFFFC00, 0x53001C00), 0);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nint op(const uint8_t *, int);\nint past(const uint8_t *, int);\nint plain(const uint8_t *, int);\nuint8_t not(const uint8_t *);\nint main(void) {\n  int w[6] = {12, 36, 0, 1, 48, 48};\n  for (uint8_t i = 0; i < 6; i++) {\n    if (i < 5 && op(&i, 6) != (i < 4 ? w[i] : 48)) return 1;\n    if (past(&i, 6) != w[i] || plain(&i, 6) != w[i]) return 2;\n  }\n  uint8_t big = 200;\n  if (plain(&big, 6) != 48) return 3;\n  uint8_t t = 1, f = 0;\n  if (not(&t) != 0 || not(&f) != 1) return 4;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// i128 comparisons on the halves, and shifts by 0, 64 and 127.
@test
fn wide_integer_compares_and_shifts_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @cmp fn global
sym @shifts fn global
fn @cmp
  sig (i64, i64, i64, i64) -> i32
b0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = wconst.i128 0x40, 0x0
  v5 = zext.i128 v0
  v6 = sext.i128 v1
  v7 = shl.i128 v6, v4
  v8 = or.i128 v7, v5
  v9 = zext.i128 v2
  v10 = sext.i128 v3
  v11 = shl.i128 v10, v4
  v12 = or.i128 v11, v9
  v13 = icmp.slt v8, v12
  v14 = icmp.ult v8, v12
  v15 = icmp.eq v8, v12
  v16 = icmp.sge v8, v12
  v17 = icmp.ule v8, v12
  v18 = zext.i32 v13
  v19 = zext.i32 v14
  v20 = zext.i32 v15
  v21 = zext.i32 v16
  v22 = zext.i32 v17
  v23 = iconst.i32 1
  v24 = iconst.i32 2
  v25 = iconst.i32 3
  v26 = iconst.i32 4
  v27 = shl.i32 v19, v23
  v28 = shl.i32 v20, v24
  v29 = shl.i32 v21, v25
  v30 = shl.i32 v22, v26
  v31 = or.i32 v18, v27
  v32 = or.i32 v31, v28
  v33 = or.i32 v32, v29
  v34 = or.i32 v33, v30
  ret v34
fn @shifts
  sig (i64, i64, i32, ptr) -> void
b0(v0: i64, v1: i64, v2: i32, v3: ptr):
  v4 = wconst.i128 0x40, 0x0
  v5 = zext.i128 v0
  v6 = sext.i128 v1
  v7 = shl.i128 v6, v4
  v8 = or.i128 v7, v5
  v9 = zext.i128 v2
  v10 = shl.i128 v8, v9
  v11 = lshr.i128 v8, v9
  v12 = ashr.i128 v8, v9
  v13 = trunc.i64 v10
  v14 = lshr.i128 v10, v4
  v15 = trunc.i64 v14
  v16 = trunc.i64 v11
  v17 = lshr.i128 v11, v4
  v18 = trunc.i64 v17
  v19 = trunc.i64 v12
  v20 = lshr.i128 v12, v4
  v21 = trunc.i64 v20
  store v13, v3 align 3
  store v15, v3+8 align 3
  store v16, v3+16 align 3
  store v18, v3+24 align 3
  store v19, v3+32 align 3
  store v21, v3+40 align 3
  ret
)";
    let drv = "#include <stdint.h>\ntypedef __int128 i128;\ntypedef unsigned __int128 u128;\nint cmp(int64_t, int64_t, int64_t, int64_t);\nvoid shifts(int64_t, int64_t, int32_t, int64_t *);\nstatic int want(i128 a, i128 b) { return (a < b) | ((u128)a < (u128)b) << 1 | (a == b) << 2 | (a >= b) << 3 | ((u128)a <= (u128)b) << 4; }\nint main(void) {\n  int64_t v[5][2] = {{0, 0}, {5, 0}, {0, -1}, {-1, -1}, {7, 1}};\n  for (int i = 0; i < 5; i++)\n    for (int j = 0; j < 5; j++) {\n      i128 a = (i128)((u128)(uint64_t)v[i][1] << 64 | (uint64_t)v[i][0]);\n      i128 b = (i128)((u128)(uint64_t)v[j][1] << 64 | (uint64_t)v[j][0]);\n      if (cmp(v[i][0], v[i][1], v[j][0], v[j][1]) != want(a, b)) return 1;\n    }\n  int n[4] = {0, 1, 64, 127};\n  for (int k = 0; k < 4; k++) {\n    int64_t o[6];\n    shifts(0x0123456789abcdefLL, (int64_t)0xfedcba9876543210ULL, n[k], o);\n    i128 x = (i128)((u128)0xfedcba9876543210ULL << 64 | 0x0123456789abcdefULL);\n    u128 l = (u128)x << n[k], r = (u128)x >> n[k];\n    i128 s = x >> n[k];\n    if (o[0] != (int64_t)l || o[1] != (int64_t)(l >> 64) || o[2] != (int64_t)r || o[3] != (int64_t)(r >> 64) || o[4] != (int64_t)s || o[5] != (int64_t)((u128)s >> 64)) return 2 + k;\n  }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// An arm64 table switch from case 0 with one column indexes the table with the scrutinee: `@t32` loads
// `ldr w0, [x16, w0, uxtw #2]` with no copy to x17. The other table switches (`lf` below) run.
@test
fn arm64_table_switches_from_zero_index_with_the_scrutinee() {
    let lir = M"(lir ptr 8
sym @t32 fn global
fn @t32
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 11
  v2 = iconst.i32 -7
  v3 = iconst.i32 300
  v4 = iconst.i32 5
  v5 = iconst.i32 0
  switch v0 [0 -> b1(v1), 1 -> b1(v2), 2 -> b1(v3), 3 -> b1(v4)] else b1(v5)
b1(v6: i32):
  ret v6
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("macos", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the macOS object",
    );
    // ldr w0, [x16, w0, uxtw #2]; no mov w17, w0.
    let ld: [u8; 4] = [0x00, 0x5A, 0x60, 0xB8];
    let mv: [u8; 4] = [0xF1, 0x03, 0x00, 0x2A];
    assert(holds(&obj, ld[0..4]) && !holds(&obj, mv[0..4]), "t32");
    let drv = M"(#include <stdint.h>
int32_t t32(int32_t);
int main(void) {
  static const int32_t w[4] = {11, -7, 300, 5};
  for (int64_t x = -3; x < 8; x++)
    if (t32((int32_t)x) != (x >= 0 && x < 4 ? w[x] : 0)) return 1;
  if (t32(-2147483647 - 1) != 0 || t32(2147483647) != 0) return 2;
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// Switches whose dense cases all pass constants to one block read the values from a table: signed i8
// cases, i16 cases with a hole the default (elsewhere) takes, two columns (f64, i32), i64 cases from 2^40,
// i32 cases near the top of the unsigned range, f32 values whose holes take the default's, and twelve
// columns of every integer width.
@test
fn switches_whose_cases_pass_constants_read_tables_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @l8 fn global
sym @l16 fn global
sym @l32 fn global
sym @l64 fn global
sym @lu fn global
sym @lf fn global
sym @lm fn global
fn @l8
  sig (i8.s) -> i64
b0(v0: i8):
  v1 = iconst.i64 -3000016
  v2 = iconst.i64 -2000013
  v3 = iconst.i64 -1000010
  v4 = iconst.i64 -7
  v5 = iconst.i64 999996
  v6 = iconst.i64 1999999
  v7 = iconst.i64 3000002
  v8 = iconst.i64 77
  switch v0 [-3 -> b1(v1), -2 -> b1(v2), -1 -> b1(v3), 0 -> b1(v4), 1 -> b1(v5), 2 -> b1(v6), 3 -> b1(v7)] else b1(v8)
b1(v9: i64):
  ret v9
fn @l16
  sig (i16.s) -> i16
b0(v0: i16):
  v1 = iconst.i16 6500
  v2 = iconst.i16 6537
  v3 = iconst.i16 6574
  v4 = iconst.i16 6648
  v5 = iconst.i16 6685
  v6 = iconst.i16 6722
  v7 = iconst.i16 6759
  switch v0 [1000 -> b1(v1), 1001 -> b1(v2), 1002 -> b1(v3), 1004 -> b1(v4), 1005 -> b1(v5), 1006 -> b1(v6), 1007 -> b1(v7)] else b2
b1(v8: i16):
  ret v8
b2:
  v9 = iconst.i16 -1
  v10 = add.i16 v0, v9
  ret v10
fn @l32
  sig (i32) -> f64
b0(v0: i32):
  v1 = fconst.f64 0x4002000000000000
  v2 = iconst.i32 -5
  v3 = fconst.f64 0x4008000000000000
  v4 = iconst.i32 -2
  v5 = fconst.f64 0x400e000000000000
  v6 = iconst.i32 1
  v7 = fconst.f64 0x4012000000000000
  v8 = iconst.i32 4
  v9 = fconst.f64 0x4015000000000000
  v10 = iconst.i32 7
  v11 = fconst.f64 0x4018000000000000
  v12 = iconst.i32 10
  v13 = fconst.f64 0x3fe0000000000000
  v14 = iconst.i32 -7
  switch v0 [5 -> b1(v1, v2), 6 -> b1(v3, v4), 7 -> b1(v5, v6), 8 -> b1(v7, v8), 9 -> b1(v9, v10), 10 -> b1(v11, v12)] else b1(v13, v14)
b1(v15: f64, v16: i32):
  v17 = sitofp.f64 v16
  v18 = fadd.f64 v15, v17
  ret v18
fn @l64
  sig (i64) -> i32
b0(v0: i64):
  v1 = iconst.i32 -9
  v2 = iconst.i32 -8
  v3 = iconst.i32 -5
  v4 = iconst.i32 0
  v5 = iconst.i32 7
  v6 = iconst.i32 16
  v7 = iconst.i32 1234
  switch v0 [1099511627776 -> b1(v1), 1099511627777 -> b1(v2), 1099511627778 -> b1(v3), 1099511627779 -> b1(v4), 1099511627780 -> b1(v5), 1099511627781 -> b1(v6)] else b1(v7)
b1(v8: i32):
  ret v8
fn @lu
  sig (i32) -> i8
b0(v0: i32):
  v1 = iconst.i8 4
  v2 = iconst.i8 2
  v3 = iconst.i8 0
  v4 = iconst.i8 5
  v5 = iconst.i8 3
  v6 = iconst.i8 1
  v7 = iconst.i8 9
  switch v0 [-16 -> b1(v1), -15 -> b1(v2), -14 -> b1(v3), -13 -> b1(v4), -12 -> b1(v5), -11 -> b1(v6)] else b1(v7)
b1(v8: i8):
  ret v8
fn @lf
  sig (i32) -> f32
b0(v0: i32):
  v1 = fconst.f32 0x3f000000
  v2 = fconst.f32 0x3fe00000
  v3 = fconst.f32 0x40880000
  v4 = fconst.f32 0x40b00000
  v5 = fconst.f32 0x41000000
  v6 = fconst.f32 0x41140000
  v7 = fconst.f32 0xc0000000
  switch v0 [0 -> b1(v1), 1 -> b1(v2), 3 -> b1(v3), 4 -> b1(v4), 6 -> b1(v5), 7 -> b1(v6)] else b1(v7)
b1(v8: f32):
  ret v8
fn @lm
  sig (i32) -> i64
b0(v0: i32):
  v1 = iconst.i8 -1
  v2 = iconst.i16 12
  v3 = iconst.i32 25
  v4 = iconst.i64 38
  v5 = iconst.i8 51
  v6 = iconst.i16 -36
  v7 = iconst.i32 -23
  v8 = iconst.i64 -10
  v9 = iconst.i8 3
  v10 = iconst.i16 16
  v11 = iconst.i32 29
  v12 = iconst.i64 42
  v13 = iconst.i8 38
  v14 = iconst.i16 -36
  v15 = iconst.i32 -10
  v16 = iconst.i64 16
  v17 = iconst.i8 42
  v18 = iconst.i16 -32
  v19 = iconst.i32 -6
  v20 = iconst.i64 20
  v21 = iconst.i8 46
  v22 = iconst.i16 -28
  v23 = iconst.i32 -2
  v24 = iconst.i64 24
  v25 = iconst.i8 -23
  v26 = iconst.i16 16
  v27 = iconst.i32 55
  v28 = iconst.i64 -6
  v29 = iconst.i8 33
  v30 = iconst.i16 -28
  v31 = iconst.i32 11
  v32 = iconst.i64 50
  v33 = iconst.i8 -11
  v34 = iconst.i16 28
  v35 = iconst.i32 -33
  v36 = iconst.i64 6
  v37 = iconst.i8 16
  v38 = iconst.i16 -32
  v39 = iconst.i32 20
  v40 = iconst.i64 -28
  v41 = iconst.i8 24
  v42 = iconst.i16 -24
  v43 = iconst.i32 28
  v44 = iconst.i64 -20
  v45 = iconst.i8 32
  v46 = iconst.i16 -16
  v47 = iconst.i32 36
  v48 = iconst.i64 -12
  v49 = iconst.i8 55
  v50 = iconst.i16 20
  v51 = iconst.i32 -15
  v52 = iconst.i64 50
  v53 = iconst.i8 15
  v54 = iconst.i16 -20
  v55 = iconst.i32 45
  v56 = iconst.i64 10
  v57 = iconst.i8 -25
  v58 = iconst.i16 40
  v59 = iconst.i32 5
  v60 = iconst.i64 -30
  v61 = iconst.i8 -6
  v62 = iconst.i16 -5
  v63 = iconst.i32 -4
  v64 = iconst.i64 -3
  v65 = iconst.i8 -2
  v66 = iconst.i16 -1
  v67 = iconst.i32 0
  v68 = iconst.i64 1
  v69 = iconst.i8 2
  v70 = iconst.i16 3
  v71 = iconst.i32 4
  v72 = iconst.i64 5
  switch v0 [0 -> b1(v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12), 1 -> b1(v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24), 2 -> b1(v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36), 3 -> b1(v37, v38, v39, v40, v41, v42, v43, v44, v45, v46, v47, v48), 4 -> b1(v49, v50, v51, v52, v53, v54, v55, v56, v57, v58, v59, v60)] else b1(v61, v62, v63, v64, v65, v66, v67, v68, v69, v70, v71, v72)
b1(v73: i8, v74: i16, v75: i32, v76: i64, v77: i8, v78: i16, v79: i32, v80: i64, v81: i8, v82: i16, v83: i32, v84: i64):
  v85 = sext.i64 v73
  v86 = iconst.i64 1
  v87 = mul.i64 v85, v86
  v88 = sext.i64 v74
  v89 = iconst.i64 2
  v90 = mul.i64 v88, v89
  v91 = add.i64 v87, v90
  v92 = sext.i64 v75
  v93 = iconst.i64 3
  v94 = mul.i64 v92, v93
  v95 = add.i64 v91, v94
  v96 = iconst.i64 4
  v97 = mul.i64 v76, v96
  v98 = add.i64 v95, v97
  v99 = sext.i64 v77
  v100 = iconst.i64 5
  v101 = mul.i64 v99, v100
  v102 = add.i64 v98, v101
  v103 = sext.i64 v78
  v104 = iconst.i64 6
  v105 = mul.i64 v103, v104
  v106 = add.i64 v102, v105
  v107 = sext.i64 v79
  v108 = iconst.i64 7
  v109 = mul.i64 v107, v108
  v110 = add.i64 v106, v109
  v111 = iconst.i64 8
  v112 = mul.i64 v80, v111
  v113 = add.i64 v110, v112
  v114 = sext.i64 v81
  v115 = iconst.i64 9
  v116 = mul.i64 v114, v115
  v117 = add.i64 v113, v116
  v118 = sext.i64 v82
  v119 = iconst.i64 10
  v120 = mul.i64 v118, v119
  v121 = add.i64 v117, v120
  v122 = sext.i64 v83
  v123 = iconst.i64 11
  v124 = mul.i64 v122, v123
  v125 = add.i64 v121, v124
  v126 = iconst.i64 12
  v127 = mul.i64 v84, v126
  v128 = add.i64 v125, v127
  ret v128
)";
    let drv = "#include <stdint.h>\nint64_t l8(int8_t); int16_t l16(int16_t); double l32(int32_t); int32_t l64(int64_t); int8_t lu(int32_t); float lf(int32_t); int64_t lm(int32_t);\nint main(void) {\n  for (int x = -128; x < 128; x++) { int64_t w = 77; switch (x) { case -3: w = -3000016ll; break; case -2: w = -2000013ll; break; case -1: w = -1000010ll; break; case 0: w = -7ll; break; case 1: w = 999996ll; break; case 2: w = 1999999ll; break; case 3: w = 3000002ll; break; } if (l8((int8_t)x) != w) return 1; }\n  for (int x = 990; x < 1012; x++) { int16_t w = (int16_t)(x - 1); switch (x) { case 1000: w = 6500; break; case 1001: w = 6537; break; case 1002: w = 6574; break; case 1004: w = 6648; break; case 1005: w = 6685; break; case 1006: w = 6722; break; case 1007: w = 6759; break; } if (l16((int16_t)x) != w) return 2; }\n  if (l16(-32768) != 32767) return 2;\n  for (int x = -3; x < 14; x++) { double w = 0.5 - 7; switch (x) { case 5: w = 2.25 + -5; break; case 6: w = 3.0 + -2; break; case 7: w = 3.75 + 1; break; case 8: w = 4.5 + 4; break; case 9: w = 5.25 + 7; break; case 10: w = 6.0 + 10; break; } if (l32(x) != w) return 3; }\n  for (int64_t d = -3; d < 9; d++) { int64_t x = 1099511627776ll + d; int32_t w = 1234; if (d >= 0 && d < 6) w = (int32_t)(d * d - 9); if (l64(x) != w) return 4; }\n  if (l64(0) != 1234 || l64(-1) != 1234) return 4;\n  for (int x = -20; x < 4; x++) { int8_t w = 9; switch (x) { case -16: w = 4; break; case -15: w = 2; break; case -14: w = 0; break; case -13: w = 5; break; case -12: w = 3; break; case -11: w = 1; break; } if (lu(x) != w) return 5; }\n  if (lu(2147483647) != 9 || lu(-2147483647 - 1) != 9) return 5;\n  for (int x = -2; x < 10; x++) { float w = -2.0f; switch (x) { case 0: w = 0.5f; break; case 1: w = 1.75f; break; case 3: w = 4.25f; break; case 4: w = 5.5f; break; case 6: w = 8.0f; break; case 7: w = 9.25f; break; } if (lf(x) != w) return 6; }\n  static const int64_t mt[6][12] = { { -1, 12, 25, 38, 51, -36, -23, -10, 3, 16, 29, 42 }, { 38, -36, -10, 16, 42, -32, -6, 20, 46, -28, -2, 24 }, { -23, 16, 55, -6, 33, -28, 11, 50, -11, 28, -33, 6 }, { 16, -32, 20, -28, 24, -24, 28, -20, 32, -16, 36, -12 }, { 55, 20, -15, 50, 15, -20, 45, 10, -25, 40, 5, -30 }, { -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5 } };\n  for (int x = -2; x < 8; x++) { int r = x >= 0 && x < 5 ? x : 5; int64_t w = 0; for (int q = 0; q < 12; q++) w += mt[r][q] * (q + 1); if (lm(x) != w) return 7; }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Dense switches whose cases go to blocks of their own branch through a table: signed i8 cases, i16
// cases with holes whose even cases pass an argument (moves past the table) and whose default passes
// another, i64 cases from 2^40, and 257 i32 cases over 300 entries sharing five blocks.
@test
fn dense_switches_branch_through_tables_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @j8 fn global
sym @j16 fn global
sym @j64 fn global
sym @jbig fn global
fn @j8
  sig (i8.s, i32) -> i32
b0(v0: i8, v1: i32):
  switch v0 [-2 -> b1, -1 -> b2, 0 -> b3, 1 -> b4, 2 -> b5, 3 -> b6] else b7
b1:
  v2 = iconst.i32 1
  v3 = mul.i32 v1, v2
  v4 = iconst.i32 -2
  v5 = add.i32 v3, v4
  ret v5
b2:
  v6 = iconst.i32 2
  v7 = mul.i32 v1, v6
  v8 = iconst.i32 -1
  v9 = add.i32 v7, v8
  ret v9
b3:
  v10 = iconst.i32 3
  v11 = mul.i32 v1, v10
  v12 = iconst.i32 0
  v13 = add.i32 v11, v12
  ret v13
b4:
  v14 = iconst.i32 4
  v15 = mul.i32 v1, v14
  v16 = iconst.i32 1
  v17 = add.i32 v15, v16
  ret v17
b5:
  v18 = iconst.i32 5
  v19 = mul.i32 v1, v18
  v20 = iconst.i32 2
  v21 = add.i32 v19, v20
  ret v21
b6:
  v22 = iconst.i32 6
  v23 = mul.i32 v1, v22
  v24 = iconst.i32 3
  v25 = add.i32 v23, v24
  ret v25
b7:
  v26 = iconst.i32 -99
  ret v26
fn @j16
  sig (i16.s, i32) -> i32
b0(v0: i16, v1: i32):
  v2 = iconst.i32 5
  switch v0 [100 -> b1(v1), 101 -> b3, 102 -> b1(v1), 104 -> b1(v1), 105 -> b4, 106 -> b1(v1), 108 -> b1(v1), 109 -> b5, 110 -> b1(v1)] else b2(v2)
b1(v3: i32):
  v4 = iconst.i32 3
  v5 = mul.i32 v3, v4
  ret v5
b2(v6: i32):
  v7 = sub.i32 v1, v6
  ret v7
b3:
  v8 = iconst.i32 707
  v9 = xor.i32 v1, v8
  ret v9
b4:
  v10 = iconst.i32 735
  v11 = xor.i32 v1, v10
  ret v11
b5:
  v12 = iconst.i32 763
  v13 = xor.i32 v1, v12
  ret v13
fn @j64
  sig (i64) -> i64
b0(v0: i64):
  switch v0 [1099511627776 -> b1, 1099511627777 -> b2, 1099511627778 -> b3, 1099511627779 -> b4, 1099511627780 -> b5, 1099511627781 -> b6] else b7
b1:
  v1 = iconst.i64 0
  v2 = add.i64 v0, v1
  ret v2
b2:
  v3 = iconst.i64 11
  v4 = add.i64 v0, v3
  ret v4
b3:
  v5 = iconst.i64 22
  v6 = add.i64 v0, v5
  ret v6
b4:
  v7 = iconst.i64 33
  v8 = add.i64 v0, v7
  ret v8
b5:
  v9 = iconst.i64 44
  v10 = add.i64 v0, v9
  ret v10
b6:
  v11 = iconst.i64 55
  v12 = add.i64 v0, v11
  ret v12
b7:
  v13 = iconst.i64 -1
  ret v13
fn @jbig
  sig (i32) -> i32
b0(v0: i32):
  switch v0 [1 -> b2, 2 -> b3, 3 -> b4, 4 -> b5, 5 -> b1, 6 -> b2, 8 -> b4, 9 -> b5, 10 -> b1, 11 -> b2, 12 -> b3, 13 -> b4, 15 -> b1, 16 -> b2, 17 -> b3, 18 -> b4, 19 -> b5, 20 -> b1, 22 -> b3, 23 -> b4, 24 -> b5, 25 -> b1, 26 -> b2, 27 -> b3, 29 -> b5, 30 -> b1, 31 -> b2, 32 -> b3, 33 -> b4, 34 -> b5, 36 -> b2, 37 -> b3, 38 -> b4, 39 -> b5, 40 -> b1, 41 -> b2, 43 -> b4, 44 -> b5, 45 -> b1, 46 -> b2, 47 -> b3, 48 -> b4, 50 -> b1, 51 -> b2, 52 -> b3, 53 -> b4, 54 -> b5, 55 -> b1, 57 -> b3, 58 -> b4, 59 -> b5, 60 -> b1, 61 -> b2, 62 -> b3, 64 -> b5, 65 -> b1, 66 -> b2, 67 -> b3, 68 -> b4, 69 -> b5, 71 -> b2, 72 -> b3, 73 -> b4, 74 -> b5, 75 -> b1, 76 -> b2, 78 -> b4, 79 -> b5, 80 -> b1, 81 -> b2, 82 -> b3, 83 -> b4, 85 -> b1, 86 -> b2, 87 -> b3, 88 -> b4, 89 -> b5, 90 -> b1, 92 -> b3, 93 -> b4, 94 -> b5, 95 -> b1, 96 -> b2, 97 -> b3, 99 -> b5, 100 -> b1, 101 -> b2, 102 -> b3, 103 -> b4, 104 -> b5, 106 -> b2, 107 -> b3, 108 -> b4, 109 -> b5, 110 -> b1, 111 -> b2, 113 -> b4, 114 -> b5, 115 -> b1, 116 -> b2, 117 -> b3, 118 -> b4, 120 -> b1, 121 -> b2, 122 -> b3, 123 -> b4, 124 -> b5, 125 -> b1, 127 -> b3, 128 -> b4, 129 -> b5, 130 -> b1, 131 -> b2, 132 -> b3, 134 -> b5, 135 -> b1, 136 -> b2, 137 -> b3, 138 -> b4, 139 -> b5, 141 -> b2, 142 -> b3, 143 -> b4, 144 -> b5, 145 -> b1, 146 -> b2, 148 -> b4, 149 -> b5, 150 -> b1, 151 -> b2, 152 -> b3, 153 -> b4, 155 -> b1, 156 -> b2, 157 -> b3, 158 -> b4, 159 -> b5, 160 -> b1, 162 -> b3, 163 -> b4, 164 -> b5, 165 -> b1, 166 -> b2, 167 -> b3, 169 -> b5, 170 -> b1, 171 -> b2, 172 -> b3, 173 -> b4, 174 -> b5, 176 -> b2, 177 -> b3, 178 -> b4, 179 -> b5, 180 -> b1, 181 -> b2, 183 -> b4, 184 -> b5, 185 -> b1, 186 -> b2, 187 -> b3, 188 -> b4, 190 -> b1, 191 -> b2, 192 -> b3, 193 -> b4, 194 -> b5, 195 -> b1, 197 -> b3, 198 -> b4, 199 -> b5, 200 -> b1, 201 -> b2, 202 -> b3, 204 -> b5, 205 -> b1, 206 -> b2, 207 -> b3, 208 -> b4, 209 -> b5, 211 -> b2, 212 -> b3, 213 -> b4, 214 -> b5, 215 -> b1, 216 -> b2, 218 -> b4, 219 -> b5, 220 -> b1, 221 -> b2, 222 -> b3, 223 -> b4, 225 -> b1, 226 -> b2, 227 -> b3, 228 -> b4, 229 -> b5, 230 -> b1, 232 -> b3, 233 -> b4, 234 -> b5, 235 -> b1, 236 -> b2, 237 -> b3, 239 -> b5, 240 -> b1, 241 -> b2, 242 -> b3, 243 -> b4, 244 -> b5, 246 -> b2, 247 -> b3, 248 -> b4, 249 -> b5, 250 -> b1, 251 -> b2, 253 -> b4, 254 -> b5, 255 -> b1, 256 -> b2, 257 -> b3, 258 -> b4, 260 -> b1, 261 -> b2, 262 -> b3, 263 -> b4, 264 -> b5, 265 -> b1, 267 -> b3, 268 -> b4, 269 -> b5, 270 -> b1, 271 -> b2, 272 -> b3, 274 -> b5, 275 -> b1, 276 -> b2, 277 -> b3, 278 -> b4, 279 -> b5, 281 -> b2, 282 -> b3, 283 -> b4, 284 -> b5, 285 -> b1, 286 -> b2, 288 -> b4, 289 -> b5, 290 -> b1, 291 -> b2, 292 -> b3, 293 -> b4, 295 -> b1, 296 -> b2, 297 -> b3, 298 -> b4, 299 -> b5] else b6
b1:
  v1 = iconst.i32 1
  ret v1
b2:
  v2 = iconst.i32 2
  ret v2
b3:
  v3 = iconst.i32 5
  ret v3
b4:
  v4 = iconst.i32 10
  ret v4
b5:
  v5 = iconst.i32 17
  ret v5
b6:
  v6 = iconst.i32 0
  ret v6
)";
    let drv = "#include <stdint.h>\nint32_t j8(int8_t, int32_t); int32_t j16(int16_t, int32_t); int64_t j64(int64_t); int32_t jbig(int32_t);\nint main(void) {\n  for (int x = -128; x < 128; x++) { int32_t w = x >= -2 && x <= 3 ? 1000 * (x + 3) + x : -99; if (j8((int8_t)x, 1000) != w) return 1; }\n  for (int x = 90; x < 120; x++) { int32_t w; int in = x >= 100 && x <= 110 && x != 103 && x != 107; if (!in) w = 40 - 5; else if (x % 2 == 0) w = 40 * 3; else w = 40 ^ (x * 7); if (j16((int16_t)x, 40) != w) return 2; }\n  if (j16(-32768, 40) != 35 || j16(32767, 40) != 35) return 2;\n  for (int64_t d = -3; d < 9; d++) { int64_t x = 1099511627776ll + d; int64_t w = d >= 0 && d < 6 ? x + d * 11 : -1; if (j64(x) != w) return 3; }\n  if (j64(0) != -1 || j64(-1) != -1) return 3;\n  for (int x = -5; x < 310; x++) { int32_t w = x >= 0 && x < 300 && x % 7 ? (x % 5) * (x % 5) + 1 : 0; if (jbig(x) != w) return 4; }\n  if (jbig(-2147483647 - 1) != 0 || jbig(2147483647) != 0) return 4;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Switches with a case of 0 (arm64 `cbz`): `last` tests it last, its block next (the default's is cold:
// the branch inverts to it, `cbnz`), `first` tests it first, `byte` on an 8-bit value, `wide` on a 64-bit one.
@test
fn switch_cases_of_zero_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @last fn global
sym @first fn global
sym @byte fn global
sym @wide fn global
fn @last
  sig (i32) -> i32
b0(v0: i32):
  switch v0 [3 -> b2, 0 -> b1] else b3
b1:
  v1 = iconst.i32 10
  ret v1
b2:
  v2 = iconst.i32 20
  ret v2
b3: cold
  v3 = iconst.i32 30
  ret v3
fn @first
  sig (i32) -> i32
b0(v0: i32):
  switch v0 [0 -> b3, 7 -> b2, 9 -> b1] else b1
b1:
  v1 = iconst.i32 1
  ret v1
b2:
  v2 = iconst.i32 2
  ret v2
b3:
  v3 = iconst.i32 3
  ret v3
fn @byte
  sig (i8) -> i32
b0(v0: i8):
  switch v0 [0 -> b1, 5 -> b2] else b3
b1:
  v1 = iconst.i32 1
  ret v1
b2:
  v2 = iconst.i32 2
  ret v2
b3:
  v3 = iconst.i32 3
  ret v3
fn @wide
  sig (i64) -> i32
b0(v0: i64):
  switch v0 [8 -> b2, 0 -> b1] else b3
b1:
  v1 = iconst.i32 1
  ret v1
b2:
  v2 = iconst.i32 2
  ret v2
b3:
  v3 = iconst.i32 3
  ret v3
)";
    let drv = "#include <stdint.h>\nint32_t last(int32_t);\nint32_t first(int32_t);\nint32_t byte(uint8_t);\nint32_t wide(int64_t);\nint main(void) {\n  if (last(0) != 10 || last(3) != 20 || last(1) != 30 || last(-1) != 30) return 1;\n  if (first(0) != 3 || first(7) != 2 || first(9) != 1 || first(4) != 1) return 2;\n  if (byte(0) != 1 || byte(5) != 2 || byte(255) != 3) return 3;\n  if (wide(0) != 1 || wide(8) != 2 || wide(1LL << 32) != 3) return 4;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Float selects on a comparison with +0.0 as one side (x86-64: the mask's other half alone, `andnps` or
// `andps`): `lo` gives 0 below 0, `hi` gives 0 unless above 1, in both widths; a NaN takes the false side.
@test
fn float_selects_of_zero_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @lo fn global
sym @hi fn global
sym @lo64 fn global
fn @lo
  sig (f32) -> f32
b0(v0: f32):
  v1 = fconst.f32 0x0
  v2 = fcmp.olt v0, v1
  v3 = select.f32 v2, v1, v0
  ret v3
fn @hi
  sig (f32) -> f32
b0(v0: f32):
  v1 = fconst.f32 0x0
  v2 = fconst.f32 0x3f800000
  v3 = fcmp.ogt v0, v2
  v4 = select.f32 v3, v0, v1
  ret v4
fn @lo64
  sig (f64) -> f64
b0(v0: f64):
  v1 = fconst.f64 0x0
  v2 = fcmp.olt v0, v1
  v3 = select.f64 v2, v1, v0
  ret v3
)";
    let drv = "#include <math.h>\nfloat lo(float);\nfloat hi(float);\ndouble lo64(double);\nint main(void) {\n  if (lo(-2.5f) != 0.0f || signbit(lo(-2.5f)) || lo(0.75f) != 0.75f || !isnan(lo(NAN))) return 1;\n  if (hi(2.5f) != 2.5f || hi(0.5f) != 0.0f || signbit(hi(0.5f)) || hi(NAN) != 0.0f) return 2;\n  if (lo64(-1e300) != 0.0 || lo64(3.0) != 3.0 || !isnan(lo64(NAN))) return 3;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A select of a value and that value plus 1 is the value plus the condition on wasm32 (`lv::FOLD_SINC`):
// `@up` is local.get 0, local.get 0, local.get 1, i32.lt_u, i32.add; `@down` takes the sum on its false side
// (the condition inverted) and `@up64` widens the condition; `@nz`'s test with 0 adds 1, not the tested
// value, and `@raw`'s condition, any nonzero byte, stays a select. All give the C results.
@test
fn selects_of_a_value_and_its_increment_add_the_condition() {
    let lir = M"(lir ptr 8
sym @up fn global
sym @down fn global
sym @up64 fn global
sym @nz fn global
sym @raw fn global
fn @up
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 1
  v3 = icmp.ult v0, v1
  v4 = add.i32 v0, v2
  v5 = select.i32 v3, v4, v0
  ret v5
fn @down
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 1
  v3 = icmp.slt v0, v1
  v4 = add.i32 v0, v2
  v5 = select.i32 v3, v0, v4
  ret v5
fn @up64
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = icmp.ne v0, v1
  v4 = add.i64 v0, v2
  v5 = select.i64 v3, v4, v0
  ret v5
fn @nz
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 1
  v3 = iconst.i32 0
  v4 = icmp.ne v1, v3
  v5 = add.i32 v0, v2
  v6 = select.i32 v4, v5, v0
  ret v6
fn @raw
  sig (i32, i8) -> i32
b0(v0: i32, v1: i8):
  v2 = iconst.i32 1
  v3 = add.i32 v0, v2
  v4 = select.i32 v1, v3, v0
  ret v4
)";
    let mut obj = Vector::<u8>::new();
    let w = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&w, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    let up: [u8; 9] = [0x20, 0x00, 0x20, 0x00, 0x20, 0x01, 0x49, 0x6A, 0x0B];
    assert(holds(&obj, up[0..9]), "up");
    let drv = M"(#include <stdint.h>
int32_t up(int32_t, int32_t);
int32_t down(int32_t, int32_t);
int64_t up64(int64_t, int64_t);
int32_t nz(int32_t, int32_t);
int32_t raw(int32_t, int8_t);
int main(void) {
  if (raw(5, 2) != 6 || raw(5, -128) != 6 || raw(5, 0) != 5) return 4;
  static const int32_t v[5] = {-2147483647 - 1, -1, 0, 5, 2147483647};
  for (int i = 0; i < 5; i++)
    for (int k = 0; k < 5; k++) {
      int32_t x = v[i], y = v[k];
      if (up(x, y) != ((uint32_t)x < (uint32_t)y ? (int32_t)((uint32_t)x + 1) : x)) return 1;
      if (down(x, y) != (x < y ? x : (int32_t)((uint32_t)x + 1))) return 2;
      if (up64(x, y) != (x != y ? (int64_t)x + 1 : (int64_t)x)) return 3;
      if (nz(x, y) != (y != 0 ? (int32_t)((uint32_t)x + 1) : x)) return 4;
      if (raw(x, (int8_t)k) != (k != 0 ? (int32_t)((uint32_t)x + 1) : x)) return 5;
    }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// Checked sums and differences, unsigned and signed, of 32 and 64 bits, each value or its flag chosen (wasm32
// reads the operands from their locals and writes the value to its own, which may be the second operand's):
// on the edges of each range they give what C's overflow builtins do.
@test
fn checked_sums_and_differences_choose_by_their_flags() {
    let lir = M"(lir ptr 8
sym @au fn global
sym @as fn global
sym @su fn global
sym @ss fn global
fn @au
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 -1
  v3, v4 = addo.u.i32 v0, v1
  v5 = select.i32 v4, v2, v3
  ret v5
fn @as
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 77
  v3, v4 = addo.s.i64 v0, v1
  v5 = select.i64 v4, v2, v3
  ret v5
fn @su
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 5
  v3, v4 = subo.u.i64 v0, v1
  v5 = select.i64 v4, v2, v3
  ret v5
fn @ss
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 9
  v3, v4 = subo.s.i32 v0, v1
  v5 = select.i32 v4, v2, v3
  ret v5
)";
    let drv = M"(#include <stdint.h>
uint32_t au(uint32_t, uint32_t);
int64_t as(int64_t, int64_t);
uint64_t su(uint64_t, uint64_t);
int32_t ss(int32_t, int32_t);
int main(void) {
  static const uint64_t v[8] = {0, 1, 2, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 0x7FFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF};
  for (int i = 0; i < 8; i++)
    for (int k = 0; k < 8; k++) {
      uint32_t r32;
      uint64_t r64;
      int32_t s32;
      int64_t s64;
      uint32_t a = (uint32_t)v[i], b = (uint32_t)v[k];
      if (au(a, b) != (__builtin_add_overflow(a, b, &r32) ? 0xFFFFFFFF : r32)) return 1;
      if (as((int64_t)v[i], (int64_t)v[k]) != (__builtin_add_overflow((int64_t)v[i], (int64_t)v[k], &s64) ? 77 : s64)) return 2;
      if (su(v[i], v[k]) != (__builtin_sub_overflow(v[i], v[k], &r64) ? 5 : r64)) return 3;
      if (ss((int32_t)a, (int32_t)b) != (__builtin_sub_overflow((int32_t)a, (int32_t)b, &s32) ? 9 : s32)) return 4;
    }
  return 0;
}
)";
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A 64-bit extension of a 32-bit value that only comparisons with a register and address sums read takes
// no register of its own (`lv::FOLD_XUSE`): arm64 compares and adds the narrow register extended (`cmp
// x, w, uxtw`, `add x, x, w, uxtw #2`), and a load that takes the sum extends its index. `at` bounds an
// index and reads the element; `bump` reads it, adds 1 and writes it back, so its address is a value.
@test
fn an_extended_index_a_bound_compares_takes_no_copy() {
    let lir = M"(lir ptr 8
sym @at fn global
sym @bump fn global
fn @at
  sig (ptr, i32, i64) -> i32
b0(v0: ptr, v1: i32, v2: i64):
  v3 = zext.i64 v1
  v4 = icmp.ult v3, v2
  br v4, b1, b2
b1:
  v5 = ptradd v0, v3 * 4
  v6 = load.i32 v5 align 2
  ret v6
b2:
  v7 = iconst.i32 0
  ret v7
fn @bump
  sig (ptr, i32, i64) -> i32
b0(v0: ptr, v1: i32, v2: i64):
  v3 = zext.i64 v1
  v4 = icmp.ult v3, v2
  br v4, b1, b2
b1:
  v5 = ptradd v0, v3 * 4
  v6 = load.i32 v5 align 2
  v7 = iconst.i32 1
  v8 = add.i32 v6, v7
  store v8, v5 align 2
  ret v8
b2:
  v9 = iconst.i32 0
  ret v9
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the Linux x86-64 object",
    );
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the Linux arm64 object",
    );
    // `cmp xn, wm, uxtw` in both; `ldr wt, [xn, wm, uxtw #2]` in both `at` and `bump` (multi-use FOLD_XIDX),
    // and `str wt, [xn, wm, uxtw #2]` in `bump` (no separate `add xd, xn, wm, uxtw #2`).
    assert_eq(elf_text_count(&obj, 0xFFE0FC1F, 0xEB20401F), 2);
    assert_eq(elf_text_count(&obj, 0xFFE0FC00, 0xB8605800), 2);
    assert_eq(elf_text_count(&obj, 0xFFE0FC00, 0xB8205800), 1);
    assert_eq(elf_text_count(&obj, 0xFFE0FC00, 0x8B204800), 0);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nint32_t at(const int32_t *, uint32_t, int64_t);\nint32_t bump(int32_t *, uint32_t, int64_t);\nint main(void) {\n  int32_t a[4] = {10, 20, 30, 40};\n  if (at(a, 2, 4) != 30 || at(a, 3, 4) != 40 || at(a, 4, 4) != 0 || at(a, 0xFFFFFFFFu, 4) != 0) return 1;\n  if (bump(a, 1, 4) != 21 || a[1] != 21 || bump(a, 7, 4) != 0 || a[3] != 40) return 2;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// A branch whose taken edge enters the block that follows, its moves made before the branch, falls into
// that block: the other edge alone branches, and no jump follows the branch. `sums`' entry passes the
// loop its first index and a sum of 0, or leaves when the index is past the bound; the loop's exit is
// the same block, laid out after the loop.
@test
fn a_branch_into_the_next_block_after_its_moves_falls_through() {
    let lir = M"(lir ptr 8
sym @sums fn global
fn @sums
  sig (ptr, i64, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = icmp.ult v1, v2
  br v5, b1(v1, v3), b2
b1(v6: i64, v7: i64):
  v8 = add.i64 v7, v6
  store v8, v0 align 3
  v9 = add.i64 v6, v4
  v10 = icmp.ult v9, v2
  br v10, b1(v9, v8), b2
b2:
  ret v2
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the Linux x86-64 object",
    );
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the Linux arm64 object",
    );
    // No `b`.
    assert_eq(elf_text_count(&obj, 0xFC000000, 0x14000000), 0);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nint64_t sums(int64_t *, int64_t, int64_t);\nint main(void) {\n  int64_t out = -1;\n  if (sums(&out, 5, 4) != 4 || out != -1) return 1;\n  if (sums(&out, 0, 4) != 4 || out != 6) return 2;\n  if (sums(&out, 3, 5) != 5 || out != 7) return 3;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// A branch on a register whose value an edge passes to a parameter that takes that register (a zero
// extension of the tested load): the argument is in its home, so that edge's other move runs before the
// branch, which falls through into the next block. No jump over a block of moves.
@test
fn a_tested_register_passed_in_its_home_keeps_the_moves_before_the_branch() {
    let lir = M"(lir ptr 8
sym @find fn global
fn @find
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = load.i16 v0+10 align 1
  v3 = zext.i64 v2
  v4 = iconst.i16 0
  v5 = icmp.eq v2, v4
  v6 = iconst.i64 0
  br v5, b2(v6, v3), b1
b1:
  v7 = mul.i64 v3, v1
  v8 = load.i64 v0+16 align 3
  v9 = add.i64 v7, v8
  jmp b2(v9, v3)
b2(v10: i64, v11: i64):
  v12 = add.i64 v10, v11
  ret v12
)";
    let mut o = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut o),
        "the arm64 object",
    );
    // One `cbz` or `cbnz`, no `b`.
    assert_eq(elf_text_count(&o, 0x7E000000, 0x34000000), 1);
    assert_eq(elf_text_count(&o, 0xFC000000, 0x14000000), 0);
}

// A branch on a call's `bool` result (`i8.b`: 0 or 1) tests its low bit in one instruction, whatever the
// callee left above it; a result that may be any byte is tested as a byte. The functions give the C
// results on the host.
@test
fn a_bool_result_is_tested_by_its_low_bit() {
    let lir = M"(lir ptr 8
sym @flag fn global
sym @byte fn global
sym @pass fn global
sym @pred fn global ext
sym @code fn global ext
fn @flag
  sig (i64) -> i64
b0(v0: i64):
  v1 = call.i8 @pred(v0) : (i64) -> i8.b
  v2 = iconst.i64 10
  v3 = iconst.i64 20
  br v1, b1, b2
b1:
  ret v2
b2:
  ret v3
fn @byte
  sig (i64) -> i64
b0(v0: i64):
  v1 = call.i8 @code(v0) : (i64) -> i8
  v2 = iconst.i64 10
  v3 = iconst.i64 20
  br v1, b1, b2
b1:
  ret v2
b2:
  ret v3
fn @pass
  sig (i64) -> i8
b0(v0: i64):
  v1 = call.i8 @pred(v0) : (i64) -> i8.b
  ret v1
)";
    let mut o = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut o),
        "the arm64 object",
    );
    // One `tbz` or `tbnz` of bit 0 of w0 (the `bool`), one `tst w0, #0xff` (the byte).
    assert_eq(elf_text_count(&o, 0x7EF8001F, 0x36000000), 1);
    assert_eq(elf_text_count(&o, 0xFFFFFFFF, 0x72001C1F), 1);
    // A body that returns a byte jumps to the callee whose `bool` result it returns (`Package.tail`): two
    // calls are left on each target.
    o.truncate(0);
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), TAIL, &mut o),
        "the arm64 object",
    );
    assert_eq(elf_text_count(&o, 0xFC000000, 0x94000000), 2);
    let mut x = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), TAIL, &mut x),
        "the x86-64 object",
    );
    let (off, size) = elf_text(&x);
    let mut calls: u32 = 0;
    for at in off..off + size - 4 {
        calls += (x[at] == 0xE8 && x[at + 1] == 0 && x[at + 2] == 0 && x[at + 3] == 0 && x[at + 4] == 0) as u32;
    }
    assert_eq(calls, 2);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdbool.h>
#include <stdint.h>
uint64_t flag(uint64_t);
uint64_t byte(uint64_t);
uint8_t pass(uint64_t);
bool pred(uint64_t x) { return x > 5; }
uint8_t code(uint64_t x) { return (uint8_t)(x * 2); }
int main(void) {
  if (flag(9) != 10 || flag(3) != 20) return 1;
  if (byte(1) != 10 || byte(0) != 20 || byte(128) != 20) return 2;
  if (pass(9) != 1 || pass(3) != 0) return 3;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_native_with(lir, drv, TAIL), 0);
}

// Two selects of a block on one folded comparison compare once: the second reads the flags the first
// left, though a load is between them. The function gives the C results on the host.
@test
fn selects_on_one_comparison_compare_once() {
    let lir = M"(lir ptr 8
sym @pick fn global
fn @pick
  sig (i64, i64, ptr, i64) -> i64
b0(v0: i64, v1: i64, v2: ptr, v3: i64):
  v4 = icmp.slt v0, v1
  v5 = select.i64 v4, v0, v1
  v6 = load.i64 v2 align 3
  v7 = select.i64 v4, v6, v3
  v8 = add.i64 v5, v7
  ret v8
)";
    let linux = tgt::axis_index("linux", false);
    let mut o = Vector::<u8>::new();
    assert(object_of(lir, linux, tgt::axis_index("aarch64", true), 0, &mut o), "the arm64 object");
    // One `cmp` of two registers, two `csel`.
    assert_eq(elf_text_count(&o, 0x7F20001F, 0x6B00001F), 1);
    assert_eq(elf_text_count(&o, 0x7FE00C00, 0x1A800000), 2);
    let mut x = Vector::<u8>::new();
    assert(object_of(lir, linux, tgt::axis_index("x86_64", true), 0, &mut x), "the x86-64 object");
    // One 64-bit `cmp` of two registers (REX.W 39 or 3B).
    let (off, size) = elf_text(&x);
    let mut cmps: u32 = 0;
    for at in off..off + size - 1 {
        cmps += (x[at] == 0x48 && (x[at + 1] == 0x39 || x[at + 1] == 0x3B)) as u32;
    }
    assert_eq(cmps, 1);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int64_t pick(int64_t, int64_t, int64_t *, int64_t);
int main(void) {
  int64_t m = 100;
  if (pick(1, 5, &m, 7) != 101) return 1;
  if (pick(5, 1, &m, 7) != 8) return 2;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// An `and` or `or` of a comparison and a value that is 0 or 1 (a `bool` load) is one conditional select
// on the comparison's flags on arm64: the value where they let it decide, else 0 or 1; no flag is set
// into a register. A chain of comparisons joins the same way. The functions give the C results on the host.
@test
fn a_comparison_joins_a_flag_in_one_select() {
    let lir = M"(lir ptr 8
sym @either fn global
sym @both fn global
sym @any fn global
fn @either
  sig (i64, i64, ptr) -> i8.b
b0(v0: i64, v1: i64, v2: ptr):
  v3 = load.i8 v2 align 0 bool
  v4 = icmp.eq v0, v1
  v5 = or.i8 v4, v3
  ret v5
fn @both
  sig (i64, i64, ptr) -> i8.b
b0(v0: i64, v1: i64, v2: ptr):
  v3 = load.i8 v2 align 0 bool
  v4 = icmp.eq v0, v1
  v5 = and.i8 v3, v4
  ret v5
fn @any
  sig (i64, i64, i64, ptr) -> i8.b
b0(v0: i64, v1: i64, v2: i64, v3: ptr):
  v4 = load.i8 v3 align 0 bool
  v5 = icmp.eq v0, v1
  v6 = icmp.eq v0, v2
  v7 = or.i8 v5, v6
  v8 = or.i8 v7, v4
  ret v8
)";
    let mut o = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut o),
        "the arm64 object",
    );
    // No `cset` (csinc of the zero register twice), two `csinc` and one `csel` with the zero register, and
    // one `ccmp`.
    assert_eq(elf_text_count(&o, 0x7FFF0FE0, 0x1A9F07E0), 0);
    assert_eq(elf_text_count(&o, 0x7FFF0C00, 0x1A9F0400), 2);
    assert_eq(elf_text_count(&o, 0x7FFF0C00, 0x1A9F0000), 1);
    assert_eq(elf_text_count(&o, 0x7FE00C10, 0x7A400000), 1);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdbool.h>
#include <stdint.h>
bool either(uint64_t, uint64_t, bool *);
bool both(uint64_t, uint64_t, bool *);
bool any(uint64_t, uint64_t, uint64_t, bool *);
int main(void) {
  bool t = true, f = false;
  if (!either(1, 1, &f) || !either(1, 2, &t) || either(1, 2, &f)) return 1;
  if (!both(1, 1, &t) || both(1, 1, &f) || both(1, 2, &t)) return 2;
  if (!any(1, 1, 2, &f) || !any(1, 2, 1, &f) || !any(1, 2, 3, &t) || any(1, 2, 3, &f)) return 3;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// A branch on two comparisons locks the values its conditions read, not the arguments its edges pass: an
// argument read through a view (a zero extension of a shifted 32-bit value) is its edge's still, so a
// comparison may evict it. `@f`'s loop leaves with ten such arguments, which fill the registers, and
// its first comparison builds two 64-bit constants: the x86-64 generator compiles it (it ran out of
// registers when every such argument stayed locked), and the body gives the C sum.
@test
fn a_conjunction_branch_locks_no_argument_read_through_a_view() {
    let lir = M"(lir ptr 8
sym @f fn global
fn @f
  sig (ptr, i64, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64):
  v3 = iconst.i32 1
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i64 1250999896491
  v7 = iconst.i64 1250999896492
  jmp b1(v4)
b1(v8: i64):
  v9 = load.i32 v0 align 2
  v10 = lshr.i32 v9, v3
  v11 = zext.i64 v10
  v12 = load.i32 v0+4 align 2
  v13 = lshr.i32 v12, v3
  v14 = zext.i64 v13
  v15 = load.i32 v0+8 align 2
  v16 = lshr.i32 v15, v3
  v17 = zext.i64 v16
  v18 = load.i32 v0+12 align 2
  v19 = lshr.i32 v18, v3
  v20 = zext.i64 v19
  v21 = load.i32 v0+16 align 2
  v22 = lshr.i32 v21, v3
  v23 = zext.i64 v22
  v24 = load.i32 v0+20 align 2
  v25 = lshr.i32 v24, v3
  v26 = zext.i64 v25
  v27 = load.i32 v0+24 align 2
  v28 = lshr.i32 v27, v3
  v29 = zext.i64 v28
  v30 = load.i32 v0+28 align 2
  v31 = lshr.i32 v30, v3
  v32 = zext.i64 v31
  v33 = load.i32 v0+32 align 2
  v34 = lshr.i32 v33, v3
  v35 = zext.i64 v34
  v36 = load.i32 v0+36 align 2
  v37 = lshr.i32 v36, v3
  v38 = zext.i64 v37
  v39 = add.i64 v8, v5
  v40 = icmp.ult v6, v7
  v41 = icmp.ult v39, v2
  v42 = and.i8 v40, v41
  br v42, b1(v39), b2(v11, v14, v17, v20, v23, v26, v29, v32, v35, v38)
b2(v43: i64, v44: i64, v45: i64, v46: i64, v47: i64, v48: i64, v49: i64, v50: i64, v51: i64, v52: i64):
  v53 = add.i64 v43, v44
  v54 = add.i64 v53, v45
  v55 = add.i64 v54, v46
  v56 = add.i64 v55, v47
  v57 = add.i64 v56, v48
  v58 = add.i64 v57, v49
  v59 = add.i64 v58, v50
  v60 = add.i64 v59, v51
  v61 = add.i64 v60, v52
  ret v61
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int64_t f(const uint32_t *, int64_t, int64_t);
int main(void) {
  uint32_t a[10];
  int64_t want = 0;
  for (int k = 0; k < 10; k++) {
    a[k] = 0x80000001u + (uint32_t)k * 0x10203u;
    want += a[k] >> 1;
  }
  if (f(a, 0, 5) != want || f(a, 0, 0) != want) return 1;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// Binary Stein GCD compiles natively without shift-bounds traps and with a branchless `select` loop body,
// producing exact results across edge cases.
@test
fn binary_gcd_compiles_branchless_without_shift_traps() {
    if !nat::supported(tgt::host_os(), tgt::host_isa()) {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(@noinline
fn gcd_u64(a0: u64, b0: u64) u64 {
    if a0 == 0 {
        return b0;
    }
    if b0 == 0 {
        return a0;
    }
    let za = a0.trailing_zeros() as u64;
    let zb = b0.trailing_zeros() as u64;
    let shift = if za < zb {
        za
    } else {
        zb
    };
    let mut a = a0 >> za;
    let mut b = b0 >> zb;
    for _t in 0..128 {
        if a == b {
            break;
        }
        if a > b {
            a -= b;
            a >>= a.trailing_zeros() as u64;
        } else {
            b -= a;
            b >>= b.trailing_zeros() as u64;
        }
    }
    return a << shift;
}

fn main() i32 {
    if gcd_u64(0, 0) != 0 {
        return 1;
    }
    if gcd_u64(0, 42) != 42 || gcd_u64(42, 0) != 42 {
        return 2;
    }
    if gcd_u64(48, 18) != 6 || gcd_u64(18, 48) != 6 {
        return 3;
    }
    if gcd_u64(1071, 462) != 21 || gcd_u64(17, 13) != 1 {
        return 4;
    }
    if gcd_u64(1u64 << 63, 1u64 << 60) != 1u64 << 60 {
        return 5;
    }
    if gcd_u64(u64::MAX, u64::MAX - 1) != 1 {
        return 6;
    }
    return 0;
}
)",
    );
    let r = cli::superc_env_in(p.dir(), "SC_LIR_PRINT", "gcd_u64", "build --profile=bench main.spc -o bin");
    if !r.ok() {
        r.show();
    }
    assert(r.ok(), "binary gcd builds");
    assert(!r.out_has("panic"), "shift-bounds traps are eliminated");
    assert(r.out_has("ctz.nz.i64") && r.out_has("select.i64"), "loop body is if-converted");
    assert_eq(p.run_bin(), 0);
}

// A `zext.i64` view of an overflow flag (`VFLAG`, `FOLD_VIEW`) must mark the flag value wide in
// `Live::wide` so spilling it across a call stores the full 64-bit zero-extended word rather than a
// single byte (which left uninitialized stack garbage in bytes 1..7 for x86-64 `mem_home` ALU folds
// and 64-bit `materialize` loads across edges).
@test
fn spilled_zero_extended_overflow_flag_stores_full_word() {
    let lir = M"(lir ptr 8
sym @sink fn global
sym @add_flags fn global
sym @flag_edge fn global
fn @add_flags
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3, v4 = addo.u.i64 v0, v1
  v5, v6 = addo.u.i64 v3, v2
  v7 = zext.i64 v4
  v8 = zext.i64 v6
  v9 = call.i64 @sink(v5) : (i64) -> i64
  v10 = or.i64 v7, v8
  v11 = add.i64 v10, v9
  ret v11
fn @flag_edge
  sig (i64, i64, i8) -> i64
b0(v0: i64, v1: i64, v2: i8):
  v3, v4 = addo.u.i64 v0, v1
  v5 = zext.i64 v4
  v6 = call.i64 @sink(v3) : (i64) -> i64
  br v2, b1(v5), b2(v6)
b1(v7: i64):
  ret v7
b2(v8: i64):
  ret v8
)";
    let mut x64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut x64), "x86_64");
    let mut a64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a64), "arm64");
    let drv = M"(#include <stdint.h>
uint64_t add_flags(uint64_t, uint64_t, uint64_t);
uint64_t flag_edge(uint64_t, uint64_t, uint8_t);
__attribute__((noinline)) uint64_t sink(uint64_t x) { return x & 7; }
__attribute__((noinline)) void poison_stack(void) {
  volatile uint8_t buf[256];
  for (int i = 0; i < 256; i++) buf[i] = 0xAA;
}
int main(void) {
  uint64_t max = UINT64_MAX;
  poison_stack();
  if (add_flags(1, 2, 3) != (0u | 6u)) return 1;
  poison_stack();
  if (add_flags(max, 1, 2) != (1u + 2u)) return 2;
  poison_stack();
  if (add_flags(1, 2, max) != (1u + 2u)) return 3;
  poison_stack();
  if (add_flags(max, 2, max) != (1u + 0u)) return 4;
  poison_stack();
  if (flag_edge(1, 2, 1) != 0u) return 5;
  poison_stack();
  if (flag_edge(max, 1, 1) != 1u) return 6;
  poison_stack();
  if (flag_edge(1, 2, 0) != 3u) return 7;
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

@test
fn tpde_local_codegen_flag_reuse_zero_idiom_elide_and_late_remat() {
    let lir = M"(lir ptr 8
sym @fp_zero fn global
sym @subo_sel_loop fn global
sym @bool_param_loop fn global
sym @sink_u64 fn global
sym @late_remat_const fn global
fn @fp_zero
  sig (f32) -> f32
b0(v0: f32):
  v1 = fconst.f32 0x0
  v2 = fcmp.olt v0, v1
  v3 = select.f32 v2, v1, v0
  ret v3
fn @subo_sel_loop
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  jmp b1(v0, v2)
b1(v3: i64, v4: i64):
  v5 = iconst.i64 0
  v6 = icmp.eq v3, v5
  br v6, b3, b2
b2:
  v7, v8 = subo.u.i64 v3, v1
  v9 = iconst.i64 0
  v10 = select.i64 v8, v9, v7
  v11 = add.i64 v4, v10
  jmp b1(v10, v11)
b3:
  ret v4
fn @bool_param_loop
  sig (i64, ptr, i8) -> i64
  bool p2
b0(v0: i64, v1: ptr, v2: i8):
  jmp b1(v0, v2)
b1(v3: i64, v4: i8):
  v5 = iconst.i64 0
  v6 = icmp.eq v3, v5
  br v6, b5, b2
b2:
  v7 = iconst.i64 1
  v8 = sub.i64 v3, v7
  br v4, b3, b4
b3:
  store v8, v1 align 3
  jmp b1(v8, v4)
b4:
  v9 = iconst.i64 3
  v10 = icmp.eq v8, v9
  jmp b1(v8, v10)
b5:
  v11 = zext.i64 v4
  ret v11
fn @late_remat_const
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 -3750763034362895579
  v3 = iconst.i64 1099511628211
  v4 = iconst.i64 0
  v5 = icmp.eq v0, v4
  br v5, b3(v2), b1(v4, v2)
b1(v6: i64, v7: i64):
  v8 = xor.i64 v7, v6
  v9 = mul.i64 v8, v3
  v10 = iconst.i64 1
  v11 = add.i64 v6, v10
  v12 = icmp.ult v11, v0
  br v12, b1(v11, v9), b2
b2:
  jmp b3(v9)
b3(v13: i64):
  v14 = call.i64 @sink_u64(v13) : (i64) -> i64
  v15 = iconst.i64 0
  jmp b4(v15, v14)
b4(v16: i64, v17: i64):
  v18 = icmp.ult v16, v1
  br v18, b5, b6
b5:
  v19 = xor.i64 v17, v2
  v20 = mul.i64 v19, v3
  v21 = iconst.i64 1
  v22 = add.i64 v16, v21
  jmp b4(v22, v20)
b6:
  ret v17
)";
    let mut a64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a64), "linux a64");
    let (off, sz) = elf_text(&a64);
    let mut movi_zero: u32 = 0;
    let mut fmov_zr: u32 = 0;
    let mut cset_n: u32 = 0;
    let mut b_plus4: u32 = 0;
    let mut tst_ff: u32 = 0;
    let mut tbnz_n: u32 = 0;
    for w in 0..sz / 4 {
        let ins = le_at(&a64, off + w * 4, 4) as u32;
        if (ins & 0xFFFFFFE0) == 0x6F00E400 {
            movi_zero += 1;
        }
        if (ins & 0xFFBF03E0) == 0x1E2703E0 {
            fmov_zr += 1;
        }
        if (ins & 0xFFE00FE0) == 0x1A9F07E0 {
            cset_n += 1;
        }
        if ins == 0x14000001 {
            b_plus4 += 1;
        }
        if (ins & 0xFFFFFC1F) == 0x72001C1F {
            tst_ff += 1;
        }
        if (ins & 0x7E000000) == 0x36000000 {
            tbnz_n += 1;
        }
    }
    assert(movi_zero >= 1 && fmov_zr == 0, "arm64 fp zero uses movi.2d, not fmov from zr");
    // Only `bool_param_loop` needs 1 `cset` (for `i == 3`); `subo_sel_loop` must emit 0.
    assert(cset_n <= 1, "subo + iconst + select emits zero cset");
    assert_eq(b_plus4, 0);
    assert_eq(tst_ff, 0);
    assert(tbnz_n >= 1, "arm64 loop-carried bool param uses tbz/tbnz");

    let mut x64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut x64), "linux x64");
    let (xoff, xsz) = elf_text(&x64);
    let mut jmp0: u32 = 0;
    if xsz >= 5 {
        for p in 0..xsz - 4 {
            if x64[xoff + p] == 0xE9 && x64[xoff + p + 1] == 0 && x64[xoff + p + 2] == 0 && x64[xoff + p + 3] == 0 && x64[xoff + p + 4] == 0 {
                jmp0 += 1;
            }
        }
    }
    assert_eq(jmp0, 0);

    let mut win = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("windows", false), tgt::axis_index("x86_64", true), 0, &mut win), "win x64");
    let mut mac = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("macos", false), tgt::axis_index("aarch64", true), 0, &mut mac), "macos a64");

    let drv = M"(#include <stdint.h>
float fp_zero(float x);
uint64_t subo_sel_loop(uint64_t a, uint64_t b);
uint64_t bool_param_loop(uint64_t n, uint64_t *out, uint8_t init);
uint64_t late_remat_const(uint64_t n, uint64_t m);
uint64_t sink_u64(uint64_t x) { return x ^ 0x55AAULL; }
int main(void) {
  if (fp_zero(-3.5f) != 0.0f || fp_zero(2.25f) != 2.25f) return 1;
  if (subo_sel_loop(10, 3) != 7 + 4 + 1 + 0) return 2;
  if (subo_sel_loop(0, 5) != 0) return 3;
  uint64_t last = 99;
  if (bool_param_loop(6, &last, 0) != 1 || last != 0) return 4;
  last = 99;
  if (bool_param_loop(2, &last, 0) != 0 || last != 99) return 7;
  last = 99;
  if (bool_param_loop(2, &last, 1) != 1 || last != 0) return 8;
  uint64_t c0 = 0xCBF29CE484222325ULL;
  uint64_t p = 0x100000001B3ULL;
  uint64_t exp0 = sink_u64(c0);
  exp0 = (exp0 ^ c0) * p;
  exp0 = (exp0 ^ c0) * p;
  if (late_remat_const(0, 2) != exp0) return 5;
  uint64_t h = c0;
  for (uint64_t i = 0; i < 3; i++) h = (h ^ i) * p;
  uint64_t exp1 = sink_u64(h);
  exp1 = (exp1 ^ c0) * p;
  if (late_remat_const(3, 1) != exp1) return 6;
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

@test
fn compact_byte_jump_tables_arm64_and_x64() {
    // Sparse byte switch (18 cases across 9..=125, span 117, ~15.4% density) uses a 1-byte rodata
    // offset table on both ARM64 (`ldrb w17, [x16, ...]` + `adr` + `add` + `br x16`) and x86-64
    // (`movzx r10d, byte ptr [r11 + r10]`), and runs identically for all 256 byte values.
    let lir = M"(lir ptr 8
sym @classify fn global
fn @classify
  sig (i8, i32) -> i32
b0(v0: i8, v1: i32):
  v2 = iconst.i32 7
  switch v0 [9 -> b1, 10 -> b1, 13 -> b1, 32 -> b1, 34 -> b2(v1), 44 -> b3, 45 -> b4, 48 -> b4, 49 -> b4, 50 -> b4, 58 -> b3, 91 -> b3, 93 -> b3, 102 -> b5, 110 -> b6, 116 -> b5, 123 -> b3, 125 -> b3] else b2(v2)
b1:
  v3 = iconst.i32 1
  v4 = add.i32 v1, v3
  ret v4
b2(v5: i32):
  v6 = iconst.i32 11
  v7 = mul.i32 v5, v6
  ret v7
b3:
  v8 = iconst.i32 3
  v9 = xor.i32 v1, v8
  ret v9
b4:
  v10 = iconst.i32 4
  v11 = sub.i32 v1, v10
  ret v11
b5:
  v12 = iconst.i32 5
  v13 = add.i32 v1, v12
  ret v13
b6:
  v14 = iconst.i32 6
  v15 = xor.i32 v1, v14
  ret v15
)";
    let linux = tgt::axis_index("linux", false);
    let a64 = tgt::axis_index("aarch64", true);
    let x64 = tgt::axis_index("x86_64", true);
    let mut o_a64 = Vector::<u8>::new();
    let mut o_x64 = Vector::<u8>::new();
    assert(object_of(lir, linux, a64, TAIL | OMIT_FP, &mut o_a64), "a64 compact jt emits");
    assert(object_of(lir, linux, x64, TAIL | OMIT_FP, &mut o_x64), "x64 compact jt emits");
    // ARM64: `ldrb w17, [x16, w..., uxtw]` (`0x38604A11` masked by `0xFFE0FFFF`) and `br x16` (`0xD61F0200`).
    assert(elf_text_count(&o_a64, 0xFFE0FFFF, 0x38604A11) >= 1u32, "a64 emits ldrb byte table load");
    assert(elf_text_count(&o_a64, 0xFFFFFFFF, 0xD61F0200) >= 1u32, "a64 emits br x16 dispatch");
    let (_, a64_ts) = elf_text(&o_a64);
    assert(a64_ts < 320, "a64 compact jump table avoids 117-word inline branch table");
    // x86-64: `45/47 0F B6 14 xx` (`movzx r10d, byte ptr [r11 + idx]`, direct index or r10).
    let (xo, xs) = elf_text(&o_x64);
    let xtx = o_x64[xo..xo + xs];
    let mut has_movzx_b = false;
    for k in 0..xtx.len() {
        if k + 4 < xtx.len() && (xtx[k] == 0x45u8 || xtx[k] == 0x47u8) && xtx[k + 1] == 0x0Fu8 && xtx[k + 2] == 0xB6u8 && xtx[k + 3] == 0x14u8 && (xtx[k + 4] & 0xC7u8) == 0x03u8 {
            has_movzx_b = true;
            break;
        }
    }
    assert(has_movzx_b, "x64 emits 1-byte movzx r10d, byte ptr [r11 + idx]");
    // Wide-body switch (>255 bytes on x86-64): upgrades in place to 2-byte `47 0F B7 14 53` and
    // exercises ARM64 `wide_jt` retry fallback cleanly when >255 words.
    let mut wide = String::from(
        "lir ptr 8\nsym @wide_sw fn global\nfn @wide_sw\n  sig (i32, i32) -> i32\nb0(v0: i32, v1: i32):\n  switch v0 [0 -> b1, 1 -> b2, 2 -> b3, 3 -> b4, 4 -> b5, 5 -> b6, 6 -> b7, 7 -> b8, 8 -> b9, 9 -> b10, 10 -> b11, 11 -> b12, 12 -> b13, 13 -> b14, 14 -> b15, 15 -> b16] else b17\n",
    );
    let mut vn: u32 = 2;
    for b_idx in 1..17u32 {
        let hdr = format("b{}:\n", b_idx);
        wide.push_str(&hdr);
        let mut prev = 1u32;
        for step in 0..7u32 {
            let c = vn;
            vn += 1;
            let r = vn;
            vn += 1;
            let body = format(
                "  v{} = iconst.i32 {}\n  v{} = mul.i32 v{}, v{}\n",
                c,
                70001u32 + b_idx * 17 + step * 31,
                r,
                prev,
                c,
            );
            wide.push_str(&body);
            prev = r;
        }
        let tail = format("  ret v{}\n", prev);
        wide.push_str(&tail);
    }
    wide.push_str("b17:\n  ret v1\n");
    let mut o_xa = Vector::<u8>::new();
    let mut o_xx = Vector::<u8>::new();
    assert(object_of(&wide, linux, a64, TAIL | OMIT_FP, &mut o_xa), "a64 wide switch emits cleanly");
    assert(object_of(&wide, linux, x64, TAIL | OMIT_FP, &mut o_xx), "x64 wide switch emits cleanly");
    let (wxo, wxs) = elf_text(&o_xx);
    let wxtx = o_xx[wxo..wxo + wxs];
    let mut has_movzx_w = false;
    for k in 0..wxtx.len() {
        if k + 4 < wxtx.len() && (wxtx[k] == 0x45u8 || wxtx[k] == 0x47u8) && wxtx[k + 1] == 0x0Fu8 && wxtx[k + 2] == 0xB7u8 && wxtx[k + 3] == 0x14u8 && (wxtx[k + 4] & 0xC7u8) == 0x43u8 {
            has_movzx_w = true;
            break;
        }
    }
    assert(has_movzx_w, "x64 upgrades wide switch to 2-byte movzx r10d, word ptr [r11 + 2*idx]");
    if cli::has_cc() {
        let drv = "#include <stdint.h>\nint32_t classify(uint8_t, int32_t);\nint main(void) {\n  for (int x = 0; x < 256; x++) {\n    int32_t w;\n    if (x == 9 || x == 10 || x == 13 || x == 32) w = 100 + 1;\n    else if (x == 34) w = 100 * 11;\n    else if (x == 44 || x == 58 || x == 91 || x == 93 || x == 123 || x == 125) w = 100 ^ 3;\n    else if (x == 45 || x == 48 || x == 49 || x == 50) w = 100 - 4;\n    else if (x == 102 || x == 116) w = 100 + 5;\n    else if (x == 110) w = 100 ^ 6;\n    else w = 7 * 11;\n    if (classify((uint8_t)x, 100) != w) return x + 1;\n  }\n  return 0;\n}\n";
        assert_eq(run_native(lir, drv), 0);
    }
}
