// Native backend tests for SIMD masks, shuffles, gathers, SVE/AVX-512, and AMX.
import tests::codegen::native_test::helpers as *;
import lir::ir as *;
import target::table as tgt;
import target::a64 as a64;
import tests::cli_harness as cli;
import stdlib;
import std::cpu;
import std::cpu::detect;

// The byte products of `std::simd::matrix` on the AMX tiles (ffi/sc_amx.spc), under the emulator command
// `SC_SDE` names on an x86-64 Linux host (Intel SDE as CI's AVX-512 lane runs it: a Sapphire Rapids, which
// has AMX-INT8): the program finds AMX, Linux grants the tile state, and `mul_i8` and `mul_u8i8` equal the
// reference sums on shapes with every kind of edge block and inner-dimension tail and on shapes with none.
// Nothing elsewhere: no host here has AMX.
@test(timeout = 1800)
fn amx_byte_products_match_the_sums_under_the_emulator() {
    let sde = stdlib::get_env("SC_SDE").unwrap_or(String::new());
    if sde.len() == 0 || tgt::host_isa() != tgt::axis_index("x86_64", true) || tgt::host_os() != tgt::axis_index(
        "linux",
        false,
    ) {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("main.spc", AMX_CHECK);
    let r = cli::superc_in(p.dir(), "build main.spc --profile=release -o amx");
    if !r.ok() {
        r.show();
    }
    assert(r.ok(), "the program builds");
    let mut out = format("{}/out.txt", p.dir());
    let mut cmd = format("{} \"{}/amx\"", sde.as_str(), p.dir());
    let rc = cli::run_with(cmd.cstr(), null, out.cstr(), null, "");
    let text = cli::read_text(&out);
    assert(
        rc == 0 && text.contains("amx-int8 true, tiles granted true") && text.contains("wrong elements 0"),
        text.as_str(),
    );
}

const AMX_CHECK: str = M"(import std::simd::matrix;
import std::cpu;
import std::cpu::detect as detect;

// The reference: each element the wrapping sum of the products.
fn reference(c: []mut i32, a: []i32, b: []i32, m: usize, k: usize, n: usize) {
    for i in 0..m {
        for j in 0..n {
            let mut s: i32 = 0;
            for p in 0..k {
                s = s.wrapping_add(a[i * k + p].wrapping_mul(b[p * n + j]));
            }
            c[i * n + j] = s;
        }
    }
}

fn main() i32 {
    println("amx-int8 {}, tiles granted {}", detect::has(cpu::Feature::AmxInt8), detect::request(cpu::Feature::AmxInt8));
    let shapes: [(usize, usize, usize); 11] = [(1, 1, 1), (3, 5, 7), (16, 64, 16), (32, 64, 32), (33, 65, 31), (17, 200, 50), (64, 128, 64), (5, 1000, 3), (40, 3, 70), (100, 70, 40), (48, 64, 96)];
    let mut x: u64 = 0x9E3779B97F4A7C15;
    let mut bad: u32 = 0;
    for s in shapes {
        let (m, k, n) = s;
        let mut a = Vector::<i8>::new();
        let mut au = Vector::<u8>::new();
        let mut b = Vector::<i8>::new();
        let mut ai = Vector::<i32>::new();
        let mut aui = Vector::<i32>::new();
        let mut bi = Vector::<i32>::new();
        for _ in 0..m * k {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            a.push(x as i8);
            au.push((x >> 8) as u8);
            ai.push(x as i8);
            aui.push((x >> 8) as u8);
        }
        for _ in 0..k * n {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            b.push(x as i8);
            bi.push(x as i8);
        }
        let mut c = Vector::<i32>::new();
        let mut r = Vector::<i32>::new();
        for _ in 0..m * n {
            c.push(7);
            r.push(0);
        }
        matrix::mul_i8(&mut c, &a, &b, m, k, n);
        reference(&mut r, &ai, &bi, m, k, n);
        for i in 0..m * n {
            if c[i] != r[i] {
                bad += 1;
            }
        }
        matrix::mul_u8i8(&mut c, &au, &b, m, k, n);
        reference(&mut r, &aui, &bi, m, k, n);
        for i in 0..m * n {
            if c[i] != r[i] {
                bad += 1;
            }
        }
    }
    println("9 shapes, i8 and u8 x i8, wrong elements {}", bad);
    return (bad != 0) as i32;
}
)";

// Vector constants of each MOVI form on arm64 (a repeated byte, bytes each 0 or all ones, 4- and 2-byte
// lanes of one nonzero byte at each place, 8-byte vectors) and some of none (two bytes in a lane, words that
// differ), stored for the driver to read.
@test
fn vector_constants_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @consts fn global
fn @consts
  sig (ptr) -> void
b0(v0: ptr):
  v1 = wconst.v16i8 0xa0a0a0a0a0a0a0a, 0xa0a0a0a0a0a0a0a
  store v1, v0 align 0
  v2 = wconst.v2i64 0xff00ff0000ffff00, 0xff00ff0000ffff00
  store v2, v0+16 align 0
  v3 = wconst.v4i32 0x8000000080000000, 0x8000000080000000
  store v3, v0+32 align 0
  v4 = wconst.v4i32 0x5500000055, 0x5500000055
  store v4, v0+48 align 0
  v5 = wconst.v4i32 0xc0000000c000, 0xc0000000c000
  store v5, v0+64 align 0
  v6 = wconst.v4i32 0x7f0000007f0000, 0x7f0000007f0000
  store v6, v0+80 align 0
  v7 = wconst.v8i16 0x3300330033003300, 0x3300330033003300
  store v7, v0+96 align 0
  v8 = wconst.v8i16 0x11001100110011, 0x11001100110011
  store v8, v0+112 align 0
  v9 = wconst.v8i16 0x123412341234, 0x123412341234
  store v9, v0+128 align 0
  v10 = wconst.v2i64 0x1, 0x2
  store v10, v0+144 align 0
  v11 = wconst.v8i8 0xfefefefefefefefe
  store v11, v0+160 align 0
  ret
)";
    let drv = "#include <stdint.h>\n#include <string.h>\nvoid consts(uint8_t *);\nint main(void) {\n  uint8_t m[168];\n  memset(m, 0x5A, sizeof m);\n  consts(m);\n  uint64_t w[21];\n  memcpy(w, m, sizeof w);\n  const uint64_t e[21] = {0x0a0a0a0a0a0a0a0aull, 0x0a0a0a0a0a0a0a0aull, 0xff00ff0000ffff00ull, 0xff00ff0000ffff00ull, 0x8000000080000000ull, 0x8000000080000000ull, 0x5500000055ull, 0x5500000055ull, 0xc0000000c000ull, 0xc0000000c000ull, 0x7f0000007f0000ull, 0x7f0000007f0000ull, 0x3300330033003300ull, 0x3300330033003300ull, 0x11001100110011ull, 0x11001100110011ull, 0x123412341234ull, 0x123412341234ull, 1, 2, 0xfefefefefefefefeull};\n  for (int k = 0; k < 21; k++) if (w[k] != e[k]) return k + 1;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Vectors wider than a register, split into parts (`lir::wide`), move no bytes between memories: `@k`'s
// parameters stay in the caller's memory and its parts load from there (`place::Core::slot_alias`,
// `H_REF`), its result's parts store into the caller's result memory (`result_slot`), `@use`'s arguments
// are the slots their parts were stored to (`load_in_place`, `lends_home`), and its call's result memory
// is the slot it is split from (`result_into`). No `ldp`/`stp` pair of q30 and q31 (`copy_mem`) on arm64.
// It gives the C results; C declares `k`'s vectors as structs of their lanes (`wide_vectors_cross_the_c_abi`).
@test
fn wide_vectors_move_no_bytes_between_memories() {
    let lir = M"(lir ptr 8
sym @k fn global
sym @use fn global
fn @k
  sig (v8f32, v8f32) -> v8f32
  slot s0 size 32 align 4
  slot s1 size 32 align 4
  slot s2 size 32 align 4
b0(v0: v8f32, v1: v8f32):
  v2 = slotaddr s0
  store v0, v2 align 4
  v3 = load.v4f32 v2 align 4
  v4 = load.v4f32 v2+16 align 4
  v5 = slotaddr s1
  store v1, v5 align 4
  v6 = load.v4f32 v5 align 4
  v7 = load.v4f32 v5+16 align 4
  v8 = fmul.v4f32 v3, v6
  v9 = fmul.v4f32 v4, v7
  v10 = fadd.v4f32 v8, v3
  v11 = fadd.v4f32 v9, v4
  v12 = slotaddr s2
  store v10, v12 align 4
  store v11, v12+16 align 4
  v13 = load.v8f32 v12 align 4
  ret v13
fn @use
  sig (ptr, ptr, ptr) -> void
  slot s0 size 32 align 4
  slot s1 size 32 align 4
  slot s2 size 32 align 4
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v4f32 v0 align 2
  v4 = load.v4f32 v0+16 align 2
  v5 = load.v4f32 v1 align 2
  v6 = load.v4f32 v1+16 align 2
  v7 = slotaddr s0
  store v3, v7 align 4
  store v4, v7+16 align 4
  v8 = load.v8f32 v7 align 4
  v9 = slotaddr s1
  store v5, v9 align 4
  store v6, v9+16 align 4
  v10 = load.v8f32 v9 align 4
  v11 = call.v8f32 @k(v8, v10) : (v8f32, v8f32) -> v8f32
  v12 = slotaddr s2
  store v11, v12 align 4
  v13 = load.v4f32 v12 align 4
  v14 = load.v4f32 v12+16 align 4
  store v13, v2 align 2
  store v14, v2+16 align 2
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj), "the object");
    // LDP and STP of q30 and q31, any offset and index form.
    assert_eq(elf_text_count(&obj, 0x7E007C1F, 0x2C007C1E), 0);
    obj.truncate(0);
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the x86-64 object",
    );
    let drv = M"(#include <stdint.h>
typedef struct { _Alignas(32) float l[8]; } v8;
v8 k(v8, v8);
void use(const float *, const float *, float *);
int main(void) {
  float a[8], b[8], r[8];
  for (int i = 0; i < 8; i++) { a[i] = (float)i + 1.0f; b[i] = 2.0f - (float)i; }
  use(a, b, r);
  for (int i = 0; i < 8; i++) if (r[i] != a[i] * b[i] + a[i]) return 1;
  v8 x = {{1, 2, 3, 4, 5, 6, 7, 8}}, y = {{8, 7, 6, 5, 4, 3, 2, 1}};
  v8 z = k(x, y);
  for (int i = 0; i < 8; i++) if (z.l[i] != x.l[i] * y.l[i] + x.l[i]) return 2;
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// A scalar in every lane (`splat`), for each lane type, of 8, 16 and 32 bytes: the vector's bytes and
// not one past them.
@test
fn splats_of_every_lane_type_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @b16 fn global\nsym @h8 fn global\nsym @w4 fn global\nsym @d2 fn global\nsym @f4 fn global\nsym @g2 fn global\nsym @b8 fn global\nsym @f2 fn global\nsym @g4 fn global\nfn @b16\n  sig (ptr, i8) -> void\nb0(v0: ptr, v1: i8):\n  v2 = splat.v16i8 v1\n  store v2, v0 align 0\n  ret\nfn @h8\n  sig (ptr, i16) -> void\nb0(v0: ptr, v1: i16):\n  v2 = splat.v8i16 v1\n  store v2, v0 align 0\n  ret\nfn @w4\n  sig (ptr, i32) -> void\nb0(v0: ptr, v1: i32):\n  v2 = splat.v4i32 v1\n  store v2, v0 align 0\n  ret\nfn @d2\n  sig (ptr, i64) -> void\nb0(v0: ptr, v1: i64):\n  v2 = splat.v2i64 v1\n  store v2, v0 align 0\n  ret\nfn @f4\n  sig (ptr, f32) -> void\nb0(v0: ptr, v1: f32):\n  v2 = splat.v4f32 v1\n  store v2, v0 align 0\n  ret\nfn @g2\n  sig (ptr, f64) -> void\nb0(v0: ptr, v1: f64):\n  v2 = splat.v2f64 v1\n  store v2, v0 align 0\n  ret\nfn @b8\n  sig (ptr, i8) -> void\nb0(v0: ptr, v1: i8):\n  v2 = splat.v8i8 v1\n  store v2, v0 align 0\n  ret\nfn @f2\n  sig (ptr, f32) -> void\nb0(v0: ptr, v1: f32):\n  v2 = splat.v2f32 v1\n  store v2, v0 align 0\n  ret\nfn @g4\n  sig (ptr, f64) -> void\nb0(v0: ptr, v1: f64):\n  v2 = splat.v4f64 v1\n  store v2, v0 align 0\n  ret\n";
    let drv = "#include <stdint.h>\nvoid b16(void *, int8_t);\nvoid h8(void *, int16_t);\nvoid w4(void *, int32_t);\nvoid d2(void *, int64_t);\nvoid f4(void *, float);\nvoid g2(void *, double);\nvoid b8(void *, int8_t);\nvoid f2(void *, float);\nvoid g4(void *, double);\nint main(void) {\n  int r = 0;\n  { int8_t a[17] = {0}; b16(a, -7); for (int i = 0; i < 16; i++) if (a[i] != -7) r = 1; }\n  { int8_t a[17] = {0}; b16(a, -7); if (a[16] != 0) r = 20; }\n  { int16_t a[9] = {0}; h8(a, -1234); for (int i = 0; i < 8; i++) if (a[i] != -1234) r = 2; }\n  { int16_t a[9] = {0}; h8(a, -1234); if (a[8] != 0) r = 21; }\n  { int32_t a[5] = {0}; w4(a, -123456789); for (int i = 0; i < 4; i++) if (a[i] != -123456789) r = 3; }\n  { int32_t a[5] = {0}; w4(a, -123456789); if (a[4] != 0) r = 22; }\n  { int64_t a[3] = {0}; d2(a, INT64_C(-1234567890123)); for (int i = 0; i < 2; i++) if (a[i] != INT64_C(-1234567890123)) r = 4; }\n  { int64_t a[3] = {0}; d2(a, INT64_C(-1234567890123)); if (a[2] != 0) r = 23; }\n  { float a[5] = {0}; f4(a, 1.5f); for (int i = 0; i < 4; i++) if (a[i] != 1.5f) r = 5; }\n  { float a[5] = {0}; f4(a, 1.5f); if (a[4] != 0) r = 24; }\n  { double a[3] = {0}; g2(a, -2.25); for (int i = 0; i < 2; i++) if (a[i] != -2.25) r = 6; }\n  { double a[3] = {0}; g2(a, -2.25); if (a[2] != 0) r = 25; }\n  { int8_t a[9] = {0}; b8(a, -7); for (int i = 0; i < 8; i++) if (a[i] != -7) r = 7; }\n  { int8_t a[9] = {0}; b8(a, -7); if (a[8] != 0) r = 26; }\n  { float a[3] = {0}; f2(a, 1.5f); for (int i = 0; i < 2; i++) if (a[i] != 1.5f) r = 8; }\n  { float a[3] = {0}; f2(a, 1.5f); if (a[2] != 0) r = 27; }\n  { double a[5] = {0}; g4(a, -2.25); for (int i = 0; i < 4; i++) if (a[i] != -2.25) r = 9; }\n  { double a[5] = {0}; g4(a, -2.25); if (a[4] != 0) r = 28; }\n  return r;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Lane-wise comparisons (`vcmp`) of every lane type and condition, and lane selects (`vsel`), in vector
// registers (8 and 16 bytes) and in memory (32 and 64 bytes; ymm and zmm registers with AVX2 and AVX-512):
// each lane's mask against C's comparison, signed and unsigned limits, NaN and signed zeros included. The
// x86-64 objects build on every host.
@test
fn lane_compares_and_selects_run() {
    // Per vector type: its text, its C lane type and the unsigned one, its lanes, whether its lanes are
    // floats.
    let names: []str = [
        "v16i8",
        "v8i16",
        "v4i32",
        "v2i64",
        "v8i32",
        "v8i8",
        "v4f32",
        "v2f64",
        "v4f64",
        "v2f32",
        "v32i8",
        "v16i16",
        "v4i64",
        "v8f32",
        "v64i8",
        "v32i16",
        "v16i32",
        "v8i64",
        "v16f32",
        "v8f64",
    ];
    let cty: []str = [
        "int8_t",
        "int16_t",
        "int32_t",
        "int64_t",
        "int32_t",
        "int8_t",
        "float",
        "double",
        "double",
        "float",
        "int8_t",
        "int16_t",
        "int64_t",
        "float",
        "int8_t",
        "int16_t",
        "int32_t",
        "int64_t",
        "float",
        "double",
    ];
    let uty: []str = [
        "uint8_t",
        "uint16_t",
        "uint32_t",
        "uint64_t",
        "uint32_t",
        "uint8_t",
        "int32_t",
        "int64_t",
        "int64_t",
        "int32_t",
        "uint8_t",
        "uint16_t",
        "uint64_t",
        "int32_t",
        "uint8_t",
        "uint16_t",
        "uint32_t",
        "uint64_t",
        "int32_t",
        "int64_t",
    ];
    let nl: []u32 = [16, 8, 4, 2, 8, 8, 4, 2, 4, 2, 32, 16, 4, 8, 64, 32, 16, 8, 16, 8];
    let isf: []bool = [
        false,
        false,
        false,
        false,
        false,
        false,
        true,
        true,
        true,
        true,
        false,
        false,
        false,
        true,
        false,
        false,
        false,
        false,
        true,
        true,
    ];
    let conds: []str = ["eq", "ne", "slt", "sle", "sgt", "sge", "ult", "ule", "ugt", "uge"];
    let cops: []str = ["==", "!=", "<", "<=", ">", ">=", "<", "<=", ">", ">="];
    let fconds: []str = ["oeq", "une", "olt", "ole", "ogt", "oge"];
    let fops: []str = ["==", "!=", "<", "<=", ">", ">="];
    let mut lir = String::from_str("lir ptr 8\n");
    let mut decl = String::from_str("#include <stdint.h>\n#include <math.h>\n#include <string.h>\n");
    let mut body = String::from_str("int main(void) {\n  int r = 0;\n");
    let mut nf: u32 = 0;
    for k in 0..names.len() {
        let fl = isf[k];
        let n = if fl {
            6usize
        } else {
            10usize
        };
        // The inputs: limits and repeats, equal lanes among them.
        let eb = if cty[k] == "int8_t" {
            1u32
        } else if cty[k] == "int16_t" {
            2u32
        } else if cty[k] == "int32_t" || cty[k] == "float" {
            4u32
        } else {
            8u32
        };
        let vals = if fl {
            "0.0, -0.0, 1.5, -2.0, NAN, INFINITY, -INFINITY, 3.0"
        } else if eb == 1 {
            "0, 1, -1, 127, -128, 5, -5, 100"
        } else if eb == 2 {
            "0, 1, -1, 32767, -32768, 5, -5, 1000"
        } else if eb == 4 {
            "0, 1, -1, 2147483647, -2147483647 - 1, 5, -5, 100000"
        } else {
            "0, 1, -1, INT64_MAX, INT64_MIN, 5, -5, 100000"
        };
        let mty = if fl && eb == 4 {
            "int32_t"
        } else if fl {
            "int64_t"
        } else {
            cty[k]
        };
        let mname = if names[k] == "v4f32" {
            "v4i32"
        } else if names[k] == "v2f64" {
            "v2i64"
        } else if names[k] == "v4f64" {
            "v4i64"
        } else if names[k] == "v2f32" {
            "v2i32"
        } else if names[k] == "v8f32" {
            "v8i32"
        } else if names[k] == "v16f32" {
            "v16i32"
        } else if names[k] == "v8f64" {
            "v8i64"
        } else {
            names[k]
        };
        body.format_into(
            "  {{\n    {} v[8] = {{{}}};\n    {} a[64], b[64], o[64], x[64], y[64]; {} m[64], w[64];\n    for (int i = 0; i < 64; i++) {{ a[i] = v[i % 8]; b[i] = i % 4 == 0 ? a[i] : v[(i * 3 + 1) % 8]; m[i] = i % 3 == 0 ? -1 : 0; x[i] = a[i]; y[i] = b[i]; }}\n",
            cty[k],
            vals,
            cty[k],
            mty,
        );
        for c in 0..n {
            let cond = if fl {
                fconds[c]
            } else {
                conds[c]
            };
            lir.format_into(
                "sym @c{} fn global\nfn @c{}\n  sig (ptr, ptr, ptr) -> void\nb0(v0: ptr, v1: ptr, v2: ptr):\n  v3 = load.{} v1 align 0\n  v4 = load.{} v2 align 0\n  v5 = vcmp.{}.{} v3, v4\n  store v5, v0 align 0\n  ret\n",
                nf,
                nf,
                names[k],
                names[k],
                cond,
                mname,
            );
            decl.format_into("void c{}(void *, const void *, const void *);\n", nf);
            let (l, rr) = if !fl && c >= 6 {
                (format("({})a[i]", uty[k]), format("({})b[i]", uty[k]))
            } else {
                (String::from_str("a[i]"), String::from_str("b[i]"))
            };
            let op = if fl {
                fops[c]
            } else {
                cops[c]
            };
            body.format_into(
                "    c{}(w, a, b); for (int i = 0; i < {}; i++) if (w[i] != ({} {} {} ? -1 : 0)) r = {};\n",
                nf,
                nl[k],
                l.as_str(),
                op,
                rr.as_str(),
                nf + 1,
            );
            nf += 1;
        }
        lir.format_into(
            "sym @s{} fn global\nfn @s{}\n  sig (ptr, ptr, ptr, ptr) -> void\nb0(v0: ptr, v1: ptr, v2: ptr, v3: ptr):\n  v4 = load.{} v1 align 0\n  v5 = load.{} v2 align 0\n  v6 = load.{} v3 align 0\n  v7 = vsel.{} v4, v5, v6\n  store v7, v0 align 0\n  ret\n",
            k,
            k,
            mname,
            names[k],
            names[k],
            names[k],
        );
        decl.format_into("void s{}(void *, const void *, const void *, const void *);\n", k);
        body.format_into(
            "    s{}(o, m, x, y); for (int i = 0; i < {}; i++) if (memcmp(&o[i], m[i] ? &x[i] : &y[i], sizeof o[i]) != 0) r = {};\n  }}\n",
            k,
            nl[k],
            200 + k,
        );
    }
    body.push_str("  return r;\n}\n");
    decl.push_str(&body);
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(&lir, tgt::axis_index("linux", false), x64, 0, &mut obj), "the System V object");
    assert(object_of(&lir, tgt::axis_index("windows", false), x64, 0, &mut obj), "the Microsoft x64 object");
    assert(object_of(&lir, tgt::axis_index("linux", false), x64, WIDE, &mut obj), "the AVX2 object");
    assert(object_of(&lir, tgt::axis_index("windows", false), x64, WIDE, &mut obj), "the Microsoft x64 AVX2 object");
    assert(object_of(&lir, tgt::axis_index("linux", false), x64, Z512, &mut obj), "the AVX-512 object");
    assert(object_of(&lir, tgt::axis_index("windows", false), x64, Z512, &mut obj), "the Microsoft x64 AVX-512 object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_native(&lir, &decl), 0);
    assert_eq(run_wide(&lir, &decl), 0);
    assert_eq(run_zmm(&lir, &decl), 0);
    assert_eq(run_wasm(&lir, &decl), 0);
}

// The even and odd lanes of two vectors (`vunzip`, `vunzip.odd`) of every lane width, in vector registers
// (8 and 16 bytes) and in memory (32 and 64 bytes; ymm and zmm registers with AVX2 and AVX-512): lane k is
// lane 2k (2k + 1) of the two operands' lanes in order, its bits unchanged (lanes with the sign bit set
// included).
@test
fn even_lanes_of_two_vectors_run() {
    let names: []str = [
        "v16i8",
        "v8i16",
        "v4i32",
        "v2i64",
        "v4f32",
        "v2f64",
        "v8i8",
        "v8i32",
        "v32i8",
        "v16i16",
        "v4i64",
        "v8f32",
        "v4f64",
        "v64i8",
        "v32i16",
        "v16i32",
        "v8i64",
        "v16f32",
        "v8f64",
    ];
    let cty: []str = [
        "int8_t",
        "int16_t",
        "int32_t",
        "int64_t",
        "float",
        "double",
        "int8_t",
        "int32_t",
        "int8_t",
        "int16_t",
        "int64_t",
        "float",
        "double",
        "int8_t",
        "int16_t",
        "int32_t",
        "int64_t",
        "float",
        "double",
    ];
    let nl: []u32 = [16, 8, 4, 2, 4, 2, 8, 8, 32, 16, 4, 8, 4, 64, 32, 16, 8, 16, 8];
    let eb: []u32 = [1, 2, 4, 8, 4, 8, 1, 4, 1, 2, 8, 4, 8, 1, 2, 4, 8, 4, 8];
    let mut lir = String::from_str("lir ptr 8\n");
    let mut drv = String::from_str("#include <stdint.h>\n#include <string.h>\n");
    let mut body = String::from_str("int main(void) {\n  int r = 0;\n");
    for k in 0..names.len() {
        lir.format_into(
            "sym @u{} fn global\nfn @u{}\n  sig (ptr, ptr, ptr) -> void\nb0(v0: ptr, v1: ptr, v2: ptr):\n  v3 = load.{} v1 align 0\n  v4 = load.{} v2 align 0\n  v5 = vunzip.{} v3, v4\n  v6 = vunzip.odd.{} v3, v4\n  store v5, v0 align 0\n  store v6, v0+{} align 0\n  ret\n",
            k,
            k,
            names[k],
            names[k],
            names[k],
            names[k],
            nl[k] * eb[k],
        );
        drv.format_into("void u{}(void *, const void *, const void *);\n", k);
        body.format_into(
            "  {{\n    {} a[64], b[64], o[128];\n    for (int i = 0; i < 64; i++) {{ a[i] = ({})(i * 37 - 100); b[i] = ({})(i * 53 + 7); }}\n    u{}(o, a, b);\n    for (int i = 0; i < {}; i++) for (int p = 0; p < 2; p++) if (memcmp(&o[p * {} + i], 2 * i + p < {} ? &a[2 * i + p] : &b[2 * i + p - {}], sizeof o[i]) != 0) r = {};\n  }}\n",
            cty[k],
            cty[k],
            cty[k],
            k,
            nl[k],
            nl[k],
            nl[k],
            nl[k],
            k + 1,
        );
    }
    body.push_str("  return r;\n}\n");
    drv.push_str(&body);
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(&lir, tgt::axis_index("linux", false), x64, 0, &mut obj), "the System V object");
    assert(object_of(&lir, tgt::axis_index("windows", false), x64, 0, &mut obj), "the Microsoft x64 object");
    assert(object_of(&lir, tgt::axis_index("linux", false), x64, WIDE, &mut obj), "the AVX2 object");
    assert(object_of(&lir, tgt::axis_index("windows", false), x64, WIDE, &mut obj), "the Microsoft x64 AVX2 object");
    assert(object_of(&lir, tgt::axis_index("linux", false), x64, Z512, &mut obj), "the AVX-512 object");
    assert(object_of(&lir, tgt::axis_index("windows", false), x64, Z512, &mut obj), "the Microsoft x64 AVX-512 object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_native(&lir, &drv), 0);
    assert_eq(run_wide(&lir, &drv), 0);
    assert_eq(run_zmm(&lir, &drv), 0);
    assert_eq(run_wasm(&lir, &drv), 0);
}

// 16-byte vectors passed and returned in vector registers stay there (arm64, System V; Microsoft x64
// passes them by reference into registers and returns them through memory): a sum straight into the
// result's register, a vector passed to a call from its register, a parameter a loop reads from its home
// and one that crosses a call. The driver holds each vector in a struct, as Super-C's C does
// (`mangle::vec_def`): the same registers on arm64 and System V, Microsoft x64's aggregate rules.
@test
fn vectors_pass_and_return_in_registers() {
    let lir = M"(lir ptr 8
sym @vadd fn global noinline
sym @vchain fn global
sym @vscale fn global
fn @vadd
  sig (v4f32, v4f32) -> v4f32
b0(v0: v4f32, v1: v4f32):
  v2 = fadd.v4f32 v0, v1
  ret v2
fn @vchain
  sig (v4f32, v4f32, v4f32) -> v4f32
b0(v0: v4f32, v1: v4f32, v2: v4f32):
  v3 = fmul.v4f32 v0, v1
  v4 = call.v4f32 @vadd(v3, v2) : (v4f32, v4f32) -> v4f32
  v5 = fmul.v4f32 v4, v0
  ret v5
fn @vscale
  sig (v4f32, ptr, i64) -> v4f32
b0(v0: v4f32, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = wconst.v4f32 0x0, 0x0
  jmp b1(v3, v5)
b1(v6: i64, v7: v4f32):
  v8 = icmp.ult v6, v2
  br v8, b2, b3
b2:
  v9 = ptradd v1, v6 * 16
  v10 = load.v4f32 v9 align 2
  v11 = fmul.v4f32 v10, v0
  v12 = fadd.v4f32 v7, v11
  v13 = add.i64 v6, v4
  jmp b1(v13, v12)
b3:
  v14 = call.v4f32 @vadd(v7, v0) : (v4f32, v4f32) -> v4f32
  ret v14
)";
    let drv = M"(#include <stdint.h>
typedef float f4 __attribute__((vector_size(16)));
typedef struct { f4 v; } V4;
V4 vadd(V4, V4);
V4 vchain(V4, V4, V4);
V4 vscale(V4, const f4 *, int64_t);
int main(void) {
  f4 a = {1, 2, 3, 4}, b = {5, -6, 7, 0.5f}, c = {0.25f, 8, -1, 3};
  V4 va = {a}, vb = {b}, vc = {c};
  f4 s = vadd(va, vb).v, h = vchain(va, vb, vc).v;
  f4 xs[3] = {{1, 1, 1, 1}, {2, 0, -2, 4}, {0.5f, 3, 1, -1}};
  f4 k = vscale(vb, xs, 3).v;
  for (int i = 0; i < 4; i++) {
    if (s[i] != a[i] + b[i]) return 1 + i;
    if (h[i] != (a[i] * b[i] + c[i]) * a[i]) return 5 + i;
    if (k[i] != ((xs[0][i] * b[i] + xs[1][i] * b[i]) + xs[2][i] * b[i]) + b[i]) return 9 + i;
  }
  return 0;
}
)";
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("linux", false), x64, 0, &mut obj), "the System V object");
    assert(object_of(lir, tgt::axis_index("windows", false), x64, 0, &mut obj), "the Microsoft x64 object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_native(lir, drv), 0);
}

// x86-64 swaps the bytes of 2-, 4- and 8-byte lanes in an xmm register, in SSE2 (`swap_lane_bytes`): the
// words of a lane reversed by PSHUFLW and PSHUFHW (F2/F3 0F 70), then each word's bytes by PSLLW and PSRLW
// by 8 (66 0F 71) and POR; no lane by lane through memory (no `bswap`, 0F C8+r).
@test
fn x86_swaps_lane_bytes_in_registers() {
    let lir = M"(lir ptr 8
sym @sw fn global
fn @sw
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v4i32 v0 align 0
  v3 = vop.swap_bytes.v4i32 (v2)
  store v3, v1 align 0
  v4 = load.v8i16 v0 align 0
  v5 = vop.swap_bytes.v8i16 (v4)
  store v5, v1+16 align 0
  v6 = load.v2i64 v0 align 0
  v7 = vop.swap_bytes.v2i64 (v6)
  store v7, v1+32 align 0
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the x86-64 object",
    );
    let mut shuf: u32 = 0;
    let mut shift: u32 = 0;
    let mut scalar = false;
    for k in 2..obj.len() - 1 {
        // The prefix, then a REX for the high registers.
        let p = if (obj[k - 1] & 0xF0) == 0x40 {
            obj[k - 2]
        } else {
            obj[k - 1]
        };
        shuf += (obj[k] == 0x0F && obj[k + 1] == 0x70 && (p == 0xF2 || p == 0xF3)) as u32;
        shift += (obj[k] == 0x0F && obj[k + 1] == 0x71) as u32;
        scalar = scalar || obj[k] == 0x0F && obj[k + 1] >= 0xC8 && obj[k + 1] <= 0xCF && (obj[k - 1] & 0xF0) == 0x40;
    }
    assert(
        shuf == 4 && shift == 6 && !scalar,
        format("PSHUFLW, PSHUFHW, word shifts: {} {} {}", shuf, shift, scalar).as_str(),
    );
}

// A reference made of a pointer (`&*(data + i)`, the iterator's `next`) is never null: a sum over a
// `Vector`'s `iter()` tests no `Option` of it, and vectorizes.
@test
fn a_sum_over_a_vectors_iterator_vectorizes() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        "@noinline\nfn total(v: &Vector<u32>) u32 {\n    let mut s: u32 = 0;\n    for x in v.iter() {\n        s = s.wrapping_add(*x);\n    }\n    return s;\n}\n\nfn main() i32 {\n    let mut v = Vector::<u32>::new();\n    v.push(3);\n    return total(&v) as i32;\n}\n",
    );
    let r = cli::superc_env_in(p.dir(), "SC_LIR_PRINT", "total", "build -O2 main.spc -o app");
    let ok = r.ok() && r.out_has("fn @") && r.out_has("add.v4i32") && !r.out_has("ptrtoint");
    if !ok {
        r.show();
    }
    assert(ok, "a vector sum, no null test");
}

// A loop that reads `s[n - 1 - k]` with its check hoisted vectorizes: each vector loads the elements below
// and reverses its lanes (a `swizzle`; arm64 `rev64` and `ext`, x86-64 `pshufd`), for lanes of 1 to 8 bytes,
// with each element in its place.
@test
fn reversed_accesses_vectorize() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(@noinline
fn rev8(d: []mut u8, s: []u8) { let n = d.len(); for k in 0..n { d[k] = s[n - 1 - k]; } }
@noinline
fn rev16(d: []mut u16, s: []u16) { let n = d.len(); for k in 0..n { d[k] = s[n - 1 - k]; } }
@noinline
fn rev32(d: []mut u32, s: []u32) { let n = d.len(); for k in 0..n { d[k] = s[n - 1 - k]; } }
@noinline
fn rev64(d: []mut u64, s: []u64) { let n = d.len(); for k in 0..n { d[k] = s[n - 1 - k] + 1; } }

fn main() i32 {
    let mut a = Vector::<u8>::new();
    let mut b = Vector::<u8>::new();
    let mut c = Vector::<u16>::new();
    let mut e = Vector::<u16>::new();
    let mut f = Vector::<u32>::new();
    let mut g = Vector::<u32>::new();
    let mut h = Vector::<u64>::new();
    let mut q = Vector::<u64>::new();
    for k in 0..67usize {
        a.push((k * 3 + 1) as u8);
        c.push((k * 5 + 2) as u16);
        f.push((k * 7 + 3) as u32);
        h.push((k * 11 + 4) as u64);
        b.push(0);
        e.push(0);
        g.push(0);
        q.push(0);
    }
    rev8(b.as_mut_slice(), a.as_slice());
    rev16(e.as_mut_slice(), c.as_slice());
    rev32(g.as_mut_slice(), f.as_slice());
    rev64(q.as_mut_slice(), h.as_slice());
    for k in 0..67usize {
        if b[k] != a[66 - k] || e[k] != c[66 - k] || g[k] != f[66 - k] || q[k] != h[66 - k] + 1 {
            return 1;
        }
    }
    return 0;
}
)",
    );
    let r = cli::superc_env_in(p.dir(), "SC_LIR_PRINT", "rev32", "build --profile=release main.spc -o app");
    let ok = r.ok() && r.out_has("swizzle");
    if !ok {
        r.show();
    }
    assert(ok, "a swizzle");
    let mut cmd = format("\"{}/app\"", p.dir());
    assert_eq(cli::run_with(cmd.cstr(), null, null, null, ""), 0);
}

// A `compress_store` lowers to one test that the vector's lanes fit after the start, whole stores of its
// steps, and at the end of the slice a second test, the bounds trap and a lane loop that checks nothing
// (`unchecked`: no checked `compress_store` is left); a checked gather to one comparison of its indices with the length, a failure block that traps at the
// lowest failing active lane (`__sc_lane_bounds`), and a gather that checks no lane, whose lanes of a
// constant mask then load. On an x86-64 host the copy for AVX2 moves 8 lanes a step by a vector of
// indices, and the baseline one loads each gathered lane into lane 0 of zeros. The program checks the
// packed lanes, the elements past the last vector and the gathered sums in the copy its processor runs,
// and with an argument the trap's text: the lowest failing lane is 9, since the mask leaves lane 5 out.
@test
fn compress_store_and_gather_check_their_range_once() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::simd;
@noinline
fn lowpack(v: Simd<f32, 16>, t: f32, out: []mut f32, k: usize) usize {
    return simd::compress_store(out, k, v.greater_than(Simd::<f32, 16>::splat(t)), v);
}
@noinline
fn lowpick(x: []f32, ix: Simd<u32, 16>) f32 {
    return simd::reduce_add_tree(simd::gather(x, ix, Mask::<16>::splat(true), Simd::<f32, 16>::splat(0.0)));
}
@noinline
fn lowpart(x: []f32, ix: Simd<u32, 16>, m: u64) f32 {
    return simd::reduce_add_tree(simd::gather(x, ix, Mask::<16>::from_bits_truncate(m), Simd::<f32, 16>::splat(0.0)));
}
fn main(args: Vector<str>) i32 {
    let mut x = [0.0f32; 64];
    let mut ix = [0u32; 16];
    let mut out = [-1.0f32; 96];
    for k in 0..64usize {
        x[k] = (k * 37 % 64) as f32;
    }
    for k in 0..16usize {
        ix[k] = ((k * 5 + 3) % 64) as u32;
    }
    let mut n: usize = 0;
    for c in 0..4usize {
        n += lowpack(simd::load::<f32, 16>(x, 16 * c), 20.5, out, n);
    }
    let mut j: usize = 0;
    for k in 0..64usize {
        if x[k] > 20.5 {
            if out[j] != x[k] {
                return 1;
            }
            j += 1;
        }
    }
    if n != j {
        return 2;
    }
    for k in 64..96usize {
        if out[k] != -1.0 {
            return 3;
        }
    }
    // 12 elements for 16 lanes, 8 of them active: the whole stores run at the end of a slice too, so
    // an element after the count holds a lane.
    let mut near = [-1.0f32; 12];
    let mut w = [0.0f32; 16];
    for k in 0..8usize {
        w[k] = 30.0 + k as f32;
    }
    if lowpack(simd::load::<f32, 16>(w, 0), 20.5, near, 0) != 8 || near[7] != 37.0 || near[8] == -1.0 {
        return 6;
    }
    let mut want: f32 = 0.0;
    let mut part: f32 = 0.0;
    for k in 0..16usize {
        want += x[ix[k] as usize];
        if k != 5 {
            part += x[ix[k] as usize];
        }
    }
    if lowpick(x, simd::load::<u32, 16>(ix, 0)) != want {
        return 4;
    }
    // Lane 5 is not active: its index is not checked.
    ix[5] = 70;
    if lowpart(x, simd::load::<u32, 16>(ix, 0), 0xFFDF) != part {
        return 5;
    }
    if args.len() > 1 {
        ix[9] = 64;
        ix[12] = 99;
        return lowpart(x, simd::load::<u32, 16>(ix, 0), 0xFFDF) as i32;
    }
    return 0;
}
)",
    );
    let r = cli::superc_env_in(p.dir(), "SC_LIR_PRINT", "lowp", "build --profile=release main.spc -o app");
    let mut ok = r.ok() && r.out_has("vop.compress_store.s.unchecked") && !r.out_has("vop.compress_store.s.i");
    ok = ok && r.out_has("__sc_vec_bounds");
    // No checked gather is left: the trap's call, and the lanes' loads under the constant mask.
    ok = ok && !r.out_has("vop.gather.") && r.out_has("__sc_lane_bounds") && r.out_has("load.f32");
    if tgt::host_isa() == tgt::axis_index("x86_64", true) {
        ok = ok && r.out_has("swizzle_or_zero.unchecked.v8i32") && r.out_has("vinsert.0.v4f32");
    }
    if !ok {
        r.show();
    }
    assert(ok, "one range test, whole steps, a gather without lane checks");
    // No count is made before the branch (each arm makes its own): an engine that places a value in each
    // block that reads it then makes the mask's values once. wasm32's first count is in the rare block.
    let w = cli::superc_env_in(
        p.dir(),
        "SC_LIR_PRINT",
        "lowpack",
        "build --profile=release --target=wasm main.spc -o app.wasm",
    );
    let count = w.text().find("popcnt.");
    let rare = w.text().find(": unlikely");
    let wok = w.ok() && rare >= 0 && rare < count;
    if !wok {
        w.show();
    }
    assert(wok, "no count before the branch");
    let mut cmd = format("\"{}/app\"", p.dir());
    assert_eq(cli::run_with(cmd.cstr(), null, null, null, ""), 0);
    let mut trap = format("\"{}/app\" trap", p.dir());
    let mut op = format("{}/.trapout", p.dir());
    let t = cli::exec_env(trap.cstr(), op.cstr(), "");
    assert(t.exit != 0 && t.out_shows("lane 9: index out of bounds: the index is 64 but the length is 64"), "the trap");
}

// On an arm64 host, `reduce_add_tree` of an `f32x4` (its Neon entry's `vget_low_f32` and `vget_lane_f32`)
// lowers to a vector's low half and lane reads at constant indexes (`intrin::lane_read`), through no slot.
@test
fn neon_low_halves_and_lane_reads_lower_to_vector_operations() {
    if tgt::host_isa() != tgt::axis_index("aarch64", true) {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        "import std::simd;\n@noinline\nfn tree(v: f32x4) f32 {\n    return simd::reduce_add_tree(v);\n}\n\nfn main() i32 {\n    return tree(f32x4::splat(2.5)) as i32 - 10;\n}\n",
    );
    let r = cli::superc_env_in(p.dir(), "SC_LIR_PRINT", "tree", "build -O2 main.spc -o app");
    let ok = r.ok() && r.out_has("vop.low_half.v2f32") && r.out_has("vextract.1.f32") && !r.out_has("slotaddr");
    if !ok {
        r.show();
    }
    assert(ok, "a low half and lane reads");
}

// A splat of a lane of a vector in a register broadcasts the lane in place (`lv::FOLD_LANE`; arm64 `dup v,
// v[k]`, x86-64 `pshufd`): 4- and 8-byte lanes, integer and float, of 8- and 16-byte vectors, every index;
// a float product by one multiplies by the lane (arm64 `fmul v, v, v[k]`, `lv::FOLD_LANE_MUL`).
@test
fn splats_of_lanes_run() {
    let lir = M"(lir ptr 8
sym @lsplat fn global
fn @lsplat
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v4f32 v0 align 2
  v3 = vextract.0.f32 v2
  v4 = splat.v4f32 v3
  v5 = vextract.3.f32 v2
  v6 = splat.v4f32 v5
  v7 = fmul.v4f32 v4, v2
  v8 = fadd.v4f32 v7, v6
  store v8, v1 align 2
  v9 = load.v2f64 v0+16 align 3
  v10 = vextract.1.f64 v9
  v11 = splat.v2f64 v10
  store v11, v1+16 align 3
  v12 = load.v4i32 v0 align 2
  v13 = vextract.2.i32 v12
  v14 = splat.v4i32 v13
  v15 = add.v4i32 v14, v12
  store v15, v1+32 align 2
  v16 = load.v2i64 v0 align 3
  v17 = vextract.1.i64 v16
  v18 = splat.v2i64 v17
  v19 = vextract.0.i64 v16
  v20 = splat.v2i64 v19
  v21 = xor.v2i64 v18, v20
  store v21, v1+48 align 3
  v22 = load.v2f32 v0 align 2
  v23 = vextract.1.f32 v22
  v24 = splat.v2f32 v23
  store v24, v1+64 align 2
  v25 = vextract.1.f32 v2
  v26 = splat.v2f32 v25
  store v26, v1+72 align 2
  v27 = vextract.2.f32 v2
  v28 = splat.v4f32 v27
  v29 = fmul.v4f32 v2, v28
  store v29, v1+80 align 2
  v30 = vextract.1.f64 v9
  v31 = splat.v2f64 v30
  v32 = fmul.v2f64 v9, v31
  store v32, v1+96 align 3
  v33 = vextract.1.f32 v22
  v34 = splat.v2f32 v33
  v35 = fmul.v2f32 v22, v34
  store v35, v1+112 align 2
  ret
)";
    let drv = M"(#include <stdint.h>
#include <string.h>
void lsplat(const void *, void *);
int main(void) {
  float f[8] = {1.5f, -2, 3.25f, 8, 0, 0, 0, 0};
  double d[2];
  unsigned char in[32], o[120];
  memcpy(in, f, 16);
  d[0] = 7.5; d[1] = -0.125;
  memcpy(in + 16, d, 16);
  lsplat(in, o);
  float r[4], s[2], u[2], m[4], t[2]; double e[2], g[2]; int32_t w[4], iw[4]; int64_t q[2], iq[2];
  memcpy(m, o + 80, 16); memcpy(g, o + 96, 16); memcpy(t, o + 112, 8);
  memcpy(r, o, 16); memcpy(e, o + 16, 16); memcpy(w, o + 32, 16); memcpy(q, o + 48, 16);
  memcpy(s, o + 64, 8); memcpy(u, o + 72, 8); memcpy(iw, in, 16); memcpy(iq, in, 16);
  for (int i = 0; i < 4; i++) {
    if (r[i] != f[0] * f[i] + f[3]) return 1 + i;
    if (w[i] != (int32_t)((uint32_t)iw[2] + (uint32_t)iw[i])) return 5 + i;
    if (m[i] != f[i] * f[2]) return 15 + i;
  }
  for (int i = 0; i < 2; i++) {
    if (e[i] != d[1]) return 9 + i;
    if (q[i] != (iq[0] ^ iq[1])) return 11 + i;
    if (s[i] != f[1] || u[i] != f[1]) return 13 + i;
    if (g[i] != d[i] * d[1] || t[i] != f[i] * f[1]) return 19 + i;
  }
  return 0;
}
)";
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("linux", false), x64, 0, &mut obj), "the x86-64 object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A lane select with a zero side keeps the other side's lanes under the mask (`m ? x : 0`) or under its
// complement (`m ? 0 : x`): one `pand` or `pandn` on x86-64.
@test
fn lane_selects_with_a_zero_side() {
    let lir = M"(lir ptr 8
sym @split fn global
fn @split
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v4i32 v1 align 2
  v3 = wconst.v4i32 0x0, 0x0
  v4 = vcmp.sgt.v4i32 v2, v3
  v5 = vsel.v4i32 v4, v2, v3
  store v5, v0 align 2
  v6 = vsel.v4i32 v4, v3, v2
  store v6, v0+16 align 2
  ret
)";
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nvoid split(int32_t *, const int32_t *);\nint main(void) {\n  int32_t in[4] = {5, -7, 0, 2147483647}, out[8];\n  split(out, in);\n  for (int i = 0; i < 4; i++) {\n    if (out[i] != (in[i] > 0 ? in[i] : 0)) return 1 + i;\n    if (out[4 + i] != (in[i] > 0 ? 0 : in[i])) return 5 + i;\n  }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// Whether any lane of an 8-byte lane mask is set (`vop.reduce_or` compared with 0): arm64's UMAXV takes 8
// and 16-bit lanes, two 32-bit lanes another form.
@test
fn any_lane_of_a_narrow_mask_runs() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @anyn fn global
fn @anyn
  sig (ptr, ptr) -> i32
b0(v0: ptr, v1: ptr):
  v2 = iconst.i32 0
  v3 = load.v8i8 v0 align 0
  v4 = load.v8i8 v1 align 0
  v5 = vcmp.eq.v8i8 v3, v4
  v6 = vcmp.ult.v8i8 v3, v4
  v7 = or.v8i8 v5, v6
  v8 = vop.reduce_or.i8 (v5)
  v9 = iconst.i8 0
  v10 = icmp.ne v8, v9
  v11 = vop.reduce_or.i8 (v7)
  v12 = iconst.i8 0
  v13 = icmp.ne v11, v12
  v14 = load.v4i16 v0 align 0
  v15 = load.v4i16 v1 align 0
  v16 = vcmp.eq.v4i16 v14, v15
  v17 = vcmp.ult.v4i16 v14, v15
  v18 = or.v4i16 v16, v17
  v19 = vop.reduce_or.i16 (v16)
  v20 = iconst.i16 0
  v21 = icmp.ne v19, v20
  v22 = vop.reduce_or.i16 (v18)
  v23 = iconst.i16 0
  v24 = icmp.ne v22, v23
  v25 = load.v2i32 v0 align 0
  v26 = load.v2i32 v1 align 0
  v27 = vcmp.eq.v2i32 v25, v26
  v28 = vcmp.ult.v2i32 v25, v26
  v29 = or.v2i32 v27, v28
  v30 = vop.reduce_or.i32 (v27)
  v31 = iconst.i32 0
  v32 = icmp.ne v30, v31
  v33 = vop.reduce_or.i32 (v29)
  v34 = iconst.i32 0
  v35 = icmp.ne v33, v34
  v36 = zext.i32 v10
  v37 = iconst.i32 0
  v38 = shl.i32 v36, v37
  v39 = or.i32 v2, v38
  v40 = zext.i32 v13
  v41 = iconst.i32 1
  v42 = shl.i32 v40, v41
  v43 = or.i32 v39, v42
  v44 = zext.i32 v21
  v45 = iconst.i32 2
  v46 = shl.i32 v44, v45
  v47 = or.i32 v43, v46
  v48 = zext.i32 v24
  v49 = iconst.i32 3
  v50 = shl.i32 v48, v49
  v51 = or.i32 v47, v50
  v52 = zext.i32 v32
  v53 = iconst.i32 4
  v54 = shl.i32 v52, v53
  v55 = or.i32 v51, v54
  v56 = zext.i32 v35
  v57 = iconst.i32 5
  v58 = shl.i32 v56, v57
  v59 = or.i32 v55, v58
  ret v59
)";
    let drv = "#include <stdint.h>\n#include <string.h>\nint32_t anyn(const void *, const void *);\n#define T(U, at) { U x[8 / sizeof(U)], y[8 / sizeof(U)]; memcpy(x, a, 8); memcpy(y, b, 8); int e = 0, o = 0; for (unsigned i = 0; i < 8 / sizeof(U); i++) { e |= x[i] == y[i]; o |= x[i] < y[i] || x[i] == y[i]; } want |= e << at | o << (at + 1); }\nstatic int check(const unsigned char *a, const unsigned char *b) {\n  int want = 0;\n  T(uint8_t, 0) T(uint16_t, 2) T(uint32_t, 4)\n  return anyn(a, b) == want;\n}\nint main(void) {\n  unsigned char a[8], b[8];\n  for (int i = 0; i < 8; i++) { a[i] = (unsigned char)(i * 37 + 3); b[i] = a[i]; }\n  if (!check(a, b)) return 1;\n  for (int i = 0; i < 8; i++) b[i] = (unsigned char)(a[i] - 1);\n  if (!check(a, b)) return 2;\n  b[7] = a[7];\n  if (!check(a, b)) return 3;\n  b[7] = (unsigned char)(a[7] + 1);\n  if (!check(a, b)) return 4;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_sse41(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Whether any lane of a lane mask is set (`vop.reduce_or` compared with 0) of comparisons of every lane
// width and their `and`, `or` and `xor` (x86-64: `pmovmskb` and `test`, AVX2's `vpmovmskb` for 32 bytes).
@test
fn any_lane_of_a_mask_runs() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @anyl fn global
fn @anyl
  sig (ptr, ptr) -> i32
b0(v0: ptr, v1: ptr):
  v2 = iconst.i32 0
  v3 = iconst.i32 1
  v4 = load.v16i8 v0 align 0
  v5 = load.v16i8 v1 align 0
  v6 = vcmp.eq.v16i8 v4, v5
  v7 = vcmp.sgt.v16i8 v4, v5
  v8 = vcmp.ult.v16i8 v4, v5
  v9 = and.v16i8 v6, v7
  v10 = or.v16i8 v8, v6
  v11 = xor.v16i8 v6, v7
  v12 = vop.reduce_or.i8 (v6)
  v13 = iconst.i8 0
  v14 = icmp.ne v12, v13
  v15 = vop.reduce_or.i8 (v9)
  v16 = iconst.i8 0
  v17 = icmp.ne v15, v16
  v18 = vop.reduce_or.i8 (v10)
  v19 = iconst.i8 0
  v20 = icmp.ne v18, v19
  v21 = vop.reduce_or.i8 (v11)
  v22 = iconst.i8 0
  v23 = icmp.ne v21, v22
  v24 = load.v8i16 v0 align 0
  v25 = load.v8i16 v1 align 0
  v26 = vcmp.eq.v8i16 v24, v25
  v27 = vcmp.sgt.v8i16 v24, v25
  v28 = vcmp.ult.v8i16 v24, v25
  v29 = and.v8i16 v26, v27
  v30 = or.v8i16 v28, v26
  v31 = xor.v8i16 v26, v27
  v32 = vop.reduce_or.i16 (v26)
  v33 = iconst.i16 0
  v34 = icmp.ne v32, v33
  v35 = vop.reduce_or.i16 (v29)
  v36 = iconst.i16 0
  v37 = icmp.ne v35, v36
  v38 = vop.reduce_or.i16 (v30)
  v39 = iconst.i16 0
  v40 = icmp.ne v38, v39
  v41 = vop.reduce_or.i16 (v31)
  v42 = iconst.i16 0
  v43 = icmp.ne v41, v42
  v44 = load.v4i32 v0 align 0
  v45 = load.v4i32 v1 align 0
  v46 = vcmp.eq.v4i32 v44, v45
  v47 = vcmp.sgt.v4i32 v44, v45
  v48 = vcmp.ult.v4i32 v44, v45
  v49 = and.v4i32 v46, v47
  v50 = or.v4i32 v48, v46
  v51 = xor.v4i32 v46, v47
  v52 = vop.reduce_or.i32 (v46)
  v53 = iconst.i32 0
  v54 = icmp.ne v52, v53
  v55 = vop.reduce_or.i32 (v49)
  v56 = iconst.i32 0
  v57 = icmp.ne v55, v56
  v58 = vop.reduce_or.i32 (v50)
  v59 = iconst.i32 0
  v60 = icmp.ne v58, v59
  v61 = vop.reduce_or.i32 (v51)
  v62 = iconst.i32 0
  v63 = icmp.ne v61, v62
  v64 = load.v2i64 v0 align 0
  v65 = load.v2i64 v1 align 0
  v66 = vcmp.eq.v2i64 v64, v65
  v67 = vcmp.sgt.v2i64 v64, v65
  v68 = vcmp.ult.v2i64 v64, v65
  v69 = and.v2i64 v66, v67
  v70 = or.v2i64 v68, v66
  v71 = xor.v2i64 v66, v67
  v72 = vop.reduce_or.i64 (v66)
  v73 = iconst.i64 0
  v74 = icmp.ne v72, v73
  v75 = vop.reduce_or.i64 (v69)
  v76 = iconst.i64 0
  v77 = icmp.ne v75, v76
  v78 = vop.reduce_or.i64 (v70)
  v79 = iconst.i64 0
  v80 = icmp.ne v78, v79
  v81 = vop.reduce_or.i64 (v71)
  v82 = iconst.i64 0
  v83 = icmp.ne v81, v82
  v84 = zext.i32 v14
  v85 = iconst.i32 0
  v86 = shl.i32 v84, v85
  v87 = or.i32 v2, v86
  v88 = zext.i32 v17
  v89 = iconst.i32 1
  v90 = shl.i32 v88, v89
  v91 = or.i32 v87, v90
  v92 = zext.i32 v20
  v93 = iconst.i32 2
  v94 = shl.i32 v92, v93
  v95 = or.i32 v91, v94
  v96 = zext.i32 v23
  v97 = iconst.i32 3
  v98 = shl.i32 v96, v97
  v99 = or.i32 v95, v98
  v100 = zext.i32 v34
  v101 = iconst.i32 4
  v102 = shl.i32 v100, v101
  v103 = or.i32 v99, v102
  v104 = zext.i32 v37
  v105 = iconst.i32 5
  v106 = shl.i32 v104, v105
  v107 = or.i32 v103, v106
  v108 = zext.i32 v40
  v109 = iconst.i32 6
  v110 = shl.i32 v108, v109
  v111 = or.i32 v107, v110
  v112 = zext.i32 v43
  v113 = iconst.i32 7
  v114 = shl.i32 v112, v113
  v115 = or.i32 v111, v114
  v116 = zext.i32 v54
  v117 = iconst.i32 8
  v118 = shl.i32 v116, v117
  v119 = or.i32 v115, v118
  v120 = zext.i32 v57
  v121 = iconst.i32 9
  v122 = shl.i32 v120, v121
  v123 = or.i32 v119, v122
  v124 = zext.i32 v60
  v125 = iconst.i32 10
  v126 = shl.i32 v124, v125
  v127 = or.i32 v123, v126
  v128 = zext.i32 v63
  v129 = iconst.i32 11
  v130 = shl.i32 v128, v129
  v131 = or.i32 v127, v130
  v132 = zext.i32 v74
  v133 = iconst.i32 12
  v134 = shl.i32 v132, v133
  v135 = or.i32 v131, v134
  v136 = zext.i32 v77
  v137 = iconst.i32 13
  v138 = shl.i32 v136, v137
  v139 = or.i32 v135, v138
  v140 = zext.i32 v80
  v141 = iconst.i32 14
  v142 = shl.i32 v140, v141
  v143 = or.i32 v139, v142
  v144 = iconst.i32 32768
  br v83, b1, b2
b1:
  v145 = or.i32 v143, v144
  ret v145
b2:
  ret v143
)";
    let drv = "#include <stdint.h>\n#include <string.h>\nint32_t anyl(const void *, const void *);\n#define T(S, U, at) { S x[16 / sizeof(S)], y[16 / sizeof(S)]; memcpy(x, a, 16); memcpy(y, b, 16); int e = 0, n = 0, o = 0, q = 0; for (unsigned i = 0; i < 16 / sizeof(S); i++) { int eq = x[i] == y[i], gt = x[i] > y[i]; e |= eq; n |= eq && gt; o |= (U)x[i] < (U)y[i] || eq; q |= eq != gt; } want |= e << at | n << (at + 1) | o << (at + 2) | q << (at + 3); }\nstatic int check(const unsigned char *a, const unsigned char *b) {\n  int want = 0;\n  T(int8_t, uint8_t, 0) T(int16_t, uint16_t, 4) T(int32_t, uint32_t, 8) T(int64_t, uint64_t, 12)\n  return anyl(a, b) == want;\n}\nint main(void) {\n  unsigned char a[16], b[16];\n  for (int i = 0; i < 16; i++) { a[i] = (unsigned char)(i * 37 + 3); b[i] = (unsigned char)(i * 37 + 3); }\n  if (!check(a, b)) return 1;\n  for (int i = 0; i < 16; i++) b[i] = (unsigned char)(a[i] + 1);\n  if (!check(a, b)) return 2;\n  b[16 - 1] = a[16 - 1];\n  if (!check(a, b)) return 3;\n  for (int i = 0; i < 16; i++) b[i] = (unsigned char)(a[i] - 1);\n  if (!check(a, b)) return 4;\n  b[0] = 0x80; a[0] = 0x7F;\n  if (!check(a, b)) return 5;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wide(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
    let wide = M"(lir ptr 8
sym @anyl fn global
fn @anyl
  sig (ptr, ptr) -> i32
b0(v0: ptr, v1: ptr):
  v2 = iconst.i32 0
  v3 = iconst.i32 1
  v4 = load.v32i8 v0 align 0
  v5 = load.v32i8 v1 align 0
  v6 = vcmp.eq.v32i8 v4, v5
  v7 = vcmp.sgt.v32i8 v4, v5
  v8 = vcmp.ult.v32i8 v4, v5
  v9 = and.v32i8 v6, v7
  v10 = or.v32i8 v8, v6
  v11 = xor.v32i8 v6, v7
  v12 = vop.reduce_or.i8 (v6)
  v13 = iconst.i8 0
  v14 = icmp.ne v12, v13
  v15 = vop.reduce_or.i8 (v9)
  v16 = iconst.i8 0
  v17 = icmp.ne v15, v16
  v18 = vop.reduce_or.i8 (v10)
  v19 = iconst.i8 0
  v20 = icmp.ne v18, v19
  v21 = vop.reduce_or.i8 (v11)
  v22 = iconst.i8 0
  v23 = icmp.ne v21, v22
  v24 = load.v16i16 v0 align 0
  v25 = load.v16i16 v1 align 0
  v26 = vcmp.eq.v16i16 v24, v25
  v27 = vcmp.sgt.v16i16 v24, v25
  v28 = vcmp.ult.v16i16 v24, v25
  v29 = and.v16i16 v26, v27
  v30 = or.v16i16 v28, v26
  v31 = xor.v16i16 v26, v27
  v32 = vop.reduce_or.i16 (v26)
  v33 = iconst.i16 0
  v34 = icmp.ne v32, v33
  v35 = vop.reduce_or.i16 (v29)
  v36 = iconst.i16 0
  v37 = icmp.ne v35, v36
  v38 = vop.reduce_or.i16 (v30)
  v39 = iconst.i16 0
  v40 = icmp.ne v38, v39
  v41 = vop.reduce_or.i16 (v31)
  v42 = iconst.i16 0
  v43 = icmp.ne v41, v42
  v44 = load.v8i32 v0 align 0
  v45 = load.v8i32 v1 align 0
  v46 = vcmp.eq.v8i32 v44, v45
  v47 = vcmp.sgt.v8i32 v44, v45
  v48 = vcmp.ult.v8i32 v44, v45
  v49 = and.v8i32 v46, v47
  v50 = or.v8i32 v48, v46
  v51 = xor.v8i32 v46, v47
  v52 = vop.reduce_or.i32 (v46)
  v53 = iconst.i32 0
  v54 = icmp.ne v52, v53
  v55 = vop.reduce_or.i32 (v49)
  v56 = iconst.i32 0
  v57 = icmp.ne v55, v56
  v58 = vop.reduce_or.i32 (v50)
  v59 = iconst.i32 0
  v60 = icmp.ne v58, v59
  v61 = vop.reduce_or.i32 (v51)
  v62 = iconst.i32 0
  v63 = icmp.ne v61, v62
  v64 = load.v4i64 v0 align 0
  v65 = load.v4i64 v1 align 0
  v66 = vcmp.eq.v4i64 v64, v65
  v67 = vcmp.sgt.v4i64 v64, v65
  v68 = vcmp.ult.v4i64 v64, v65
  v69 = and.v4i64 v66, v67
  v70 = or.v4i64 v68, v66
  v71 = xor.v4i64 v66, v67
  v72 = vop.reduce_or.i64 (v66)
  v73 = iconst.i64 0
  v74 = icmp.ne v72, v73
  v75 = vop.reduce_or.i64 (v69)
  v76 = iconst.i64 0
  v77 = icmp.ne v75, v76
  v78 = vop.reduce_or.i64 (v70)
  v79 = iconst.i64 0
  v80 = icmp.ne v78, v79
  v81 = vop.reduce_or.i64 (v71)
  v82 = iconst.i64 0
  v83 = icmp.ne v81, v82
  v84 = zext.i32 v14
  v85 = iconst.i32 0
  v86 = shl.i32 v84, v85
  v87 = or.i32 v2, v86
  v88 = zext.i32 v17
  v89 = iconst.i32 1
  v90 = shl.i32 v88, v89
  v91 = or.i32 v87, v90
  v92 = zext.i32 v20
  v93 = iconst.i32 2
  v94 = shl.i32 v92, v93
  v95 = or.i32 v91, v94
  v96 = zext.i32 v23
  v97 = iconst.i32 3
  v98 = shl.i32 v96, v97
  v99 = or.i32 v95, v98
  v100 = zext.i32 v34
  v101 = iconst.i32 4
  v102 = shl.i32 v100, v101
  v103 = or.i32 v99, v102
  v104 = zext.i32 v37
  v105 = iconst.i32 5
  v106 = shl.i32 v104, v105
  v107 = or.i32 v103, v106
  v108 = zext.i32 v40
  v109 = iconst.i32 6
  v110 = shl.i32 v108, v109
  v111 = or.i32 v107, v110
  v112 = zext.i32 v43
  v113 = iconst.i32 7
  v114 = shl.i32 v112, v113
  v115 = or.i32 v111, v114
  v116 = zext.i32 v54
  v117 = iconst.i32 8
  v118 = shl.i32 v116, v117
  v119 = or.i32 v115, v118
  v120 = zext.i32 v57
  v121 = iconst.i32 9
  v122 = shl.i32 v120, v121
  v123 = or.i32 v119, v122
  v124 = zext.i32 v60
  v125 = iconst.i32 10
  v126 = shl.i32 v124, v125
  v127 = or.i32 v123, v126
  v128 = zext.i32 v63
  v129 = iconst.i32 11
  v130 = shl.i32 v128, v129
  v131 = or.i32 v127, v130
  v132 = zext.i32 v74
  v133 = iconst.i32 12
  v134 = shl.i32 v132, v133
  v135 = or.i32 v131, v134
  v136 = zext.i32 v77
  v137 = iconst.i32 13
  v138 = shl.i32 v136, v137
  v139 = or.i32 v135, v138
  v140 = zext.i32 v80
  v141 = iconst.i32 14
  v142 = shl.i32 v140, v141
  v143 = or.i32 v139, v142
  v144 = iconst.i32 32768
  br v83, b1, b2
b1:
  v145 = or.i32 v143, v144
  ret v145
b2:
  ret v143
)";
    let wdrv = "#include <stdint.h>\n#include <string.h>\nint32_t anyl(const void *, const void *);\n#define T(S, U, at) { S x[32 / sizeof(S)], y[32 / sizeof(S)]; memcpy(x, a, 32); memcpy(y, b, 32); int e = 0, n = 0, o = 0, q = 0; for (unsigned i = 0; i < 32 / sizeof(S); i++) { int eq = x[i] == y[i], gt = x[i] > y[i]; e |= eq; n |= eq && gt; o |= (U)x[i] < (U)y[i] || eq; q |= eq != gt; } want |= e << at | n << (at + 1) | o << (at + 2) | q << (at + 3); }\nstatic int check(const unsigned char *a, const unsigned char *b) {\n  int want = 0;\n  T(int8_t, uint8_t, 0) T(int16_t, uint16_t, 4) T(int32_t, uint32_t, 8) T(int64_t, uint64_t, 12)\n  return anyl(a, b) == want;\n}\nint main(void) {\n  unsigned char a[32], b[32];\n  for (int i = 0; i < 32; i++) { a[i] = (unsigned char)(i * 37 + 3); b[i] = (unsigned char)(i * 37 + 3); }\n  if (!check(a, b)) return 1;\n  for (int i = 0; i < 32; i++) b[i] = (unsigned char)(a[i] + 1);\n  if (!check(a, b)) return 2;\n  b[32 - 1] = a[32 - 1];\n  if (!check(a, b)) return 3;\n  for (int i = 0; i < 32; i++) b[i] = (unsigned char)(a[i] - 1);\n  if (!check(a, b)) return 4;\n  b[0] = 0x80; a[0] = 0x7F;\n  if (!check(a, b)) return 5;\n  return 0;\n}\n";
    assert_eq(run_wide(wide, wdrv), 0);
}

// Without AVX, SSE4.1's `blendvps` of a float `fmin` or `fmax` takes its mask in xmm0 (`float_lanes`), which
// the plan may give a value across the operation (Windows' caller-saved xmm0 to xmm5, `float_reg`): the
// operation then blends with SSE2's logic instead. A reduction of a generated vector program that reached
// that case.
const BLEND_UNDER_PLAN: str<'static> = M"(import string;
import stdlib;

const fn pick<T: Copy>(c: bool, a: T, b: T) T {
    if c {
        return a;
    }
    return b;
}

const fn hmix(h: u64, x: u64) u64 {
    return (h ^ x).wrapping_mul(0x100000001B3);
}

const fn hv_u32<const N: usize>(v: Simd<u32, N>) u64 {
    let mut h: u64 = N as u64;
    for x in v.to_array() {
        h = hmix(h, x as u64);
    }
    return h;
}

const fn hv_u64<const N: usize>(v: Simd<u64, N>) u64 {
    let mut h: u64 = N as u64;
    for x in v.to_array() {
        h = hmix(h, x as u64);
    }
    return h;
}

const fn hc_f32<const N: usize>(v: Simd<f32, N>) u64 {
    return hv_u32(v.is_nan().choose(Simd::<u32, N>::splat(0x7fc00000), v.to_bits()));
}

static mut SINK: usize = 0;

@noinline
fn opr<T>(x: T) T {
    unsafe SINK += 1;
    return x;
}

const fn vk25(a: [u32; 4], b: [u32; 4], c: [u32; 4], s0: u64) u64 {
    let x = Simd::<f32, 4>::from_bits(Simd::<u32, 4>::from_array(a));
    let y = Simd::<f32, 4>::from_bits(Simd::<u32, 4>::from_array(b));
    let z = Simd::<f32, 4>::from_bits(Simd::<u32, 4>::from_array(c));
    let m = s0;
    let _ = m;
    let s = s0 as u64;
    let _ = x;
    let _ = y;
    let _ = z;
    let _ = s;
    return hc_f32(x.clamp(y, z));
}

fn main(args: Vector<str>) i32 {
    let _ = args;
    eprintln("V 25 {}", vk25(opr::<[u32; 4]>([0x7fa00000, 0xbfc00000, 0x427cf8c5, 0x40200000]), opr::<[u32; 4]>([0x380423ef, 0x318d7377, 0xbf800000, 0x00000000]), opr::<[u32; 4]>([0xbf800000, 0x4f000000, 0x3f000000, 0x32e4bb91]), opr::<u64>(17345766232715869312)));
    return 0;
}
)";

@test
fn an_sse41_float_minimum_keeps_a_planned_value_in_xmm0() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("main.spc", BLEND_UNDER_PLAN);
    let r = cli::superc_env_in(
        p.dir(),
        "SC_NATIVE_STATS",
        "1",
        "build --target=windows --arch=x86_64 --target-feature=x86-64-v2 main.spc -o bin",
    );
    if !r.out_has("main native") {
        r.show();
    }
    assert(r.out_has("main native"), "main compiles natively at x86-64-v2");
}

// An `or` reduction whose uses test it against 0 alone is wasm32's `v128.any_true` (`truth_only`): `@has`
// branches on it through a folded comparison. `@bits` returns the reduction, which keeps every bit. Both
// give the C results.
@test
fn or_reductions_tested_against_zero_ask_whether_a_lane_is_set() {
    let lir = M"(lir ptr 8
sym @has fn global
sym @bits fn global
fn @has
  sig (ptr, i8) -> i32
b0(v0: ptr, v1: i8):
  v2 = splat.v16i8 v1
  v3 = iconst.i8 0
  v4 = load.v16i8 v0 align 0
  v5 = vcmp.eq.v16i8 v4, v2
  v6 = vop.reduce_or.i8 (v5)
  v7 = icmp.eq v6, v3
  br v7, b1, b2
b1:
  v8 = iconst.i32 7
  ret v8
b2:
  v9 = iconst.i32 9
  ret v9
fn @bits
  sig (ptr) -> i8
b0(v0: ptr):
  v1 = load.v16i8 v0 align 0
  v2 = vop.reduce_or.i8 (v1)
  ret v2
)";
    let mut obj = Vector::<u8>::new();
    let w = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&w, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    // `@has`: i8x16.eq, v128.any_true.
    let any: [u8; 4] = [0xFD, 0x23, 0xFD, 0x53];
    assert(holds(&obj, any[0..4]), "has");
    let drv = M"(#include <stdint.h>
int32_t has(const uint8_t *, uint8_t);
uint8_t bits(const uint8_t *);
int main(void) {
  uint8_t s[16];
  for (int k = 0; k < 16; k++) s[k] = (uint8_t)(k * 3);
  for (int c = 0; c < 60; c++) {
    int in = 0;
    for (int k = 0; k < 16; k++) in |= s[k] == c;
    if (has(s, (uint8_t)c) != (in ? 9 : 7)) return 1;
  }
  uint8_t o = 0;
  for (int k = 0; k < 16; k++) o |= s[k];
  if (bits(s) != o) return 2;
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// Swaps of a vector's lanes (`lv::lane_perm`: the 8-byte halves, the lanes within each 8 bytes, both) are
// one shuffle in registers: x86-64's PSHUFD (immediates 0x4E, 0xB1, 0x1B), arm64's EXT and REV64. They run.
@test
fn lane_swaps_run_in_registers() {
    let src = M"(lir ptr 8
sym @sw fn global
fn @sw
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v4f32 v0 align 0
  v3 = vop.swizzle.v4f32 (v2) lanes [2, 3, 0, 1]
  v4 = vop.swizzle.v4f32 (v2) lanes [1, 0, 3, 2]
  v5 = vop.swizzle.v4f32 (v2) lanes [3, 2, 1, 0]
  v6 = load.v2f64 v0 align 0
  v7 = vop.swizzle.v2f64 (v6) lanes [1, 0]
  store v3, v1 align 0
  store v4, v1+16 align 0
  store v5, v1+32 align 0
  store v7, v1+48 align 0
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(src, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the x86-64 object",
    );
    // PSHUFD: 66 [REX] 0F 70 /r ib.
    let mut seen: u32 = 0;
    for x in 0..obj.len() - 4 {
        if obj[x] == 0x0F && obj[x + 1] == 0x70 && (obj[x - 1] == 0x66 || obj[x - 2] == 0x66) {
            let ib = obj[x + 3];
            seen |= (ib == 0x4E) as u32 | (ib == 0xB1) as u32 << 1 | (ib == 0x1B) as u32 << 2;
        }
    }
    assert_eq(seen, 7);
    let mut arm = Vector::<u8>::new();
    assert(
        object_of(src, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut arm),
        "the arm64 object",
    );
    // EXT #8 (16 bytes) and REV64 of 4-byte lanes (16 bytes).
    assert(
        elf_text_count(&arm, 0xFFE0FC00, 0x6E004000) >= 2 && elf_text_count(&arm, 0xFFFFFC00, 0x4EA00800) >= 2,
        "EXT and REV64",
    );
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <string.h>\nvoid sw(const void *, void *);\nint main(void) {\n  float a[4] = {1, 2, 3, 4}, o[16];\n  double d[2];\n  sw(a, o);\n  float w[12] = {3, 4, 1, 2, 2, 1, 4, 3, 4, 3, 2, 1};\n  if (memcmp(o, w, sizeof w) != 0) return 1;\n  double e[2];\n  memcpy(e, a, 16);\n  memcpy(d, o + 12, 16);\n  return d[0] == e[1] && d[1] == e[0] ? 0 : 2;\n}\n";
    assert_eq(run_native(src, drv), 0);
}

// x86-64: an intrinsic whose instructions write vector registers alone (`floorf`'s ROUNDSS with SSE4.1) is
// no call for the register allocation: the loop around it keeps its pointers and count in scratch
// registers, so the body saves none and sets no frame up (its first instruction no push). It runs.
@test
fn vector_intrinsics_in_a_loop_are_no_calls() {
    let src = M"(lir ptr 8
sym @floorf fn global
sym @fl fn global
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
)";
    let mut win = Vector::<u8>::new();
    assert(
        object_of(src, tgt::axis_index("windows", false), tgt::axis_index("x86_64", true), SSE41 | OMIT_FP, &mut win),
        "the Microsoft x64 object",
    );
    let at = (coff_section(&win, ".text") as u32) as usize;
    let first = win[at];
    assert(first != 0x53 && first != 0x55 && first != 0x56 && first != 0x57 && first != 0x41, "no register saved");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <math.h>\nvoid fl(float *, const float *, long long);\nint main(void) {\n  float a[9], d[9];\n  for (int k = 0; k < 9; k++) a[k] = (float)k * 0.75f - 3.1f;\n  fl(d, a, 9);\n  for (int k = 0; k < 9; k++) if (d[k] != floorf(a[k])) return k + 1;\n  return 0;\n}\n";
    assert_eq(run_native(src, drv), 0);
    assert_eq(run_sse41(src, drv), 0);
}

// x86-64: a parameter live across intrinsics that write vector registers alone (`fabs`), in a body that
// calls nothing else: it takes no home in a register the intrinsics write (Microsoft x64's xmm0, where it
// arrives). Each object builds, and it runs.
@test
fn a_value_across_vector_intrinsics_keeps_a_home_they_do_not_write() {
    let src = M"(lir ptr 8
sym @fabs fn global
sym @past fn global
fn @past
  sig (f64) -> i8
b0(v0: f64):
  v1 = fconst.f64 0x0
  v2 = fconst.f64 0x3690000000000000
  v3 = call.f64 @fabs(v0) : (f64) -> f64
  v4 = fconst.f64 0x47effffff0000000
  v5 = fcmp.oge v3, v4
  br v5, b4, b1
b1:
  v6 = fcmp.une v0, v1
  br v6, b2, b3(v6)
b2:
  v7 = call.f64 @fabs(v0) : (f64) -> f64
  v8 = fcmp.ole v7, v2
  ret v8
b3(v9: i8):
  ret v9
b4:
  ret v5
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(src, tgt::axis_index("windows", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the Microsoft x64 object",
    );
    assert(
        object_of(src, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the System V object",
    );
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int8_t past(double);
int main(void) {
  return past(1.0) == 0 && past(-1e39) == 1 && past(1e-46) == 1 && past(0.0) == 0 && past(3e38) == 0 ? 0 : 1;
}
)";
    assert_eq(run_native(src, drv), 0);
}

// Long-lived homes must leave room for operands and a distinct result, including multi-instruction
// vector operations. The first sixteen values have more uses, so the arithmetic operands spill.
@test
fn xmm_homes_leave_room_for_instruction_temporaries() {
    let types: []str = ["f32", "f64", "v4i32"];
    let mut lir = String::from_str("lir ptr 8\n");
    let mut drv = String::from_str("#include <stdint.h>\n");
    let mut main = String::from_str("int main(void) {\n");
    for ty in 0..types.len() {
        for op in 0..3 {
            if ty == 2 && op != 0 {
                continue;
            }
            lir.format_into(
                "sym @f{}{} fn global\nfn @f{}{}\n  sig (ptr, ptr) -> void\nb0(v0: ptr, v1: ptr):\n",
                ty,
                op,
                ty,
                op,
            );
            for k in 0..20 {
                lir.format_into("  v{} = load.{} v0+{} align 0\n", 2 + k, types[ty], k * 16);
            }
            lir.push_str("  jmp b1\nb1:\n");
            if ty == 2 {
                lir.push_str("  v22 = mulhs.v4i32 v18, v19\n  store v22, v1+320 align 0\n");
            } else if op == 0 {
                lir.format_into("  v22 = fadd.{} v18, v19\n  store v22, v1+320 align 0\n", types[ty]);
            } else if op == 1 {
                lir.format_into("  v22 = fma.{} v18, v19, v20\n  store v22, v1+320 align 0\n", types[ty]);
            } else {
                lir.format_into(
                    "  v22 = fcmp.olt v18, v19\n  v23 = select.{} v22, v20, v21\n  store v23, v1+320 align 0\n",
                    types[ty],
                );
            }
            lir.push_str("  jmp b2\nb2:\n");
            for k in 0..20 {
                for _ in 0..(if k < 16 {
                    3
                } else {
                    1
                }) {
                    lir.format_into("  store v{}, v1+{} align 0\n", k + 2, k * 16);
                }
            }
            lir.push_str("  ret\n");
            // FMA emission is checked on both x64 ABIs without requiring FMA3 on the test host.
            if op == 1 {
                continue;
            }
            let ct = if ty == 0 {
                "float"
            } else if ty == 1 {
                "double"
            } else {
                "int32_t"
            };
            let stride = if ty == 1 {
                2
            } else {
                4
            };
            drv.format_into("void f{}{}({} *, {} *);\n", ty, op, ct, ct);
            main.format_into(
                "  {{ {} a[84], b[84] = {{0}}; for (int i = 0; i < 84; ++i) a[i] = i + 1; f{}{}(a, b);\n",
                ct,
                ty,
                op,
            );
            main.format_into("    for (int i = 0; i < 20; ++i) if (b[i*{}] != a[i*{}]) return 1;\n", stride, stride);
            if ty == 2 {
                main.push_str("    for (int i = 80; i < 84; ++i) if (b[i] != 0) return 2;\n");
            } else if op == 0 {
                main.format_into("    if (b[20*{}] != a[16*{}] + a[17*{}]) return 3;\n", stride, stride, stride);
            } else {
                main.format_into("    if (b[20*{}] != a[18*{}]) return 4;\n", stride, stride);
            }
            main.push_str("  }\n");
        }
    }
    main.push_str("  return 0;\n}\n");
    drv.push_str(&main);
    for os in ["windows", "linux"] {
        let mut obj = Vector::<u8>::new();
        assert(
            object_of(&lir, tgt::axis_index(os, false), tgt::axis_index("x86_64", true), 0, &mut obj),
            "xmm pressure object",
        );
    }
    if cli::has_cc() {
        assert_eq(run_native(&lir, &drv), 0);
    }
}

// x86-64 with SSE4.1: the `or` of 16-byte differences tested against 0 is `ptest` of the register (no copy
// of it to memory), and a vector constant that one lane operation reads is its memory operand (`pxor x,
// [rip + k]`, the constant aligned in read-only data).
@test
fn a_vector_difference_tests_with_ptest_and_reads_its_constant() {
    let lir = M"(lir ptr 8
sym @diff fn global
fn @diff
  sig (ptr) -> i8
b0(v0: ptr):
  v1 = load.v16i8 v0 align 0
  v2 = load.v16i8 v0+16 align 0
  v3 = wconst.v16i8 0x6f6c6c6568, 0x6c6c6568
  v4 = xor.v16i8 v1, v3
  v5 = xor.v16i8 v2, v1
  v6 = or.v16i8 v4, v5
  v7 = vop.reduce_or.i8 (v6)
  v8 = iconst.i8 0
  v9 = icmp.ne v7, v8
  ret v9
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), SSE41, &mut obj),
        "the object",
    );
    let (at, n) = elf_text(&obj);
    let t = obj[at..at + n];
    let mut ptest = false;
    let mut stored = false;
    let mut pxor_rip = false;
    for k in 0..t.len() - 4 {
        // 66 [REX] 0F 38 17: `ptest`; 66 [REX] 0F 7F or F3 [REX] 0F 7F: a vector store; 66 [REX] 0F EF with
        // ModRM mod 00, r/m 101: `pxor` of a RIP-relative operand.
        let o = if (t[k + 1] & 0xF0) == 0x40 {
            k + 2
        } else {
            k + 1
        };
        if o + 3 < t.len() && t[o] == 0x0F {
            ptest = ptest || t[k] == 0x66 && t[o + 1] == 0x38 && t[o + 2] == 0x17;
            stored = stored || (t[k] == 0x66 || t[k] == 0xF3) && t[o + 1] == 0x7F;
            pxor_rip = pxor_rip || t[k] == 0x66 && t[o + 1] == 0xEF && (t[o + 2] & 0xC7) == 0x05;
        }
    }
    assert(ptest && !stored && pxor_rip, "ptest, no store, pxor of a constant");
}

// More 16-byte vectors live at once than v registers (34 loads, each read by a bitcast after all of them):
// a spilled one reloads into a v register for its bitcast (`Gen::reg`), not into a general register.
@test
fn a_spilled_vector_reloads_into_a_vector_register() {
    let lir = "lir ptr 8\nsym @spilled fn global\nfn @spilled\n  sig (ptr, ptr) -> void\nb0(v0: ptr, v1: ptr):\n  v2 = load.v4i32 v0+0 align 2\n  v3 = load.v4i32 v0+16 align 2\n  v4 = load.v4i32 v0+32 align 2\n  v5 = load.v4i32 v0+48 align 2\n  v6 = load.v4i32 v0+64 align 2\n  v7 = load.v4i32 v0+80 align 2\n  v8 = load.v4i32 v0+96 align 2\n  v9 = load.v4i32 v0+112 align 2\n  v10 = load.v4i32 v0+128 align 2\n  v11 = load.v4i32 v0+144 align 2\n  v12 = load.v4i32 v0+160 align 2\n  v13 = load.v4i32 v0+176 align 2\n  v14 = load.v4i32 v0+192 align 2\n  v15 = load.v4i32 v0+208 align 2\n  v16 = load.v4i32 v0+224 align 2\n  v17 = load.v4i32 v0+240 align 2\n  v18 = load.v4i32 v0+256 align 2\n  v19 = load.v4i32 v0+272 align 2\n  v20 = load.v4i32 v0+288 align 2\n  v21 = load.v4i32 v0+304 align 2\n  v22 = load.v4i32 v0+320 align 2\n  v23 = load.v4i32 v0+336 align 2\n  v24 = load.v4i32 v0+352 align 2\n  v25 = load.v4i32 v0+368 align 2\n  v26 = load.v4i32 v0+384 align 2\n  v27 = load.v4i32 v0+400 align 2\n  v28 = load.v4i32 v0+416 align 2\n  v29 = load.v4i32 v0+432 align 2\n  v30 = load.v4i32 v0+448 align 2\n  v31 = load.v4i32 v0+464 align 2\n  v32 = load.v4i32 v0+480 align 2\n  v33 = load.v4i32 v0+496 align 2\n  v34 = load.v4i32 v0+512 align 2\n  v35 = load.v4i32 v0+528 align 2\n  v36 = bitcast.v8i16 v2\n  v37 = bitcast.v8i16 v3\n  v38 = bitcast.v8i16 v4\n  v39 = bitcast.v8i16 v5\n  v40 = bitcast.v8i16 v6\n  v41 = bitcast.v8i16 v7\n  v42 = bitcast.v8i16 v8\n  v43 = bitcast.v8i16 v9\n  v44 = bitcast.v8i16 v10\n  v45 = bitcast.v8i16 v11\n  v46 = bitcast.v8i16 v12\n  v47 = bitcast.v8i16 v13\n  v48 = bitcast.v8i16 v14\n  v49 = bitcast.v8i16 v15\n  v50 = bitcast.v8i16 v16\n  v51 = bitcast.v8i16 v17\n  v52 = bitcast.v8i16 v18\n  v53 = bitcast.v8i16 v19\n  v54 = bitcast.v8i16 v20\n  v55 = bitcast.v8i16 v21\n  v56 = bitcast.v8i16 v22\n  v57 = bitcast.v8i16 v23\n  v58 = bitcast.v8i16 v24\n  v59 = bitcast.v8i16 v25\n  v60 = bitcast.v8i16 v26\n  v61 = bitcast.v8i16 v27\n  v62 = bitcast.v8i16 v28\n  v63 = bitcast.v8i16 v29\n  v64 = bitcast.v8i16 v30\n  v65 = bitcast.v8i16 v31\n  v66 = bitcast.v8i16 v32\n  v67 = bitcast.v8i16 v33\n  v68 = bitcast.v8i16 v34\n  v69 = bitcast.v8i16 v35\n  v70 = add.v8i16 v36, v37\n  v71 = add.v8i16 v70, v38\n  v72 = add.v8i16 v71, v39\n  v73 = add.v8i16 v72, v40\n  v74 = add.v8i16 v73, v41\n  v75 = add.v8i16 v74, v42\n  v76 = add.v8i16 v75, v43\n  v77 = add.v8i16 v76, v44\n  v78 = add.v8i16 v77, v45\n  v79 = add.v8i16 v78, v46\n  v80 = add.v8i16 v79, v47\n  v81 = add.v8i16 v80, v48\n  v82 = add.v8i16 v81, v49\n  v83 = add.v8i16 v82, v50\n  v84 = add.v8i16 v83, v51\n  v85 = add.v8i16 v84, v52\n  v86 = add.v8i16 v85, v53\n  v87 = add.v8i16 v86, v54\n  v88 = add.v8i16 v87, v55\n  v89 = add.v8i16 v88, v56\n  v90 = add.v8i16 v89, v57\n  v91 = add.v8i16 v90, v58\n  v92 = add.v8i16 v91, v59\n  v93 = add.v8i16 v92, v60\n  v94 = add.v8i16 v93, v61\n  v95 = add.v8i16 v94, v62\n  v96 = add.v8i16 v95, v63\n  v97 = add.v8i16 v96, v64\n  v98 = add.v8i16 v97, v65\n  v99 = add.v8i16 v98, v66\n  v100 = add.v8i16 v99, v67\n  v101 = add.v8i16 v100, v68\n  v102 = add.v8i16 v101, v69\n  store v102, v1 align 1\n  ret\n";
    let drv = "#include <stdint.h>\nvoid spilled(const int32_t *, int16_t *);\nint main(void) {\n  int32_t a[136];\n  int16_t got[8], want[8] = {0};\n  for (int k = 0; k < 136; k++) a[k] = k * 2654435761u;\n  for (int k = 0; k < 34; k++) for (int j = 0; j < 8; j++) want[j] = (int16_t)(want[j] + ((const int16_t *)&a[4 * k])[j]);\n  spilled(a, got);\n  for (int j = 0; j < 8; j++) if (got[j] != want[j]) return 1 + j;\n  return 0;\n}\n";
    // The other generators compile it too (the object alone).
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the x86-64 object",
    );
    obj.clear();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the arm64 object",
    );
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_native(lir, drv), 0);
}

// x86-64 with AVX: a bit cast of a 32-byte vector whose operand stays live copies all 32 bytes
// (`vmovaps ymm`, VEX.256 0F 28), not the low 16 of the legacy `movaps` (0F 28, a register ModRM), which
// left the upper lanes of `x | y` stale in `x == y ? x | y : y` (std's `f32::minimum`).
@test
fn a_bit_cast_of_a_32_byte_vector_copies_every_lane() {
    let lir = M"(lir ptr 8
sym @eqor fn global
fn @eqor
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v8f32 v0 align 2
  v3 = load.v8f32 v1 align 2
  v4 = bitcast.v8i32 v2
  v5 = bitcast.v8i32 v3
  v6 = or.v8i32 v4, v5
  v7 = bitcast.v8f32 v6
  v8 = vcmp.oeq.v8i32 v2, v3
  v9 = vsel.v8f32 v8, v7, v3
  store v9, v0 align 2
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), WIDE, &mut obj),
        "the object",
    );
    let mut legacy = false;
    for at in 0..obj.len() - 3 {
        legacy = legacy || obj[at] == 0x0F && obj[at + 1] == 0x28 && obj[at + 2] >= 0xC0;
    }
    assert(!legacy, "no 16-byte register copy");
}

// The lanes of two vectors in a row from a lane of the first (`lv::lane_slide`, a recurrence's vectors): in
// registers, arm64's EXT (of 16 and of 8 bytes, no lane load or store), x86-64's PSLLDQ, PSRLDQ and POR
// (PALIGNR with SSE4.1); each lane as the driver computes it.
@test
fn vectors_in_a_row_from_a_lane_slide_in_registers() {
    let lir = M"(lir ptr 8
sym @slide fn global
fn @slide
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v4i32 v1 align 2
  v4 = load.v4i32 v2 align 2
  v5 = vop.shuffle.v4i32 (v3, v4) lanes [3, 4, 5, 6]
  store v5, v0 align 2
  v6 = load.v8i16 v1 align 1
  v7 = load.v8i16 v2 align 1
  v8 = vop.shuffle.v8i16 (v6, v7) lanes [1, 2, 3, 4, 5, 6, 7, 8]
  store v8, v0+16 align 1
  v9 = load.v2i32 v1 align 2
  v10 = load.v2i32 v2 align 2
  v11 = vop.shuffle.v2i32 (v9, v10) lanes [1, 2]
  store v11, v0+32 align 2
  ret
)";
    let drv = "#include <stdint.h>\n#include <string.h>\nvoid slide(uint8_t *, const uint8_t *, const uint8_t *);\nint main(void) {\n  uint8_t a[16], b[16], out[40], want[40];\n  for (int k = 0; k < 16; k++) { a[k] = (uint8_t)(k + 1); b[k] = (uint8_t)(101 + k); }\n  uint8_t ab[32];\n  memcpy(ab, a, 16); memcpy(ab + 16, b, 16);\n  memcpy(want, ab + 12, 16);\n  memcpy(want + 16, ab + 2, 16);\n  uint8_t c[16];\n  memcpy(c, a, 8); memcpy(c + 8, b, 8);\n  memcpy(want + 32, c + 4, 8);\n  slide(out, a, b);\n  for (int k = 0; k < 40; k++) if (out[k] != want[k]) return 1 + k;\n  return 0;\n}\n";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the arm64 object",
    );
    // EXT Vd.16B, Vn.16B, Vm.16B, #12 and Vd.8B, .., #4.
    assert(holds_word(&obj, 0xFFE0FC00, 0x6E006000) && holds_word(&obj, 0xFFE0FC00, 0x2E002000), "EXT");
    obj.clear();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the x86-64 object",
    );
    // The byte shifts (0F 73) and POR (0F EB).
    let shift: [u8; 2] = [0x0F, 0x73];
    let por: [u8; 2] = [0x0F, 0xEB];
    assert(holds(&obj, shift[0..2]) && holds(&obj, por[0..2]), "PSRLDQ, PSLLDQ, POR");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_native(lir, drv), 0);
}

// Shuffles of three vectors by constant lanes (`lir::loops`' groups of every third element) and of two
// beyond a slide or a reversal: in registers, arm64's TBL and TBX of index tables, x86-64's PSHUFB and POR,
// wasm32's two `i8x16.shuffle`; each lane as the driver computes it.
@test
fn shuffles_of_three_vectors_in_registers() {
    let lir = M"(lir ptr 8
sym @perm fn global
fn @perm
  sig (ptr, ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr, v3: ptr):
  v4 = load.v16i8 v1 align 0
  v5 = load.v16i8 v2 align 0
  v6 = load.v16i8 v3 align 0
  v7 = vop.shuffle.v16i8 (v4, v5, v6) lanes [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 39, 42, 45]
  store v7, v0 align 0
  v8 = vop.shuffle.v16i8 (v4, v5, v6) lanes [21, 37, 6, 22, 38, 7, 23, 39, 8, 24, 40, 9, 25, 41, 10, 26]
  store v8, v0+16 align 0
  v9 = load.v4i32 v1 align 0
  v10 = load.v4i32 v2 align 0
  v11 = load.v4i32 v3 align 0
  v12 = vop.shuffle.v4i32 (v9, v10, v11) lanes [1, 4, 7, 10]
  store v12, v0+32 align 0
  v13 = load.v8i8 v1 align 0
  v14 = load.v8i8 v2 align 0
  v15 = load.v8i8 v3 align 0
  v16 = vop.shuffle.v8i8 (v13, v14, v15) lanes [2, 5, 8, 11, 14, 17, 20, 23]
  store v16, v0+48 align 0
  v17 = load.v8i16 v1 align 0
  v18 = load.v8i16 v2 align 0
  v19 = vop.shuffle.v8i16 (v17, v18) lanes [0, 8, 1, 9, 2, 10, 3, 11]
  store v19, v0+56 align 0
  ret
)";
    let drv = M"(#include <stdint.h>
void perm(uint8_t *, const uint8_t *, const uint8_t *, const uint8_t *);
/* Lane k of `want + at` is lane idx[k] of the vectors of `nb` bytes at a, b and c in a row. */
static void model(uint8_t *want, int at, const uint8_t *const v[3], int nb, int eb, const int *idx, int cnt) {
  int n = nb / eb;
  for (int k = 0; k < cnt; k++) for (int y = 0; y < eb; y++) want[at + k * eb + y] = v[idx[k] / n][idx[k] % n * eb + y];
}
int main(void) {
  uint8_t a[16], b[16], c[16], out[72], want[72];
  for (int k = 0; k < 16; k++) { a[k] = (uint8_t)(k + 1); b[k] = (uint8_t)(101 + k); c[k] = (uint8_t)(201 + k); }
  const uint8_t *const v[3] = {a, b, c};
  static const int e3[16] = {0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 39, 42, 45};
  static const int z1[16] = {21, 37, 6, 22, 38, 7, 23, 39, 8, 24, 40, 9, 25, 41, 10, 26};
  static const int w4[4] = {1, 4, 7, 10};
  static const int b8[8] = {2, 5, 8, 11, 14, 17, 20, 23};
  static const int t2[8] = {0, 8, 1, 9, 2, 10, 3, 11};
  model(want, 0, v, 16, 1, e3, 16);
  model(want, 16, v, 16, 1, z1, 16);
  model(want, 32, v, 16, 4, w4, 4);
  model(want, 48, v, 8, 1, b8, 8);
  model(want, 56, v, 16, 2, t2, 8);
  perm(out, a, b, c);
  for (int k = 0; k < 72; k++) if (out[k] != want[k]) return 1 + k;
  return 0;
}
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the arm64 object",
    );
    // TBL Vd.16B, {Vn.16B}, Vm.16B and TBX of 16 and of 8 bytes.
    assert(holds_word(&obj, 0xFFE0FC00, 0x4E000000) && holds_word(&obj, 0xFFE0FC00, 0x4E001000), "TBL, TBX");
    assert(holds_word(&obj, 0xFFE0FC00, 0x0E001000), "TBX of 8 bytes");
    obj.clear();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the x86-64 object",
    );
    // PSHUFB (66 0F 38 00) and POR (0F EB).
    let pshufb: [u8; 3] = [0x0F, 0x38, 0x00];
    let por: [u8; 2] = [0x0F, 0xEB];
    assert(holds(&obj, pshufb[0..3]) && holds(&obj, por[0..2]), "PSHUFB, POR");
    obj.clear();
    let w = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&w, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    // `i8x16.shuffle` (FD 0D), no lane loads: `i8x16.extract_lane_u` (FD 16) absent.
    let shuf: [u8; 2] = [0xFD, 0x0D];
    let ext: [u8; 2] = [0xFD, 0x16];
    assert(holds(&obj, shuf[0..2]) && !holds(&obj, ext[0..2]), "i8x16.shuffle");
    assert_eq(run_wasm(lir, drv), 0);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_native(lir, drv), 0);
}

// The lanes of two 32-byte vectors in a row (`lv::lane_slide`) stay in ymm registers under AVX2: VPERM2I128
// puts the first's high half below the second's low half, VPALIGNR takes each half's bytes from those and
// the first's (from byte 6 or 16) or the second's (from byte 28).
@test
fn vectors_in_a_row_from_a_32_byte_lane_slide_in_registers() {
    let lir = M"(lir ptr 8
sym @slide fn global
fn @slide
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v8i32 v1 align 2
  v4 = load.v8i32 v2 align 2
  v5 = vop.shuffle.v8i32 (v3, v4) lanes [7, 8, 9, 10, 11, 12, 13, 14]
  store v5, v0 align 2
  v6 = vop.shuffle.v8i32 (v3, v4) lanes [4, 5, 6, 7, 8, 9, 10, 11]
  store v6, v0+32 align 2
  v7 = load.v16i16 v1 align 1
  v8 = load.v16i16 v2 align 1
  v9 = vop.shuffle.v16i16 (v7, v8) lanes [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
  store v9, v0+64 align 1
  ret
)";
    let drv = "#include <stdint.h>\n#include <string.h>\nvoid slide(uint8_t *, const uint8_t *, const uint8_t *);\nint main(void) {\n  uint8_t a[32], b[32], ab[64], out[96], want[96];\n  for (int k = 0; k < 32; k++) { a[k] = (uint8_t)(k + 1); b[k] = (uint8_t)(101 + k); }\n  memcpy(ab, a, 32); memcpy(ab + 32, b, 32);\n  memcpy(want, ab + 28, 32);\n  memcpy(want + 32, ab + 16, 32);\n  memcpy(want + 64, ab + 6, 32);\n  slide(out, a, b);\n  for (int k = 0; k < 96; k++) if (out[k] != want[k]) return 1 + k;\n  return 0;\n}\n";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), WIDE, &mut obj),
        "the x86-64 object",
    );
    assert(holds_vex3(&obj, 0x46, 0x21), "VPERM2I128");
    assert(holds_vex3(&obj, 0x0F, 12) && holds_vex3(&obj, 0x0F, 16) && holds_vex3(&obj, 0x0F, 6), "VPALIGNR");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_wide(lir, drv), 0);
}

// A legacy SSE instruction that reads xmm0 as a fixed operand (`blendvps`, `sha256rnds2`) in a template
// whose first argument, a loop's accumulator, dies at the call while its result lives on: the template's
// xmm0 keeps its name (`intrin::vfixed`), the accumulator moves into it.
@test
fn a_fixed_xmm0_operand_keeps_its_register() {
    let lir = M"(lir ptr 8
sym @_mm_blendv_ps fn global
sym @_mm_sha256rnds2_epu32 fn global
sym @pick fn global
sym @rounds fn global
fn @pick
  sig (ptr, i64, ptr) -> void
b0(v0: ptr, v1: i64, v2: ptr):
  v3 = iconst.i64 0
  v4 = iconst.i64 4
  v5 = load.v4f32 v2 align 0
  v6 = load.v4f32 v2+16 align 0
  jmp b1(v3, v5)
b1(v7: i64, v8: v4f32):
  v9 = ptradd v0, v7 * 4
  v10 = load.v4f32 v9 align 0
  v11 = call.v4f32 @_mm_blendv_ps(v8, v10, v6) : (v4f32, v4f32, v4f32) -> v4f32
  v12 = add.i64 v7, v4
  v13 = icmp.ult v12, v1
  br v13, b1(v12, v11), b2(v11)
b2(v14: v4f32):
  store v14, v2 align 0
  ret
fn @rounds
  sig (ptr, i64, ptr) -> void
b0(v0: ptr, v1: i64, v2: ptr):
  v3 = iconst.i64 0
  v4 = iconst.i64 2
  v5 = load.v2i64 v2 align 0
  v6 = load.v2i64 v2+16 align 0
  jmp b1(v3, v5)
b1(v7: i64, v8: v2i64):
  v9 = ptradd v0, v7 * 8
  v10 = load.v2i64 v9 align 0
  v11 = call.v2i64 @_mm_sha256rnds2_epu32(v8, v10, v6) : (v2i64, v2i64, v2i64) -> v2i64
  v12 = add.i64 v7, v4
  v13 = icmp.ult v12, v1
  br v13, b1(v12, v11), b2(v11)
b2(v14: v2i64):
  store v14, v2 align 0
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), SSE41, &mut obj),
        "the object",
    );
    if !cli::has_cc() || tgt::host_isa() != tgt::axis_index("x86_64", true) {
        return; // the driver runs `pick` on x86-64
    }
    let drv = M"(#include <string.h>
void pick(const float *, long, float *);
void rounds(const void *, long, void *);
int main(void) {
  float x[16], acc[8], want[4];
  for (int k = 0; k < 16; k++) x[k] = (float)(k * 3 - 20);
  for (int k = 0; k < 4; k++) { acc[k] = want[k] = 100.0f + k; acc[4 + k] = (k & 1) ? -1.0f : 1.0f; }
  pick(x, 16, acc);
  for (int k = 0; k < 16; k++) if (k % 4 & 1) want[k % 4] = x[k];
  return memcmp(acc, want, 16) != 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// An x86-64 interleave or deinterleave of SSE2 writes over its first operand's register when that operand
// dies there: of the two interleaves of `x` and `y` only the first copies `x` (one `movaps`; before: one
// per interleave and one per deinterleave). The C driver checks the lanes on x86-64, and those of an AVX2
// deinterleave of one vector with itself, whose shifts read the second operand before the result takes
// the first's register.
// Masked loads and stores through a pointer whose mask is a lane comparison's bits, or a lane mask's, run
// through SVE predicates (`lv::FOLD_PRED`): PTRUE, the comparison (CMPHI, FCMGT) or CMPNE of the lane mask,
// then LD1 or ST1. Each vector ends past its last active lane in a page the driver protects, which an access
// of the whole vector would fault on; the inactive lanes of a load are 0 (`head4`, `head16`) or the
// fallback's (`keep8`, by BIF), a store leaves the memory under them (`put2`, `putpos`). A select of the
// lanes the predicate holds is SEL by it (`minlow`: the comparison's lane mask, which no NEON comparison
// makes then; `pick8`: the lane mask).
@test
fn masked_accesses_run_through_sve_predicates() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @head4 fn global
sym @keep8 fn global
sym @head16 fn global
sym @put2 fn global
sym @putpos fn global
sym @minlow fn global
sym @pick8 fn global
fn @head4
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = trunc.i32 v2
  v4 = splat.v4i32 v3
  v5 = wconst.v4i32 0x100000000, 0x300000002
  v6 = vcmp.ult.v4i32 v5, v4
  v7 = wconst.v4i32 0x200000001, 0x800000004
  v8 = and.v4i32 v6, v7
  v9 = vop.reduce_add.i32 (v8)
  v10 = trunc.i8 v9
  v11 = wconst.v4i32 0x0, 0x0
  v12 = vop.load_masked_ptr.v4i32 (v0, v10, v11)
  v13 = add.v4i32 v12, v12
  store v13, v1 align 4
  ret
fn @keep8
  sig (ptr, ptr, i8) -> void
b0(v0: ptr, v1: ptr, v2: i8):
  v3 = splat.v8i8 v2
  v4 = wconst.v8i8 0x0706050403020100
  v5 = vcmp.ult.v8i8 v4, v3
  v6 = wconst.v8i8 0x8040201008040201
  v7 = and.v8i8 v5, v6
  v8 = vop.reduce_add.i8 (v7)
  v9 = vop.load_masked_ptr.v8i8 (v0, v8, v3)
  store v9, v1 align 3
  ret
fn @head16
  sig (ptr, ptr, i8) -> void
b0(v0: ptr, v1: ptr, v2: i8):
  v3 = splat.v16i8 v2
  v4 = wconst.v16i8 0x0706050403020100, 0x0f0e0d0c0b0a0908
  v5 = vop.lt.i16 (v4, v3)
  v6 = wconst.v16i8 0x0, 0x0
  v7 = vop.load_masked_ptr.v16i8 (v0, v5, v6)
  store v7, v1 align 4
  ret
fn @put2
  sig (ptr, i64, i64) -> void
b0(v0: ptr, v1: i64, v2: i64):
  v3 = splat.v2i64 v1
  v4 = wconst.v2i64 0x0, 0x1
  v5 = vcmp.ult.v2i64 v4, v3
  v6 = wconst.v2i64 0x1, 0x2
  v7 = and.v2i64 v5, v6
  v8 = vop.reduce_add.i64 (v7)
  v9 = trunc.i8 v8
  v10 = splat.v2i64 v2
  vop.store_masked_ptr (v0, v9, v10)
  ret
fn @putpos
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v4f32 v1 align 4
  v3 = wconst.v4f32 0x0, 0x0
  v4 = vop.gt.i8 (v2, v3)
  vop.store_masked_ptr (v0, v4, v2)
  ret
fn @minlow
  sig (ptr, ptr, i16) -> void
b0(v0: ptr, v1: ptr, v2: i16):
  v3 = splat.v8i16 v2
  v4 = wconst.v8i16 0x3000200010000, 0x7000600050004
  v5 = vop.lt.i8 (v4, v3)
  v6 = wconst.v8i16 0x0, 0x0
  v7 = vop.load_masked_ptr.v8i16 (v0, v5, v6)
  v8 = load.v8i16 v1 align 4
  v9 = vop.min.v8i16 (v7, v8)
  v10 = vcmp.ult.v8i16 v4, v3
  v11 = vsel.v8i16 v10, v9, v8
  store v11, v1 align 4
  ret
fn @pick8
  sig (ptr, ptr, i8) -> void
b0(v0: ptr, v1: ptr, v2: i8):
  v3 = splat.v8i8 v2
  v4 = wconst.v8i8 0x0706050403020100
  v5 = vcmp.ult.v8i8 v4, v3
  v6 = wconst.v8i8 0x8040201008040201
  v7 = and.v8i8 v5, v6
  v8 = vop.reduce_add.i8 (v7)
  v9 = wconst.v8i8 0x0
  v10 = vop.load_masked_ptr.v8i8 (v0, v8, v9)
  v11 = add.v8i8 v10, v10
  v12 = vsel.v8i8 v5, v11, v3
  store v12, v1 align 3
  ret
)";
    let drv = "#include <stdint.h>\n#include <string.h>\n#ifdef _WIN32\n#include <windows.h>\n#else\n#include <sys/mman.h>\n#include <unistd.h>\n#endif\nvoid head4(const int32_t *, int32_t *, int64_t);\nvoid keep8(const uint8_t *, uint8_t *, uint8_t);\nvoid head16(const uint8_t *, uint8_t *, uint8_t);\nvoid put2(int64_t *, int64_t, int64_t);\nvoid putpos(float *, const float *);\nvoid minlow(const uint16_t *, uint16_t *, uint16_t);\nvoid pick8(const uint8_t *, uint8_t *, uint8_t);\nint main(void) {\n#ifdef _WIN32\n  SYSTEM_INFO si;\n  GetSystemInfo(&si);\n  long pg = (long)si.dwPageSize;\n  DWORD was;\n  uint8_t *m = VirtualAlloc(0, 2 * pg, MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE);\n  if (m == 0 || !VirtualProtect(m + pg, pg, PAGE_NOACCESS, &was)) return 1;\n#else\n  long pg = sysconf(_SC_PAGESIZE);\n  uint8_t *m = mmap(0, 2 * pg, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);\n  if (m == MAP_FAILED || mprotect(m + pg, pg, PROT_NONE) != 0) return 1;\n#endif\n  uint8_t *end = m + pg;\n  for (int r = 0; r < 4; r++) {\n    int32_t *a = (int32_t *)end - r, out[4];\n    for (int k = 0; k < r; k++) a[k] = 10 * k + 1;\n    head4(a, out, r);\n    for (int k = 0; k < 4; k++) if (out[k] != (k < r ? 2 * (10 * k + 1) : 0)) return 2;\n  }\n  for (int r = 0; r < 8; r++) {\n    uint8_t *a = end - r, out[8];\n    for (int k = 0; k < r; k++) a[k] = (uint8_t)(100 + k);\n    keep8(a, out, (uint8_t)r);\n    for (int k = 0; k < 8; k++) if (out[k] != (k < r ? 100 + k : r)) return 3;\n  }\n  for (int r = 0; r < 16; r++) {\n    uint8_t *a = end - r, out[16];\n    for (int k = 0; k < r; k++) a[k] = (uint8_t)(50 + k);\n    head16(a, out, (uint8_t)r);\n    for (int k = 0; k < 16; k++) if (out[k] != (k < r ? 50 + k : 0)) return 4;\n  }\n  for (int r = 0; r < 3; r++) {\n    int64_t *a = (int64_t *)end - 2;\n    a[0] = a[1] = -1;\n    put2((int64_t *)end - r, r, 77);\n    for (int k = 0; k < 2; k++) if (a[k] != (k >= 2 - r ? 77 : -1)) return 5;\n  }\n  float src[4] = {1.5f, 2.5f, -1.0f, 0.0f};\n  float *d = (float *)end - 2;\n  d[0] = d[1] = -9.0f;\n  putpos(d, src);\n  if (d[0] != 1.5f || d[1] != 2.5f) return 6;\n  for (int r = 0; r < 8; r++) {\n    uint16_t *a = (uint16_t *)end - r, acc[8];\n    for (int k = 0; k < 8; k++) acc[k] = (uint16_t)(30 + k);\n    for (int k = 0; k < r; k++) a[k] = (uint16_t)(k % 2 ? 5 : 90);\n    minlow(a, acc, (uint16_t)r);\n    for (int k = 0; k < 8; k++) if (acc[k] != (k < r && k % 2 ? 5 : 30 + k)) return 7;\n  }\n  for (int r = 0; r < 8; r++) {\n    uint8_t *a = end - r, out[8];\n    for (int k = 0; k < r; k++) a[k] = (uint8_t)(20 + k);\n    pick8(a, out, (uint8_t)r);\n    for (int k = 0; k < 8; k++) if (out[k] != (k < r ? 2 * (20 + k) : r)) return 8;\n  }\n  return 0;\n}\n";
    // SEL z.T, p0, z.T, z.T, once in each of `minlow` and `pick8`; no CMHI v.8H.
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), VPRED, &mut obj),
        "the object",
    );
    let mut sels: u32 = 0;
    let mut cmhi: u32 = 0;
    for k in 0..obj.len() / 4 {
        let w = le_at(&obj, 4 * k, 4) as u32;
        sels += ((w & 0xFF20FC00) == 0x0520C000) as u32;
        cmhi += ((w & 0xFFE0FC00) == 0x6E603400) as u32;
    }
    assert_eq(sels, 2);
    assert_eq(cmhi, 0);
    assert_eq(run_sve(lir, drv), 0);
    assert_eq(run_native(lir, drv), 0);
}

// A body compiled without SVE runs masked accesses marked to run only where the processor has it (`.pred`)
// through SVE predicates, under the start-up's byte `__sc_sve` (`sys.sve`: ADRP, LDR of its address, LDRB);
// the driver sets the byte as the start-up does (HWCAP_SVE on Linux, 0 elsewhere), and the byte-lane load
// and store stop at the guard page past the active lanes.
@test
fn predicated_accesses_run_under_the_start_up_sve_byte() {
    if !cli::has_cc() || tgt::host_isa() != tgt::axis_index("aarch64", true) {
        return; // a C driver links it; `sys.sve` is arm64's
    }
    let lir = M"(lir ptr 8
sym @twice fn global
fn @twice
  sig (ptr, i8) -> i32
b0(v0: ptr, v1: i8):
  v2 = sys.sve.i8
  v3 = iconst.i8 0
  v4 = icmp.ne v2, v3
  br v4, b1, b2
b1:
  v5 = splat.v16i8 v1
  v6 = wconst.v16i8 0x0706050403020100, 0x0f0e0d0c0b0a0908
  v7 = vop.lt.i16 (v6, v5)
  v8 = wconst.v16i8 0x0, 0x0
  v9 = vop.load_masked_ptr.pred.v16i8 (v0, v7, v8)
  v10 = add.v16i8 v9, v9
  vop.store_masked_ptr.pred (v0, v7, v10)
  v11 = iconst.i32 1
  ret v11
b2:
  v12 = iconst.i32 0
  ret v12
)";
    let drv = "#include <stdint.h>\n#ifdef _WIN32\n#include <windows.h>\n#else\n#include <sys/mman.h>\n#include <unistd.h>\n#endif\n#ifdef __linux__\n#include <sys/auxv.h>\n#endif\nunsigned char __sc_sve;\nint32_t twice(uint8_t *, uint8_t);\nint main(void) {\n#ifdef __linux__\n  __sc_sve = (getauxval(AT_HWCAP) >> 22) & 1;\n#endif\n#ifdef _WIN32\n  SYSTEM_INFO si;\n  GetSystemInfo(&si);\n  long pg = (long)si.dwPageSize;\n  DWORD was;\n  uint8_t *m = VirtualAlloc(0, 2 * pg, MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE);\n  if (m == 0 || !VirtualProtect(m + pg, pg, PAGE_NOACCESS, &was)) return 1;\n#else\n  long pg = sysconf(_SC_PAGESIZE);\n  uint8_t *m = mmap(0, 2 * pg, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);\n  if (m == MAP_FAILED || mprotect(m + pg, pg, PROT_NONE) != 0) return 1;\n#endif\n  uint8_t *end = m + pg;\n  for (int r = 0; r < 16; r++) {\n    uint8_t *a = end - r;\n    for (int k = 0; k < r; k++) a[k] = (uint8_t)(20 + k);\n    if (twice(a, (uint8_t)r) != __sc_sve) return 2;\n    for (int k = 0; k < r; k++) if (a[k] != (__sc_sve ? 2 * (20 + k) : 20 + k)) return 3;\n  }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

@test
fn interleaves_write_over_their_dying_first_operand() {
    let lir = M"(lir ptr 8
sym @mix fn global
fn @mix
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v16i8 v1 align 0
  v4 = load.v16i8 v2 align 0
  v5 = vziplo.v16i8 v3, v4
  v6 = vziphi.v16i8 v3, v4
  store v5, v0 align 0
  v7 = ptradd v0+16
  store v6, v7 align 0
  v8 = load.v4i32 v1 align 0
  v9 = load.v4i32 v2 align 0
  v10 = vunzip.v4i32 v8, v9
  v11 = ptradd v0+32
  store v10, v11 align 0
  ret
sym @same fn global
fn @same
  sig (ptr, ptr) -> void
  cpu 32 917504 9 1028 0 319 1
b0(v0: ptr, v1: ptr):
  v2 = load.v16i16 v1 align 0
  v3 = vunzip.v16i16 v2, v2
  store v3, v0 align 0
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    // `movaps` between registers: 0F 28 and a ModRM byte of mod 3.
    let mut copies: usize = 0;
    for at in 0..obj.len() - 2 {
        if obj[at] == 0x0F && obj[at + 1] == 0x28 && obj[at + 2] >= 0xC0 {
            copies += 1;
        }
    }
    assert_eq(copies, 1);
    if !cli::has_cc() || tgt::host_isa() != tgt::axis_index("x86_64", true) || !detect::has(cpu::Feature::Avx2) {
        return; // the driver runs `mix` and `same` on x86-64 with AVX2
    }
    let drv = M"(void mix(unsigned char *, const unsigned char *, const unsigned char *);
void same(short *, const short *);
int main(void) {
  unsigned char x[16], y[16], o[48];
  short h[16], e[16];
  for (int k = 0; k < 16; k++) { x[k] = (unsigned char)k; y[k] = (unsigned char)(100 + k); h[k] = (short)(k * 1000 - 7000); }
  mix(o, x, y);
  for (int k = 0; k < 32; k++) if (o[k] != (k % 2 ? y[k / 2] : x[k / 2])) return k + 1;
  for (int k = 0; k < 4; k++) for (int b = 0; b < 4; b++)
    if (o[32 + 4 * k + b] != (k < 2 ? x : y)[8 * (k % 2) + b]) return 40 + k;
  same(e, h);
  for (int k = 0; k < 16; k++) if (e[k] != h[2 * (k % 8)]) return 50 + k;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// A cast between two vectors of one size is a view of its operand (`lv::FOLD_VIEW`): its readers read
// the operand's register, also where the operand lives on, so arm64 copies no vector register. Sizes of
// one register and of several (x86-64 with and without AVX2) give the C results.
@test
fn a_vector_cast_reads_its_operands_register() {
    let lir = M"(lir ptr 8
sym @cast fn global
sym @cast4 fn global
fn @cast
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v4f32 v0 align 0
  v3 = bitcast.v16i8 v2
  v4 = add.v16i8 v3, v3
  store v4, v1 align 0
  v5 = fadd.v4f32 v2, v2
  v6 = bitcast.v4i32 v5
  v7 = bitcast.v2i64 v6
  v8 = add.v2i64 v7, v7
  store v8, v1+16 align 0
  store v5, v1+32 align 0
  ret
fn @cast4
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v8f64 v0 align 0
  v3 = bitcast.v16i32 v2
  v4 = add.v16i32 v3, v3
  store v4, v1 align 0
  v5 = fadd.v8f64 v2, v2
  store v5, v1+64 align 0
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj), "the object");
    // Vector register copies (`mov vd.16b, vn.16b`: ORR of a register with itself).
    let mut copies: u32 = 0;
    for r in 0..32u32 {
        copies += elf_text_count(&obj, 0xFFFFFFE0, 0x4EA01C00 | r << 16 | r << 5);
    }
    assert_eq(copies, 0);
    let drv = M"(#include <stdint.h>
#include <string.h>
void cast(const void *, void *);
void cast4(const void *, void *);
int main(void) {
  float f[4] = {1.5f, -2.25f, 1e30f, 0.0f};
  uint8_t fb[16], o[48], w[48];
  memcpy(fb, f, 16);
  cast(f, o);
  for (int k = 0; k < 16; k++) w[k] = (uint8_t)(fb[k] + fb[k]);
  float g[4];
  for (int k = 0; k < 4; k++) g[k] = f[k] + f[k];
  uint64_t q[2];
  memcpy(q, g, 16);
  for (int k = 0; k < 2; k++) q[k] += q[k];
  memcpy(w + 16, q, 16);
  memcpy(w + 32, g, 16);
  if (memcmp(o, w, 48) != 0) return 1;
  double d[8];
  for (int k = 0; k < 8; k++) d[k] = (double)(k - 3) * 1.25;
  uint32_t di[16], wi[16];
  memcpy(di, d, 64);
  uint8_t o4[128], w4[128];
  cast4(d, o4);
  for (int k = 0; k < 16; k++) wi[k] = di[k] + di[k];
  memcpy(w4, wi, 64);
  double e[8];
  for (int k = 0; k < 8; k++) e[k] = d[k] + d[k];
  memcpy(w4 + 64, e, 64);
  if (memcmp(o4, w4, 128) != 0) return 2;
  return 0;
}
)";
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wide(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// x86-64 with AVX2 computes these in registers: a comparison of 32-byte vectors into a bitmask (the lane
// masks, then VMOVMSKPS, VMOVMSKPD or VPMOVMSKB), the halves of a 32-byte vector and two halves joined
// (VEXTRACTF128, VINSERTF128), an access through a pointer under a constant mask of the first lanes
// (VBLENDPS with the fallback; the store from the register's parts), an unchecked gather of every lane
// (VGATHERDPS, VPGATHERQQ: three in the object, none in the baseline one) and a sum of bytes (PSADBW).
// arm64 reads and writes lane 0 of a masked access by LD1 and ST1 of the one lane. Every target gives the
// C results.
@test
fn vector_masks_halves_and_masked_accesses_run() {
    let lir = M"(lir ptr 8
sym @bits fn global
sym @halves fn global
sym @front fn global
sym @gath fn global
sym @bsum fn global
fn @bits
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v8f32 v0 align 0
  v4 = load.v8f32 v1 align 0
  v5 = vop.gt.i8 (v3, v4)
  v6 = zext.i32 v5
  store v6, v2 align 2
  v7 = load.v32i8 v0 align 0
  v8 = load.v32i8 v1 align 0
  v9 = vop.eq.i32 (v7, v8)
  store v9, v2+4 align 2
  v10 = load.v16i16 v0 align 0
  v11 = load.v16i16 v1 align 0
  v12 = vop.lt.s.i16 (v10, v11)
  v13 = zext.i32 v12
  store v13, v2+8 align 2
  v14 = load.v4i64 v0 align 0
  v15 = load.v4i64 v1 align 0
  v16 = vop.ge.i8 (v14, v15)
  v17 = zext.i32 v16
  store v17, v2+12 align 2
  ret
fn @halves
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v8i32 v0 align 0
  v3 = vop.low_half.v4i32 (v2)
  v4 = vop.high_half.v4i32 (v2)
  v5 = vop.concat.v8i32 (v4, v3)
  store v5, v1 align 0
  v6 = add.v4i32 v3, v4
  store v6, v1+32 align 0
  ret
fn @front
  sig (ptr, ptr, ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr, v3: ptr, v4: ptr):
  v5 = load.v8f32 v2 align 0
  v6 = iconst.i8 31
  v7 = vop.load_masked_ptr.v8f32 (v0, v6, v5)
  v8 = fadd.v8f32 v7, v7
  store v8, v1 align 0
  v9 = iconst.i8 127
  vop.store_masked_ptr (v3, v9, v8)
  v10 = load.v4f32 v2 align 0
  v11 = iconst.i8 7
  v12 = vop.load_masked_ptr.v4f32 (v0, v11, v10)
  store v12, v1+32 align 0
  v13 = iconst.i8 1
  v14 = vop.load_masked_ptr.v4f32 (v0, v13, v10)
  store v14, v1+48 align 0
  v15 = iconst.i8 3
  v16 = vop.load_masked_ptr.v4f32 (v0, v15, v10)
  store v16, v1+64 align 0
  vop.store_masked_ptr (v4, v11, v16)
  ret
fn @gath
  sig (ptr, ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr, v3: ptr):
  v4 = load.v8i32 v1 align 0
  v5 = iconst.i8 -1
  v6 = load.v8f32 v2 align 0
  v7 = vop.gather_unchecked.v8f32 (v0, v4, v5, v6)
  store v7, v2 align 0
  v8 = load.v4i32 v1+32 align 0
  v9 = iconst.i8 15
  v10 = load.v4f32 v2+32 align 0
  v11 = vop.gather_unchecked.v4f32 (v0, v8, v9, v10)
  store v11, v2+32 align 0
  v12 = load.v4i64 v1+48 align 0
  v13 = load.v4i64 v2+48 align 0
  v14 = vop.gather_unchecked.v4i64 (v3, v12, v9, v13)
  store v14, v2+48 align 0
  ret
fn @bsum
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v16i8 v0 align 0
  v3 = vop.reduce_add.i8 (v2)
  v4 = zext.i32 v3
  store v4, v1 align 2
  v5 = load.v32i8 v0 align 0
  v6 = vop.reduce_add.i8 (v5)
  v7 = zext.i32 v6
  store v7, v1+4 align 2
  ret
)";
    let mut gathers: [u32; 2] = [0; 2];
    for wide in 0..2usize {
        let mut obj = Vector::<u8>::new();
        assert(
            object_of(
                lir,
                tgt::axis_index("linux", false),
                tgt::axis_index("x86_64", true),
                wide as u32 * WIDE,
                &mut obj,
            ),
            "the object",
        );
        // VEX map 0F38, opcodes 90 to 93: the gathers.
        for i in 0..obj.len() - 4 {
            gathers[wide] += (obj[i] == 0xC4 && (obj[i + 1] & 0x1F) == 2 && obj[i + 3] >= 0x90 && obj[i + 3] <= 0x93) as u32;
        }
    }
    assert_eq(gathers[0], 0);
    assert_eq(gathers[1], 3);
    // arm64: lane 0 of a masked load uses LD1 of one 4-byte lane at the pointer itself, and a
    // contiguous prefix masked store (8/12 bytes) uses STR d at offset 0, with no general register between.
    let mut a64 = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a64),
        "the arm64 object",
    );
    assert(elf_text_count(&a64, 0xFFFFFC00, 0x0D408000) != 0, "LD1 of lane 0");
    assert(elf_text_count(&a64, 0xFFFFFC00, 0xFD000000) != 0, "STR d of prefix lanes");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
#include <string.h>
void bits(const void *, const void *, uint32_t *);
void halves(const int32_t *, int32_t *);
void front(const float *, float *, const float *, float *, float *);
void gath(const void *, const void *, void *, const void *);
void bsum(const uint8_t *, uint32_t *);
struct slice { const void *p; uint64_t n; };
int main(void) {
  uint8_t a[32], b[32];
  for (int k = 0; k < 32; k++) { a[k] = (uint8_t)(k * 37 + 11); b[k] = k % 3 ? (uint8_t)(k * 29 + 5) : a[k]; }
  for (int k = 28; k < 32; k++) b[k] = a[k];
  b[31] ^= 0x80;
  uint32_t m[4], w[4] = {0, 0, 0, 0};
  bits(a, b, m);
  float fa[8], fb[8];
  int16_t sa[16], sb[16];
  uint64_t qa[4], qb[4];
  memcpy(fa, a, 32); memcpy(fb, b, 32);
  memcpy(sa, a, 32); memcpy(sb, b, 32);
  memcpy(qa, a, 32); memcpy(qb, b, 32);
  for (int k = 0; k < 8; k++) w[0] |= (uint32_t)(fa[k] > fb[k]) << k;
  for (int k = 0; k < 32; k++) w[1] |= (uint32_t)(a[k] == b[k]) << k;
  for (int k = 0; k < 16; k++) w[2] |= (uint32_t)(sa[k] < sb[k]) << k;
  for (int k = 0; k < 4; k++) w[3] |= (uint32_t)(qa[k] >= qb[k]) << k;
  for (int k = 0; k < 4; k++) if (m[k] != w[k]) return 1 + k;
  int32_t h[8], ho[12];
  for (int k = 0; k < 8; k++) h[k] = 100 + 7 * k;
  halves(h, ho);
  for (int k = 0; k < 4; k++) if (ho[k] != h[4 + k] || ho[4 + k] != h[k] || ho[8 + k] != h[k] + h[4 + k]) return 10 + k;
  float in[16], fall[8], o[20], o2[8], o3[4];
  for (int k = 0; k < 16; k++) in[k] = k + 1;
  for (int k = 0; k < 8; k++) { fall[k] = -(k + 1); o2[k] = 100 + k; }
  for (int k = 0; k < 4; k++) o3[k] = 200 + k;
  front(in, o, fall, o2, o3);
  for (int k = 0; k < 8; k++) if (o[k] != 2 * (k < 5 ? in[k] : fall[k])) return 20 + k;
  for (int k = 0; k < 8; k++) if (o2[k] != (k < 7 ? o[k] : 107)) return 30 + k;
  for (int k = 0; k < 4; k++) {
    if (o[8 + k] != (k < 3 ? in[k] : fall[k]) || o[12 + k] != (k < 1 ? in[k] : fall[k])) return 40 + k;
    if (o[16 + k] != (k < 2 ? in[k] : fall[k]) || o3[k] != (k < 3 ? o[16 + k] : 203)) return 50 + k;
  }
  float tab[64];
  int64_t tab8[64];
  for (int k = 0; k < 64; k++) { tab[k] = 3 * k + 0.5f; tab8[k] = 1000 - 9 * k; }
  struct slice st = {tab, 64}, s8 = {tab8, 64};
  struct { uint32_t i[12]; uint64_t q[4]; } ix;
  for (int k = 0; k < 12; k++) ix.i[k] = (uint32_t)(k * 23 + 5) % 64;
  for (int k = 0; k < 4; k++) ix.q[k] = (uint64_t)(61 - 17 * k);
  struct { float f[12]; int64_t q[4]; } go;
  memset(&go, 0, sizeof go);
  gath(&st, &ix, &go, &s8);
  for (int k = 0; k < 12; k++) if (go.f[k] != tab[ix.i[k]]) return 60 + k;
  for (int k = 0; k < 4; k++) if (go.q[k] != tab8[ix.q[k]]) return 80 + k;
  uint32_t bs[2], s16 = 0, s32 = 0;
  bsum(a, bs);
  for (int k = 0; k < 32; k++) { s32 += a[k]; if (k < 16) s16 += a[k]; }
  return bs[0] != (s16 & 255) || bs[1] != (s32 & 255) ? 90 : 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wide(lir, drv), 0);
}

// A `compress_store` whose count the lowering has checked (`VOP_UNCHECKED`) is its lane loop alone: no
// count, no test and no call of the bounds trap, on x86-64 and arm64; the checked one calls the trap.
// Both store the same lanes.
@test
fn an_unchecked_compress_store_checks_no_count() {
    let head = M"(lir ptr 8
sym @pack fn global
fn @pack
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0, i64, i64, ptr) -> i64
b0(v0: ptr, v1: i64, v2: i64, v3: ptr):
  v4 = trunc.i8 v2
  v5 = load.v8i32 v3 align 0
)";
    let checked = format("{}  v6 = vop.compress_store.s.i64 (v0, v1, v4, v5)\n  ret v6\n", head);
    let unchecked = format("{}  v6 = vop.compress_store.s.unchecked.i64 (v0, v1, v4, v5)\n  ret v6\n", head);
    for isa in ["x86_64", "aarch64"] {
        let mut a = Vector::<u8>::new();
        let mut b = Vector::<u8>::new();
        assert(object_of(&checked, tgt::axis_index("linux", false), tgt::axis_index(isa, true), 0, &mut a), isa);
        assert(object_of(&unchecked, tgt::axis_index("linux", false), tgt::axis_index(isa, true), 0, &mut b), isa);
        assert(holds_name(&a, "__sc_vec_bounds") && !holds_name(&b, "__sc_vec_bounds"), isa);
    }
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
struct slice { int32_t *p; uint64_t n; };
uint64_t pack(struct slice, uint64_t, uint64_t, const int32_t *);
void __sc_vec_bounds(uint64_t w, uint64_t i, uint64_t n) { __builtin_trap(); }
int main(void) {
  int32_t v[8] = {1, 2, 3, 4, 5, 6, 7, 8}, o[12];
  for (int k = 0; k < 12; k++) o[k] = 90 + k;
  struct slice s = {o, 8};
  if (pack(s, 3, 0xB5, v) != 5) return 1;
  int32_t w[5] = {1, 3, 5, 6, 8};
  for (int k = 0; k < 12; k++) if (o[k] != (k >= 3 && k < 8 ? w[k - 3] : 90 + k)) return 2 + k;
  return 0;
}
)";
    assert_eq(run_native(&checked, drv), 0);
    assert_eq(run_native(&unchecked, drv), 0);
}

// x86-64 counts the lanes of a checked `compress_store` by POPCNT where the processor has it: no constant
// of the bit count in registers (0x5555555555555555), which the baseline holds.
@test
fn x86_counts_compress_store_lanes_by_popcnt() {
    let checked = M"(lir ptr 8
sym @pack fn global
fn @pack
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0, i64, i64, ptr) -> i64
b0(v0: ptr, v1: i64, v2: i64, v3: ptr):
  v4 = trunc.i8 v2
  v5 = load.v8i32 v3 align 0
  v6 = vop.compress_store.s.i64 (v0, v1, v4, v5)
  ret v6
)";
    let bits: [u8; 8] = [0x55; 8];
    let mut plain = Vector::<u8>::new();
    let mut pop = Vector::<u8>::new();
    assert(
        object_of(checked, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut plain),
        "x86-64",
    );
    assert(
        object_of(checked, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), POPCNT, &mut pop),
        "x86-64 with POPCNT",
    );
    assert(holds(&plain, bits[0..8]) && !holds(&pop, bits[0..8]), "the lanes counted by POPCNT");
}

// x86-64: a scalar load of 4 or 8 bytes put into lane 0 of a vector of zeros is one load into the vector
// register, which clears the other lanes (`lv::FOLD_ZLANE`: MOVSS, F3 0F 10, or MOVQ, F3 0F 7E, with a
// memory ModRM), so a vector of four gathered floats is 4 such loads and 3 interleaves, with no MOVSS
// between registers. Every target gives the C results.
@test
fn a_lane_loaded_into_zeros_is_one_load() {
    let lir = M"(lir ptr 8
sym @build fn global
sym @pair fn global
fn @build
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = wconst.v4f32 0x0, 0x0
  v4 = load.i32 v1 align 2
  v5 = zext.i64 v4
  v6 = ptradd v0, v5 * 4
  v7 = load.f32 v6 align 2
  v8 = vinsert.0.v4f32 v3, v7
  v9 = load.i32 v1+4 align 2
  v10 = zext.i64 v9
  v11 = ptradd v0, v10 * 4
  v12 = load.f32 v11 align 2
  v13 = vinsert.0.v4f32 v3, v12
  v14 = load.i32 v1+8 align 2
  v15 = zext.i64 v14
  v16 = ptradd v0, v15 * 4
  v17 = load.f32 v16 align 2
  v18 = vinsert.0.v4f32 v3, v17
  v19 = load.i32 v1+12 align 2
  v20 = zext.i64 v19
  v21 = ptradd v0, v20 * 4
  v22 = load.f32 v21 align 2
  v23 = vinsert.0.v4f32 v3, v22
  v24 = bitcast.v4i32 v8
  v25 = bitcast.v4i32 v13
  v26 = vziplo.v4i32 v24, v25
  v27 = bitcast.v4i32 v18
  v28 = bitcast.v4i32 v23
  v29 = vziplo.v4i32 v27, v28
  v30 = bitcast.v2i64 v26
  v31 = bitcast.v2i64 v29
  v32 = vziplo.v2i64 v30, v31
  store v32, v2 align 0
  ret
fn @pair
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = wconst.v2i64 0x0, 0x0
  v3 = load.i64 v0+8 align 3
  v4 = vinsert.0.v2i64 v2, v3
  v5 = load.i64 v0 align 3
  v6 = vinsert.0.v2i64 v2, v5
  v7 = vziplo.v2i64 v4, v6
  store v7, v1 align 0
  v8 = wconst.v4i32 0x0, 0x0
  v9 = load.i32 v0+4 align 2
  v10 = vinsert.0.v4i32 v8, v9
  store v10, v1+16 align 0
  v11 = wconst.v2f64 0x0, 0x0
  v12 = load.f64 v0+16 align 3
  v13 = vinsert.0.v2f64 v11, v12
  store v13, v1+32 align 0
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    // F3, maybe a REX, 0F and the opcode: 10 (MOVSS) and 7E (MOVQ), by their ModRM's mod.
    let mut loads = [0u32; 2];
    let mut moves = 0u32;
    for at in 0..obj.len() - 5 {
        if obj[at] != 0xF3 {
            continue;
        }
        let k = at + 1 + (obj[at + 1] >> 4 == 4) as usize;
        if obj[k] != 0x0F || obj[k + 1] != 0x10 && obj[k + 1] != 0x7E {
            continue;
        }
        if obj[k + 2] >> 6 == 3 {
            moves += 1;
        } else {
            loads[(obj[k + 1] == 0x7E) as usize] += 1;
        }
    }
    assert(loads[0] >= 5 && loads[1] >= 3 && moves == 0, "each lane 0 is one load from memory");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
#include <string.h>
void build(const float *, const uint32_t *, float *);
void pair(const uint64_t *, uint64_t *);
int main(void) {
  float x[8] = {1.5f, 2.5f, 3.5f, 4.5f, 5.5f, 6.5f, 7.5f, 8.5f}, o[4];
  uint32_t ix[4] = {7, 0, 5, 2};
  build(x, ix, o);
  for (int k = 0; k < 4; k++) if (o[k] != x[ix[k]]) return 1 + k;
  uint64_t q[3] = {0x1111111122222222ull, 0x3333333344444444ull, 0}, r[6];
  double d = 2.25, e;
  memcpy(&q[2], &d, 8);
  memset(r, 0xff, sizeof r);
  pair(q, r);
  memcpy(&e, &r[4], 8);
  if (r[0] != q[1] || r[1] != q[0]) return 10;
  if (r[2] != 0x11111111ull || r[3] != 0) return 11;
  if (e != 2.25 || r[5] != 0) return 12;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wide(lir, drv), 0);
}

// x86-64 with AVX2: the 4-byte lanes of a 32-byte vector move by a vector of indices below 8
// (`swizzle_or_zero` unchecked: VPERMD, VEX map 0F38 opcode 36) that 8 bytes widen to (VPMOVZXBD, opcode
// 31). Every target gives the C results.
@test
fn lanes_of_32_bytes_move_by_a_vector_of_indices() {
    let lir = M"(lir ptr 8
sym @perm fn global
fn @perm
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v8i32 v0 align 0
  v4 = load.v8i8 v1 align 0
  v5 = zext.v8i32 v4
  v6 = vop.swizzle_or_zero.unchecked.v8i32 (v3, v5)
  store v6, v2 align 0
  ret
)";
    let mut wide = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), WIDE, &mut wide),
        "the AVX2 object",
    );
    // VEX map 0F38 (C4, map 2), 256 bits: VPERMD (36) and VPMOVZXBD (31).
    let mut perms = [0u32; 2];
    for at in 0..wide.len() - 4 {
        if wide[at] == 0xC4 && (wide[at + 1] & 0x1F) == 2 && (wide[at + 2] >> 2 & 1) == 1 {
            perms[0] += (wide[at + 3] == 0x36) as u32;
            perms[1] += (wide[at + 3] == 0x31) as u32;
        }
    }
    assert(perms[0] == 1 && perms[1] == 1, "one VPERMD by indices one VPMOVZXBD widens");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
void perm(const uint32_t *, const uint8_t *, uint32_t *);
int main(void) {
  uint32_t v[8] = {10, 11, 12, 13, 14, 15, 16, 17}, po[8];
  uint8_t pi[8] = {7, 7, 0, 3, 5, 1, 6, 2};
  perm(v, pi, po);
  for (int k = 0; k < 8; k++) if (po[k] != v[pi[k]]) return 1 + k;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wide(lir, drv), 0);
}

// x86-64 with AVX: a lane select under a lane mask (a comparison's) is one blend, `vblendvps` of float
// lanes and `vpblendvb` of integer ones (VEX.66.0F3A 4A and 4C); under any other mask it selects bits
// (`vpand`). The body gives the C results.
@test
fn an_avx_select_under_a_lane_mask_is_one_blend() {
    let lir = M"(lir ptr 8
sym @pick fn global
fn @pick
  sig (ptr, ptr, ptr) -> void
  cpu 32 917504 9 1028 0 319 1
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v8f32 v0 align 0
  v4 = load.v8f32 v1 align 0
  v5 = vcmp.ogt.v8i32 v3, v4
  v6 = vsel.v8f32 v5, v3, v4
  store v6, v2 align 0
  v7 = load.v16i8 v0+32 align 0
  v8 = load.v16i8 v1+32 align 0
  v9 = vcmp.eq.v16i8 v7, v8
  v10 = load.v16i8 v0+48 align 0
  v11 = vsel.v16i8 v9, v10, v8
  store v11, v2+32 align 0
  v12 = vsel.v16i8 v10, v7, v8
  store v12, v2+48 align 0
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    // VEX's three-byte form of map 0F3A (the low 5 bits of its second byte: 3), then the opcode.
    let mut floats: u32 = 0;
    let mut bytes: u32 = 0;
    for x in 0..obj.len() - 3 {
        let map3 = obj[x] == 0xC4 && (obj[x + 1] & 0x1F) == 3;
        floats += (map3 && obj[x + 3] == 0x4A) as u32;
        bytes += (map3 && obj[x + 3] == 0x4C) as u32;
    }
    assert_eq(floats, 1);
    assert_eq(bytes, 1);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
#include <string.h>
void pick(const void *, const void *, void *);
int main(void) {
  float a[16], b[16], o[16];
  uint8_t *x = (uint8_t *)a, *y = (uint8_t *)b, *z = (uint8_t *)o;
  for (int k = 0; k < 8; k++) {
    a[k] = (float)(k * 5 % 7) - 3.0f;
    b[k] = (float)(k * 3 % 5) - 2.0f;
  }
  for (int k = 32; k < 64; k++) {
    x[k] = (uint8_t)(k * 37 + 11);
    y[k] = (k % 3) ? (uint8_t)(k * 29 + 5) : x[k];
  }
  pick(a, b, o);
  for (int k = 0; k < 8; k++)
    if (o[k] != (a[k] > b[k] ? a[k] : b[k])) return 1 + k;
  for (int k = 32; k < 48; k++)
    if (z[k] != (x[k] == y[k] ? x[k + 16] : y[k])) return 1 + k;
  for (int k = 48; k < 64; k++)
    if (z[k] != (uint8_t)((x[k - 16] & x[k]) | (y[k - 16] & ~x[k]))) return 1 + k;
  return 0;
}
)";
    assert_eq(run_x64_feature(lir, drv, "avx2", 0), 0);
}

// x86-64: a float's splat and an interleave write over an operand that dies there: the four elements of
// `@four`, each loaded, spread and interleaved in pairs, then the pairs, take no move between vector
// registers (`movaps`, `movdqa`). It gives the C result.
@test
fn x64_splats_and_interleaves_write_over_a_dying_operand() {
    let lir = M"(lir ptr 8
sym @four fn global
fn @four
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.f32 v0 align 2
  v3 = splat.v4f32 v2
  v4 = load.f32 v0+12 align 2
  v5 = splat.v4f32 v4
  v6 = bitcast.v4i32 v3
  v7 = bitcast.v4i32 v5
  v8 = vziplo.v4i32 v6, v7
  v9 = load.f32 v0+4 align 2
  v10 = splat.v4f32 v9
  v11 = load.f32 v0+8 align 2
  v12 = splat.v4f32 v11
  v13 = bitcast.v4i32 v10
  v14 = bitcast.v4i32 v12
  v15 = vziplo.v4i32 v13, v14
  v16 = bitcast.v2i64 v8
  v17 = bitcast.v2i64 v15
  v18 = vziplo.v2i64 v16, v17
  store v18, v1 align 0
  ret
)";
    for os in ["windows", "linux"] {
        let mut obj = Vector::<u8>::new();
        assert(object_of(lir, tgt::axis_index(os, false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
        let mut moves: u32 = 0;
        for i in 0..obj.len() - 2 {
            moves += (obj[i] == 0x0F && (obj[i + 1] == 0x28 || obj[i + 1] == 0x6F) && obj[i + 2] >= 0xC0) as u32;
        }
        assert_eq(moves, 0);
    }
    if !cli::has_cc() || tgt::host_isa() != tgt::axis_index("x86_64", true) {
        return; // a C driver links it, on a host that runs it
    }
    let drv = M"(void four(const float *, float *);
int main(void) {
  float in[4] = {1.5f, -2.0f, 3.25f, 7.0f}, out[4];
  four(in, out);
  return !(out[0] == 1.5f && out[1] == 7.0f && out[2] == -2.0f && out[3] == 3.25f);
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// x86-64: a vector sum that commutes writes over the loop's accumulator whichever operand it is: `@acc`'s
// sums take the load first and the accumulator second, and its loop holds no move between vector
// registers (`movaps`, `movdqa`, `movdqu`, or their VEX forms). It gives the C result.
@test
fn x64_vector_accumulators_take_either_operand() {
    let lir = M"(lir ptr 8
sym @acc fn global
fn @acc
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 8
  v4 = load.v4i32 v0 align 2
  v5 = load.v4i32 v0+16 align 2
  jmp b1(v2, v4, v5)
b1(v6: i64, v7: v4i32, v8: v4i32):
  v9 = ptradd v0, v6 * 4
  v10 = load.v4i32 v9 align 2
  v11 = add.v4i32 v10, v7
  v12 = load.v4i32 v9+16 align 2
  v13 = add.v4i32 v12, v8
  v14 = add.i64 v6, v3
  v15 = icmp.ult v14, v1
  br v15, b1(v14, v11, v13), b2
b2:
  v16 = add.v4i32 v13, v11
  v17 = vop.reduce_add.i32 (v16)
  ret v17
)";
    for wide in 0..2u32 {
        let mut obj = Vector::<u8>::new();
        assert(
            object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), wide * WIDE, &mut obj),
            "the object",
        );
        let mut moves: u32 = 0;
        for i in 0..obj.len() - 3 {
            let reg = obj[i + 2] >= 0xC0;
            moves += (obj[i] == 0x0F && (obj[i + 1] == 0x28 || obj[i + 1] == 0x6F) && reg) as u32;
            moves += (obj[i] == 0xC5 && (obj[i + 2] == 0x28 || obj[i + 2] == 0x6F) && obj[i + 3] >= 0xC0) as u32;
        }
        assert_eq(moves, 0);
    }
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int32_t acc(const int32_t *, int64_t);
int main(void) {
  static int32_t a[40];
  int32_t want = 0;
  for (int i = 0; i < 40; i++) a[i] = (i * 37) % 23 - 11;
  for (int i = 0; i < 8; i++) want += a[i];
  for (int i = 0; i < 40; i++) want += a[i];
  return acc(a, 40) != want;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wide(lir, drv), 0);
}

// A `compress_store` whose slice, start and mask live past it in registers of their own: the lane loop's
// temporaries, those three and the count fit the registers an instruction may take (arm64: the length's
// temporary is free again before the count is defined). It gives the C result for each mask.
@test
fn compress_store_with_live_operands_fits_its_registers() {
    let lir = M"(lir ptr 8
sym @cs fn global
fn @cs
  sig (ptr, i64, i64, ptr) -> i64
b0(v0: ptr, v1: i64, v2: i64, v3: ptr):
  v4 = load.v2f32 v3 align 0
  v5 = iconst.i64 1
  v6 = add.i64 v1, v5
  v7 = trunc.i8 v2
  v8 = load.ptr v0 align 3
  v9 = vop.compress_store.i64 (v8, v6, v7, v4)
  v10 = add.i64 v9, v6
  v11 = zext.i64 v7
  v12 = add.i64 v10, v11
  v13 = load.i64 v8+8 align 3
  v14 = add.i64 v12, v13
  ret v14
)";
    for isa in ["aarch64", "x86_64"] {
        let mut obj = Vector::<u8>::new();
        assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index(isa, true), 0, &mut obj), isa);
    }
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
struct sl { float *p; uint64_t n; };
long long cs(struct sl **, long long, long long, const float *);
// The runtime's trap of a store past the slice: no call here reaches it.
void __sc_vec_bounds(uint64_t w, uint64_t i, uint64_t n) { __builtin_trap(); }
int main(void) {
  float v[2] = {5, 7};
  for (long long m = 0; m < 4; m++) {
    float out[8] = {0, 0, 0, 0, 0, 0, 0, 0};
    struct sl s = {out, 8}, *ps = &s;
    long long n = (m & 1) + (m >> 1);
    if (cs(&ps, 2, m, v) != n + 3 + m + 8) return 1 + (int)m;
    float a = m & 1 ? 5 : m & 2 ? 7 : 0, b = m == 3 ? 7 : 0;
    if (out[3] != a || out[4] != b || out[2] != 0 || out[5] != 0) return 10 + (int)m;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// A scalar into lane 0 of a vector of zeros: arm64 moves it with one FMOV, from a v register (`fmov s, s`)
// or a general one (`fmov s, w`), which clears the lanes above. Every target gives the C result.
@test
fn a_scalar_into_lane_0_of_zeros_is_one_move() {
    let lir = M"(lir ptr 8
sym @z fn global
fn @z
  sig (ptr, ptr, i32) -> void
b0(v0: ptr, v1: ptr, v2: i32):
  v3 = fconst.f32 0x0
  v4 = splat.v4f32 v3
  v5 = load.f32 v0 align 2
  v6 = vinsert.0.v4f32 v4, v5
  store v6, v1 align 0
  v7 = iconst.i32 0
  v8 = splat.v4i32 v7
  v9 = vinsert.0.v4i32 v8, v2
  store v9, v1+16 align 0
  ret
)";
    let mut a64 = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a64),
        "the arm64 object",
    );
    assert_eq(elf_text_count(&a64, 0xFFFFFC00, 0x1E204000), 1);
    // No INS of a lane, from a v register (6E000400) or a general one (4E001C00).
    assert_eq(elf_text_count(&a64, 0xFFE08400, 0x6E000400), 0);
    assert_eq(elf_text_count(&a64, 0xFFE0FC00, 0x4E001C00), 0);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
#include <string.h>
void z(const float *, void *, int32_t);
int main(void) {
  float in = 2.5f;
  struct { float f[4]; int32_t i[4]; } o;
  memset(&o, 0xff, sizeof o);
  z(&in, &o, 7);
  for (int k = 0; k < 4; k++) if (o.f[k] != (k ? 0 : 2.5f) || o.i[k] != (k ? 0 : 7)) return 1 + k;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// x86-64 with AVX2: the lane masks of two comparisons of 4-byte lanes narrow to 16 bytes by three shuffles
// (`vpackssdw`, `vpacksswb`, one `vpermd`: VEX map 0F38, 36; no `vpermq`: map 0F3A, 00), and a comparison
// reads an operand that one load gives it in memory (`vcmpps` with a memory operand). `@mix` gives the C
// results, lane by lane.
@test
fn x64_avx_masks_narrow_by_three_shuffles_and_compare_in_memory() {
    let lir = M"(lir ptr 8
sym @mix fn global
fn @mix
  sig (ptr, ptr, ptr, ptr, ptr) -> void
  cpu 32 917504 9 1028 0 319 1
b0(v0: ptr, v1: ptr, v2: ptr, v3: ptr, v4: ptr):
  v5 = load.v8f32 v1 align 0
  v6 = load.v8f32 v0 align 0
  v7 = load.v8f32 v0+32 align 0
  v8 = load.v16i8 v2 align 0
  v9 = load.v16i8 v3 align 0
  v10 = vcmp.ogt.v8i32 v6, v5
  v11 = vcmp.ogt.v8i32 v7, v5
  v12 = bitcast.v16i16 v10
  v13 = bitcast.v16i16 v11
  v14 = vunzip.v16i16 v12, v13
  v15 = trunc.v16i8 v14
  v16 = vsel.v16i8 v15, v8, v9
  store v16, v4 align 0
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    let mut permd: u32 = 0;
    let mut permq: u32 = 0;
    let mut in_mem: u32 = 0;
    for x in 0..obj.len() - 4 {
        let three = obj[x] == 0xC4;
        permd += (three && (obj[x + 1] & 0x1F) == 2 && obj[x + 3] == 0x36) as u32;
        permq += (three && (obj[x + 1] & 0x1F) == 3 && obj[x + 3] == 0x00) as u32;
        // `vcmpps` (0F C2) under either VEX form, its operand in memory (a ModRM byte below C0).
        in_mem += (obj[x] == 0xC5 && obj[x + 2] == 0xC2 && obj[x + 3] < 0xC0) as u32;
        in_mem += (three && (obj[x + 1] & 0x1F) == 1 && obj[x + 3] == 0xC2 && obj[x + 4] < 0xC0) as u32;
    }
    assert_eq(permd, 1);
    assert_eq(permq, 0);
    assert_eq(in_mem, 2);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
void mix(const float *, const float *, const uint8_t *, const uint8_t *, uint8_t *);
int main(void) {
  float x[16], t[8];
  uint8_t p[16], q[16], o[16];
  for (int k = 0; k < 16; k++) {
    x[k] = (float)(k * 5 % 7) - 3.0f;
    p[k] = (uint8_t)(k + 1);
    q[k] = (uint8_t)(100 + k);
  }
  for (int k = 0; k < 8; k++) t[k] = (float)(k % 3) - 1.0f;
  mix(x, t, p, q, o);
  for (int k = 0; k < 16; k++)
    if (o[k] != (x[k] > t[k % 8] ? p[k] : q[k])) return 1 + k;
  return 0;
}
)";
    assert_eq(run_x64_feature(lir, drv, "avx2", 0), 0);
}

// Interleaves of vectors of 8 bytes (2 lanes of 4 bytes, 4 of 2, 8 of 1), which x86-64 keeps in an xmm
// register: the low unpack of the two registers, shifted down 8 bytes for the high interleave. Also
// with AVX2 on an x86-64 host. The C driver checks every lane.
@test
fn interleaves_of_eight_byte_vectors_run() {
    let lir = M"(lir ptr 8
sym @z fn global
fn @z
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v2i32 v1 align 0
  v4 = load.v2i32 v2 align 0
  v5 = vziplo.v2i32 v3, v4
  v6 = vziphi.v2i32 v3, v4
  store v5, v0 align 0
  store v6, v0+8 align 0
  v7 = load.v4i16 v1 align 0
  v8 = load.v4i16 v2 align 0
  v9 = vziplo.v4i16 v7, v8
  v10 = vziphi.v4i16 v7, v8
  store v9, v0+16 align 0
  store v10, v0+24 align 0
  v11 = load.v8i8 v1 align 0
  v12 = load.v8i8 v2 align 0
  v13 = vziplo.v8i8 v11, v12
  v14 = vziphi.v8i8 v11, v12
  store v13, v0+32 align 0
  store v14, v0+40 align 0
  v15 = load.v2f32 v1 align 0
  v16 = load.v2f32 v2 align 0
  v17 = vziphi.v2f32 v15, v16
  store v17, v0+48 align 0
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
#include <string.h>
void z(uint8_t *, const uint8_t *, const uint8_t *);
static int bad(const uint8_t *o, const uint8_t *a, const uint8_t *b, int eb, int hi) {
  int n = 8 / eb, h = hi ? n / 2 : 0;
  for (int k = 0; k < n / 2; k++) {
    if (memcmp(o + 2 * k * eb, a + (h + k) * eb, eb) || memcmp(o + (2 * k + 1) * eb, b + (h + k) * eb, eb)) return 1;
  }
  return 0;
}
int main(void) {
  uint8_t a[8], b[8], o[56];
  for (int i = 0; i < 8; i++) {
    a[i] = i + 1;
    b[i] = i + 101;
  }
  z(o, a, b);
  if (bad(o, a, b, 4, 0) || bad(o + 8, a, b, 4, 1)) return 1;
  if (bad(o + 16, a, b, 2, 0) || bad(o + 24, a, b, 2, 1)) return 2;
  if (bad(o + 32, a, b, 1, 0) || bad(o + 40, a, b, 1, 1)) return 3;
  if (bad(o + 48, a, b, 4, 1)) return 4;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_fma(lir, drv), 0);
}

// An 8-byte vector a lane-by-lane operation left in memory (a narrowing of two 8-byte lanes), read as
// an integer: x86-64 loads it from its slot (MOVQ from an xmm register is for a vector in one).
@test
fn an_eight_byte_vector_in_memory_reads_as_an_integer() {
    let lir = M"(lir ptr 8
sym @bits fn global
fn @bits
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.v2i64 v0 align 0
  v2 = vop.cast.v2i32 (v1)
  v3 = bitcast.i64 v2
  ret v3
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nint64_t bits(const int64_t *);\nint main(void) {\n  int64_t v[2] = {5, -7};\n  return bits(v) != (int64_t)0xFFFFFFF900000005ull;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_fma(lir, drv), 0);
}

// With AVX-512, the vector homes in xmm0 to xmm15 leave the registers an instruction takes at once
// (`vneed`), however many homes are in xmm16 and up. The body is the optimized `simd::math::hypot` of
// two f64 lanes: ten of its values had homes in xmm4 to xmm13 across a select of three temporaries.
@test
fn x64_vector_homes_below_xmm16_leave_the_operands_their_registers() {
    let lir = M"(lir ptr 8
sym @_mm_andnot_pd fn global
sym @_mm_fmadd_pd fn global
sym @_mm_round_pd fn global
sym @coeffs_f64__K data global
sym @hypot fn global
fn @hypot
  sig (v2f64, v2f64) -> v2f64
b0(v0: v2f64, v1: v2f64):
  v2 = fconst.f64 0x8000000000000000
  v3 = splat.v2f64 v2
  v4 = call.v2f64 @_mm_andnot_pd(v3, v0) : (v2f64, v2f64) -> v2f64
  v5 = call.v2f64 @_mm_andnot_pd(v3, v1) : (v2f64, v2f64) -> v2f64
  v6 = wconst.v2f64 0x8000000000000000, 0x8000000000000000
  v7 = fadd.v2f64 v4, v6
  v8 = vop.max.num.first.v2f64 (v7, v5)
  v9 = vop.min.num.first.v2f64 (v7, v5)
  v10 = fconst.f64 0x0
  v11 = fconst.f64 0x3ff0000000000000
  v12 = symaddr @coeffs_f64__K
  v13 = load.f64 v12+408 align 3 tbaa 7
  v14 = splat.v2f64 v13
  v15 = vop.gt.i8 (v8, v14)
  v16 = load.f64 v12+400 align 3 tbaa 7
  v17 = splat.v2f64 v16
  v18 = vop.lt.i8 (v8, v17)
  v19 = splat.v2f64 v10
  v20 = vop.ne.i8 (v8, v19)
  v21 = and.i8 v18, v20
  v22 = or.i8 v15, v21
  v23 = splat.v2f64 v11
  v24 = zext.i32 v22
  v25 = splat.v4i32 v24
  v26 = wconst.v4i32 0x100000001, 0x200000002
  v27 = and.v4i32 v25, v26
  v28 = vcmp.eq.v4i32 v27, v26
  v29 = bitcast.v2i64 v28
  v30 = vsel.v2f64 v29, v8, v23
  v31 = load.f64 v12+16 align 3 tbaa 7
  v32 = splat.v2f64 v31
  v33 = load.f64 v12+24 align 3 tbaa 7
  v34 = splat.v2f64 v33
  v35 = fmul.v2f64 v30, v34
  v36 = vcmp.olt.v2i64 v30, v32
  v37 = vsel.v2f64 v36, v35, v30
  v38 = iconst.i64 52
  v39 = iconst.i64 1023
  v40 = bitcast.v2i64 v37
  v41 = vop.shr_scalar.v2i64 (v40, v38)
  v42 = bitcast.v2i64 v41
  v43 = splat.v2i64 v39
  v44 = sub.v2i64 v42, v43
  v45 = iconst.i64 4843621399236968448
  v46 = fconst.f64 0x4338000000000000
  v47 = bitcast.v2i64 v44
  v48 = splat.v2i64 v45
  v49 = add.v2i64 v47, v48
  v50 = bitcast.v2f64 v49
  v51 = splat.v2f64 v46
  v52 = fsub.v2f64 v50, v51
  v53 = load.f64 v12+32 align 3 tbaa 7
  v54 = splat.v2f64 v53
  v55 = vsel.v2f64 v36, v54, v19
  v56 = fsub.v2f64 v52, v55
  v57 = iconst.i8 0
  v58 = icmp.ne v22, v57
  br v58, b2, b1
b1:
  v59 = fmul.v2f64 v8, v8
  v60 = fneg.v2f64 v59
  v61 = call.v2f64 @_mm_fmadd_pd(v8, v8, v60) : (v2f64, v2f64, v2f64) -> v2f64
  v62 = fmul.v2f64 v9, v9
  v63 = fneg.v2f64 v62
  v64 = call.v2f64 @_mm_fmadd_pd(v9, v9, v63) : (v2f64, v2f64, v2f64) -> v2f64
  v65 = fadd.v2f64 v59, v62
  v66 = fsub.v2f64 v65, v59
  v67 = fsub.v2f64 v62, v66
  v68 = fadd.v2f64 v61, v64
  v69 = fadd.v2f64 v67, v68
  v70 = fadd.v2f64 v65, v69
  v71 = fsqrt.v2f64 v70
  jmp b11(v71)
b2:
  v72 = fneg.v2f64 v56
  v73 = fconst.f64 0x3fe0000000000000
  v74 = fconst.f64 0x4000000000000000
  v75 = splat.v2f64 v73
  v76 = fsub.v2f64 v72, v75
  v77 = call.v2f64 @_mm_andnot_pd(v3, v76) : (v2f64, v2f64) -> v2f64
  v78 = load.f64 v12+8 align 3 tbaa 7
  v79 = splat.v2f64 v78
  v80 = fsub.v2f64 v79, v75
  v81 = vop.gt.i8 (v77, v80)
  v82 = icmp.ne v81, v57
  br v82, b4, b3
b3:
  v83 = fconst.f64 0x43380000000003ff
  v84 = splat.v2f64 v83
  v85 = fadd.v2f64 v72, v84
  v86 = bitcast.v2i64 v85
  v87 = vop.shl_scalar.v2i64 (v86, v38)
  v88 = bitcast.v2f64 v87
  v89 = fmul.v2f64 v8, v88
  jmp b5(v89)
b4: unlikely
  v90 = load.f64 v12 align 3 tbaa 7
  v91 = splat.v2f64 v90
  v92 = splat.v2f64 v74
  v93 = fmul.v2f64 v91, v92
  v94 = vcmp.ogt.v2i64 v72, v93
  v95 = vsel.v2f64 v94, v72, v93
  v96 = load.f64 v12+8 align 3 tbaa 7
  v97 = splat.v2f64 v96
  v98 = fmul.v2f64 v97, v92
  v99 = vcmp.olt.v2i64 v95, v98
  v100 = vsel.v2f64 v99, v95, v98
  v101 = fmul.v2f64 v100, v75
  v102 = iconst.i32 9
  v103 = call.v2f64 @_mm_round_pd(v101, v102) : (v2f64, i32) -> v2f64
  v104 = vcmp.ogt.v2i64 v77, v80
  v105 = vsel.v2f64 v104, v103, v19
  v106 = fconst.f64 0x43380000000003ff
  v107 = splat.v2f64 v106
  v108 = fadd.v2f64 v105, v107
  v109 = bitcast.v2i64 v108
  v110 = vop.shl_scalar.v2i64 (v109, v38)
  v111 = bitcast.v2f64 v110
  v112 = fmul.v2f64 v8, v111
  v113 = fsub.v2f64 v100, v105
  v114 = fadd.v2f64 v113, v107
  v115 = bitcast.v2i64 v114
  v116 = vop.shl_scalar.v2i64 (v115, v38)
  v117 = bitcast.v2f64 v116
  v118 = fmul.v2f64 v112, v117
  jmp b5(v118)
b5(v119: v2f64):
  v120 = load.f64 v12+8 align 3 tbaa 7
  v121 = splat.v2f64 v120
  v122 = fsub.v2f64 v121, v75
  v123 = vop.gt.i8 (v77, v122)
  v124 = icmp.ne v123, v57
  br v124, b7, b6
b6:
  v125 = fconst.f64 0x43380000000003ff
  v126 = splat.v2f64 v125
  v127 = fadd.v2f64 v72, v126
  v128 = bitcast.v2i64 v127
  v129 = vop.shl_scalar.v2i64 (v128, v38)
  v130 = bitcast.v2f64 v129
  v131 = fmul.v2f64 v9, v130
  jmp b8(v131)
b7: unlikely
  v132 = load.f64 v12 align 3 tbaa 7
  v133 = splat.v2f64 v132
  v134 = splat.v2f64 v74
  v135 = fmul.v2f64 v133, v134
  v136 = vcmp.ogt.v2i64 v72, v135
  v137 = vsel.v2f64 v136, v72, v135
  v138 = load.f64 v12+8 align 3 tbaa 7
  v139 = splat.v2f64 v138
  v140 = fmul.v2f64 v139, v134
  v141 = vcmp.olt.v2i64 v137, v140
  v142 = vsel.v2f64 v141, v137, v140
  v143 = fmul.v2f64 v142, v75
  v144 = iconst.i32 9
  v145 = call.v2f64 @_mm_round_pd(v143, v144) : (v2f64, i32) -> v2f64
  v146 = vcmp.ogt.v2i64 v77, v122
  v147 = vsel.v2f64 v146, v145, v19
  v148 = fconst.f64 0x43380000000003ff
  v149 = splat.v2f64 v148
  v150 = fadd.v2f64 v147, v149
  v151 = bitcast.v2i64 v150
  v152 = vop.shl_scalar.v2i64 (v151, v38)
  v153 = bitcast.v2f64 v152
  v154 = fmul.v2f64 v9, v153
  v155 = fsub.v2f64 v142, v147
  v156 = fadd.v2f64 v155, v149
  v157 = bitcast.v2i64 v156
  v158 = vop.shl_scalar.v2i64 (v157, v38)
  v159 = bitcast.v2f64 v158
  v160 = fmul.v2f64 v154, v159
  jmp b8(v160)
b8(v161: v2f64):
  v162 = fmul.v2f64 v119, v119
  v163 = fneg.v2f64 v162
  v164 = call.v2f64 @_mm_fmadd_pd(v119, v119, v163) : (v2f64, v2f64, v2f64) -> v2f64
  v165 = fmul.v2f64 v161, v161
  v166 = fneg.v2f64 v165
  v167 = call.v2f64 @_mm_fmadd_pd(v161, v161, v166) : (v2f64, v2f64, v2f64) -> v2f64
  v168 = fadd.v2f64 v162, v165
  v169 = fsub.v2f64 v168, v162
  v170 = fsub.v2f64 v165, v169
  v171 = fadd.v2f64 v164, v167
  v172 = fadd.v2f64 v170, v171
  v173 = fadd.v2f64 v168, v172
  v174 = fsqrt.v2f64 v173
  v175 = fsub.v2f64 v56, v75
  v176 = call.v2f64 @_mm_andnot_pd(v3, v175) : (v2f64, v2f64) -> v2f64
  v177 = load.f64 v12+8 align 3 tbaa 7
  v178 = splat.v2f64 v177
  v179 = fsub.v2f64 v178, v75
  v180 = vop.gt.i8 (v176, v179)
  v181 = icmp.ne v180, v57
  br v181, b10, b9
b9:
  v182 = fconst.f64 0x43380000000003ff
  v183 = splat.v2f64 v182
  v184 = fadd.v2f64 v56, v183
  v185 = bitcast.v2i64 v184
  v186 = vop.shl_scalar.v2i64 (v185, v38)
  v187 = bitcast.v2f64 v186
  v188 = fmul.v2f64 v174, v187
  jmp b11(v188)
b10: unlikely
  v189 = load.f64 v12 align 3 tbaa 7
  v190 = splat.v2f64 v189
  v191 = splat.v2f64 v74
  v192 = fmul.v2f64 v190, v191
  v193 = vcmp.ogt.v2i64 v56, v192
  v194 = vsel.v2f64 v193, v56, v192
  v195 = load.f64 v12+8 align 3 tbaa 7
  v196 = splat.v2f64 v195
  v197 = fmul.v2f64 v196, v191
  v198 = vcmp.olt.v2i64 v194, v197
  v199 = vsel.v2f64 v198, v194, v197
  v200 = fmul.v2f64 v199, v75
  v201 = iconst.i32 9
  v202 = call.v2f64 @_mm_round_pd(v200, v201) : (v2f64, i32) -> v2f64
  v203 = vcmp.ogt.v2i64 v176, v179
  v204 = vsel.v2f64 v203, v202, v19
  v205 = fconst.f64 0x43380000000003ff
  v206 = splat.v2f64 v205
  v207 = fadd.v2f64 v204, v206
  v208 = bitcast.v2i64 v207
  v209 = vop.shl_scalar.v2i64 (v208, v38)
  v210 = bitcast.v2f64 v209
  v211 = fmul.v2f64 v174, v210
  v212 = fsub.v2f64 v199, v204
  v213 = fadd.v2f64 v212, v206
  v214 = bitcast.v2i64 v213
  v215 = vop.shl_scalar.v2i64 (v214, v38)
  v216 = bitcast.v2f64 v215
  v217 = fmul.v2f64 v211, v216
  jmp b11(v217)
b11(v218: v2f64):
  v219 = iconst.i64 9218868437227405312
  v220 = splat.v2i64 v219
  v221 = bitcast.v2f64 v220
  v222 = vop.eq.i8 (v4, v221)
  v223 = vop.eq.i8 (v5, v221)
  v224 = or.i8 v222, v223
  v225 = vop.ne.i8 (v0, v0)
  v226 = vop.ne.i8 (v1, v1)
  v227 = or.i8 v225, v226
  v228 = fadd.v2f64 v0, v1
  v229 = zext.i32 v227
  v230 = splat.v4i32 v229
  v231 = and.v4i32 v230, v26
  v232 = vcmp.eq.v4i32 v231, v26
  v233 = bitcast.v2i64 v232
  v234 = vsel.v2f64 v233, v228, v218
  v235 = zext.i32 v224
  v236 = splat.v4i32 v235
  v237 = and.v4i32 v236, v26
  v238 = vcmp.eq.v4i32 v237, v26
  v239 = bitcast.v2i64 v238
  v240 = vsel.v2f64 v239, v221, v234
  ret v240
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(
            lir,
            tgt::axis_index("linux", false),
            tgt::axis_index("x86_64", true),
            WIDE | Z512 | FMA | SSE41,
            &mut obj,
        ),
        "the object",
    );
}

// A result of two 8-byte float parts written by one store of a 16-byte vector that has no register (a
// lane-by-lane conversion left it in memory): x86-64 loads the vector for its high half (`ret_moves`).
@test
fn a_memory_vector_stored_over_two_result_parts_returns() {
    let lir = M"(lir ptr 8
sym @pair fn global
fn @pair
  layout l0 size 16 align 3 [0 f64, 8 f64]
  sig (ptr) -> l0
b0(v0: ptr, v1: ptr):
  v2 = load.v2i64 v0 align 0
  v3 = vop.cast.v2f64 (v2)
  store v3, v1 align 3
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nstruct P { double a, b; };\nstruct P pair(const int64_t *);\nint main(void) {\n  int64_t v[2] = {3, 4};\n  struct P p = pair(v);\n  return p.a != 3.0 || p.b != 4.0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// Gap 6: constant permutation classifier (`PK_ID`/`PK_DUP`/`PK_ROT`/`PK_REV`/`PK_ZIP`/`PK_TBL1`/`PK_TBL2`),
// narrow `FOLD_LANE` (`v8i16`/`v16i8`), `O_VSEL` (`BSL`/`BIT`/`BIF`), and call-crossing 16-byte vector
// constants in call-free loops lower cleanly on both AArch64 and x86-64 and execute accurately.
@test
fn simd_perm_vsel_narrow_lane_and_call_crossing_vec() {
    let lir = M"(lir ptr 8
sym @touch fn global ext
sym @simd_gap6 fn global
fn @simd_gap6
  sig (ptr, ptr, ptr, i64) -> i32
b0(v0: ptr, v1: ptr, v2: ptr, v3: i64):
  v4 = wconst.v4i32 0x0000000100000001, 0x0000000100000001
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  call @touch() : () -> void
  v7 = load.v4i32 v0 align 4
  v8 = load.v4i32 v1 align 4
  v9 = vop.swizzle.v4i32 (v7) lanes [0, 1, 2, 3]
  v10 = vop.swizzle.v4i32 (v7) lanes [2, 2, 2, 2]
  v11 = vop.swizzle.v4i32 (v7) lanes [1, 2, 3, 0]
  v12 = vop.swizzle.v4i32 (v7) lanes [3, 2, 1, 0]
  v13 = vop.swizzle.v4i32 (v7) lanes [3, 0, 2, 1]
  v14 = vop.shuffle.v4i32 (v7, v8) lanes [0, 4, 1, 5]
  v15 = vop.shuffle.v4i32 (v7, v8) lanes [0, 2, 4, 6]
  v16 = vop.shuffle.v4i32 (v7, v8) lanes [5, 1, 7, 2]
  v17 = vcmp.eq.v4i32 v7, v8
  v18 = vsel.v4i32 v17, v9, v10
  v19 = vsel.v4i32 v17, v11, v18
  v20 = vsel.v4i32 v17, v12, v13
  v21 = add.v4i32 v19, v20
  v22 = add.v4i32 v21, v14
  v23 = add.v4i32 v22, v15
  v24 = add.v4i32 v23, v16
  v25 = load.v8i16 v2 align 4
  v26 = vextract.7.i16 v25
  v27 = splat.v8i16 v26
  v28 = add.v8i16 v25, v27
  v29 = bitcast.v4i32 v28
  v30 = add.v4i32 v24, v29
  jmp b1(v5, v30)
b1(v31: i64, v32: v4i32):
  v33 = icmp.ult v31, v3
  br v33, b2, b3
b2:
  v34 = add.v4i32 v32, v4
  v35 = add.i64 v31, v6
  jmp b1(v35, v34)
b3:
  v36 = vextract.0.i32 v32
  v37 = vextract.1.i32 v32
  v38 = vextract.2.i32 v32
  v39 = vextract.3.i32 v32
  v40 = add.i32 v36, v37
  v41 = add.i32 v40, v38
  v42 = add.i32 v41, v39
  ret v42
)";
    let mut oa = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut oa),
        "arm64 object builds",
    );
    assert(oa.len() > 0, "non-empty arm64 object");
    let mut ox = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut ox),
        "x86-64 object builds",
    );
    assert(ox.len() > 0, "non-empty x86-64 object");
    if !cli::has_cc() {
        return;
    }
    let drv = M"(#include <stdint.h>
void touch(void) {}
int32_t simd_gap6(const uint32_t *, const uint32_t *, const uint16_t *, int64_t);
int main(void) {
  uint32_t a[4] = {10, 20, 30, 40};
  uint32_t b[4] = {10, 99, 30, 88};
  uint16_t h[8] = {1, 2, 3, 4, 5, 6, 7, 8};
  uint32_t hsum = (9u | (10u << 16)) + (11u | (12u << 16)) + (13u | (14u << 16)) + (15u | (16u << 16));
  int32_t want = (int32_t)(666u + hsum + 4u * 5u);
  return simd_gap6(a, b, h, 5) == want ? 0 : 1;
}
)";
    assert_eq(run_native_with(lir, drv, 0), 0);
}

@test
fn x64_avx512_predicated_masked_loads_stores_and_blend() {
    // 1. Folded comparison predicate (`SIMD_CMP_LT`) feeding masked load (zero fallback -> `{k1}{z}`),
    //    masked store reusing `k1` (`{k1}`), and folded `O_VCMP` + `O_VSEL` reusing `k1` (`vpblendmd`)
    //    at 64-byte (`v16i32`) and 32-byte (`v8i32`) widths, plus non-zero fallback and dynamic `kmov`.
    let lir = M"(lir ptr 8
sym @pred_map_zmm fn global
sym @pred_dyn_ymm fn global
fn @pred_map_zmm
  sig (ptr, ptr, i32) -> v16i32
b0(v0: ptr, v1: ptr, v2: i32):
  v3 = splat.v16i32 v2
  v4 = wconst.v16i32 0x0000000100000000, 0x0000000300000002, 0x0000000500000004, 0x0000000700000006, 0x0000000900000008, 0x0000000b0000000a, 0x0000000d0000000c, 0x0000000f0000000e
  v5 = wconst.v16i32 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  v6 = vop.lt.i16 (v4, v3)
  v7 = vop.load_masked_ptr.pred.v16i32 (v0, v6, v5)
  v8 = add.v16i32 v7, v3
  vop.store_masked_ptr.pred (v1, v6, v8)
  v9 = vcmp.ult.v16i32 v4, v3
  v10 = vsel.v16i32 v9, v8, v3
  ret v10
fn @pred_dyn_ymm
  sig (ptr, i8, v8i32) -> v8i32
b0(v0: ptr, v1: i8, v2: v8i32):
  v3 = vop.load_masked_ptr.v8i32 (v0, v1, v2)
  ret v3
)";
    let mut o_l = Vector::<u8>::new();
    let mut o_w = Vector::<u8>::new();
    assert(
        object_of(
            lir,
            tgt::axis_index("linux", false),
            tgt::axis_index("x86_64", true),
            Z512 | VPRED | TAIL | OMIT_FP,
            &mut o_l,
        ),
        "linux x86-64-v4 masked ops",
    );
    assert(
        object_of(
            lir,
            tgt::axis_index("windows", false),
            tgt::axis_index("x86_64", true),
            Z512 | VPRED | TAIL | OMIT_FP,
            &mut o_w,
        ),
        "win64 x86-64-v4 masked ops",
    );
    let (off, sz) = elf_text(&o_l);
    let tx = o_l[off..off + sz];
    // Verify EVEX bytes in `.text`:
    // - `vpcmpud k1, zmm, zmm, 1` (`62 ... 1E ... 01`)
    // - `vmovdqu32 zmm{k1}{z}, [r]` (`62 ... P1(pp=2,W=0) P2(z=1,L=2,aaa=1 = 0xC1|V') 6F`)
    // - `vmovdqu32 [r]{k1}, zmm` (`62 ... P1(pp=2,W=0) P2(z=0,L=2,aaa=1 = 0x41|V') 7F`)
    // - `vpblendmd zmm{k1}, zmm, zmm` (`62 ... mm=2 64`)
    // - `kmovb k1, r` (`C5/C4 ... 92`)
    let mut has_vld_z = false;
    let mut has_vst_m = false;
    let mut has_vblend = false;
    let mut has_kmov = false;
    let mut vpcmp_cnt: u32 = 0;
    for k in 0..tx.len() {
        if k + 4 < tx.len() && tx[k] == 0x62u8 {
            let mm = tx[k + 1] & 7;
            let pp = tx[k + 2] & 3;
            let p2 = tx[k + 3];
            let op = tx[k + 4];
            let z = (p2 & 0x80) != 0;
            let aaa = p2 & 7;
            if mm == 1 && pp == 2 && op == 0x6Fu8 && aaa == 1 && z {
                has_vld_z = true;
            }
            if mm == 1 && pp == 2 && op == 0x7Fu8 && aaa == 1 && !z {
                has_vst_m = true;
            }
            if mm == 2 && pp == 1 && op == 0x64u8 && aaa == 1 && !z {
                has_vblend = true;
            }
            if mm == 3 && pp == 1 && op == 0x1Eu8 {
                vpcmp_cnt += 1;
            }
        }
        if k + 2 < tx.len() && tx[k] == 0xC5u8 && tx[k + 2] == 0x92u8 || k + 3 < tx.len() && tx[k] == 0xC4u8 && tx[k + 3] == 0x92u8 {
            has_kmov = true;
        }
    }
    assert(has_vld_z, "emits EVEX vmovdqu32 {k1}{z} zero-masked load");
    assert(has_vst_m, "emits EVEX vmovdqu32 {k1} merge-masked store");
    assert(has_vblend, "emits EVEX vpblendmd {k1} reusing folded comparison predicate");
    assert(has_kmov, "emits VEX kmovb k1, r for dynamic runtime mask");
    // `vpcmpud k1` must be emitted ONCE (cached across load, store, AND vsel!).
    assert_eq(vpcmp_cnt, 1u32);
    assert(coff_section(&o_w, ".text") >> 32 > 0, "win64 x86-64-v4 text emitted");
}

// Milestones 1-4 backend coverage: x86-64 AVX2/AVX-512 conversions, compress/expand, scatter, min/max,
// and dynamic masked load/store; ARM64 NEON 64-bit sat/mul/min/abs_diff, float/i64 reductions, mixed
// conversions, and TBX compress/expand (executed natively on ARM64); Wasm32 relaxed FMA, i64 abs_diff/
// popcnt/sitofp, swizzle compress/expand, and dynamic masked load.
@test
fn simd_backend_gaps_conv_compress_expand_scatter_and_wide_ops() {
    let linux = tgt::axis_index("linux", false);
    let x64 = tgt::axis_index("x86_64", true);
    let a64 = tgt::axis_index("aarch64", true);
    let wasm_os = tgt::axis_index("wasm", false);
    let wasm_isa = tgt::axis_index("wasm32", true);
    let mut obj = Vector::<u8>::new();

    // x86-64 AVX-512: vcvtqq2pd (0xE6), vcvtqq2ps (0x5B), vpcompressd (0x8B), vpexpandd (0x89),
    // vpscatterdd (0xA0), vpminsq (0x39).
    let lir512 = M"(lir ptr 8
sym @x64_v4 fn global
fn @x64_v4
  sig (ptr, ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: ptr, v3: i64):
  v4 = load.v8i64 v0 align 3
  v5 = sitofp.v8f64 v4
  store v5, v1 align 3
  v6 = sitofp.v8f32 v4
  store v6, v1+64 align 2
  v7 = load.v8i64 v0+64 align 3
  v8 = vop.min.s.v8i64 (v4, v7)
  store v8, v1+128 align 3
  v9 = load.v16i32 v0+128 align 2
  v10 = load.v16i32 v0+192 align 2
  v11 = trunc.i16 v3
  v12 = vop.compress.v16i32 (v11, v9, v10)
  v13 = vop.expand.v16i32 (v11, v12, v10)
  store v13, v1+192 align 2
  vop.scatter.unchecked (v2, v9, v11, v13)
  ret
)";
    assert(object_of(lir512, linux, x64, SSE41 | WIDE | Z512, &mut obj), "x64 avx512 ops emit");
    let (at512, sz512) = elf_text(&obj);
    let mut has_qq2pd = false;
    let mut has_qq2ps = false;
    let mut has_pminsq = false;
    let mut has_comp = false;
    let mut has_exp = false;
    let mut has_scat = false;
    for k in at512..at512 + sz512 {
        if k + 5 < at512 + sz512 && obj[k] == 0x62 {
            let map = obj[k + 1] & 0x0F;
            let pp = obj[k + 2] & 0x03;
            let opc = obj[k + 4];
            if map == 1 && pp == 2 && opc == 0xE6 {
                has_qq2pd = true;
            }
            if map == 1 && pp == 0 && opc == 0x5B {
                has_qq2ps = true;
            }
            if map == 2 && pp == 1 && opc == 0x39 {
                has_pminsq = true;
            }
            if map == 2 && pp == 1 && opc == 0x8B {
                has_comp = true;
            }
            if map == 2 && pp == 1 && opc == 0x89 {
                has_exp = true;
            }
            if map == 2 && pp == 1 && opc == 0xA0 {
                has_scat = true;
            }
        }
    }
    assert(has_qq2pd, "x64 avx512 emits vcvtqq2pd");
    assert(has_qq2ps, "x64 avx512 emits vcvtqq2ps");
    assert(has_pminsq, "x64 avx512 emits vpminsq");
    assert(has_comp, "x64 avx512 emits vpcompressd");
    assert(has_exp, "x64 avx512 emits vpexpandd");
    assert(has_scat, "x64 avx512 emits vpscatterdd");

    // x86-64 AVX2: dynamic masked load/store emits vpmaskmovd (VEX 66 0F38 8C/8E).
    let lir256 = M"(lir ptr 8
sym @x64_v3_mask fn global
fn @x64_v3_mask
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = trunc.i8 v2
  v4 = wconst.v8i32 0x0, 0x0, 0x0, 0x0
  v5 = vop.load_masked_ptr.v8i32 (v0, v3, v4)
  vop.store_masked_ptr (v1, v3, v5)
  ret
)";
    obj.truncate(0);
    assert(object_of(lir256, linux, x64, SSE41 | WIDE, &mut obj), "x64 avx2 vpmaskmovd emits");
    let (at256, sz256) = elf_text(&obj);
    let mut has_mmld = false;
    let mut has_mmst = false;
    for k in at256..at256 + sz256 {
        if k + 4 < at256 + sz256 && obj[k] == 0xC4 && (obj[k + 1] & 0x1F) == 2 && (obj[k + 2] & 0x03) == 1 {
            if obj[k + 3] == 0x8C {
                has_mmld = true;
            }
            if obj[k + 3] == 0x8E {
                has_mmst = true;
            }
        }
    }
    assert(has_mmld && has_mmst, "x64 avx2 emits vpmaskmovd load and store");

    // ARM64: 64-bit sat_add (SQADD), i64x2 mul/min/abs_diff/reduce_min, f32x4 reduce_minimum/mul_tree,
    // mixed conversions (i32x2->f64x2, f64x2->i32x2, f32x2->i64x2), and TBX compress/expand.
    let lir_a64 = M"(lir ptr 8
sym @a64_ops fn global
fn @a64_ops
  sig (ptr, ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: ptr, v3: i64):
  v4 = load.v2i64 v0 align 3
  v5 = load.v2i64 v1 align 3
  v6 = vop.saturating_add.s.v2i64 (v4, v5)
  store v6, v2 align 3
  v7 = mul.v2i64 v4, v5
  store v7, v2+16 align 3
  v8 = vop.min.s.v2i64 (v4, v5)
  store v8, v2+32 align 3
  v9 = vop.abs_diff.v2i64 (v4, v5)
  store v9, v2+48 align 3
  v10 = vop.reduce_min.s.i64 (v4)
  store v10, v2+64 align 3
  v11 = load.v4f32 v0+16 align 2
  v12 = vop.reduce_minimum.f32 (v11)
  store v12, v2+72 align 2
  v13 = vop.reduce_mul_tree.f32 (v11)
  store v13, v2+76 align 2
  v14 = load.v2i32 v0+32 align 2
  v15 = sitofp.v2f64 v14
  store v15, v2+80 align 3
  v16 = fptosi.v2i32 v15
  store v16, v2+96 align 2
  v17 = load.v2f32 v0+40 align 2
  v18 = fptosi.v2i64 v17
  store v18, v2+104 align 3
  v19 = load.v4i32 v0+48 align 2
  v20 = load.v4i32 v1+16 align 2
  v21 = trunc.i8 v3
  v22 = vop.compress.v4i32 (v21, v19, v20)
  v23 = vop.expand.v4i32 (v21, v22, v20)
  store v22, v2+120 align 2
  store v23, v2+136 align 2
  ret
)";
    obj.truncate(0);
    assert(object_of(lir_a64, linux, a64, 0, &mut obj), "a64 simd ops emit");
    // SQADD.2D: 0x4EE00C00 (mask 0xFFE0FC00), FMINV.4S: 0x6EB0F800 (mask 0xFFFFFC00), TBX: 0x4E001000 (mask 0xFFE0FC00).
    assert(elf_text_count(&obj, 0xFFE0FC00, 0x4EE00C00) != 0, "a64 emits SQADD.2D");
    assert(elf_text_count(&obj, 0xFFFFFC00, 0x6EB0F800) != 0, "a64 emits FMINV.4S");
    assert(elf_text_count(&obj, 0xFFE0FC00, 0x4E001000) != 0, "a64 emits TBX for compress/expand");
    if cli::has_cc() && ARCH == Arch::AArch64 {
        let drv = M"(#include <stdint.h>
#include <string.h>
void a64_ops(const void *, const void *, void *, uint64_t);
int main(void) {
  unsigned char in0[64], in1[32], out[160];
  int64_t a64[2] = { 0x7ffffffffffffff0LL, -5LL };
  int64_t b64[2] = { 100LL, 3LL };
  float f4[4] = { 2.0f, -3.5f, 4.0f, 0.5f };
  int32_t i2[2] = { -42, 1000 };
  float f2[2] = { -12.75f, 99.5f };
  int32_t c4[4] = { 10, 20, 30, 40 };
  int32_t fill4[4] = { -1, -2, -3, -4 };
  memcpy(in0, a64, 16); memcpy(in0 + 16, f4, 16); memcpy(in0 + 32, i2, 8);
  memcpy(in0 + 40, f2, 8); memcpy(in0 + 48, c4, 16);
  memcpy(in1, b64, 16); memcpy(in1 + 16, fill4, 16);
  a64_ops(in0, in1, out, 0xAu);
  int64_t sat[2], mul[2], mn[2], rmin, f2i64[2];
  uint64_t ad[2];
  float rfm, rprod;
  double d2[2];
  int32_t bi2[2], comp[4], expv[4];
  memcpy(sat, out, 16); memcpy(mul, out + 16, 16); memcpy(mn, out + 32, 16);
  memcpy(ad, out + 48, 16); memcpy(&rmin, out + 64, 8);
  memcpy(&rfm, out + 72, 4); memcpy(&rprod, out + 76, 4);
  memcpy(d2, out + 80, 16); memcpy(bi2, out + 96, 8); memcpy(f2i64, out + 104, 16);
  memcpy(comp, out + 120, 16); memcpy(expv, out + 136, 16);
  if (sat[0] != INT64_MAX || sat[1] != -2LL) return 1;
  if (mul[0] != (int64_t)((uint64_t)a64[0] * 100ULL) || mul[1] != -15LL) return 2;
  if (mn[0] != 100LL || mn[1] != -5LL) return 3;
  if (ad[0] != (uint64_t)a64[0] - 100ULL || ad[1] != (uint64_t)(-5LL) - 3ULL) return 4;
  if (rmin != -5LL) return 5;
  if (rfm != -3.5f || rprod != -14.0f) return 6;
  if (d2[0] != -42.0 || d2[1] != 1000.0 || bi2[0] != -42 || bi2[1] != 1000) return 7;
  if (f2i64[0] != -12LL || f2i64[1] != 99LL) return 8;
  if (comp[0] != 20 || comp[1] != 40 || comp[2] != -3 || comp[3] != -4) return 9;
  if (expv[0] != -1 || expv[1] != 20 || expv[2] != -3 || expv[3] != 40) return 10;
  return 0;
}
)";
        assert_eq(run_native(lir_a64, drv), 0);
    }

    // Wasm32 (+relaxed-simd): f32x4.relaxed_madd (0xFD 0x85 0x02), i8x16.swizzle (0xFD 0x0E) for
    // compress/expand, i64x2 abs_diff/popcnt/sitofp, and dynamic masked load.
    let lir_w = M"(lir ptr 4
sym @w_ops fn global
fn @w_ops
  sig (ptr, ptr, ptr, i32) -> void
b0(v0: ptr, v1: ptr, v2: ptr, v3: i32):
  v4 = load.v4f32 v0 align 2
  v5 = load.v4f32 v1 align 2
  v6 = vop.fma.v4f32 (v4, v5, v4)
  store v6, v2 align 2
  v7 = load.v2i64 v0+16 align 3
  v8 = load.v2i64 v1+16 align 3
  v9 = vop.abs_diff.v2i64 (v7, v8)
  v10 = vop.count_ones.v2i64 (v9)
  v11 = sitofp.v2f64 v10
  store v11, v2+16 align 3
  v12 = load.v4i32 v0+32 align 2
  v13 = load.v4i32 v1+32 align 2
  v14 = trunc.i8 v3
  v15 = vop.compress.v4i32 (v14, v12, v13)
  v16 = vop.expand.v4i32 (v14, v15, v13)
  store v16, v2+32 align 2
  v17 = vop.load_masked_ptr.v4i32 (v0, v14, v13)
  store v17, v2+48 align 2
  ret
)";
    obj.truncate(0);
    assert(object_of(lir_w, wasm_os, wasm_isa, RELAXED, &mut obj), "wasm simd ops emit");
    let rmadd: [u8; 3] = [0xFD, 0x85, 0x02];
    let swiz: [u8; 2] = [0xFD, 0x0E];
    assert(holds(&obj, rmadd[0..3]), "wasm emits f32x4.relaxed_madd");
    assert(holds(&obj, swiz[0..2]), "wasm emits i8x16.swizzle for compress/expand");
}
