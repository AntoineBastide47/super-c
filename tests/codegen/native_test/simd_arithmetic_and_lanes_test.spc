// Native backend tests for SIMD arithmetic, reductions, conversions, and lanes.
import tests::codegen::native_test::helpers as *;
import lir::ir as *;
import target::table as tgt;
import target::a64 as a64;
import tests::cli_harness as cli;
import std::cpu;
import std::cpu::detect;

// Dot products (`vdot`) of signed and unsigned bytes into 4-byte lanes, of signed 2-byte lanes into 4-byte
// ones and of unsigned 2-byte lanes into 8-byte ones, their products summed in runs over the accumulator:
// arm64's SDOT and UDOT with FEAT_DotProd, x86-64's PMADDWD, wasm's `i32x4.dot_i16x8_s`, each lane's
// products elsewhere. The extremes' products (-128 * -128, -32768 * -32768) included.
@test
fn dot_products_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @d8s fn global
sym @d8u fn global
sym @d16s fn global
sym @d16u fn global
fn @d8s
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v4i32 v0 align 0
  v4 = load.v16i8 v1 align 0
  v5 = load.v16i8 v2 align 0
  v6 = vdot.s.v4i32 v3, v4, v5
  store v6, v0 align 0
  ret
fn @d8u
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v4i32 v0 align 0
  v4 = load.v16i8 v1 align 0
  v5 = load.v16i8 v2 align 0
  v6 = vdot.v4i32 v3, v4, v5
  store v6, v0 align 0
  ret
fn @d16s
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v4i32 v0 align 0
  v4 = load.v8i16 v1 align 0
  v5 = load.v8i16 v2 align 0
  v6 = vdot.s.v4i32 v3, v4, v5
  store v6, v0 align 0
  ret
fn @d16u
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v2i64 v0 align 0
  v4 = load.v8i16 v1 align 0
  v5 = load.v8i16 v2 align 0
  v6 = vdot.v2i64 v3, v4, v5
  store v6, v0 align 0
  ret
)";
    let drv = M"(#include <stdint.h>
#include <string.h>
void d8s(int32_t *, const int8_t *, const int8_t *);
void d8u(uint32_t *, const uint8_t *, const uint8_t *);
void d16s(int32_t *, const int16_t *, const int16_t *);
void d16u(uint64_t *, const uint16_t *, const uint16_t *);
static uint32_t x = 12345;
static uint32_t next(void) { x = x * 1103515245u + 12345u; return x >> 8; }
int main(void) {
  for (int r = 0; r < 200; r++) {
    uint8_t a[16], b[16];
    uint16_t c[8], d[8];
    for (int i = 0; i < 16; i++) { a[i] = (uint8_t)next(); b[i] = (uint8_t)next(); }
    for (int i = 0; i < 8; i++) { c[i] = (uint16_t)next(); d[i] = (uint16_t)next(); }
    if (r == 0) { memset(a, 0x80, 16); memset(b, 0x80, 16); for (int i = 0; i < 8; i++) c[i] = d[i] = 0x8000; }
    int32_t s[4], s0[4]; uint32_t u[4], u0[4]; int32_t w[4], w0[4]; uint64_t q[2], q0[2];
    for (int k = 0; k < 4; k++) { s[k] = s0[k] = (int32_t)next(); u[k] = u0[k] = next(); w[k] = w0[k] = (int32_t)next(); }
    for (int k = 0; k < 2; k++) { q[k] = q0[k] = (uint64_t)next() << 20; }
    d8s(s, (const int8_t *)a, (const int8_t *)b);
    d8u(u, a, b);
    d16s(w, (const int16_t *)c, (const int16_t *)d);
    d16u(q, c, d);
    for (int k = 0; k < 4; k++) {
      uint32_t es = (uint32_t)s0[k], eu = u0[k], ew = (uint32_t)w0[k];
      for (int j = 0; j < 4; j++) {
        es += (uint32_t)((int32_t)(int8_t)a[4 * k + j] * (int32_t)(int8_t)b[4 * k + j]);
        eu += (uint32_t)a[4 * k + j] * b[4 * k + j];
      }
      for (int j = 0; j < 2; j++) ew += (uint32_t)((int32_t)(int16_t)c[2 * k + j] * (int32_t)(int16_t)d[2 * k + j]);
      if ((uint32_t)s[k] != es) return 1;
      if (u[k] != eu) return 2;
      if ((uint32_t)w[k] != ew) return 3;
    }
    for (int k = 0; k < 2; k++) {
      uint64_t e = q0[k];
      for (int j = 0; j < 4; j++) e += (uint64_t)c[4 * k + j] * d[4 * k + j];
      if (q[k] != e) return 4;
    }
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
    if tgt::host_isa() == tgt::axis_index("aarch64", true) && detect::has(cpu::Feature::Dotprod) {
        assert_eq(run_native_with(lir, drv, DOT), 0);
    }
}

// Byte and i16 dot products (`vdot`) encode cleanly across x86-64 SSSE3/AVX2/AVX-512/AVX-512 VNNI
// (`vpdpbusd`, `vpmaddubsw`, `vphaddd`) and Wasm32 SIMD128 + relaxed-simd (`relaxed_dot_i8x16_i7x16_add_s`),
// and run identically on host and Wasm.
@test
fn dot_products_x64_and_wasm_relaxed_encode_and_run() {
    let lir16 = M"(lir ptr 8
sym @sum8s fn global
sym @sum8u fn global
sym @dot8s_k fn global
fn @sum8s
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v4i32 v0 align 0
  v3 = load.v16i8 v1 align 0
  v4 = iconst.i8 1
  v5 = splat.v16i8 v4
  v6 = vdot.s.v4i32 v2, v3, v5
  store v6, v0 align 0
  ret
fn @sum8u
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v4i32 v0 align 0
  v3 = load.v16i8 v1 align 0
  v4 = iconst.i8 1
  v5 = splat.v16i8 v4
  v6 = vdot.v4i32 v2, v3, v5
  store v6, v0 align 0
  ret
fn @dot8s_k
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v4i32 v0 align 0
  v3 = load.v16i8 v1 align 0
  v4 = iconst.i8 17
  v5 = splat.v16i8 v4
  v6 = vdot.s.v4i32 v2, v3, v5
  store v6, v0 align 0
  ret
)";
    let lir64 = M"(lir ptr 8
sym @d8u64 fn global
sym @d8s64 fn global
sym @d8s64k fn global
sym @d16s64 fn global
fn @d8u64
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v16i32 v0 align 0
  v4 = load.v64i8 v1 align 0
  v5 = load.v64i8 v2 align 0
  v6 = vdot.v16i32 v3, v4, v5
  store v6, v0 align 0
  ret
fn @d8s64
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v16i32 v0 align 0
  v4 = load.v64i8 v1 align 0
  v5 = load.v64i8 v2 align 0
  v6 = vdot.s.v16i32 v3, v4, v5
  store v6, v0 align 0
  ret
fn @d8s64k
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v16i32 v0 align 0
  v3 = load.v64i8 v1 align 0
  v4 = iconst.i8 1
  v5 = splat.v64i8 v4
  v6 = vdot.v16i32 v2, v3, v5
  store v6, v0 align 0
  ret
fn @d16s64
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v16i32 v0 align 0
  v4 = load.v32i16 v1 align 0
  v5 = load.v32i16 v2 align 0
  v6 = vdot.s.v16i32 v3, v4, v5
  store v6, v0 align 0
  ret
)";
    let linux = tgt::axis_index("linux", false);
    let x64 = tgt::axis_index("x86_64", true);
    let wasm = tgt::axis_index("wasm", false);
    let w32 = tgt::axis_index("wasm32", true);
    let mut obj = Vector::<u8>::new();
    // x86-64 SSSE3 (16B): pmaddubsw (66 0F 38 04).
    assert(object_of(lir16, linux, x64, SSE41, &mut obj), "x64 ssse3 vdot");
    let pmaddubsw: [u8; 3] = [0x0F, 0x38, 0x04];
    assert(holds(&obj, pmaddubsw[0..3]), "x64 ssse3 emits pmaddubsw");
    // x86-64 AVX2 + VNNI (16B): vpdpbusd (EVEX 0x62 ... 0x50).
    obj.truncate(0);
    assert(object_of(lir16, linux, x64, SSE41 | WIDE | VNNI, &mut obj), "x64 vnni 16B vdot");
    let mut has_evex_50 = false;
    for k in 0..obj.len() {
        if k + 4 < obj.len() && obj[k] == 0x62 && (obj[k + 1] & 0x0F) == 2 && obj[k + 4] == 0x50 {
            has_evex_50 = true;
        }
    }
    assert(has_evex_50, "x64 vnni emits vpdpbusd");
    // x86-64 AVX-512 BW (64B) without and with VNNI.
    obj.truncate(0);
    assert(object_of(lir64, linux, x64, SSE41 | WIDE | Z512, &mut obj), "x64 avx512bw 64B vdot");
    let mut has_evex512_04 = false;
    for k in 0..obj.len() {
        if k + 4 < obj.len() && obj[k] == 0x62 && (obj[k + 1] & 0x0F) == 2 && (obj[k + 3] & 0x60) == 0x40 && obj[k + 4] == 0x04 {
            has_evex512_04 = true;
        }
    }
    assert(has_evex512_04, "x64 avx512bw 64B emits 512-bit EVEX vpmaddubsw");
    obj.truncate(0);
    assert(object_of(lir64, linux, x64, SSE41 | WIDE | Z512 | VNNI, &mut obj), "x64 avx512vnni 64B vdot");
    let mut has_evex512_50 = false;
    for k in 0..obj.len() {
        if k + 4 < obj.len() && obj[k] == 0x62 && (obj[k + 1] & 0x0F) == 2 && (obj[k + 3] & 0x60) == 0x40 && obj[k + 4] == 0x50 {
            has_evex512_50 = true;
        }
    }
    assert(has_evex512_50, "x64 avx512vnni 64B emits 512-bit EVEX vpdpbusd");
    // Wasm32 relaxed-simd emits `i32x4.relaxed_dot_i8x16_i7x16_add_s` (0xFD 0x93 0x02).
    let wlir = format("lir ptr 4\n{}", lir16.slice(10, lir16.len()));
    let rdot: [u8; 3] = [0xFD, 0x93, 0x02];
    obj.truncate(0);
    assert(object_of(&wlir, wasm, w32, RELAXED, &mut obj), "wasm relaxed vdot");
    assert(holds(&obj, rdot[0..3]), "wasm relaxed emits relaxed_dot_i8x16_i7x16_add_s");
    obj.truncate(0);
    assert(object_of(&wlir, wasm, w32, 0, &mut obj), "wasm baseline vdot");
    assert(!holds(&obj, rdot[0..3]), "wasm baseline avoids relaxed_dot");
    if !cli::has_cc() {
        return;
    }
    let drv = M"(#include <stdint.h>
void sum8s(int32_t *, const int8_t *);
void sum8u(uint32_t *, const uint8_t *);
void dot8s_k(int32_t *, const int8_t *);
int main(void) {
  int8_t a[16];
  for (int i = 0; i < 16; i++) a[i] = (int8_t)(i * 29 - 128);
  int32_t s[4] = {10, -20, 30, -40};
  uint32_t u[4] = {1, 2, 3, 4};
  int32_t k[4] = {5, -6, 7, -8};
  int32_t s0[4] = {10, -20, 30, -40};
  uint32_t u0[4] = {1, 2, 3, 4};
  int32_t k0[4] = {5, -6, 7, -8};
  sum8s(s, a);
  sum8u(u, (const uint8_t *)a);
  dot8s_k(k, a);
  for (int i = 0; i < 4; i++) {
    int32_t es = s0[i], ek = k0[i];
    uint32_t eu = u0[i];
    for (int j = 0; j < 4; j++) {
      es += (int32_t)a[4 * i + j];
      eu += (uint32_t)(uint8_t)a[4 * i + j];
      ek += (int32_t)a[4 * i + j] * 17;
    }
    if (s[i] != es) return 1;
    if (u[i] != eu) return 2;
    if (k[i] != ek) return 3;
  }
  return 0;
}
)";
    assert_eq(run_native(lir16, drv), 0);
    assert_eq(run_wasm(lir16, drv), 0);
    assert_eq(run_wasm_relaxed(lir16, drv), 0);
    if tgt::host_isa() == tgt::axis_index("aarch64", true) && detect::has(cpu::Feature::Dotprod) {
        assert_eq(run_native_with(lir16, drv, DOT), 0);
    }
}

// The PINSRD and PINSRQ (66, a REX with W, 0F 3A 22) in x86-64 code `obj`.
const fn pinsr_counts(obj: &Vector<u8>) (u32, u32) {
    let mut d: u32 = 0;
    let mut q: u32 = 0;
    for k in 2..obj.len() - 2 {
        if obj[k] != 0x0F || obj[k + 1] != 0x3A || obj[k + 2] != 0x22 {
            continue;
        }
        let rex = (obj[k - 1] & 0xF0) == 0x40;
        let w = rex && (obj[k - 1] & 0x08) != 0;
        let p = if rex {
            obj[k - 2]
        } else {
            obj[k - 1]
        };
        d += (p == 0x66 && !w) as u32;
        q += (p == 0x66 && w) as u32;
    }
    return (d, q);
}

// x86-64 inserts a 4- or 8-byte integer lane into an xmm register with SSE4.1 (PINSRD, PINSRQ: 66 [REX]
// 0F 3A 22), not through memory; without SSE4.1 through memory (no 0F 3A 22). Both run the same.
@test
fn x86_inserts_integer_lanes_with_sse41() {
    let lir = "lir ptr 8\nsym @ins4 fn global\nsym @ins2 fn global\nfn @ins4\n  sig (ptr, ptr, i32, i32) -> void\nb0(v0: ptr, v1: ptr, v2: i32, v3: i32):\n  v4 = load.v4i32 v0 align 0\n  v5 = vinsert.1.v4i32 v4, v2\n  v6 = vinsert.3.v4i32 v5, v3\n  v7 = add.v4i32 v6, v4\n  store v7, v1 align 0\n  ret\nfn @ins2\n  sig (ptr, ptr, i64) -> void\nb0(v0: ptr, v1: ptr, v2: i64):\n  v3 = load.v2i64 v0 align 0\n  v4 = vinsert.1.v2i64 v3, v2\n  v5 = add.v2i64 v4, v3\n  store v5, v1 align 0\n  ret\n";
    let drv = "#include <stdint.h>\nvoid ins4(const uint32_t *, uint32_t *, uint32_t, uint32_t);\nvoid ins2(const uint64_t *, uint64_t *, uint64_t);\nint main(void) {\n  uint32_t a[4] = {1, 2, 3, 0x80000004u}, r[4];\n  ins4(a, r, 10, 0x7FFFFFFFu);\n  if (r[0] != 2 || r[1] != 12 || r[2] != 6 || r[3] != 0x00000003u) return 1;\n  uint64_t b[2] = {5, 0x8000000000000006u}, q[2];\n  ins2(b, q, 0x7FFFFFFFFFFFFFFFu);\n  if (q[0] != 10 || q[1] != 0x0000000000000005u) return 2;\n  return 0;\n}\n";
    let x64 = tgt::axis_index("x86_64", true);
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), x64, SSE41, &mut obj), "the SSE4.1 object");
    let (dw, qw) = pinsr_counts(&obj);
    assert(dw == 2 && qw == 1, format("PINSRD, PINSRQ: {} {}", dw, qw).as_str());
    let mut base = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), x64, 0, &mut base), "the SSE2 object");
    let (bd, bq) = pinsr_counts(&base);
    assert(bd + bq == 0, "no PINSR without SSE4.1");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_sse41(lir, drv), 0);
}

// The float lane operations the loop vectorizer makes of C's calls (`vop.abs`, `floor`, `ceil`, `trunc`,
// `min.num`, `max.num`, `fma`) equal the library's lane by lane through signed zeros, halves, infinities,
// subnormals and quiet and signaling NaNs; a minimum or maximum of a vector in one register equals the
// scalar call's bits (x86-64: the packed forms of its expansion; arm64: FMINNM and FMAXNM). x86-64
// computes them in registers with SSE2 and SSE4.1, AVX2 and FMA3, AVX-512.
@test
fn float_lane_operations_run() {
    let mut lir = String::from_str(
        "lir ptr 8\nsym @fminf fn global\nsym @fmaxf fn global\nsym @fmin fn global\nsym @fmax fn global\n",
    );
    let tys: [str; 6] = ["v4f32", "v8f32", "v16f32", "v2f64", "v4f64", "v8f64"];
    let nbs: [u32; 6] = [16, 32, 64, 16, 32, 64];
    // The bodies of vectors of at most 32 bytes, which x86-64 holds in registers with AVX2.
    let mut regs = String::from_str("lir ptr 8\n");
    for q in 0..6usize {
        let t = tys[q];
        let mut one = String::new();
        one.format_into(
            "sym @v_{} fn global\nfn @v_{}\n  sig (ptr, ptr, ptr, ptr) -> void\nb0(v0: ptr, v1: ptr, v2: ptr, v3: ptr):\n  v4 = load.{} v0 align 0\n  v5 = load.{} v1 align 0\n  v6 = load.{} v2 align 0\n  v7 = vop.abs.{} (v4)\n  v8 = vop.floor.{} (v4)\n  v9 = vop.ceil.{} (v4)\n  v10 = vop.trunc.{} (v4)\n  v11 = vop.min.num.{} (v4, v5)\n  v12 = vop.max.num.{} (v4, v5)\n  v13 = vop.fma.{} (v4, v5, v6)\n",
            t,
            t,
            t,
            t,
            t,
            t,
            t,
            t,
            t,
            t,
            t,
            t,
        );
        for k in 0..7u32 {
            one.format_into("  store v{}, v3+{} align 0\n", 7 + k, k * nbs[q]);
        }
        one.push_str("  ret\n");
        lir.push_str(&one);
        if nbs[q] <= 32 {
            regs.push_str(&one);
        }
    }
    let names: [str; 4] = ["fminf", "fmaxf", "fmin", "fmax"];
    for q in 0..4usize {
        let ft = if q < 2 {
            "f32"
        } else {
            "f64"
        };
        lir.format_into(
            "sym @s{} fn global\nfn @s{}\n  sig ({}, {}) -> {}\nb0(v0: {}, v1: {}):\n  v2 = call.{} @{}(v0, v1) : ({}, {}) -> {}\n  ret v2\n",
            names[q].slice(1, names[q].len()),
            names[q].slice(1, names[q].len()),
            ft,
            ft,
            ft,
            ft,
            ft,
            ft,
            names[q],
            ft,
            ft,
            ft,
        );
    }
    // x86-64's objects: ROUNDPS and ROUNDPD with SSE4.1, a packed unordered comparison (CMPPS 3, of C's
    // `fmin` and `fmax`) whose mask BLENDVPS and BLENDVPD take, and with AVX2 and FMA3 VBLENDVPS and
    // VBLENDVPD and no call of `fma` or `fmaf`.
    let x64 = tgt::axis_index("x86_64", true);
    let mut obj = Vector::<u8>::new();
    assert(object_of(&regs, tgt::axis_index("linux", false), x64, SSE41, &mut obj), "the x86-64 object");
    let mut rps = false;
    let mut rpd = false;
    let mut unord = false;
    let mut bps = false;
    let mut bpd = false;
    for x in 2..obj.len() - 4 {
        // 66, maybe a REX prefix, 0F 38 14 or 15.
        let o66 = obj[x - 1] == 0x66 || (obj[x - 1] & 0xF0) == 0x40 && obj[x - 2] == 0x66;
        bps = bps || o66 && obj[x] == 0x0F && obj[x + 1] == 0x38 && obj[x + 2] == 0x14;
        bpd = bpd || o66 && obj[x] == 0x0F && obj[x + 1] == 0x38 && obj[x + 2] == 0x15;
        rps = rps || obj[x] == 0x0F && obj[x + 1] == 0x3A && obj[x + 2] == 0x08;
        rpd = rpd || obj[x] == 0x0F && obj[x + 1] == 0x3A && obj[x + 2] == 0x09;
        // The byte before the opcode or its REX prefix: not F3 or F2 (CMPSS, CMPSD).
        let pre = if (obj[x - 1] & 0xF0) == 0x40 {
            obj[x - 2]
        } else {
            obj[x - 1]
        };
        unord = unord || pre != 0xF3 && pre != 0xF2 && obj[x] == 0x0F && obj[x + 1] == 0xC2 && obj[x + 3] == 0x03;
    }
    assert(rps && rpd && unord && bps && bpd, "packed roundings, comparisons and blends");
    let mut wide = Vector::<u8>::new();
    assert(object_of(&regs, tgt::axis_index("linux", false), x64, SSE41 | WIDE | FMA, &mut wide), "the AVX2 object");
    let mut calls = false;
    let mut vbps = false;
    let mut vbpd = false;
    for x in 0..wide.len() - 5 {
        // VEX's three-byte form (C4), the 0F3A map.
        let v3 = wide[x] == 0xC4 && (wide[x + 1] & 0x1F) == 3;
        vbps = vbps || v3 && wide[x + 3] == 0x4A;
        vbpd = vbpd || v3 && wide[x + 3] == 0x4B;
        calls = calls || wide[x] == b'f' && wide[x + 1] == b'm' && wide[x + 2] == b'a' && (wide[x + 3] == 0 || wide[x + 3] == b'f' && wide[x + 4] == 0);
    }
    assert(!calls && vbps && vbpd, "a fused multiply-add in registers calls nothing; the blends");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <math.h>
#include <string.h>
#include <stdint.h>
typedef void (*lanes_fn)(const void *, const void *, const void *, void *);
void v_v4f32(const void *, const void *, const void *, void *);
void v_v8f32(const void *, const void *, const void *, void *);
void v_v16f32(const void *, const void *, const void *, void *);
void v_v2f64(const void *, const void *, const void *, void *);
void v_v4f64(const void *, const void *, const void *, void *);
void v_v8f64(const void *, const void *, const void *, void *);
float sminf(float, float);
float smaxf(float, float);
double smin(double, double);
double smax(double, double);
static const uint32_t F[16] = {0x00000000u, 0x80000000u, 0x3F000000u, 0xBF000000u, 0x40200000u, 0xC0200000u, 0x3EFFFFFFu, 0x4B000001u, 0x7F800000u, 0xFF800000u, 0x7FC00000u, 0x7FA00000u, 0xFFC00001u, 0x00000001u, 0xC0700000u, 0x3FC00000u};
static const uint64_t D[16] = {0x0u, 0x8000000000000000u, 0x3FE0000000000000u, 0xBFE0000000000000u, 0x4004000000000000u, 0xC004000000000000u, 0x3FDFFFFFFFFFFFFFu, 0x4330000000000001u, 0x7FF0000000000000u, 0xFFF0000000000000u, 0x7FF8000000000000u, 0x7FF4000000000000u, 0xFFF8000000000001u, 0x1u, 0xC00E000000000000u, 0x3FF8000000000000u};
static int nan32(uint32_t x) { return (x & 0x7FFFFFFFu) > 0x7F800000u; }
static int nan64(uint64_t x) { return (x & 0x7FFFFFFFFFFFFFFFu) > 0x7FF0000000000000u; }
static uint32_t b32(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static uint64_t b64(double x) { uint64_t u; memcpy(&u, &x, 8); return u; }
static float f32v(uint32_t u) { float x; memcpy(&x, &u, 4); return x; }
static double f64v(uint64_t u) { double x; memcpy(&x, &u, 8); return x; }
/* Lanes of `n` floats; a minimum or maximum equals the scalar call's bits (`exact`), else a NaN may be any. */
static int check32(lanes_fn f, int n, int exact) {
  uint32_t a[16], b[16], c[16], o[7 * 16];
  for (int r = 0; r < 256; r++) {
    for (int k = 0; k < n; k++) { a[k] = F[(r + k) % 16]; b[k] = F[(r / 16 + k) % 16]; c[k] = F[(r * 7 + k) % 16]; }
    f(a, b, c, o);
    for (int k = 0; k < n; k++) {
      float x = f32v(a[k]), y = f32v(b[k]), z = f32v(c[k]);
      uint32_t lo = b32(sminf(x, y)), hi = b32(smaxf(x, y)), m = b32(fmaf(x, y, z));
      if (o[k] != b32(fabsf(x)) && !(nan32(o[k]) && nan32(a[k]))) return 1;
      if (o[n + k] != b32(floorf(x)) && !(nan32(o[n + k]) && nan32(a[k]))) return 2;
      if (o[2 * n + k] != b32(ceilf(x)) && !(nan32(o[2 * n + k]) && nan32(a[k]))) return 3;
      if (o[3 * n + k] != b32(truncf(x)) && !(nan32(o[3 * n + k]) && nan32(a[k]))) return 4;
      if (o[4 * n + k] != lo && (exact || !(nan32(o[4 * n + k]) && nan32(lo)))) return 5;
      if (o[5 * n + k] != hi && (exact || !(nan32(o[5 * n + k]) && nan32(hi)))) return 6;
      if (o[6 * n + k] != m && !(nan32(o[6 * n + k]) && nan32(m))) return 7;
    }
  }
  return 0;
}
static int check64(lanes_fn f, int n, int exact) {
  uint64_t a[8], b[8], c[8], o[7 * 8];
  for (int r = 0; r < 256; r++) {
    for (int k = 0; k < n; k++) { a[k] = D[(r + k) % 16]; b[k] = D[(r / 16 + k) % 16]; c[k] = D[(r * 7 + k) % 16]; }
    f(a, b, c, o);
    for (int k = 0; k < n; k++) {
      double x = f64v(a[k]), y = f64v(b[k]), z = f64v(c[k]);
      uint64_t lo = b64(smin(x, y)), hi = b64(smax(x, y)), m = b64(fma(x, y, z));
      if (o[k] != b64(fabs(x)) && !(nan64(o[k]) && nan64(a[k]))) return 1;
      if (o[n + k] != b64(floor(x)) && !(nan64(o[n + k]) && nan64(a[k]))) return 2;
      if (o[2 * n + k] != b64(ceil(x)) && !(nan64(o[2 * n + k]) && nan64(a[k]))) return 3;
      if (o[3 * n + k] != b64(trunc(x)) && !(nan64(o[3 * n + k]) && nan64(a[k]))) return 4;
      if (o[4 * n + k] != lo && (exact || !(nan64(o[4 * n + k]) && nan64(lo)))) return 5;
      if (o[5 * n + k] != hi && (exact || !(nan64(o[5 * n + k]) && nan64(hi)))) return 6;
      if (o[6 * n + k] != m && !(nan64(o[6 * n + k]) && nan64(m))) return 7;
    }
  }
  return 0;
}
/* wasm32's `fminf` is C code (musl's), which gives the second of two NaNs. */
#ifdef __wasm__
#define EXACT 0
#else
#define EXACT 1
#endif
int main(void) {
  int e;
  if ((e = check32(v_v4f32, 4, EXACT)) != 0) return e;
  if ((e = check64(v_v2f64, 2, EXACT)) != 0) return 10 + e;
  if ((e = check32(v_v8f32, 8, 0)) != 0) return 20 + e;
  if ((e = check64(v_v4f64, 4, 0)) != 0) return 30 + e;
  if ((e = check32(v_v16f32, 16, 0)) != 0) return 40 + e;
  if ((e = check64(v_v8f64, 8, 0)) != 0) return 50 + e;
  return 0;
}
)";
    assert_eq(run_native(&lir, drv), 0);
    assert_eq(run_sse41(&lir, drv), 0);
    assert_eq(run_fma(&lir, drv), 0);
    assert_eq(run_zmm(&lir, drv), 0);
    assert_eq(run_wasm(&lir, drv), 0);
}

// Vector extensions to lanes twice as wide, zero and sign (x86-64: SSE2's unpacking, SSE4.1's `pmovzx`
// and `pmovsx`).
@test
fn vector_extensions_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @vext fn global
fn @vext
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v8i8 v0 align 0
  v3 = zext.v8i16 v2
  v4 = sext.v8i16 v2
  store v3, v1+0 align 0
  store v4, v1+16 align 0
  v5 = load.v4i16 v0 align 0
  v6 = zext.v4i32 v5
  v7 = sext.v4i32 v5
  store v6, v1+32 align 0
  store v7, v1+48 align 0
  v8 = load.v2i32 v0 align 0
  v9 = zext.v2i64 v8
  v10 = sext.v2i64 v8
  store v9, v1+64 align 0
  store v10, v1+80 align 0
  ret
)";
    let drv = "#include <stdint.h>\n#include <string.h>\nvoid vext(const void *, void *);\n#define T(N, S, U, WS, WU, at) { S s[N]; U u[N]; WS ws[N]; WU wu[N]; memcpy(s, a, sizeof s); memcpy(u, a, sizeof u); memcpy(wu, o + at, sizeof wu); memcpy(ws, o + at + 16, sizeof ws); for (int i = 0; i < N; i++) { if (wu[i] != (WU)u[i]) return at / 32 * 2 + 1; if (ws[i] != (WS)s[i]) return at / 32 * 2 + 2; } }\nint main(void) {\n  unsigned char a[8], o[96];\n  for (int k = 0; k < 4; k++) {\n    for (int i = 0; i < 8; i++) a[i] = (unsigned char)(i * 89 + k * 61 + 200);\n    vext(a, o);\n    T(8, int8_t, uint8_t, int16_t, uint16_t, 0) T(4, int16_t, uint16_t, int32_t, uint32_t, 32) T(2, int32_t, uint32_t, int64_t, uint64_t, 64)\n  }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_sse41(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Products of 32-bit lanes in a register, wrapping, of signed and unsigned values, a square and operands
// a load gives: x86-64 SSE2 has no such product (`pmuludq` pairs, through the vector scratch registers
// the operands leave), AVX2 `vpmulld`.
@test
fn products_of_32_bit_lanes_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @mul4 fn global
fn @mul4
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v4i32 v0 align 2
  v4 = load.v4i32 v1 align 2
  v5 = mul.v4i32 v3, v4
  v6 = mul.v4i32 v5, v3
  v7 = mul.v4i32 v6, v6
  v8 = load.v4i32 v1 align 2
  v9 = mul.v4i32 v8, v7
  store v9, v2 align 2
  ret
)";
    let drv = "#include <stdint.h>\nvoid mul4(const uint32_t *, const uint32_t *, uint32_t *);\nint main(void) {\n  uint32_t a[4] = {3, 0xFFFFFFFFu, 0x80000001u, 123456789u};\n  uint32_t b[4] = {7, 0xFFFFFFFEu, 0x7FFFFFFFu, 987654321u};\n  uint32_t d[4];\n  mul4(a, b, d);\n  for (int k = 0; k < 4; k++) {\n    uint32_t e = a[k] * b[k] * a[k];\n    if (d[k] != b[k] * (e * e)) return k + 1;\n  }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wide(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A product of 32-bit lanes by a splat (a value from outside, a constant) under SSE2: the splat's odd lanes
// are its even ones, so only the other operand takes a `pshufd` (66 [REX] 0F 70 /r F5), one per product.
@test
fn products_of_32_bit_lanes_by_a_splat_run() {
    let lir = M"(lir ptr 8
sym @mulk fn global
fn @mulk
  sig (ptr, i32, ptr) -> void
b0(v0: ptr, v1: i32, v2: ptr):
  v3 = load.v4i32 v0 align 2
  v4 = splat.v4i32 v1
  v5 = mul.v4i32 v3, v4
  v6 = iconst.i32 12345
  v7 = splat.v4i32 v6
  v8 = mul.v4i32 v5, v7
  store v8, v2 align 2
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the x86-64 object",
    );
    let mut n: u32 = 0;
    for x in 0..obj.len() - 5 {
        // A REX prefix (40..4F) for xmm8 and above may follow 66.
        let r = ((obj[x + 1] & 0xF0) == 0x40) as usize;
        n += (obj[x] == 0x66 && obj[x + 1 + r] == 0x0F && obj[x + 2 + r] == 0x70 && obj[x + 4 + r] == 0xF5) as u32;
    }
    assert_eq(n, 2);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nvoid mulk(const uint32_t *, uint32_t, uint32_t *);\nint main(void) {\n  uint32_t a[4] = {3, 0xFFFFFFFFu, 0x80000001u, 123456789u};\n  uint32_t d[4];\n  mulk(a, 0x9E3779B9u, d);\n  for (int k = 0; k < 4; k++) if (d[k] != a[k] * 0x9E3779B9u * 12345u) return k + 1;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Bits of a vector in a register read as another vector type of its size (`bitcast`): the register
// stays, no memory; halves of 16-bit lanes interleaved with 0 read as 32-bit lanes (a widening).
@test
fn vector_bitcasts_in_registers_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @widen fn global
fn @widen
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v8i16 v0 align 1
  v3 = iconst.i16 0
  v4 = splat.v8i16 v3
  v5 = vziplo.v8i16 v2, v4
  v6 = bitcast.v4i32 v5
  v7 = vziphi.v8i16 v2, v4
  v8 = bitcast.v4i32 v7
  v9 = add.v4i32 v6, v8
  v10 = add.v4i32 v9, v6
  store v10, v1 align 2
  v11 = bitcast.v8i16 v10
  store v11, v1+16 align 1
  ret
)";
    let drv = "#include <stdint.h>\n#include <string.h>\nvoid widen(const uint16_t *, uint32_t *);\nint main(void) {\n  uint16_t a[8] = {1, 2, 65535, 4, 5, 60000, 7, 8};\n  uint32_t d[8];\n  widen(a, d);\n  for (int k = 0; k < 4; k++) if (d[k] != 2u * a[k] + a[k + 4]) return k + 1;\n  if (memcmp(d, d + 4, 16) != 0) return 5;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wide(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// The high halves of vector lanes' products (`mulhs`, `mulhu`; the lane sizes `Package.vec_mulh` names) run
// against the C driver's products of the lanes' extremes, -1, 0 and a sequence of both signs: on arm64
// lanes of 8, 16 and 32 bits in 8- and 16-byte registers and in 32-byte vectors in memory; on x86-64 those
// of 16 and 32 bits, in xmm registers with SSE2 and with SSE4.1, in ymm (AVX2) and zmm (AVX-512) ones, and
// lane by lane in memory.
@test
fn vector_high_products_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let x64 = tgt::host_isa() == tgt::axis_index("x86_64", true);
    // (signed, lane bits, lanes)
    let cases: [(bool, u32, u32); 12] = [
        (true, 8, 16),
        (false, 8, 16),
        (true, 16, 8),
        (false, 16, 8),
        (true, 32, 4),
        (false, 32, 4),
        (true, 8, 8),
        (false, 16, 4),
        (true, 32, 2),
        (true, 32, 8),
        (false, 16, 16),
        (false, 8, 32),
    ];
    let mut lir = String::from_str("lir ptr 8\n");
    let mut fns = String::new();
    let mut drv = String::from_str(
        "#include <stdint.h>\nstatic uint64_t s = 0x9E3779B97F4A7C15u;\nstatic uint64_t next(void) { s = s * 6364136223846793005u + 1442695040888963407u; return s >> 17; }\n",
    );
    let mut calls = String::new();
    for c in 0..12usize {
        let (sg, w, n) = unsafe cases[c];
        if x64 && w == 8 {
            continue; // no product of bytes
        }
        let vt = format("v{}i{}", n, w);
        let op = if sg {
            "mulhs"
        } else {
            "mulhu"
        };
        let al = (w / 8).trailing_zeros();
        lir.push_str(format("sym @h{} fn global\n", c).as_str());
        fns.push_str(
            format(
                "fn @h{}\n  sig (ptr, ptr, ptr) -> void\nb0(v0: ptr, v1: ptr, v2: ptr):\n  v3 = load.{} v1 align {}\n  v4 = load.{} v2 align {}\n  v5 = {}.{} v3, v4\n  store v5, v0 align {}\n  ret\n",
                c,
                vt,
                al,
                vt,
                al,
                op,
                vt,
                al,
            ).as_str(),
        );
        let ct = format(
            "{}int{}_t",
            if sg {
                ""
            } else {
                "u"
            },
            w,
        );
        let wide = if sg {
            "int64_t"
        } else {
            "uint64_t"
        };
        drv.push_str(
            format("void h{}({} *, const {} *, const {} *);\n", c, ct.as_str(), ct.as_str(), ct.as_str()).as_str(),
        );
        calls.push_str(
            format(
                "  for (int r = 0; r < 64; r++) {{\n    {} a[{}], b[{}], d[{}];\n    for (int k = 0; k < {}; k++) {{ a[k] = ({})next(); b[k] = ({})next(); }}\n    if (r == 0) {{\n      {} e[4] = {{ ({})((uint64_t)1 << {}), ({})~((uint64_t)1 << {}), ({})-1, 0 }};\n      {} f[4] = {{ e[0], e[0], ({})-1, e[1] }};\n      for (int k = 0; k < {} && k < 4; k++) {{ a[k] = e[k]; b[k] = f[k]; }}\n    }}\n    h{}(d, a, b);\n    for (int k = 0; k < {}; k++) if (d[k] != ({})((({})a[k] * ({})b[k]) >> {})) return {};\n  }}\n",
                ct.as_str(),
                n,
                n,
                n,
                n,
                ct.as_str(),
                ct.as_str(),
                ct.as_str(),
                ct.as_str(),
                w - 1,
                ct.as_str(),
                w - 1,
                ct.as_str(),
                ct.as_str(),
                ct.as_str(),
                n,
                c,
                n,
                ct.as_str(),
                wide,
                wide,
                w,
                c + 1,
            ).as_str(),
        );
    }
    lir.push_str(&fns);
    drv.push_str("int main(void) {\n");
    drv.push_str(&calls);
    drv.push_str("  return 0;\n}\n");
    assert_eq(run_native(&lir, &drv), 0);
    assert_eq(run_sse41(&lir, &drv), 0);
    assert_eq(run_wide(&lir, &drv), 0);
    assert_eq(run_zmm(&lir, &drv), 0);
}

// Lane quotients and remainders by constants as the optimizer gives them, their operands and constants in
// registers: high products by a wide constant or by a splat of a parameter (x86-64 multiplies the odd lanes
// by it unmoved), a sum with a lane shift by an immediate (arm64 USRA and SSRA, over a dying sum, a
// constant, a value read again after, or a loop's accumulator), a difference with a product (arm64 MLS,
// x86-64 `pmulld` with SSE4.1), constants of one repeated 2- or 4-byte element (arm64 DUP of the element).
@test
fn lane_divisions_by_constants_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @sdiv7 fn global
sym @udiv7 fn global
sym @urem10 fn global
sym @udiv3 fn global
sym @ssra fn global
sym @mulhs_by fn global
sym @usra_sum fn global
fn @sdiv7
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = wconst.v4i32 0x9249249392492493, 0x9249249392492493
  v3 = wconst.v4i32 0x200000002, 0x200000002
  v4 = wconst.v4i32 0x1f0000001f, 0x1f0000001f
  v5 = load.v4i32 v1 align 2
  v6 = mulhs.v4i32 v5, v2
  v7 = add.v4i32 v6, v5
  v8 = ashr.v4i32 v7, v3
  v9 = lshr.v4i32 v5, v4
  v10 = add.v4i32 v8, v9
  store v10, v0 align 2
  ret
fn @udiv7
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = wconst.v4i32 0x2492492524924925, 0x2492492524924925
  v3 = wconst.v4i32 0x100000001, 0x100000001
  v4 = wconst.v4i32 0x200000002, 0x200000002
  v5 = load.v4i32 v1 align 2
  v6 = mulhu.v4i32 v5, v2
  v7 = sub.v4i32 v5, v6
  v8 = lshr.v4i32 v7, v3
  v9 = add.v4i32 v8, v6
  v10 = lshr.v4i32 v9, v4
  store v10, v0 align 2
  ret
fn @urem10
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = wconst.v4i32 0xcccccccdcccccccd, 0xcccccccdcccccccd
  v3 = wconst.v4i32 0x300000003, 0x300000003
  v4 = wconst.v4i32 0xa0000000a, 0xa0000000a
  v5 = load.v4i32 v1 align 2
  v6 = mulhu.v4i32 v5, v2
  v7 = lshr.v4i32 v6, v3
  v8 = mul.v4i32 v7, v4
  v9 = sub.v4i32 v5, v8
  store v9, v0 align 2
  ret
fn @udiv3
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = wconst.v8i16 0xaaabaaabaaabaaab, 0xaaabaaabaaabaaab
  v3 = wconst.v8i16 0x1000100010001, 0x1000100010001
  v4 = wconst.v4i16 0x1234567812345678
  v5 = load.v8i16 v1 align 1
  v6 = mulhu.v8i16 v5, v2
  v7 = lshr.v8i16 v6, v3
  store v7, v0 align 1
  v8 = load.v4i16 v1+16 align 1
  v9 = add.v4i16 v8, v4
  store v9, v0+16 align 1
  ret
fn @ssra
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = wconst.v2i32 0x300000003
  v3 = wconst.v2i32 0x8765432187654321
  v4 = load.v2i32 v1 align 2
  v5 = load.v2i32 v1+8 align 2
  v6 = ashr.v2i32 v5, v2
  v7 = add.v2i32 v3, v6
  v8 = add.v2i32 v7, v4
  v9 = ashr.v2i32 v4, v2
  v10 = add.v2i32 v9, v5
  v11 = add.v2i32 v10, v5
  store v8, v0 align 2
  store v11, v0+8 align 2
  ret
fn @mulhs_by
  sig (ptr, ptr, i32) -> void
b0(v0: ptr, v1: ptr, v2: i32):
  v3 = splat.v4i32 v2
  v4 = load.v4i32 v1 align 2
  v5 = load.v4i32 v1+16 align 2
  v6 = mulhs.v4i32 v4, v3
  v7 = mulhu.v4i32 v5, v3
  v8 = add.v4i32 v6, v7
  store v8, v0 align 2
  ret
fn @usra_sum
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i32 0
  v4 = splat.v4i32 v3
  v5 = wconst.v4i32 0x500000005, 0x500000005
  v6 = iconst.i64 0
  v7 = iconst.i64 1
  jmp b1(v6, v4, v1)
b1(v8: i64, v9: v4i32, v10: ptr):
  v11 = icmp.ult v8, v2
  br v11, b2, b3
b2:
  v12 = load.v4i32 v10 align 2
  v13 = lshr.v4i32 v12, v5
  v14 = add.v4i32 v9, v13
  v15 = add.i64 v8, v7
  v16 = ptradd v10+16
  jmp b1(v15, v14, v16)
b3:
  store v9, v0 align 2
  ret
)";
    let drv = M"(#include <stdint.h>
void sdiv7(int32_t *, const int32_t *);
void udiv7(uint32_t *, const uint32_t *);
void urem10(uint32_t *, const uint32_t *);
void udiv3(uint16_t *, const uint16_t *);
void ssra(int32_t *, const int32_t *);
void mulhs_by(uint32_t *, const int32_t *, int32_t);
void usra_sum(uint32_t *, const uint32_t *, int64_t);
static uint64_t s = 0x9E3779B97F4A7C15u;
static uint32_t next(void) { s = s * 6364136223846793005u + 1442695040888963407u; return (uint32_t)(s >> 29); }
int main(void) {
  for (int r = 0; r < 256; r++) {
    uint32_t u[12];
    for (int k = 0; k < 12; k++) u[k] = next();
    if (r == 0) { u[0] = 0; u[1] = 0x7FFFFFFFu; u[2] = 0x80000000u; u[3] = 0xFFFFFFFFu; u[4] = 7; u[5] = 0xFFFFFFF9u; u[6] = 9; u[7] = 10; }
    const int32_t *a = (const int32_t *)u;
    int32_t q[4];
    uint32_t p[4];
    uint16_t h[12];
    sdiv7(q, a);
    for (int k = 0; k < 4; k++) if (q[k] != a[k] / 7) return 1;
    udiv7(p, u);
    for (int k = 0; k < 4; k++) if (p[k] != u[k] / 7) return 2;
    urem10(p, u);
    for (int k = 0; k < 4; k++) if (p[k] != u[k] % 10) return 3;
    const uint16_t *w = (const uint16_t *)u;
    udiv3(h, w);
    for (int k = 0; k < 8; k++) if (h[k] != w[k] / 3) return 4;
    const uint16_t c[4] = {0x5678, 0x1234, 0x5678, 0x1234};
    for (int k = 0; k < 4; k++) if (h[8 + k] != (uint16_t)(w[8 + k] + c[k])) return 5;
    ssra(q, a);
    for (int k = 0; k < 2; k++) {
      uint32_t e = 0x87654321u + (uint32_t)(a[2 + k] >> 3) + (uint32_t)a[k];
      if ((uint32_t)q[k] != e || (uint32_t)q[2 + k] != (uint32_t)(a[k] >> 3) + 2u * (uint32_t)a[2 + k]) return 6;
    }
    int32_t m = (int32_t)u[8];
    mulhs_by(p, a, m);
    for (int k = 0; k < 4; k++) {
      uint32_t hs = (uint32_t)(((int64_t)a[k] * m) >> 32), hu = (uint32_t)(((uint64_t)u[4 + k] * (uint32_t)m) >> 32);
      if (p[k] != hs + hu) return 7;
    }
    usra_sum(p, u, 3);
    for (int k = 0; k < 4; k++) if (p[k] != (u[k] >> 5) + (u[4 + k] >> 5) + (u[8 + k] >> 5)) return 8;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_sse41(lir, drv), 0);
    assert_eq(run_wide(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Saturating sums and differences, absolute differences and widening sums of integer lanes, as the loop
// vectorizer makes them: in registers (arm64 UQADD, UABD, UADDLP and UADALP; x86-64 PADDUS, PSUBUS and
// their `or`, PMAXS less PMINS or, bytes without SSE4.1, the difference negated where the second is
// greater, PSADBW of an absolute difference or of zeros, then PADDQ), each lane width and sign, a loop's
// accumulator, and 32- and 64-byte vectors (in registers with AVX2 and AVX-512, else lane by lane).
@test
fn lane_idioms_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @sat fn global
sym @absd fn global
sym @sums fn global
sym @sad_loop fn global
sym @wide32 fn global
sym @wide64 fn global
fn @sat
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v16i8 v1 align 0
  v4 = load.v16i8 v2 align 0
  v5 = vop.saturating_add.v16i8 (v3, v4)
  store v5, v0 align 0
  v6 = vop.saturating_add.s.v16i8 (v3, v4)
  store v6, v0+16 align 0
  v7 = vop.saturating_sub.v16i8 (v3, v4)
  store v7, v0+32 align 0
  v8 = vop.saturating_sub.s.v16i8 (v3, v4)
  store v8, v0+48 align 0
  v9 = load.v8i16 v1 align 1
  v10 = load.v8i16 v2 align 1
  v11 = vop.saturating_add.v8i16 (v9, v10)
  store v11, v0+64 align 1
  v12 = vop.saturating_add.s.v8i16 (v9, v10)
  store v12, v0+80 align 1
  v13 = vop.saturating_sub.v8i16 (v9, v10)
  store v13, v0+96 align 1
  v14 = vop.saturating_sub.s.v8i16 (v9, v10)
  store v14, v0+112 align 1
  ret
fn @absd
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v16i8 v1 align 0
  v4 = load.v16i8 v2 align 0
  v5 = vop.abs_diff.v16i8 (v3, v4)
  store v5, v0 align 0
  v6 = vop.abs_diff.s.v16i8 (v3, v4)
  store v6, v0+16 align 0
  v7 = load.v8i16 v1 align 1
  v8 = load.v8i16 v2 align 1
  v9 = vop.abs_diff.v8i16 (v7, v8)
  store v9, v0+32 align 1
  v10 = vop.abs_diff.s.v8i16 (v7, v8)
  store v10, v0+48 align 1
  ret
fn @sums
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v16i8 v1 align 0
  v4 = load.v2i64 v0 align 3
  v5 = vsumw.v2i64 v4, v3
  store v5, v0 align 3
  v6 = load.v4i32 v0+16 align 2
  v7 = vsumw.v4i32 v6, v3
  store v7, v0+16 align 2
  v8 = load.v8i16 v1 align 1
  v9 = load.v4i32 v0+32 align 2
  v10 = vsumw.v4i32 v9, v8
  store v10, v0+32 align 2
  v11 = load.v2i64 v0+48 align 3
  v12 = vsumw.v2i64 v11, v8
  store v12, v0+48 align 3
  v13 = load.v4i32 v1 align 2
  v14 = load.v2i64 v0+64 align 3
  v15 = vsumw.v2i64 v14, v13
  store v15, v0+64 align 3
  v16 = load.v16i8 v2 align 0
  v17 = vop.abs_diff.v16i8 (v3, v16)
  v18 = load.v2i64 v0+80 align 3
  v19 = vsumw.v2i64 v18, v17
  store v19, v0+80 align 3
  v20 = load.v8i16 v0+96 align 1
  v21 = vsumw.v8i16 v20, v3
  store v21, v0+96 align 1
  ret
fn @sad_loop
  sig (ptr, ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: ptr, v3: i64):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = load.v2i64 v0 align 3
  jmp b1(v4, v6, v1, v2)
b1(v7: i64, v8: v2i64, v9: ptr, v10: ptr):
  v11 = icmp.ult v7, v3
  br v11, b2, b3
b2:
  v12 = load.v16i8 v9 align 0
  v13 = load.v16i8 v10 align 0
  v14 = vop.abs_diff.v16i8 (v12, v13)
  v15 = vsumw.v2i64 v8, v14
  v16 = add.i64 v7, v5
  v17 = ptradd v9+16
  v18 = ptradd v10+16
  jmp b1(v16, v15, v17, v18)
b3:
  store v8, v0 align 3
  ret
fn @wide32
  sig (ptr, ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr, v3: ptr):
  v4 = load.v32i8 v1 align 0
  v5 = load.v32i8 v2 align 0
  v6 = vop.saturating_add.v32i8 (v4, v5)
  store v6, v0 align 0
  v7 = vop.abs_diff.v32i8 (v4, v5)
  store v7, v0+32 align 0
  v8 = vop.abs_diff.s.v32i8 (v4, v5)
  store v8, v0+64 align 0
  v9 = load.v4i64 v3 align 3
  v10 = vsumw.v4i64 v9, v7
  store v10, v3 align 3
  ret
fn @wide64
  sig (ptr, ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr, v3: ptr):
  v4 = load.v64i8 v1 align 0
  v5 = load.v64i8 v2 align 0
  v6 = vop.saturating_sub.v64i8 (v4, v5)
  store v6, v0 align 0
  v7 = vop.abs_diff.v64i8 (v4, v5)
  store v7, v0+64 align 0
  v8 = vop.abs_diff.s.v64i8 (v4, v5)
  store v8, v0+128 align 0
  v9 = load.v8i64 v3 align 3
  v10 = vsumw.v8i64 v9, v4
  store v10, v3 align 3
  ret
)";
    let drv = M"(#include <stdint.h>
#include <string.h>
void sat(uint8_t *, const uint8_t *, const uint8_t *);
void absd(uint8_t *, const uint8_t *, const uint8_t *);
void sums(uint8_t *, const uint8_t *, const uint8_t *);
void sad_loop(uint64_t *, const uint8_t *, const uint8_t *, int64_t);
void wide32(uint8_t *, const uint8_t *, const uint8_t *, uint64_t *);
void wide64(uint8_t *, const uint8_t *, const uint8_t *, uint64_t *);
static uint64_t s = 0x9E3779B97F4A7C15u;
static uint64_t next(void) { s = s * 6364136223846793005u + 1442695040888963407u; return s; }
static int64_t clamp(int64_t v, int64_t lo, int64_t hi) { return v < lo ? lo : v > hi ? hi : v; }
static uint64_t dist(int64_t x, int64_t y) { return (uint64_t)(x > y ? x - y : y - x); }
int main(void) {
  for (int r = 0; r < 64; r++) {
    uint8_t a[128], b[128], o[256];
    uint16_t a16[8], b16[8], o16[32];
    uint32_t a32[4], o32[12];
    uint64_t acc[16], o64[16];
    for (int k = 0; k < 128; k++) { a[k] = (uint8_t)(next() >> 56); b[k] = (uint8_t)(next() >> 56); }
    if (r == 0) for (int k = 0; k < 128; k++) { a[k] = (uint8_t)(k & 1 ? 0xFF : k * 2); b[k] = (uint8_t)(k & 2 ? 0x80 : 0x7F - k); }
    memcpy(a16, a, 16); memcpy(b16, b, 16); memcpy(a32, a, 16);
    sat(o, a, b);
    memcpy(o16, o + 64, 64);
    for (int k = 0; k < 16; k++) {
      if (o[k] != clamp(a[k] + b[k], 0, 255)) return 1;
      if ((int8_t)o[16 + k] != clamp((int8_t)a[k] + (int8_t)b[k], -128, 127)) return 2;
      if (o[32 + k] != clamp(a[k] - b[k], 0, 255)) return 3;
      if ((int8_t)o[48 + k] != clamp((int8_t)a[k] - (int8_t)b[k], -128, 127)) return 4;
    }
    for (int k = 0; k < 8; k++) {
      if (o16[k] != clamp(a16[k] + b16[k], 0, 65535)) return 5;
      if ((int16_t)o16[8 + k] != clamp((int16_t)a16[k] + (int16_t)b16[k], -32768, 32767)) return 6;
      if (o16[16 + k] != clamp(a16[k] - b16[k], 0, 65535)) return 7;
      if ((int16_t)o16[24 + k] != clamp((int16_t)a16[k] - (int16_t)b16[k], -32768, 32767)) return 8;
    }
    absd(o, a, b);
    memcpy(o16, o + 32, 32);
    for (int k = 0; k < 16; k++) {
      if (o[k] != dist(a[k], b[k])) return 9;
      if (o[16 + k] != (uint8_t)dist((int8_t)a[k], (int8_t)b[k])) return 10;
    }
    for (int k = 0; k < 8; k++) {
      if (o16[k] != dist(a16[k], b16[k])) return 11;
      if (o16[8 + k] != (uint16_t)dist((int16_t)a16[k], (int16_t)b16[k])) return 12;
    }
    for (int k = 0; k < 16; k++) acc[k] = next();
    memcpy(o, acc, 128);
    sums(o, a, b);
    memcpy(o64, o, 128);
    const uint32_t *acc32 = (const uint32_t *)acc;
    const uint16_t *acc16 = (const uint16_t *)acc;
    memcpy(o32, o + 16, 48);
    memcpy(o16, o + 96, 16);
    for (int k = 0; k < 2; k++) {
      uint64_t e = acc[k], f = acc[6 + k], g = acc[8 + k], h = acc[10 + k];
      for (int j = 0; j < 8; j++) { e += a[8 * k + j]; h += dist(a[8 * k + j], b[8 * k + j]); }
      for (int j = 0; j < 4; j++) f += a16[4 * k + j];
      for (int j = 0; j < 2; j++) g += a32[2 * k + j];
      if (o64[k] != e) return 13;
      if (o64[6 + k] != f) return 16;
      if (o64[8 + k] != g) return 17;
      if (o64[10 + k] != h) return 18;
    }
    for (int k = 0; k < 4; k++) {
      uint32_t e = acc32[4 + k] + a[4 * k] + a[4 * k + 1] + a[4 * k + 2] + a[4 * k + 3];
      uint32_t f = acc32[8 + k] + a16[2 * k] + a16[2 * k + 1];
      if (o32[k] != e) return 14;
      if (o32[4 + k] != f) return 15;
    }
    for (int k = 0; k < 8; k++) if (o16[k] != (uint16_t)(acc16[48 + k] + a[2 * k] + a[2 * k + 1])) return 19;
    uint64_t sl[2] = {acc[0], acc[1]};
    sad_loop(sl, a, b, 8);
    for (int k = 0; k < 2; k++) {
      uint64_t e = acc[k];
      for (int v = 0; v < 8; v++) for (int j = 0; j < 8; j++) e += dist(a[16 * v + 8 * k + j], b[16 * v + 8 * k + j]);
      if (sl[k] != e) return 20;
    }
    uint64_t w[8];
    memcpy(w, acc, 64);
    wide32(o, a, b, w);
    for (int k = 0; k < 32; k++) {
      if (o[k] != clamp(a[k] + b[k], 0, 255)) return 21;
      if (o[32 + k] != dist(a[k], b[k])) return 22;
      if (o[64 + k] != (uint8_t)dist((int8_t)a[k], (int8_t)b[k])) return 23;
    }
    for (int k = 0; k < 4; k++) {
      uint64_t e = acc[k];
      for (int j = 0; j < 8; j++) e += dist(a[8 * k + j], b[8 * k + j]);
      if (w[k] != e) return 24;
    }
    memcpy(w, acc, 64);
    wide64(o, a, b, w);
    for (int k = 0; k < 64; k++) {
      if (o[k] != clamp(a[k] - b[k], 0, 255)) return 25;
      if (o[64 + k] != dist(a[k], b[k])) return 26;
      if (o[128 + k] != (uint8_t)dist((int8_t)a[k], (int8_t)b[k])) return 27;
    }
    for (int k = 0; k < 8; k++) {
      uint64_t e = acc[k];
      for (int j = 0; j < 8; j++) e += a[8 * k + j];
      if (w[k] != e) return 28;
    }
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_sse41(lir, drv), 0);
    assert_eq(run_wide(lir, drv), 0);
    assert_eq(run_zmm(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A scalar float operation reads lane 0 of a vector in the vector's register: `@l0` adds lanes 0 and 1
// to `x` with no copy of lane 0 (arm64 `fmov s, s`, x86-64 `movaps`). `@m0` and `@m1` read lane 0 of an
// 8- and a 16-byte vector after a call, which leaves them in their slots: a vector register takes each
// back. They give the C results.
@test
fn scalar_float_operations_read_lane_0_in_the_vectors_register() {
    let one = M"(lir ptr 8
sym @l0 fn global
fn @l0
  sig (ptr, f32) -> f32
b0(v0: ptr, v1: f32):
  v2 = load.v4f32 v0 align 2
  v3 = vextract.0.f32 v2
  v4 = fadd.f32 v1, v3
  v5 = vextract.1.f32 v2
  v6 = fadd.f32 v4, v5
  ret v6
)";
    let lir = M"(lir ptr 8
sym @l0 fn global
sym @m0 fn global
sym @m1 fn global
sym @g fn global
fn @m0
  sig (ptr, f32) -> f32
b0(v0: ptr, v1: f32):
  v2 = load.v2f32 v0 align 2
  call @g() : () -> void
  v3 = vextract.0.f32 v2
  v4 = fadd.f32 v1, v3
  ret v4
fn @m1
  sig (ptr, f64) -> f64
b0(v0: ptr, v1: f64):
  v2 = load.v2f64 v0 align 3
  call @g() : () -> void
  v3 = vextract.0.f64 v2
  v4 = fmul.f64 v3, v1
  ret v4
fn @l0
  sig (ptr, f32) -> f32
b0(v0: ptr, v1: f32):
  v2 = load.v4f32 v0 align 2
  v3 = vextract.0.f32 v2
  v4 = fadd.f32 v1, v3
  v5 = vextract.1.f32 v2
  v6 = fadd.f32 v4, v5
  ret v6
)";
    let drv = M"(float l0(const float *, float);
float m0(const float *, float);
double m1(const double *, double);
void g(void) {}
int main(void) {
  static const float a[4] = {1.5f, 2.25f, 3.0f, 4.0f};
  static const double d[2] = {2.5, 7.0};
  return l0(a, 0.5f) != 4.25f || m0(a, 0.25f) != 1.75f || m1(d, 3.0) != 7.5;
}
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(one, tgt::axis_index("macos", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the arm64 object",
    );
    let mut w: usize = 0;
    // Each word: no FMOV (register) of a single.
    while w + 4 <= obj.len() {
        let x = obj[w] as u32 | obj[w + 1] as u32 << 8 | obj[w + 2] as u32 << 16 | obj[w + 3] as u32 << 24;
        assert((x & 0xFFFFFC00) != 0x1E204000, "an fmov");
        w += 4;
    }
    let mut xo = Vector::<u8>::new();
    assert(object_of(one, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut xo), "the object");
    assert(!movaps_rr(&xo), "a movaps");
    let mut xa = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut xa), "all");
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// A 16-byte vector of a System V aggregate passed in two 8-byte xmm halves is one `punpcklqdq` of them (66 0F
// 6C), and one stored to a result of two such halves gives the high one by `pshufd` (66 0F 70): no copy
// through the stack (`movdqu`, F3 0F 6F or 7F). It gives the C results.
@test
fn vectors_over_two_register_halves_stay_in_registers() {
    let lir = M"(lir ptr 8
sym @v4add fn global
fn @v4add
  layout l0 size 16 align 2 [0 f32, 4 f32, 8 f32, 12 f32]
  sig (l0, l0) -> l0
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v4f32 v0 align 2
  v4 = load.v4f32 v1 align 2
  v5 = fadd.v4f32 v3, v4
  store v5, v2 align 2
  ret
)";
    let drv = "typedef struct { float x, y, z, w; } V4;\nV4 v4add(V4, V4);\nint main(void) {\n  V4 a = {1, 2, 3, 4}, b = {10, 20, 30, 40};\n  V4 r = v4add(a, b);\n  return !(r.x == 11 && r.y == 22 && r.z == 33 && r.w == 44);\n}\n";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    let unpck: [u8; 3] = [0x66, 0x0F, 0x6C];
    let shuf: [u8; 3] = [0x66, 0x0F, 0x70];
    let ld: [u8; 3] = [0xF3, 0x0F, 0x6F];
    let st: [u8; 3] = [0xF3, 0x0F, 0x7F];
    assert(
        holds(&obj, unpck[0..3]) && holds(&obj, shuf[0..3]) && !holds(&obj, ld[0..3]) && !holds(&obj, st[0..3]),
        "the halves",
    );
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// x86-64 with AVX: a lane operation is the VEX form of three operands, no copy of its first operand (no
// `movaps`, 0F 28 with a register ModRM), and a vector load its one use reads second folds into it
// (`lv::FOLD_VLDOP`): `vaddps x, x, [m]` (C5, 58, a memory ModRM), 16 and 32 bytes.
@test
fn avx_lane_operations_take_three_operands_and_read_memory() {
    let lir = M"(lir ptr 8
sym @mix fn global
sym @mix8 fn global
fn @mix
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v4f32 v0 align 2
  v3 = load.v4f32 v1 align 2
  v4 = fadd.v4f32 v2, v3
  v5 = fmul.v4f32 v4, v2
  store v5, v0 align 2
  ret
fn @mix8
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v8f32 v0 align 2
  v3 = load.v8f32 v1 align 2
  v4 = fadd.v8f32 v2, v3
  v5 = fmul.v8f32 v4, v2
  store v5, v0 align 2
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), WIDE, &mut obj),
        "the object",
    );
    // A VEX prefix of map 0F (C5, or C4 with map 1): its L bit, opcode and ModRM's mod; 58 (vaddps) with a
    // memory operand, 59 (vmulps) with a register one.
    let mut mem = [0u32; 2];
    let mut mul = 0u32;
    let mut copies = false;
    for at in 0..obj.len() - 4 {
        let c4 = obj[at] == 0xC4 && (obj[at + 1] & 0x1F) == 1;
        if obj[at] == 0xC5 || c4 {
            let k = at + 1 + c4 as usize;
            if obj[k + 1] == 0x58 && obj[k + 2] >> 6 != 3 {
                mem[(obj[k] >> 2 & 1) as usize] += 1;
            }
            if obj[k + 1] == 0x59 && obj[k + 2] >> 6 == 3 {
                mul += 1;
            }
        }
        copies = copies || obj[at] == 0x0F && obj[at + 1] == 0x28 && obj[at + 2] >= 0xC0;
    }
    assert(mem[0] == 1 && mem[1] == 1 && mul == 2 && !copies, "the VEX forms");
}

// x86-64: `fabs`, `fabsf`, `round` and `roundf` read their masks from the body's constants, in any
// registers: `andpd`/`andps` with a rip-relative mask for the magnitudes, `orpd`/`orps` with the half below
// 0.5 for the roundings, no mask built in a register (`pcmpeqd`). They give the C library's results.
@test
fn float_magnitudes_and_roundings_read_their_masks() {
    let lir = M"(lir ptr 8
sym @fabs fn global
sym @fabsf fn global
sym @round fn global
sym @roundf fn global
sym @mag fn global
sym @magf fn global
sym @rnd fn global
sym @rndf fn global
fn @mag
  sig (f64, f64) -> f64
b0(v0: f64, v1: f64):
  v2 = call.f64 @fabs(v1) : (f64) -> f64
  v3 = fadd.f64 v0, v2
  ret v3
fn @magf
  sig (f32) -> f32
b0(v0: f32):
  v1 = call.f32 @fabsf(v0) : (f32) -> f32
  ret v1
fn @rnd
  sig (f64, f64) -> f64
b0(v0: f64, v1: f64):
  v2 = call.f64 @round(v1) : (f64) -> f64
  v3 = fsub.f64 v0, v2
  ret v3
fn @rndf
  sig (f32) -> f32
b0(v0: f32):
  v1 = call.f32 @roundf(v0) : (f32) -> f32
  ret v1
)";
    let drv = "#include <math.h>\ndouble mag(double, double);\nfloat magf(float);\ndouble rnd(double, double);\nfloat rndf(float);\nint main(void) {\n  double v[8] = {0.5, -0.5, 1.5, -2.5, 0.49999999999999994, -0.0, 4503599627370497.0, -7.25};\n  for (int i = 0; i < 8; i++) {\n    double x = v[i];\n    float f = (float)x;\n    if (mag(1.0, x) != 1.0 + fabs(x) || magf(f) != fabsf(f)) return 1;\n    if (rnd(1.0, x) != 1.0 - round(x) || rndf(f) != roundf(f)) return 2;\n  }\n  return 0;\n}\n";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), SSE41, &mut obj),
        "the object",
    );
    // Each `and` (0F 54) or `or` (0F 56) of a rip-relative operand (ModRM 00 reg 101), each `pcmpeqd`
    // (0F 76).
    let mut ands = 0u32;
    let mut ors = 0u32;
    let mut ones = 0u32;
    for at in 0..obj.len() - 2 {
        let rip = (obj[at + 2] & 0xC7) == 0x05;
        ands += (obj[at] == 0x0F && obj[at + 1] == 0x54 && rip) as u32;
        ors += (obj[at] == 0x0F && obj[at + 1] == 0x56 && rip) as u32;
        ones += (obj[at] == 0x0F && obj[at + 1] == 0x76) as u32;
    }
    assert(ands == 2 && ors == 2 && ones == 0, "the masks");
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// The halves of a 16-byte vector in registers (arm64: the low one its register's D view, copied when the
// vector lives on; the high one by `ext`), and lane 0 of a float vector as its register's scalar view: a
// float tree sum of four lanes, as `reduce_add_tree` gives it.
@test
fn vector_halves_and_low_lanes_run() {
    let lir = M"(lir ptr 8
sym @halves fn global
fn @halves
  sig (ptr, ptr) -> f32
b0(v0: ptr, v1: ptr):
  v2 = load.v4f32 v0 align 2
  v3 = vop.low_half.v2f32 (v2)
  v4 = vop.high_half.v2f32 (v2)
  v5 = fadd.v2f32 v3, v4
  store v5, v1 align 2
  v6 = load.v4i32 v0+16 align 2
  v7 = vop.high_half.v2i32 (v6)
  store v7, v1+8 align 2
  v8 = vop.low_half.v2i32 (v6)
  store v8, v1+16 align 2
  v9 = vextract.0.f32 v5
  v10 = vextract.1.f32 v5
  v11 = fadd.f32 v9, v10
  ret v11
)";
    let drv = M"(#include <stdint.h>
#include <string.h>
float halves(const void *, void *);
int main(void) {
  float f[4] = {1.5f, -20, 300.25f, 4000};
  int32_t w[4] = {7, -8, 9, -10};
  unsigned char in[32], o[24];
  memcpy(in, f, 16);
  memcpy(in + 16, w, 16);
  float r = halves(in, o);
  float s[2]; int32_t h[2], l[2];
  memcpy(s, o, 8); memcpy(h, o + 8, 8); memcpy(l, o + 16, 8);
  if (s[0] != f[0] + f[2] || s[1] != f[1] + f[3]) return 1;
  if (h[0] != w[2] || h[1] != w[3] || l[0] != w[0] || l[1] != w[1]) return 2;
  if (r != (f[0] + f[2]) + (f[1] + f[3])) return 3;
  return 0;
}
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the x86-64 object",
    );
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// x86-64 counts the leading zeros of 4- and 8-byte lanes in registers with AVX-512 CD and VL (VPLZCNTD,
// VPLZCNTQ: EVEX 0F38 44, its W bit for 8-byte lanes) at each vector length, else lane by lane; and the
// scalar count with LZCNT (F3 0F BD) where the processor has it, else BSR (0F BD). Each lane as the scalar.
@test
fn x86_counts_leading_zeros_of_lanes_with_avx512() {
    let lir = M"(lir ptr 8
sym @lz fn global
fn @lz
  sig (ptr, ptr) -> i32
b0(v0: ptr, v1: ptr):
  v2 = load.v4i32 v0 align 0
  v3 = vop.leading_zeros.v4i32 (v2)
  store v3, v1 align 0
  v4 = load.v2i64 v0 align 0
  v5 = vop.leading_zeros.v2i64 (v4)
  store v5, v1+16 align 0
  v6 = load.v16i32 v0 align 0
  v7 = vop.leading_zeros.v16i32 (v6)
  store v7, v1+32 align 0
  v8 = load.i32 v0+4 align 2
  v9 = clz.i32 v8
  ret v9
)";
    let drv = M"(#include <stdint.h>
#include <string.h>
int lz(const void *, void *);
static int c32(uint32_t x) { return x ? __builtin_clz(x) : 32; }
static int c64(uint64_t x) { return x ? __builtin_clzll(x) : 64; }
int main(void) {
  uint32_t in[16], o[24]; uint64_t w[2], q[2];
  for (int k = 0; k < 16; k++) in[k] = k == 1 ? 0 : 0x80000000u >> (k * 3 % 31);
  int r = lz(in, o);
  if (r != 32) return 1;
  for (int k = 0; k < 4; k++) if (o[k] != (uint32_t)c32(in[k])) return 2 + k;
  memcpy(w, in, 16); memcpy(q, o + 4, 16);
  for (int k = 0; k < 2; k++) if (q[k] != (uint64_t)c64(w[k])) return 6 + k;
  for (int k = 0; k < 16; k++) if (o[8 + k] != (uint32_t)c32(in[k])) return 8 + k;
  return 0;
}
)";
    let x64 = tgt::axis_index("x86_64", true);
    let linux = tgt::axis_index("linux", false);
    let mut obj = Vector::<u8>::new();
    for z in 0..2u32 {
        let opts = if z == 1 {
            Z512 | LZCNT
        } else {
            0u32
        };
        assert(object_of(lir, linux, x64, opts, &mut obj), "the x86-64 object");
        let mut ev: u32 = 0;
        let mut lzc: u32 = 0;
        let mut bsr: u32 = 0;
        for k in 5..obj.len() {
            // EVEX P0 with map 2, then the opcode 44 and a register-direct ModRM.
            ev += (obj[k - 5] == 0x62 && (obj[k - 4] & 3) == 2 && obj[k - 1] == 0x44 && (obj[k] & 0xC0) == 0xC0) as u32;
            let p = if (obj[k - 3] & 0xF0) == 0x40 {
                obj[k - 4]
            } else {
                obj[k - 3]
            };
            lzc += (obj[k - 2] == 0x0F && obj[k - 1] == 0xBD && p == 0xF3) as u32;
            bsr += (obj[k - 2] == 0x0F && obj[k - 1] == 0xBD && p != 0xF3) as u32;
        }
        let want = if z == 1 {
            ev == 3 && lzc == 1 && bsr == 0
        } else {
            ev == 0 && lzc == 0 && bsr >= 1
        };
        assert(want, format("AVX-512 {}: VPLZCNT, LZCNT, BSR: {} {} {}", z, ev, lzc, bsr).as_str());
    }
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_zmm(lir, drv), 0);
}

// Lane-wise arithmetic of 16-, 32- and 64-byte vectors of every lane type, splats and vector constants
// (zero, all ones, one word repeated, several words): each result's bits against C's, integers wrapping.
// With 32-byte vectors in ymm registers too (`run_wide`), and 64-byte ones in zmm registers (`run_zmm`).
@test
fn vector_arithmetic_of_every_width_runs() {
    let names: []str = [
        "v16i8",
        "v8i16",
        "v4i32",
        "v2i64",
        "v4f32",
        "v2f64",
        "v32i8",
        "v16i16",
        "v8i32",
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
    let lty: []str = [
        "i8",
        "i16",
        "i32",
        "i64",
        "f32",
        "f64",
        "i8",
        "i16",
        "i32",
        "i64",
        "f32",
        "f64",
        "i8",
        "i16",
        "i32",
        "i64",
        "f32",
        "f64",
    ];
    let cty: []str = [
        "uint8_t",
        "uint16_t",
        "uint32_t",
        "uint64_t",
        "float",
        "double",
        "uint8_t",
        "uint16_t",
        "uint32_t",
        "uint64_t",
        "float",
        "double",
        "uint8_t",
        "uint16_t",
        "uint32_t",
        "uint64_t",
        "float",
        "double",
    ];
    let nl: []u32 = [16, 8, 4, 2, 4, 2, 32, 16, 8, 4, 8, 4, 64, 32, 16, 8, 16, 8];
    let iops: []str = ["add", "sub", "mul", "and", "or", "xor", "neg", "not"];
    let icx: []str = [
        "a[i] + b[i]",
        "a[i] - b[i]",
        "a[i] * b[i]",
        "a[i] & b[i]",
        "a[i] | b[i]",
        "a[i] ^ b[i]",
        "0 - a[i]",
        "~a[i]",
    ];
    let fops: []str = ["fadd", "fsub", "fmul", "fdiv", "fneg"];
    let fcx: []str = ["a[i] + b[i]", "a[i] - b[i]", "a[i] * b[i]", "a[i] / b[i]", "-a[i]"];
    let mut lir = String::from_str("lir ptr 8\n");
    let mut drv = String::from_str("#include <stdint.h>\n#include <string.h>\n");
    let mut body = String::from_str("int main(void) {\n  int r = 0;\n");
    let mut nf: u32 = 0;
    for k in 0..names.len() {
        let fl = lty[k] == "f32" || lty[k] == "f64";
        body.format_into(
            "  {{\n    {} a[64], b[64], o[64], e[64];\n    for (int i = 0; i < 64; i++) {{ a[i] = ({})(i * 37 - 100); b[i] = ({})(i * 53 + 7); }}\n",
            cty[k],
            cty[k],
            cty[k],
        );
        let n = if fl {
            fops.len()
        } else {
            iops.len()
        };
        for o in 0..n {
            let (op, cx) = if fl {
                (fops[o], fcx[o])
            } else {
                (iops[o], icx[o])
            };
            let un = op == "neg" || op == "not" || op == "fneg";
            lir.format_into(
                "sym @a{} fn global\nfn @a{}\n  sig (ptr, ptr, ptr) -> void\nb0(v0: ptr, v1: ptr, v2: ptr):\n  v3 = load.{} v1 align 0\n  v4 = load.{} v2 align 0\n",
                nf,
                nf,
                names[k],
                names[k],
            );
            if un {
                lir.format_into("  v5 = {}.{} v3\n", op, names[k]);
            } else {
                lir.format_into("  v5 = {}.{} v3, v4\n", op, names[k]);
            }
            lir.push_str("  store v5, v0 align 0\n  ret\n");
            drv.format_into("void a{}(void *, const void *, const void *);\n", nf);
            body.format_into(
                "    a{}(o, a, b); for (int i = 0; i < {}; i++) {{ e[i] = ({})({}); if (memcmp(&o[i], &e[i], sizeof o[i]) != 0) r = {}; }}\n",
                nf,
                nl[k],
                cty[k],
                cx,
                nf + 1,
            );
            nf += 1;
        }
        // A splat of the scalar argument.
        lir.format_into(
            "sym @p{} fn global\nfn @p{}\n  sig (ptr, {}) -> void\nb0(v0: ptr, v1: {}):\n  v2 = splat.{} v1\n  store v2, v0 align 0\n  ret\n",
            k,
            k,
            lty[k],
            lty[k],
            names[k],
        );
        drv.format_into("void p{}(void *, {});\n", k, cty[k]);
        body.format_into(
            "    p{}(o, a[5]); for (int i = 0; i < {}; i++) if (memcmp(&o[i], &a[5], sizeof o[i]) != 0) r = {};\n  }}\n",
            k,
            nl[k],
            500 + k,
        );
    }
    // Vector constants: zero, all ones, one word repeated, four words (eight for 64 bytes: the four twice).
    let words: []str = [
        "0x0, 0x0, 0x0, 0x0",
        "0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff",
        "0x123456789abcdef0, 0x123456789abcdef0, 0x123456789abcdef0, 0x123456789abcdef0",
        "0x1, 0x8000000000000000, 0x7f7f7f7f7f7f7f7f, 0xfedcba9876543210",
    ];
    let cwords: []str = [
        "0, 0, 0, 0",
        "~0ull, ~0ull, ~0ull, ~0ull",
        "0x123456789ABCDEF0ull, 0x123456789ABCDEF0ull, 0x123456789ABCDEF0ull, 0x123456789ABCDEF0ull",
        "1, 0x8000000000000000ull, 0x7F7F7F7F7F7F7F7Full, 0xFEDCBA9876543210ull",
    ];
    for c in 0..words.len() {
        for wide in 0..3usize {
            let (ty, nw, w) = if wide == 2 {
                ("v16i32", 8u32, format("{}, {}", words[c], words[c]))
            } else if wide == 1 {
                ("v8i32", 4u32, String::from_str(words[c]))
            } else {
                // The first two words of the four.
                let s = words[c];
                let cut = s.find(", ");
                let rest = s.slice(cut as usize + 2, s.len());
                let cut2 = rest.find(", ");
                ("v4i32", 2u32, String::from_str(s.slice(0, cut as usize + 2 + cut2 as usize)))
            };
            lir.format_into(
                "sym @w{} fn global\nfn @w{}\n  sig (ptr) -> void\nb0(v0: ptr):\n  v1 = wconst.{} {}\n  store v1, v0 align 0\n  ret\n",
                3 * c + wide,
                3 * c + wide,
                ty,
                w.as_str(),
            );
            drv.format_into("void w{}(void *);\n", 3 * c + wide);
            body.format_into(
                "  {{ uint64_t e[8] = {{{}, {}}}, o[8]; w{}(o); if (memcmp(o, e, {}) != 0) r = {}; }}\n",
                cwords[c],
                cwords[c],
                3 * c + wide,
                8 * nw,
                700 + 3 * c + wide,
            );
        }
    }
    body.push_str("  return r;\n}\n");
    drv.push_str(&body);
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    let lin = tgt::axis_index("linux", false);
    let win = tgt::axis_index("windows", false);
    assert(object_of(&lir, lin, x64, 0, &mut obj), "the System V object");
    assert(object_of(&lir, win, x64, 0, &mut obj), "the Microsoft x64 object");
    assert(object_of(&lir, lin, x64, WIDE, &mut obj), "the AVX2 object");
    assert(object_of(&lir, win, x64, WIDE, &mut obj), "the Microsoft x64 AVX2 object");
    assert(object_of(&lir, lin, x64, Z512, &mut obj), "the AVX-512 object");
    assert(object_of(&lir, win, x64, Z512, &mut obj), "the Microsoft x64 AVX-512 object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_native(&lir, &drv), 0);
    assert_eq(run_wide(&lir, &drv), 0);
    assert_eq(run_zmm(&lir, &drv), 0);
    assert_eq(run_wasm(&lir, &drv), 0);
}

// binary16 conversions (`htof`, `ftoh`) and arithmetic (an `fadd`, `fsub`, `fmul` or `fdiv` between them,
// in binary16 on macOS arm64) against the C compiler's `_Float16`: every encoding widened, every finite
// one's value, its midpoints to its neighbours and the floats next to those rounded, and pseudo-random pairs
// combined, NaNs alike as NaNs. A C compiler without `_Float16`, or an x86-64 processor without F16C, runs
// nothing. The x86-64 objects build on every host.
@test
fn binary16_conversions_and_arithmetic_run() {
    let lir = M"(lir ptr 8
sym @h2f fn global
sym @f2h fn global
sym @hop fn global
fn @h2f
  sig (i16) -> f32
b0(v0: i16):
  v1 = htof.f32 v0
  ret v1
fn @f2h
  sig (f32) -> i16
b0(v0: f32):
  v1 = ftoh.i16 v0
  ret v1
fn @hop
  sig (i16, i16, i32) -> i16
b0(v0: i16, v1: i16, v2: i32):
  v3 = htof.f32 v0
  v4 = htof.f32 v1
  v5 = fadd.f32 v3, v4
  v6 = ftoh.i16 v5
  v7 = fsub.f32 v3, v4
  v8 = ftoh.i16 v7
  v9 = fmul.f32 v3, v4
  v10 = ftoh.i16 v9
  v11 = fdiv.f32 v3, v4
  v12 = ftoh.i16 v11
  v13 = iconst.i32 1
  v14 = iconst.i32 2
  v15 = iconst.i32 3
  v16 = icmp.eq v2, v13
  v17 = icmp.eq v2, v14
  v18 = icmp.eq v2, v15
  v19 = select.i16 v16, v8, v6
  v20 = select.i16 v17, v10, v19
  v21 = select.i16 v18, v12, v20
  ret v21
)";
    let drv = M"(#include <stdint.h>
#include <string.h>
#include <stdio.h>
float h2f(uint16_t);
uint16_t f2h(float);
uint16_t hop(uint16_t, uint16_t, int32_t);
#ifdef __FLT16_MANT_DIG__
static uint32_t fbits(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
static float hval(uint16_t h) { _Float16 v; memcpy(&v, &h, 2); return (float)v; }
static uint16_t hround(float f) { _Float16 v = (_Float16)f; uint16_t h; memcpy(&h, &v, 2); return h; }
static int hnan(uint16_t h) { return (h & 0x7FFF) > 0x7C00; }
static int same(uint16_t got, uint16_t want) { return got == want || hnan(got) && hnan(want); }
static float fnext(float f, int up) { uint32_t u = fbits(f); u = up ? u + 1 : u - 1; memcpy(&f, &u, 4); return f; }
#endif
int main(void) {
#ifndef __FLT16_MANT_DIG__
  return 0;
#else
#if defined(__x86_64__)
  if (!__builtin_cpu_supports("f16c")) return 0;
#endif
  for (uint32_t h = 0; h < 65536; h++) {
    float want = hval((uint16_t)h), got = h2f((uint16_t)h);
    if (want != want ? got == got : fbits(got) != fbits(want)) { printf("h2f %x\n", h); return 1; }
    if ((h & 0x7C00) == 0x7C00) continue;
    float lo = want, hi = hval((uint16_t)(h + 1));
    if ((h & 0x7FFF) == 0x7BFF) hi = 65536.0f;
    float mid = (lo + hi) / 2;
    float probes[5] = {lo, mid, fnext(mid, 0), fnext(mid, 1), (lo + mid) / 2};
    for (int k = 0; k < 5; k++) {
      if (!same(f2h(probes[k]), hround(probes[k]))) { printf("f2h %x %d\n", h, k); return 2; }
    }
  }
  uint32_t s = 12345;
  for (int n = 0; n < 200000; n++) {
    s = s * 1103515245u + 12345u;
    uint16_t a = (uint16_t)(s >> 8);
    s = s * 1103515245u + 12345u;
    uint16_t b = (uint16_t)(s >> 8);
    float x = hval(a), y = hval(b);
    uint16_t want[4] = {hround(x + y), hround(x - y), hround(x * y), hround(x / y)};
    for (int k = 0; k < 4; k++) {
      if (!same(hop(a, b, k), want[k])) { printf("hop %x %x %d\n", a, b, k); return 3; }
    }
  }
  return 0;
#endif
}
)";
    let x64 = tgt::axis_index("x86_64", true);
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), x64, HALF, &mut obj), "the System V object");
    assert(object_of(lir, tgt::axis_index("windows", false), x64, HALF, &mut obj), "the Microsoft x64 object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_native_with(lir, drv, HALF), 0);
}

// A signed lane maximum or minimum against zero, either side (x86-64 before SSE4.1: the other operand
// under its compare mask): 32-bit and 8-bit lanes, the extremes too.
@test
fn signed_lane_extremes_against_zero() {
    let lir = M"(lir ptr 8
sym @clamp fn global
fn @clamp
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v4i32 v1 align 2
  v3 = wconst.v4i32 0x0, 0x0
  v4 = vop.max.s.v4i32 (v2, v3)
  store v4, v0 align 2
  v5 = vop.min.s.v4i32 (v3, v2)
  store v5, v0+16 align 2
  v6 = load.v16i8 v1+16 align 0
  v7 = wconst.v16i8 0x0, 0x0
  v8 = vop.max.s.v16i8 (v7, v6)
  store v8, v0+32 align 0
  v9 = vop.min.s.v16i8 (v6, v7)
  store v9, v0+48 align 0
  ret
)";
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\n#include <string.h>\nvoid clamp(uint8_t *, const uint8_t *);\nint main(void) {\n  int32_t w[4] = {5, -7, 0, -2147483647 - 1};\n  int8_t b[16] = {1, -1, 0, 127, -128, 3, -3, 9, -9, 64, -64, 2, -2, 100, -100, 0};\n  uint8_t in[32], out[64];\n  memcpy(in, w, 16);\n  memcpy(in + 16, b, 16);\n  clamp(out, in);\n  int32_t mx[4], mn[4];\n  int8_t bx[16], bn[16];\n  memcpy(mx, out, 16);\n  memcpy(mn, out + 16, 16);\n  memcpy(bx, out + 32, 16);\n  memcpy(bn, out + 48, 16);\n  for (int i = 0; i < 4; i++) if (mx[i] != (w[i] > 0 ? w[i] : 0) || mn[i] != (w[i] < 0 ? w[i] : 0)) return 1 + i;\n  for (int i = 0; i < 16; i++) if (bx[i] != (b[i] > 0 ? b[i] : 0) || bn[i] != (b[i] < 0 ? b[i] : 0)) return 10 + i;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// C's `fmin`/`fmax` of lanes against a constant with no NaN and no zero lane (one MINPS/MAXPS on
// x86-64, the constant either side): a NaN lane gives the constant, every other lane the lesser or
// greater, zeros and infinities too.
@test
fn lane_fmin_and_fmax_of_an_ordinary_constant() {
    let lir = M"(lir ptr 8
sym @vmin fn global
sym @vmax fn global
fn @vmin
  sig (ptr) -> void
b0(v0: ptr):
  v1 = load.v4f32 v0 align 2
  v2 = wconst.v4f32 0xc040000040200000, 0x7149f2ca42c80000
  v3 = vop.min.num.v4f32 (v1, v2)
  store v3, v0 align 2
  ret
fn @vmax
  sig (ptr) -> void
b0(v0: ptr):
  v1 = load.v2f64 v0 align 3
  v2 = wconst.v2f64 0xc004000000000000, 0x4059000000000000
  v3 = vop.max.num.v2f64 (v2, v1)
  store v3, v0 align 3
  ret
)";
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <string.h>\nvoid vmin(float *);\nvoid vmax(double *);\nint main(void) {\n  float k[4] = {2.5f, -3.0f, 100.0f, 1e30f};\n  float inf = 1.0f / 0.0f, nan = 0.0f / 0.0f;\n  float in[3][4] = {{nan, -0.0f, 200.0f, -inf}, {1.0f, nan, inf, 1e31f}, {-0.0f, 0.0f, 99.0f, nan}};\n  for (int r = 0; r < 3; r++) {\n    float v[4], w[4];\n    memcpy(v, in[r], sizeof v);\n    vmin(v);\n    for (int i = 0; i < 4; i++) w[i] = in[r][i] != in[r][i] ? k[i] : in[r][i] < k[i] ? in[r][i] : k[i];\n    if (memcmp(v, w, sizeof v) != 0) return 1 + r;\n  }\n  double c[2] = {-2.5, 100.0};\n  double dn = 0.0 / 0.0, din = 1.0 / 0.0;\n  double dd[3][2] = {{dn, -0.0}, {din, dn}, {-din, 100.0}};\n  for (int r = 0; r < 3; r++) {\n    double v[2], w[2];\n    memcpy(v, dd[r], sizeof v);\n    vmax(v);\n    for (int i = 0; i < 2; i++) w[i] = dd[r][i] != dd[r][i] ? c[i] : dd[r][i] > c[i] ? dd[r][i] : c[i];\n    if (memcmp(v, w, sizeof v) != 0) return 4 + r;\n  }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// Sums, minimums, maximums, `and`s, `or`s and `xor`s of a vector's integer lanes (arm64: `addv`, `addp`,
// `smaxv`, `uminv` and the like in v registers; x86-64: halves combined in xmm registers,
// `reduce_halves`): lanes of 1, 2, 4 and 8 bytes, signed and unsigned.
@test
fn vector_reductions_in_registers_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @reds fn global
fn @reds
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v4i32 v0 align 2
  v3 = vop.reduce_add.i32 (v2)
  v4 = vop.reduce_max.s.i32 (v2)
  v5 = vop.reduce_min.i32 (v2)
  v6 = load.v16i8 v0 align 0
  v7 = vop.reduce_add.i8 (v6)
  v8 = vop.reduce_min.s.i8 (v6)
  v9 = vop.reduce_max.i8 (v6)
  v10 = load.v8i16 v0 align 1
  v11 = vop.reduce_add.i16 (v10)
  v12 = load.v2i64 v0 align 3
  v13 = vop.reduce_add.i64 (v12)
  v14 = load.v2i32 v0 align 2
  v15 = vop.reduce_add.i32 (v14)
  v16 = vop.reduce_max.s.i32 (v14)
  v17 = vop.reduce_and.i32 (v2)
  v18 = vop.reduce_or.i8 (v6)
  v19 = vop.reduce_xor.i16 (v10)
  v20 = vop.reduce_xor.i64 (v12)
  store v17, v1+40 align 2
  store v18, v1+44 align 0
  store v19, v1+46 align 1
  store v20, v1+48 align 3
  store v3, v1 align 2
  store v4, v1+4 align 2
  store v5, v1+8 align 2
  store v7, v1+12 align 0
  store v8, v1+13 align 0
  store v9, v1+14 align 0
  store v11, v1+16 align 1
  store v13, v1+24 align 3
  store v15, v1+32 align 2
  store v16, v1+36 align 2
  ret
)";
    let drv = "#include <stdint.h>\n#include <string.h>\nvoid reds(const void *, void *);\nint main(void) {\n  int32_t w[4] = {7, -3, 100, -40};\n  unsigned char o[56];\n  reds(w, o);\n  int32_t s, mx, mn; int8_t bs, bmn; uint8_t bmx; int16_t hs; int64_t ds; int32_t ps, pm;\n  memcpy(&s, o, 4); memcpy(&mx, o + 4, 4); memcpy(&mn, o + 8, 4);\n  memcpy(&bs, o + 12, 1); memcpy(&bmn, o + 13, 1); memcpy(&bmx, o + 14, 1);\n  memcpy(&hs, o + 16, 2); memcpy(&ds, o + 24, 8); memcpy(&ps, o + 32, 4); memcpy(&pm, o + 36, 4);\n  if (s != 64 || mx != 100 || mn != 7) return 1;\n  const uint8_t *b = (const uint8_t *)w;\n  int bsum = 0, bmin = 127, bmax = 0;\n  for (int i = 0; i < 16; i++) { bsum += b[i]; if ((int8_t)b[i] < bmin) bmin = (int8_t)b[i]; if (b[i] > bmax) bmax = b[i]; }\n  if (bs != (int8_t)bsum || bmn != bmin || bmx != bmax) return 2;\n  const int16_t *h = (const int16_t *)w;\n  int hsum = 0;\n  for (int i = 0; i < 8; i++) hsum += h[i];\n  if (hs != (int16_t)hsum) return 3;\n  const int64_t *d = (const int64_t *)w;\n  if (ds != (int64_t)((uint64_t)d[0] + (uint64_t)d[1])) return 4;\n  if (ps != 4 || pm != 7) return 5;\n  int32_t ra; uint8_t ro; int16_t rx; int64_t rq;\n  memcpy(&ra, o + 40, 4); memcpy(&ro, o + 44, 1); memcpy(&rx, o + 46, 2); memcpy(&rq, o + 48, 8);\n  if (ra != (w[0] & w[1] & w[2] & w[3])) return 6;\n  uint8_t bo = 0; for (int i = 0; i < 16; i++) bo |= b[i];\n  if (ro != bo) return 7;\n  int16_t hx = 0; for (int i = 0; i < 8; i++) hx ^= h[i];\n  if (rx != hx) return 8;\n  if (rq != (d[0] ^ d[1])) return 9;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A body compiled for AVX2 takes the VEX form of every SSE operation (`x::Code.vex`): beside a 32-byte
// vector in a ymm register the legacy encoding costs a state transition, or a false dependency, on each
// instruction. The scalar sum, the 16-byte sum and their loads have no legacy encoding there; the
// baseline object has them.
@test
fn sse_operations_of_an_avx_body_take_vex_forms() {
    let lir = M"(lir ptr 8
sym @mixed fn global
fn @mixed
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v8f32 v0 align 0
  v3 = load.v4f32 v0+32 align 0
  v4 = load.f32 v0+48 align 2
  v5 = load.f32 v0+52 align 2
  v6 = fadd.v8f32 v2, v2
  v7 = fadd.v4f32 v3, v3
  v8 = fadd.f32 v4, v5
  store v6, v1 align 0
  store v7, v1+32 align 0
  store v8, v1+48 align 2
  ret
)";
    // `addss` (F3 0F 58) and `movss` (F3 0F 10, 11), a REX prefix before the escape for xmm8..xmm15.
    for wide in 0..2u32 {
        let mut obj = Vector::<u8>::new();
        assert(
            object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), wide * WIDE, &mut obj),
            "the object",
        );
        let mut legacy: u32 = 0;
        let mut vex: u32 = 0;
        for i in 0..obj.len() - 4 {
            let e = i + 1 + ((obj[i + 1] & 0xF0) == 0x40) as usize;
            legacy += (obj[i] == 0xF3 && obj[e] == 0x0F && (obj[e + 1] == 0x58 || obj[e + 1] == 0x10 || obj[e + 1] == 0x11)) as u32;
            // `add` after a VEX prefix of map 0F: `vaddps` of 32 and of 16 bytes, `vaddss`.
            vex += (obj[i] == 0xC5 && obj[i + 2] == 0x58 || obj[i] == 0xC4 && (obj[i + 1] & 0x1F) == 1 && obj[i + 3] == 0x58) as u32;
        }
        assert_eq(legacy != 0, wide == 0);
        assert_eq(vex, wide * 3);
    }
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(void mixed(const float *, float *);
int main(void) {
  float in[14], o[14];
  for (int k = 0; k < 14; k++) in[k] = k + 1;
  mixed(in, o);
  for (int k = 0; k < 12; k++) if (o[k] != 2 * in[k]) return k + 1;
  return o[12] != in[12] + in[13];
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wide(lir, drv), 0);
}

// The reductions of 32-byte vectors: with AVX2 the upper half combines onto the lower one in a ymm
// register's halves (`reduce_wide`: VEXTRACTF128), then the 16 bytes reduce as an xmm register's; a float
// sum by halves adds lane k + 4 (k + 2 of doubles) onto lane k first. A minimum or maximum of 8-byte lanes
// takes each half's lane by VPCMPGTQ's mask (VPBLENDVB), the sign bits flipped when unsigned. Each gives
// the C result.
@test
fn reductions_of_32_byte_vectors_run() {
    let lir = M"(lir ptr 8
sym @wr fn global
fn @wr
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v8i32 v0 align 0
  v3 = vop.reduce_add.i32 (v2)
  v4 = vop.reduce_max.s.i32 (v2)
  v5 = vop.reduce_min.i32 (v2)
  v6 = vop.reduce_and.i32 (v2)
  v7 = load.v32i8 v0 align 0
  v8 = vop.reduce_add.i8 (v7)
  v9 = vop.reduce_max.i8 (v7)
  v10 = vop.reduce_min.s.i8 (v7)
  v11 = vop.reduce_or.i8 (v7)
  v12 = load.v16i16 v0 align 0
  v13 = vop.reduce_add.i16 (v12)
  v14 = vop.reduce_min.s.i16 (v12)
  v15 = vop.reduce_max.i16 (v12)
  v16 = vop.reduce_xor.i16 (v12)
  v17 = load.v4i64 v0 align 0
  v18 = vop.reduce_add.i64 (v17)
  v19 = vop.reduce_xor.i64 (v17)
  v20 = vop.reduce_min.s.i64 (v17)
  v21 = vop.reduce_max.i64 (v17)
  v22 = load.v8f32 v0+32 align 0
  v23 = vop.reduce_add_tree.f32 (v22)
  v24 = load.v4f64 v0+64 align 0
  v25 = vop.reduce_add_tree.f64 (v24)
  v26 = vop.reduce_max.s.i64 (v17)
  v27 = vop.reduce_min.i64 (v17)
  store v3, v1 align 2
  store v4, v1+4 align 2
  store v5, v1+8 align 2
  store v6, v1+12 align 2
  store v8, v1+16 align 0
  store v9, v1+17 align 0
  store v10, v1+18 align 0
  store v11, v1+19 align 0
  store v13, v1+20 align 1
  store v14, v1+22 align 1
  store v15, v1+24 align 1
  store v16, v1+26 align 1
  store v18, v1+32 align 3
  store v19, v1+40 align 3
  store v20, v1+48 align 3
  store v21, v1+56 align 3
  store v23, v1+64 align 2
  store v25, v1+72 align 3
  store v26, v1+80 align 3
  store v27, v1+88 align 3
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), WIDE, &mut obj),
        "the AVX2 object",
    );
    assert(holds_vex3(&obj, 0x19, 1), "vextractf128");
    // VPCMPGTQ (VEX map 0F38, opcode 37) and VPBLENDVB (map 0F3A, opcode 4C), each on registers.
    let mut gt: u32 = 0;
    let mut blend: u32 = 0;
    for i in 0..obj.len() - 4 {
        let c4 = obj[i] == 0xC4 && obj[i + 4] >= 0xC0;
        gt += (c4 && (obj[i + 1] & 0x1F) == 2 && obj[i + 3] == 0x37) as u32;
        blend += (c4 && (obj[i + 1] & 0x1F) == 3 && obj[i + 3] == 0x4C) as u32;
    }
    assert_eq(gt, 4);
    assert_eq(blend, 4);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
#include <string.h>
void wr(const void *, void *);
#define RED(T, n, op, at) { T x[n], r; memcpy(x, in, 32); r = x[0]; for (int k = 1; k < n; k++) r = op; if (memcmp(o + at, &r, sizeof r) != 0) return at + 1; }
int main(void) {
  unsigned char in[96], o[96];
  for (int k = 0; k < 32; k++) in[k] = (unsigned char)(k * 73 + 41);
  float f[8];
  double d[4];
  for (int k = 0; k < 8; k++) f[k] = 0.1f * (float)(k * 5 % 7) - 0.37f;
  for (int k = 0; k < 4; k++) d[k] = 0.1 * (double)(k * 3 % 5) - 0.23;
  memcpy(in + 32, f, 32);
  memcpy(in + 64, d, 32);
  memset(o, 0, sizeof o);
  wr(in, o);
  RED(uint32_t, 8, r + x[k], 0)
  RED(int32_t, 8, x[k] > r ? x[k] : r, 4)
  RED(uint32_t, 8, x[k] < r ? x[k] : r, 8)
  RED(uint32_t, 8, r & x[k], 12)
  RED(uint8_t, 32, (uint8_t)(r + x[k]), 16)
  RED(uint8_t, 32, x[k] > r ? x[k] : r, 17)
  RED(int8_t, 32, x[k] < r ? x[k] : r, 18)
  RED(uint8_t, 32, r | x[k], 19)
  RED(uint16_t, 16, (uint16_t)(r + x[k]), 20)
  RED(int16_t, 16, x[k] < r ? x[k] : r, 22)
  RED(uint16_t, 16, x[k] > r ? x[k] : r, 24)
  RED(uint16_t, 16, r ^ x[k], 26)
  RED(uint64_t, 4, r + x[k], 32)
  RED(uint64_t, 4, r ^ x[k], 40)
  RED(int64_t, 4, x[k] < r ? x[k] : r, 48)
  RED(uint64_t, 4, x[k] > r ? x[k] : r, 56)
  RED(int64_t, 4, x[k] > r ? x[k] : r, 80)
  RED(uint64_t, 4, x[k] < r ? x[k] : r, 88)
  for (int h = 4; h != 0; h /= 2)
    for (int j = 0; j < h; j++) f[j] = f[j] + f[j + h];
  for (int h = 2; h != 0; h /= 2)
    for (int j = 0; j < h; j++) d[j] = d[j] + d[j + h];
  if (memcmp(o + 64, &f[0], 4) != 0) return 65;
  if (memcmp(o + 72, &d[0], 8) != 0) return 73;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wide(lir, drv), 0);
    assert_eq(run_zmm(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// The minimum and maximum of a vector's integer lanes and the lanes' minimum and maximum of two vectors,
// signed and unsigned, of every lane width (x86-64: `pminsw`, `pmaxub`, SSE4.1's and AVX2's `pmin`/`pmax`
// (`pmaxud` in the SSE4.1 object), else a `pcmpgt` mask; 64-bit lanes by one `cmov`), in xmm and in ymm
// registers.
@test
fn vector_minimums_and_maximums_of_every_lane_width_run() {
    let lir = M"(lir ptr 8
sym @mm fn global
fn @mm
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v16i8 v0 align 0
  v4 = load.v16i8 v1 align 0
  v5 = vop.reduce_min.s.i8 (v3)
  v6 = vop.reduce_max.s.i8 (v3)
  v7 = vop.reduce_min.i8 (v3)
  v8 = vop.reduce_max.i8 (v3)
  v9 = vop.min.s.v16i8 (v3, v4)
  v10 = vop.max.s.v16i8 (v3, v4)
  v11 = vop.min.v16i8 (v3, v4)
  v12 = vop.max.v16i8 (v3, v4)
  v13 = load.v8i16 v0 align 0
  v14 = load.v8i16 v1 align 0
  v15 = vop.reduce_min.s.i16 (v13)
  v16 = vop.reduce_max.s.i16 (v13)
  v17 = vop.reduce_min.i16 (v13)
  v18 = vop.reduce_max.i16 (v13)
  v19 = vop.min.s.v8i16 (v13, v14)
  v20 = vop.max.s.v8i16 (v13, v14)
  v21 = vop.min.v8i16 (v13, v14)
  v22 = vop.max.v8i16 (v13, v14)
  v23 = load.v4i32 v0 align 0
  v24 = load.v4i32 v1 align 0
  v25 = vop.reduce_min.s.i32 (v23)
  v26 = vop.reduce_max.s.i32 (v23)
  v27 = vop.reduce_min.i32 (v23)
  v28 = vop.reduce_max.i32 (v23)
  v29 = vop.min.s.v4i32 (v23, v24)
  v30 = vop.max.s.v4i32 (v23, v24)
  v31 = vop.min.v4i32 (v23, v24)
  v32 = vop.max.v4i32 (v23, v24)
  v33 = load.v2i64 v0 align 0
  v34 = load.v2i64 v1 align 0
  v35 = vop.reduce_min.s.i64 (v33)
  v36 = vop.reduce_max.s.i64 (v33)
  v37 = vop.reduce_min.i64 (v33)
  v38 = vop.reduce_max.i64 (v33)
  store v5, v2+0 align 0
  store v6, v2+8 align 0
  store v7, v2+16 align 0
  store v8, v2+24 align 0
  store v9, v2+128 align 0
  store v10, v2+144 align 0
  store v11, v2+160 align 0
  store v12, v2+176 align 0
  store v15, v2+32 align 0
  store v16, v2+40 align 0
  store v17, v2+48 align 0
  store v18, v2+56 align 0
  store v19, v2+192 align 0
  store v20, v2+208 align 0
  store v21, v2+224 align 0
  store v22, v2+240 align 0
  store v25, v2+64 align 0
  store v26, v2+72 align 0
  store v27, v2+80 align 0
  store v28, v2+88 align 0
  store v29, v2+256 align 0
  store v30, v2+272 align 0
  store v31, v2+288 align 0
  store v32, v2+304 align 0
  store v35, v2+96 align 0
  store v36, v2+104 align 0
  store v37, v2+112 align 0
  store v38, v2+120 align 0
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), SSE41, &mut obj),
        "the SSE4.1 object",
    );
    let mut pmaxud = false;
    for x in 0..obj.len() - 3 {
        pmaxud = pmaxud || obj[x] == 0x66 && obj[x + 1] == 0x0F && obj[x + 2] == 0x38 && obj[x + 3] == 0x3F;
    }
    assert(pmaxud, "pmaxud");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\n#include <string.h>\nvoid mm(const void *, const void *, void *);\n#define RED(T, n, at) { T x[n]; memcpy(x, a, 16); T lo = x[0], hi = x[0]; for (int i = 1; i < n; i++) { if (x[i] < lo) lo = x[i]; if (x[i] > hi) hi = x[i]; } T r0, r1; memcpy(&r0, o + at, sizeof(T)); memcpy(&r1, o + at + 8, sizeof(T)); if (r0 != lo || r1 != hi) return at / 8 + 1; }\n#define LANE(T, n, at) { T x[n], y[n], r[n]; memcpy(x, a, 16); memcpy(y, b, 16); memcpy(r, o + at, 16); for (int i = 0; i < n; i++) if (r[i] != (x[i] < y[i] ? x[i] : y[i])) return at / 16 + 40; memcpy(r, o + at + 16, 16); for (int i = 0; i < n; i++) if (r[i] != (x[i] > y[i] ? x[i] : y[i])) return at / 16 + 60; }\nint main(void) {\n  unsigned char a[16], b[16], o[320];\n  for (int i = 0; i < 16; i++) { a[i] = (unsigned char)(i * 73 + 129); b[i] = (unsigned char)(i * 151 + 7); }\n  mm(a, b, o);\n  RED(int8_t, 16, 0) RED(uint8_t, 16, 16) RED(int16_t, 8, 32) RED(uint16_t, 8, 48)\n  RED(int32_t, 4, 64) RED(uint32_t, 4, 80) RED(int64_t, 2, 96) RED(uint64_t, 2, 112)\n  LANE(int8_t, 16, 128) LANE(uint8_t, 16, 160) LANE(int16_t, 8, 192) LANE(uint16_t, 8, 224)\n  LANE(int32_t, 4, 256) LANE(uint32_t, 4, 288)\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wide(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
    let wide = M"(lir ptr 8
sym @mm fn global
fn @mm
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v32i8 v0 align 0
  v4 = load.v32i8 v1 align 0
  v5 = vop.min.s.v32i8 (v3, v4)
  v6 = vop.max.s.v32i8 (v3, v4)
  v7 = vop.min.v32i8 (v3, v4)
  v8 = vop.max.v32i8 (v3, v4)
  v9 = load.v16i16 v0 align 0
  v10 = load.v16i16 v1 align 0
  v11 = vop.min.s.v16i16 (v9, v10)
  v12 = vop.max.s.v16i16 (v9, v10)
  v13 = vop.min.v16i16 (v9, v10)
  v14 = vop.max.v16i16 (v9, v10)
  v15 = load.v8i32 v0 align 0
  v16 = load.v8i32 v1 align 0
  v17 = vop.min.s.v8i32 (v15, v16)
  v18 = vop.max.s.v8i32 (v15, v16)
  v19 = vop.min.v8i32 (v15, v16)
  v20 = vop.max.v8i32 (v15, v16)
  store v5, v2+0 align 0
  store v6, v2+32 align 0
  store v7, v2+64 align 0
  store v8, v2+96 align 0
  store v11, v2+128 align 0
  store v12, v2+160 align 0
  store v13, v2+192 align 0
  store v14, v2+224 align 0
  store v17, v2+256 align 0
  store v18, v2+288 align 0
  store v19, v2+320 align 0
  store v20, v2+352 align 0
  ret
)";
    let wdrv = "#include <stdint.h>\n#include <string.h>\nvoid mm(const void *, const void *, void *);\n#define LANE(T, n, at) { T x[n], y[n], r[n]; memcpy(x, a, 32); memcpy(y, b, 32); memcpy(r, o + at, 32); for (int i = 0; i < n; i++) if (r[i] != (x[i] < y[i] ? x[i] : y[i])) return at / 32 + 1; memcpy(r, o + at + 32, 32); for (int i = 0; i < n; i++) if (r[i] != (x[i] > y[i] ? x[i] : y[i])) return at / 32 + 20; }\nint main(void) {\n  unsigned char a[32], b[32], o[384];\n  for (int i = 0; i < 32; i++) { a[i] = (unsigned char)(i * 73 + 129); b[i] = (unsigned char)(i * 151 + 7); }\n  mm(a, b, o);\n  LANE(int8_t, 32, 0) LANE(uint8_t, 32, 64) LANE(int16_t, 16, 128) LANE(uint16_t, 16, 192)\n  LANE(int32_t, 8, 256) LANE(uint32_t, 8, 320)\n  return 0;\n}\n";
    assert_eq(run_wide(wide, wdrv), 0);
}

// A vector difference whose second operand dies there while the first lives on (x86-64: the result may
// take the second's register only for an operation that commutes).
@test
fn a_vector_difference_whose_second_operand_dies_runs() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @vdiff fn global
fn @vdiff
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v2i64 v0 align 3
  v4 = load.v2i64 v1 align 3
  v5 = vop.wrapping_sub.v2i64 (v3, v4)
  v6 = vop.wrapping_add.v2i64 (v3, v5)
  store v6, v2 align 3
  store v5, v2+16 align 3
  ret
)";
    let drv = "#include <stdint.h>\nvoid vdiff(const int64_t *, const int64_t *, int64_t *);\nint main(void) {\n  int64_t a[2] = {1000003, -77}, b[2] = {5, 900000000001}, o[4];\n  vdiff(a, b, o);\n  for (int i = 0; i < 2; i++) { if (o[2 + i] != a[i] - b[i] || o[i] != a[i] + (a[i] - b[i])) return 1 + i; }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A loop's vector accumulator added to a load that dies there, the accumulator first and second (x86-64:
// the sum takes the accumulator's register or the load's, `def_shared` and `def_over`).
@test
fn a_vector_accumulator_and_a_dying_load_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @vsum fn global
fn @vsum
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = wconst.v2i64 0x0, 0x0
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3, v2, v2)
b1(v5: i64, v6: v2i64, v7: v2i64):
  v8 = ptradd v0, v5 * 16
  v9 = load.v2i64 v8 align 3
  v10 = load.v2i64 v8 align 3
  v11 = add.v2i64 v6, v9
  v12 = xor.v2i64 v10, v7
  v13 = add.i64 v5, v4
  v14 = icmp.ult v13, v1
  br v14, b1(v13, v11, v12), b2
b2:
  v15 = vop.reduce_add.i64 (v11)
  v16 = vop.reduce_xor.i64 (v12)
  v17 = add.i64 v15, v16
  ret v17
)";
    let drv = "#include <stdint.h>\nint64_t vsum(const int64_t *, int64_t);\nint main(void) {\n  int64_t a[10];\n  int64_t s = 0, x = 0;\n  for (int i = 0; i < 10; i++) { a[i] = (int64_t)i * 1000003 - 7; s += a[i]; x ^= a[i]; }\n  if (vsum(a, 5) != s + x) return 1;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// Vector shifts of every lane by one constant (a splat of a constant, or a wide constant of equal lanes),
// left, logical and arithmetic, of 2-, 4- and 8-byte lanes (x86-64: SSE2's `psll`, `psrl`, `psra` by an
// immediate; AVX2's for 32 bytes).
@test
fn vector_shifts_by_a_constant_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @sh fn global
fn @sh
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v8i16 v0 align 0
  v3 = iconst.i16 5
  v4 = splat.v8i16 v3
  v5 = wconst.v8i16 0x6000600060006, 0x6000600060006
  v6 = shl.v8i16 v2, v4
  v7 = lshr.v8i16 v2, v4
  v8 = shl.v8i16 v2, v5
  v9 = lshr.v8i16 v2, v5
  v10 = ashr.v8i16 v2, v4
  v11 = ashr.v8i16 v2, v5
  v12 = load.v4i32 v0 align 0
  v13 = iconst.i32 13
  v14 = splat.v4i32 v13
  v15 = wconst.v4i32 0xe0000000e, 0xe0000000e
  v16 = shl.v4i32 v12, v14
  v17 = lshr.v4i32 v12, v14
  v18 = shl.v4i32 v12, v15
  v19 = lshr.v4i32 v12, v15
  v20 = ashr.v4i32 v12, v14
  v21 = ashr.v4i32 v12, v15
  v22 = load.v2i64 v0 align 0
  v23 = iconst.i64 37
  v24 = splat.v2i64 v23
  v25 = wconst.v2i64 0x26, 0x26
  v26 = shl.v2i64 v22, v24
  v27 = lshr.v2i64 v22, v24
  v28 = shl.v2i64 v22, v25
  v29 = lshr.v2i64 v22, v25
  store v6, v1+0 align 0
  store v7, v1+16 align 0
  store v8, v1+32 align 0
  store v9, v1+48 align 0
  store v10, v1+64 align 0
  store v11, v1+80 align 0
  store v16, v1+96 align 0
  store v17, v1+112 align 0
  store v18, v1+128 align 0
  store v19, v1+144 align 0
  store v20, v1+160 align 0
  store v21, v1+176 align 0
  store v26, v1+192 align 0
  store v27, v1+208 align 0
  store v28, v1+224 align 0
  store v29, v1+240 align 0
  ret
)";
    let drv = "#include <stdint.h>\n#include <string.h>\nvoid sh(const void *, void *);\n#define CHK(S, U, k, n) { S x[16 / sizeof(S)], r[16 / sizeof(S)]; memcpy(x, a, 16); \\\n  for (int j = 0; j < n; j++) { int s = j < 2 || j == 4 ? k : k + 1; int op = j % 2; if (j >= 4) op = 2; \\\n    memcpy(r, o + off, 16); off += 16; \\\n    for (unsigned i = 0; i < 16 / sizeof(S); i++) { S want = op == 0 ? (S)((U)x[i] << s) : op == 1 ? (S)((U)x[i] >> s) : (S)(x[i] >> s); \\\n      if (r[i] != want) return 1 + j; } } }\nint main(void) {\n  unsigned char a[16], o[16 * 16];\n  for (int i = 0; i < 16; i++) a[i] = (unsigned char)(i * 89 + 151);\n  sh(a, o);\n  int off = 0;\n  CHK(int16_t, uint16_t, 5, 6) CHK(int32_t, uint32_t, 13, 6) CHK(int64_t, uint64_t, 37, 4)\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wide(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
    let wide = M"(lir ptr 8
sym @sh fn global
fn @sh
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v16i16 v0 align 0
  v3 = iconst.i16 5
  v4 = splat.v16i16 v3
  v5 = wconst.v16i16 0x6000600060006, 0x6000600060006, 0x6000600060006, 0x6000600060006
  v6 = shl.v16i16 v2, v4
  v7 = lshr.v16i16 v2, v4
  v8 = shl.v16i16 v2, v5
  v9 = lshr.v16i16 v2, v5
  v10 = ashr.v16i16 v2, v4
  v11 = ashr.v16i16 v2, v5
  v12 = load.v8i32 v0 align 0
  v13 = iconst.i32 13
  v14 = splat.v8i32 v13
  v15 = wconst.v8i32 0xe0000000e, 0xe0000000e, 0xe0000000e, 0xe0000000e
  v16 = shl.v8i32 v12, v14
  v17 = lshr.v8i32 v12, v14
  v18 = shl.v8i32 v12, v15
  v19 = lshr.v8i32 v12, v15
  v20 = ashr.v8i32 v12, v14
  v21 = ashr.v8i32 v12, v15
  v22 = load.v4i64 v0 align 0
  v23 = iconst.i64 37
  v24 = splat.v4i64 v23
  v25 = wconst.v4i64 0x26, 0x26, 0x26, 0x26
  v26 = shl.v4i64 v22, v24
  v27 = lshr.v4i64 v22, v24
  v28 = shl.v4i64 v22, v25
  v29 = lshr.v4i64 v22, v25
  store v6, v1+0 align 0
  store v7, v1+32 align 0
  store v8, v1+64 align 0
  store v9, v1+96 align 0
  store v10, v1+128 align 0
  store v11, v1+160 align 0
  store v16, v1+192 align 0
  store v17, v1+224 align 0
  store v18, v1+256 align 0
  store v19, v1+288 align 0
  store v20, v1+320 align 0
  store v21, v1+352 align 0
  store v26, v1+384 align 0
  store v27, v1+416 align 0
  store v28, v1+448 align 0
  store v29, v1+480 align 0
  ret
)";
    let wdrv = "#include <stdint.h>\n#include <string.h>\nvoid sh(const void *, void *);\n#define CHK(S, U, k, n) { S x[32 / sizeof(S)], r[32 / sizeof(S)]; memcpy(x, a, 32); \\\n  for (int j = 0; j < n; j++) { int s = j < 2 || j == 4 ? k : k + 1; int op = j % 2; if (j >= 4) op = 2; \\\n    memcpy(r, o + off, 32); off += 32; \\\n    for (unsigned i = 0; i < 32 / sizeof(S); i++) { S want = op == 0 ? (S)((U)x[i] << s) : op == 1 ? (S)((U)x[i] >> s) : (S)(x[i] >> s); \\\n      if (r[i] != want) return 1 + j; } } }\nint main(void) {\n  unsigned char a[32], o[16 * 32];\n  for (int i = 0; i < 32; i++) a[i] = (unsigned char)(i * 89 + 151);\n  sh(a, o);\n  int off = 0;\n  CHK(int16_t, uint16_t, 5, 6) CHK(int32_t, uint32_t, 13, 6) CHK(int64_t, uint64_t, 37, 4)\n  return 0;\n}\n";
    assert_eq(run_wide(wide, wdrv), 0);
}

// Vector products added to or subtracted from an accumulator, the product first or second, of 1-, 2- and
// 4-byte lanes in 8- and 16-byte vectors, the accumulator read again after (arm64: MLA and MLS).
@test
fn vector_products_added_and_subtracted_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @mla fn global
fn @mla
  sig (ptr, ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr, v3: ptr):
  v4 = load.v8i8 v0 align 0
  v5 = load.v8i8 v1 align 0
  v6 = load.v8i8 v2 align 0
  v7 = mul.v8i8 v5, v6
  v8 = add.v8i8 v4, v7
  v9 = mul.v8i8 v5, v6
  v10 = sub.v8i8 v4, v9
  v11 = mul.v8i8 v5, v6
  v12 = add.v8i8 v11, v4
  v13 = load.v4i16 v0 align 0
  v14 = load.v4i16 v1 align 0
  v15 = load.v4i16 v2 align 0
  v16 = mul.v4i16 v14, v15
  v17 = add.v4i16 v13, v16
  v18 = mul.v4i16 v14, v15
  v19 = sub.v4i16 v13, v18
  v20 = mul.v4i16 v14, v15
  v21 = add.v4i16 v20, v13
  v22 = load.v2i32 v0 align 0
  v23 = load.v2i32 v1 align 0
  v24 = load.v2i32 v2 align 0
  v25 = mul.v2i32 v23, v24
  v26 = add.v2i32 v22, v25
  v27 = mul.v2i32 v23, v24
  v28 = sub.v2i32 v22, v27
  v29 = mul.v2i32 v23, v24
  v30 = add.v2i32 v29, v22
  v31 = load.v16i8 v0 align 0
  v32 = load.v16i8 v1 align 0
  v33 = load.v16i8 v2 align 0
  v34 = mul.v16i8 v32, v33
  v35 = add.v16i8 v31, v34
  v36 = mul.v16i8 v32, v33
  v37 = sub.v16i8 v31, v36
  v38 = mul.v16i8 v32, v33
  v39 = add.v16i8 v38, v31
  v40 = load.v8i16 v0 align 0
  v41 = load.v8i16 v1 align 0
  v42 = load.v8i16 v2 align 0
  v43 = mul.v8i16 v41, v42
  v44 = add.v8i16 v40, v43
  v45 = mul.v8i16 v41, v42
  v46 = sub.v8i16 v40, v45
  v47 = mul.v8i16 v41, v42
  v48 = add.v8i16 v47, v40
  v49 = load.v4i32 v0 align 0
  v50 = load.v4i32 v1 align 0
  v51 = load.v4i32 v2 align 0
  v52 = mul.v4i32 v50, v51
  v53 = add.v4i32 v49, v52
  v54 = mul.v4i32 v50, v51
  v55 = sub.v4i32 v49, v54
  v56 = mul.v4i32 v50, v51
  v57 = add.v4i32 v56, v49
  store v8, v3+0 align 0
  store v10, v3+8 align 0
  store v12, v3+16 align 0
  store v4, v3+24 align 0
  store v17, v3+32 align 0
  store v19, v3+40 align 0
  store v21, v3+48 align 0
  store v13, v3+56 align 0
  store v26, v3+64 align 0
  store v28, v3+72 align 0
  store v30, v3+80 align 0
  store v22, v3+88 align 0
  store v35, v3+96 align 0
  store v37, v3+112 align 0
  store v39, v3+128 align 0
  store v31, v3+144 align 0
  store v44, v3+160 align 0
  store v46, v3+176 align 0
  store v48, v3+192 align 0
  store v40, v3+208 align 0
  store v53, v3+224 align 0
  store v55, v3+240 align 0
  store v57, v3+256 align 0
  store v49, v3+272 align 0
  ret
)";
    let drv = "#include <stdint.h>\n#include <string.h>\nvoid mla(const void *, const void *, const void *, void *);\nint main(void) {\n  unsigned char a[16], x[16], y[16], o[288];\n  for (int i = 0; i < 16; i++) { a[i] = (unsigned char)(i * 31 + 7); x[i] = (unsigned char)(i * 17 + 200); y[i] = (unsigned char)(i * 13 + 99); }\n  mla(a, x, y, o);\n  { uint8_t aa[8], xx[8], yy[8], rr[8]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 0, sizeof rr); for (int i = 0; i < 8; i++) if (rr[i] != (uint8_t)(aa[i] + xx[i] * yy[i])) return 1; }\n  { uint8_t aa[8], xx[8], yy[8], rr[8]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 8, sizeof rr); for (int i = 0; i < 8; i++) if (rr[i] != (uint8_t)(aa[i] - xx[i] * yy[i])) return 2; }\n  { uint8_t aa[8], xx[8], yy[8], rr[8]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 16, sizeof rr); for (int i = 0; i < 8; i++) if (rr[i] != (uint8_t)(aa[i] + xx[i] * yy[i])) return 3; }\n  { uint8_t aa[8], xx[8], yy[8], rr[8]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 24, sizeof rr); for (int i = 0; i < 8; i++) if (rr[i] != (uint8_t)(aa[i])) return 4; }\n  { uint16_t aa[4], xx[4], yy[4], rr[4]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 32, sizeof rr); for (int i = 0; i < 4; i++) if (rr[i] != (uint16_t)(aa[i] + xx[i] * yy[i])) return 5; }\n  { uint16_t aa[4], xx[4], yy[4], rr[4]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 40, sizeof rr); for (int i = 0; i < 4; i++) if (rr[i] != (uint16_t)(aa[i] - xx[i] * yy[i])) return 6; }\n  { uint16_t aa[4], xx[4], yy[4], rr[4]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 48, sizeof rr); for (int i = 0; i < 4; i++) if (rr[i] != (uint16_t)(aa[i] + xx[i] * yy[i])) return 7; }\n  { uint16_t aa[4], xx[4], yy[4], rr[4]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 56, sizeof rr); for (int i = 0; i < 4; i++) if (rr[i] != (uint16_t)(aa[i])) return 8; }\n  { uint32_t aa[2], xx[2], yy[2], rr[2]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 64, sizeof rr); for (int i = 0; i < 2; i++) if (rr[i] != (uint32_t)(aa[i] + xx[i] * yy[i])) return 9; }\n  { uint32_t aa[2], xx[2], yy[2], rr[2]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 72, sizeof rr); for (int i = 0; i < 2; i++) if (rr[i] != (uint32_t)(aa[i] - xx[i] * yy[i])) return 10; }\n  { uint32_t aa[2], xx[2], yy[2], rr[2]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 80, sizeof rr); for (int i = 0; i < 2; i++) if (rr[i] != (uint32_t)(aa[i] + xx[i] * yy[i])) return 11; }\n  { uint32_t aa[2], xx[2], yy[2], rr[2]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 88, sizeof rr); for (int i = 0; i < 2; i++) if (rr[i] != (uint32_t)(aa[i])) return 12; }\n  { uint8_t aa[16], xx[16], yy[16], rr[16]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 96, sizeof rr); for (int i = 0; i < 16; i++) if (rr[i] != (uint8_t)(aa[i] + xx[i] * yy[i])) return 13; }\n  { uint8_t aa[16], xx[16], yy[16], rr[16]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 112, sizeof rr); for (int i = 0; i < 16; i++) if (rr[i] != (uint8_t)(aa[i] - xx[i] * yy[i])) return 14; }\n  { uint8_t aa[16], xx[16], yy[16], rr[16]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 128, sizeof rr); for (int i = 0; i < 16; i++) if (rr[i] != (uint8_t)(aa[i] + xx[i] * yy[i])) return 15; }\n  { uint8_t aa[16], xx[16], yy[16], rr[16]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 144, sizeof rr); for (int i = 0; i < 16; i++) if (rr[i] != (uint8_t)(aa[i])) return 16; }\n  { uint16_t aa[8], xx[8], yy[8], rr[8]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 160, sizeof rr); for (int i = 0; i < 8; i++) if (rr[i] != (uint16_t)(aa[i] + xx[i] * yy[i])) return 17; }\n  { uint16_t aa[8], xx[8], yy[8], rr[8]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 176, sizeof rr); for (int i = 0; i < 8; i++) if (rr[i] != (uint16_t)(aa[i] - xx[i] * yy[i])) return 18; }\n  { uint16_t aa[8], xx[8], yy[8], rr[8]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 192, sizeof rr); for (int i = 0; i < 8; i++) if (rr[i] != (uint16_t)(aa[i] + xx[i] * yy[i])) return 19; }\n  { uint16_t aa[8], xx[8], yy[8], rr[8]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 208, sizeof rr); for (int i = 0; i < 8; i++) if (rr[i] != (uint16_t)(aa[i])) return 20; }\n  { uint32_t aa[4], xx[4], yy[4], rr[4]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 224, sizeof rr); for (int i = 0; i < 4; i++) if (rr[i] != (uint32_t)(aa[i] + xx[i] * yy[i])) return 21; }\n  { uint32_t aa[4], xx[4], yy[4], rr[4]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 240, sizeof rr); for (int i = 0; i < 4; i++) if (rr[i] != (uint32_t)(aa[i] - xx[i] * yy[i])) return 22; }\n  { uint32_t aa[4], xx[4], yy[4], rr[4]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 256, sizeof rr); for (int i = 0; i < 4; i++) if (rr[i] != (uint32_t)(aa[i] + xx[i] * yy[i])) return 23; }\n  { uint32_t aa[4], xx[4], yy[4], rr[4]; memcpy(aa, a, sizeof aa); memcpy(xx, x, sizeof xx); memcpy(yy, y, sizeof yy); memcpy(rr, o + 272, sizeof rr); for (int i = 0; i < 4; i++) if (rr[i] != (uint32_t)(aa[i])) return 24; }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// wasm32: a wide constant that only vector shifts read, as their count, is never made: no `v128.const`
// (FD 0C). The shifts give the C results.
@test
fn a_constant_shift_count_makes_no_vector() {
    let lir = M"(lir ptr 4
sym @sh fn global
fn @sh
  sig (ptr) -> void
b0(v0: ptr):
  v1 = load.v4i32 v0 align 2
  v2 = wconst.v4i32 0x300000003, 0x300000003
  v3 = ashr.v4i32 v1, v2
  v4 = shl.v4i32 v3, v2
  store v4, v0 align 2
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    let vc: [u8; 2] = [0xFD, 0x0C];
    assert(!holds(&obj, vc[0..2]), "no v128.const");
    let drv = "#include <stdint.h>\nvoid sh(int32_t *);\nint main(void) {\n  int32_t a[4] = {-17, 17, 100, -1};\n  sh(a);\n  return !(a[0] == -24 && a[1] == 16 && a[2] == 96 && a[3] == -8);\n}\n";
    let t8 = format("lir ptr 8\n{}", lir.slice(10, lir.len()));
    if cli::has_cc() {
        assert_eq(run_native(&t8, drv), 0);
        assert_eq(run_wasm(&t8, drv), 0);
    }
}

// A vector conversion case of `vector_conversions_and_lane_shifts_run`: LIR types `from` and `to`,
// operation `op`, C lane types `cf` and `ct`, `n` lanes, a lane's input of `i` and its result of `x` (a
// shift's of `x` by `s`).
struct Conv {
    pub from: str<'static>,
    pub to: str<'static>,
    pub op: str<'static>,
    pub cf: str<'static>,
    pub ct: str<'static>,
    pub n: u32,
    pub init: str<'static>,
    pub res: str<'static>,
}

extend Conv as Copy {}

// Vector conversions of each kind the loop vectorizer mixes widths with (`Package.vops`), and shifts of
// each lane by its own amount: in vector registers where the target has the form (x86-64: SSE2 for
// integer widening and narrowing, i32 to f32 and back, f32 to f64 and back, AVX2 for those of 32-byte
// vectors and for the shifts), lane by lane in memory elsewhere. A float to an integer saturates (NaN
// gives 0), as the scalar conversion does.
@test
fn vector_conversions_and_lane_shifts_run() {
    let cases: []Conv = [
        Conv {
            from: "v4i32",
            to: "v4f32",
            op: "sitofp",
            cf: "int32_t",
            ct: "float",
            n: 4,
            init: "(int32_t)(i * 0x9E3779B9u)",
            res: "(float)x",
        },
        Conv {
            from: "v4f32",
            to: "v4i32",
            op: "fptosi",
            cf: "float",
            ct: "int32_t",
            n: 4,
            init: "fl[i % 8]",
            res: "sat32(x)",
        },
        Conv {
            from: "v4i16",
            to: "v4i32",
            op: "sext",
            cf: "int16_t",
            ct: "int32_t",
            n: 4,
            init: "(int16_t)(i * 40503u)",
            res: "(int32_t)x",
        },
        Conv {
            from: "v4i16",
            to: "v4i32",
            op: "zext",
            cf: "int16_t",
            ct: "int32_t",
            n: 4,
            init: "(int16_t)(i * 40503u)",
            res: "(int32_t)(uint16_t)x",
        },
        Conv {
            from: "v2i64",
            to: "v2i32",
            op: "trunc",
            cf: "int64_t",
            ct: "int32_t",
            n: 2,
            init: "(int64_t)(i * 0x9E3779B97F4A7C15u)",
            res: "(int32_t)(uint32_t)x",
        },
        Conv {
            from: "v4i32",
            to: "v4i16",
            op: "trunc",
            cf: "int32_t",
            ct: "int16_t",
            n: 4,
            init: "(int32_t)(i * 0x9E3779B9u)",
            res: "(int16_t)(uint16_t)x",
        },
        Conv {
            from: "v8i16",
            to: "v8i8",
            op: "trunc",
            cf: "int16_t",
            ct: "int8_t",
            n: 8,
            init: "(int16_t)(i * 40503u)",
            res: "(int8_t)(uint8_t)x",
        },
        Conv {
            from: "v8i8",
            to: "v8i16",
            op: "sext",
            cf: "int8_t",
            ct: "int16_t",
            n: 8,
            init: "(int8_t)(i * 157u)",
            res: "(int16_t)x",
        },
        Conv {
            from: "v2i32",
            to: "v2i64",
            op: "zext",
            cf: "int32_t",
            ct: "int64_t",
            n: 2,
            init: "(int32_t)(i * 0x9E3779B9u)",
            res: "(int64_t)(uint32_t)x",
        },
        Conv {
            from: "v2f32",
            to: "v2f64",
            op: "fpext",
            cf: "float",
            ct: "double",
            n: 2,
            init: "fin[i % 8]",
            res: "(double)x",
        },
        Conv {
            from: "v2f64",
            to: "v2f32",
            op: "fptrunc",
            cf: "double",
            ct: "float",
            n: 2,
            init: "(double)fin[i % 8] * 1.000001",
            res: "(float)x",
        },
        Conv {
            from: "v2i64",
            to: "v2f64",
            op: "sitofp",
            cf: "int64_t",
            ct: "double",
            n: 2,
            init: "(int64_t)(i * 0x9E3779B97F4A7C15u)",
            res: "(double)x",
        },
        Conv {
            from: "v4i32",
            to: "v4f32",
            op: "uitofp",
            cf: "int32_t",
            ct: "float",
            n: 4,
            init: "(int32_t)(i * 0x9E3779B9u)",
            res: "(float)(uint32_t)x",
        },
        Conv {
            from: "v4f32",
            to: "v4i32",
            op: "fptoui",
            cf: "float",
            ct: "int32_t",
            n: 4,
            init: "fl[i % 8]",
            res: "(int32_t)satu32(x)",
        },
        Conv {
            from: "v8i32",
            to: "v8f32",
            op: "sitofp",
            cf: "int32_t",
            ct: "float",
            n: 8,
            init: "(int32_t)(i * 0x9E3779B9u)",
            res: "(float)x",
        },
        Conv {
            from: "v8f32",
            to: "v8i32",
            op: "fptosi",
            cf: "float",
            ct: "int32_t",
            n: 8,
            init: "fl[i % 8]",
            res: "sat32(x)",
        },
        Conv {
            from: "v8i16",
            to: "v8i32",
            op: "sext",
            cf: "int16_t",
            ct: "int32_t",
            n: 8,
            init: "(int16_t)(i * 40503u)",
            res: "(int32_t)x",
        },
        Conv {
            from: "v8i16",
            to: "v8i32",
            op: "zext",
            cf: "int16_t",
            ct: "int32_t",
            n: 8,
            init: "(int16_t)(i * 40503u)",
            res: "(int32_t)(uint16_t)x",
        },
        Conv {
            from: "v4i64",
            to: "v4i32",
            op: "trunc",
            cf: "int64_t",
            ct: "int32_t",
            n: 4,
            init: "(int64_t)(i * 0x9E3779B97F4A7C15u)",
            res: "(int32_t)(uint32_t)x",
        },
        Conv {
            from: "v8i32",
            to: "v8i16",
            op: "trunc",
            cf: "int32_t",
            ct: "int16_t",
            n: 8,
            init: "(int32_t)(i * 0x9E3779B9u)",
            res: "(int16_t)(uint16_t)x",
        },
        Conv {
            from: "v16i16",
            to: "v16i8",
            op: "trunc",
            cf: "int16_t",
            ct: "int8_t",
            n: 16,
            init: "(int16_t)(i * 40503u)",
            res: "(int8_t)(uint8_t)x",
        },
        Conv {
            from: "v16i8",
            to: "v16i16",
            op: "sext",
            cf: "int8_t",
            ct: "int16_t",
            n: 16,
            init: "(int8_t)(i * 157u)",
            res: "(int16_t)x",
        },
        Conv {
            from: "v4i32",
            to: "v4i64",
            op: "zext",
            cf: "int32_t",
            ct: "int64_t",
            n: 4,
            init: "(int32_t)(i * 0x9E3779B9u)",
            res: "(int64_t)(uint32_t)x",
        },
        Conv {
            from: "v4f32",
            to: "v4f64",
            op: "fpext",
            cf: "float",
            ct: "double",
            n: 4,
            init: "fin[i % 8]",
            res: "(double)x",
        },
        Conv {
            from: "v4f64",
            to: "v4f32",
            op: "fptrunc",
            cf: "double",
            ct: "float",
            n: 4,
            init: "(double)fin[i % 8] * 1.000001",
            res: "(float)x",
        },
    ];
    let shifts: []Conv = [
        Conv {
            from: "v4i32",
            to: "v4i32",
            op: "shl",
            cf: "int32_t",
            ct: "int32_t",
            n: 4,
            init: "",
            res: "(int32_t)((uint32_t)x << s)",
        },
        Conv {
            from: "v4i32",
            to: "v4i32",
            op: "lshr",
            cf: "int32_t",
            ct: "int32_t",
            n: 4,
            init: "",
            res: "(int32_t)((uint32_t)x >> s)",
        },
        Conv { from: "v4i32", to: "v4i32", op: "ashr", cf: "int32_t", ct: "int32_t", n: 4, init: "", res: "x >> s" },
        Conv {
            from: "v2i64",
            to: "v2i64",
            op: "shl",
            cf: "int64_t",
            ct: "int64_t",
            n: 2,
            init: "",
            res: "(int64_t)((uint64_t)x << s)",
        },
        Conv {
            from: "v2i64",
            to: "v2i64",
            op: "lshr",
            cf: "int64_t",
            ct: "int64_t",
            n: 2,
            init: "",
            res: "(int64_t)((uint64_t)x >> s)",
        },
        Conv { from: "v2i64", to: "v2i64", op: "ashr", cf: "int64_t", ct: "int64_t", n: 2, init: "", res: "x >> s" },
        Conv {
            from: "v8i32",
            to: "v8i32",
            op: "shl",
            cf: "int32_t",
            ct: "int32_t",
            n: 8,
            init: "",
            res: "(int32_t)((uint32_t)x << s)",
        },
        Conv { from: "v8i32", to: "v8i32", op: "ashr", cf: "int32_t", ct: "int32_t", n: 8, init: "", res: "x >> s" },
        Conv {
            from: "v4i64",
            to: "v4i64",
            op: "lshr",
            cf: "int64_t",
            ct: "int64_t",
            n: 4,
            init: "",
            res: "(int64_t)((uint64_t)x >> s)",
        },
    ];
    let mut lir = String::from_str("lir ptr 8\n");
    let mut drv = String::from_str(
        "#include <stdint.h>\n#include <string.h>\n#include <math.h>\nstatic const float fl[8] = {0.0f, -0.5f, 1.5f, 3e9f, -3e9f, NAN, 2147483520.0f, -2147483648.0f};\nstatic const float fin[8] = {0.0f, -0.5f, 1.5f, 3e9f, -3e9f, 1e-40f, 3.4e38f, -7.25f};\nstatic int32_t sat32(float f) { return f != f ? 0 : f >= 2147483648.0f ? INT32_MAX : f < -2147483648.0f ? INT32_MIN : (int32_t)f; }\nstatic uint32_t satu32(float f) { return f != f || f <= -1.0f ? 0 : f >= 4294967296.0f ? UINT32_MAX : (uint32_t)f; }\n",
    );
    let mut body = String::from_str("int main(void) {\n  int r = 0;\n");
    for k in 0..cases.len() {
        let c = cases[k];
        lir.format_into(
            "sym @c{} fn global\nfn @c{}\n  sig (ptr, ptr) -> void\nb0(v0: ptr, v1: ptr):\n  v2 = load.{} v1 align 0\n  v3 = {}.{} v2\n  store v3, v0 align 0\n  ret\n",
            k,
            k,
            c.from,
            c.op,
            c.to,
        );
        drv.format_into("void c{}(void *, const void *);\n", k);
        body.format_into(
            "  {{\n    {} a[64]; {} o[64];\n    for (int i = 0; i < 64; i++) a[i] = {};\n    for (int b = 0; b < 64; b += {}) c{}(o + b, a + b);\n    for (int i = 0; i < 64; i++) {{ {} x = a[i]; {} e = {}; if (memcmp(&e, &o[i], sizeof e) != 0) r = {}; }}\n  }}\n",
            c.cf,
            c.ct,
            c.init,
            c.n,
            k,
            c.cf,
            c.ct,
            c.res,
            k + 1,
        );
    }
    for k in 0..shifts.len() {
        let c = shifts[k];
        let bits = if c.cf == "int32_t" {
            32
        } else {
            64
        };
        lir.format_into(
            "sym @s{} fn global\nfn @s{}\n  sig (ptr, ptr, ptr) -> void\nb0(v0: ptr, v1: ptr, v2: ptr):\n  v3 = load.{} v1 align 0\n  v4 = load.{} v2 align 0\n  v5 = {}.{} v3, v4\n  store v5, v0 align 0\n  ret\n",
            k,
            k,
            c.from,
            c.from,
            c.op,
            c.from,
        );
        drv.format_into("void s{}(void *, const void *, const void *);\n", k);
        body.format_into(
            "  {{\n    {} a[64], m[64], o[64];\n    for (int i = 0; i < 64; i++) {{ a[i] = ({})(i * 0x9E3779B97F4A7C15u); m[i] = (i * 7 + 3) % {}; }}\n    for (int b = 0; b < 64; b += {}) s{}(o + b, a + b, m + b);\n    for (int i = 0; i < 64; i++) {{ {} x = a[i]; int s = (int)m[i]; if (({}) != o[i]) r = {}; }}\n  }}\n",
            c.cf,
            c.cf,
            bits,
            c.n,
            k,
            c.cf,
            c.res,
            k + 41,
        );
    }
    body.push_str("  return r;\n}\n");
    drv.push_str(&body);
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(&lir, tgt::axis_index("linux", false), x64, 0, &mut obj), "the SSE2 object");
    assert(object_of(&lir, tgt::axis_index("linux", false), x64, WIDE, &mut obj), "the AVX2 object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_native(&lir, &drv), 0);
    assert_eq(run_wide(&lir, &drv), 0);
    assert_eq(run_wasm(&lir, &drv), 0);
}

// C's `round` of float lanes (`round_even` with `.num`, which the loop vectorizer makes where the backend has
// the instruction: arm64's FRINTA) rounds halfway away from zero: on halves of both signs, the floats next
// to 0.5 and to 2^23 and 2^52, -0.0, infinities and a NaN, each lane is the C library's `roundf` or `round`.
@test
fn rounded_float_lanes_go_halfway_away_from_zero() {
    let lir = M"(lir ptr 8
sym @rnd fn global
fn @rnd
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v4f32 v0 align 0
  v3 = vop.round_even.num.v4f32 (v2)
  store v3, v1 align 0
  v4 = load.v2f64 v0+16 align 0
  v5 = vop.round_even.num.v2f64 (v4)
  store v5, v1+16 align 0
  ret
)";
    let drv = M"(#include <math.h>
#include <stdint.h>
#include <string.h>
void rnd(const void *, void *);
static const uint32_t F[12] = {0x3F000000u, 0xBF000000u, 0x3FC00000u, 0xC0200000u, 0x3EFFFFFFu, 0xBEFFFFFFu, 0x4AFFFFFFu, 0x4B000000u, 0x80000000u, 0x7F800000u, 0x7FC00000u, 0x40600000u};
static const uint64_t D[8] = {0x3FE0000000000000u, 0xC004000000000000u, 0x3FDFFFFFFFFFFFFFu, 0x432FFFFFFFFFFFFFu, 0xC330000000000000u, 0x8000000000000000u, 0xFFF0000000000000u, 0xC00C000000000000u};
int main(void) {
  for (int r = 0; r < 12; r++) {
    uint8_t in[32], out[32];
    for (int k = 0; k < 4; k++) memcpy(in + 4 * k, &F[(r + k) % 12], 4);
    for (int k = 0; k < 2; k++) memcpy(in + 16 + 8 * k, &D[(r + 3 * k) % 8], 8);
    rnd(in, out);
    for (int k = 0; k < 4; k++) {
      float x, y;
      memcpy(&x, in + 4 * k, 4);
      memcpy(&y, out + 4 * k, 4);
      float w = roundf(x);
      if (memcmp(&y, &w, 4) != 0 && !(isnan(w) && isnan(y))) return 1;
    }
    for (int k = 0; k < 2; k++) {
      double x, y;
      memcpy(&x, in + 16 + 8 * k, 8);
      memcpy(&y, out + 16 + 8 * k, 8);
      double w = round(x);
      if (memcmp(&y, &w, 8) != 0) return 2;
    }
  }
  return 0;
}
)";
    // Only arm64 has the form (`Package.vround_away`).
    if !cli::has_cc() || tgt::host_isa() != tgt::axis_index("aarch64", true) {
        return;
    }
    assert_eq(run_native(lir, drv), 0);
}

// A sum of lanes 0 and 1 of a float vector of two lanes, each read once, adds them pairwise on arm64
// (`faddp`, `lv::FOLD_LANE_PAIR`) in either order, with the vector in its register; a lane read twice
// stays a lane read.
@test
fn sums_of_two_lanes_add_them_pairwise() {
    let lir = M"(lir ptr 8
sym @pair32 fn global
sym @pair64 fn global
sym @twice fn global
fn @pair32
  sig (ptr) -> f32
b0(v0: ptr):
  v1 = load.v2f32 v0 align 2
  v2 = vextract.1.f32 v1
  v3 = vextract.0.f32 v1
  v4 = fadd.f32 v2, v3
  ret v4
fn @pair64
  sig (ptr) -> f64
b0(v0: ptr):
  v1 = load.v2f64 v0 align 3
  v2 = vextract.0.f64 v1
  v3 = vextract.1.f64 v1
  v4 = fadd.f64 v2, v3
  ret v4
fn @twice
  sig (ptr) -> f32
b0(v0: ptr):
  v1 = load.v2f32 v0 align 2
  v2 = vextract.0.f32 v1
  v3 = vextract.1.f32 v1
  v4 = fadd.f32 v2, v3
  v5 = fadd.f32 v4, v2
  ret v5
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("macos", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the arm64 object",
    );
    // FADDP (scalar) of 2S and of 2D.
    let mut n: u32 = 0;
    for i in 0..obj.len() / 4 {
        let w = obj[4 * i] as u32 | obj[4 * i + 1] as u32 << 8 | obj[4 * i + 2] as u32 << 16 | obj[4 * i + 3] as u32 << 24;
        n += ((w & 0xFFBFFC00) == 0x7E30D800) as u32;
    }
    assert_eq(n, 2);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
float pair32(const float *);
double pair64(const double *);
float twice(const float *);
int main(void) {
  float f[2] = {1.5f, 2.25f};
  double d[2] = {-3.5, 0.125};
  if (pair32(f) != 3.75f) return 1;
  if (pair64(d) != -3.375) return 2;
  if (twice(f) != 5.25f) return 3;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// The LIR of `@ord`: the twelve masks of `ge` and `le`, signed and unsigned, over the 1-, 2- and 4-byte
// lanes of two vectors of `n` bytes, stored one after the other; an AVX2 body with `avx`.
fn ord_lir(n: u32, avx: bool) String {
    let mut t = String::new();
    t.push_str("lir ptr 8\nsym @ord fn global\nfn @ord\n  sig (ptr, ptr, ptr) -> void\n");
    if avx {
        t.push_str("  cpu 32 917504 9 1028 0 319 1\n");
    }
    t.push_str("b0(v0: ptr, v1: ptr, v2: ptr):\n");
    let conds: [str<'static>; 4] = ["sge", "sle", "uge", "ule"];
    let mut v: u32 = 3;
    let mut at: u32 = 0;
    for w in [1u32, 2, 4] {
        let ty = format("v{}i{}", n / w, w * 8);
        t.push_str(
            format("  v{} = load.{} v0 align 0\n  v{} = load.{} v1 align 0\n", v, ty.as_str(), v + 1, ty.as_str()).as_str(),
        );
        for c in 0u32..4 {
            t.push_str(
                format(
                    "  v{} = vcmp.{}.{} v{}, v{}\n  store v{}, v2+{} align 0\n",
                    v + 2 + c,
                    conds[c as usize],
                    ty.as_str(),
                    v,
                    v + 1,
                    v + 2 + c,
                    at,
                ).as_str(),
            );
            at += n;
        }
        v += 6;
    }
    t.push_str("  ret\n");
    return t;
}

// x86-64: an integer lane `ge` or `le` whose lanes have a one-instruction minimum is that minimum and one
// `pcmpeq` (`x <= y` is `min(x, y) == x`), with no sign flip and no inversion: at the SSE2 baseline the
// unsigned bytes (`pminub`, 66 0F DA) and the signed words (`pminsw`, 66 0F EA), twice each in `@ord`; in
// an AVX2 body all twelve (VEX map 0F: DA, EA; map 0F38: 38 to 3B). Every condition gives the C results,
// lane by lane: on the host, with SSE4.1, and in AVX2 bodies of 16- and 32-byte vectors.
@test
fn integer_lane_orders_are_a_minimum_and_an_equality() {
    let l16 = ord_lir(16, false);
    let l32 = ord_lir(32, true);
    let x64 = tgt::axis_index("x86_64", true);
    let linux = tgt::axis_index("linux", false);
    let mut obj = Vector::<u8>::new();
    assert(object_of(&l16, linux, x64, 0, &mut obj), "the SSE2 object");
    let mut mins: u32 = 0;
    for x in 0..obj.len() - 4 {
        // After the 66 prefix, a REX prefix when a register is xmm8 or above.
        let at = x + 1 + ((obj[x + 1] & 0xF0) == 0x40) as usize;
        mins += (obj[x] == 0x66 && obj[at] == 0x0F && (obj[at + 1] == 0xDA || obj[at + 1] == 0xEA)) as u32;
    }
    assert_eq(mins, 4);
    let mut wide = Vector::<u8>::new();
    assert(object_of(&l32, linux, x64, 0, &mut wide), "the AVX2 object");
    mins = 0;
    for x in 0..wide.len() - 3 {
        // Either VEX form: C5 with map 0F implied, C4 with the map in its second byte.
        let three = wide[x] == 0xC4;
        let op = wide[x + 2 + three as usize];
        let map = if three {
            (wide[x + 1] & 0x1F) as u32
        } else {
            1
        };
        let vex = three || wide[x] == 0xC5;
        mins += (vex && (map == 1 && (op == 0xDA || op == 0xEA) || map == 2 && op >= 0x38 && op <= 0x3B)) as u32;
    }
    assert_eq(mins, 12);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let body = M"(#include <stdint.h>
#include <string.h>
void ord(const uint8_t *, const uint8_t *, uint8_t *);
static int64_t lane(const uint8_t *p, int w, int sg) {
  int8_t a; int16_t b; int32_t c; uint16_t ub; uint32_t uc;
  if (w == 1) { a = (int8_t)p[0]; return sg ? a : p[0]; }
  if (w == 2) { memcpy(&b, p, 2); memcpy(&ub, p, 2); return sg ? b : ub; }
  memcpy(&c, p, 4); memcpy(&uc, p, 4);
  return sg ? (int64_t)c : (int64_t)uc;
}
int main(void) {
  uint8_t a[N], b[N], o[12 * N];
  uint32_t s = 12345;
  for (int r = 0; r < 96; r++) {
    for (int k = 0; k < N; k++) {
      s = s * 1664525u + 1013904223u;
      a[k] = (uint8_t)(s >> 24);
      s = s * 1664525u + 1013904223u;
      b[k] = (uint8_t)(s >> 24);
      if (r % 3 == 1 && k >= 8) b[k] = a[k];
      if (r % 3 == 2 && (k & 3) != 0) b[k] = a[k];
    }
    ord(a, b, o);
    int at = 0;
    for (int w = 1; w <= 4; w *= 2)
      for (int c = 0; c < 4; c++, at += N)
        for (int k = 0; k < N; k += w) {
          int64_t x = lane(a + k, w, c < 2), y = lane(b + k, w, c < 2);
          int t = (c & 1) ? x <= y : x >= y;
          for (int j = 0; j < w; j++)
            if (o[at + k + j] != (t ? 0xFF : 0)) return 1 + c + 4 * (w / 2);
        }
  }
  return 0;
}
)";
    let d16 = format("#define N 16\n{}", body);
    let d32 = format("#define N 32\n{}", body);
    assert_eq(run_native(&l16, &d16), 0);
    assert_eq(run_x64_feature(&l16, &d16, "sse4.1", SSE41), 0);
    assert_eq(run_x64_feature(ord_lir(16, true).as_str(), &d16, "avx2", 0), 0);
    assert_eq(run_x64_feature(&l32, &d32, "avx2", 0), 0);
}

// B3: multi-use float splats (from vector lanes or scalars) fold into ARM64 indexed `fmul`/`fmla ...[k]`,
// AVX2 memory-source `vbroadcastss`/`vbroadcastsd [mem]`, and AVX-512 embedded broadcast `{1toN}`.
@test
fn lane_mul_and_evex_broadcast_fold() {
    let lir16 = M"(lir ptr 8
sym @a64_lane_mul fn global
fn @a64_lane_mul
  sig (ptr, ptr, ptr, f32, f64) -> void
b0(v0: ptr, v1: ptr, v2: ptr, v3: f32, v4: f64):
  v5 = load.v4f32 v0 align 2
  v6 = load.v4f32 v0+16 align 2
  v7 = load.v4f32 v1 align 2
  v8 = vextract.2.f32 v7
  v9 = splat.v4f32 v8
  v10 = fmul.v4f32 v5, v9
  v11 = fmul.v4f32 v9, v6
  v12 = splat.v4f32 v3
  v13 = vop.fma.v4f32 (v10, v12, v11)
  v14 = fmul.v4f32 v6, v12
  v15 = fadd.v4f32 v13, v14
  store v15, v2 align 2
  v16 = load.v2f64 v0+32 align 3
  v17 = load.v2f64 v1+16 align 3
  v18 = vextract.1.f64 v17
  v19 = splat.v2f64 v18
  v20 = fmul.v2f64 v16, v19
  v21 = splat.v2f64 v4
  v22 = vop.fma.v2f64 (v21, v16, v20)
  store v22, v2+16 align 3
  ret
)";
    let linux = tgt::axis_index("linux", false);
    let a64 = tgt::axis_index("aarch64", true);
    let x64 = tgt::axis_index("x86_64", true);
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir16, linux, a64, TAIL | OMIT_FP, &mut obj), "a64 lane mul emits");
    // Must emit indexed `fmul` (`0x0F809000` mask `0xBF80F400`) and `fmla` (`0x0F801000`), zero `dup`.
    assert(elf_text_count(&obj, 0xBF80F400, 0x0F809000) >= 4u32, "a64 indexed fmul");
    assert(elf_text_count(&obj, 0xBF80F400, 0x0F801000) >= 2u32, "a64 indexed fmla");
    assert_eq(elf_text_count(&obj, 0xBFE0FC00, 0x0E000400), 0u32);
    if cli::has_cc() {
        let drv = M"(#include <string.h>
void a64_lane_mul(const void *, const void *, void *, float, double);
int main(void) {
  float a[8] = {1.0f, 2.0f, 3.0f, 4.0f, 5.0f, 6.0f, 7.0f, 8.0f};
  double ad[2] = {2.5, -4.0};
  float b[4] = {0.5f, 1.5f, 2.5f, 3.5f};
  double bd[2] = {1.25, -3.0};
  unsigned char in0[48], in1[32], out[32];
  memcpy(in0, a, 32); memcpy(in0 + 32, ad, 16);
  memcpy(in1, b, 16); memcpy(in1 + 16, bd, 16);
  a64_lane_mul(in0, in1, out, 0.25f, 0.5);
  float rf[4]; double rd[2];
  memcpy(rf, out, 16); memcpy(rd, out + 16, 16);
  for (int i = 0; i < 4; i++) {
    float v10 = a[i] * b[2];
    float v11 = b[2] * a[4 + i];
    float want = v10 * 0.25f + v11 + a[4 + i] * 0.25f;
    if (rf[i] != want) return 1 + i;
  }
  for (int i = 0; i < 2; i++) {
    double want = ad[i] * bd[1] + 0.5 * ad[i];
    if (rd[i] != want) return 10 + i;
  }
  return 0;
}
)";
        assert_eq(run_native_with(lir16, drv, TAIL | OMIT_FP), 0);
    }

    // x86-64 AVX2: memory-source `vbroadcastss` (`0x18`) and `vbroadcastsd` (`0x19`) via 3-byte VEX `0xC4`.
    let lir32 = M"(lir ptr 8
sym @x64_bcst32 fn global
fn @x64_bcst32
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v8f32 v0 align 2
  v4 = load.f32 v1+4 align 2
  v5 = splat.v8f32 v4
  v6 = fmul.v8f32 v3, v5
  store v6, v2 align 2
  v7 = load.v4f64 v0+32 align 3
  v8 = load.f64 v1+8 align 3
  v9 = splat.v4f64 v8
  v10 = fmul.v4f64 v7, v9
  store v10, v2+32 align 3
  ret
)";
    obj.truncate(0);
    assert(object_of(lir32, linux, x64, SSE41 | WIDE, &mut obj), "x64 avx2 vbroadcast emits");
    let (at32, sz32) = elf_text(&obj);
    let mut has_vbss_mem = false;
    let mut has_vbsd_mem = false;
    for k in at32..at32 + sz32 {
        if k + 4 < at32 + sz32 && obj[k] == 0xC4 && (obj[k + 1] & 0x1F) == 2 && (obj[k + 2] & 0x07) == 5 && (obj[k + 4] & 0xC0) != 0xC0 {
            if obj[k + 3] == 0x18 {
                has_vbss_mem = true;
            }
            if obj[k + 3] == 0x19 {
                has_vbsd_mem = true;
            }
        }
    }
    assert(has_vbss_mem, "x64 avx2 emits memory-source vbroadcastss");
    assert(has_vbsd_mem, "x64 avx2 emits memory-source vbroadcastsd");

    // x86-64 AVX-512: single-use splat(load) folds into `{1to16}`/`{1to8}` (`EVEX.b = 1`, byte 3 bit 4),
    // and multi-use splat(load) emits memory-source EVEX `vbroadcastss` (`0x18`).
    let lir64 = M"(lir ptr 8
sym @x64_bcst64 fn global
fn @x64_bcst64
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v16f32 v0 align 2
  v4 = load.f32 v1+4 align 2
  v5 = splat.v16f32 v4
  v6 = fmul.v16f32 v3, v5
  store v6, v2 align 2
  v7 = load.v8f64 v0+64 align 3
  v8 = load.f64 v1+8 align 3
  v9 = splat.v8f64 v8
  v10 = fadd.v8f64 v9, v7
  store v10, v2+64 align 3
  v11 = load.f32 v1+16 align 2
  v12 = splat.v16f32 v11
  v13 = fmul.v16f32 v3, v12
  v14 = fadd.v16f32 v13, v12
  store v14, v2+128 align 2
  ret
)";
    obj.truncate(0);
    assert(object_of(lir64, linux, x64, SSE41 | WIDE | Z512, &mut obj), "x64 avx512 broadcast emits");
    let (at64, sz64) = elf_text(&obj);
    let mut has_1to16_mul = false;
    let mut has_1to8_add = false;
    let mut has_evex_vbss = false;
    for k in at64..at64 + sz64 {
        if k + 5 < at64 + sz64 && obj[k] == 0x62 {
            let map = obj[k + 1] & 0x0F;
            let b3 = obj[k + 3];
            let opc = obj[k + 4];
            let modrm = obj[k + 5];
            if map == 1 && (b3 & 0x70) == 0x50 && opc == 0x59 && (modrm & 0xC0) != 0xC0 {
                has_1to16_mul = true;
            }
            if map == 1 && (b3 & 0x70) == 0x50 && opc == 0x58 && (modrm & 0xC0) != 0xC0 {
                has_1to8_add = true;
            }
            if map == 2 && (b3 & 0x70) == 0x40 && opc == 0x18 && (modrm & 0xC0) != 0xC0 {
                has_evex_vbss = true;
            }
        }
    }
    assert(has_1to16_mul, "x64 avx512 emits vmulps {1to16}");
    assert(has_1to8_add, "x64 avx512 emits vaddpd {1to8}");
    assert(has_evex_vbss, "x64 avx512 emits memory-source vbroadcastss");
}
