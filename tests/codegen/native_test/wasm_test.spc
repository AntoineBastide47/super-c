// Native backend tests for wasm32 codegen, SIMD128, and ABI.
import tests::codegen::native_test::helpers as *;
import lir::ir as *;
import target::table as tgt;
import tests::cli_harness as cli;
import stdlib;

// A bit count of a 32-bit value truncated from a 64-bit one counts the 32 bits only: the register's bits
// above them are not the value's.
@test
fn a_narrow_bit_count_ignores_the_bits_above_it() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @pop32 fn global\nfn @pop32\n  sig (i64) -> i32\nb0(v0: i64):\n  v1 = trunc.i32 v0\n  v2 = popcnt.i32 v1\n  ret v2\n";
    let drv = "#include <stdint.h>\nint32_t pop32(int64_t);\nint main(void) {\n  return pop32(-1) != 32 || pop32(INT64_C(0x500000003)) != 2;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// wasm's relaxed SIMD where its result is the exact form's: a select of a lane mask is
// `relaxed_laneselect` of the mask's lanes, a byte lookup of indices below 16 (`and` 15) is
// `relaxed_swizzle`. They give the C results, without relaxed SIMD too.
@test
fn relaxed_simd_takes_the_determined_forms() {
    let lir = M"(lir ptr 8
sym @pick fn global
sym @look fn global
fn @pick
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v8i16 v1 align 0
  v4 = load.v8i16 v2 align 0
  v5 = vcmp.slt.v8i16 v3, v4
  v6 = vsel.v8i16 v5, v4, v3
  store v6, v0 align 0
  v7 = load.v4i32 v1 align 0
  v8 = load.v4i32 v2 align 0
  v9 = vcmp.ult.v4i32 v7, v8
  v10 = vsel.v4i32 v9, v7, v8
  store v10, v0+16 align 0
  ret
fn @look
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v16i8 v1 align 0
  v4 = load.v16i8 v2 align 0
  v5 = iconst.i8 15
  v6 = splat.v16i8 v5
  v7 = and.v16i8 v4, v6
  v8 = vop.swizzle_or_zero.v16i8 (v3, v7)
  store v8, v0 align 0
  ret
)";
    let mut wo = Vector::<u8>::new();
    let t = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&t, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), RELAXED, &mut wo),
        "the module",
    );
    // 0xFD then the LEB128 opcodes 0x10A, 0x10B (lane selects of 2- and 4-byte lanes), 0x100 (swizzle).
    let sel16: [u8; 3] = [0xFD, 0x8A, 0x02];
    let sel32: [u8; 3] = [0xFD, 0x8B, 0x02];
    let swz: [u8; 3] = [0xFD, 0x80, 0x02];
    assert(holds(&wo, sel16[0..3]) && holds(&wo, sel32[0..3]) && holds(&wo, swz[0..3]), "the relaxed forms");
    let mut wp = Vector::<u8>::new();
    assert(object_of(&t, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut wp), "the module");
    assert(!holds(&wp, sel16[0..3]) && !holds(&wp, swz[0..3]), "no relaxed form without relaxed SIMD");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
void pick(void *, const void *, const void *);
void look(uint8_t *, const uint8_t *, const uint8_t *);
int main(void) {
  for (int r = 0; r < 64; r++) {
    int16_t a[8], b[8]; uint32_t c[4], d[4];
    union { int16_t h[8]; uint32_t w[4]; } x, y;
    uint8_t out[32];
    for (int i = 0; i < 8; i++) { x.h[i] = (int16_t)(r * 131 + i * 7919); y.h[i] = (int16_t)(r * 17 - i * 3001); }
    for (int i = 0; i < 8; i++) { a[i] = x.h[i]; b[i] = y.h[i]; }
    pick(out, x.h, y.h);
    const int16_t *m = (const int16_t *)out;
    for (int i = 0; i < 8; i++) if (m[i] != (a[i] < b[i] ? b[i] : a[i])) return 1;
    for (int i = 0; i < 4; i++) { c[i] = x.w[i]; d[i] = y.w[i]; }
    const uint32_t *u = (const uint32_t *)(out + 16);
    for (int i = 0; i < 4; i++) if (u[i] != (c[i] < d[i] ? c[i] : d[i])) return 2;
    uint8_t t[16], ix[16], o[16];
    for (int i = 0; i < 16; i++) { t[i] = (uint8_t)(i * 29 + r); ix[i] = (uint8_t)(i * 37 + r * 5); }
    look(o, t, ix);
    for (int i = 0; i < 16; i++) if (o[i] != t[ix[i] & 15]) return 3;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
    assert_eq(run_wasm_relaxed(lir, drv), 0);
}

// Leading zero counts of 16 and 8 bits, every value (x86-64: the zero-extended operand's highest set bit
// against the width's, the width for 0).
@test
fn narrow_leading_zero_counts_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @lz16 fn global
sym @lz8 fn global
fn @lz16
  sig (i16) -> i32
b0(v0: i16):
  v1 = clz.i16 v0
  v2 = zext.i32 v1
  ret v2
fn @lz8
  sig (i8) -> i8
b0(v0: i8):
  v1 = clz.i8 v0
  ret v1
)";
    let drv = "#include <stdint.h>\nuint32_t lz16(uint16_t);\nuint8_t lz8(uint8_t);\nint main(void) {\n  for (uint32_t x = 0; x < 65536; x++) {\n    uint32_t n = 16;\n    for (uint32_t y = x; y != 0; y >>= 1) n--;\n    if (lz16((uint16_t)x) != n) return 1;\n    if (x < 256 && lz8((uint8_t)x) != (uint8_t)(n - 8)) return 2;\n  }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A wasm32 switch whose compares read a loaded value one after another while a case's block writes the
// value's local (it holds the merge block's parameter there): the value stays in its local
// (`wasmgen::stack_values`, `ctl_at`), for the compares past that case's `if`. Every case gives its result.
@test
fn a_wasm_switch_keeps_its_value_past_a_cases_write() {
    let lir = M"(lir ptr 8
sym @code fn global
fn @code
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.i32 v0 align 2
  v2 = iconst.i32 1
  v3 = iconst.i32 2
  v4 = iconst.i32 3
  switch v1 [0 -> b2, 9 -> b1(v2), 10 -> b1(v3), -3 -> b1(v4)] else b3
b1(v5: i32):
  ret v5
b2:
  v6 = load.i32 v0+4 align 2
  jmp b1(v6)
b3:
  v7 = load.i32 v0+4 align 2
  v8 = add.i32 v7, v7
  jmp b1(v8)
)";
    let mut obj = Vector::<u8>::new();
    let w = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&w, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    let drv = M"(#include <stdint.h>
int32_t code(const int32_t *);
int main(void) {
  int32_t p[5][2] = {{0, 5}, {9, 0}, {10, 0}, {-3, 0}, {7, 4}};
  int32_t want[5] = {5, 1, 2, 3, 8};
  for (int k = 0; k < 5; k++) {
    if (code(p[k]) != want[k]) return 1 + k;
  }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// wasm32 values whose one reader comes later in their block and reads them in the order they were made stay
// on the operand stack (`wasmgen::stack_order`): `inord`'s two shifts feed its difference with no local
// (local.get 0, i32.const 24, i32.shr_u, local.get 0, i32.const 8, i32.shl, i32.sub, end); `rev` reads
// them the other way, so the first one made goes through its local. `comm`'s sum reads them the other way
// too, but a sum reads either first: both stay (i32.shl, local.get 0, i32.const 24, i32.shr_u, i32.add).
// `shm`'s count masked to 31 is the shift's own (`lv::FOLD_SHAMT`: its body local.get 0, local.get 1, i32.shl).
// `qeq` compares two loads, then writes the second's local again inside an `if`: both stay on the stack, the
// second's write a `local.tee`. All give the C results.
@test
fn values_read_in_order_stay_on_the_wasm_stack() {
    let lir = M"(lir ptr 8
sym @inord fn global
sym @rev fn global
sym @twice fn global
sym @comm fn global
sym @rotl fn global
sym @shm fn global
sym @qeq fn global
fn @inord
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 24
  v2 = lshr.i32 v0, v1
  v3 = iconst.i32 8
  v4 = shl.i32 v0, v3
  v5 = sub.i32 v2, v4
  ret v5
fn @rev
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 24
  v2 = lshr.i32 v0, v1
  v3 = iconst.i32 8
  v4 = shl.i32 v0, v3
  v5 = sub.i32 v4, v2
  ret v5
fn @twice
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 24
  v2 = lshr.i32 v0, v1
  v3 = iconst.i32 8
  v4 = shl.i32 v0, v3
  v5 = sub.i32 v2, v4
  v6 = mul.i32 v5, v2
  ret v6
fn @comm
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 9
  v2 = shl.i32 v0, v1
  v3 = iconst.i32 24
  v4 = lshr.i32 v0, v3
  v5 = add.i32 v4, v2
  ret v5
fn @rotl
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 8
  v2 = shl.i32 v0, v1
  v3 = iconst.i32 24
  v4 = lshr.i32 v0, v3
  v5 = or.i32 v4, v2
  ret v5
fn @shm
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 31
  v3 = and.i32 v1, v2
  v4 = shl.i32 v0, v3
  ret v4
fn @qeq
  sig (ptr, ptr) -> i8
b0(v0: ptr, v1: ptr):
  v2 = load.i32 v0 align 2
  v3 = load.i32 v1 align 2
  v4 = icmp.eq v2, v3
  br v4, b1, b4
b1:
  v5 = load.i32 v0+4 align 2
  v6 = load.i32 v1+4 align 2
  v7 = icmp.eq v5, v6
  br v7, b2, b3(v7)
b2:
  v8 = load.i32 v0+8 align 2
  v9 = load.i32 v1+8 align 2
  v10 = icmp.eq v8, v9
  ret v10
b3(v11: i8):
  ret v11
b4:
  ret v4
)";
    let mut obj = Vector::<u8>::new();
    let w = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&w, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    // The whole body: its size (13), no locals (the shifts' went with their accesses), the code.
    let inord: [u8; 14] = [0x0D, 0x00, 0x20, 0x00, 0x41, 0x18, 0x76, 0x20, 0x00, 0x41, 0x08, 0x74, 0x6B, 0x0B];
    assert(holds(&obj, inord[0..14]), "inord");
    // `twice` reads its first shift again after the difference: its write stays, a `local.tee` (i32.shr_u,
    // local.tee), and the difference takes it from the stack (i32.shl, i32.sub).
    let tee: [u8; 2] = [0x76, 0x22];
    let sub: [u8; 2] = [0x74, 0x6B];
    assert(holds(&obj, tee[0..2]) && holds(&obj, sub[0..2]), "twice");
    let comm: [u8; 7] = [0x74, 0x20, 0x00, 0x41, 0x18, 0x76, 0x6A];
    assert(holds(&obj, comm[0..7]), "comm");
    // The whole body: its size (7), no locals, `local.get 0; i32.const 8; i32.rotl; end`.
    let rotl: [u8; 8] = [0x07, 0x00, 0x20, 0x00, 0x41, 0x08, 0x77, 0x0B];
    assert(holds(&obj, rotl[0..8]), "rotl");
    // The whole body: its size (7), no locals, the code.
    let shm: [u8; 8] = [0x07, 0x00, 0x20, 0x00, 0x20, 0x01, 0x74, 0x0B];
    assert(holds(&obj, shm[0..8]), "shm");
    // local.get 0, i32.load, local.get 1, i32.load, i32.eq (no dead `local.tee` on the second load).
    let qeq: [u8; 11] = [0x20, 0x00, 0x28, 0x02, 0x00, 0x20, 0x01, 0x28, 0x02, 0x00, 0x46];
    assert(holds(&obj, qeq[0..11]), "qeq");
    let drv = M"(#include <stdint.h>
int32_t inord(int32_t);
int32_t rev(int32_t);
int32_t twice(int32_t);
int32_t comm(int32_t);
int32_t rotl(int32_t);
int32_t shm(int32_t, int32_t);
_Bool qeq(const uint32_t *, const uint32_t *);
int main(void) {
  static const uint32_t q[4][3] = {{1, 2, 3}, {1, 2, 3}, {1, 2, 4}, {0, 2, 3}};
  for (int i = 0; i < 4; i++)
    for (int k = 0; k < 4; k++)
      if (qeq(q[i], q[k]) != (q[i][0] == q[k][0] && q[i][1] == q[k][1] && q[i][2] == q[k][2])) return 5;
  int32_t xs[4] = {0x12345678, -1, 7, -0x7fffffff};
  for (int k = 0; k < 4; k++) {
    uint32_t x = (uint32_t)xs[k];
    if ((uint32_t)inord(xs[k]) != (x >> 24) - (x << 8) || (uint32_t)rev(xs[k]) != (x << 8) - (x >> 24)) return 1;
    if ((uint32_t)twice(xs[k]) != ((x >> 24) - (x << 8)) * (x >> 24)) return 2;
    if ((uint32_t)comm(xs[k]) != (x >> 24) + (x << 9)) return 3;
    if ((uint32_t)rotl(xs[k]) != ((x << 8) | (x >> 24))) return 6;
    for (int n = 0; n < 70; n += 13) {
      if ((uint32_t)shm(xs[k], n) != x << (n & 31)) return 4;
    }
  }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// A wasm32 loop with an unlikely block inside emits that block in place, so the values live across it
// keep their ranges (`live::in_place`): the counter's next value takes the counter's local, and the back
// edge moves nothing (local.get L, i32.const 1, i32.add, local.tee L). Both targets give the C result.
@test
fn a_wasm_loops_rare_block_keeps_its_counters_local() {
    let lir = M"(lir ptr 8
sym @slow fn global noinline
sym @count fn global
fn @slow
  sig (ptr) -> void
b0(v0: ptr):
  v1 = iconst.i32 1000
  store v1, v0 align 2
  ret
fn @count
  sig (ptr, i32) -> i32
b0(v0: ptr, v1: i32):
  v2 = iconst.i32 0
  v3 = iconst.i32 1
  v4 = icmp.ne v1, v2
  br v4, b1(v2, v2), b4(v2)
b1(v5: i32, v6: i32):
  v7 = load.i32 v0 align 2
  v8 = icmp.eq v7, v5
  br v8, b2, b3
b2: unlikely
  call @slow(v0) : (ptr) -> void
  jmp b3
b3:
  v9 = add.i32 v6, v5
  v10 = add.i32 v5, v3
  v11 = icmp.ult v10, v1
  br v11, b1(v10, v9), b4(v9)
b4(v12: i32):
  ret v12
)";
    let mut obj = Vector::<u8>::new();
    let w = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&w, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    let mut joined = false;
    for l in 0..8u8 {
        let step: [u8; 7] = [0x20, l, 0x41, 0x01, 0x6A, 0x22, l];
        joined = joined || holds(&obj, step[0..7]);
    }
    assert(joined, "the counter's next value takes its local");
    let drv = M"(#include <stdint.h>
int32_t count(int32_t *, int32_t);
int main(void) {
  int32_t f = 3;
  /* 0..9 sum to 45; slow runs at i = 3 and sets the flag past the loop. */
  if (count(&f, 10) != 45 || f != 1000) return 1;
  if (count(&f, 0) != 0) return 2;
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// A select whose side truncates a 64-bit value to 8 bits that its condition bounds (`live::bounded_side`)
// builds on wasm32 and gives the value below the bound, 0 above.
@test
fn a_bounded_truncation_of_a_64_bit_value_selects() {
    let lir = M"(lir ptr 8
sym @lo fn global
fn @lo
  sig (i64) -> i8
b0(v0: i64):
  v1 = iconst.i64 200
  v2 = icmp.ult v0, v1
  v3 = trunc.i8 v0
  v4 = iconst.i8 0
  v5 = select.i8 v2, v3, v4
  ret v5
)";
    let mut obj = Vector::<u8>::new();
    let w = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&w, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    let drv = M"(#include <stdint.h>
uint8_t lo(uint64_t);
int main(void) {
  return lo(199) == 199 && lo(200) == 0 && lo(0x100000005ull) == 0 && lo(7) == 7 ? 0 : 1;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// A wasm32 frame only a failure path uses (the slots a rare block that does not return fills, as a panic's
// message parts; their addresses made in the entry block) is set up where that path starts
// (`wasmgen::lazy_frame`): the fast path moves no stack pointer, so the object writes `__stack_pointer`
// (`global.set` and its relocatable index, 24 80 80 80 80 00) once, on the panic path, not twice. Both
// paths run.
@test
fn a_frame_only_a_panic_uses_is_set_up_on_its_path() {
    let lir = M"(lir ptr 8
sym @at fn global
sym @hook fn global
fn @at
  layout l0 size 8 align 2 [0 i32, 4 i32]
  sig (ptr, i32, i32) -> i32
  slot s0 size 8 align 2
  slot s1 size 8 align 2
b0(v0: ptr, v1: i32, v2: i32):
  v3 = slotaddr s0
  v4 = slotaddr s1
  v5 = icmp.ult v2, v1
  br v5, b1, b2
b1:
  v6 = ptradd v0, v2 * 4
  v7 = load.i32 v6 align 2
  ret v7
b2: unlikely
  store v2, v3 align 2
  store v1, v3+4 align 2
  store v1, v4 align 2
  store v2, v4+4 align 2
  call @hook(v3, v4) : (l0, l0) -> void
  unreachable
)";
    let mut obj = Vector::<u8>::new();
    let w = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&w, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    let mut sets: u32 = 0;
    for x in 0..obj.len() - 6 {
        sets += (obj[x] == 0x24 && obj[x + 1] == 0x80 && obj[x + 2] == 0x80 && obj[x + 3] == 0x80 && obj[x + 4] == 0x80 && obj[x + 5] == 0x00) as u32;
    }
    assert(sets <= 1, "no stack pointer write on the fast path");
    let drv = M"(#include <stdint.h>
#include <stdlib.h>
typedef struct { int32_t a, b; } P;
int32_t at(const int32_t *, int32_t, int32_t);
void hook(P x, P y) { exit(x.a == 5 && x.b == 3 && y.a == 3 && y.b == 5 ? 7 : 3); }
int main(void) {
  int32_t a[3] = {5, 7, 9};
  if (at(a, 3, 0) + at(a, 3, 2) != 14) return 1;
  at(a, 3, 5);
  return 2;
}
)";
    // `run_wasm` gives 0 without a wasi-sdk.
    if cli::has_cc() && stdlib::get_env("WASI_SDK_PATH").is_some() {
        assert_eq(run_wasm(lir, drv), 7);
    }
}

// wasm32 keeps a value the next instruction reads on the operand stack: neither `local.set` nor
// `local.get` when nothing reads it again, `local.tee` when an instruction does; an equality with 0 is
// `eqz`; a body that ends in its return ends without it. Each runs as before.
@test
fn wasm_values_stay_on_the_stack() {
    let lir = M"(lir ptr 8
sym @sq1 fn global
sym @tw fn global
sym @isz fn global
fn @sq1
  sig (i32) -> i32
b0(v0: i32):
  v1 = mul.i32 v0, v0
  v2 = iconst.i32 1
  v3 = add.i32 v1, v2
  ret v3
fn @tw
  sig (i32) -> i32
b0(v0: i32):
  v1 = mul.i32 v0, v0
  v2 = add.i32 v1, v1
  ret v2
fn @isz
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = icmp.eq v0, v1
  v3 = zext.i32 v2
  ret v3
)";
    let mut obj = Vector::<u8>::new();
    let t = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&t, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    // local.get 0, local.get 0, i32.mul, then: i32.const 1, i32.add, end; local.tee 0 (the parameter's
    // local, free past the product), local.get 0, i32.add, end; and local.get 0, i32.eqz, end.
    let sq1: [u8; 9] = [0x20, 0x00, 0x20, 0x00, 0x6C, 0x41, 0x01, 0x6A, 0x0B];
    let tw: [u8; 11] = [0x20, 0x00, 0x20, 0x00, 0x6C, 0x22, 0x00, 0x20, 0x00, 0x6A, 0x0B];
    let isz: [u8; 4] = [0x20, 0x00, 0x45, 0x0B];
    assert(holds(&obj, sq1[0..9]), "sq1");
    assert(holds(&obj, tw[0..11]), "tw");
    assert(holds(&obj, isz[0..4]), "isz");
    let drv = M"(#include <stdint.h>
int32_t sq1(int32_t);
int32_t tw(int32_t);
int32_t isz(int32_t);
int main(void) {
  for (int32_t x = -3; x < 4; x++) {
    if (sq1(x) != x * x + 1 || tw(x) != 2 * x * x || isz(x) != (x == 0)) return 1;
  }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// wasm32 locals: a loop's parameters take the entry parameters' locals their first edge passes, so that edge
// and an exit's edge into a block that returns its parameter move nothing; a truncation of a value that
// fits, or one a select takes only where its condition bounds the value, masks nothing; a parameter one
// instruction reads right after its only edge, and a value a return reads right after its write, stay on
// the stack; a comparison only
// a select reads is computed at the select, inverted when a constant true side goes second. Each runs as
// before.
@test
fn wasm_locals_follow_their_values() {
    let lir = M"(lir ptr 8
sym @gcd fn global
sym @sat fn global
sym @hi8 fn global
sym @mid8 fn global
sym @pick fn global
sym @sat2 fn global
sym @sw fn global
fn @gcd
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = icmp.eq v1, v2
  br v3, b3, b1(v0, v1)
b1(v4: i32, v5: i32):
  v6 = urem.i32 v4, v5
  v7 = icmp.eq v6, v2
  br v7, b2(v5), b1(v5, v6)
b2(v8: i32):
  ret v8
b3:
  ret v0
fn @sat
  sig (i8, i8) -> i8
b0(v0: i8, v1: i8):
  v2 = iconst.i32 255
  v3 = iconst.i8 -1
  v4 = zext.i32 v0
  v5 = zext.i32 v1
  v6 = add.i32 v4, v5
  v7 = trunc.i8 v6
  v8 = icmp.ugt v6, v2
  v9 = select.i8 v8, v3, v7
  ret v9
fn @hi8
  sig (i32) -> i8
b0(v0: i32):
  v1 = iconst.i32 24
  v2 = lshr.i32 v0, v1
  v3 = trunc.i8 v2
  ret v3
fn @mid8
  sig (i32) -> i8
b0(v0: i32):
  v1 = iconst.i32 16
  v2 = lshr.i32 v0, v1
  v3 = trunc.i8 v2
  ret v3
fn @pick
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 7
  v2 = iconst.i32 0
  v3 = icmp.eq v0, v2
  br v3, b1(v1), b2
b1(v4: i32):
  ret v4
b2:
  v5 = iconst.i32 9
  ret v5
fn @sat2
  sig (i8, i8) -> i8
b0(v0: i8, v1: i8):
  v2 = iconst.i32 256
  v3 = iconst.i8 -1
  v4 = zext.i32 v0
  v5 = zext.i32 v1
  v6 = add.i32 v4, v5
  v7 = trunc.i8 v6
  v8 = icmp.ult v6, v2
  v9 = select.i8 v8, v7, v3
  ret v9
fn @sw
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 2
  v3 = iconst.i32 5
  v4 = iconst.i32 3
  v5 = iconst.i32 1
  switch v0 [0 -> b4, 1 -> b3, 2 -> b2] else b1
b1:
  v6 = sub.i32 v1, v2
  ret v6
b2:
  v7 = xor.i32 v1, v3
  ret v7
b3:
  v8 = mul.i32 v1, v4
  ret v8
b4:
  v9 = add.i32 v1, v5
  ret v9
)";
    let mut obj = Vector::<u8>::new();
    let t = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&t, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    // pick: if, i32.const 7, return: the edge's write and the return's read of the parameter go.
    let pick: [u8; 5] = [0x04, 0x40, 0x41, 0x07, 0x0F];
    assert(holds(&obj, pick[0..5]), "pick");
    // gcd: end of the early return, loop, local.get 0, local.get 1, i32.rem_u (no copy into the loop's
    // locals); i32.eqz, if, local.get 1, return (no copy into the exit's).
    let gcd_in: [u8; 8] = [0x0B, 0x03, 0x40, 0x20, 0x00, 0x20, 0x01, 0x70];
    let gcd_out: [u8; 6] = [0x45, 0x04, 0x40, 0x20, 0x01, 0x0F];
    // sat: local.get 0, local.get 1, i32.add, local.tee 1, i32.const 255, local.get 1, i32.const 255,
    // i32.le_u, select, end.
    let sat: [u8; 17] = [
        0x20,
        0x00,
        0x20,
        0x01,
        0x6A,
        0x22,
        0x01,
        0x41,
        0xFF,
        0x01,
        0x20,
        0x01,
        0x41,
        0xFF,
        0x01,
        0x4D,
        0x1B,
    ];
    // hi8: local.get 0, i32.const 24, i32.shr_u, end; mid8 masks: i32.const 16, i32.shr_u, i32.const 255,
    // i32.and.
    // sat2: i32.add, local.tee 1, i32.const 255, local.get 1, i32.const 256, i32.lt_u, select.
    let sat2: [u8; 13] = [0x6A, 0x22, 0x01, 0x41, 0xFF, 0x01, 0x20, 0x01, 0x41, 0x80, 0x02, 0x49, 0x1B];
    // sw: local.get 1, i32.const 1, i32.add, return: the sum, whose local the switch's value had, stays
    // on the stack though the next compare reads that local.
    let sw: [u8; 6] = [0x20, 0x01, 0x41, 0x01, 0x6A, 0x0F];
    let hi8: [u8; 6] = [0x20, 0x00, 0x41, 0x18, 0x76, 0x0B];
    let mid8: [u8; 7] = [0x41, 0x10, 0x76, 0x41, 0xFF, 0x01, 0x71];
    assert(holds(&obj, gcd_in[0..8]), "gcd's loop");
    assert(holds(&obj, gcd_out[0..6]), "gcd's exit");
    assert(holds(&obj, sat[0..17]), "sat");
    assert(holds(&obj, sat2[0..13]), "sat2");
    assert(holds(&obj, sw[0..6]), "sw");
    assert(holds(&obj, hi8[0..6]), "hi8");
    assert(holds(&obj, mid8[0..7]), "mid8");
    let drv = M"(#include <stdint.h>
uint32_t gcd(uint32_t, uint32_t);
uint8_t sat(uint8_t, uint8_t);
uint8_t hi8(uint32_t);
uint8_t mid8(uint32_t);
int32_t pick(int32_t);
uint8_t sat2(uint8_t, uint8_t);
uint32_t sw(uint32_t, uint32_t);
static uint32_t ref(uint32_t a, uint32_t b) { while (b) { uint32_t r = a % b; a = b; b = r; } return a; }
int main(void) {
  for (uint32_t a = 0; a < 40; a++) {
    for (uint32_t b = 0; b < 40; b++) {
      if (gcd(a * 7, b * 3) != ref(a * 7, b * 3)) return 1;
      unsigned s = (a * 13 + b * 7) & 255, u = (a * 5 + b * 11) & 255;
      if (sat(s, u) != (s + u > 255 ? 255 : s + u) || sat2(s, u) != sat(s, u)) return 2;
      uint32_t x = a * 0x9E3779B9u + b * 0x85EBCA6Bu;
      if (hi8(x) != (x >> 24) || mid8(x) != ((x >> 16) & 255)) return 3;
      if (pick((int32_t)a - 3) != (a == 3 ? 7 : 9)) return 4;
      uint32_t e = a % 5;
      if (sw(e, b) != (e == 0 ? b + 1 : e == 1 ? b * 3 : e == 2 ? (b ^ 5) : b - 2)) return 5;
    }
  }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// wasm32: an edge that passes one value to two parameters of a loop header, the value live on past the
// loop on another path: each parameter takes its own local, though the value's local may go to one.
@test
fn wasm_one_argument_to_two_parameters_keeps_two_locals() {
    let lir = M"(lir ptr 8
sym @two fn global
fn @two
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = icmp.sle v0, v2
  br v3, b4, b1(v2, v1, v1)
b1(v4: i32, v5: i32, v6: i32):
  v7 = icmp.slt v4, v0
  br v7, b2, b3
b2:
  v8 = add.i32 v5, v4
  v9 = iconst.i32 1
  v10 = shl.i32 v6, v9
  v11 = add.i32 v10, v9
  v12 = add.i32 v4, v9
  jmp b1(v12, v8, v11)
b3:
  v13 = iconst.i32 1000
  v14 = mul.i32 v5, v13
  v15 = add.i32 v14, v6
  ret v15
b4:
  v16 = sub.i32 v2, v1
  ret v16
)";
    let drv = M"(#include <stdint.h>
int32_t two(int32_t, int32_t);
int main(void) {
  return two(5, 3) == 13127 && two(0, 3) == -3 && two(2, 10) == 11043 ? 0 : 1;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// wasm32: a signed sum whose overflow flag is read takes a local of its own, apart from its operands'
// locals, which the flag reads after the sum: no copy (`local.get x`, `local.set y`). The flag, which only
// the select reads, is computed there as `(b < 0) ^ (sum < a)` (`i32.lt_s`, `i32.xor`, `select`). `@sd`'s
// difference flags `(b < 0) ^ (a < d)`, `@s64`'s 64-bit sum likewise. They give the C results.
@test
fn wasm_signed_overflow_sums_take_their_own_local() {
    let lir = M"(lir ptr 8
sym @ss fn global
sym @sd fn global
sym @s64 fn global
fn @ss
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 31
  v3 = iconst.i32 2147483647
  v4 = ashr.i32 v1, v2
  v5 = xor.i32 v4, v3
  v6, v7 = addo.s.i32 v0, v1
  v8 = select.i32 v7, v5, v6
  ret v8
fn @sd
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 7
  v3, v4 = subo.s.i32 v0, v1
  v5 = select.i32 v4, v2, v3
  ret v5
fn @s64
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 7
  v3, v4 = addo.s.i64 v0, v1
  v5 = select.i64 v4, v2, v3
  ret v5
)";
    let drv = M"(#include <stdint.h>
int32_t ss(int32_t, int32_t);
int32_t sd(int32_t, int32_t);
int64_t s64(int64_t, int64_t);
int main(void) {
  static const int32_t v[6] = {0, 1, -1, 1000, INT32_MAX, INT32_MIN};
  for (int i = 0; i < 6; i++)
    for (int k = 0; k < 6; k++) {
      int64_t s = (int64_t)v[i] + v[k];
      int32_t e = s > INT32_MAX ? INT32_MAX : s < INT32_MIN ? INT32_MIN : (int32_t)s;
      if (ss(v[i], v[k]) != e) return 1;
      int64_t d = (int64_t)v[i] - v[k];
      if (sd(v[i], v[k]) != (d > INT32_MAX || d < INT32_MIN ? 7 : (int32_t)d)) return 2;
      int64_t a = (int64_t)v[i] << 32 | (uint32_t)v[k], b = (int64_t)v[k] << 32 | (uint32_t)v[i];
      int64_t r;
      if (s64(a, b) != (__builtin_add_overflow(a, b, &r) ? 7 : r)) return 3;
    }
  return 0;
}
)";
    let mut obj = Vector::<u8>::new();
    let w = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&w, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    for x in 0..5u8 {
        for y in 0..5u8 {
            let cp: [u8; 4] = [0x20, x, 0x21, y];
            assert(x == y || !holds(&obj, cp[0..4]), "a copy");
        }
    }
    let sel: [u8; 3] = [0x48, 0x73, 0x1B];
    assert(holds(&obj, sel[0..3]), "the flag at the select");
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// wasm32: a value its reader takes off the stack leaves no write to its local even when the local's next
// write comes past a control instruction, if every read of that local sees a write before it with none
// between: `@mx`'s second load each round (`v128.load` at offset 16, no `local.tee`), whose local the
// maximum after the loop takes. It gives the C result.
@test
fn wasm_stack_values_drop_writes_no_read_sees() {
    let lir = M"(lir ptr 8
sym @mx fn global
fn @mx
  sig (ptr, i32) -> i32
b0(v0: ptr, v1: i32):
  v2 = iconst.i32 0
  v3 = iconst.i32 8
  v4 = load.v4i32 v0 align 2
  jmp b1(v2, v4, v4)
b1(v5: i32, v6: v4i32, v7: v4i32):
  v8 = ptradd v0, v5 * 4 inbounds
  v9 = load.v4i32 v8 align 2
  v10 = vop.max.s.v4i32 (v9, v6)
  v11 = load.v4i32 v8+16 align 2
  v12 = vop.max.s.v4i32 (v11, v7)
  v13 = add.i32 v5, v3
  v14 = icmp.ult v13, v1
  br v14, b1(v13, v10, v12), b2
b2:
  v15 = vop.max.s.v4i32 (v12, v10)
  v16 = vop.reduce_max.s.i32 (v15)
  ret v16
)";
    let drv = M"(#include <stdint.h>
int32_t mx(const int32_t *, int32_t);
int main(void) {
  static int32_t a[24];
  for (int i = 0; i < 24; i++) a[i] = (i * 37) % 23 - 11;
  a[13] = 99;
  return mx(a, 24) != 99;
}
)";
    let mut obj = Vector::<u8>::new();
    let w = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&w, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    let ld: [u8; 4] = [0x00, 0x02, 0x10, 0x22];
    assert(!holds(&obj, ld[0..4]), "mx");
    let ld0: [u8; 3] = [0x00, 0x02, 0x10];
    assert(holds(&obj, ld0[0..3]), "the load");
    if cli::has_cc() {
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// wasm32: a `br` to the code right after the `end`s that follow it goes (those labels of no block type, the
// last not a loop's): `@up`'s loop exit falls out of the loop and its block (`i32.lt_u`, `br_if 0`, `end`,
// `end`, no `br 1`). `@fb`'s loop branches back on the inverted exit test, its edges moving nothing, and
// falls to the exit (`i32.ge_u`, `br_if 0`, `end`, `end`). They give the C results.
@test
fn wasm_branches_to_the_code_after_their_ends_go() {
    let lir = M"(lir ptr 8
sym @up fn global
sym @fb fn global
fn @up
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = iconst.i32 1
  v4 = icmp.eq v1, v2
  br v4, b2(v1), b1(v2)
b1(v5: i32):
  v6 = add.i32 v5, v3
  v7 = icmp.ult v6, v0
  br v7, b1(v6), b2(v6)
b2(v8: i32):
  v9 = add.i32 v8, v1
  ret v9
fn @fb
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 2
  v3 = iconst.i32 1
  v4 = icmp.ult v0, v2
  br v4, b2(v1, v0), b1(v0, v1)
b1(v5: i32, v6: i32):
  v7 = sub.i32 v5, v3
  v8 = call.i32 @fb(v7) : (i32) -> i32
  v9 = add.i32 v6, v8
  v10 = sub.i32 v5, v2
  v11 = icmp.ult v10, v2
  br v11, b2(v9, v10), b1(v10, v9)
b2(v12: i32, v13: i32):
  v14 = add.i32 v12, v13
  ret v14
)";
    let drv = M"(#include <stdint.h>
uint32_t up(uint32_t, uint32_t);
uint32_t fb(uint32_t);
int main(void) {
  for (uint32_t n = 0; n < 6; n++)
    for (uint32_t m = 0; m < 3; m++)
      if (up(n, m) != (m == 0 ? 0 : (n > 1 ? n : 1) + m)) return 1;
  uint32_t f0 = 0, f1 = 1;
  for (uint32_t n = 0; n < 20; n++) {
    if (fb(n) != f0) return 2;
    uint32_t s = f0 + f1;
    f0 = f1;
    f1 = s;
  }
  return 0;
}
)";
    let mut obj = Vector::<u8>::new();
    let w = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&w, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    let tail: [u8; 5] = [0x49, 0x0D, 0x00, 0x0B, 0x0B];
    assert(holds(&obj, tail[0..5]), "up");
    let fb: [u8; 5] = [0x4F, 0x0D, 0x00, 0x0B, 0x0B];
    assert(holds(&obj, fb[0..5]), "fb");
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// wasm32: a select of -1 and a comparison's bit under a comparison of the same values that never holds with
// it is that bit less the condition's: `@c3` (`a > b` less `a < b`: `i32.gt_s`, ..., `i32.lt_s`,
// `i32.sub`) and `@c3u` (`b <u a` less `a <u b`). `@c3n`'s `<=` and `>=` both hold for equal values: a
// select. They give the C results.
@test
fn wasm_three_way_comparisons_subtract_their_bits() {
    let lir = M"(lir ptr 8
sym @c3 fn global
sym @c3u fn global
sym @c3n fn global
fn @c3
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 -1
  v3 = icmp.slt v0, v1
  v4 = icmp.sgt v0, v1
  v5 = zext.i32 v4
  v6 = select.i32 v3, v2, v5
  ret v6
fn @c3u
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 -1
  v3 = icmp.ult v0, v1
  v4 = icmp.ult v1, v0
  v5 = zext.i32 v4
  v6 = select.i32 v3, v2, v5
  ret v6
fn @c3n
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 -1
  v3 = icmp.sle v0, v1
  v4 = icmp.sge v0, v1
  v5 = zext.i32 v4
  v6 = select.i32 v3, v2, v5
  ret v6
)";
    let drv = M"(#include <stdint.h>
int32_t c3(int32_t, int32_t);
int32_t c3u(uint32_t, uint32_t);
int32_t c3n(int32_t, int32_t);
int main(void) {
  static const int32_t v[5] = {-7, -1, 0, 1, 2147483647};
  for (int i = 0; i < 5; i++)
    for (int k = 0; k < 5; k++) {
      int32_t a = v[i], b = v[k];
      uint32_t ua = (uint32_t)a, ub = (uint32_t)b;
      if (c3(a, b) != (a < b ? -1 : a > b)) return 1;
      if (c3u(ua, ub) != (ua < ub ? -1 : ub < ua)) return 2;
      if (c3n(a, b) != (a <= b ? -1 : a >= b)) return 3;
    }
  return 0;
}
)";
    let mut obj = Vector::<u8>::new();
    let w = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&w, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    let s: [u8; 7] = [0x4A, 0x20, 0x00, 0x20, 0x01, 0x48, 0x6B];
    let u: [u8; 11] = [0x20, 0x01, 0x20, 0x00, 0x49, 0x20, 0x00, 0x20, 0x01, 0x49, 0x6B];
    assert(holds(&obj, s[0..7]) && holds(&obj, u[0..11]), "c3");
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// wasm32: constant-size memset and non-overlapping memcpy up to 128 B emit inline v128/i64 stores
// instead of `memory.fill` (`0xFC 0x0B`) or `memory.copy` (`0xFC 0x0A`) bulk-memory hostcalls.
@test
fn wasm_small_const_memset_and_memcpy_inline_without_bulk_ops() {
    let small = M"(lir ptr 4
sym @f64 fn global
sym @c128 fn global
fn @f64
  sig (ptr, i8) -> void
b0(v0: ptr, v1: i8):
  v2 = iconst.i32 64
  memset v0, v1, v2
  ret
fn @c128
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = iconst.i32 128
  memcpy v0, v1, v2
  ret
)";
    let large = M"(lir ptr 4
sym @f256 fn global
fn @f256
  sig (ptr, i8) -> void
b0(v0: ptr, v1: i8):
  v2 = iconst.i32 256
  memset v0, v1, v2
  ret
)";
    let mut ws = Vector::<u8>::new();
    let mut wl = Vector::<u8>::new();
    assert(object_of(small, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut ws), "small wasm");
    assert(object_of(large, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut wl), "large wasm");
    let mut small_bulk = false;
    for k in 0..ws.len() - 2 {
        if ws[k] == 0xFC && (ws[k + 1] == 0x0A || ws[k + 1] == 0x0B) && ws[k + 2] == 0x00 {
            small_bulk = true;
        }
    }
    let mut large_bulk = false;
    for k in 0..wl.len() - 2 {
        if wl[k] == 0xFC && wl[k + 1] == 0x0B && wl[k + 2] == 0x00 {
            large_bulk = true;
        }
    }
    assert(!small_bulk, "wasm32 <=128B memset/memcpy must inline without memory.fill/copy");
    assert(large_bulk, "wasm32 256B memset should still use memory.fill");
}

// wasm32: a loop's new value takes the local of the parameter it passes to when nothing reads that
// parameter after it: `@bits`'s back edge moves nothing, nor `@bx`'s, whose sum the exit edge passes
// too (no `local.get x`, `local.set y`). `@fib` reads its parameter `b` after its sum
// (`b | 0`, passed on as `a`): the sum keeps its own local. They give the C results.
@test
fn wasm_loop_values_take_their_parameters_locals() {
    let lir = M"(lir ptr 8
sym @bits fn global
sym @fib fn global
sym @bx fn global
fn @bits
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 1
  jmp b1(v0, v1)
b1(v3: i32, v4: i32):
  v5 = and.i32 v3, v2
  v6 = add.i32 v4, v5
  v7 = lshr.i32 v3, v2
  v8 = icmp.ne v7, v1
  br v8, b1(v7, v6), b2
b2:
  ret v6
fn @fib
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 1
  jmp b1(v1, v2, v0)
b1(v3: i32, v4: i32, v5: i32):
  v6 = icmp.eq v5, v1
  br v6, b3, b2
b2:
  v7 = add.i32 v3, v4
  v8 = sub.i32 v5, v2
  v9 = or.i32 v4, v1
  jmp b1(v9, v7, v8)
b3:
  ret v3
fn @bx
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 1
  jmp b1(v0, v1)
b1(v3: i32, v4: i32):
  v5 = and.i32 v3, v2
  v6 = add.i32 v4, v5
  v7 = lshr.i32 v3, v2
  v8 = icmp.ne v7, v1
  br v8, b1(v7, v6), b2(v6)
b2(v9: i32):
  ret v9
)";
    let drv = M"(#include <stdint.h>
uint32_t bits(uint32_t);
uint32_t fib(uint32_t);
uint32_t bx(uint32_t);
int main(void) {
  static const uint32_t v[5] = {0, 1, 7, 0x80000001u, 0xFFFFFFFFu};
  for (int i = 0; i < 5; i++)
    if (bits(v[i]) != (uint32_t)__builtin_popcount(v[i]) || bx(v[i]) != bits(v[i])) return 1;
  uint32_t a = 0, b = 1;
  for (uint32_t n = 0; n < 40; n++) {
    if (fib(n) != a) return 2;
    uint32_t s = a + b;
    a = b;
    b = s;
  }
  return 0;
}
)";
    // `@bits` alone: its loop ends `i32.shr_u`, `local.tee 1`, `br_if 0` (the shift into its parameter's
    // local, the sum in its own: no moves).
    let fb = lir.find("fn @fib") as usize;
    let w = format("lir ptr 4\nsym @bits fn global\n{}", lir.slice(lir.find("fn @bits") as usize, fb));
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(&w, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    let tail: [u8; 5] = [0x76, 0x22, 0x01, 0x0D, 0x00];
    assert(holds(&obj, tail[0..5]), "bits");
    let xs = lir.find("fn @bx") as usize;
    let wx = format("lir ptr 4\nsym @bx fn global\n{}", lir.slice(xs, lir.len()));
    obj.truncate(0);
    assert(
        object_of(&wx, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    for x in 0..4u8 {
        for y in 0..4u8 {
            let cp: [u8; 4] = [0x20, x, 0x21, y];
            assert(x == y || !holds(&obj, cp[0..4]), "bx");
        }
    }
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// wasm32: an operation whose first operand stays (a constant, a parameter) computes its second where it
// reads it, no local between: `@np`'s `-1 >> clz(x - 1)` is `i32.const -1`, `local.get 0`, `i32.const 1`,
// `i32.sub`, `i32.clz`, `i32.shr_u`. `@bs`'s byte swap reads its parameter's local twice, no copy. `@chk`'s
// overflow flag, which only the select reads, is computed there (`local.get 0`, `i32.lt_u`, `select`), and
// the select's constant goes before the sum, which stays on the stack (`i32.const 0`, ..., `i32.add`,
// `local.tee`).
// `@mh`'s 64-bit high product splits each parameter from its own local (`local.get 0`, `i64.const 32`,
// `i64.shr_u`), no copy; `@two`'s lane sums read the vector's own local (no `local.get`, `local.tee`).
// `@sx`'s store of `a * x[2] + p[0]` computes the whole sum after its address (`f32.add` then
// `f32.store`, no local), and `@vx`'s of `y * x + p` on four lanes too, `x` from the block before
// (`f32x4.add` then `v128.store`). `@dq`'s sum of the quotient and the remainder made right before it
// computes the remainder after the quotient (`i32.mul`, `i32.sub`, `i32.add`), and `@tb`'s shift its
// count past its folded mask (`i64.extend_i32_u`, `i64.shl`, `i64.shr_u`). `@rv`'s lane reversal reads its
// vector once, a scratch local as the shuffle's unread second operand (no `local.tee x`, `local.get x`).
// `@p5`'s `x * (x * x)^2` computes the moved square of the square first, the square on the stack
// (`i32.mul`, `local.tee 1`, `local.get 1`, `i32.mul`, `local.get 0`, `i32.mul`). `@ce`'s `a + (b == c)`
// computes the comparison in the sum, past its free extension (`i32.eq`, `i32.add`), as `@cl`'s `a + (*p
// == c)` does with the load too, and `@cz`'s `a + (b != 0)` adds 0 or 1, not `b`.
// They give the C results.
@test
fn wasm_second_operands_compute_where_they_are_read() {
    let lir = M"(lir ptr 8
sym @np fn global
sym @dm fn global
sym @dq fn global
sym @tb fn global
sym @rv fn global
sym @p5 fn global
sym @ce fn global
sym @cz fn global
sym @cl fn global
fn @ce
  sig (i32, i32, i32) -> i32
b0(v0: i32, v1: i32, v2: i32):
  v3 = icmp.eq v1, v2
  v4 = zext.i32 v3
  v5 = add.i32 v0, v4
  ret v5
fn @cl
  sig (i32, ptr, i32) -> i32
b0(v0: i32, v1: ptr, v2: i32):
  v3 = load.i32 v1 align 2
  v4 = icmp.eq v3, v2
  v5 = zext.i32 v4
  v6 = add.i32 v0, v5
  ret v6
fn @cz
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = icmp.ne v1, v2
  v4 = zext.i32 v3
  v5 = add.i32 v0, v4
  ret v5
fn @p5
  sig (i32) -> i32
b0(v0: i32):
  v1 = mul.i32 v0, v0
  v2 = mul.i32 v1, v1
  v3 = mul.i32 v0, v2
  ret v3
fn @rv
  sig (ptr) -> void
b0(v0: ptr):
  v1 = load.v4i32 v0 align 2
  v2 = vop.swizzle.v4i32 (v1) lanes [3, 2, 1, 0]
  store v2, v0 align 2
  ret
fn @tb
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i64 0
  v2 = iconst.i32 4
  v3 = icmp.ule v0, v2
  v4 = zext.i64 v0
  v5 = iconst.i64 3
  v6 = shl.i64 v4, v5
  v7 = iconst.i64 63
  v8 = and.i64 v6, v7
  v9 = iconst.i64 23136248074
  v10 = lshr.i64 v9, v8
  v11 = iconst.i64 255
  v12 = and.i64 v10, v11
  v13 = select.i64 v3, v12, v1
  v14 = trunc.i32 v13
  ret v14
fn @dq
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = udiv.i32 v0, v1
  v3 = mul.i32 v2, v1
  v4 = sub.i32 v0, v3
  v5 = add.i32 v2, v4
  ret v5
sym @bs fn global
sym @chk fn global
sym @mh fn global
sym @two fn global
sym @sx fn global
sym @vx fn global
fn @vx
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v4f32 v1 align 2
  jmp b1
b1:
  v4 = load.v4f32 v2 align 2
  v5 = fmul.v4f32 v4, v3
  v6 = load.v4f32 v0 align 2
  v7 = fadd.v4f32 v5, v6
  store v7, v0 align 2
  ret
fn @sx
  sig (ptr, ptr, f32) -> void
b0(v0: ptr, v1: ptr, v2: f32):
  v3 = ptradd v1+8
  v4 = load.f32 v3 align 2
  v5 = fmul.f32 v2, v4
  v6 = load.f32 v0 align 2
  v7 = fadd.f32 v5, v6
  store v7, v0 align 2
  ret
fn @two
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.v4i32 v0 align 2
  v2 = vop.reduce_add.i32 (v1)
  v3 = vop.reduce_xor.i32 (v1)
  v4 = add.i32 v2, v3
  ret v4
fn @mh
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = mulhu.i64 v0, v1
  ret v2
fn @chk
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3, v4 = addo.u.i32 v0, v1
  v5 = select.i32 v4, v2, v3
  ret v5
fn @bs
  sig (i32) -> i32
b0(v0: i32):
  v1 = bswap.i32 v0
  ret v1
fn @np
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 1
  v2 = sub.i32 v0, v1
  v3 = clz.i32 v2
  v4 = iconst.i32 -1
  v5 = lshr.i32 v4, v3
  v6 = add.i32 v5, v1
  ret v6
fn @dm
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = udiv.i32 v0, v1
  v3 = mul.i32 v2, v1
  v4 = sub.i32 v0, v3
  v5 = add.i32 v4, v2
  ret v5
)";
    let drv = M"(#include <stdint.h>
uint32_t np(uint32_t);
uint32_t dm(uint32_t, uint32_t);
uint32_t dq(uint32_t, uint32_t);
uint32_t tb(uint32_t);
void rv(uint32_t *);
uint32_t p5(uint32_t);
uint32_t ce(uint32_t, uint32_t, uint32_t);
uint32_t cz(uint32_t, uint32_t);
uint32_t cl(uint32_t, const uint32_t *, uint32_t);
uint32_t bs(uint32_t);
uint32_t chk(uint32_t, uint32_t);
uint64_t mh(uint64_t, uint64_t);
uint32_t two(const uint32_t *);
void sx(float *, const float *, float);
void vx(float *, const float *, const float *);
int main(void) {
  for (uint32_t x = 0; x < 40; x += 3)
    if (p5(x * 0x9E3779B9u) != (x * 0x9E3779B9u) * (x * 0x9E3779B9u) * (x * 0x9E3779B9u) * (x * 0x9E3779B9u) * (x * 0x9E3779B9u)) return 11;
  static const uint32_t cv = 41;
  if (ce(5, 7, 7) != 6 || ce(5, 7, 8) != 5 || cz(5, 9) != 6 || cz(5, 0) != 5) return 12;
  if (cl(5, &cv, 41) != 6 || cl(5, &cv, 40) != 5) return 13;
  uint32_t r4[4] = {1, 2, 3, 4};
  rv(r4);
  if (r4[0] != 4 || r4[1] != 3 || r4[2] != 2 || r4[3] != 1) return 10;
  static const uint32_t tv[6] = {10, 33, 7, 99, 5, 0};
  for (uint32_t i = 0; i < 9; i++)
    if (tb(i) != tv[i < 5 ? i : 5]) return 9;
  float vp[4] = {1.0f, 2.0f, -3.0f, 0.5f};
  static const float vxs[4] = {2.0f, 4.0f, 8.0f, 16.0f};
  static const float vys[4] = {0.5f, -1.0f, 0.25f, 2.0f};
  vx(vp, vxs, vys);
  if (vp[0] != 2.0f || vp[1] != -2.0f || vp[2] != -1.0f || vp[3] != 32.5f) return 8;
  float p = 1.5f;
  static const float xs[3] = {2.0f, -4.0f, 8.0f};
  sx(&p, xs, 0.25f);
  if (p != 3.5f) return 7;
  static const uint32_t q[4] = {5, 0xFFFFFFF0u, 77, 1u << 31};
  if (two(q) != (q[0] + q[1] + q[2] + q[3]) + (q[0] ^ q[1] ^ q[2] ^ q[3])) return 6;
  static const uint64_t m[4] = {0, 3, 0xFFFFFFFFull, 0xFEDCBA9876543210ull};
  for (int i = 0; i < 4; i++)
    for (int k = 0; k < 4; k++)
      if (mh(m[i], m[k] + 5) != (uint64_t)(((unsigned __int128)m[i] * (m[k] + 5)) >> 64)) return 5;
  static const uint32_t c[5] = {0, 1, 0x7FFFFFFFu, 0x80000000u, 0xFFFFFFFFu};
  for (int i = 0; i < 5; i++)
    for (int k = 0; k < 5; k++) {
      uint32_t s = c[i] + c[k];
      if (chk(c[i], c[k]) != (s < c[i] ? 0 : s)) return 4;
    }
  if (bs(0x12345678u) != 0x78563412u || bs(0xFF00u) != 0xFF0000u) return 3;
  for (uint32_t x = 2; x < 70000; x += 997)
    if (np(x) != (0xFFFFFFFFu >> __builtin_clz(x - 1)) + 1) return 1;
  for (uint32_t a = 0; a < 1000; a += 37)
    for (uint32_t b = 1; b < 50; b += 7)
      if (dm(a, b) != a / b + a % b || dq(a, b) != a / b + a % b) return 2;
  return 0;
}
)";
    let mut obj = Vector::<u8>::new();
    let w = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&w, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    let np: [u8; 9] = [0x41, 0x7F, 0x20, 0x00, 0x41, 0x01, 0x6B, 0x67, 0x76];
    assert(holds(&obj, np[0..9]), "np");
    // i32.rotr, local.get 0, i32.const 24, i32.rotr.
    let bs: [u8; 6] = [0x78, 0x20, 0x00, 0x41, 0x18, 0x78];
    assert(holds(&obj, bs[0..6]), "bs");
    let ck: [u8; 4] = [0x20, 0x00, 0x49, 0x1B];
    let ck0: [u8; 8] = [0x41, 0x00, 0x20, 0x00, 0x20, 0x01, 0x6A, 0x22];
    assert(holds(&obj, ck[0..4]) && holds(&obj, ck0[0..8]), "chk");
    let mh: [u8; 5] = [0x20, 0x00, 0x42, 0x20, 0x88];
    let tee: [u8; 3] = [0x20, 0x00, 0x22];
    assert(holds(&obj, mh[0..5]) && !holds(&obj, tee[0..3]), "mh");
    let st: [u8; 2] = [0x92, 0x38];
    assert(holds(&obj, st[0..2]), "sx");
    let vst: [u8; 5] = [0xFD, 0xE4, 0x01, 0xFD, 0x0B];
    assert(holds(&obj, vst[0..5]), "vx");
    let dq: [u8; 3] = [0x6C, 0x6B, 0x6A];
    assert(holds(&obj, dq[0..3]), "dq");
    let tb: [u8; 7] = [0x20, 0x00, 0xAD, 0x42, 0x03, 0x86, 0x88];
    assert(holds(&obj, tb[0..7]), "tb");
    for k in 0..8u8 {
        let tg: [u8; 6] = [0x22, k, 0x20, k, 0xFD, 0x0D];
        assert(!holds(&obj, tg[0..6]), "rv");
    }
    let p5: [u8; 9] = [0x6C, 0x22, 0x01, 0x20, 0x01, 0x6C, 0x20, 0x00, 0x6C];
    assert(holds(&obj, p5[0..9]), "p5");
    let ce: [u8; 8] = [0x20, 0x00, 0x20, 0x01, 0x20, 0x02, 0x46, 0x6A];
    assert(holds(&obj, ce[0..8]), "ce");
    let cl: [u8; 11] = [0x20, 0x00, 0x20, 0x01, 0x28, 0x02, 0x00, 0x20, 0x02, 0x46, 0x6A];
    assert(holds(&obj, cl[0..11]), "cl");
    for k in 0..8u8 {
        let cp: [u8; 3] = [0x20, k, 0x22];
        assert(!holds(&obj, cp[0..3]), "two");
    }
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// A sign or zero extension of a narrow load that its reader computes in place is one extending load on
// wasm32 (`i32.load8_s`, `i32.load16_s`, `i64.load8_s` to `i64.load32_u`), for each width and both
// signednesses, with values whose top bit is set and clear.
@test
fn wasm_extends_narrow_loads_in_the_load() {
    let lir = M"(lir ptr 8
sym @l8s fn global
sym @l16s fn global
sym @l32s fn global
sym @l8z fn global
sym @l16z fn global
sym @l32z fn global
sym @l8s16 fn global
sym @l16s32 fn global
fn @l8s
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.i8 v0 align 0
  v2 = sext.i32 v1
  ret v2
fn @l16s
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i16 v0 align 0
  v2 = sext.i64 v1
  ret v2
fn @l32s
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i32 v0 align 0
  v2 = sext.i64 v1
  ret v2
fn @l8z
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i8 v0 align 0
  v2 = zext.i64 v1
  ret v2
fn @l16z
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i16 v0 align 0
  v2 = zext.i64 v1
  ret v2
fn @l32z
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i32 v0 align 0
  v2 = zext.i64 v1
  ret v2
fn @l8s16
  sig (ptr) -> i16
b0(v0: ptr):
  v1 = load.i8 v0 align 0
  v2 = sext.i16 v1
  ret v2
fn @l16s32
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.i16 v0 align 0
  v2 = sext.i32 v1
  ret v2
)";
    let drv = M"(#include <stdint.h>
#include <string.h>
uint32_t l8s(const void *);
uint64_t l16s(const void *);
uint64_t l32s(const void *);
uint64_t l8z(const void *);
uint64_t l16z(const void *);
uint64_t l32z(const void *);
uint16_t l8s16(const void *);
uint32_t l16s32(const void *);
int main(void) {
  static const unsigned char v[][4] = {{0x80, 0x81, 0x82, 0x83}, {0x7F, 0xFF, 0xFF, 0x7F}, {0xFF, 0x00, 0x00, 0x80}, {0x01, 0x80, 0x00, 0x00}};
  for (int i = 0; i < 4; i++) {
    const unsigned char *b = v[i];
    { int8_t x; memcpy(&x, b, sizeof x); if (l8s(b) != (uint32_t)(int32_t)x) return 1; }
    { int16_t x; memcpy(&x, b, sizeof x); if (l16s(b) != (uint64_t)(int64_t)x) return 2; }
    { int32_t x; memcpy(&x, b, sizeof x); if (l32s(b) != (uint64_t)(int64_t)x) return 3; }
    { uint8_t x; memcpy(&x, b, sizeof x); if (l8z(b) != (uint64_t)(int64_t)x) return 4; }
    { uint16_t x; memcpy(&x, b, sizeof x); if (l16z(b) != (uint64_t)(int64_t)x) return 5; }
    { uint32_t x; memcpy(&x, b, sizeof x); if (l32z(b) != (uint64_t)(int64_t)x) return 6; }
    { int8_t x; memcpy(&x, b, sizeof x); if (l8s16(b) != (uint16_t)(int16_t)x) return 7; }
    { int16_t x; memcpy(&x, b, sizeof x); if (l16s32(b) != (uint32_t)(int32_t)x) return 8; }
  }
  return 0;
}
)";
    let mut obj = Vector::<u8>::new();
    let wt = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&wt, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    // Each body: `local.get 0` and the extending load, and no `i32.extend8_s` (0xC0) or `i32.extend16_s`
    // (0xC1) after a load.
    let ops: [u8; 7] = [0x2C, 0x2E, 0x32, 0x34, 0x31, 0x33, 0x35];
    for op in ops {
        let mut seen = false;
        for k in 0..obj.len() - 2 {
            seen = seen || obj[k] == 0x20 && obj[k + 1] == 0 && obj[k + 2] == op;
        }
        assert(seen, format("extending load {}", op).as_str());
    }
    if !cli::has_cc() {
        return;
    }
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// The set bits of 1-, 2- and 4-byte lanes and the swapped bytes of 2-, 4- and 8-byte lanes in wasm32's
// registers (`vector_bits`): `i8x16.popcnt` and pairwise sums, `i8x16.shuffle`; each lane as the scalar's.
@test
fn wasm_counts_bits_and_swaps_bytes_in_registers() {
    let lir = M"(lir ptr 8
sym @bits fn global
fn @bits
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v16i8 v0 align 0
  v3 = vop.count_ones.v16i8 (v2)
  store v3, v1 align 0
  v4 = load.v8i16 v0 align 0
  v5 = vop.count_ones.v8i16 (v4)
  store v5, v1+16 align 0
  v6 = load.v4i32 v0 align 0
  v7 = vop.count_ones.v4i32 (v6)
  store v7, v1+32 align 0
  v8 = vop.swap_bytes.v4i32 (v6)
  store v8, v1+48 align 0
  v9 = vop.swap_bytes.v8i16 (v4)
  store v9, v1+64 align 0
  v10 = load.v2i64 v0 align 0
  v11 = vop.swap_bytes.v2i64 (v10)
  store v11, v1+80 align 0
  ret
)";
    let drv = M"(#include <stdint.h>
#include <string.h>
void bits(const void *, void *);
int main(void) {
  unsigned char in[16], o[96];
  for (int k = 0; k < 16; k++) in[k] = (unsigned char)(k * 37 + 11);
  bits(in, o);
  uint8_t b[16]; uint16_t h[8], hs[8]; uint32_t w[4], c[4], s[4]; uint64_t d[2], ds[2];
  memcpy(b, in, 16); memcpy(h, in, 16); memcpy(w, in, 16); memcpy(d, in, 16);
  for (int k = 0; k < 16; k++) if (o[k] != __builtin_popcount(b[k])) return 1;
  memcpy(hs, o + 16, 16);
  for (int k = 0; k < 8; k++) if (hs[k] != __builtin_popcount(h[k])) return 2;
  memcpy(c, o + 32, 16); memcpy(s, o + 48, 16);
  for (int k = 0; k < 4; k++) if (c[k] != (uint32_t)__builtin_popcount(w[k]) || s[k] != __builtin_bswap32(w[k])) return 3;
  memcpy(hs, o + 64, 16);
  for (int k = 0; k < 8; k++) if (hs[k] != __builtin_bswap16(h[k])) return 4;
  memcpy(ds, o + 80, 16);
  for (int k = 0; k < 2; k++) if (ds[k] != __builtin_bswap64(d[k])) return 5;
  return 0;
}
)";
    let mut obj = Vector::<u8>::new();
    let wt = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&wt, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    // `i8x16.popcnt`: the SIMD prefix and 0x62.
    let mut pop = false;
    for k in 0..obj.len() - 1 {
        pop = pop || obj[k] == 0xFD && obj[k + 1] == 0x62;
    }
    assert(pop, "i8x16.popcnt");
    if !cli::has_cc() {
        return;
    }
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A frame of exactly 4 KiB (the slot and two spills): the stack pointer moves by all of it.
@test
fn a_page_sized_frame_runs() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @id fn global\nsym @g fn global\nfn @g\n  sig (i64) -> i64\n  slot s0 size 4080 align 3\nb0(v0: i64):\n  v1 = slotaddr s0\n  v2 = ptradd v1+8\n  store v0, v1 align 3\n  store v0, v2 align 3\n  v3 = call.i64 @id(v0) : (i64) -> i64\n  v4 = load.i64 v2 align 3\n  v5 = add.i64 v3, v4\n  ret v5\n";
    let drv = "#include <stdint.h>\nint64_t g(int64_t);\nint64_t id(int64_t x) { return x; }\nint main(void) { return g(21) == 42 ? 0 : 1; }\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Float constants that fit the 8-bit immediate of `fmov`.
@test
fn float_immediates_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @kd fn global\nsym @kf fn global\nfn @kd\n  sig () -> f64\nb0:\n  v0 = fconst.f64 0x3ff0000000000000\n  v1 = fconst.f64 0x4000000000000000\n  v2 = fconst.f64 0xc028000000000000\n  v3 = fconst.f64 0x3fc0000000000000\n  v4 = fadd.f64 v0, v1\n  v5 = fadd.f64 v4, v2\n  v6 = fadd.f64 v5, v3\n  ret v6\nfn @kf\n  sig () -> f32\nb0:\n  v0 = fconst.f32 0x3f800000\n  v1 = fconst.f32 0x40000000\n  v2 = fconst.f32 0x3f000000\n  v3 = fconst.f32 0xc1f80000\n  v4 = fadd.f32 v0, v1\n  v5 = fadd.f32 v4, v2\n  v6 = fadd.f32 v5, v3\n  ret v6\n";
    let drv = "double kd(void);\nfloat kf(void);\nint main(void) { return kd() == -8.875 && kf() == -27.5f ? 0 : 1; }\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A loop's values stay live through a cold block that branches back into the loop, though the layout puts
// the cold block last: the call's result there takes no home of the counter's.
@test
fn a_cold_block_inside_a_loop_keeps_the_loop_values() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @poll fn global
sym @count fn global
fn @count
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 1
  v3 = iconst.i32 3
  jmp b1(v1, v1)
b1(v4: i32, v5: i32):
  v6 = icmp.ult v4, v0
  br v6, b2, b5
b2:
  v7 = urem.i32 v4, v3
  v8 = icmp.eq v7, v1
  br v8, b3, b4(v5)
b3: cold
  v9 = call.i32 @poll() : () -> i32
  v10 = add.i32 v5, v9
  jmp b4(v10)
b4(v11: i32):
  v12 = add.i32 v4, v2
  v13 = add.i32 v11, v4
  jmp b1(v12, v13)
b5:
  ret v5
)";
    let drv = "int count(int);\nint poll(void) { return 100; }\nint main(void) { return count(10) == 445 ? 0 : 1; }\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Function addresses in data (relocations) and indirect calls through them.
@test
fn indirect_calls_through_data_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @twice fn local
sym @thrice fn local
sym @tab data local
sym @apply fn global
fn @twice
  sig (i32) -> i32
b0(v0: i32):
  v1 = add.i32 v0, v0
  ret v1
fn @thrice
  sig (i32) -> i32
b0(v0: i32):
  v1 = add.i32 v0, v0
  v2 = add.i32 v1, v0
  ret v2
fn @apply
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = symaddr @tab
  v3 = iconst.i32 0
  v4 = icmp.eq v0, v3
  br v4, b1, b2
b1:
  v5 = load.ptr v2 align 3
  jmp b3(v5)
b2:
  v6 = load.ptr v2+8 align 3
  jmp b3(v6)
b3(v7: ptr):
  v8 = call.ind.i32 v7(v1) : (i32) -> i32
  ret v8
data @tab size 16 align 3 ro reloc 0 @twice reloc 8 @thrice
)";
    let drv = "int apply(int, int);\nint main(void) { return apply(0, 21) == 42 && apply(1, 5) == 15 ? 0 : 1; }\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// `and`s and `or`s of a bit test and a comparison (arm64: `tst` then `ccmp`), the bit test on either side,
// and a chain's result returned in place.
@test
fn chains_that_start_with_a_bit_test_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @pow2 fn global
sym @either fn global
fn @pow2
  sig (i32) -> i8
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 1
  v3 = icmp.ne v0, v1
  v4 = sub.i32 v0, v2
  v5 = and.i32 v0, v4
  v6 = icmp.eq v5, v1
  v7 = and.i8 v3, v6
  ret v7
fn @either
  sig (i64, i64) -> i8
b0(v0: i64, v1: i64):
  v2 = iconst.i64 7
  v3 = iconst.i64 0
  v4 = iconst.i64 100
  v5 = and.i64 v0, v2
  v6 = icmp.ne v5, v3
  v7 = icmp.sgt v1, v4
  v8 = or.i8 v6, v7
  ret v8
)";
    let drv = "#include <stdint.h>\nuint8_t pow2(uint32_t);\nuint8_t either(int64_t, int64_t);\nint main(void) {\n  if (pow2(0) != 0 || pow2(1) != 1 || pow2(64) != 1 || pow2(96) != 0 || pow2(0x80000000u) != 1) return 1;\n  if (either(8, 5) != 0 || either(9, 5) != 1 || either(8, 101) != 1 || either(16, -5) != 0) return 2;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Float to integer conversions saturate, NaN to 0, as the evaluator defines them. wasm32 converts to 32 and
// 64 bits with `trunc_sat` (`i32.trunc_sat_f64_s` FC 02, `i64.trunc_sat_f64_s` FC 06, `_u` FC 07).
@test
fn float_to_integer_conversions_saturate() {
    let lir = M"(lir ptr 8
sym @conv fn global
fn @conv
  sig (f64, ptr) -> void
b0(v0: f64, v1: ptr):
  v2 = fptosi.i32 v0
  v3 = fptoui.i8 v0
  v4 = fptosi.i64 v0
  v5 = fptoui.i64 v0
  v6 = zext.i64 v2
  v7 = zext.i64 v3
  store v6, v1 align 3
  store v7, v1+8 align 3
  store v4, v1+16 align 3
  store v5, v1+24 align 3
  ret
)";
    let mut obj = Vector::<u8>::new();
    let t4 = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&t4, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    let sat: [u8; 6] = [0xFC, 0x02, 0xFC, 0x06, 0xFC, 0x07];
    assert(holds(&obj, sat[0..2]) && holds(&obj, sat[2..4]) && holds(&obj, sat[4..6]), "trunc_sat");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\n#include <math.h>\nvoid conv(double, uint64_t *);\nint main(void) {\n  double in[7] = {NAN, 1e20, -1e20, -0.5, 300.0, 2147483647.5, 1.8e19};\n  uint64_t want[7][4] = {\n    {0, 0, 0, 0},\n    {0x7fffffff, 255, 0x7fffffffffffffffULL, 0xffffffffffffffffULL},\n    {0x80000000, 0, 0x8000000000000000ULL, 0},\n    {0, 0, 0, 0},\n    {300, 255, 300, 300},\n    {0x7fffffff, 255, 2147483647, 2147483647},\n    {0x7fffffff, 255, 0x7fffffffffffffffULL, 18000000000000000000ULL},\n  };\n  for (int i = 0; i < 7; i++) {\n    uint64_t o[4];\n    conv(in[i], o);\n    for (int k = 0; k < 4; k++) if (o[k] != want[i][k]) return 1 + i;\n  }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// The high halves of 64-bit products, unsigned and signed (wasm32: four products of 32-bit halves, the
// unsigned one from its operands as they come), on values with every half all ones, zero or a sign, are
// C's `__int128` products shifted down.
@test
fn high_halves_of_64_bit_products_run() {
    let lir = M"(lir ptr 8
sym @hu fn global
sym @hs fn global
fn @hu
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = mulhu.i64 v0, v1
  ret v2
fn @hs
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = mulhs.i64 v0, v1
  ret v2
)";
    let drv = M"(#include <stdint.h>
uint64_t hu(uint64_t, uint64_t);
int64_t hs(int64_t, int64_t);
static const uint64_t X[8] = {0, 1, 0xFFFFFFFFu, 0x100000000ull, 0xFFFFFFFFFFFFFFFFull, 0x8000000000000000ull, 0x7FFFFFFFFFFFFFFFull, 0x9E3779B97F4A7C15ull};
int main(void) {
  for (int i = 0; i < 8; i++) {
    for (int k = 0; k < 8; k++) {
      unsigned __int128 u = (unsigned __int128)X[i] * X[k];
      __int128 s = (__int128)(int64_t)X[i] * (int64_t)X[k];
      if (hu(X[i], X[k]) != (uint64_t)(u >> 64)) return 1;
      if (hs((int64_t)X[i], (int64_t)X[k]) != (int64_t)(s >> 64)) return 2;
    }
  }
  return 0;
}
)";
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_wasm(lir, drv), 0);
}

// Vector forms wasm32 computes in SIMD128 registers that the other run tests reach in memory alone: an
// extension of a vector of 8 bytes whose lanes a lane loop computed (wasm32: `i16x8.load8x8_s` from its
// home), a shuffle of two vectors' lanes, a float tree sum, and the NaN-propagating minimum and maximum
// (a NaN operand's bits, the first one's before the second's; -0 below +0) and C's `fmin` (the other
// operand of a NaN, the first of two with its quiet bit set).
@test
fn vector_forms_of_simd128_run() {
    let lir = M"(lir ptr 8
sym @forms fn global
fn @forms
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v8i8 v0 align 0
  v4 = vop.count_ones.v8i8 (v3)
  v5 = sext.v8i16 v4
  store v5, v2 align 0
  v6 = sext.v8i16 v3
  store v6, v2+16 align 0
  v7 = load.v4i32 v0 align 0
  v8 = load.v4i32 v1 align 0
  v9 = vop.shuffle.v4i32 (v7, v8) lanes [3, 6, 5, 0]
  store v9, v2+32 align 0
  v10 = load.v4f32 v0 align 0
  v11 = load.v4f32 v1 align 0
  v12 = vop.reduce_add_tree.f32 (v10)
  store v12, v2+48 align 0
  v13 = vop.minimum.v4f32 (v10, v11)
  store v13, v2+64 align 0
  v14 = vop.maximum.v4f32 (v10, v11)
  store v14, v2+80 align 0
  v15 = vop.min.num.v4f32 (v10, v11)
  store v15, v2+96 align 0
  ret
)";
    let drv = M"(#include <stdint.h>
#include <string.h>
void forms(const void *, const void *, void *);
static const uint32_t F[8] = {0x00000000u, 0x80000000u, 0x3F800000u, 0xC0400000u, 0x7FC00001u, 0xFFA00000u, 0x41200000u, 0x3E800000u};
static int nan32(uint32_t x) { return (x & 0x7FFFFFFFu) > 0x7F800000u; }
static float f32v(uint32_t u) { float x; memcpy(&x, &u, 4); return x; }
static uint32_t b32(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
/* The minimum (`lo`) or maximum: a NaN operand, `x` first; of equal values the one of the side's sign. */
static uint32_t ext(uint32_t x, uint32_t y, int lo) {
  if (nan32(x)) return x;
  if (nan32(y)) return y;
  float a = f32v(x), b = f32v(y);
  if (a == b) return lo ? (x | y) : (x & y);
  return (lo ? a < b : a > b) ? x : y;
}
/* A signaling NaN gives what the scalar instruction gives (arm64's FMINNM: the default NaN); wasm32 has none. */
#ifdef __wasm__
#define WASM 1
#else
#define WASM 0
#endif
static int snan(uint32_t x) { return nan32(x) && (x & 0x00400000u) == 0; }
static uint32_t num(uint32_t x, uint32_t y) {
  if (nan32(x) && nan32(y)) return x | 0x00400000u;
  return ext(nan32(x) ? y : x, nan32(y) ? x : y, 1);
}
int main(void) {
  for (int r = 0; r < 64; r++) {
    uint32_t a[4], b[4], o[28];
    for (int k = 0; k < 4; k++) { a[k] = F[(r + k) % 8]; b[k] = F[(r / 8 + 3 * k) % 8]; }
    if (r % 2 == 1) { a[0] = 0x9E3779B9u * (uint32_t)r; a[1] = 0x80FF7F01u; }
    forms(a, b, o);
    const int8_t *ab = (const int8_t *)a;
    const int16_t *h = (const int16_t *)o;
    for (int k = 0; k < 8; k++) {
      if (h[k] != (int16_t)(int8_t)__builtin_popcount((uint8_t)ab[k])) return 1;
      if (h[8 + k] != (int16_t)ab[k]) return 2;
    }
    if (o[8] != a[3] || o[9] != b[2] || o[10] != b[1] || o[11] != a[0]) return 3;
    float s = (f32v(a[0]) + f32v(a[2])) + (f32v(a[1]) + f32v(a[3]));
    if (o[12] != b32(s) && !(nan32(o[12]) && nan32(b32(s)))) return 4;
    for (int k = 0; k < 4; k++) {
      if (o[16 + k] != ext(a[k], b[k], 1)) return 5;
      if (o[20 + k] != ext(a[k], b[k], 0)) return 6;
      if (o[24 + k] != num(a[k], b[k]) && (WASM || !snan(a[k]) && !snan(b[k]))) return 7;
    }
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

// Fills of constant sizes: zero, a constant byte and a run-time byte, at offsets the pair forms reach and
// at offsets they do not, of sizes past and between the 32- and 16-byte chunks (`mem_block`).
@test
fn fills_of_constant_sizes_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @fz128 fn global
sym @fc44 fn global
sym @fv100 fn global
sym @fv56 fn global
sym @fc24 fn global
fn @fz128
  sig (ptr) -> void
b0(v0: ptr):
  v1 = iconst.i8 0
  v2 = iconst.i64 128
  memset v0, v1, v2
  ret
fn @fc44
  sig (ptr) -> void
b0(v0: ptr):
  v1 = ptradd v0+4
  v2 = iconst.i8 -85
  v3 = iconst.i64 44
  memset v1, v2, v3
  ret
fn @fv100
  sig (ptr, i8) -> void
b0(v0: ptr, v1: i8):
  v2 = iconst.i64 100
  memset v0, v1, v2
  ret
fn @fv56
  sig (ptr, i8) -> void
b0(v0: ptr, v1: i8):
  v2 = ptradd v0+8
  v3 = iconst.i64 56
  memset v2, v1, v3
  ret
fn @fc24
  sig (ptr) -> void
b0(v0: ptr):
  v1 = iconst.i8 90
  v2 = iconst.i64 24
  memset v0, v1, v2
  ret
)";
    let drv = M"(#include <stdint.h>
void fz128(uint8_t *);
void fc44(uint8_t *);
void fv100(uint8_t *, int8_t);
void fv56(uint8_t *, int8_t);
void fc24(uint8_t *);
static uint8_t m[160];
static void init(void) { for (int i = 0; i < 160; i++) m[i] = 7; }
static int check(int lo, int hi, uint8_t v) {
  for (int i = 0; i < 160; i++) if (m[i] != (i >= lo && i < hi ? v : 7)) return 1;
  return 0;
}
int main(void) {
  init(); fz128(m + 16); if (check(16, 144, 0)) return 1;
  init(); fc44(m + 16); if (check(20, 64, 0xAB)) return 2;
  init(); fv100(m + 16, (int8_t)0xC3); if (check(16, 116, 0xC3)) return 3;
  init(); fv56(m + 16, 0x11); if (check(24, 80, 0x11)) return 4;
  init(); fc24(m + 16); if (check(16, 40, 0x5A)) return 5;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// wasm32: the bits of a comparison of 16-byte vectors are the lane mask's signs by one `bitmask` (FD 64
// for bytes, FD 84 01, FD A4 01 and FD C4 01 for wider lanes), and a signed `lt` with zeros is the first
// operand's own signs (no comparison). `@bits` gives the C bits for float, signed and unsigned lanes.
@test
fn wasm_comparison_bits_are_one_bitmask() {
    let lir = "lir ptr 8\nsym @bits fn global\nfn @bits\n  sig (ptr, ptr, ptr) -> void\nb0(v0: ptr, v1: ptr, v2: ptr):\n  v3 = load.v4f32 v0 align 0\n  v4 = load.v4f32 v1 align 0\n  v5 = vop.gt.i8 (v3, v4)\n  v6 = zext.i64 v5\n  store v6, v2 align 0\n  v7 = load.v16i8 v0 align 0\n  v8 = load.v16i8 v1 align 0\n  v9 = vop.lt.s.i16 (v7, v8)\n  v10 = zext.i64 v9\n  store v10, v2+8 align 0\n  v11 = wconst.v16i8 0x0, 0x0\n  v12 = vop.lt.s.i16 (v7, v11)\n  v13 = zext.i64 v12\n  store v13, v2+16 align 0\n  v14 = load.v8i16 v0 align 0\n  v15 = load.v8i16 v1 align 0\n  v16 = vop.ge.i8 (v14, v15)\n  v17 = zext.i64 v16\n  store v17, v2+24 align 0\n  v18 = load.v2i64 v0 align 0\n  v19 = load.v2i64 v1 align 0\n  v20 = vop.le.i8 (v18, v19)\n  v21 = zext.i64 v20\n  store v21, v2+32 align 0\n  ret\n";
    let mut obj = Vector::<u8>::new();
    let w = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(object_of(&w, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj), "the object");
    let mut bytes: u32 = 0;
    let mut wider: u32 = 0;
    let mut compares: u32 = 0;
    for x in 0..obj.len() - 2 {
        let simd = obj[x] == 0xFD;
        bytes += (simd && obj[x + 1] == 0x64) as u32;
        wider += (simd && (obj[x + 1] == 0x84 || obj[x + 1] == 0xA4 || obj[x + 1] == 0xC4) && obj[x + 2] == 0x01) as u32;
        // `i8x16.lt_s`: FD 25.
        compares += (simd && obj[x + 1] == 0x25) as u32;
    }
    assert_eq(bytes, 2);
    assert_eq(wider, 3);
    assert_eq(compares, 1);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
#include <string.h>
void bits(const void *, const void *, uint64_t *);
int main(void) {
  uint8_t a[16], b[16];
  uint64_t o[5];
  uint32_t s = 2024;
  for (int r = 0; r < 64; r++) {
    for (int k = 0; k < 16; k++) {
      s = s * 1664525u + 1013904223u;
      a[k] = (uint8_t)(s >> 24);
      s = s * 1664525u + 1013904223u;
      b[k] = (r % 3 == 1 && (k & 7) != 0) ? a[k] : (uint8_t)(s >> 24);
    }
    if (r % 4 == 0) {
      float x[4] = {1.5f, -2.0f, 0.0f, 7.0f}, y[4] = {1.0f, -2.0f, 3.0f, -7.0f};
      memcpy(a, x, 16);
      memcpy(b, y, 16);
    }
    bits(a, b, o);
    uint64_t w[5] = {0, 0, 0, 0, 0};
    for (int k = 0; k < 4; k++) {
      float x, y;
      memcpy(&x, a + 4 * k, 4);
      memcpy(&y, b + 4 * k, 4);
      w[0] |= (uint64_t)(x > y) << k;
    }
    for (int k = 0; k < 16; k++) {
      w[1] |= (uint64_t)((int8_t)a[k] < (int8_t)b[k]) << k;
      w[2] |= (uint64_t)((int8_t)a[k] < 0) << k;
    }
    for (int k = 0; k < 8; k++) {
      uint16_t x, y;
      memcpy(&x, a + 2 * k, 2);
      memcpy(&y, b + 2 * k, 2);
      w[3] |= (uint64_t)(x >= y) << k;
    }
    for (int k = 0; k < 2; k++) {
      uint64_t x, y;
      memcpy(&x, a + 8 * k, 8);
      memcpy(&y, b + 8 * k, 8);
      w[4] |= (uint64_t)(x <= y) << k;
    }
    for (int k = 0; k < 5; k++)
      if (o[k] != w[k]) return 1 + k;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Shifts whose count is a mask to the width that an extension or truncation then widens or narrows: the
// shift reads the count's register, whose bits past the mask the hardware ignores.
@test
fn extended_shift_masks_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @shl64 fn global
sym @shr64 fn global
sym @sar32 fn global
fn @shl64
  sig (i64, i32) -> i64
b0(v0: i64, v1: i32):
  v2 = iconst.i32 63
  v3 = and.i32 v1, v2
  v4 = zext.i64 v3
  v5 = shl.i64 v0, v4
  ret v5
fn @shr64
  sig (i64, i8) -> i64
b0(v0: i64, v1: i8):
  v2 = iconst.i8 127
  v3 = and.i8 v1, v2
  v4 = sext.i64 v3
  v5 = lshr.i64 v0, v4
  ret v5
fn @sar32
  sig (i32, i64) -> i32
b0(v0: i32, v1: i64):
  v2 = iconst.i64 31
  v3 = and.i64 v1, v2
  v4 = trunc.i32 v3
  v5 = ashr.i32 v0, v4
  ret v5
)";
    let drv = M"(#include <stdint.h>
int64_t shl64(int64_t, int32_t);
int64_t shr64(int64_t, int8_t);
int32_t sar32(int32_t, int64_t);
int main(void) {
  if (shl64(3, 70) != 3ll << 6) return 1;
  if (shl64(1, 63) != (int64_t)(1ull << 63)) return 2;
  if (shl64(5, -1) != (int64_t)(5ull << 63)) return 3;
  if (shr64(-1, 65) != (int64_t)(~0ull >> 1)) return 4;
  if (shr64(256, -128) != 256) return 5;
  if (sar32(-64, 0x100000004ll) != -4) return 6;
  if (sar32(1 << 30, 30) != 1) return 7;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A call of a rare block whose arguments are constants and a symbol address runs through the object's
// thunk (`const_call`): the callee gets the arguments and returns to the site, and a value live across
// the call keeps its value.
@test
fn thunked_calls_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @site fn global
sym @note fn global
sym @msg data local
data @msg size 4 align 0 ro bytes 61626364
fn @site
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.eq v0, v2
  br v3, b1, b2
b1: unlikely
  v4 = symaddr @msg
  v5 = iconst.i64 4
  v6 = iconst.i64 -9
  call @note(v4, v5, v6) : (ptr, i64, i64) -> void
  v7 = mul.i64 v1, v1
  ret v7
b2:
  v8 = add.i64 v0, v1
  ret v8
)";
    let drv = M"(#include <stdint.h>
#include <string.h>
int64_t site(int64_t, int64_t);
static const char *seen;
static int64_t n, k;
void note(const char *m, int64_t a, int64_t b) {
  seen = m;
  n = a;
  k = b;
}
int main(void) {
  if (site(2, 5) != 7 || seen != 0) return 1;
  if (site(0, 6) != 36) return 2;
  if (seen == 0 || memcmp(seen, "abcd", 4) != 0 || n != 4 || k != -9) return 3;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// `wasmgen::block_code` must not allow a second `pre_push` on top of an instruction whose own `pre_push`
// already placed an operand onto the stack: `addo.u.i32` -> `select.i32 flag, -1, sum` -> `store sel, ptr+712`
// otherwise inserts `local.get ptr` between `i32.const -1` and `select`, storing to address `-1 + 712`.
@test
fn wasm_pre_push_does_not_chain_across_select_and_store() {
    let lir = M"(lir ptr 8
sym @sat_add_store fn global
fn @sat_add_store
  sig (ptr, i32, i32) -> void
b0(v0: ptr, v1: i32, v2: i32):
  v3 = iconst.i32 -1
  v4, v5 = addo.u.i32 v1, v2
  v6 = select.i32 v5, v3, v4
  store v6, v0+712 align 2
  ret
)";
    let drv = M"(#include <stdint.h>
void sat_add_store(uint32_t *buf, uint32_t a, uint32_t b);
int main(void) {
  uint32_t buf[256] = {0};
  sat_add_store(buf, 100u, 23u);
  if (buf[178] != 123u) return 1;
  sat_add_store(buf, 0xFFFFFFF0u, 0x20u);
  if (buf[178] != 0xFFFFFFFFu) return 2;
  return 0;
}
)";
    let mut obj = Vector::<u8>::new();
    let w_lir = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(object_of(&w_lir, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj), "wasm32");
    assert_eq(run_wasm(lir, drv), 0);
}

// Wasm `sret` -> multi-value promotion: local functions returning `<= 16`-byte aggregates (`(i32, i32)`
// as one `i64`, `(i32, i32, i32)` as `(i64, i32)`) or `i128` as `(i64, i64)` drop their `sret` pointer
// parameter and emit multi-value wasm types, while address-taken functions keep the C `sret` ABI.
@test
fn wasm_sret_multivalue_and_peephole_encode_and_run() {
    let lir = M"(lir ptr 4
sym @mk_pair fn local
sym @mk_triple fn local
sym @mk_i128 fn local
sym @mk_indirect fn local
sym @test_mv fn global

fn @mk_pair
  layout l0 size 8 align 2 [0 i32, 4 i32]
  sig (i32) -> l0
b0(v0: i32, v1: ptr):
  v2 = iconst.i32 10
  v3 = add.i32 v0, v2
  store v0, v1 align 2
  store v3, v1+4 align 2
  ret

fn @mk_triple
  layout l0 size 12 align 2 [0 i32, 4 i32, 8 i32]
  sig (i32) -> l0
b0(v0: i32, v1: ptr):
  v2 = iconst.i32 2
  v3 = iconst.i32 3
  v4 = mul.i32 v0, v2
  v5 = mul.i32 v0, v3
  store v0, v1 align 2
  store v4, v1+4 align 2
  store v5, v1+8 align 2
  ret

fn @mk_i128
  sig (i64, i64) -> i128
b0(v0: i64, v1: i64):
  v2 = zext.i128 v0
  v3 = zext.i128 v1
  v4 = iconst.i64 64
  v5 = zext.i128 v4
  v6 = shl.i128 v3, v5
  v7 = or.i128 v2, v6
  ret v7

fn @mk_indirect
  layout l0 size 8 align 2 [0 i32, 4 i32]
  sig (i32) -> l0
b0(v0: i32, v1: ptr):
  v2 = iconst.i32 100
  v3 = add.i32 v0, v2
  store v3, v1 align 2
  store v0, v1+4 align 2
  ret

fn @test_mv
  layout l0 size 8 align 2 [0 i32, 4 i32]
  layout l1 size 12 align 2 [0 i32, 4 i32, 8 i32]
  slot s0 size 8 align 2
  slot s1 size 12 align 2
  slot s2 size 8 align 2
  sig (i32) -> i32
b0(v0: i32):
  v1 = slotaddr s0
  call @mk_pair(v0, v1) : (i32) -> l0
  v2 = load.i32 v1 align 2
  v3 = load.i32 v1+4 align 2
  v4 = slotaddr s1
  call @mk_triple(v0, v4) : (i32) -> l1
  v5 = load.i32 v4 align 2
  v6 = load.i32 v4+4 align 2
  v7 = load.i32 v4+8 align 2
  v8 = zext.i64 v0
  v9 = iconst.i64 5
  v10 = call.i128 @mk_i128(v8, v9) : (i64, i64) -> i128
  v11 = trunc.i32 v10
  v12 = iconst.i64 64
  v13 = zext.i128 v12
  v14 = lshr.i128 v10, v13
  v15 = trunc.i32 v14
  v16 = symaddr @mk_indirect
  v17 = slotaddr s2
  call.ind v16(v0, v17) : (i32) -> l0
  v18 = load.i32 v17 align 2
  v19 = load.i32 v17+4 align 2
  v20 = add.i32 v2, v3
  v21 = add.i32 v20, v5
  v22 = add.i32 v21, v6
  v23 = add.i32 v22, v7
  v24 = add.i32 v23, v11
  v25 = add.i32 v24, v15
  v26 = add.i32 v25, v18
  v27 = add.i32 v26, v19
  ret v27
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj), "wasm emits");
    // Multi-value type for `@mk_triple`: `(i32) -> (i64, i32)` = `60 01 7F 02 7E 7F`.
    // Multi-value type for `@mk_i128`: `(i64, i64) -> (i64, i64)` = `60 02 7E 7E 02 7E 7E`.
    let mut has_triple_mv = false;
    let mut has_i128_mv = false;
    let b = obj.as_slice();
    for k in 0..b.len() {
        if k + 5 < b.len() && b[k] == 0x60 && b[k + 1] == 0x01 && b[k + 2] == 0x7F && b[k + 3] == 0x02 && b[k + 4] == 0x7E && b[k + 5] == 0x7F {
            has_triple_mv = true;
        }
        if k + 6 < b.len() && b[k] == 0x60 && b[k + 1] == 0x02 && b[k + 2] == 0x7E && b[k + 3] == 0x7E && b[k + 4] == 0x02 && b[k + 5] == 0x7E && b[k + 6] == 0x7E {
            has_i128_mv = true;
        }
    }
    assert(has_triple_mv, "mk_triple promoted to (i32) -> (i64, i32) multi-value type");
    assert(has_i128_mv, "mk_i128 promoted to (i64, i64) -> (i64, i64) multi-value type");
    let drv = "#include <stdint.h>\nint32_t test_mv(int32_t);\nint main(void) {\n  // pair: 7 + 17 = 24; triple: 7 + 14 + 21 = 42; i128: 7 + 5 = 12; indirect: 107 + 7 = 114; total = 192\n  return test_mv(7) == 192 ? 0 : 1;\n}\n";
    assert_eq(run_wasm(lir, drv), 0);
}

@test
fn consumer_aware_mask_lowering_arm64_and_wasm() {
    let lir = M"(lir ptr 8
sym @m_any fn global
fn @m_any
  sig (ptr, ptr) -> i32
b0(v0: ptr, v1: ptr):
  v2 = load.v16i8 v0 align 0
  v3 = load.v16i8 v1 align 0
  v4 = vcmp.eq.v16i8 v2, v3
  v5 = vop.reduce_or.i8 (v4)
  v6 = iconst.i8 0
  v7 = icmp.ne v5, v6
  v8 = zext.i32 v7
  ret v8

sym @m_all16 fn global
fn @m_all16
  sig (ptr, ptr) -> i32
b0(v0: ptr, v1: ptr):
  v2 = load.v16i8 v0 align 0
  v3 = load.v16i8 v1 align 0
  v4 = vcmp.eq.v16i8 v2, v3
  v5 = vop.reduce_and.i8 (v4)
  v6 = iconst.i8 0
  v7 = icmp.ne v5, v6
  v8 = zext.i32 v7
  ret v8

sym @m_all4 fn global
fn @m_all4
  sig (ptr, ptr) -> i32
b0(v0: ptr, v1: ptr):
  v2 = load.v4i32 v0 align 0
  v3 = load.v4i32 v1 align 0
  v4 = vcmp.eq.v4i32 v2, v3
  v5 = vop.reduce_and.i32 (v4)
  v6 = iconst.i32 0
  v7 = icmp.ne v5, v6
  v8 = zext.i32 v7
  ret v8

sym @m_first16 fn global
fn @m_first16
  sig (ptr, ptr) -> i32
b0(v0: ptr, v1: ptr):
  v2 = load.v16i8 v0 align 0
  v3 = load.v16i8 v1 align 0
  v4 = vcmp.eq.v16i8 v2, v3
  v5 = bitcast.v8i16 v4
  v6 = iconst.i16 4
  v7 = splat.v8i16 v6
  v8 = lshr.v8i16 v5, v7
  v9 = trunc.v8i8 v8
  v10 = bitcast.i64 v9
  v11 = iconst.i64 0
  v12 = icmp.eq v10, v11
  br v12, b1, b2
b1:
  v13 = iconst.i32 -1
  ret v13
b2:
  v14 = ctz.nz.i64 v10
  v15 = iconst.i64 2
  v16 = lshr.i64 v14, v15
  v17 = trunc.i32 v16
  ret v17

sym @m_last16 fn global
fn @m_last16
  sig (ptr, ptr) -> i32
b0(v0: ptr, v1: ptr):
  v2 = load.v16i8 v0 align 0
  v3 = load.v16i8 v1 align 0
  v4 = vcmp.eq.v16i8 v2, v3
  v5 = bitcast.v8i16 v4
  v6 = iconst.i16 4
  v7 = splat.v8i16 v6
  v8 = lshr.v8i16 v5, v7
  v9 = trunc.v8i8 v8
  v10 = bitcast.i64 v9
  v11 = iconst.i64 0
  v12 = icmp.eq v10, v11
  br v12, b1, b2
b1:
  v13 = iconst.i32 -1
  ret v13
b2:
  v14 = clz.i64 v10
  v15 = iconst.i64 2
  v16 = lshr.i64 v14, v15
  v17 = iconst.i64 15
  v18 = sub.i64 v17, v16
  v19 = trunc.i32 v18
  ret v19

sym @m_bits16 fn global
fn @m_bits16
  sig (ptr, ptr) -> i32
b0(v0: ptr, v1: ptr):
  v2 = load.v16i8 v0 align 0
  v3 = load.v16i8 v1 align 0
  v4 = vop.eq.i16 (v2, v3)
  v5 = zext.i32 v4
  ret v5
)";
    let a64_os = tgt::axis_index("linux", false);
    let a64_isa = tgt::axis_index("aarch64", true);
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, a64_os, a64_isa, 0, &mut obj), "arm64 mask object emits");
    // UMAXP.4S for m_any, UMINV.16B and UMINV.4S for m_all16/m_all4, SHRN.8B #4 for m_first16/m_last16,
    // and 3x ADDP.16B + UMOV.H for m_bits16.
    assert(a64_words(&obj, 0xFFE0FC00, 0x6EA0A400) >= 1, "arm64 emits UMAXP.4S for mask.any()");
    assert(a64_words(&obj, 0xFFFFFC00, 0x6E31A800) >= 1, "arm64 emits UMINV.16B for mask16.all()");
    assert(a64_words(&obj, 0xFFFFFC00, 0x6EB1A800) >= 1, "arm64 emits UMINV.4S for mask4.all()");
    assert(a64_words(&obj, 0xFFFFFC00, 0x0F0C8400) >= 2, "arm64 emits SHRN.8B #4 for first_set/last_set");
    assert(a64_words(&obj, 0xFFE0FC00, 0x4E20BC00) >= 3, "arm64 emits 3x ADDP.16B for 16-lane mask_bits");
    assert(a64_words(&obj, 0xFFFFFC00, 0x0E023C00) >= 1, "arm64 emits UMOV.H for 16-lane mask_bits");

    // Wasm32: i8x16.all_true (FD 63) and i32x4.all_true (FD A3 01).
    let wasm_os = tgt::axis_index("wasm", false);
    let wasm_isa = tgt::axis_index("wasm32", true);
    let lir_w = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    obj.truncate(0);
    assert(object_of(&lir_w, wasm_os, wasm_isa, 0, &mut obj), "wasm mask object emits");
    let all8: [u8; 2] = [0xFD, 0x63];
    let all32: [u8; 3] = [0xFD, 0xA3, 0x01];
    assert(holds(&obj, all8[0..2]), "wasm emits i8x16.all_true");
    assert(holds(&obj, all32[0..3]), "wasm emits i32x4.all_true");

    if !cli::has_cc() {
        return;
    }
    let drv = M"(#include <stdint.h>
#include <string.h>
int32_t m_any(const void *, const void *);
int32_t m_all16(const void *, const void *);
int32_t m_all4(const void *, const void *);
int32_t m_first16(const void *, const void *);
int32_t m_last16(const void *, const void *);
int32_t m_bits16(const void *, const void *);
int main(void) {
  uint8_t a[16], b[16];
  for (int i = 0; i < 16; i++) { a[i] = (uint8_t)(i + 1); b[i] = (uint8_t)(i + 100); }
  if (m_any(a, b) != 0 || m_all16(a, b) != 0 || m_all4(a, b) != 0) return 1;
  if (m_first16(a, b) != -1 || m_last16(a, b) != -1 || m_bits16(a, b) != 0) return 2;
  for (int k = 0; k < 16; k++) {
    for (int i = 0; i < 16; i++) b[i] = (uint8_t)(a[i] ^ 1);
    b[k] = a[k];
    if (m_any(a, b) != 1 || m_all16(a, b) != 0) return 3;
    if (m_first16(a, b) != k || m_last16(a, b) != k || m_bits16(a, b) != (1 << k)) return 4;
  }
  for (int i = 0; i < 16; i++) b[i] = a[i];
  if (m_any(a, b) != 1 || m_all16(a, b) != 1 || m_all4(a, b) != 1) return 5;
  if (m_first16(a, b) != 0 || m_last16(a, b) != 15 || m_bits16(a, b) != 65535) return 6;
  b[3] ^= 1; b[11] ^= 1;
  if (m_all16(a, b) != 0 || m_all4(a, b) != 0) return 7;
  if (m_bits16(a, b) != (65535 ^ (1 << 3) ^ (1 << 11))) return 8;
  for (int i = 0; i < 16; i++) b[i] = (uint8_t)(a[i] ^ 1);
  b[4] = a[4]; b[13] = a[13];
  if (m_first16(a, b) != 4 || m_last16(a, b) != 13 || m_bits16(a, b) != ((1 << 4) | (1 << 13))) return 9;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// Multi-use shift (`shl.i64 (zext.i64 x), 32`) used in two `or` blocks must not be folded by
// `wasmgen` as a `rotate_of` when `pfold` is false: `x`'s local can be reused between the shift
// and the later `or` blocks, so re-reading `x` would clobber the shifted upper 32 bits.
@test
fn wasm_multi_use_shift_not_folded_into_rotate() {
    let lir = M"(lir ptr 8
sym @pack_twice fn global
fn @pack_twice
  sig (i32, i64, i64, i64) -> i64
b0(v0: i32, v1: i64, v2: i64, v3: i64):
  v4 = zext.i64 v0
  v5 = iconst.i64 32
  v6 = shl.i64 v4, v5
  v7 = iconst.i32 0
  v8 = iconst.i32 4
  jmp b1(v7, v3)
b1(v9: i32, v10: i64):
  v11 = icmp.ult v9, v8
  br v11, b2, b3
b2:
  v12 = iconst.i32 1
  v13 = add.i32 v9, v12
  v14 = iconst.i64 1
  v15 = add.i64 v10, v14
  jmp b1(v13, v15)
b3:
  v16 = iconst.i64 0
  v17 = icmp.ne v10, v16
  br v17, b4, b5
b4:
  v18 = lshr.i64 v1, v5
  v19 = or.i64 v6, v18
  ret v19
b5:
  v20 = lshr.i64 v2, v5
  v21 = or.i64 v6, v20
  ret v21
)";
    let wasm_os = tgt::axis_index("wasm", false);
    let wasm_isa = tgt::axis_index("wasm32", true);
    let lir_w = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    let mut obj = Vector::<u8>::new();
    assert(object_of(&lir_w, wasm_os, wasm_isa, 0, &mut obj), "wasm object emits");
    // Only one `i64.shl` (0x86) should be emitted (in b0), not duplicated into b4 and b5.
    let mut shl_count: u32 = 0;
    for k in 0..obj.len() {
        if obj[k] == 0x86 {
            shl_count += 1;
        }
    }
    assert(shl_count <= 1, "multi-use shift must not be re-emitted in both branches");
    if !cli::has_cc() {
        return;
    }
    let drv = M"(#include <stdint.h>
uint64_t pack_twice(uint32_t, uint64_t, uint64_t, uint64_t);
int main(void) {
  uint64_t a = pack_twice(0x1234u, UINT64_C(0xABCD00000000), UINT64_C(0x567800000000), 1u);
  uint64_t b = pack_twice(0x9876u, UINT64_C(0xABCD00000000), UINT64_C(0x567800000000), (uint64_t)-4);
  return a != UINT64_C(0x000012340000ABCD) || b != UINT64_C(0x0000987600005678);
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Vector bitselect `(a & m) | (b & ~m)` folds into `v128.bitselect` (0xFD 0x52) without dead
// `v128.and`/`v128.not` when single-use, and stays unfolded when an arm is multi-use.
@test
fn wasm_vec_bitselect_single_and_multi_use() {
    let lir = M"(lir ptr 8
sym @bsel_single fn global
sym @bsel_multi fn global
fn @bsel_single
  sig (ptr, ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr, v3: ptr):
  v4 = load.v4i32 v1 align 0
  v5 = load.v4i32 v2 align 0
  v6 = load.v4i32 v3 align 0
  v7 = not.v4i32 v6
  v8 = and.v4i32 v4, v6
  v9 = and.v4i32 v5, v7
  v10 = or.v4i32 v8, v9
  store v10, v0 align 0
  ret
fn @bsel_multi
  sig (ptr, ptr, ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr, v3: ptr, v4: ptr):
  v5 = load.v4i32 v2 align 0
  v6 = load.v4i32 v3 align 0
  v7 = load.v4i32 v4 align 0
  v8 = not.v4i32 v7
  v9 = and.v4i32 v5, v7
  v10 = and.v4i32 v6, v8
  v11 = or.v4i32 v9, v10
  store v11, v0 align 0
  store v9, v1 align 0
  ret
)";
    let wasm_os = tgt::axis_index("wasm", false);
    let wasm_isa = tgt::axis_index("wasm32", true);
    // Check single-use alone emits `v128.bitselect` (FD 52) with no dead `v128.and` (FD 4E) or `v128.not` (FD 4D).
    let single_only = M"(lir ptr 4
sym @bsel_single fn global
fn @bsel_single
  sig (ptr, ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr, v3: ptr):
  v4 = load.v4i32 v1 align 0
  v5 = load.v4i32 v2 align 0
  v6 = load.v4i32 v3 align 0
  v7 = not.v4i32 v6
  v8 = and.v4i32 v4, v6
  v9 = and.v4i32 v5, v7
  v10 = or.v4i32 v8, v9
  store v10, v0 align 0
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(single_only, wasm_os, wasm_isa, 0, &mut obj), "wasm single bitselect emits");
    let bitselect: [u8; 2] = [0xFD, 0x52];
    let vand: [u8; 2] = [0xFD, 0x4E];
    let vnot: [u8; 2] = [0xFD, 0x4D];
    assert(holds(&obj, bitselect[0..2]), "single-use bitselect emits v128.bitselect");
    assert(!holds(&obj, vand[0..2]), "single-use bitselect must not leave dead v128.and");
    assert(!holds(&obj, vnot[0..2]), "single-use bitselect must not leave dead v128.not");

    // Multi-use arm must NOT emit `v128.bitselect` (keeps `v128.and` alive and sound).
    let multi_only = M"(lir ptr 4
sym @bsel_multi fn global
fn @bsel_multi
  sig (ptr, ptr, ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr, v3: ptr, v4: ptr):
  v5 = load.v4i32 v2 align 0
  v6 = load.v4i32 v3 align 0
  v7 = load.v4i32 v4 align 0
  v8 = not.v4i32 v7
  v9 = and.v4i32 v5, v7
  v10 = and.v4i32 v6, v8
  v11 = or.v4i32 v9, v10
  store v11, v0 align 0
  store v9, v1 align 0
  ret
)";
    obj.truncate(0);
    assert(object_of(multi_only, wasm_os, wasm_isa, 0, &mut obj), "wasm multi bitselect emits");
    assert(!holds(&obj, bitselect[0..2]), "multi-use arm must not fold into v128.bitselect");
    assert(holds(&obj, vand[0..2]), "multi-use arm keeps v128.and");

    if !cli::has_cc() {
        return;
    }
    let drv = M"(#include <stdint.h>
void bsel_single(uint32_t *, const uint32_t *, const uint32_t *, const uint32_t *);
void bsel_multi(uint32_t *, uint32_t *, const uint32_t *, const uint32_t *, const uint32_t *);
int main(void) {
  uint32_t a[4] = {0x12345678u, 0x9ABCDEF0u, 0xF0F0F0F0u, 0x0F0F0F0Fu};
  uint32_t b[4] = {0xCAFEBABEu, 0xDEADBEEFu, 0x11223344u, 0x55667788u};
  uint32_t m[4] = {0xFFFF0000u, 0x00FF00FFu, 0xAAAAAAAAu, 0x00000000u};
  uint32_t o1[4], o2[4], o3[4];
  bsel_single(o1, a, b, m);
  bsel_multi(o2, o3, a, b, m);
  for (int i = 0; i < 4; i++) {
    uint32_t want = (a[i] & m[i]) | (b[i] & ~m[i]);
    if (o1[i] != want || o2[i] != want || o3[i] != (a[i] & m[i])) return 1 + i;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}
