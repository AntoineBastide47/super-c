// Native backend tests for x86-64 instruction selection, BMI/v3, and encoding.
import tests::codegen::native_test::helpers as *;
import lir::ir as *;
import target::table as tgt;
import target::a64 as a64;
import target::sysv as sv;
import codegen::abi as ab;
import tests::cli_harness as cli;
import std::cpu;
import std::cpu::detect;

// BMI1's `andn`, `blsr`, `blsi` and `blsmsk` (one `x - 1` that a test and a `xor` share), BMI2's shifts
// by a register of 8 to 64 bits, `rorx` and `mulx` (of a register and of a load), and `movbe` loads and
// stores of 16 to 64 bits: x86-64 with the three features on a processor that has them, and every
// target without them. A product whose high half follows it (`mulpair`, a 2-by-1 division step) is one
// `mul`: rax and rdx no homes there, the x86-64 object built with the features on every host.
@test
fn bmi_and_byte_reversed_forms_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @andn8 fn global
sym @blsr8 fn global
sym @blsi8 fn global
sym @blsmsk8 fn global
sym @shl8 fn global
sym @lshr8 fn global
sym @ashr8 fn global
sym @andn16 fn global
sym @blsr16 fn global
sym @blsi16 fn global
sym @blsmsk16 fn global
sym @shl16 fn global
sym @lshr16 fn global
sym @ashr16 fn global
sym @andn32 fn global
sym @blsr32 fn global
sym @blsi32 fn global
sym @blsmsk32 fn global
sym @shl32 fn global
sym @lshr32 fn global
sym @ashr32 fn global
sym @andn64 fn global
sym @blsr64 fn global
sym @blsi64 fn global
sym @blsmsk64 fn global
sym @shl64 fn global
sym @lshr64 fn global
sym @ashr64 fn global
sym @pow32 fn global
sym @rotl32 fn global
sym @ldbe32 fn global
sym @pow64 fn global
sym @rotl64 fn global
sym @ldbe64 fn global
sym @stbe16 fn global
sym @stbe32 fn global
sym @stbe64 fn global
sym @mulpair fn global
sym @mulhi fn global
sym @mulhim fn global
fn @andn8
  sig (i8, i8) -> i8
b0(v0: i8, v1: i8):
  v2 = not.i8 v0
  v3 = and.i8 v2, v1
  ret v3
fn @blsr8
  sig (i8) -> i8
b0(v0: i8):
  v1 = iconst.i8 -1
  v2 = add.i8 v0, v1
  v3 = and.i8 v0, v2
  ret v3
fn @blsi8
  sig (i8) -> i8
b0(v0: i8):
  v1 = neg.i8 v0
  v2 = and.i8 v1, v0
  ret v2
fn @blsmsk8
  sig (i8) -> i8
b0(v0: i8):
  v1 = iconst.i8 1
  v2 = sub.i8 v0, v1
  v3 = xor.i8 v2, v0
  ret v3
fn @shl8
  sig (i8, i8) -> i8
b0(v0: i8, v1: i8):
  v2 = shl.i8 v0, v1
  ret v2
fn @lshr8
  sig (i8, i8) -> i8
b0(v0: i8, v1: i8):
  v2 = lshr.i8 v0, v1
  ret v2
fn @ashr8
  sig (i8, i8) -> i8
b0(v0: i8, v1: i8):
  v2 = ashr.i8 v0, v1
  ret v2
fn @andn16
  sig (i16, i16) -> i16
b0(v0: i16, v1: i16):
  v2 = not.i16 v0
  v3 = and.i16 v2, v1
  ret v3
fn @blsr16
  sig (i16) -> i16
b0(v0: i16):
  v1 = iconst.i16 -1
  v2 = add.i16 v0, v1
  v3 = and.i16 v0, v2
  ret v3
fn @blsi16
  sig (i16) -> i16
b0(v0: i16):
  v1 = neg.i16 v0
  v2 = and.i16 v1, v0
  ret v2
fn @blsmsk16
  sig (i16) -> i16
b0(v0: i16):
  v1 = iconst.i16 1
  v2 = sub.i16 v0, v1
  v3 = xor.i16 v2, v0
  ret v3
fn @shl16
  sig (i16, i16) -> i16
b0(v0: i16, v1: i16):
  v2 = shl.i16 v0, v1
  ret v2
fn @lshr16
  sig (i16, i16) -> i16
b0(v0: i16, v1: i16):
  v2 = lshr.i16 v0, v1
  ret v2
fn @ashr16
  sig (i16, i16) -> i16
b0(v0: i16, v1: i16):
  v2 = ashr.i16 v0, v1
  ret v2
fn @andn32
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = not.i32 v0
  v3 = and.i32 v2, v1
  ret v3
fn @blsr32
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 -1
  v2 = add.i32 v0, v1
  v3 = and.i32 v0, v2
  ret v3
fn @blsi32
  sig (i32) -> i32
b0(v0: i32):
  v1 = neg.i32 v0
  v2 = and.i32 v1, v0
  ret v2
fn @blsmsk32
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 1
  v2 = sub.i32 v0, v1
  v3 = xor.i32 v2, v0
  ret v3
fn @shl32
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = shl.i32 v0, v1
  ret v2
fn @lshr32
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = lshr.i32 v0, v1
  ret v2
fn @ashr32
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = ashr.i32 v0, v1
  ret v2
fn @andn64
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = not.i64 v0
  v3 = and.i64 v2, v1
  ret v3
fn @blsr64
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 -1
  v2 = add.i64 v0, v1
  v3 = and.i64 v0, v2
  ret v3
fn @blsi64
  sig (i64) -> i64
b0(v0: i64):
  v1 = neg.i64 v0
  v2 = and.i64 v1, v0
  ret v2
fn @blsmsk64
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = sub.i64 v0, v1
  v3 = xor.i64 v2, v0
  ret v3
fn @shl64
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = shl.i64 v0, v1
  ret v2
fn @lshr64
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = lshr.i64 v0, v1
  ret v2
fn @ashr64
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = ashr.i64 v0, v1
  ret v2
fn @pow32
  sig (i32) -> i8
b0(v0: i32):
  v1 = iconst.i32 -1
  v2 = add.i32 v0, v1
  v3 = and.i32 v0, v2
  v4 = iconst.i32 0
  v5 = icmp.eq v3, v4
  v6 = iconst.i8 1
  v7 = iconst.i8 0
  v8 = select.i8 v5, v6, v7
  ret v8
fn @rotl32
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 5
  v2 = shl.i32 v0, v1
  v3 = iconst.i32 27
  v4 = lshr.i32 v0, v3
  v5 = or.i32 v2, v4
  ret v5
fn @ldbe32
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.i32 v0 align 0
  v2 = bswap.i32 v1
  ret v2
fn @pow64
  sig (i64) -> i8
b0(v0: i64):
  v1 = iconst.i64 -1
  v2 = add.i64 v0, v1
  v3 = and.i64 v0, v2
  v4 = iconst.i64 0
  v5 = icmp.eq v3, v4
  v6 = iconst.i8 1
  v7 = iconst.i8 0
  v8 = select.i8 v5, v6, v7
  ret v8
fn @rotl64
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 13
  v2 = shl.i64 v0, v1
  v3 = iconst.i64 51
  v4 = lshr.i64 v0, v3
  v5 = or.i64 v2, v4
  ret v5
fn @ldbe64
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i64 v0 align 0
  v2 = bswap.i64 v1
  ret v2
fn @stbe16
  sig (ptr, i16) -> void
b0(v0: ptr, v1: i16):
  v2 = bswap.i16 v1
  store v2, v0 align 0
  ret
fn @stbe32
  sig (ptr, i32) -> void
b0(v0: ptr, v1: i32):
  v2 = bswap.i32 v1
  store v2, v0 align 0
  ret
fn @stbe64
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = bswap.i64 v1
  store v2, v0 align 0
  ret
fn @mulpair
  sig (i64, i64, i64, i64, ptr) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: ptr):
  v5 = iconst.i64 1
  v6 = mul.i64 v3, v0
  v7 = mulhu.i64 v3, v0
  v8, v9 = addo.u.i64 v6, v1
  v10 = add.i64 v7, v0
  v11 = zext.i64 v9
  v12 = add.i64 v10, v11
  v13 = add.i64 v12, v5
  v14 = mul.i64 v13, v2
  v15 = sub.i64 v1, v14
  v16 = add.i64 v15, v2
  v17 = icmp.ugt v15, v8
  v18 = select.i64 v17, v16, v15
  v19 = select.i64 v17, v12, v13
  v20 = icmp.uge v18, v2
  br v20, b1, b2(v18, v19)
b1: unlikely
  v21 = add.i64 v19, v5
  v22 = sub.i64 v18, v2
  jmp b2(v22, v21)
b2(v23: i64, v24: i64):
  store v23, v4 align 3
  ret v24
fn @mulhi
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = mulhu.i64 v0, v1
  ret v2
fn @mulhim
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = load.i64 v0 align 0
  v3 = mulhu.i64 v2, v1
  ret v3
)";
    let drv = M"(#include <stdint.h>
#include <string.h>
uint8_t andn8(uint8_t, uint8_t); uint8_t blsr8(uint8_t); uint8_t blsi8(uint8_t); uint8_t blsmsk8(uint8_t); uint8_t shl8(uint8_t, uint8_t); uint8_t lshr8(uint8_t, uint8_t); uint8_t ashr8(uint8_t, uint8_t);
uint16_t andn16(uint16_t, uint16_t); uint16_t blsr16(uint16_t); uint16_t blsi16(uint16_t); uint16_t blsmsk16(uint16_t); uint16_t shl16(uint16_t, uint16_t); uint16_t lshr16(uint16_t, uint16_t); uint16_t ashr16(uint16_t, uint16_t);
uint32_t andn32(uint32_t, uint32_t); uint32_t blsr32(uint32_t); uint32_t blsi32(uint32_t); uint32_t blsmsk32(uint32_t); uint32_t shl32(uint32_t, uint32_t); uint32_t lshr32(uint32_t, uint32_t); uint32_t ashr32(uint32_t, uint32_t);
uint64_t andn64(uint64_t, uint64_t); uint64_t blsr64(uint64_t); uint64_t blsi64(uint64_t); uint64_t blsmsk64(uint64_t); uint64_t shl64(uint64_t, uint64_t); uint64_t lshr64(uint64_t, uint64_t); uint64_t ashr64(uint64_t, uint64_t);
uint8_t pow32(uint32_t); uint32_t rotl32(uint32_t); uint32_t ldbe32(const void *);
uint8_t pow64(uint64_t); uint64_t rotl64(uint64_t); uint64_t ldbe64(const void *);
void stbe16(void *, uint16_t);
void stbe32(void *, uint32_t);
void stbe64(void *, uint64_t);
uint64_t mulhi(uint64_t, uint64_t); uint64_t mulhim(const uint64_t *, uint64_t);
uint64_t mulpair(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
static const uint64_t v[] = {0, 1, 2, 3, 0x40, 0x7F, 0x80, 0xFF, 0x100, 0x8000, 0xFFFF, 0x12345678, 0x80000000, 0xFFFFFFFF,
  0x100000000ull, 0x8000000000000000ull, 0xFFFFFFFFFFFFFFFFull, 0x123456789ABCDEF0ull, 0xF0F0F0F0F0F0F0F0ull};
#define N (int)(sizeof v / sizeof v[0])
int main(void) {
  for (int i = 0; i < N; i++) {
    uint8_t x = (uint8_t)v[i], y = (uint8_t)v[(i + 5) % N];
    if (andn8(x, y) != (uint8_t)(~x & y)) return 801;
    if (blsr8(x) != (uint8_t)(x & (x - 1))) return 802;
    if (blsi8(x) != (uint8_t)(x & (0 - x))) return 803;
    if (blsmsk8(x) != (uint8_t)(x ^ (x - 1))) return 804;
    for (unsigned n = 0; n < 8; n += 3) {
      if (shl8(x, (uint8_t)n) != (uint8_t)(x << n)) return 805;
      if (lshr8(x, (uint8_t)n) != (uint8_t)(x >> n)) return 806;
      if (ashr8(x, (uint8_t)n) != (uint8_t)((int8_t)x >> n)) return 807;
    }
  }
  for (int i = 0; i < N; i++) {
    uint16_t x = (uint16_t)v[i], y = (uint16_t)v[(i + 5) % N];
    if (andn16(x, y) != (uint16_t)(~x & y)) return 1601;
    if (blsr16(x) != (uint16_t)(x & (x - 1))) return 1602;
    if (blsi16(x) != (uint16_t)(x & (0 - x))) return 1603;
    if (blsmsk16(x) != (uint16_t)(x ^ (x - 1))) return 1604;
    for (unsigned n = 0; n < 16; n += 3) {
      if (shl16(x, (uint16_t)n) != (uint16_t)(x << n)) return 1605;
      if (lshr16(x, (uint16_t)n) != (uint16_t)(x >> n)) return 1606;
      if (ashr16(x, (uint16_t)n) != (uint16_t)((int16_t)x >> n)) return 1607;
    }
  }
  for (int i = 0; i < N; i++) {
    uint32_t x = (uint32_t)v[i], y = (uint32_t)v[(i + 5) % N];
    if (andn32(x, y) != (uint32_t)(~x & y)) return 3201;
    if (blsr32(x) != (uint32_t)(x & (x - 1))) return 3202;
    if (blsi32(x) != (uint32_t)(x & (0 - x))) return 3203;
    if (blsmsk32(x) != (uint32_t)(x ^ (x - 1))) return 3204;
    for (unsigned n = 0; n < 32; n += 3) {
      if (shl32(x, (uint32_t)n) != (uint32_t)(x << n)) return 3205;
      if (lshr32(x, (uint32_t)n) != (uint32_t)(x >> n)) return 3206;
      if (ashr32(x, (uint32_t)n) != (uint32_t)((int32_t)x >> n)) return 3207;
    }
  }
  for (int i = 0; i < N; i++) {
    uint64_t x = (uint64_t)v[i], y = (uint64_t)v[(i + 5) % N];
    if (andn64(x, y) != (uint64_t)(~x & y)) return 6401;
    if (blsr64(x) != (uint64_t)(x & (x - 1))) return 6402;
    if (blsi64(x) != (uint64_t)(x & (0 - x))) return 6403;
    if (blsmsk64(x) != (uint64_t)(x ^ (x - 1))) return 6404;
    for (unsigned n = 0; n < 64; n += 3) {
      if (shl64(x, (uint64_t)n) != (uint64_t)(x << n)) return 6405;
      if (lshr64(x, (uint64_t)n) != (uint64_t)(x >> n)) return 6406;
      if (ashr64(x, (uint64_t)n) != (uint64_t)((int64_t)x >> n)) return 6407;
    }
  }
  for (int i = 0; i < N; i++) {
    uint32_t x = (uint32_t)v[i];
    if (pow32(x) != ((x & (x - 1)) == 0)) return 3208;
    if (rotl32(x) != (uint32_t)(x << 5 | x >> 27)) return 3209;
    unsigned char b[8]; memcpy(b, &v[i], 8);
    uint32_t be = 0; for (int k = 0; k < 4; k++) be = (uint32_t)(be << 8 | b[k]);
    if (ldbe32(b) != be) return 3210;
  }
  for (int i = 0; i < N; i++) {
    uint64_t x = (uint64_t)v[i];
    if (pow64(x) != ((x & (x - 1)) == 0)) return 6408;
    if (rotl64(x) != (uint64_t)(x << 13 | x >> 51)) return 6409;
    unsigned char b[8]; memcpy(b, &v[i], 8);
    uint64_t be = 0; for (int k = 0; k < 8; k++) be = (uint64_t)(be << 8 | b[k]);
    if (ldbe64(b) != be) return 6410;
  }
  for (int i = 0; i < N; i++) {
    unsigned char o[8] = {0}; uint16_t x = (uint16_t)v[i];
    stbe16(o, x);
    for (int k = 0; k < 2; k++) if (o[k] != (unsigned char)(x >> (16 - 8 - 8 * k))) return 1611;
  }
  for (int i = 0; i < N; i++) {
    unsigned char o[8] = {0}; uint32_t x = (uint32_t)v[i];
    stbe32(o, x);
    for (int k = 0; k < 4; k++) if (o[k] != (unsigned char)(x >> (32 - 8 - 8 * k))) return 3211;
  }
  for (int i = 0; i < N; i++) {
    unsigned char o[8] = {0}; uint64_t x = (uint64_t)v[i];
    stbe64(o, x);
    for (int k = 0; k < 8; k++) if (o[k] != (unsigned char)(x >> (64 - 8 - 8 * k))) return 6411;
  }
  for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) {
    uint64_t h = (uint64_t)(((unsigned __int128)v[i] * v[j]) >> 64);
    if (mulhi(v[i], v[j]) != h || mulhim(&v[i], v[j]) != h) return 12;
    uint64_t a = v[i], u0 = v[j], d = v[(i + j) % N] | 1, u1 = v[(i + 3) % N], r = 0, q;
    unsigned __int128 p = (unsigned __int128)u1 * a, s = p + u0;
    uint64_t q0 = (uint64_t)s, q1 = (uint64_t)(s >> 64) + a + 1, rr = u0 - q1 * d;
    if (rr > q0) { q1--; rr += d; }
    if (rr >= d) { q1++; rr -= d; }
    if (mulpair(a, u0, d, u1, &r) != q1 || r != rr) return 13;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
    assert_eq(run_bmi(lir, drv), 0);
    let mut o = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), BMI, &mut o),
        "the x86-64 object",
    );
}

// A loop that clears the lowest set bit (`w & (w - 1)`, BLSR) keeps the value in the register the loop
// carries it in and branches on BLSR's zero flag: one BLSR whose source is its destination, and the one
// `test` of the entry's check, no other. The counts it computes are the bits set.
@test
fn a_cleared_lowest_bit_stays_in_its_register() {
    let lir = M"(lir ptr 8
sym @ones fn global
fn @ones
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.eq v0, v1
  br v2, b2(v1), b1(v0, v1)
b1(v3: i64, v4: i64):
  v5 = iconst.i64 1
  v6 = add.i64 v4, v5
  v7 = sub.i64 v3, v5
  v8 = and.i64 v3, v7
  v9 = iconst.i64 0
  v10 = icmp.ne v8, v9
  br v10, b1(v8, v6), b2(v6)
b2(v11: i64):
  ret v11
)";
    let mut o = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), BMI, &mut o), "the object");
    let (at, size) = elf_text(&o);
    let mut blsr: u32 = 0;
    let mut same: u32 = 0;
    let mut tests: u32 = 0;
    for k in at..at + size {
        // BLSR r64: VEX C4, map 0F38, W1 with the destination in vvvv, F3 /1.
        if k + 4 < at + size && o[k] == 0xC4 && (o[k + 1] & 0x1F) == 2 && (o[k + 2] & 0x83) == 0x80 && o[k + 3] == 0xF3 && (o[k + 4] & 0xF8) == 0xC8 {
            blsr += 1;
            let dst = 15 - (o[k + 2] >> 3 & 15);
            let src = o[k + 4] & 7 | (o[k + 1] >> 5 & 1 ^ 1) << 3;
            same += (dst == src) as u32;
        }
        // TEST r64, r64 of one register: REX.W (and .R, .B alike), 85, mod 11 with reg = rm.
        if k + 2 < at + size && (o[k] & 0xFA) == 0x48 && (o[k] >> 2 & 1) == (o[k] & 1) && o[k + 1] == 0x85 && o[k + 2] >> 6 == 3 && (o[k + 2] >> 3 & 7) == (o[k + 2] & 7) {
            tests += 1;
        }
    }
    assert_eq(blsr, 1);
    assert_eq(same, 1);
    assert_eq(tests, 1);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int64_t ones(int64_t);
int main(void) {
  int64_t xs[5] = {0, 1, 0x50, -1, 0x123456789ABCDEF0};
  int64_t want[5] = {0, 1, 2, 64, 32};
  for (int i = 0; i < 5; i++) {
    if (ones(xs[i]) != want[i]) return 1 + i;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_bmi(lir, drv), 0);
}

// Bit counts of 64, 32, 16 and 8 bits with the processor's count instruction (x86-64 `popcnt`, the
// narrow operands zero-extended) and without it.
@test
fn bit_counts_with_and_without_popcnt_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @p64 fn global\nsym @p32 fn global\nsym @p16 fn global\nsym @p8 fn global\nfn @p64\n  sig (i64) -> i64\nb0(v0: i64):\n  v1 = popcnt.i64 v0\n  ret v1\nfn @p32\n  sig (i32) -> i32\nb0(v0: i32):\n  v1 = popcnt.i32 v0\n  ret v1\nfn @p16\n  sig (i16) -> i16\nb0(v0: i16):\n  v1 = popcnt.i16 v0\n  ret v1\nfn @p8\n  sig (i8) -> i8\nb0(v0: i8):\n  v1 = popcnt.i8 v0\n  ret v1\n";
    let drv = "#include <stdint.h>\nuint64_t p64(uint64_t);\nuint32_t p32(uint32_t);\nuint16_t p16(uint16_t);\nuint8_t p8(uint8_t);\nint main(void) {\n  uint64_t s = 0x9E3779B97F4A7C15u;\n  for (int i = 0; i < 1000; i++) {\n    s ^= s << 13;\n    s ^= s >> 7;\n    s ^= s << 17;\n    if (p64(s) != (uint64_t)__builtin_popcountll(s)) return 1;\n    if (p32((uint32_t)s) != (uint32_t)__builtin_popcount((uint32_t)s)) return 2;\n    if (p16((uint16_t)s) != (uint16_t)__builtin_popcount((uint16_t)s)) return 3;\n    if (p8((uint8_t)s) != (uint8_t)__builtin_popcount((uint8_t)s)) return 4;\n  }\n  if (p64(UINT64_MAX) != 64 || p64(0) != 0 || p32(UINT32_MAX) != 32 || p16(0xFFFF) != 16 || p8(0xFF) != 8) return 5;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_popcnt(lir, drv), 0);
}

// The C library's exact rounding, absolute value, minimum and maximum of f64 and f32, which arm64 expands
// in place of the call (`frintm`, `frintp`, `frinta`, `frintz`, `fabs`, `fminnm`, `fmaxnm`) and x86-64 too
// (SSE2's `andpd`, `minsd`, `maxsd`; SSE4.1's `roundsd`, `blendvpd`), equal the library's on signed zeros, halves, the
// last fraction below one half, infinities and NaN (a minimum or maximum of two zeros may be either).
@test
fn libm_rounding_minimum_and_maximum_calls_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @floor fn global\nsym @t_floor fn global\nsym @floorf fn global\nsym @t_floorf fn global\nsym @ceil fn global\nsym @t_ceil fn global\nsym @ceilf fn global\nsym @t_ceilf fn global\nsym @round fn global\nsym @t_round fn global\nsym @roundf fn global\nsym @t_roundf fn global\nsym @trunc fn global\nsym @t_trunc fn global\nsym @truncf fn global\nsym @t_truncf fn global\nsym @fabs fn global\nsym @t_fabs fn global\nsym @fabsf fn global\nsym @t_fabsf fn global\nsym @fmin fn global\nsym @t_fmin fn global\nsym @fminf fn global\nsym @t_fminf fn global\nsym @fmax fn global\nsym @t_fmax fn global\nsym @fmaxf fn global\nsym @t_fmaxf fn global\nfn @t_floor\n  sig (f64) -> f64\nb0(v0: f64):\n  v1 = call.f64 @floor(v0) : (f64) -> f64\n  ret v1\nfn @t_floorf\n  sig (f32) -> f32\nb0(v0: f32):\n  v1 = call.f32 @floorf(v0) : (f32) -> f32\n  ret v1\nfn @t_ceil\n  sig (f64) -> f64\nb0(v0: f64):\n  v1 = call.f64 @ceil(v0) : (f64) -> f64\n  ret v1\nfn @t_ceilf\n  sig (f32) -> f32\nb0(v0: f32):\n  v1 = call.f32 @ceilf(v0) : (f32) -> f32\n  ret v1\nfn @t_round\n  sig (f64) -> f64\nb0(v0: f64):\n  v1 = call.f64 @round(v0) : (f64) -> f64\n  ret v1\nfn @t_roundf\n  sig (f32) -> f32\nb0(v0: f32):\n  v1 = call.f32 @roundf(v0) : (f32) -> f32\n  ret v1\nfn @t_trunc\n  sig (f64) -> f64\nb0(v0: f64):\n  v1 = call.f64 @trunc(v0) : (f64) -> f64\n  ret v1\nfn @t_truncf\n  sig (f32) -> f32\nb0(v0: f32):\n  v1 = call.f32 @truncf(v0) : (f32) -> f32\n  ret v1\nfn @t_fabs\n  sig (f64) -> f64\nb0(v0: f64):\n  v1 = call.f64 @fabs(v0) : (f64) -> f64\n  ret v1\nfn @t_fabsf\n  sig (f32) -> f32\nb0(v0: f32):\n  v1 = call.f32 @fabsf(v0) : (f32) -> f32\n  ret v1\nfn @t_fmin\n  sig (f64, f64) -> f64\nb0(v0: f64, v1: f64):\n  v2 = call.f64 @fmin(v0, v1) : (f64, f64) -> f64\n  ret v2\nfn @t_fminf\n  sig (f32, f32) -> f32\nb0(v0: f32, v1: f32):\n  v2 = call.f32 @fminf(v0, v1) : (f32, f32) -> f32\n  ret v2\nfn @t_fmax\n  sig (f64, f64) -> f64\nb0(v0: f64, v1: f64):\n  v2 = call.f64 @fmax(v0, v1) : (f64, f64) -> f64\n  ret v2\nfn @t_fmaxf\n  sig (f32, f32) -> f32\nb0(v0: f32, v1: f32):\n  v2 = call.f32 @fmaxf(v0, v1) : (f32, f32) -> f32\n  ret v2\n";
    let drv = "#include <math.h>\n#include <string.h>\n#include <stdint.h>\ndouble t_floor(double);\nfloat t_floorf(float);\ndouble t_ceil(double);\nfloat t_ceilf(float);\ndouble t_round(double);\nfloat t_roundf(float);\ndouble t_trunc(double);\nfloat t_truncf(float);\ndouble t_fabs(double);\nfloat t_fabsf(float);\ndouble t_fmin(double, double);\nfloat t_fminf(float, float);\ndouble t_fmax(double, double);\nfloat t_fmaxf(float, float);\nstatic int same64(double x, double y) { uint64_t a, b; memcpy(&a, &x, 8); memcpy(&b, &y, 8); return a == b || (x != x && y != y) || (x == 0 && y == 0); }\nstatic int same32(float x, float y) { uint32_t a, b; memcpy(&a, &x, 4); memcpy(&b, &y, 4); return a == b || (x != x && y != y) || (x == 0 && y == 0); }\nstatic int bits64(double x, double y) { uint64_t a, b; memcpy(&a, &x, 8); memcpy(&b, &y, 8); return a == b || (x != x && y != y); }\nstatic int bits32(float x, float y) { uint32_t a, b; memcpy(&a, &x, 4); memcpy(&b, &y, 4); return a == b || (x != x && y != y); }\nint main(void) {\n  double v[14] = {0.0, -0.0, 0.5, -0.5, 1.5, -1.5, 2.5, -2.5, 0.49999999999999994, 4503599627370497.0, 1e300, -INFINITY, NAN, -3.75};\n  for (int i = 0; i < 14; i++) {\n    double x = v[i];\n    float f = (float)x;\n    if (!bits64(t_floor(x), floor(x))) return 1;\n    if (!bits32(t_floorf(f), floorf(f))) return 2;\n    if (!bits64(t_ceil(x), ceil(x))) return 3;\n    if (!bits32(t_ceilf(f), ceilf(f))) return 4;\n    if (!bits64(t_round(x), round(x))) return 5;\n    if (!bits32(t_roundf(f), roundf(f))) return 6;\n    if (!bits64(t_trunc(x), trunc(x))) return 7;\n    if (!bits32(t_truncf(f), truncf(f))) return 8;\n    if (!bits64(t_fabs(x), fabs(x))) return 9;\n    if (!bits32(t_fabsf(f), fabsf(f))) return 10;\n    for (int j = 0; j < 14; j++) {\n      double y = v[j];\n      float g = (float)y;\n      if (!same64(t_fmin(x, y), fmin(x, y))) return 11;\n      if (!same32(t_fminf(f, g), fminf(f, g))) return 12;\n      if (!same64(t_fmax(x, y), fmax(x, y))) return 13;\n      if (!same32(t_fmaxf(f, g), fmaxf(f, g))) return 14;\n    }\n  }\n  return 0;\n}\n";
    // SSE4.1's `fmin` and `fmax` (`fminf`, `fmaxf`) blend the NaN's mask in xmm0: BLENDVPS, BLENDVPD.
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), SSE41, &mut obj),
        "the SSE4.1 object",
    );
    let bps: [u8; 4] = [0x66, 0x0F, 0x38, 0x14];
    let bpd: [u8; 4] = [0x66, 0x0F, 0x38, 0x15];
    assert(holds(&obj, bps[0..4]) && holds(&obj, bpd[0..4]), "the blends");
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_sse41(lir, drv), 0);
}

// A function with run-time copies (`lir::lower`'s CPU-level check: the level byte, then a call of the copy
// with the entry's parameters) is on x86-64 a check that jumps to the copy with the arguments as they arrived
// (`x64gen::dispatcher`: cmp byte ptr [rip + level], 1 (80 3D, a relocation, 01); jae rel32 (0F 83)), then
// the body without the check, under a local name. Both sides run: the level byte 0 adds, 1 takes the copy,
// which subtracts. On Microsoft x64 a vector result's body keeps the result's pointer in rcx (mov rax, rcx:
// 48 89 C8), no slot (no mov [rbp + d], rcx: 48 89 4D; nor mov [rsp + d], rcx: 48 89 4C 24).
@test
fn a_copys_check_jumps_with_the_arguments_as_they_arrived() {
    let lir = M"(lir ptr 8
sym @__sc_simd_lv data global
sym @pick fn global
sym @pick_hi fn global
data @__sc_simd_lv size 1 align 0
fn @pick_hi
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = sub.i64 v0, v1
  ret v2
fn @pick
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = symaddr @__sc_simd_lv
  v3 = iconst.i8 1
  v4 = aload.i8 v2 relaxed
  v5 = icmp.uge v4, v3
  br v5, b2, b1
b1:
  v6 = add.i64 v0, v1
  ret v6
b2:
  v7 = call.i64 @pick_hi(v0, v1) : (i64, i64) -> i64
  ret v7
)";
    let chk: [u8; 2] = [0x80, 0x3D];
    let jae: [u8; 3] = [0x01, 0x0F, 0x83];
    let x64 = tgt::axis_index("x86_64", true);
    let oss: [str; 2] = ["linux", "windows"];
    for k in 0..2usize {
        let mut obj = Vector::<u8>::new();
        assert(object_of(lir, tgt::axis_index(unsafe oss[k], false), x64, 0, &mut obj), unsafe oss[k]);
        assert(holds(&obj, chk[0..2]) && holds(&obj, jae[0..3]), unsafe oss[k]);
    }
    let vec = M"(lir ptr 8
sym @__sc_simd_lv data global
sym @vadd fn global
sym @vadd_hi fn global
data @__sc_simd_lv size 1 align 0
fn @vadd_hi
  sig (v4f32, v4f32) -> v4f32
b0(v0: v4f32, v1: v4f32):
  v2 = fsub.v4f32 v0, v1
  ret v2
fn @vadd
  sig (v4f32, v4f32) -> v4f32
b0(v0: v4f32, v1: v4f32):
  v2 = symaddr @__sc_simd_lv
  v3 = iconst.i8 1
  v4 = aload.i8 v2 relaxed
  v5 = icmp.uge v4, v3
  br v5, b2, b1
b1:
  v6 = fadd.v4f32 v0, v1
  ret v6
b2:
  v7 = call.v4f32 @vadd_hi(v0, v1) : (v4f32, v4f32) -> v4f32
  ret v7
)";
    let mut wo = Vector::<u8>::new();
    assert(object_of(vec, tgt::axis_index("windows", false), x64, 0, &mut wo), "the Microsoft x64 object");
    let kept: [u8; 3] = [0x48, 0x89, 0xC8];
    let spill: [u8; 3] = [0x48, 0x89, 0x4D];
    let spsp: [u8; 4] = [0x48, 0x89, 0x4C, 0x24];
    assert(
        holds(&wo, chk[0..2]) && holds(&wo, kept[0..3]) && !holds(&wo, spill[0..3]) && !holds(&wo, spsp[0..4]),
        "the vector body",
    );
    // System V: the body without the check is one block with its entry (`strip_dispatch`), so the arguments
    // stay where they arrive: `addps xmm0, xmm1` (0F 58 C1), no `movaps` copy (0F 28, a register ModRM).
    let mut lo = Vector::<u8>::new();
    assert(object_of(vec, tgt::axis_index("linux", false), x64, 0, &mut lo), "the System V object");
    let add01: [u8; 3] = [0x0F, 0x58, 0xC1];
    let mut copies = false;
    for at in 0..lo.len() - 2 {
        copies = copies || lo[at] == 0x0F && lo[at + 1] == 0x28 && lo[at + 2] >= 0xC0;
    }
    assert(holds(&lo, add01[0..3]) && !copies, "the System V vector body");
    let drv = M"(#include <stdint.h>
extern unsigned char __sc_simd_lv;
int64_t pick(int64_t, int64_t);
int main(void) {
  if (pick(5, 3) != 8) return 1;
  __sc_simd_lv = 1;
  if (pick(5, 3) != 2) return 2;
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// x86-64: a 64-bit product and its high half of the same operands in one block are one `mul` (rdx:rax,
// `x64gen::twin_product`), the low half first or the high one: no `imul r64, r/m64` (REX.W 0F AF) stays.
// Both give C's 128-bit product's halves.
@test
fn a_product_and_its_high_half_are_one_mul() {
    let lir = M"(lir ptr 8
sym @lohi fn global
sym @hilo fn global
fn @lohi
  sig (i64, i64, ptr) -> i64
b0(v0: i64, v1: i64, v2: ptr):
  v3 = mul.i64 v0, v1
  v4 = mulhu.i64 v0, v1
  store v4, v2 align 3
  ret v3
fn @hilo
  sig (i64, i64, ptr) -> i64
b0(v0: i64, v1: i64, v2: ptr):
  v3 = mulhu.i64 v1, v0
  v4 = mul.i64 v0, v1
  store v3, v2 align 3
  ret v4
)";
    let imul: [u8; 3] = [0x48, 0x0F, 0xAF];
    let x64 = tgt::axis_index("x86_64", true);
    let oss: [str; 2] = ["linux", "windows"];
    for k in 0..2usize {
        let mut obj = Vector::<u8>::new();
        assert(object_of(lir, tgt::axis_index(unsafe oss[k], false), x64, 0, &mut obj), unsafe oss[k]);
        assert(!holds(&obj, imul[0..3]), unsafe oss[k]);
    }
    let drv = M"(#include <stdint.h>
int64_t lohi(int64_t, int64_t, int64_t *);
int64_t hilo(int64_t, int64_t, int64_t *);
int main(void) {
  uint64_t xs[4] = {3, 0xFFFFFFFFFFFFFFFFull, 0x123456789ABCDEFull, 0x8000000000000001ull};
  for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) {
    unsigned __int128 p = (unsigned __int128)xs[i] * xs[j];
    int64_t h1 = 0, h2 = 0;
    if ((uint64_t)lohi((int64_t)xs[i], (int64_t)xs[j], &h1) != (uint64_t)p || (uint64_t)h1 != (uint64_t)(p >> 64)) return 1;
    if ((uint64_t)hilo((int64_t)xs[i], (int64_t)xs[j], &h2) != (uint64_t)p || (uint64_t)h2 != (uint64_t)(p >> 64)) return 2;
  }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// A value plus 1 when another is (or is not) 0 adds the carry of `cmp p, 1` (x86-64): `@nei` (`x + (p != 0)`) and
// `@eqf` subtract the borrow from `x + 1` (`sbb r, -1`), `@eqi` and `@nef` add it (`adc r, 0`); the zero on
// either side of the comparison; `@nel`'s loaded value, which the comparison reads from memory, keeps the
// `setcc`. They give the C results.
@test
fn x86_increments_on_a_zero_test_take_the_carry() {
    let lir = M"(lir ptr 8
sym @nei fn global
sym @eqi fn global
sym @nef fn global
sym @eqf fn global
sym @nel fn global
fn @nei
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = iconst.i32 1
  v4 = add.i32 v0, v3
  v5 = icmp.ne v1, v2
  v6 = select.i32 v5, v4, v0
  ret v6
fn @eqi
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = iconst.i32 1
  v4 = add.i32 v0, v3
  v5 = icmp.eq v1, v2
  v6 = select.i32 v5, v4, v0
  ret v6
fn @nef
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = iconst.i32 1
  v4 = add.i32 v0, v3
  v5 = icmp.ne v2, v1
  v6 = select.i32 v5, v0, v4
  ret v6
fn @eqf
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = iconst.i32 1
  v4 = add.i32 v0, v3
  v5 = icmp.eq v2, v1
  v6 = select.i32 v5, v0, v4
  ret v6
fn @nel
  sig (i32, ptr) -> i32
b0(v0: i32, v1: ptr):
  v2 = iconst.i32 0
  v3 = iconst.i32 1
  v4 = add.i32 v0, v3
  v5 = load.i32 v1 align 2
  v6 = icmp.ne v5, v2
  v7 = select.i32 v6, v4, v0
  ret v7
)";
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("linux", false), x64, OMIT_FP, &mut obj), "the System V object");
    // cmp esi, 1; sbb eax, -1 (`@nei`, `@eqf`); cmp esi, 1; adc eax, 0 (`@eqi`, `@nef`);
    // cmp [rsi], 1; sbb eax, -1 (`@nel`).
    let nei_s: [u8; 6] = [0x83, 0xFE, 0x01, 0x83, 0xD8, 0xFF];
    let eqi_s: [u8; 6] = [0x83, 0xFE, 0x01, 0x83, 0xD0, 0x00];
    let nel_s: [u8; 6] = [0x83, 0x3E, 0x01, 0x83, 0xD8, 0xFF];
    assert(holds(&obj, nei_s[0..6]) && holds(&obj, eqi_s[0..6]) && holds(&obj, nel_s[0..6]), "nei, eqi, nel");
    let drv = M"(#include <stdint.h>
int32_t nei(int32_t, int32_t);
int32_t eqi(int32_t, int32_t);
int32_t nef(int32_t, int32_t);
int32_t eqf(int32_t, int32_t);
int32_t nel(int32_t, const int32_t *);
int main(void) {
  static const int32_t v[5] = {0, 1, -1, 7, -2147483647 - 1};
  for (int i = 0; i < 5; i++)
    for (int k = 0; k < 5; k++) {
      int32_t x = v[i], p = v[k];
      int32_t x1 = (int32_t)((uint32_t)x + 1);
      if (nei(x, p) != (p != 0 ? x1 : x)) return 1;
      if (eqi(x, p) != (p == 0 ? x1 : x)) return 2;
      if (nef(x, p) != (0 != p ? x : x1)) return 3;
      if (eqf(x, p) != (0 == p ? x : x1)) return 4;
      if (nel(x, &p) != (p != 0 ? x1 : x)) return 5;
    }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// A shift by a narrow integer the width's mask reads reads the count's low bits where they are (x86-64, arm64):
// `@space`'s bit table lookup shifts by `cl` as the byte arrived (Microsoft x64), with no extension and no
// copy out of rcx and back. It gives the C result.
@test
fn shift_counts_read_narrow_integers_where_they_are() {
    let lir = M"(lir ptr 8
sym @space fn global
fn @space
  sig (i8) -> i8
b0(v0: i8):
  v1 = iconst.i64 63
  v2 = iconst.i64 4294977024
  v3 = iconst.i8 32
  v4 = icmp.ule v0, v3
  v5 = zext.i64 v0
  v6 = and.i64 v5, v1
  v7 = lshr.i64 v2, v6
  v8 = trunc.i8 v7
  v9 = and.i8 v4, v8
  ret v9
)";
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("windows", false), x64, OMIT_FP, &mut obj), "the Microsoft x64 object");
    // cmp cl, 32; setbe al; shr rdx, cl; and al, dl; ret (no zext, no copy out of rcx).
    let seq: [u8; 12] = [0x80, 0xF9, 0x20, 0x0F, 0x96, 0xC0, 0x48, 0xD3, 0xEA, 0x20, 0xD0, 0xC3];
    assert(holds(&obj, seq[0..12]), "space");
    let drv = M"(#include <stdint.h>
#include <stdbool.h>
bool space(uint8_t);
int main(void) {
  for (int c = 0; c < 256; c++)
    if (space((uint8_t)c) != (c == 32 || c == 9 || c == 10 || c == 13)) return 1;
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// A value the home plan gives a caller-saved register that none is free for when it is made takes a
// callee-saved one, which no later home takes over (Microsoft x64): `@ipow`'s `b^8`, which its unrolled loop
// multiplies by, stays in a register; nothing goes to the stack (`mov [rsp + d], r`, `mov r, [rsp + d]`).
// It gives the C result.
@test
fn x86_homes_without_a_free_scratch_register_take_a_callee_saved_one() {
    let lir = M"(lir ptr 8
sym @ipow fn global
fn @ipow
  sig (i64, i32) -> i64
b0(v0: i64, v1: i32):
  v2 = iconst.i64 1
  v3 = iconst.i32 0
  v4 = iconst.i32 1
  v5 = iconst.i32 -8
  v6 = and.i32 v1, v5
  v7 = icmp.ne v6, v3
  br v7, b3, b2(v1, v2)
b1(v8: i32, v9: i64):
  v10 = mul.i64 v9, v0
  v11 = sub.i32 v8, v4
  v12 = icmp.eq v11, v3
  br v12, b7, b1(v11, v10)
b2(v13: i32, v14: i64): novec
  v15 = icmp.eq v13, v3
  br v15, b5(v14), b1(v13, v14)
b3:
  v16 = sub.i32 v1, v6
  v17 = mul.i64 v0, v0
  v18 = mul.i64 v17, v17
  v19 = mul.i64 v18, v18
  v20 = iconst.i32 8
  jmp b4(v6, v2)
b4(v21: i32, v22: i64): novec
  v23 = mul.i64 v22, v19
  v24 = sub.i32 v21, v20
  v25 = icmp.ne v24, v3
  br v25, b4(v24, v23), b6
b5(v26: i64):
  ret v26
b6:
  jmp b2(v16, v23)
b7:
  ret v10
)";
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("windows", false), x64, OMIT_FP, &mut obj), "the Microsoft x64 object");
    let mut stack = false;
    for x in 0..obj.len() - 2 {
        // 89 or 8B, ModRM with a disp8 and a SIB byte, the SIB of [rsp].
        stack = stack || (obj[x] == 0x89 || obj[x] == 0x8B) && (obj[x + 1] & 0xC7) == 0x44 && obj[x + 2] == 0x24;
    }
    assert(!stack, "ipow");
    let drv = M"(#include <stdint.h>
int64_t ipow(int64_t, int32_t);
int main(void) {
  for (int e = 0; e < 40; e++) {
    int64_t r = 1;
    for (int k = 0; k < e; k++) r = (int64_t)((uint64_t)r * 3u);
    if (ipow(3, e) != r) return 1;
  }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// A comparison of the operands of the subtraction just emitted reads its flags (x86-64): `@absd`'s
// `b - a` is the comparison of `a` and `b` the other way, `@satsub`'s `a - b` that comparison itself; no
// `cmp`. They give the C results.
@test
fn x86_comparisons_read_a_subtraction_s_flags() {
    let lir = M"(lir ptr 8
sym @absd fn global
sym @satsub fn global
fn @absd
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = sub.i32 v0, v1
  v3 = sub.i32 v1, v0
  v4 = icmp.ugt v0, v1
  v5 = select.i32 v4, v2, v3
  ret v5
fn @satsub
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = sub.i32 v0, v1
  v3 = iconst.i32 0
  v4 = icmp.ult v0, v1
  v5 = select.i32 v4, v3, v2
  ret v5
)";
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("linux", false), x64, OMIT_FP, &mut obj), "the System V object");
    // sub ecx, esi; sub eax, edi; cmovb eax, ecx. sub eax, esi; mov ecx, 0; cmovb eax, ecx.
    let ab: [u8; 7] = [0x29, 0xF1, 0x29, 0xF8, 0x0F, 0x42, 0xC1];
    let ss: [u8; 10] = [0x29, 0xF0, 0xB9, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x42, 0xC1];
    assert(holds(&obj, ab[0..7]) && holds(&obj, ss[0..10]), "absd, satsub");
    let drv = M"(#include <stdint.h>
uint32_t absd(uint32_t, uint32_t);
uint32_t satsub(uint32_t, uint32_t);
int main(void) {
  static const uint32_t v[5] = {0, 1, 7, 0x80000000u, 0xFFFFFFFFu};
  for (int i = 0; i < 5; i++)
    for (int k = 0; k < 5; k++) {
      uint32_t a = v[i], b = v[k];
      if (absd(a, b) != (a > b ? a - b : b - a)) return 1;
      if (satsub(a, b) != (a < b ? 0 : a - b)) return 2;
    }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// The first of a chain of in-place integer operations that the return takes the last of starts in the
// return's register (x86-64): `@align`'s sum is `lea rax, [rdi + 15]` before `and rax, -16`, `@sdiv4`'s
// rounding sum adds into rax, the register of its dying second operand, before `sar eax, 2`; no copy
// before the `ret`. They give the C results.
@test
fn x86_operation_chains_start_in_the_return_register() {
    let lir = M"(lir ptr 8
sym @align fn global
sym @sdiv4 fn global
fn @align
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 15
  v2 = iconst.i64 -16
  v3 = add.i64 v0, v1
  v4 = and.i64 v3, v2
  ret v4
fn @sdiv4
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 31
  v2 = iconst.i32 30
  v3 = iconst.i32 2
  v4 = ashr.i32 v0, v1
  v5 = lshr.i32 v4, v2
  v6 = add.i32 v0, v5
  v7 = ashr.i32 v6, v3
  ret v7
)";
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("linux", false), x64, OMIT_FP, &mut obj), "the System V object");
    // lea rax, [rdi + 15]; and rax, -16; ret. add eax, edi; sar eax, 2; ret.
    let al: [u8; 9] = [0x48, 0x8D, 0x47, 0x0F, 0x48, 0x83, 0xE0, 0xF0, 0xC3];
    let sd: [u8; 6] = [0x01, 0xF8, 0xC1, 0xF8, 0x02, 0xC3];
    assert(holds(&obj, al[0..9]) && holds(&obj, sd[0..6]), "align, sdiv4");
    let drv = M"(#include <stdint.h>
int64_t align(int64_t);
int32_t sdiv4(int32_t);
int main(void) {
  static const int32_t v[6] = {0, 1, -1, 7, -7, -2147483647 - 1};
  for (int i = 0; i < 6; i++) {
    if (align(v[i]) != ((int64_t)v[i] + 15 & -16)) return 1;
    if (sdiv4(v[i]) != v[i] / 4) return 2;
  }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// x86-64: a value a returned select takes as its false side, past the select's folded comparison, is
// made in the return register: `@od`'s `b + 7` is `lea eax, [rdx + 7]`, the `cmovne` writes over it, no
// `mov rax, rdx`. It gives the C results.
@test
fn x86_returned_selects_make_their_false_side_in_the_return_register() {
    let lir = M"(lir ptr 8
sym @od fn global
fn @od
  sig (i32, i32, i32) -> i32
b0(v0: i32, v1: i32, v2: i32):
  v3 = iconst.i32 1
  v4 = iconst.i32 0
  v5 = iconst.i32 7
  v6 = and.i32 v0, v3
  v7 = add.i32 v2, v5
  v8 = icmp.ne v6, v4
  v9 = select.i32 v8, v1, v7
  ret v9
)";
    let drv = M"(#include <stdint.h>
uint32_t od(uint32_t, uint32_t, uint32_t);
int main(void) {
  return od(3, 10, 20) != 10 || od(4, 10, 20) != 27;
}
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    let lea: [u8; 3] = [0x8D, 0x42, 0x07];
    let mv: [u8; 3] = [0x48, 0x89, 0xD0];
    assert(holds(&obj, lea[0..3]) && !holds(&obj, mv[0..3]), "od");
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// x86-64: a returned load whose address dies in another register loads into the return register:
// `@sl`'s `mov eax, [rdx]` after the `cmov` of the addresses, no `mov rax, rdx`. It gives the C results.
@test
fn x86_returned_loads_load_into_the_return_register() {
    let lir = M"(lir ptr 8
sym @sl fn global
fn @sl
  sig (i32, ptr, ptr) -> i32
b0(v0: i32, v1: ptr, v2: ptr):
  v3 = iconst.i32 0
  v4 = icmp.ne v0, v3
  v5 = select.ptr v4, v1, v2
  v6 = load.i32 v5 align 2
  ret v6
)";
    let drv = M"(#include <stdint.h>
int32_t sl(int32_t, const int32_t *, const int32_t *);
int main(void) {
  static const int32_t p = 5, q = 9;
  return sl(1, &p, &q) != 5 || sl(0, &p, &q) != 9;
}
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    let ld: [u8; 2] = [0x8B, 0x02];
    let mv: [u8; 3] = [0x48, 0x89, 0xD0];
    assert(holds(&obj, ld[0..2]) && !holds(&obj, mv[0..3]), "sl");
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// x86-64: a returned `lea` sum takes the return register over an operand that dies there: `@sw`'s swap of
// adjacent bit pairs ends in `lea eax, [rax + 2*rdi]`, no copy after it. It gives the C results.
@test
fn x86_returned_lea_sums_write_over_a_dying_operand() {
    let lir = M"(lir ptr 8
sym @sw fn global
fn @sw
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 1
  v2 = iconst.i32 1431655765
  v3 = lshr.i32 v0, v1
  v4 = and.i32 v3, v2
  v5 = and.i32 v0, v2
  v6 = shl.i32 v5, v1
  v7 = add.i32 v4, v6
  ret v7
)";
    let drv = M"(#include <stdint.h>
uint32_t sw(uint32_t);
int main(void) {
  static const uint32_t v[4] = {0, 1, 0x80000000u, 0x12345678u};
  for (int i = 0; i < 4; i++)
    if (sw(v[i]) != (((v[i] >> 1) & 0x55555555u) | ((v[i] & 0x55555555u) << 1))) return 1;
  return 0;
}
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    // lea eax, [rcx + 2*rdi]; leave; ret (no copy after the lea).
    let lea: [u8; 5] = [0x8D, 0x04, 0x79, 0xC9, 0xC3];
    assert(holds(&obj, lea[0..5]), "sw");
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// x86-64: `@bs` sums the bytes with `psadbw` in the zeros' register, no copy of the bytes (`movaps`). It
// gives the C results.
@test
fn x86_byte_sums_take_the_zeros_register() {
    let lir = M"(lir ptr 8
sym @bs fn global
fn @bs
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v16i8 v1 align 0
  v3 = load.v2i64 v0 align 3
  v4 = vsumw.v2i64 v3, v2
  store v4, v0 align 3
  ret
)";
    let drv = M"(#include <stdint.h>
void bs(uint64_t *, const uint8_t *);
int main(void) {
  static uint8_t b[16];
  uint64_t s[2] = {7, 9}, w0 = 7, w1 = 9;
  for (int k = 0; k < 16; k++) {
    b[k] = (uint8_t)(k * 37 + 200);
    if (k < 8) w0 += b[k]; else w1 += b[k];
  }
  bs(s, b);
  return s[0] != w0 || s[1] != w1;
}
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    let sad: [u8; 2] = [0x0F, 0xF6];
    assert(holds(&obj, sad[0..2]) && !movaps_rr(&obj), "bs");
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// Whether `bytes` holds an x86-64 64-bit copy into rax (`mov rax, r`: REX.W 89, a register ModRM byte
// whose destination is rax).
const fn copies_into_rax(bytes: &Vector<u8>) bool {
    for at in 0..bytes.len() - 2 {
        let m = bytes[at + 2];
        if (bytes[at] == 0x48 || bytes[at] == 0x4C) && bytes[at + 1] == 0x89 && m >= 0xC0 && (m & 7) == 0 && m != 0xC0 {
            return true;
        }
    }
    return false;
}

// x86-64: a returned value is made in the return register through the steps before the return: a
// commutative one reading it second (`@or0`'s `or` of two tests of 8 bits, `@bf`'s field), a truncation
// (`@mh`), an `and` of the low 8 bits as `movzx` (`@bf`) and an extension (`@mh`) into it. `@sx`'s field
// of 8 bits that a left and a right shift extract is `shr` and `movsx`; `@sv`'s right shift by a variable
// extracts no field. No copy into rax; they give the C results.
@test
fn x86_returned_chains_make_their_values_in_the_return_register() {
    let lir = M"(lir ptr 8
sym @or0 fn global
sym @mh fn global
sym @bf fn global
sym @sx fn global
fn @or0
  sig (i32, i32) -> i8
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = icmp.eq v0, v2
  v4 = icmp.eq v1, v2
  v5 = or.i8 v3, v4
  ret v5
fn @mh
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i64 32
  v3 = zext.i64 v0
  v4 = zext.i64 v1
  v5 = mul.i64 v3, v4
  v6 = lshr.i64 v5, v2
  v7 = trunc.i32 v6
  ret v7
fn @bf
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 -65281
  v3 = iconst.i32 255
  v4 = iconst.i32 8
  v5 = and.i32 v0, v2
  v6 = and.i32 v1, v3
  v7 = shl.i32 v6, v4
  v8 = or.i32 v5, v7
  ret v8
fn @sx
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 20
  v2 = iconst.i32 24
  v3 = shl.i32 v0, v1
  v4 = ashr.i32 v3, v2
  ret v4
)";
    let drv = M"(#include <stdint.h>
_Bool or0(uint32_t, uint32_t);
uint32_t mh(uint32_t, uint32_t);
uint32_t bf(uint32_t, uint32_t);
int32_t sx(uint32_t);
int main(void) {
  static const uint32_t v[4] = {0, 1, 0x89ABCDEFu, 0xFFFFFFFFu};
  for (int i = 0; i < 4; i++)
    for (int j = 0; j < 4; j++) {
      uint32_t x = v[i], y = v[j];
      if (or0(x, y) != (x == 0 || y == 0)) return 1;
      if (mh(x, y) != (uint32_t)(((uint64_t)x * y) >> 32)) return 2;
      if (bf(x, y) != ((x & 0xffff00ffu) | ((y & 0xffu) << 8))) return 3;
    }
  for (int i = 0; i < 4; i++)
    if (sx(v[i]) != ((int32_t)(v[i] << 20) >> 24)) return 4;
  return 0;
}
)";
    let sv = M"(lir ptr 8
sym @sv fn global
fn @sv
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 3
  v3 = shl.i32 v0, v2
  v4 = lshr.i32 v3, v1
  ret v4
)";
    let svd = M"(#include <stdint.h>
uint32_t sv(uint32_t, uint32_t);
int main(void) {
  for (uint32_t n = 0; n < 32; n++)
    if (sv(0x89ABCDEFu, n) != (0x89ABCDEFu << 3) >> n) return 1;
  return 0;
}
)";
    let mut so = Vector::<u8>::new();
    assert(object_of(sv, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut so), "sv");
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    // shr edi, 4; movsx eax, dil.
    let sx: [u8; 7] = [0xC1, 0xEF, 0x04, 0x40, 0x0F, 0xBE, 0xC7];
    assert(holds(&obj, sx[0..7]) && !copies_into_rax(&obj), "or0, mh, bf, sx");
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_native(sv, svd), 0);
    }
}

// x86-64: a loop's sums that one `lea` makes (`acc + s[i] * 5 + 72`, two accumulators) take their header
// parameters' registers, so the back edge moves nothing (no register copy). It gives the C results.
@test
fn x86_lea_steps_take_their_parameters_registers() {
    let lir = M"(lir ptr 8
sym @lacc fn global
fn @lacc
  sig (ptr, i64, ptr) -> void
b0(v0: ptr, v1: i64, v2: ptr):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 72
  v6 = iconst.i64 5
  jmp b1(v3, v3, v3)
b1(v7: i64, v8: i64, v9: i64):
  v10 = icmp.ult v7, v1
  br v10, b2, b3
b2:
  v11 = ptradd v0, v7 * 8
  v12 = load.i64 v11 align 3
  v13 = mul.i64 v12, v6
  v14 = add.i64 v13, v5
  v15 = add.i64 v8, v14
  v16 = load.i64 v11+8 align 3
  v17 = add.i64 v16, v5
  v18 = add.i64 v9, v17
  v19 = add.i64 v7, v4
  jmp b1(v19, v15, v18)
b3:
  store v8, v2 align 3
  store v9, v2+8 align 3
  ret
)";
    let drv = M"(#include <stdint.h>
void lacc(const uint64_t *, int64_t, uint64_t *);
int main(void) {
  static uint64_t s[10];
  uint64_t a = 0, b = 0;
  for (int k = 0; k < 10; k++) s[k] = (uint64_t)k * 0x9E3779B97F4A7C15u + 3;
  for (int k = 0; k < 9; k++) {
    a += s[k] * 5 + 72;
    b += s[k + 1] + 72;
  }
  uint64_t r[2] = {0, 0};
  lacc(s, 9, r);
  return r[0] != a || r[1] != b;
}
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    assert(!reg_copies(&obj), "a copy");
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// A count read only where its operand is not 0 (`.nz`) takes no fix-up for 0 on x86-64: `@top`'s top bit
// index after `x == 0` is `bsr eax, edi` and the return, `@low`'s `ctz` on a select's arm for `x != 0` a
// `bsf` with no `tzcnt` preset. They give the C results.
@test
fn x86_counts_of_nonzero_operands_take_no_fix_up() {
    let lir = M"(lir ptr 8
sym @top fn global
sym @low fn global
fn @top
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 31
  v3 = icmp.eq v0, v1
  br v3, b2, b1
b1:
  v4 = clz.nz.i32 v0
  v5 = xor.i32 v4, v2
  ret v5
b2:
  ret v1
fn @low
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 99
  v3 = icmp.eq v0, v1
  v4 = ctz.nz.i32 v0
  v5 = select.i32 v3, v2, v4
  ret v5
)";
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("linux", false), x64, OMIT_FP, &mut obj), "the System V object");
    // bsr eax, edi; ret. bsf eax, edi with no F3 (tzcnt) before.
    let bsr: [u8; 4] = [0x0F, 0xBD, 0xC7, 0xC3];
    let bsf: [u8; 3] = [0x0F, 0xBC, 0xC7];
    let tz: [u8; 4] = [0xF3, 0x0F, 0xBC, 0xC7];
    assert(holds(&obj, bsr[0..4]) && holds(&obj, bsf[0..3]) && !holds(&obj, tz[0..4]), "top, low");
    let drv = M"(#include <stdint.h>
int32_t top(int32_t);
int32_t low(int32_t);
int main(void) {
  static const uint32_t v[6] = {0, 1, 2, 0x80000000u, 0x00F00000u, 0xFFFFFFFFu};
  for (int i = 0; i < 6; i++) {
    uint32_t x = v[i];
    if (top((int32_t)x) != (x == 0 ? 0 : 31 - __builtin_clz(x))) return 1;
    if (low((int32_t)x) != (x == 0 ? 99 : __builtin_ctz(x))) return 2;
  }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// A store of an operation on a load of its own address is one instruction on the memory (x86-64):
// `@inc` is `add dword ptr [rdi + 4], 5`, `@dec` `sub dword ptr [rdi + 8], esi`, `@orb` `or byte ptr [rdi],
// sil`; `@between` (a store between) and `@twice` (the load read again) load first. They give the C
// results.
@test
fn x86_stores_of_operations_on_their_loads_modify_memory() {
    let lir = M"(lir ptr 8
sym @inc fn global
sym @dec fn global
sym @orb fn global
sym @between fn global
sym @twice fn global
fn @inc
  sig (ptr) -> void
b0(v0: ptr):
  v1 = load.i32 v0+4 align 2
  v2 = iconst.i32 5
  v3 = add.i32 v1, v2
  store v3, v0+4 align 2
  ret
fn @dec
  sig (ptr, i32) -> void
b0(v0: ptr, v1: i32):
  v2 = load.i32 v0+8 align 2
  v3 = sub.i32 v2, v1
  store v3, v0+8 align 2
  ret
fn @orb
  sig (ptr, i8) -> void
b0(v0: ptr, v1: i8):
  v2 = load.i8 v0 align 0
  v3 = or.i8 v1, v2
  store v3, v0 align 0
  ret
fn @between
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.i32 v0 align 2
  v3 = iconst.i32 1
  v4 = add.i32 v2, v3
  v5 = iconst.i32 7
  store v5, v1 align 2
  store v4, v0 align 2
  ret
fn @twice
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.i32 v0 align 2
  v2 = iconst.i32 3
  v3 = add.i32 v1, v2
  store v3, v0 align 2
  ret v1
)";
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("linux", false), x64, OMIT_FP, &mut obj), "the System V object");
    // add dword ptr [rdi + 4], 5; sub dword ptr [rdi + 8], esi; or byte ptr [rdi], sil.
    let inc: [u8; 4] = [0x83, 0x47, 0x04, 0x05];
    let dec: [u8; 3] = [0x29, 0x77, 0x08];
    let orb: [u8; 3] = [0x40, 0x08, 0x37];
    assert(holds(&obj, inc[0..4]) && holds(&obj, dec[0..3]) && holds(&obj, orb[0..3]), "inc, dec, orb");
    // No add dword ptr [rdi], 1 or 3.
    let bw: [u8; 3] = [0x83, 0x07, 0x01];
    let tw: [u8; 3] = [0x83, 0x07, 0x03];
    assert(!holds(&obj, bw[0..3]) && !holds(&obj, tw[0..3]), "between, twice");
    let drv = M"(#include <stdint.h>
void inc(int32_t *);
void dec(int32_t *, int32_t);
void orb(uint8_t *, uint8_t);
void between(int32_t *, int32_t *);
int32_t twice(int32_t *);
int main(void) {
  int32_t a[3] = {1, 2, 3};
  inc(a);
  dec(a, 10);
  if (a[1] != 7 || a[2] != -7) return 1;
  uint8_t b = 0x21;
  orb(&b, 0x14);
  if (b != 0x35) return 2;
  int32_t c = 4;
  between(&c, &c);
  if (c != 5) return 3;
  int32_t d = 9;
  if (twice(&d) != 9 || d != 12) return 4;
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// A mask of the low bits of a right shift is a field (x86-64): `@byte1`'s bits 8 to 15 of rcx are
// `movzx eax, ch` (Microsoft x64); `@f12` shifts and masks, `@f40` (no 32-bit mask) shifts up and down,
// `@zero1` tests its field. They give the C results.
@test
fn x86_fields_of_right_shifts_extract() {
    let lir = M"(lir ptr 8
sym @byte1 fn global
sym @f12 fn global
sym @f40 fn global
sym @zero1 fn global
fn @byte1
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 8
  v2 = iconst.i32 255
  v3 = lshr.i32 v0, v1
  v4 = and.i32 v3, v2
  ret v4
fn @f12
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 20
  v2 = iconst.i32 4095
  v3 = lshr.i32 v0, v1
  v4 = and.i32 v3, v2
  ret v4
fn @f40
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 4
  v2 = iconst.i64 1099511627775
  v3 = lshr.i64 v0, v1
  v4 = and.i64 v3, v2
  ret v4
fn @zero1
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 8
  v2 = iconst.i32 255
  v3 = iconst.i32 0
  v4 = lshr.i32 v0, v1
  v5 = and.i32 v4, v2
  v6 = icmp.eq v5, v3
  v7 = iconst.i32 7
  v8 = select.i32 v6, v7, v0
  ret v8
)";
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("windows", false), x64, OMIT_FP, &mut obj), "the Microsoft x64 object");
    // movzx eax, ch; ret.
    let mz: [u8; 4] = [0x0F, 0xB6, 0xC5, 0xC3];
    assert(holds(&obj, mz[0..4]), "byte1");
    assert(object_of(lir, tgt::axis_index("linux", false), x64, OMIT_FP, &mut obj), "the System V object");
    let drv = M"(#include <stdint.h>
uint32_t byte1(uint32_t);
uint32_t f12(uint32_t);
uint64_t f40(uint64_t);
uint32_t zero1(uint32_t);
int main(void) {
  static const uint64_t v[5] = {0, 0x12345678u, 0xFFFFFFFFu, 0x80000100u, 0xFEDCBA9876543210u};
  for (int i = 0; i < 5; i++) {
    uint32_t x = (uint32_t)v[i];
    if (byte1(x) != (x >> 8 & 0xff)) return 1;
    if (f12(x) != (x >> 20 & 0xfff)) return 2;
    if (f40(v[i]) != (v[i] >> 4 & 0xFFFFFFFFFFu)) return 3;
    if (zero1(x) != ((x >> 8 & 0xff) == 0 ? 7 : x)) return 4;
  }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// A select whose true side is a constant takes it in the result's register, the false side moved in with the
// condition inverted (x86-64): `@sat`'s saturating sum is add, mov eax, -1, cmovae eax, edi, ret (System V),
// no copy after the `cmov`. It gives the C result.
@test
fn x86_constant_true_sides_go_into_the_result() {
    let lir = M"(lir ptr 8
sym @sat fn global
fn @sat
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 -1
  v3, v4 = addo.u.i32 v0, v1
  v5 = select.i32 v4, v2, v3
  ret v5
)";
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("linux", false), x64, OMIT_FP, &mut obj), "the System V object");
    // mov eax, 0xFFFFFFFF; cmovae eax, edi; ret.
    let sel: [u8; 9] = [0xB8, 0xFF, 0xFF, 0xFF, 0xFF, 0x0F, 0x43, 0xC7, 0xC3];
    assert(holds(&obj, sel[0..9]), "sat");
    let drv = M"(#include <stdint.h>
uint32_t sat(uint32_t, uint32_t);
int main(void) {
  static const uint32_t v[5] = {0, 1, 0x7FFFFFFF, 0xFFFFFFFE, 0xFFFFFFFF};
  for (int i = 0; i < 5; i++)
    for (int k = 0; k < 5; k++) {
      uint32_t s = v[i] + v[k];
      if (sat(v[i], v[k]) != (s < v[i] ? 0xFFFFFFFF : s)) return 1;
    }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_sse41(lir, drv), 0);
    }
}

// x86-64 looks up bytes by a vector of indices in registers with SSSE3 (`Package.vtbl`): PSHUFB (66 0F 38
// 00), indices that may be 16 or more first saturated past bit 7 (PADDUSB, 66 0F DC), those an `and`
// keeps below 16 as they are; 32 bytes with AVX2 for a table of one repeated 16-byte pattern; 8 bytes lane
// by lane, as PSHUFB would read the register's 8 bytes past the table. Each lane is the table's byte, 0
// past the table.
@test
fn x86_looks_up_bytes_in_registers() {
    let lir = M"(lir ptr 8
sym @tb fn global
fn @tb
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v16i8 v0 align 0
  v3 = load.v16i8 v0+16 align 0
  v4 = vop.swizzle_or_zero.v16i8 (v2, v3)
  store v4, v1 align 0
  v5 = wconst.v16i8 0x0f0f0f0f0f0f0f0f, 0x0f0f0f0f0f0f0f0f
  v6 = and.v16i8 v3, v5
  v7 = vop.swizzle_or_zero.v16i8 (v2, v6)
  store v7, v1+16 align 0
  v8 = wconst.v8i8 0x0807060504030201
  v9 = load.v8i8 v0+16 align 0
  v10 = wconst.v8i8 0x0f0f0f0f0f0f0f0f
  v11 = and.v8i8 v9, v10
  v12 = vop.swizzle_or_zero.v8i8 (v8, v11)
  store v12, v1+32 align 0
  ret
)";
    let drv = M"(#include <stdint.h>
void tb(const void *, void *);
int main(void) {
  uint8_t in[32], o[40];
  for (int k = 0; k < 16; k++) in[k] = (uint8_t)(k * 17 + 3);
  for (int k = 0; k < 16; k++) in[16 + k] = (uint8_t)(k * 29 + 250);
  tb(in, o);
  for (int k = 0; k < 16; k++) {
    uint8_t ix = in[16 + k];
    if (o[k] != (ix < 16 ? in[ix] : 0)) return 1 + k;
    if (o[16 + k] != in[ix & 15]) return 17 + k;
    if (k < 8 && o[32 + k] != ((ix & 15) < 8 ? (ix & 15) + 1 : 0)) return 33 + k;
  }
  return 0;
}
)";
    let wide = M"(lir ptr 8
sym @tb fn global
fn @tb
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = wconst.v32i8 0x0706050403020100, 0x0f0e0d0c0b0a0908, 0x0706050403020100, 0x0f0e0d0c0b0a0908
  v3 = load.v32i8 v0 align 0
  v4 = wconst.v32i8 0x0f0f0f0f0f0f0f0f, 0x0f0f0f0f0f0f0f0f, 0x0f0f0f0f0f0f0f0f, 0x0f0f0f0f0f0f0f0f
  v5 = and.v32i8 v3, v4
  v6 = vop.swizzle_or_zero.v32i8 (v2, v5)
  store v6, v1 align 0
  ret
)";
    let wdrv = M"(#include <stdint.h>
void tb(const void *, void *);
int main(void) {
  uint8_t in[32], o[32];
  for (int k = 0; k < 32; k++) in[k] = (uint8_t)(k * 37 + 5);
  tb(in, o);
  for (int k = 0; k < 32; k++) if (o[k] != (in[k] & 15)) return 1 + k;
  return 0;
}
)";
    let x64 = tgt::axis_index("x86_64", true);
    let linux = tgt::axis_index("linux", false);
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, linux, x64, SSE41, &mut obj), "the x86-64 object");
    let mut shuf: u32 = 0;
    let mut sat: u32 = 0;
    for k in 3..obj.len() {
        shuf += (obj[k - 3] == 0x0F && obj[k - 2] == 0x38 && obj[k - 1] == 0x00 && (obj[k] & 0xC0) == 0xC0) as u32;
        sat += (obj[k - 2] == 0x0F && obj[k - 1] == 0xDC && (obj[k] & 0xC0) == 0xC0) as u32;
    }
    // The two 16-byte lookups by PSHUFB, the 8-byte one lane by lane.
    assert(shuf == 2 && sat == 1, format("PSHUFB, PADDUSB: {} {}", shuf, sat).as_str());
    assert(object_of(wide, linux, x64, WIDE | SSE41, &mut obj), "the AVX2 object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_sse41(lir, drv), 0);
    assert_eq(run_fma(wide, wdrv), 0);
}

// x86-64 with SSE3 subtracts the even lanes and adds the odd ones of float vectors in one instruction: a
// select by a constant of the even lanes of a difference and a sum of the same operands (`lv::FOLD_ADDSUB`)
// is ADDSUBPS (F2 0F D0) or ADDSUBPD (66 0F D0), with AVX of 32 bytes too (VEX); without SSE3, the select
// of both (`pand`). Each lane as the scalar operation.
@test
fn x86_alternates_subtraction_and_addition_in_one_instruction() {
    let lir = M"(lir ptr 8
sym @as fn global
fn @as
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v4f32 v0 align 0
  v3 = load.v4f32 v0+16 align 0
  v4 = fsub.v4f32 v2, v3
  v5 = fadd.v4f32 v2, v3
  v6 = wconst.v4i32 0xffffffff, 0xffffffff
  v7 = vsel.v4f32 v6, v4, v5
  store v7, v1 align 0
  v8 = load.v2f64 v0+32 align 0
  v9 = load.v2f64 v0+48 align 0
  v10 = fsub.v2f64 v8, v9
  v11 = fadd.v2f64 v8, v9
  v12 = wconst.v2i64 0xffffffffffffffff, 0x0
  v13 = vsel.v2f64 v12, v10, v11
  store v13, v1+16 align 0
  ret
)";
    let drv = M"(#include <string.h>
void as(const void *, void *);
int main(void) {
  float f[8], o[4]; double d[4], q[2]; unsigned char in[64], out[32];
  for (int k = 0; k < 8; k++) f[k] = (float)(k * 3 - 7) * 0.375f;
  for (int k = 0; k < 4; k++) d[k] = (double)(k * 5 - 9) * 1.125;
  memcpy(in, f, 32); memcpy(in + 32, d, 32);
  as(in, out);
  memcpy(o, out, 16); memcpy(q, out + 16, 16);
  for (int k = 0; k < 4; k++) if (o[k] != (k % 2 == 0 ? f[k] - f[4 + k] : f[k] + f[4 + k])) return 1 + k;
  if (q[0] != d[0] - d[2] || q[1] != d[1] + d[3]) return 5;
  return 0;
}
)";
    let wide = M"(lir ptr 8
sym @as fn global
fn @as
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v8f32 v0 align 0
  v3 = load.v8f32 v0+32 align 0
  v4 = fsub.v8f32 v2, v3
  v5 = fadd.v8f32 v2, v3
  v6 = wconst.v8i32 0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff
  v7 = vsel.v8f32 v6, v4, v5
  store v7, v1 align 0
  ret
)";
    let wdrv = M"(#include <string.h>
void as(const void *, void *);
int main(void) {
  float f[16], o[8];
  for (int k = 0; k < 16; k++) f[k] = (float)(k * 7 - 40) * 0.25f;
  as(f, o);
  for (int k = 0; k < 8; k++) if (o[k] != (k % 2 == 0 ? f[k] - f[8 + k] : f[k] + f[8 + k])) return 1 + k;
  return 0;
}
)";
    let x64 = tgt::axis_index("x86_64", true);
    let linux = tgt::axis_index("linux", false);
    let mut obj = Vector::<u8>::new();
    for z in 0..2u32 {
        let opts = if z == 1 {
            SSE41
        } else {
            0u32
        };
        assert(object_of(lir, linux, x64, opts, &mut obj), "the x86-64 object");
        let mut ps: u32 = 0;
        let mut pd: u32 = 0;
        let mut pand: u32 = 0;
        for k in 4..obj.len() {
            // The prefix, a REX between or not, then 0F D0.
            let p = if (obj[k - 2] & 0xF0) == 0x40 {
                obj[k - 3]
            } else {
                obj[k - 2]
            };
            let op = obj[k - 1] == 0x0F && obj[k] == 0xD0;
            ps += (op && p == 0xF2) as u32;
            pd += (op && p == 0x66) as u32;
            pand += (obj[k - 1] == 0x0F && obj[k] == 0xDB) as u32;
        }
        let want = if z == 1 {
            ps == 1 && pd == 1 && pand == 0
        } else {
            ps == 0 && pd == 0 && pand == 2
        };
        assert(want, format("SSE3 {}: ADDSUBPS, ADDSUBPD, PAND: {} {} {}", z, ps, pd, pand).as_str());
    }
    assert(object_of(wide, linux, x64, WIDE | SSE41, &mut obj), "the AVX2 object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_sse41(lir, drv), 0);
    assert_eq(run_fma(wide, wdrv), 0);
}

// x86-64: the loads an `add` and its `adc` (a `sub` and its `sbb`) read alone fold into them (`add r, [m]`,
// `adc r, [m]`), also of a 16-byte aggregate parameter that Microsoft x64 passes by reference, but not of
// one Super-C's own convention passes in registers there; the load the two halves of one 64-bit product
// read is `mul`'s memory operand.
@test
fn sums_with_a_carry_and_wide_products_read_memory() {
    let lir = M"(lir ptr 8
sym @add128 fn global used
sym @addp fn global
sym @mac fn global
fn @addp
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.i64 v0 align 3
  v4 = load.i64 v1 align 3
  v5 = load.i64 v0+8 align 3
  v6 = load.i64 v1+8 align 3
  v7, v8 = subo.u.i64 v3, v4
  v9, v10 = subo.u.i64 v5, v6
  v11 = zext.i64 v8
  v12, v13 = subo.u.i64 v9, v11
  store v7, v2 align 3
  store v12, v2+8 align 3
  ret
fn @add128
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (l0, l0) -> l0
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.i64 v0 align 3
  v4 = load.i64 v0+8 align 3
  v5 = load.i64 v1 align 3
  v6 = load.i64 v1+8 align 3
  v7, v8 = addo.u.i64 v3, v5
  v9, v10 = addo.u.i64 v4, v6
  v11 = zext.i64 v8
  v12, v13 = addo.u.i64 v9, v11
  store v7, v2 align 3
  store v12, v2+8 align 3
  ret
fn @mac
  sig (ptr, i64, ptr) -> void
b0(v0: ptr, v1: i64, v2: ptr):
  v3 = load.i64 v0 align 3
  v4 = mul.i64 v3, v1
  v5 = mulhu.i64 v3, v1
  store v4, v2 align 3
  store v5, v2+8 align 3
  ret
)";
    let own = M"(lir ptr 8
sym @add128 fn global
fn @add128
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (l0, l0) -> l0
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.i64 v0 align 3
  v4 = load.i64 v0+8 align 3
  v5 = load.i64 v1 align 3
  v6 = load.i64 v1+8 align 3
  v7, v8 = addo.u.i64 v3, v5
  v9, v10 = addo.u.i64 v4, v6
  v11 = zext.i64 v8
  v12, v13 = addo.u.i64 v9, v11
  store v7, v2 align 3
  store v12, v2+8 align 3
  ret
)";
    let x64 = tgt::axis_index("x86_64", true);
    for os in ["windows", "linux", "own"] {
        let mut obj = Vector::<u8>::new();
        let (src, sys) = if os == "own" {
            (own, "windows")
        } else {
            (lir, os)
        };
        assert(object_of(src, tgt::axis_index(sys, false), x64, 0, &mut obj), os);
        // REX.W, then `adc r64, r/m64` (13), `add r64, r/m64` (03), `sbb r64, r/m64` (1B), `sub r64, r/m64`
        // (2B) or `mul r/m64` (F7 /4), a memory operand. System V passes `add128`'s operands in registers.
        let mut adc = false;
        let mut add = false;
        let mut sbb = false;
        let mut sub = false;
        let mut mul = false;
        for k in 0..obj.len() - 2 {
            let m = obj[k + 2];
            if (obj[k] & 0xF8) == 0x48 && m < 0xC0 {
                adc = adc || obj[k + 1] == 0x13;
                add = add || obj[k + 1] == 0x03;
                sbb = sbb || obj[k + 1] == 0x1B;
                sub = sub || obj[k + 1] == 0x2B;
                mul = mul || obj[k + 1] == 0xF7 && (m & 0x38) == 0x20;
            }
        }
        assert(
            (sbb && sub && mul) == (os != "own") && (adc && add) == (os == "windows") && !(adc || add) == (os != "windows"),
            os,
        );
    }
    let drv = "#include <stdint.h>\ntypedef struct { uint64_t lo, hi; } U;\nU add128(U, U);\nvoid mac(const uint64_t *, uint64_t, uint64_t *);\nvoid addp(const uint64_t *, const uint64_t *, uint64_t *);\nint main(void) {\n  U a = { ~0ull, 1 }, b = { 2, 3 };\n  U r = add128(a, b);\n  if (r.lo != 1 || r.hi != 5) return 1;\n  uint64_t p[2] = { 1, 7 }, q[2] = { 2, 3 }, d[2];\n  addp(p, q, d);\n  if (d[0] != ~0ull || d[1] != 3) return 3;\n  uint64_t x = 0xFFFFFFFFFFFFFFFFull, o[2];\n  mac(&x, 3, o);\n  if (o[0] != 0xFFFFFFFFFFFFFFFDull || o[1] != 2) return 2;\n  return 0;\n}\n";
    if cli::has_cc() && tgt::host_isa() == x64 {
        assert_eq(run_native(lir, drv), 0);
    }
}

// Narrow results that blocks join (`cls`'s through a switch, from constants and a sum, `pick`'s through a
// branch), which the C driver reads at their width; a loop reads and writes bytes at offsets of one indexed
// address (x86-64 folds it into each access) and counts matches.
@test
fn narrow_joins_and_indexed_accesses_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @cls fn global
sym @pick fn global
sym @cnt fn global
fn @cls
  sig (i8) -> i8
b0(v0: i8):
  v1 = iconst.i8 200
  v2 = iconst.i8 7
  v3 = iconst.i8 -1
  v4 = add.i8 v0, v1
  switch v0 [1 -> b1(v1), 2 -> b1(v2), 3 -> b1(v3), 4 -> b1(v1)] else b1(v4)
b1(v5: i8):
  ret v5
fn @pick
  sig (i32) -> i16
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = icmp.eq v0, v1
  v3 = iconst.i16 40000
  v4 = iconst.i16 -2
  br v2, b1(v3), b1(v4)
b1(v5: i16):
  ret v5
fn @cnt
  sig (ptr, i64, i8) -> i64
b0(v0: ptr, v1: i64, v2: i8):
  v3 = iconst.i64 0
  v4 = iconst.i64 2
  v5 = icmp.eq v1, v3
  br v5, b2(v3), b1(v3, v3)
b1(v6: i64, v7: i64):
  v8 = ptradd v0, v6 * 1
  v9 = load.i8 v8 align 0
  v10 = load.i8 v8+1 align 0
  v11 = icmp.eq v9, v2
  v12 = zext.i64 v11
  v13 = icmp.eq v10, v2
  v14 = zext.i64 v13
  v15 = add.i64 v7, v12
  v16 = add.i64 v15, v14
  store v10, v8 align 0
  v17 = add.i64 v6, v4
  v18 = icmp.ult v17, v1
  br v18, b1(v17, v16), b2(v16)
b2(v19: i64):
  ret v19
)";
    let drv = "#include <stdint.h>\nunsigned char cls(unsigned char);\nunsigned short pick(int);\nint64_t cnt(unsigned char *, int64_t, unsigned char);\nint main(void) {\n  if (cls(1) != 200 || cls(2) != 7 || cls(3) != 255 || cls(4) != 200 || cls(0) != 200 || cls(9) != 209 || cls(100) != 44) return 1;\n  if (pick(0) != 40000 || pick(5) != 65534) return 2;\n  unsigned char s[10] = {3, 9, 9, 3, 9, 1, 3, 3, 0, 9};\n  if (cnt(s, 10, 3) != 4 || cnt(s, 0, 3) != 0) return 3;\n  for (int k = 0; k < 10; k += 2) if (s[k] != s[k + 1]) return 4;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// A load or store whose address is a `ptradd` with an index and no other use reads the index in its
// own address (`Live::fold`): every access width, scaled by its size or by 1, and a vector.
@test
fn indexed_accesses_fold_their_address() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @ld8 fn global
sym @ld16 fn global
sym @ld32 fn global
sym @ld64 fn global
sym @ldf fn global
sym @ldb fn global
sym @st32 fn global
sym @cpv fn global
fn @ld8
  sig (ptr, i64) -> i8
b0(v0: ptr, v1: i64):
  v2 = ptradd v0, v1 * 1
  v3 = load.i8 v2 align 0
  ret v3
fn @ld16
  sig (ptr, i64) -> i16
b0(v0: ptr, v1: i64):
  v2 = ptradd v0, v1 * 2
  v3 = load.i16 v2 align 1
  ret v3
fn @ld32
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = ptradd v0, v1 * 4
  v3 = load.i32 v2 align 2
  ret v3
fn @ld64
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = ptradd v0, v1 * 8
  v3 = iconst.i64 1
  v4 = add.i64 v1, v3
  v5 = load.i64 v2 align 3
  v6 = add.i64 v5, v4
  ret v6
fn @ldf
  sig (ptr, i64) -> f64
b0(v0: ptr, v1: i64):
  v2 = ptradd v0, v1 * 8
  v3 = load.f64 v2 align 3
  ret v3
fn @ldb
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = ptradd v0, v1 * 1
  v3 = load.i64 v2 align 0
  ret v3
fn @st32
  sig (ptr, i64, i32) -> void
b0(v0: ptr, v1: i64, v2: i32):
  v3 = ptradd v0, v1 * 4
  store v2, v3 align 2
  ret
fn @cpv
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = ptradd v1, v2 * 16
  v4 = load.v4i32 v3 align 2
  v5 = ptradd v0, v2 * 16
  store v4, v5 align 2
  ret
)";
    let drv = M"(#include <stdint.h>
#include <string.h>
int8_t ld8(const void *, int64_t);
int16_t ld16(const void *, int64_t);
int32_t ld32(const void *, int64_t);
int64_t ld64(const void *, int64_t);
double ldf(const void *, int64_t);
int64_t ldb(const void *, int64_t);
void st32(void *, int64_t, int32_t);
void cpv(void *, const void *, int64_t);
int main(void) {
  int8_t b[4] = {1, 2, 3, 4};
  int16_t h[4] = {10, 20, 30, 40};
  int32_t w[4] = {100, -200, 300, 400};
  int64_t q[4] = {1000, -2000, 3000, 4000};
  double d[4] = {0.5, 1.5, 2.5, 3.5};
  unsigned char raw[16] = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15};
  int32_t v[8] = {1, 2, 3, 4, 5, 6, 7, 8}, o[8] = {0};
  if (ld8(b, 1) != 2) return 1;
  if (ld16(h, 2) != 30) return 2;
  if (ld32(w, 1) != -200) return 3;
  if (ld64(q, 3) != 4004) return 4;
  if (ldf(d, 2) != 2.5) return 5;
  int64_t x;
  memcpy(&x, raw + 3, 8);
  if (ldb(raw, 3) != x) return 6;
  st32(w, 3, -7);
  if (w[3] != -7 || w[2] != 300) return 7;
  cpv(o, v, 1);
  if (o[4] != 5 || o[7] != 8 || o[0] != 0) return 8;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// Only a single-use right operand can become an SSE memory operand. A write between the load and
// arithmetic must keep the old value; a left operand must keep subtraction and division order.
@test
fn scalar_float_loads_fold_into_the_right_operand() {
    let ops: []str = ["fadd", "fsub", "fmul", "fdiv"];
    let types: []str = ["f32", "f64"];
    let ctypes: []str = ["float", "double"];
    let results: []str = ["10", "6", "16", "4"];
    let mut lir = String::from_str("lir ptr 8\n");
    let mut drv = String::new();
    let mut main = String::from_str("int main(void) {\n");
    for t in 0..types.len() {
        for op in 0..ops.len() {
            lir.format_into(
                "sym @f{}{} fn global\nfn @f{}{}\n  sig (ptr, {}) -> {}\nb0(v0: ptr, v1: {}):\n  v2 = load.{} v0 align 0\n  v3 = {}.{} v1, v2\n  ret v3\n",
                t,
                op,
                t,
                op,
                types[t],
                types[t],
                types[t],
                types[t],
                ops[op],
                types[t],
            );
            drv.format_into("{} f{}{}({} *, {});\n", ctypes[t], t, op, ctypes[t], ctypes[t]);
            main.format_into(
                "  {{ {} x = 2; if (f{}{}(&x, 8) != {}) return {}; }}\n",
                ctypes[t],
                t,
                op,
                results[op],
                1 + t * 4 + op,
            );
        }
    }
    lir.push_str(
        M"(sym @left fn global
sym @write fn global
fn @left
  sig (ptr, f64) -> f64
b0(v0: ptr, v1: f64):
  v2 = load.f64 v0 align 0
  v3 = fsub.f64 v2, v1
  ret v3
fn @write
  sig (ptr, f64) -> f64
b0(v0: ptr, v1: f64):
  v2 = load.f64 v0 align 0
  store v1, v0 align 0
  v3 = fdiv.f64 v1, v2
  ret v3
)",
    );
    drv.push_str("double left(double *, double);\ndouble write(double *, double);\n");
    main.push_str("  double x = 2; if (left(&x, 8) != -6 || write(&x, 8) != 4 || x != 8) return 9;\n  return 0;\n}\n");
    drv.push_str(&main);
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(&lir, tgt::axis_index("windows", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "x64 object",
    );
    let section = coff_section(&obj, ".text");
    let start = section as u32;
    let end = start + (section >> 32) as u32;
    let mut folded: u32 = 0;
    for i in start..end.saturating_sub(4) {
        if obj[i as usize] != 0xF2 && obj[i as usize] != 0xF3 {
            continue;
        }
        let mut j = i + 1;
        if obj[j as usize] >= 0x40 && obj[j as usize] <= 0x4F {
            j += 1;
        }
        let op = obj[(j + 1) as usize];
        if obj[j as usize] == 0x0F && (op == 0x58 || op == 0x59 || op == 0x5C || op == 0x5E) && (obj[(j + 2) as usize] & 0xC0) != 0xC0 {
            folded += 1;
        }
    }
    assert_eq(folded, 8);
    if cli::has_cc() {
        assert_eq(run_native(&lir, &drv), 0);
    }
}

// x86-64 with SSE4.1: a product of 32-bit lanes by a constant reads it from the constant data (`pmulld x,
// [rip + k]`); a load of a call's 64-byte result, which comes back in memory, is the memory operand of the
// `add` that reads it; a slot copied to the stack as a by-value argument is read at its offset from rsp
// (no `lea r11`).
@test
fn x86_64_products_results_and_arguments_read_memory() {
    let lir = M"(lir ptr 8
sym @pm fn global
sym @mk fn global
sym @use fn global
sym @chain fn global
fn @pm
  sig (ptr, i32) -> void
b0(v0: ptr, v1: i32):
  v2 = splat.v4i32 v1
  v3 = wconst.v4i32 0x200000001, 0x400000003
  v4 = mul.v4i32 v2, v3
  store v4, v0 align 2
  ret
fn @mk
  layout l0 size 64 align 3 [0 i64, 8 i64, 16 i64, 24 i64, 32 i64, 40 i64, 48 i64, 56 i64]
  sig (i64) -> l0
b0(v0: i64, v1: ptr):
  store v0, v1 align 3
  store v0, v1+56 align 3
  ret
fn @use
  layout l0 size 64 align 3 [0 i64, 8 i64, 16 i64, 24 i64, 32 i64, 40 i64, 48 i64, 56 i64]
  sig (l0) -> l0
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 64
  memcpy v1, v0, v2
  ret
fn @chain
  layout l0 size 64 align 3 [0 i64, 8 i64, 16 i64, 24 i64, 32 i64, 40 i64, 48 i64, 56 i64]
  sig (i64) -> i64
  slot s0 size 64 align 3
  slot s1 size 64 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  call @mk(v0, v1) : (i64) -> l0
  call @use(v1, v2) : (l0) -> l0
  v3 = load.i64 v2 align 3
  v4 = load.i64 v2+56 align 3
  v5 = add.i64 v3, v4
  ret v5
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), SSE41, &mut obj),
        "the object",
    );
    let (at, n) = elf_text(&obj);
    let t = obj[at..at + n];
    let mut pmulld_rip = false;
    let mut add_mem = false;
    let mut lea_r11 = false;
    for k in 0..t.len() - 4 {
        // 66 [REX] 0F 38 40 with ModRM mod 00, r/m 101: `pmulld` of a RIP-relative operand.
        let o = if (t[k + 1] & 0xF0) == 0x40 {
            k + 2
        } else {
            k + 1
        };
        if o + 3 < t.len() && t[k] == 0x66 && t[o] == 0x0F && t[o + 1] == 0x38 && t[o + 2] == 0x40 {
            pmulld_rip = pmulld_rip || (t[o + 3] & 0xC7) == 0x05;
        }
        // REX.W 03 /r with an rsp-based operand (ModRM r/m 100, SIB 24): `add r64, [rsp + d]`.
        add_mem = add_mem || (t[k] & 0xF8) == 0x48 && t[k + 1] == 0x03 && (t[k + 2] & 0xC7) != 0x04 && (t[k + 2] & 0x07) == 0x04 && (t[k + 2] & 0xC0) != 0xC0 && t[k + 3] == 0x24;
        // 4C 8D /r with reg r11 (ModRM reg 011): `lea r11, [m]`.
        lea_r11 = lea_r11 || t[k] == 0x4C && t[k + 1] == 0x8D && (t[k + 2] & 0x38) == 0x18;
    }
    assert(pmulld_rip && add_mem && !lea_r11, "pmulld of a constant, add of the result's memory, no lea r11");
}

// On x86-64 a result that lives on takes the register of an operand that ends at its instruction when
// the instruction may be written over that operand (`lv::Live.two`), and the emitter writes it there
// (`def_over` names the operand). A binary search keeps its two bounds in one register each around the
// loop: the selects are written over the side that is the old bound (the true side with the condition
// inverted), so the back edge copies nothing; the one copy is the length before the loop. `@find` gives
// the C result.
@test
fn an_x86_64_binary_search_keeps_its_bounds_in_place() {
    let lir = M"(lir ptr 8
sym @find fn global
fn @find
  sig (ptr, i64, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = icmp.eq v1, v3
  br v5, b2(v3), b1(v3, v1)
b1(v6: i64, v7: i64):
  v8 = sub.i64 v7, v6
  v9 = lshr.i64 v8, v4
  v10 = add.i64 v6, v9
  v11 = ptradd v0, v10 * 8
  v12 = load.i64 v11 align 3
  v13 = icmp.ult v12, v2
  v14 = add.i64 v10, v4
  v15 = select.i64 v13, v14, v6
  v16 = select.i64 v13, v7, v10
  v17 = icmp.ult v15, v16
  br v17, b1(v15, v16), b2(v15)
b2(v18: i64):
  ret v18
)";
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("windows", false), x64, OMIT_FP, &mut obj), "the Windows object");
    assert(object_of(lir, tgt::axis_index("linux", false), x64, OMIT_FP, &mut obj), "the Linux object");
    assert_eq(x64_copies(&obj), 1);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int64_t find(const uint64_t *, int64_t, uint64_t);
int main(void) {
  static const uint64_t w[7] = {1, 3, 5, 7, 9, 11, 13};
  for (int64_t k = 0; k <= 14; k++) {
    int64_t want = 0;
    while (want < 7 && w[want] < (uint64_t)k) want++;
    if (find(w, 7, (uint64_t)k) != want) return (int)k + 1;
  }
  if (find(w, 0, 5) != 0) return 20;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// The `movaps xmm, xmm` instructions in x86-64 object `obj` (0F 28 /r with two registers).
const fn x64_vcopies(obj: &Vector<u8>) u32 {
    let mut n: u32 = 0;
    let mut at: usize = 0;
    while at + 3 <= obj.len() {
        n += (obj[at] == 0x0F && obj[at + 1] == 0x28 && obj[at + 2] >= 0xC0) as u32;
        at += 1;
    }
    return n;
}

// On x86-64 the emitters write a result over the operand that holds the plan's register: a sum over its
// second operand (`@addb`: `swaps`), an indexed pointer sum over its index (`@lea`: one `lea` reads both
// operands before it writes, `def_read`), a vector select over its false side, the accumulator of a
// maximum (`@vmax`). One register copy is left (the product into the result register; `@vmax`'s
// `* 16` index uses `lea` directly) and four vector copies (the selects' temporaries). They give the C results.
@test
fn x86_64_emitters_write_over_the_operand_in_the_plans_register() {
    let lir = M"(lir ptr 8
sym @addb fn global
sym @lea fn global
sym @vmax fn global
fn @addb
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i64 v0 align 3
  v2 = load.i64 v0+8 align 3
  jmp b1
b1:
  v3 = add.i64 v1, v2
  jmp b2
b2:
  v4 = mul.i64 v3, v1
  ret v4
fn @lea
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.ptr v0 align 3
  v2 = load.i64 v0+8 align 3
  jmp b1
b1:
  v3 = ptradd v1, v2 * 8
  jmp b2
b2:
  store v3, v0 align 3
  v4 = load.i64 v1 align 3
  ret v4
fn @vmax
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = wconst.v4i32 0x0, 0x0
  v3 = ptradd v0, v1 * 16
  jmp b1(v2, v0)
b1(v4: v4i32, v5: ptr):
  v6 = load.v4i32 v5 align 2
  v7 = vcmp.sgt.v4i32 v6, v4
  v8 = vsel.v4i32 v7, v6, v4
  v9 = ptradd v5+16
  v10 = icmp.ult v9, v3
  br v10, b1(v8, v9), b2
b2:
  v11 = vop.reduce_max.s.i32 (v8)
  ret v11
)";
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("windows", false), x64, OMIT_FP, &mut obj), "the Windows object");
    assert(object_of(lir, tgt::axis_index("linux", false), x64, OMIT_FP, &mut obj), "the Linux object");
    assert(x64_copies(&obj) <= 1, "at most one GP copy");
    assert(x64_vcopies(&obj) <= 5, "at most five vector copies");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int64_t addb(const int64_t *);
int64_t lea(void **);
int32_t vmax(const int32_t *, int64_t);
int main(void) {
  static const int64_t a[2] = {3, 4};
  if (addb(a) != 21) return 1;
  static const int64_t w[3] = {7, 9, 11};
  void *q[2] = {(void *)w, (void *)(uintptr_t)2};
  if (lea(q) != 7 || q[0] != (void *)(w + 2)) return 2;
  static const int32_t v[12] = {1, 2, 3, 4, 9, 0, 70, 1, 5, 6, 2, 3};
  if (vmax(v, 3) != 70) return 3;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// The alignment of the `.text` section of ELF object `o`.
const fn elf_text_align(o: &Vector<u8>) usize {
    let shoff = le_at(o, 0x28, 8) as usize;
    let shsize = le_at(o, 0x3A, 2) as usize;
    let strs = le_at(o, shoff + le_at(o, 0x3E, 2) as usize * shsize + 0x18, 8) as usize;
    for k in 0..le_at(o, 0x3C, 2) as usize {
        let sh = shoff + k * shsize;
        let name = strs + le_at(o, sh, 4) as usize;
        if o[name] == b'.' && o[name + 1] == b't' && o[name + 2] == b'e' && o[name + 3] == b'x' && o[name + 4] == b't' && o[name + 5] == 0 {
            return le_at(o, sh + 0x30, 8) as usize;
        }
    }
    return 0;
}

// The text of `n` functions `f0`, `f1`, ...: function k multiplies `first + k` times, then runs a loop
// that calls `leaf` (`call`) or only adds.
fn loops_text(n: u32, first: u32, call: bool) String {
    let mut text = String::from("lir ptr 8\nsym @leaf fn global ext\n");
    for k in 0..n {
        text.format_into("sym @f{} fn global\n", k);
    }
    for k in 0..n {
        let m = first + k;
        text.format_into("fn @f{}\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n", k);
        for q in 0..m {
            // The product so far: v0, then the value before.
            text.format_into("  v{} = mul.i64 v{}, v1\n", 2 + q, (1 + q) * (q != 0) as u32);
        }
        let a = (1 + m) * (m != 0) as u32;
        let z = 2 + m;
        text.format_into("  v{} = iconst.i64 0\n  v{} = icmp.eq v1, v{}\n", z, z + 1, z);
        text.format_into("  br v{}, b2(v{}), b1(v{}, v{})\n", z + 1, a, a, z);
        text.format_into("b1(v{}: i64, v{}: i64):\n", z + 2, z + 3);
        // The loop's value: `leaf`'s result, or a product mixed with its high bits (3 more instructions).
        let d = if call {
            text.format_into("  v{} = call.i64 @leaf(v{}) : (i64) -> i64\n", z + 4, z + 2);
            0u32
        } else {
            text.format_into("  v{} = mul.i64 v{}, v1\n", z + 4, z + 2);
            text.format_into("  v{} = iconst.i64 7\n", z + 5);
            text.format_into("  v{} = lshr.i64 v{}, v{}\n", z + 6, z + 4, z + 5);
            text.format_into("  v{} = xor.i64 v{}, v{}\n", z + 7, z + 6, z + 4);
            3u32
        };
        let y = z + d;
        text.format_into("  v{} = add.i64 v{}, v{}\n", y + 5, y + 4, z + 3);
        text.format_into("  v{} = iconst.i64 1\n", y + 6);
        text.format_into("  v{} = add.i64 v{}, v{}\n", y + 7, z + 3, y + 6);
        text.format_into("  v{} = icmp.ult v{}, v1\n", y + 8, y + 7);
        text.format_into("  br v{}, b1(v{}, v{}), b2(v{})\n", y + 8, y + 5, y + 7, y + 5);
        text.format_into("b2(v{}: i64):\n  ret v{}\n", y + 9, y + 9);
    }
    return text;
}

// An x86-64 function of an ELF object takes the alignment (16, 32 or 64 bytes) and the fill bytes before
// it that keep each of its loops of at most 64 bytes that hold a call inside one 64-byte line, and itself
// when it has at most 64 bytes (`Package.fit_lines`): a boundary between two lines there costs up to a
// third of that code's time. Six functions with one such loop each, after 0 to 5 multiplications: every
// loop begins at a 16-byte boundary and ends in its line, and at least one function is not where 16 bytes
// of alignment alone put it. A loop without a call asks nothing: functions of more than 64 bytes with one
// keep 16 bytes.
@test
fn x86_64_loops_with_a_call_that_fit_a_line_stay_inside_one() {
    let text = loops_text(6, 0, true);
    let mut o = Vector::<u8>::new();
    assert(
        object_of(&text, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), LINES, &mut o),
        "the x86-64 object",
    );
    let (t, _) = elf_text(&o);
    let fs_ = elf_funcs(&o);
    assert_eq(fs_.len(), 6);
    let mut moved: u32 = 0;
    for k in 0..6usize {
        let (at, size) = fs_[k];
        assert_eq(at % 16, 0);
        moved += (at % 64 != 0) as u32;
        // The loop's branch: the one short conditional jump back to a 16-byte boundary.
        let mut loops: u32 = 0;
        for j in at..at + size - 1 {
            let d = o[t + j + 1] as usize;
            if (o[t + j] & 0xF0) != 0x70 || d < 0x80 || j + 2 + d < 256 + at || (j + 2 + d - 256) % 16 != 0 {
                continue;
            }
            let head = j + 2 + d - 256;
            loops += 1;
            assert(j + 2 - head > 16 && j + 2 - head <= 64, "the loop fits a line and not 16 bytes");
            assert(head % 64 + (j + 2 - head) <= 64, "the loop is inside one line");
        }
        assert_eq(loops, 1);
    }
    assert(moved != 0, "a function starts off a line's first byte");
    let plain = loops_text(8, 16, false);
    let mut p = Vector::<u8>::new();
    assert(
        object_of(&plain, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), LINES, &mut p),
        "the x86-64 object of the loops without a call",
    );
    let ps = elf_funcs(&p);
    assert_eq(ps.len(), 8);
    let (pt, _) = elf_text(&p);
    let mut cut: u32 = 0;
    for k in 0..8usize {
        let (at, size) = ps[k];
        assert(size > 64, "a function of more than a line");
        // Its loop's branch, as above: a loop of more than 16 bytes may hold a boundary.
        for j in at..at + size - 1 {
            let d = p[pt + j + 1] as usize;
            if (p[pt + j] & 0xF0) == 0x70 && d >= 0x80 && j + 2 + d >= 256 + at && (j + 2 + d - 256) % 16 == 0 {
                let head = j + 2 + d - 256;
                assert(j + 2 - head > 16 && j + 2 - head <= 64, "the loop fits a line and not 16 bytes");
                cut += (head % 64 + (j + 2 - head) > 64) as u32;
            }
        }
    }
    assert_eq(elf_text_align(&p), 16);
    assert(cut != 0, "a loop without a call holds a line boundary");
}

// x86-64-v3's scalar instructions at run time (`Package.copy_flags`): a body whose count of set bits
// (POPCNT), leading or trailing zeros (LZCNT, TZCNT), lowest set bit cleared (BLSR) or fused product
// (VFMADD) they change gets a copy `<name>.l1` and a `<name>.base`, picked by the level byte; a body they
// do not change (a sum, a variable shift BMI2 alone would change) none, nor a large one they change only
// outside its loop. Both give the same results.
@test
fn x86_scalar_copies_take_the_v3_level() {
    let lir = M"(lir ptr 8
sym @pc fn global
sym @lz fn global
sym @clr fn global
sym @fm fn global
sym @sh fn global
fn @pc
  sig (i64) -> i64
b0(v0: i64):
  v1 = popcnt.i64 v0
  ret v1
fn @lz
  sig (i64) -> i64
b0(v0: i64):
  v1 = clz.i64 v0
  ret v1
fn @clr
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = sub.i64 v0, v1
  v3 = and.i64 v0, v2
  ret v3
fn @fm
  sig (f64, f64, f64) -> f64
b0(v0: f64, v1: f64, v2: f64):
  v3 = fma.f64 v0, v1, v2
  ret v3
fn @sh
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = shl.i64 v0, v1
  ret v2
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), V3_RT, &mut obj),
        "the object",
    );
    for nm in ["pc.l1", "pc.base", "lz.l1", "lz.base", "clr.l1", "clr.base", "fm.l1", "fm.base"] {
        assert(holds_name(&obj, nm), nm);
    }
    assert(!holds_name(&obj, "sh.l1") && !holds_name(&obj, "sh.base"), "no copy of a shift");
    // A body of more than `place::COPY_SMALL` instructions: a count outside its loop pays no copy of the
    // whole; two in its loop (one count per 64 of its instructions) do.
    let mut big = String::from_str("lir ptr 8\nsym @flat fn global\nsym @hot fn global\nsym @nest fn global\n");
    for nm in ["flat", "hot"] {
        big.format_into("fn @{}\n  sig (i64) -> i64\nb0(v0: i64):\n  v1 = iconst.i64 0\n  jmp b1(v0, v1)\n", nm);
        big.push_str("b1(v2: i64, v3: i64):\n");
        let mut v: u32 = 4;
        if nm == "hot" {
            big.push_str("  v4 = popcnt.i64 v2\n  v5 = popcnt.i64 v4\n");
            v = 6;
        } else {
            big.push_str("  v4 = add.i64 v2, v2\n  v5 = add.i64 v4, v2\n");
            v = 6;
        }
        // Seventy sums, then the loop's step and test.
        for _ in 0..70 {
            big.format_into("  v{} = add.i64 v{}, v2\n", v, v - 1);
            v += 1;
        }
        big.format_into("  v{} = iconst.i64 1\n  v{} = add.i64 v3, v{}\n  v{} = iconst.i64 9\n", v, v + 1, v, v + 2);
        big.format_into(
            "  v{} = icmp.ult v{}, v{}\n  br v{}, b1(v{}, v{}), b2(v{})\n",
            v + 3,
            v + 1,
            v + 2,
            v + 3,
            v - 1,
            v + 1,
            v - 1,
        );
        if nm == "flat" {
            big.format_into("b2(v{}: i64):\n  v{} = popcnt.i64 v{}\n  ret v{}\n", v + 4, v + 5, v + 4, v + 5);
        } else {
            big.format_into("b2(v{}: i64):\n  ret v{}\n", v + 4, v + 4);
        }
    }
    // A loop of 120 sums around a loop of one count: the inner loop alone pays (the outer one, with it,
    // saves less than one instruction in `place::COPY_GAIN`).
    big.push_str("fn @nest\n  sig (i64) -> i64\nb0(v0: i64):\n  v1 = iconst.i64 0\n  jmp b1(v0, v1)\n");
    big.push_str("b1(v2: i64, v3: i64):\n  v4 = add.i64 v2, v2\n");
    let mut v: u32 = 5;
    for _ in 0..120 {
        big.format_into("  v{} = add.i64 v{}, v2\n", v, v - 1);
        v += 1;
    }
    big.format_into("  v{} = iconst.i64 0\n  jmp b2(v{}, v{})\n", v, v - 1, v);
    big.format_into("b2(v{}: i64, v{}: i64):\n  v{} = popcnt.i64 v{}\n", v + 1, v + 2, v + 3, v + 1);
    big.format_into("  v{} = iconst.i64 1\n  v{} = add.i64 v{}, v{}\n", v + 4, v + 5, v + 2, v + 4);
    big.format_into("  v{} = add.i64 v{}, v{}\n  v{} = iconst.i64 9\n", v + 6, v + 1, v + 3, v + 7);
    big.format_into("  v{} = icmp.ult v{}, v{}\n  br v{}, b2(v{}, v{}), b3\n", v + 8, v + 5, v + 7, v + 8, v + 6, v + 5);
    big.format_into("b3:\n  v{} = add.i64 v3, v{}\n  v{} = icmp.ult v{}, v{}\n", v + 9, v + 4, v + 10, v + 9, v + 7);
    big.format_into("  br v{}, b1(v{}, v{}), b4\nb4:\n  ret v{}\n", v + 10, v - 1, v + 9, v - 1);
    let mut bo = Vector::<u8>::new();
    assert(
        object_of(&big, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), V3_RT, &mut bo),
        big.as_str(),
    );
    assert(!holds_name(&bo, "flat.l1"), "no copy for a count outside the loop");
    assert(holds_name(&bo, "hot.l1"), "a copy for a count in the loop");
    assert(holds_name(&bo, "nest.l1"), "a copy for a count in the inner loop");
    let mut none = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut none), "the object");
    assert(!holds_name(&none, "pc.l1"), "no copy without the level");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
unsigned char __sc_simd_lv;
int64_t pc(int64_t);
int64_t lz(int64_t);
int64_t clr(int64_t);
double fm(double, double, double);
int64_t sh(int64_t, int64_t);
int main(void) {
  for (int lv = 0; lv < 2; lv++) {
    __sc_simd_lv = (unsigned char)lv;
    if (pc(0x1234567890ABCDEF) != 32 || pc(0) != 0) return 1 + 10 * lv;
    if (lz(1) != 63 || lz(-1) != 0) return 2 + 10 * lv;
    if (clr(12) != 8 || clr(0) != 0) return 3 + 10 * lv;
    if (fm(0.1, 10.0, -1.0) != 5.551115123125783e-17 || sh(3, 4) != 48) return 4 + 10 * lv;
  }
  return 0;
}
)";
    assert_eq(run_v3(lir, drv), 0);
}

// In a body compiled for AVX, every SSE operation is VEX-encoded (`x64::Code.vex`): a legacy one in a body
// that holds a 32-byte vector would wait on the dirty upper halves (Intel's SSE-AVX transition). Here the
// scalar product and sum, the integer compare (`vpcmpeqd`, no EVEX form of its shape) and the 16-byte moves
// of `mix`, and `flat`'s `mulsd`, which holds no 32-byte vector.
@test
fn bodies_compiled_for_avx_encode_sse_as_vex() {
    let lir = M"(lir ptr 8
sym @mix fn global
sym @flat fn global
fn @mix
  sig (ptr, f64, f64) -> f64
b0(v0: ptr, v1: f64, v2: f64):
  v3 = load.v8f32 v0 align 0
  v4 = fadd.v8f32 v3, v3
  store v4, v0 align 0
  v5 = load.v4i32 v0+32 align 0
  v6 = load.v4i32 v0+48 align 0
  v7 = vcmp.eq.v4i32 v5, v6
  store v7, v0+32 align 0
  v8 = fmul.f64 v1, v2
  v9 = fadd.f64 v8, v1
  ret v9
fn @flat
  sig (f64, f64) -> f64
b0(v0: f64, v1: f64):
  v2 = fmul.f64 v0, v1
  ret v2
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), WIDE, &mut obj),
        "the object",
    );
    // vmulsd (C5 xB 59), vaddsd (C5 xB 58), vpcmpeqd (C5 x9 76); no legacy mulsd (F2 0F 59).
    let legacy_mulsd: [u8; 3] = [0xF2, 0x0F, 0x59];
    assert(!holds(&obj, legacy_mulsd[0..3]), "no legacy mulsd");
    // A 2-byte VEX prefix (C5, then R vvvv L pp) or a 3-byte one of map 0F (C4, then RXB m-mmmm, W vvvv L pp),
    // 128 bits: the two vmulsd and vaddsd (F2: pp 3), vpcmpeqd (66: pp 1).
    let mut vex: u32 = 0;
    for i in 0..obj.len() - 3 {
        let (pp, op) = if obj[i] == 0xC5 {
            (obj[i + 1] & 7, obj[i + 2])
        } else if obj[i] == 0xC4 && (obj[i + 1] & 0x1F) == 1 {
            (obj[i + 2] & 7, obj[i + 3])
        } else {
            (0xFFu8, 0u8)
        };
        vex += (pp == 3 && (op == 0x58 || op == 0x59) || pp == 1 && op == 0x76) as u32;
    }
    assert(vex >= 4, "vmulsd twice, vaddsd and vpcmpeqd");
    if !cli::has_cc() || tgt::host_isa() != tgt::axis_index("x86_64", true) {
        return; // the driver runs on x86-64
    }
    let drv = M"(#include <string.h>
double mix(void *, double, double);
double flat(double, double);
int main(void) {
  float f[8]; int w[8];
  unsigned char buf[64];
  for (int i = 0; i < 8; i++) f[i] = (float)i + 0.5f;
  for (int i = 0; i < 4; i++) { w[i] = i; w[4 + i] = i == 2 ? 2 : 7; }
  memcpy(buf, f, 32); memcpy(buf + 32, w, 32);
  if (mix(buf, 3.0, 4.0) != 15.0) return 1;
  memcpy(f, buf, 32); memcpy(w, buf + 32, 16);
  for (int i = 0; i < 8; i++) if (f[i] != 2.0f * ((float)i + 0.5f)) return 2;
  for (int i = 0; i < 4; i++) if (w[i] != (i == 2 ? -1 : 0)) return 3;
  return flat(2.0, 3.0) == 6.0 ? 0 : 4;
}
)";
    assert_eq(run_native_with(lir, drv, WIDE), 0);
}

// A template that names its general registers only as addresses (`vmaskmovps (%rdi), ..`) reads each
// pointer where it is (`intrin::gp_addresses`, `grename`) and writes no general register: in a loop the
// pointers, the count and the index stay in scratch registers, with no callee-saved register pushed and no
// frame (before: each call wrote the caller-saved registers).
@test
fn address_templates_read_their_pointers_where_they_are() {
    let lir = M"(lir ptr 8
sym @_mm_maskload_ps fn global
sym @_mm_maskstore_ps fn global
sym @twice fn global
fn @twice
  sig (ptr, ptr, ptr, i64) -> void
  cpu 32 917504 9 1028 0 319 1
b0(v0: ptr, v1: ptr, v2: ptr, v3: i64):
  v4 = iconst.i64 0
  v5 = iconst.i64 4
  v6 = load.v2i64 v2 align 0
  jmp b1(v4)
b1(v7: i64):
  v8 = ptradd v0, v7 * 4
  v9 = call.v4f32 @_mm_maskload_ps(v8, v6) : (ptr, v2i64) -> v4f32
  v10 = fadd.v4f32 v9, v9
  v11 = ptradd v1, v7 * 4
  call @_mm_maskstore_ps(v11, v6, v10) : (ptr, v2i64, v4f32) -> void
  v12 = add.i64 v7, v5
  v13 = icmp.ult v12, v3
  br v13, b1(v12), b2
b2:
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    // `push %r12`; `sub $n, %rsp`.
    let push: [u8; 2] = [0x41, 0x54];
    let frame: [u8; 3] = [0x48, 0x83, 0xEC];
    assert(!holds(&obj, push[0..2]), "no callee-saved register");
    assert(!holds(&obj, frame[0..3]), "no frame");
    if !cli::has_cc() || tgt::host_isa() != tgt::axis_index("x86_64", true) || !detect::has(cpu::Feature::Avx) {
        return; // the driver runs `twice` on x86-64 with AVX
    }
    let drv = M"(void twice(const float *, float *, const int *, long);
int main(void) {
  float a[16], o[16];
  int m[4] = {-1, 0, -1, 0};
  for (int k = 0; k < 16; k++) { a[k] = (float)(k * 3 - 7); o[k] = 99.0f; }
  twice(a, o, m, 16);
  for (int k = 0; k < 16; k++) if (o[k] != (k % 2 == 0 ? 2.0f * a[k] : 99.0f)) return k + 1;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// A widening sum over a zero constant is its bytes' sums alone, and a zero constant that such sums alone
// read takes no register and no code: `@sums`'s x86-64 code has three `psadbw` (66 0F F6) and one `paddq`
// (66 0F D4, the sum over an accumulator). The body gives the C sums.
@test
fn a_widening_sum_over_zero_adds_no_accumulator() {
    let lir = M"(lir ptr 8
sym @sums fn global
fn @sums
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v16i8 v0 align 0
  v3 = wconst.v2i64 0x0, 0x0
  v4 = vsumw.v2i64 v3, v2
  v5 = load.v16i8 v0+16 align 0
  v6 = vsumw.v2i64 v4, v5
  store v6, v1 align 0
  v7 = vsumw.v2i64 v3, v5
  store v7, v1+16 align 0
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    let mut sads: u32 = 0;
    let mut adds: u32 = 0;
    for x in 0..obj.len() - 4 {
        // After the 66 prefix, a REX prefix when a register is xmm8 or above.
        let at = x + 1 + ((obj[x + 1] & 0xF0) == 0x40) as usize;
        sads += (obj[x] == 0x66 && obj[at] == 0x0F && obj[at + 1] == 0xF6) as u32;
        adds += (obj[x] == 0x66 && obj[at] == 0x0F && obj[at + 1] == 0xD4) as u32;
    }
    assert_eq(sads, 3);
    assert_eq(adds, 1);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
void sums(const uint8_t *, uint64_t *);
int main(void) {
  uint8_t a[32];
  uint64_t o[4], w[4] = {0, 0, 0, 0};
  for (int k = 0; k < 32; k++) {
    a[k] = (uint8_t)(k * 37 + 200);
    w[k / 8] += a[k];
  }
  sums(a, o);
  if (o[0] != w[0] + w[2] || o[1] != w[1] + w[3]) return 1;
  if (o[2] != w[2] || o[3] != w[3]) return 2;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// x86-64 with AVX2: a vector load folds into the comparison that alone reads it though an instruction
// between them holds the load's index in a field that names no value (the second load's offset 0, the
// first load being instruction 0): `@lt`'s one `vcmpps` reads its second operand in memory. It gives the
// C results, lane by lane.
@test
fn x64_a_vector_load_folds_past_an_offset_equal_to_its_index() {
    let lir = M"(lir ptr 8
sym @lt fn global
fn @lt
  sig (ptr, ptr, ptr) -> void
  cpu 32 917504 9 1028 0 319 1
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v8f32 v0 align 0
  v4 = load.v8f32 v1 align 0
  v5 = vcmp.olt.v8i32 v4, v3
  store v5, v2 align 0
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    let mut in_mem: u32 = 0;
    for x in 0..obj.len() - 4 {
        // `vcmpps` (0F C2) under either VEX form, its operand in memory (a ModRM byte below C0).
        in_mem += (obj[x] == 0xC5 && obj[x + 2] == 0xC2 && obj[x + 3] < 0xC0) as u32;
        in_mem += (obj[x] == 0xC4 && (obj[x + 1] & 0x1F) == 1 && obj[x + 3] == 0xC2 && obj[x + 4] < 0xC0) as u32;
    }
    assert_eq(in_mem, 1);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
void lt(const float *, const float *, int32_t *);
int main(void) {
  float a[8], b[8];
  int32_t o[8];
  for (int k = 0; k < 8; k++) {
    a[k] = (float)(k * 3 % 5);
    b[k] = (float)(k % 4);
  }
  lt(a, b, o);
  for (int k = 0; k < 8; k++)
    if (o[k] != (b[k] < a[k] ? -1 : 0)) return 1 + k;
  return 0;
}
)";
    assert_eq(run_x64_feature(lir, drv, "avx2", 0), 0);
}

// Inline overlapping memcpy of sizes with 3 or 4 <16-byte tail chunks (e.g. 14 = 8+4+2, 31 = 16+8+4+2+1)
// allocates up to 2 + popcount(n & 15) <= 6 GP registers at once on x86-64 (`need_class`).
@test
fn x64_overlap_memcpy_multi_tail_chunks_need() {
    let lir = M"(lir ptr 8
sym @ov31 fn global
sym @ov14 fn global
fn @ov31
  sig (ptr, ptr, i64, i64, i64, i64) -> i64
b0(v0: ptr, v1: ptr, v2: i64, v3: i64, v4: i64, v5: i64):
  v6 = iconst.i64 31
  memcpy.overlap v0, v1, v6
  v7 = add.i64 v2, v3
  v8 = add.i64 v4, v5
  v9 = add.i64 v7, v8
  ret v9
fn @ov14
  sig (ptr, ptr, i64, i64, i64, i64) -> i64
b0(v0: ptr, v1: ptr, v2: i64, v3: i64, v4: i64, v5: i64):
  v6 = iconst.i64 14
  memcpy.overlap v0, v1, v6
  v7 = add.i64 v2, v3
  v8 = add.i64 v4, v5
  v9 = add.i64 v7, v8
  ret v9
)";
    let mut lx = Vector::<u8>::new();
    let mut wx = Vector::<u8>::new();
    let mut a64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut lx), "linux x64");
    assert(object_of(lir, tgt::axis_index("windows", false), tgt::axis_index("x86_64", true), 0, &mut wx), "win x64");
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a64), "linux a64");
    let drv = M"(#include <stdint.h>
#include <string.h>
int64_t ov31(void *, const void *, int64_t, int64_t, int64_t, int64_t);
int64_t ov14(void *, const void *, int64_t, int64_t, int64_t, int64_t);
int main(void) {
  uint8_t a[48], b[48];
  for (int i = 0; i < 48; i++) a[i] = b[i] = (uint8_t)(i * 7 + 3);
  if (ov31(a + 5, a, 1, 2, 3, 4) != 10) return 1;
  memmove(b + 5, b, 31);
  if (memcmp(a, b, 48) != 0) return 2;
  if (ov31(a, a + 5, 5, 6, 7, 8) != 26) return 3;
  memmove(b, b + 5, 31);
  if (memcmp(a, b, 48) != 0) return 4;
  if (ov14(a + 3, a, 10, 20, 30, 40) != 100) return 5;
  memmove(b + 3, b, 14);
  if (memcmp(a, b, 48) != 0) return 6;
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// x86-64 constant-multiply lea/shift chains, constant O_MULO lowering, 256 B inline memset/memcpy,
// and per-object outlined SSE2 leaf stubs (`__sc_out.mset0`/`mset`/`mcpy`/`mmov`) emit cleanly on
// both Linux ELF and Windows COFF and match exact runtime semantics on the host.
@test
fn x64_mul_const_mulo_and_mem_stubs_emit_and_run() {
    let lir = M"(lir ptr 8
sym @mul_chains fn global noinline
sym @mulo_const fn global noinline
sym @narrow_const_logic fn global noinline
sym @mem_set0_256 fn global noinline
sym @mem_cpy_256 fn global noinline
sym @mem_set0 fn global noinline
sym @mem_set fn global noinline
sym @mem_cpy fn global noinline
sym @mem_mov fn global noinline
fn @mul_chains
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 56
  v2 = mul.i64 v0, v1
  v3 = iconst.i64 120
  v4 = mul.i64 v0, v3
  v5 = iconst.i64 136
  v6 = mul.i64 v0, v5
  v7 = add.i64 v2, v4
  v8 = add.i64 v7, v6
  ret v8
fn @mulo_const
  sig (i64, i64, ptr) -> i32
b0(v0: i64, v1: i64, v2: ptr):
  v3 = iconst.i64 24
  v4, v5 = mulo.u.i64 v0, v3
  store v4, v2+0 align 3
  v6 = iconst.i64 8
  v7, v8 = mulo.u.i64 v1, v6
  store v7, v2+8 align 3
  v9 = iconst.i64 2
  v10, v11 = mulo.u.i64 v0, v9
  store v10, v2+16 align 3
  v12 = iconst.i64 7
  v13, v14 = mulo.s.i64 v1, v12
  store v13, v2+24 align 3
  v15 = zext.i32 v5
  v16 = zext.i32 v8
  v17 = iconst.i32 1
  v18 = shl.i32 v16, v17
  v19 = or.i32 v15, v18
  v20 = zext.i32 v11
  v21 = iconst.i32 2
  v22 = shl.i32 v20, v21
  v23 = or.i32 v19, v22
  v24 = zext.i32 v14
  v25 = iconst.i32 3
  v26 = shl.i32 v24, v25
  v27 = or.i32 v23, v26
  ret v27
fn @narrow_const_logic
  sig (ptr, i32) -> i64
b0(v0: ptr, v1: i32):
  v2 = load.i8 v0+0 align 0
  v3 = iconst.i8 128
  v4 = or.i8 v2, v3
  v5 = zext.i64 v4
  v6 = xor.i8 v2, v3
  v7 = zext.i64 v6
  v8 = trunc.i8 v1
  v9 = iconst.i8 254
  v10 = and.i8 v8, v9
  v11 = zext.i64 v10
  v12 = add.i64 v5, v7
  v13 = add.i64 v12, v11
  ret v13
fn @mem_set0_256
  sig (ptr) -> void
b0(v0: ptr):
  v1 = iconst.i8 0
  v2 = iconst.i64 256
  memset v0, v1, v2
  ret
fn @mem_cpy_256
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 256
  memcpy v0, v1, v2
  ret
fn @mem_set0
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = iconst.i8 0
  memset v0, v2, v1
  ret
fn @mem_set
  sig (ptr, i8, i64) -> void
b0(v0: ptr, v1: i8, v2: i64):
  memset v0, v1, v2
  ret
fn @mem_cpy
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  memcpy v0, v1, v2
  ret
fn @mem_mov
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  memcpy.overlap v0, v1, v2
  ret
)";
    for os in ["linux", "windows"] {
        let mut obj = Vector::<u8>::new();
        assert(object_of(lir, tgt::axis_index(os, false), tgt::axis_index("x86_64", true), 0, &mut obj), "x64 obj");
        let bs = obj.as_slice();
        for stub in ["__sc_out.mset0", "__sc_out.mset", "__sc_out.mcpy", "__sc_out.mmov"] {
            let mut found = false;
            if bs.len() >= stub.len() {
                for i in 0..bs.len() - stub.len() + 1 {
                    let mut eq = true;
                    for j in 0..stub.len() {
                        if bs[i + j] != stub.byte_at(j) {
                            eq = false;
                            break;
                        }
                    }
                    if eq {
                        found = true;
                        break;
                    }
                }
            }
            assert(found, "missing outlined mem stub symbol");
        }
    }
    if !cli::has_cc() {
        return;
    }
    let drv = M"(#include <stdint.h>
#include <string.h>
int64_t mul_chains(int64_t);
int32_t mulo_const(uint64_t, uint64_t, uint64_t *);
uint64_t narrow_const_logic(const unsigned char *, int32_t);
void mem_set0_256(unsigned char *);
void mem_cpy_256(unsigned char *, const unsigned char *);
void mem_set0(unsigned char *, uint64_t);
void mem_set(unsigned char *, unsigned char, uint64_t);
void mem_cpy(unsigned char *, const unsigned char *, uint64_t);
void mem_mov(unsigned char *, const unsigned char *, uint64_t);
int main(void) {
  if (mul_chains(13) != 13LL * (56 + 120 + 136)) return 1;
  unsigned char b0 = 0x05;
  if (narrow_const_logic(&b0, 0x123456AB) != (uint64_t)(0x85 + 0x85 + 0xAA)) return 9;
  uint64_t out[4] = {0};
  int32_t f0 = mulo_const(10, 20, out);
  if (f0 != 0 || out[0] != 240 || out[1] != 160 || out[2] != 20 || out[3] != 140) return 2;
  int32_t f1 = mulo_const(0x0aaaaaaaaaaaaaabULL, 0x2000000000000000ULL, out);
  if (f1 != (1 | 2 | 8)) return 3;
  int32_t f2 = mulo_const(0x8000000000000000ULL, 1, out);
  if (f2 != (1 | 4)) return 4;
  unsigned char dst[600], src[600], ov[600];
  for (int i = 0; i < 600; i++) { src[i] = (unsigned char)(i * 31 + 7); dst[i] = 0xAA; }
  memset(dst, 0xAA, sizeof(dst));
  mem_set0_256(dst);
  for (int j = 0; j < 256; j++) if (dst[j] != 0) return 5;
  if (dst[256] != 0xAA) return 6;
  mem_cpy_256(dst, src);
  for (int j = 0; j < 256; j++) if (dst[j] != src[j]) return 7;
  if (dst[256] != 0xAA) return 8;
  uint64_t lens[] = {0, 1, 7, 15, 16, 31, 32, 48, 64, 65, 128, 256, 300, 512, 550};
  for (int k = 0; k < 15; k++) {
    uint64_t n = lens[k];
    memset(dst, 0xAA, sizeof(dst));
    mem_set0(dst, n);
    for (uint64_t j = 0; j < n; j++) if (dst[j] != 0) return 10 + k;
    if (dst[n] != 0xAA) return 30 + k;
    memset(dst, 0xAA, sizeof(dst));
    mem_set(dst, 0x55, n);
    for (uint64_t j = 0; j < n; j++) if (dst[j] != 0x55) return 50 + k;
    if (dst[n] != 0xAA) return 70 + k;
    memset(dst, 0xAA, sizeof(dst));
    mem_cpy(dst, src, n);
    for (uint64_t j = 0; j < n; j++) if (dst[j] != src[j]) return 90 + k;
    if (dst[n] != 0xAA) return 110 + k;
    // Overlapping forward move (dst > src) and backward move (dst < src).
    memcpy(ov, src, sizeof(ov));
    mem_mov(ov + 7, ov, n);
    for (uint64_t j = 0; j < n; j++) if (ov[7 + j] != src[j]) return 130 + k;
    memcpy(ov, src, sizeof(ov));
    mem_mov(ov, ov + 7, n);
    for (uint64_t j = 0; j < n; j++) if (ov[j] != src[7 + j]) return 150 + k;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

@test
fn x64_spilled_cmp_and_test_fold_mem_imm() {
    // Live values exceeding x86-64's callee-saved registers spill across `@bar`; comparing a spilled
    // value against an immediate and testing a bitmask must fold directly into `cmp [rsp+..], imm`
    // (`0x83 /7`) and `test [rsp+..], imm` (`0xF6 /0`) without a reload move.
    let lir = M"(lir ptr 8
sym @bar fn global ext
sym @spilled_cmp fn global
fn @spilled_cmp
  sig (i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64, v6: i64, v7: i64, v8: i64, v9: i64):
  v10 = call.i64 @bar(v0) : (i64) -> i64
  v11 = iconst.i64 7
  v12 = icmp.eq v8, v11
  v13 = iconst.i64 4
  v14 = and.i64 v9, v13
  v15 = iconst.i64 0
  v16 = icmp.ne v14, v15
  v17 = add.i64 v10, v0
  v18 = add.i64 v17, v1
  v19 = add.i64 v18, v2
  v20 = add.i64 v19, v3
  v21 = add.i64 v20, v4
  v22 = add.i64 v21, v5
  v23 = add.i64 v22, v6
  v24 = add.i64 v23, v7
  v25 = xor.i64 v24, v0
  v26 = xor.i64 v25, v1
  v27 = xor.i64 v26, v2
  v28 = xor.i64 v27, v3
  v29 = xor.i64 v28, v4
  v30 = xor.i64 v29, v5
  v31 = zext.i64 v12
  v32 = zext.i64 v16
  v33 = add.i64 v30, v31
  v34 = add.i64 v33, v32
  ret v34
)";
    let mut o_l = Vector::<u8>::new();
    let mut o_w = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), TAIL | OMIT_FP, &mut o_l),
        "linux x64 spilled cmp/test",
    );
    assert(
        object_of(lir, tgt::axis_index("windows", false), tgt::axis_index("x86_64", true), TAIL | OMIT_FP, &mut o_w),
        "win64 x64 spilled cmp/test",
    );
    let (to, ts) = elf_text(&o_l);
    let tx = o_l[to..to + ts];
    let mut has_cmp_mi = false;
    let mut has_test_mi = false;
    for k in 0..tx.len() {
        // `48 83 7C 24 disp8 07` (`cmp qword ptr [rsp+disp8], 7`) or `48 83 BC 24 disp32 07`
        if k + 4 < tx.len() && tx[k] == 0x48u8 && tx[k + 1] == 0x83u8 && (tx[k + 2] & 0x38) == 0x38 && tx[k + 3] == 0x24u8 {
            has_cmp_mi = true;
        }
        // `F6 44 24 disp8 04` (`test byte ptr [rsp+disp8], 4`) or `F6 84 24 disp32 04`
        if k + 3 < tx.len() && tx[k] == 0xF6u8 && (tx[k + 1] & 0x38) == 0x00 && tx[k + 2] == 0x24u8 {
            has_test_mi = true;
        }
    }
    assert(has_cmp_mi, "emits folded cmp [rsp+..], imm8 on spilled value");
    assert(has_test_mi, "emits folded test byte [rsp+..], imm8 on spilled value");
    assert(coff_section(&o_w, ".text") >> 32 > 0, "win64 spilled cmp/test text emitted");
}

// x86-64: an `il::dispatch_of` chain supports both `C_UGE` (`0F 83` jae) and exact `C_EQ` (`0F 84` je)
// in one zero-frame jump stub and executes accurately across levels 0..=3.
@test
fn x64_dispatch_stub_supports_exact_eq() {
    let lir = M"(lir ptr 8
sym @__sc_simd_lv data global
sym @pick fn global
sym @pick_eq1 fn local
sym @pick_ge2 fn local
data @__sc_simd_lv size 1 align 0
fn @pick_eq1
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = mul.i64 v0, v1
  ret v2
fn @pick_ge2
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = sub.i64 v0, v1
  ret v2
fn @pick
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = symaddr @__sc_simd_lv
  v3 = aload.i8 v2 relaxed
  v4 = iconst.i8 2
  v5 = icmp.uge v3, v4
  br v5, b3, b1
b1:
  v6 = iconst.i8 1
  v7 = icmp.eq v3, v6
  br v7, b4, b2
b2:
  v8 = add.i64 v0, v1
  ret v8
b3:
  v9 = call.i64 @pick_ge2(v0, v1) : (i64, i64) -> i64
  ret v9
b4:
  v10 = call.i64 @pick_eq1(v0, v1) : (i64, i64) -> i64
  ret v10
)";
    let jae: [u8; 3] = [0x02, 0x0F, 0x83];
    let je: [u8; 3] = [0x01, 0x0F, 0x84];
    let x64 = tgt::axis_index("x86_64", true);
    let oss: [str; 2] = ["linux", "windows"];
    for k in 0..2usize {
        let mut obj = Vector::<u8>::new();
        assert(object_of(lir, tgt::axis_index(unsafe oss[k], false), x64, 0, &mut obj), unsafe oss[k]);
        assert(holds(&obj, jae[0..3]) && holds(&obj, je[0..3]), unsafe oss[k]);
    }
    let drv = M"(#include <stdint.h>
extern unsigned char __sc_simd_lv;
int64_t pick(int64_t, int64_t);
int main(void) {
  __sc_simd_lv = 0;
  if (pick(7, 3) != 10) return 1;
  __sc_simd_lv = 1;
  if (pick(7, 3) != 21) return 2;
  __sc_simd_lv = 2;
  if (pick(7, 3) != 4) return 3;
  __sc_simd_lv = 3;
  if (pick(7, 3) != 4) return 4;
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

@test
fn x64_avx512_narrow_runtime_masked_load_scalarizes() {
    let lir = M"(lir ptr 8
sym @load_tail fn global
fn @load_tail
  sig (ptr, i8) -> i64
  cpu 64 917504 9 1028 0 319 1
b0(v0: ptr, v1: i8):
  v2 = iconst.i8 0
  v3 = splat.v8i8 v2
  v4 = vop.load_masked_ptr.v8i8 (v0, v1, v3)
  v5 = bitcast.i64 v4
  ret v5
)";
    let x64 = tgt::axis_index("x86_64", true);
    let oss: [str; 2] = ["linux", "windows"];
    for k in 0..2usize {
        let mut obj = Vector::<u8>::new();
        assert(object_of(lir, tgt::axis_index(unsafe oss[k], false), x64, 0, &mut obj), unsafe oss[k]);
    }
}
