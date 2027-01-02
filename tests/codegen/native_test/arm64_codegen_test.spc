// Native backend tests for AArch64 instruction selection and addressing.
import tests::codegen::native_test::helpers as *;
import lir::ir as *;
import target::table as tgt;
import target::a64 as a64;
import tests::cli_harness as cli;

// A pointer stepped by a power of two past 16 (64, 4096, of a negative index too) is one `add` of the
// index shifted (no product of the scale), and runs of eight 8-byte stores of 0 past the
// reach of a pair of x registers (504) are a zeroed q register stored by `stp q`: at 512 from the
// pointer, at 1024 from x17 set to that address.
@test
fn wide_scales_and_far_zero_runs_take_shifts_and_q_pairs() {
    let lir = M"(lir ptr 8
sym @at64 fn global
sym @at4k fn global
sym @far fn global
fn @at64
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = ptradd v0, v1 * 64
  v3 = load.i64 v2+8 align 3
  ret v3
fn @at4k
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = ptradd v0, v1 * 4096
  v3 = load.i64 v2+16 align 3
  ret v3
fn @far
  sig (ptr) -> void
b0(v0: ptr):
  v1 = iconst.i64 0
  store v1, v0+512 align 0
  store v1, v0+520 align 0
  store v1, v0+528 align 0
  store v1, v0+536 align 0
  store v1, v0+544 align 0
  store v1, v0+552 align 0
  store v1, v0+560 align 0
  store v1, v0+568 align 0
  store v1, v0+1024 align 0
  store v1, v0+1032 align 0
  store v1, v0+1040 align 0
  store v1, v0+1048 align 0
  store v1, v0+1056 align 0
  store v1, v0+1064 align 0
  store v1, v0+1072 align 0
  store v1, v0+1080 align 0
  ret
)";
    let mut o = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut o), "the object");
    // MADD; ADD (shifted register) LSL #6 and LSL #12; MOVI v31.2d, #0; STP q (signed offset); ADD x17, xn, #1024.
    assert_eq(elf_text_count(&o, 0xFFE08000, 0x9B000000), 0);
    assert_eq(elf_text_count(&o, 0xFFE0FC00, 0x8B001800), 1);
    assert_eq(elf_text_count(&o, 0xFFE0FC00, 0x8B003000), 1);
    assert_eq(elf_text_count(&o, 0xFFFFFFFF, 0x6F00E41F), 1);
    assert_eq(elf_text_count(&o, 0xFFC00000, 0xAD000000), 4);
    assert_eq(elf_text_count(&o, 0xFFFFFC1F, 0x91100011), 1);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int64_t at64(const int64_t *, int64_t);
int64_t at4k(const int64_t *, int64_t);
void far(uint64_t *);
static int64_t big[4096];
int main(void) {
  for (int i = 0; i < 4096; i++) big[i] = i * 3 + 1;
  if (at64(big, 5) != big[41]) return 1;
  if (at4k(big, 3) != big[1538]) return 2;
  if (at4k(big + 2048, -1) != big[1538]) return 3;
  uint64_t z[160];
  for (int i = 0; i < 160; i++) z[i] = 5;
  far(z);
  for (int i = 0; i < 160; i++) {
    int zero = (i >= 64 && i < 72) || (i >= 128 && i < 136);
    if (z[i] != (zero ? 0u : 5u)) return 4;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// Apple's arm64 convention has the caller extend an argument of 8 or 16 bits to 32 (zero, or sign for a
// signed one): `@sat8`'s and `@diff8`'s extensions of their parameters are their registers there (no
// `uxtb`, `sxtb`), and elsewhere (Linux) they extend. They give the C results.
@test
fn apple_arm64_narrow_parameters_arrive_extended() {
    let lir = M"(lir ptr 8
sym @sat8 fn global
sym @diff8 fn global
fn @sat8
  sig (i8, i8) -> i32
b0(v0: i8, v1: i8):
  v2 = zext.i32 v0
  v3 = zext.i32 v1
  v4 = add.i32 v2, v3
  v5 = iconst.i32 255
  v6 = icmp.ult v4, v5
  v7 = select.i32 v6, v4, v5
  ret v7
fn @diff8
  sig (i8.s, i8.s) -> i32
b0(v0: i8, v1: i8):
  v2 = sext.i32 v0
  v3 = sext.i32 v1
  v4 = sub.i32 v2, v3
  ret v4
)";
    let a64 = tgt::axis_index("aarch64", true);
    let mut mac = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("macos", false), a64, 0, &mut mac), "the macOS object");
    let mut lin = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), a64, 0, &mut lin), "the Linux object");
    // UXTB and SXTB: UBFM and SBFM of bits 0 to 7 (53001C00, 13001C00 under the register fields).
    let mut ext_mac: u32 = 0;
    let mut ext_lin: u32 = 0;
    for q in 0..2usize {
        let o = if q == 0 {
            &mac
        } else {
            &lin
        };
        let mut x: usize = 0;
        while x + 4 <= o.len() {
            let w = o[x] as u32 | o[x + 1] as u32 << 8 | o[x + 2] as u32 << 16 | o[x + 3] as u32 << 24;
            let e = (w & 0xFFFFFC00) == 0x53001C00 || (w & 0xFFFFFC00) == 0x13001C00;
            if e && q == 0 {
                ext_mac += 1;
            }
            if e && q == 1 {
                ext_lin += 1;
            }
            x += 4;
        }
    }
    assert(ext_mac == 0 && ext_lin >= 4, "sat8, diff8");
    let drv = M"(#include <stdint.h>
int32_t sat8(uint8_t, uint8_t);
int32_t diff8(int8_t, int8_t);
int main(void) {
  static const int v[5] = {0, 1, 127, 128, 255};
  for (int i = 0; i < 5; i++)
    for (int k = 0; k < 5; k++) {
      int s = v[i] + v[k];
      if (sat8((uint8_t)v[i], (uint8_t)v[k]) != (s < 255 ? s : 255)) return 1;
      if (diff8((int8_t)v[i], (int8_t)v[k]) != (int8_t)v[i] - (int8_t)v[k]) return 2;
    }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// A comparison of the registers the block's last instruction subtracted sets the flags there (arm64's
// `subs`): `@satsub` compares nothing (`@absd` of `arm64_selects_of_opposite_differences_negate_one` the
// same). It gives the C results.
@test
fn arm64_comparisons_read_a_subtraction_s_flags() {
    let lir = M"(lir ptr 8
sym @satsub fn global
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
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the arm64 object",
    );
    // subs w2, w0, w1; csel w0, wzr, w2, lo (6B010002 1A8233E0).
    let ss: [u8; 8] = [0x02, 0x00, 0x01, 0x6B, 0xE0, 0x33, 0x82, 0x1A];
    assert(holds(&obj, ss[0..8]), "satsub");
    let drv = M"(#include <stdint.h>
uint32_t satsub(uint32_t, uint32_t);
int main(void) {
  static const uint32_t v[5] = {0, 1, 7, 0x80000000u, 0xFFFFFFFFu};
  for (int i = 0; i < 5; i++)
    for (int k = 0; k < 5; k++) {
      uint32_t a = v[i], b = v[k];
      if (satsub(a, b) != (a < b ? 0 : a - b)) return 1;
    }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// A mask of the low bits of a right shift within the width is `ubfx` (arm64): `@byte1`'s
// `(x >> 8) & 0xff` is `ubfx w0, w0, #8, #8`; `@top`'s `(x >> 28) & 0xff`, past the width, ands the
// shifted register. They give the C results.
@test
fn arm64_masked_right_shifts_extract_fields() {
    let lir = M"(lir ptr 8
sym @byte1 fn global
sym @top fn global
fn @byte1
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 8
  v2 = iconst.i32 255
  v3 = lshr.i32 v0, v1
  v4 = and.i32 v3, v2
  ret v4
fn @top
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 28
  v2 = iconst.i32 255
  v3 = lshr.i32 v0, v1
  v4 = and.i32 v3, v2
  ret v4
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the arm64 object",
    );
    // ubfx w0, w0, #8, #8 (53083C00).
    let f: [u8; 4] = [0x00, 0x3C, 0x08, 0x53];
    assert(holds(&obj, f[0..4]), "byte1");
    let drv = M"(#include <stdint.h>
uint32_t byte1(uint32_t);
uint32_t top(uint32_t);
int main(void) {
  static const uint32_t v[4] = {0, 0x12345678u, 0xFFFFFFFFu, 0x80000100u};
  for (int i = 0; i < 4; i++) {
    if (byte1(v[i]) != (v[i] >> 8 & 0xff)) return 1;
    if (top(v[i]) != (v[i] >> 28 & 0xff)) return 2;
  }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// A shift by a masked field of the value (`x >> ((x >> 50) & 63)`): the field is one `ubfx`, which the
// shift reads; the mask does not fold into the shift past it (the shift took `x` itself as its count).
// arm64; it gives the C results.
@test
fn a_shift_by_an_extracted_field_reads_the_field() {
    let lir = M"(lir ptr 8
sym @f fn global
fn @f
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 50
  v2 = iconst.i64 63
  v3 = lshr.i64 v0, v1
  v4 = and.i64 v3, v2
  v5 = lshr.i64 v0, v4
  ret v5
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the arm64 object",
    );
    // lsr x0, x0, x0 (9AC02400): the count would be x itself.
    let bad: [u8; 4] = [0x00, 0x24, 0xC0, 0x9A];
    assert(!holds(&obj, bad[0..4]), "f");
    let drv = M"(#include <stdint.h>
uint64_t f(uint64_t);
int main(void) {
  static const uint64_t v[4] = {4025353432212273003u, 0, 0xFFFFFFFFFFFFFFFFu, 0x8000000000000001u};
  for (int i = 0; i < 4; i++) {
    if (f(v[i]) != v[i] >> (v[i] >> 50 & 63)) return 1 + i;
  }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// A value whose truncation the block returns next is made in the return's register (`@lz`'s count:
// `clz x0, x0`), and 0 - x reads the zero register (`@lowbit`: `neg`, no 0 made). arm64; they give the C
// results.
@test
fn returned_truncations_and_negations_take_no_extra_register() {
    let lir = M"(lir ptr 8
sym @lz fn global
sym @lowbit fn global
fn @lz
  sig (i64) -> i32
b0(v0: i64):
  v1 = clz.i64 v0
  v2 = trunc.i32 v1
  ret v2
fn @lowbit
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = sub.i64 v1, v0
  v3 = and.i64 v0, v2
  ret v3
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the arm64 object",
    );
    // clz x0, x0 (DAC01000); neg x1, x0 (CB0003E1), little-endian words.
    let lz: [u8; 4] = [0x00, 0x10, 0xC0, 0xDA];
    let ng: [u8; 4] = [0xE1, 0x03, 0x00, 0xCB];
    assert(holds(&obj, lz[0..4]) && holds(&obj, ng[0..4]), "lz, lowbit");
    let drv = M"(#include <stdint.h>
int32_t lz(uint64_t);
uint64_t lowbit(uint64_t);
int main(void) {
  static const uint64_t v[5] = {1, 2, 0x80, 0x8000000000000000u, 0x00F0F00000000000u};
  for (int i = 0; i < 5; i++) {
    if (lz(v[i]) != __builtin_clzll(v[i])) return 1;
    if (lowbit(v[i]) != (v[i] & -v[i])) return 2;
  }
  if (lz(0) != 64) return 3;
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// arm64: `max(y, 0)` is `bic rd, y, y, asr #31`, no comparison: `@mz`'s `x < 0 ? 0 : x`, and `@cp`'s
// clamp to 0..255, whose upper bound's select has `x`'s sign. `@ncp`'s inner select takes 7 where
// `x > -5`, which a negative `x` may be: a comparison. They give the C results.
@test
fn arm64_maxima_with_zero_clear_the_sign_bits() {
    let lir = M"(lir ptr 8
sym @mz fn global
sym @cp fn global
sym @ncp fn global
fn @mz
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = icmp.slt v0, v1
  v3 = select.i32 v2, v1, v0
  ret v3
fn @cp
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 255
  v3 = icmp.sgt v0, v2
  v4 = select.i32 v3, v2, v0
  v5 = icmp.slt v0, v1
  v6 = select.i32 v5, v1, v4
  ret v6
fn @ncp
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 -5
  v3 = iconst.i32 7
  v4 = icmp.sgt v0, v2
  v5 = select.i32 v4, v3, v0
  v6 = icmp.slt v0, v1
  v7 = select.i32 v6, v1, v5
  ret v7
)";
    let drv = M"(#include <stdint.h>
int32_t mz(int32_t);
int32_t cp(int32_t);
int32_t ncp(int32_t);
int main(void) {
  static const int32_t v[7] = {-2147483647 - 1, -9, -3, 0, 5, 300, 2147483647};
  for (int i = 0; i < 7; i++) {
    int32_t x = v[i];
    if (mz(x) != (x < 0 ? 0 : x)) return 1;
    if (cp(x) != (x < 0 ? 0 : x > 255 ? 255 : x)) return 2;
    if (ncp(x) != (x < 0 ? 0 : x > -5 ? 7 : x)) return 3;
  }
  return 0;
}
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("macos", false), tgt::axis_index("aarch64", true), 0, &mut obj), "the object");
    // bic w0, w0, w0, asr #31.
    let bic: [u8; 4] = [0x00, 0x7C, 0xA0, 0x0A];
    assert(holds(&obj, bic[0..4]), "mz");
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// arm64: values the return takes in result registers keep off those registers until then (`@qm`'s third
// field goes straight into w1, no `mov x1`); a block that a `cbz` alone enters starts with that register
// 0 (`@zr` returns 0 with no `mov w0, #0`). They give the C results.
@test
fn arm64_result_parts_and_cbz_zeros_need_no_moves() {
    let lir = M"(lir ptr 8
sym @qm fn global
sym @zr fn global
fn @qm
  layout l0 size 12 align 2 [0 i32, 4 i32, 8 i32]
  sig (i32) -> l0
b0(v0: i32, v1: ptr):
  v2 = iconst.i64 32
  v3 = iconst.i32 1
  v4 = iconst.i32 2
  v5 = add.i32 v0, v3
  v6 = add.i32 v0, v4
  v7 = zext.i64 v5
  v8 = shl.i64 v7, v2
  v9 = zext.i64 v0
  v10 = or.i64 v8, v9
  store v10, v1 align 2
  store v6, v1+8 align 2
  ret
fn @zr
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = icmp.eq v0, v1
  br v2, b1, b2
b1:
  ret v1
b2:
  v3 = iconst.i32 5
  v4 = mul.i32 v0, v3
  ret v4
)";
    let drv = M"(#include <stdint.h>
struct q { uint32_t a, b, c; };
struct q qm(uint32_t);
int32_t zr(int32_t);
int main(void) {
  struct q r = qm(41);
  return r.a != 41 || r.b != 42 || r.c != 43 || zr(0) != 0 || zr(3) != 15;
}
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("macos", false), tgt::axis_index("aarch64", true), 0, &mut obj), "the object");
    let mut w: usize = 0;
    // Each word: no `mov x1, xN` or `mov w1, wN` (ORR from the zero register), no `mov w0, #0`.
    while w + 4 <= obj.len() {
        let x = obj[w] as u32 | obj[w + 1] as u32 << 8 | obj[w + 2] as u32 << 16 | obj[w + 3] as u32 << 24;
        assert((x & 0x7FE0FFFF) != 0x2A0003E1 && x != 0x52800000, "a move");
        w += 4;
    }
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// arm64: a load pairs with a later load of the bytes beside it through the same address when nothing between
// writes memory (`a64gen::load_partner`): four 4-byte loads in any order are two `ldp` (29400000, mask
// FFC00000) and no `ldr` (B9400000). A select of two constants, one of them 1, is the other's `mov` and
// `csinc` against the zero register (1A9F0400, mask FFFF0C00): one `movz` (52800000, mask FF800000). They
// give the C results.
@test
fn later_loads_pair_and_constant_selects_take_csinc() {
    let lir = M"(lir ptr 8
sym @sum4 fn global
sym @pick fn global
fn @sum4
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.i32 v0+12 align 2
  v2 = load.i32 v0 align 2
  v3 = add.i32 v1, v2
  v4 = load.i32 v0+4 align 2
  v5 = add.i32 v3, v4
  v6 = load.i32 v0+8 align 2
  v7 = add.i32 v5, v6
  ret v7
fn @pick
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = icmp.ne v0, v1
  v3 = iconst.i32 9
  v4 = iconst.i32 1
  v5 = select.i32 v2, v3, v4
  ret v5
)";
    let drv = "#include <stdint.h>\nint32_t sum4(const int32_t *);\nint32_t pick(int32_t);\nint main(void) {\n  int32_t a[4] = {1, 2, 3, 4};\n  return !(sum4(a) == 10 && pick(5) == 9 && pick(0) == 1);\n}\n";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj), "the object");
    assert_eq(elf_text_count(&obj, 0xFFC00000, 0x29400000), 2);
    assert_eq(elf_text_count(&obj, 0xFFC00000, 0xB9400000), 0);
    assert_eq(elf_text_count(&obj, 0xFFFF0C00, 0x1A9F0400), 1);
    assert_eq(elf_text_count(&obj, 0xFF800000, 0x52800000), 1);
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// An arm64 return of a narrow value a register holds extends from that register into w0: `@sat`'s select
// extends from its register, with no `mov x0, x` then `uxtb w0, w0`. It gives the C results.
@test
fn arm64_narrow_returns_extend_from_their_register() {
    let lir = M"(lir ptr 8
sym @sat fn global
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
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the arm64 object",
    );
    // MOV x0, xm (ORR x0, xzr, xm) then UXTB w0, w0.
    let mut mv: u32 = 0;
    let mut x: usize = 0;
    while x + 8 <= obj.len() {
        let w = obj[x] as u32 | obj[x + 1] as u32 << 8 | obj[x + 2] as u32 << 16 | obj[x + 3] as u32 << 24;
        let n = obj[x + 4] as u32 | obj[x + 5] as u32 << 8 | obj[x + 6] as u32 << 16 | obj[x + 7] as u32 << 24;
        if (w & 0xFFE0FFFF) == 0xAA0003E0 && n == 0x53001C00 {
            mv += 1;
        }
        x += 4;
    }
    assert_eq(mv, 0);
    let drv = M"(#include <stdint.h>
uint8_t sat(uint8_t, uint8_t);
int main(void) {
  static const int v[5] = {0, 1, 127, 128, 255};
  for (int i = 0; i < 5; i++)
    for (int k = 0; k < 5; k++) {
      int s = v[i] + v[k];
      if (sat((uint8_t)v[i], (uint8_t)v[k]) != (s > 255 ? 255 : s)) return 1;
    }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// An arm64 select between `x - y` and `y - x` is one subtraction and `csneg`: `@absd`'s `a > b ? a - b :
// b - a` is `subs` (the comparison's flags) and `cneg`, no second subtraction. It gives the C result.
@test
fn arm64_selects_of_opposite_differences_negate_one() {
    let lir = M"(lir ptr 8
sym @absd fn global
fn @absd
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = sub.i32 v0, v1
  v3 = sub.i32 v1, v0
  v4 = icmp.ugt v0, v1
  v5 = select.i32 v4, v2, v3
  ret v5
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the arm64 object",
    );
    // SUB or SUBS (32-bit, shifted register), and CSNEG (32-bit).
    let mut subs: u32 = 0;
    let mut csneg: u32 = 0;
    let mut x: usize = 0;
    while x + 4 <= obj.len() {
        let w = obj[x] as u32 | obj[x + 1] as u32 << 8 | obj[x + 2] as u32 << 16 | obj[x + 3] as u32 << 24;
        if (w & 0xDF200000) == 0x4B000000 {
            subs += 1;
        }
        if (w & 0xFFE00C00) == 0x5A800400 {
            csneg += 1;
        }
        x += 4;
    }
    assert(subs == 1 && csneg == 1, "absd");
    let drv = M"(#include <stdint.h>
uint32_t absd(uint32_t, uint32_t);
int main(void) {
  static const uint32_t v[5] = {0, 1, 7, 0x80000000u, 0xFFFFFFFFu};
  for (int i = 0; i < 5; i++)
    for (int k = 0; k < 5; k++)
      if (absd(v[i], v[k]) != (v[i] > v[k] ? v[i] - v[k] : v[k] - v[i])) return 1;
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// Bit reversals of 8, 16, 32 and 64 bits (arm64 `rbit`, shifted down for the narrow ones).
@test
fn bit_reversals_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @r8 fn global
sym @r16 fn global
sym @r32 fn global
sym @r64 fn global
fn @r8
  sig (i8) -> i8
b0(v0: i8):
  v1 = bitrev.i8 v0
  ret v1
fn @r16
  sig (i16) -> i16
b0(v0: i16):
  v1 = bitrev.i16 v0
  ret v1
fn @r32
  sig (i32) -> i32
b0(v0: i32):
  v1 = bitrev.i32 v0
  ret v1
fn @r64
  sig (i64) -> i64
b0(v0: i64):
  v1 = bitrev.i64 v0
  ret v1
)";
    let drv = "#include <stdint.h>\nuint8_t r8(uint8_t);\nuint16_t r16(uint16_t);\nuint32_t r32(uint32_t);\nuint64_t r64(uint64_t);\nint main(void) {\n  if (r8(0x01) != 0x80 || r8(0x0F) != 0xF0) return 1;\n  if (r16(0x0001) != 0x8000 || r16(0x1234) != 0x2C48) return 2;\n  if (r32(0x12345678u) != 0x1E6A2C48u) return 3;\n  if (r64(1) != 0x8000000000000000ull || r64(0x00000000000000F0ull) != 0x0F00000000000000ull) return 4;\n  return 0;\n}\n";
    if tgt::host_isa() == tgt::axis_index("aarch64", true) {
        assert_eq(run_native(lir, drv), 0);
    }
}

// Reversed accesses separated by integer arithmetic pair even when the loaded values live in the
// next block. A store between loads must keep the second load after that store.
@test
fn separated_reversed_accesses_pair_without_crossing_memory() {
    let lir = M"(lir ptr 8
sym @pair fn global
sym @barrier fn global
fn @pair
  sig (ptr, ptr, i64) -> i64
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = load.f64 v0+8 align 3
  v4 = add.i64 v2, v2
  v5 = load.f64 v0 align 3
  jmp b1
b1:
  store v3, v1+8 align 3
  v6 = add.i64 v4, v2
  store v5, v1 align 3
  ret v6
fn @barrier
  sig (ptr, f64) -> f64
b0(v0: ptr, v1: f64):
  v2 = load.f64 v0+8 align 3
  store v1, v0 align 3
  v3 = load.f64 v0 align 3
  v4 = fsub.f64 v2, v3
  ret v4
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "arm64 object",
    );
    let sh = word_at(&obj, 40, 4);
    let mut loads: u32 = 0;
    let mut stores: u32 = 0;
    for s in 0..word_at(&obj, 60, 2) {
        let h = sh + s * word_at(&obj, 58, 2);
        if (word_at(&obj, h + 8, 4) & 4) == 0 {
            continue;
        }
        let at = word_at(&obj, h + 24, 4);
        for i in 0..word_at(&obj, h + 32, 4) / 4 {
            let w = word_at(&obj, at + 4 * i, 4);
            // Offset-mode LDP/STP of doubles through a general base, excluding frame saves.
            if (w >> 5 & 31) != 31 && (w >> 5 & 31) != 29 {
                loads += ((w & 0xFFC00000) == 0x6D400000) as u32;
                stores += ((w & 0xFFC00000) == 0x6D000000) as u32;
            }
        }
    }
    assert_eq(loads, 1);
    assert_eq(stores, 1);
    if cli::has_cc() {
        assert_eq(
            run_native(
                lir,
                M"(#include <stdint.h>
int64_t pair(double *, double *, int64_t);
double barrier(double *, double);
int main(void) {
  double a[2] = {2, 8}, b[2] = {0, 0};
  if (pair(a, b, 7) != 21 || b[0] != 2 || b[1] != 8) return 1;
  if (barrier(a, 3) != 5 || a[0] != 3) return 2;
  return 0;
}
)",
            ),
            0,
        );
    }
}

// Two loads of 8 bytes through one address, the second of the bytes before the first, and of two types of
// one access kind (`i64`, `ptr`), pair into one `ldp` on arm64, the first loaded into the second register.
@test
fn loads_of_descending_offsets_pair() {
    let lir = M"(lir ptr 8
sym @diff fn global
fn @diff
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i64 v0+8 align 3
  v2 = load.ptr v0 align 3
  v3 = load.i64 v2 align 3
  v4 = sub.i64 v3, v1
  ret v4
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("macos", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the arm64 object",
    );
    // LDP (64-bit, signed offset).
    let mut n: u32 = 0;
    for i in 0..obj.len() / 4 {
        let w = obj[4 * i] as u32 | obj[4 * i + 1] as u32 << 8 | obj[4 * i + 2] as u32 << 16 | obj[4 * i + 3] as u32 << 24;
        n += ((w & 0xFFC00000) == 0xA9400000) as u32;
    }
    assert_eq(n, 1);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
struct S { const int64_t *p; int64_t n; };
int64_t diff(const struct S *);
int main(void) {
  int64_t a[1] = {100};
  struct S s = {a, 30};
  return diff(&s) == 70 ? 0 : 1;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// arm64: a vector constant of two different words loads from read-only data (`adrp`, `ldr q`), not two
// built words and an `ins`; an inline copy of 64 bytes moves 32 at a time (`ldp q` and `stp q`); a body that
// passes its own aggregate result to a call of the same result right before its return jumps to the
// callee and saves no register for the return it does not emit (x86-64 too).
@test
fn arm64_constants_load_copies_pair_and_results_pass_on() {
    let lir = M"(lir ptr 8
sym @k fn global
sym @cp fn global
sym @make fn global
sym @fwd fn global
fn @k
  sig (ptr) -> void
b0(v0: ptr):
  v1 = wconst.v2i64 0x1234567890, 0xabcdef0123
  store v1, v0 align 0
  ret
fn @cp
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 64
  memcpy v0, v1, v2
  ret
fn @make
  layout l0 size 64 align 3 [0 i64, 8 i64, 16 i64, 24 i64, 32 i64, 40 i64, 48 i64, 56 i64]
  sig (i64) -> l0
b0(v0: i64, v1: ptr):
  store v0, v1 align 3
  ret
fn @fwd
  layout l0 size 64 align 3 [0 i64, 8 i64, 16 i64, 24 i64, 32 i64, 40 i64, 48 i64, 56 i64]
  sig (i64) -> l0
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 1
  v3 = add.i64 v0, v2
  call @make(v3, v1) : (i64) -> l0
  ret
)";
    let mut a64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), TAIL, &mut a64), "arm64");
    // LDR Qt, [Xn, #imm] (0x3DC00000), INS Vd.D[1] (0x4E181C00), LDP and STP of q registers (signed offset:
    // 0xAD400000, 0xAD000000), BL (0x94000000).
    assert(
        elf_text_count(&a64, 0xFFC00000, 0x3DC00000) >= 1 && elf_text_count(&a64, 0xFFFFFC00, 0x4E181C00) == 0,
        "a constant load",
    );
    assert(
        elf_text_count(&a64, 0xFFC00000, 0xAD400000) == 2 && elf_text_count(&a64, 0xFFC00000, 0xAD000000) == 2,
        "q pairs",
    );
    assert(elf_text_count(&a64, 0xFC000000, 0x94000000) == 0, "a jump to make");
    // STR Xt, [Xn, #imm] (0xF9000000): `make`'s store alone, no save of x8.
    assert(elf_text_count(&a64, 0xFFC00000, 0xF9000000) == 1, "no save of the result pointer");
    let mut x = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), TAIL, &mut x), "x86-64");
    let (xt, xn) = elf_text(&x);
    let t = x[xt..xt + xn];
    let mut call = false;
    let mut save = false;
    for k in 0..t.len() {
        call = call || t[k] == 0xE8;
        // `mov [rsp], rdi`: 48 89 3C 24.
        save = save || k + 4 <= t.len() && t[k] == 0x48 && t[k + 1] == 0x89 && t[k + 2] == 0x3C && t[k + 3] == 0x24;
    }
    assert(!call && !save, "no call and no save of rdi");
}

// arm64: a parameter that lives past a call in a callee-saved register, passed first to that call before
// any other instruction runs, is read where it arrived: no `mov x0, x19` after `mov x19, x0`. Not in a loop
// header the entry falls into without code, nor in an entry block a branch enters: a later iteration's x0
// holds another value.
@test
fn arm64_a_parameter_passes_from_the_register_it_arrived_in() {
    let lir = M"(lir ptr 8
sym @h fn global
sym @t fn global
sym @arg fn global
sym @agg fn global
sym @loop fn global
sym @head fn global
fn @arg
  sig (ptr) -> void
b0(v0: ptr):
  call @h(v0) : (ptr) -> void
  v1 = iconst.i64 7
  store v1, v0 align 3
  ret
fn @agg
  layout l0 size 64 align 3 [0 i64, 8 i64, 16 i64, 24 i64, 32 i64, 40 i64, 48 i64, 56 i64]
  sig (ptr) -> void
b0(v0: ptr):
  call @t(v0) : (l0) -> void
  v1 = iconst.i64 7
  store v1, v0 align 3
  ret
fn @loop
  sig (ptr) -> void
b0(v0: ptr):
  jmp b1
b1:
  call @h(v0) : (ptr) -> void
  v1 = load.i64 v0 align 3
  v2 = iconst.i64 0
  v3 = icmp.ne v1, v2
  br v3, b1, b2
b2:
  ret
fn @head
  sig (ptr) -> void
b0(v0: ptr):
  call @h(v0) : (ptr) -> void
  v1 = load.i64 v0 align 3
  v2 = iconst.i64 0
  v3 = icmp.ne v1, v2
  br v3, b0(v0), b1
b1:
  ret
)";
    let mut a64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), TAIL, &mut a64), "arm64");
    // MOV X19, X0 (ORR X19, XZR, X0: 0xAA0003F3) in each body, MOV X0, X19 (0xAA1303E0) in the loops alone.
    assert(
        elf_text_count(&a64, 0xFFFFFFFF, 0xAA0003F3) == 4 && elf_text_count(&a64, 0xFFFFFFFF, 0xAA1303E0) == 2,
        "the arrival register passes",
    );
}

// arm64: an equality of four 8-byte pairs is one chain of conditional comparisons (`cmp` and three `ccmp`),
// no `cset` and `and` before its end.
@test
fn arm64_compares_four_pairs_in_one_chain() {
    let lir = M"(lir ptr 8
sym @eq4 fn global
fn @eq4
  sig (ptr, ptr) -> i8
b0(v0: ptr, v1: ptr):
  v2 = load.i64 v0 align 3
  v3 = load.i64 v1 align 3
  v4 = load.i64 v0+8 align 3
  v5 = load.i64 v1+8 align 3
  v6 = load.i64 v0+16 align 3
  v7 = load.i64 v1+16 align 3
  v8 = load.i64 v0+24 align 3
  v9 = load.i64 v1+24 align 3
  v10 = icmp.eq v2, v3
  v11 = icmp.eq v4, v5
  v12 = icmp.eq v6, v7
  v13 = icmp.eq v8, v9
  v14 = and.i8 v10, v11
  v15 = and.i8 v14, v12
  v16 = and.i8 v15, v13
  ret v16
)";
    let mut a64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a64), "arm64");
    // CCMP (register, 64-bit): 0xFA400000; CSET is CSINC (0x1A800400 family): one.
    assert_eq(elf_text_count(&a64, 0xFFE00C10, 0xFA400000), 3);
    assert_eq(elf_text_count(&a64, 0x7FE00C00, 0x1A800400), 1);
}

// arm64: an unsigned or equality comparison with a constant whose negation of the register's width is
// below 4096 (`x != 0xFFFFFFFF`, `x <u 2^64 - 2`) is `cmn` with that negation, no constant in a register;
// the flags give each condition's answer at its edges.
@test
fn a_constant_of_small_negation_compares_with_cmn() {
    let src = M"(lir ptr 8
sym @ne_all fn global
sym @below fn global
fn @ne_all
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 -1
  v2 = icmp.ne v0, v1
  v3 = zext.i32 v2
  ret v3
fn @below
  sig (i64) -> i32
b0(v0: i64):
  v1 = iconst.i64 -2
  v2 = icmp.ult v0, v1
  v3 = zext.i32 v2
  ret v3
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(src, tgt::axis_index("macos", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the arm64 object",
    );
    // `cmn wN, #1` (ADDS wzr, wN, #1) and `cmn xN, #2` (ADDS xzr, xN, #2).
    let (mut w1, mut x2) = (false, false);
    for x in 0..obj.len() / 4 {
        let w = word_at(&obj, x as u32 * 4, 4);
        w1 = w1 || (w & 0xFFFFFC1F) == 0x3100041F;
        x2 = x2 || (w & 0xFFFFFC1F) == 0xB100081F;
    }
    assert(w1 && x2, "cmn with the constants' negations");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nint32_t ne_all(uint32_t);\nint32_t below(uint64_t);\nint main(void) {\n  if (ne_all(0xFFFFFFFFu) != 0 || ne_all(0) != 1 || ne_all(0xFFFFFFFEu) != 1) return 1;\n  if (below(UINT64_MAX - 2) != 1 || below(UINT64_MAX - 1) != 0 || below(UINT64_MAX) != 0 || below(0) != 1) return 2;\n  return 0;\n}\n";
    assert_eq(run_native(src, drv), 0);
}

// arm64: a slot's address at offset 0 plus a scaled register index takes sp as its base (`add` of an
// extended register, or the access's register offset), no copy of sp into a register (`add xN, sp, #0`);
// the element written is the one read.
@test
fn an_indexed_slot_access_bases_on_sp() {
    let src = M"(lir ptr 8
sym @pick fn global
sym @put fn global
sym @addr_of fn global
fn @put
  sig (i64, i32) -> i32
  slot s0 size 64 align 2
b0(v0: i64, v1: i32):
  v2 = slotaddr s0
  v3 = iconst.i64 15
  v4 = and.i64 v0, v3
  v5 = ptradd v2, v4 * 4
  store v1, v5 align 2
  v6 = load.i32 v2 align 2
  ret v6
fn @pick
  sig (i64, i32) -> i32
  slot s0 size 64 align 2
b0(v0: i64, v1: i32):
  v2 = slotaddr s0
  v3 = iconst.i64 15
  v4 = and.i64 v0, v3
  v5 = ptradd v2, v4 * 4
  store v1, v5 align 2
  v6 = load.i32 v5 align 2
  ret v6
fn @addr_of
  sig (i64) -> ptr
  slot s0 size 64 align 2
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 15
  v3 = and.i64 v0, v2
  v4 = ptradd v1, v3 * 4
  ret v4
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(src, tgt::axis_index("macos", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the arm64 object",
    );
    let mut copies: u32 = 0;
    let mut on_sp: u32 = 0;
    let mut folded: u32 = 0;
    for x in 0..obj.len() / 4 {
        let w = word_at(&obj, x as u32 * 4, 4);
        // Not the frame pointer's own `mov x29, sp`.
        copies += ((w & 0xFFFFFFE0) == 0x910003E0 && (w & 31) != 29) as u32;
        // `add xN, sp, xM, uxtx #2`, or a W register's STR or LDR (register) with base sp.
        on_sp += ((w & 0xFFE0FFE0) == 0x8B206BE0) as u32;
        folded += ((w & 0xFFA003E0) == 0xB82003E0) as u32;
    }
    assert(copies == 0 && on_sp != 0 && folded != 0, "the index addresses through sp");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nint32_t pick(int64_t, int32_t);\nint32_t put(int64_t, int32_t);\nint main(void) {\n  if (pick(3, 7) != 7 || pick(19, -2) != -2) return 1;\n  if (put(16, 5) != 5) return 2;\n  return 0;\n}\n";
    assert_eq(run_native(src, drv), 0);
}

// A shuffle of a group of three loads that takes one field (lanes `r`, `r + 3`, ..; `lv::FOLD_LD3`): arm64
// loads the group with LD3 and moves the field out, the loads folded (bytes, 2- and 4-byte lanes, 16 and 8
// bytes). With a store between the loads and the shuffles (`gw`, over the group), the loads stay and TBL
// picks the lanes.
@test
fn groups_of_three_load_with_ld3() {
    let lir = M"(lir ptr 8
sym @g8 fn global
sym @g16 fn global
sym @g32 fn global
sym @gw fn global
fn @g8
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v16i8 v1 align 0
  v3 = load.v16i8 v1+16 align 0
  v4 = load.v16i8 v1+32 align 0
  v5 = vop.shuffle.v16i8 (v2, v3, v4) lanes [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 39, 42, 45]
  v6 = vop.shuffle.v16i8 (v2, v3, v4) lanes [1, 4, 7, 10, 13, 16, 19, 22, 25, 28, 31, 34, 37, 40, 43, 46]
  v7 = vop.shuffle.v16i8 (v2, v3, v4) lanes [2, 5, 8, 11, 14, 17, 20, 23, 26, 29, 32, 35, 38, 41, 44, 47]
  store v5, v0+0 align 0
  store v6, v0+16 align 0
  store v7, v0+32 align 0
  ret
fn @g16
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v8i16 v1 align 0
  v3 = load.v8i16 v1+16 align 0
  v4 = load.v8i16 v1+32 align 0
  v5 = vop.shuffle.v8i16 (v2, v3, v4) lanes [0, 3, 6, 9, 12, 15, 18, 21]
  v6 = vop.shuffle.v8i16 (v2, v3, v4) lanes [1, 4, 7, 10, 13, 16, 19, 22]
  v7 = vop.shuffle.v8i16 (v2, v3, v4) lanes [2, 5, 8, 11, 14, 17, 20, 23]
  store v5, v0+0 align 0
  store v6, v0+16 align 0
  store v7, v0+32 align 0
  ret
fn @g32
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v2i32 v1 align 0
  v3 = load.v2i32 v1+8 align 0
  v4 = load.v2i32 v1+16 align 0
  v5 = vop.shuffle.v2i32 (v2, v3, v4) lanes [0, 3]
  v6 = vop.shuffle.v2i32 (v2, v3, v4) lanes [1, 4]
  v7 = vop.shuffle.v2i32 (v2, v3, v4) lanes [2, 5]
  store v5, v0+0 align 0
  store v6, v0+8 align 0
  store v7, v0+16 align 0
  ret
fn @gw
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v16i8 v1 align 0
  v3 = load.v16i8 v1+16 align 0
  v4 = load.v16i8 v1+32 align 0
  store v3, v1 align 0
  v5 = vop.shuffle.v16i8 (v2, v3, v4) lanes [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 39, 42, 45]
  v6 = vop.shuffle.v16i8 (v2, v3, v4) lanes [1, 4, 7, 10, 13, 16, 19, 22, 25, 28, 31, 34, 37, 40, 43, 46]
  v7 = vop.shuffle.v16i8 (v2, v3, v4) lanes [2, 5, 8, 11, 14, 17, 20, 23, 26, 29, 32, 35, 38, 41, 44, 47]
  store v5, v0+0 align 0
  store v6, v0+16 align 0
  store v7, v0+32 align 0
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj), "the object");
    // LD3 (multiple structures, no offset): three per group in g8, g16, g32; TBL or TBX in gw alone.
    assert_eq(elf_text_count(&obj, 0xBFFFF000, 0x0C404000), 9);
    assert(elf_text_count(&obj, 0xBFE08C00, 0x0E000000) >= 3, "gw's table lookups");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
#include <string.h>
void g8(void *, const void *);
void g16(void *, const void *);
void g32(void *, const void *);
void gw(void *, void *);
int main(void) {
  uint8_t in[48], out[64];
  for (int i = 0; i < 48; i++) in[i] = (uint8_t)(i * 37 + 5);
  g8(out, in);
  for (int r = 0; r < 3; r++) for (int m = 0; m < 16; m++) if (out[16 * r + m] != in[3 * m + r]) return 1;
  uint16_t h[24], ho[24];
  memcpy(h, in, 48);
  g16(ho, h);
  for (int r = 0; r < 3; r++) for (int m = 0; m < 8; m++) if (ho[8 * r + m] != h[3 * m + r]) return 2;
  uint32_t w[6], wo[6];
  memcpy(w, in, 24);
  g32(wo, w);
  for (int r = 0; r < 3; r++) for (int m = 0; m < 2; m++) if (wo[2 * r + m] != w[3 * m + r]) return 3;
  // gw writes its second vector over its first before the shuffles, which take the values loaded before.
  uint8_t g[48];
  memcpy(g, in, 48);
  gw(out, g);
  for (int r = 0; r < 3; r++) for (int m = 0; m < 16; m++) if (out[16 * r + m] != in[3 * m + r]) return 4;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// arm64 with LSE and RCPC chosen at run time (`Package.copy_flags`, level 1): a body whose
// read-modify-writes, compare-and-swaps or acquire loads they change compiles twice, `<name>.l1` with them
// and `<name>.base` without, and a stub that reads the level byte `__sc_simd_lv` branches to one; a body
// without such atomics compiles once. Both copies give the same results, the byte at 0 and at 1.
@test
fn lse_atomics_choose_their_copy_at_run_time() {
    let lir = M"(lir ptr 8
sym @bump fn global
sym @swap_in fn global
sym @peek fn global
sym @plain fn global
fn @bump
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = armw.add.i64 v1, v0 seq_cst
  v3 = armw.or.i64 v1, v0 acq_rel
  v4 = add.i64 v2, v3
  ret v4
fn @swap_in
  sig (ptr, i64, i64) -> i8
b0(v0: ptr, v1: i64, v2: i64):
  v3 = acas v0, v1, v2 seq_cst seq_cst
  ret v3
fn @peek
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = aload.i64 v0 acquire
  ret v1
fn @plain
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = aload.i64 v0 relaxed
  ret v1
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), LSE_RT, &mut obj),
        "the object",
    );
    for nm in ["bump.l1", "bump.base", "swap_in.l1", "swap_in.base", "peek.l1", "peek.base"] {
        assert(holds_name(&obj, nm), nm);
    }
    assert(!holds_name(&obj, "plain.l1") && !holds_name(&obj, "plain.base"), "no copy of plain");
    // LDADD, LDSET (any order), CAS, LDAPR in the copies; LDAXR, LDAR in the bodies without LSE.
    assert_eq(elf_text_count(&obj, 0x3F20FC00, 0x38200000), 1);
    assert_eq(elf_text_count(&obj, 0x3F20FC00, 0x38203000), 1);
    assert_eq(elf_text_count(&obj, 0x3FA07C00, 0x08A07C00), 1);
    assert_eq(elf_text_count(&obj, 0x3FFFFC00, 0x38BFC000), 1);
    assert(elf_text_count(&obj, 0x3FFFFC00, 0x085FFC00) >= 3, "the exclusive loads");
    // Each stub branches to both bodies (`B` with its relocation): each function has its own section.
    assert_eq(elf_text_count(&obj, 0xFFFFFFFF, 0x14000000), 6);
    let mut plain = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut plain),
        "the object",
    );
    assert(!holds_name(&plain, "bump.l1"), "no copy without the level");
    if !cli::has_cc() || tgt::host_isa() != tgt::axis_index("aarch64", true) {
        return; // the driver runs on arm64
    }
    let drv = M"(#include <stdint.h>
unsigned char __sc_simd_lv;
int64_t bump(int64_t *, int64_t);
_Bool swap_in(int64_t *, int64_t, int64_t);
int64_t peek(int64_t *);
int64_t plain(int64_t *);
int main(void) {
  for (int lv = 0; lv < 2; lv++) {
    __sc_simd_lv = (unsigned char)lv;
    int64_t x = 5;
    if (bump(&x, 6) != 5 + 11 || x != (11 | 6)) return 1 + 10 * lv;
    if (!swap_in(&x, 15, 40) || x != 40) return 2 + 10 * lv;
    if (swap_in(&x, 15, 41) || x != 40) return 3 + 10 * lv;
    if (peek(&x) != 40 || plain(&x) != 40) return 4 + 10 * lv;
  }
  return 0;
}
)";
    assert_eq(run_native_with(lir, drv, LSE_RT), 0);
}

// arm64 Linux's second run-time level adds CSSC (`Package.copy_flags`): a body copies at each level
// whose flags change its code beyond the copy below. A count of set bits gets a CSSC copy alone
// (`cnt.l2`, CNT), atomics an LSE one alone (`bump.l1`), a body with both one per level (`both.l1` with
// LSE, `both.l2` with CSSC's CTZ too), a body with neither none. The stub picks the highest copy the
// level byte reaches: the results agree at levels 0 to 2 where the CPU has the level's features.
@test
fn cssc_copies_take_the_second_level() {
    let lir = M"(lir ptr 8
sym @cnt fn global
sym @bump fn global
sym @both fn global
sym @plain fn global
fn @cnt
  sig (i64) -> i64
b0(v0: i64):
  v1 = popcnt.i64 v0
  ret v1
fn @bump
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = armw.add.i64 v1, v0 seq_cst
  ret v2
fn @both
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = armw.add.i64 v1, v0 seq_cst
  v3 = ctz.i64 v2
  ret v3
fn @plain
  sig (i64) -> i64
b0(v0: i64):
  v1 = add.i64 v0, v0
  ret v1
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), CSSC_RT, &mut obj),
        "the object",
    );
    for nm in ["cnt.l2", "cnt.base", "bump.l1", "bump.base", "both.l1", "both.l2", "both.base"] {
        assert(holds_name(&obj, nm), nm);
    }
    for nm in ["cnt.l1", "bump.l2", "plain.l1", "plain.l2", "plain.base"] {
        assert(!holds_name(&obj, nm), nm);
    }
    // CNT and CTZ of a general register (FEAT_CSSC), in the level 2 copies alone.
    assert_eq(elf_text_count(&obj, 0xFFFFFC00, 0xDAC01C00), 1);
    assert_eq(elf_text_count(&obj, 0xFFFFFC00, 0xDAC01800), 1);
    if !cli::has_cc() || tgt::host_isa() != tgt::axis_index("aarch64", true) {
        return; // the driver runs on arm64
    }
    let drv = M"(#include <stdint.h>
#ifdef __linux__
#include <sys/auxv.h>
#else
#include <sys/sysctl.h>
#endif
unsigned char __sc_simd_lv;
int64_t cnt(int64_t);
int64_t bump(int64_t *, int64_t);
int64_t both(int64_t *, int64_t);
int64_t plain(int64_t);
int main(void) {
  int top = 2;
#ifdef __linux__
  unsigned long h = getauxval(AT_HWCAP), h2 = getauxval(AT_HWCAP2);
  if ((h & (1UL << 8)) == 0 || (h & (1UL << 15)) == 0) top = 0;
  else if ((h2 & (1UL << 34)) == 0) top = 1;
#else
  int v = 0;
  size_t n = sizeof v;
  if (sysctlbyname("hw.optional.arm.FEAT_CSSC", &v, &n, 0, 0) != 0 || v == 0) top = 1;
#endif
  for (int lv = 0; lv <= top; lv++) {
    __sc_simd_lv = (unsigned char)lv;
    int64_t x = 8;
    if (cnt(0x1234567890ABCDEF) != 32 || cnt(0) != 0) return 1 + 10 * lv;
    if (bump(&x, 5) != 8 || x != 13) return 2 + 10 * lv;
    if (both(&x, 3) != 0 || x != 16) return 3 + 10 * lv;
    if (both(&x, 0) != 4 || plain(21) != 42) return 4 + 10 * lv;
  }
  return 0;
}
)";
    assert_eq(run_native_with(lir, drv, CSSC_RT), 0);
}

// arm64, the same rule: `@mm`'s vectors arrive in v0, v1 and v2. The minimum reads its first argument in
// v1, the template's name of its second, which stays in v2, and writes over it; the maximum then reads v0
// and v1 as they are. The body copies no vector register. It gives the C result.
@test
fn an_arm64_intrinsic_argument_stays_in_another_arguments_name() {
    let lir = M"(lir ptr 8
sym @vminq_f32 fn global
sym @vmaxq_f32 fn global
sym @mm fn global
fn @mm
  sig (v4f32, v4f32, v4f32) -> v4f32
b0(v0: v4f32, v1: v4f32, v2: v4f32):
  v3 = call.v4f32 @vminq_f32(v1, v2) : (v4f32, v4f32) -> v4f32
  v4 = call.v4f32 @vmaxq_f32(v0, v3) : (v4f32, v4f32) -> v4f32
  ret v4
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj), "the object");
    // Vector register copies (`mov vd.16b, vn.16b`: ORR of a register with itself).
    let mut copies: u32 = 0;
    for r in 0..32u32 {
        copies += elf_text_count(&obj, 0xFFFFFFE0, 0x4EA01C00 | r << 16 | r << 5);
    }
    assert_eq(copies, 0);
    // `fmin vD.4s, v1.4s, v2.4s` (4EA2F420 | D), then `fmax v0.4s, v0.4s, vD.4s` (4E20F400 | D<<16):
    // arguments v0, v1, v2 stay in their incoming registers with zero vector copies.
    assert_eq(elf_text_count(&obj, 0xFFFFFFE0, 0x4EA2F420), 1);
    assert_eq(elf_text_count(&obj, 0xFFE0FFFF, 0x4E20F400), 1);
    if !cli::has_cc() || tgt::host_isa() != tgt::axis_index("aarch64", true) {
        return; // a C driver links it, on a host that runs it
    }
    let drv = M"(#include <arm_neon.h>
float32x4_t mm(float32x4_t, float32x4_t, float32x4_t);
int main(void) {
  float a[4] = {1.0f, -2.0f, 7.5f, 0.25f}, b[4] = {3.0f, -9.0f, 8.0f, 0.5f}, c[4] = {2.0f, -1.0f, 9.0f, 0.125f};
  float o[4];
  vst1q_f32(o, mm(vld1q_f32(a), vld1q_f32(b), vld1q_f32(c)));
  for (int k = 0; k < 4; k++) {
    float m = b[k] < c[k] ? b[k] : c[k];
    if (o[k] != (a[k] > m ? a[k] : m)) return 1 + k;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// The 32-bit words of object `o` at 4-byte offsets that equal `w`.
const fn word_count(o: &Vector<u8>, w: u32) u32 {
    let mut n: u32 = 0;
    for k in 0..o.len() / 4 {
        n += (le_at(o, 4 * k, 4) as u32 == w) as u32;
    }
    return n;
}

// A constant-time body runs with PSTATE.DIT on: at its entry it saves DIT, sets it unless it is set and
// waits for it (ISB); at its return it clears it unless it was set. On Linux the start-up's byte
// `__sc_dit` (HWCAP_DIT) guards both, a CBZ past each; macOS sets it on every CPU. The plain body and an
// x86-64 object have none of it. On an arm64 host the body reads DIT on, its caller off before and after,
// and on Linux nothing changes when the byte is 0.
@test
fn a_constant_time_body_runs_with_dit_on() {
    let lir = M"(lir ptr 8
sym @ct fn global
sym @plain fn global
sym @probe fn global
fn @ct
  sig (i64) -> i64
  ct
b0(v0: i64):
  v1 = call.i64 @probe() : () -> i64
  v2 = add.i64 v1, v0
  ret v2
fn @plain
  sig (i64) -> i64
b0(v0: i64):
  v1 = call.i64 @probe() : () -> i64
  v2 = add.i64 v1, v0
  ret v2
)";
    let mrs_base: u32 = 0xD53B42A0;
    let set: u32 = 0xD503415F;
    let clear: u32 = 0xD503405F;
    let isb: u32 = 0xD5033FDF;
    let a64 = tgt::axis_index("aarch64", true);
    let mut lin = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), a64, DIT, &mut lin), "the Linux object");
    for w in [set, clear, isb] {
        assert_eq(word_count(&lin, w), 1);
    }
    let mut mrs_lin: u32 = 0;
    let mut tbnz_on_lin: u32 = 0;
    let mut tbnz_off_lin: u32 = 0;
    for r in 0..31u32 {
        mrs_lin += word_count(&lin, mrs_base | r);
        tbnz_on_lin += word_count(&lin, 0x37C00060u32 | r);
        tbnz_off_lin += word_count(&lin, 0x37C00040u32 | r);
    }
    assert_eq(mrs_lin, 1);
    assert_eq(tbnz_on_lin, 1);
    assert_eq(tbnz_off_lin, 1);
    // CBZ w16 past MRS, TBNZ, MSR and ISB (+20); past TBNZ and MSR (+12).
    assert_eq(word_count(&lin, 0x340000B0), 1);
    assert_eq(word_count(&lin, 0x34000070), 1);
    let mut mac = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("macos", false), a64, DIT, &mut mac), "the macOS object");
    for w in [set, clear, isb] {
        assert_eq(word_count(&mac, w), 1);
    }
    let mut mrs_mac: u32 = 0;
    for r in 0..31u32 {
        mrs_mac += word_count(&mac, mrs_base | r);
    }
    assert_eq(mrs_mac, 1);
    assert_eq(word_count(&mac, 0x340000B0) + word_count(&mac, 0x34000070), 0);
    let mut off = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), a64, 0, &mut off), "the object without DIT");
    let mut mrs_off: u32 = 0;
    for r in 0..31u32 {
        mrs_off += word_count(&off, mrs_base | r);
    }
    assert_eq(mrs_off + word_count(&off, set), 0);
    if !cli::has_cc() || tgt::host_isa() != a64 {
        return; // the driver runs on arm64
    }
    let drv = M"(#include <stdint.h>
#ifdef __linux__
#include <sys/auxv.h>
unsigned char __sc_dit;
#endif
int64_t ct(int64_t);
int64_t plain(int64_t);
int64_t probe(void) {
  uint64_t v;
  __asm__ volatile("mrs %0, S3_3_C4_C2_5" : "=r"(v));
  return (int64_t)(v >> 24 & 1);
}
int main(void) {
  int64_t want = 1;
#ifdef __linux__
  want = (getauxval(AT_HWCAP) >> 24) & 1;
  __sc_dit = (unsigned char)want;
#endif
  if (probe() != 0 || plain(0) != 0) return 1;
  if (ct(0) != want) return 2;
  if (probe() != 0) return 3;
#ifdef __linux__
  __sc_dit = 0;
  if (ct(0) != 0 || probe() != 0) return 4;
#endif
  return 0;
}
)";
    assert_eq(run_native_with(lir, drv, DIT), 0);
}

// Arm64 variable-size `memset`, `memcpy`, and `memcpy.overlap` inline NEON fast paths (all length
// multiples 1/4/8/16, zero length, unaligned offsets, 16/32/64/512-byte boundaries, fallback past 512,
// and overlap-safe moves in both directions) plus constant-size 129..256 byte inline fills/copies.
@test
fn variable_size_mem_fast_paths_handle_all_sizes_and_overlaps() {
    let const_inline = M"(lir ptr 8
sym @set_c168 fn global
sym @cpy_c200 fn global
fn @set_c168
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = iconst.i8 165
  v2 = iconst.i64 168
  memset v0, v1, v2
  v3 = iconst.i32 0
  ret v3
fn @cpy_c200
  sig (ptr, ptr) -> i32
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 200
  memcpy v0, v1, v2
  v3 = iconst.i32 0
  ret v3
)";
    let mut cobj = Vector::<u8>::new();
    assert(
        object_of(const_inline, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut cobj),
        "arm64 constant 168/200 byte mem ops",
    );
    assert_eq(elf_text_count(&cobj, 0xFC000000, 0x94000000), 0);
    let lir = M"(lir ptr 8
sym @set_zero fn global
sym @set_val fn global
sym @set_u32 fn global
sym @set_u64 fn global
sym @set_v16 fn global
sym @cpy_u8 fn global
sym @cpy_u32 fn global
sym @cpy_u64 fn global
sym @cpy_v16 fn global
sym @mov_u8 fn global
sym @set_c168 fn global
sym @cpy_c200 fn global
fn @set_zero
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = iconst.i8 0
  memset v0, v2, v1
  v3 = iconst.i32 0
  ret v3
fn @set_val
  sig (ptr, i8, i64) -> i32
b0(v0: ptr, v1: i8, v2: i64):
  memset v0, v1, v2
  v3 = iconst.i32 0
  ret v3
fn @set_u32
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 2
  v3 = shl.i64 v1, v2
  v4 = iconst.i8 255
  memset v0, v4, v3
  v5 = iconst.i32 0
  ret v5
fn @set_u64
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 3
  v3 = shl.i64 v1, v2
  v4 = iconst.i8 90
  memset v0, v4, v3
  v5 = iconst.i32 0
  ret v5
fn @set_v16
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 4
  v3 = shl.i64 v1, v2
  v4 = iconst.i8 60
  memset v0, v4, v3
  v5 = iconst.i32 0
  ret v5
fn @cpy_u8
  sig (ptr, ptr, i64) -> i32
b0(v0: ptr, v1: ptr, v2: i64):
  memcpy v0, v1, v2
  v3 = iconst.i32 0
  ret v3
fn @cpy_u32
  sig (ptr, ptr, i64) -> i32
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 2
  v4 = shl.i64 v2, v3
  memcpy v0, v1, v4
  v5 = iconst.i32 0
  ret v5
fn @cpy_u64
  sig (ptr, ptr, i64) -> i32
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 3
  v4 = shl.i64 v2, v3
  memcpy v0, v1, v4
  v5 = iconst.i32 0
  ret v5
fn @cpy_v16
  sig (ptr, ptr, i64) -> i32
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 4
  v4 = shl.i64 v2, v3
  memcpy v0, v1, v4
  v5 = iconst.i32 0
  ret v5
fn @mov_u8
  sig (ptr, ptr, i64) -> i32
b0(v0: ptr, v1: ptr, v2: i64):
  memcpy.overlap v0, v1, v2
  v3 = iconst.i32 0
  ret v3
fn @set_c168
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = iconst.i8 165
  v2 = iconst.i64 168
  memset v0, v1, v2
  v3 = iconst.i32 0
  ret v3
fn @cpy_c200
  sig (ptr, ptr) -> i32
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 200
  memcpy v0, v1, v2
  v3 = iconst.i32 0
  ret v3
)";
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
#include <string.h>
int set_zero(uint8_t *, int64_t);
int set_val(uint8_t *, int8_t, int64_t);
int set_u32(uint8_t *, int64_t);
int set_u64(uint8_t *, int64_t);
int set_v16(uint8_t *, int64_t);
int cpy_u8(uint8_t *, const uint8_t *, int64_t);
int cpy_u32(uint8_t *, const uint8_t *, int64_t);
int cpy_u64(uint8_t *, const uint8_t *, int64_t);
int cpy_v16(uint8_t *, const uint8_t *, int64_t);
int mov_u8(uint8_t *, const uint8_t *, int64_t);
int set_c168(uint8_t *);
int cpy_c200(uint8_t *, const uint8_t *);
static int check_fill(const uint8_t *buf, int off, int n, uint8_t val) {
  for (int i = 0; i < 1200; i++) {
    uint8_t want = (i >= off && i < off + n) ? val : (uint8_t)((i * 37 + 13) & 0xFF);
    if (buf[i] != want) return 0;
  }
  return 1;
}
static int check_copy(const uint8_t *dst, const uint8_t *src, int doff, int soff, int n) {
  for (int i = 0; i < 1200; i++) {
    uint8_t want = (i >= doff && i < doff + n) ? src[soff + (i - doff)] : (uint8_t)((i * 37 + 13) & 0xFF);
    if (dst[i] != want) return 0;
  }
  return 1;
}
int main(void) {
  uint8_t a[1200], b[1200], ref[1200];
  for (int i = 0; i < 1200; i++) b[i] = (uint8_t)((i * 73 + 19) & 0xFF);
  int extra[] = {96, 127, 128, 129, 192, 255, 256, 257, 384, 511, 512, 513, 600, 1024};
  int offs[] = {0, 1, 3, 7};
  for (int oi = 0; oi < 4; oi++) {
    int off = 16 + offs[oi];
    for (int si = 0; si < 81 + 14; si++) {
      int n = si <= 80 ? si : extra[si - 81];
      for (int i = 0; i < 1200; i++) a[i] = (uint8_t)((i * 37 + 13) & 0xFF);
      set_zero(a + off, n);
      if (!check_fill(a, off, n, 0)) return 1;
      for (int i = 0; i < 1200; i++) a[i] = (uint8_t)((i * 37 + 13) & 0xFF);
      set_val(a + off, (int8_t)0xAB, n);
      if (!check_fill(a, off, n, 0xAB)) return 2;
      for (int i = 0; i < 1200; i++) a[i] = (uint8_t)((i * 37 + 13) & 0xFF);
      cpy_u8(a + off, b + off + 5, n);
      if (!check_copy(a, b, off, off + 5, n)) return 3;
      if ((n & 3) == 0) {
        for (int i = 0; i < 1200; i++) a[i] = (uint8_t)((i * 37 + 13) & 0xFF);
        set_u32(a + off, n / 4);
        if (!check_fill(a, off, n, 0xFF)) return 4;
        for (int i = 0; i < 1200; i++) a[i] = (uint8_t)((i * 37 + 13) & 0xFF);
        cpy_u32(a + off, b + off + 3, n / 4);
        if (!check_copy(a, b, off, off + 3, n)) return 5;
      }
      if ((n & 7) == 0) {
        for (int i = 0; i < 1200; i++) a[i] = (uint8_t)((i * 37 + 13) & 0xFF);
        set_u64(a + off, n / 8);
        if (!check_fill(a, off, n, 90)) return 6;
        for (int i = 0; i < 1200; i++) a[i] = (uint8_t)((i * 37 + 13) & 0xFF);
        cpy_u64(a + off, b + off + 1, n / 8);
        if (!check_copy(a, b, off, off + 1, n)) return 7;
      }
      if ((n & 15) == 0) {
        for (int i = 0; i < 1200; i++) a[i] = (uint8_t)((i * 37 + 13) & 0xFF);
        set_v16(a + off, n / 16);
        if (!check_fill(a, off, n, 60)) return 8;
        for (int i = 0; i < 1200; i++) a[i] = (uint8_t)((i * 37 + 13) & 0xFF);
        cpy_v16(a + off, b + off + 2, n / 16);
        if (!check_copy(a, b, off, off + 2, n)) return 9;
      }
      // Overlap in both directions and self-move.
      for (int delta = -7; delta <= 7; delta += 7) {
        for (int i = 0; i < 1200; i++) a[i] = ref[i] = b[i];
        memmove(ref + off + delta, ref + off, (size_t)n);
        mov_u8(a + off + delta, a + off, n);
        if (memcmp(a, ref, 1200) != 0) return 10;
      }
    }
    for (int i = 0; i < 1200; i++) a[i] = (uint8_t)((i * 37 + 13) & 0xFF);
    set_c168(a + off);
    if (!check_fill(a, off, 168, 165)) return 11;
    for (int i = 0; i < 1200; i++) a[i] = (uint8_t)((i * 37 + 13) & 0xFF);
    cpy_c200(a + off, b + off + 5);
    if (!check_copy(a, b, off, off + 5, 200)) return 12;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// arm64: entry parameters whose last read is a call (including by-reference aggregate arguments) stay in
// x0 and x1 with no entry copy or call-site move back.
@test
fn arm64_quiet_param_kept_through_last_call() {
    let lir = M"(lir ptr 8
sym @callee fn global
sym @f fn global
fn @f
  layout l0 size 32 align 3 [0 i64, 8 i64, 16 i64, 24 i64]
  sig (l0, l0, ptr, i8) -> i64
b0(v0: ptr, v1: ptr, v2: ptr, v3: i8):
  v4 = load.i64 v0 align 3
  v5 = load.i64 v1 align 3
  v6 = iconst.i64 0
  v7 = icmp.ne v4, v6
  br v7, b1, b2
b1:
  v8 = add.i64 v4, v5
  ret v8
b2:
  v9 = call.i64 @callee(v0, v1, v2) : (l0, l0, ptr) -> i64
  v10 = iconst.i8 1
  store v10, v2 align 0
  ret v9
)";
    let mut a64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a64), "arm64");
    // No MOV Xd, X0 (0xAA0003E0 mask 0xFFFFFFE0) or MOV Xd, X1 (0xAA0103E0) copying x0/x1 away at entry.
    assert_eq(elf_text_count(&a64, 0xFFFFFFE0, 0xAA0003E0), 0);
    assert_eq(elf_text_count(&a64, 0xFFFFFFE0, 0xAA0103E0), 0);
    // Also compiles cleanly on x86-64.
    let mut x64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut x64), "x86_64");
}

// arm64: O_ADDO/O_MULO overflow flags feeding O_SELECT and a merge block parameter (also through O_ZEXT)
// reuse NZCV directly (no `tst #0xff`) and coalesce `cset` into the target parameter register (no `mov`).
@test
fn arm64_vflag_coalesces_into_block_param_and_reuses_flags() {
    let lir = M"(lir ptr 8
sym @f fn global
fn @f
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = icmp.ne v2, v3
  br v4, b1, b2
b1:
  v5, v6 = addo.s.i64 v0, v1
  v7 = select.i64 v6, v3, v5
  v8 = zext.i64 v6
  jmp b3(v7, v8)
b2:
  v9, v10 = mulo.s.i64 v0, v1
  v11 = select.i64 v10, v3, v9
  v12 = zext.i64 v10
  jmp b3(v11, v12)
b3(v13: i64, v14: i64):
  v15 = add.i64 v13, v14
  ret v15
)";
    let mut a64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a64), "arm64");
    // No TST Wd, #0xff (ANDS WZR, Wn, #0xff: 0x72001C1F mask 0xFFFFFC1F) before CSEL.
    assert_eq(elf_text_count(&a64, 0xFFFFFC1F, 0x72001C1F), 0);
    // No 64-bit register-to-register MOV (ORR Xd, XZR, Xm: 0xAA0003E0 mask 0xFFE0FFE0) in this leaf body.
    assert_eq(elf_text_count(&a64, 0xFFE0FFE0, 0xAA0003E0), 0);
    let mut x64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut x64), "x86_64");
}

// arm64: hoisted edge moves before a conditional branch are not re-emitted on the single-predecessor
// fallthrough block when it branches to the same merge with the same arguments.
@test
fn arm64_hoisted_edge_moves_are_not_repeated_on_fallthrough() {
    let lir = M"(lir ptr 8
sym @f fn global
fn @f
  sig (i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = iconst.i64 0
  v5 = icmp.eq v0, v4
  br v5, b3(v2, v4), b1
b1:
  v6 = icmp.eq v1, v4
  br v6, b3(v2, v4), b2
b2:
  v7 = add.i64 v2, v3
  v8 = iconst.i64 1
  jmp b3(v7, v8)
b3(v9: i64, v10: i64):
  v11 = add.i64 v9, v10
  ret v11
)";
    let mut a64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a64), "arm64");
    // MOVZ Wd/Xd, #0 (0x52800000 / 0xD2800000, mask 0x7FFFFFE0) emitted once for b0->b3, not repeated in b1.
    assert_eq(elf_text_count(&a64, 0x7FFFFFE0, 0x52800000), 1);
    let mut x64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut x64), "x86_64");
}

// arm64: a narrow (i8) non-entry block parameter whose incoming edges all pass zero-extended values (ldrb)
// needs no UXTB before comparisons.
@test
fn arm64_narrow_block_param_from_zero_above_skips_uxtb() {
    let lir = M"(lir ptr 8
sym @f fn global
fn @f
  sig (ptr, ptr, i8) -> i64
b0(v0: ptr, v1: ptr, v2: i8):
  br v2, b1, b2
b1:
  v3 = load.i8 v0 align 0
  jmp b3(v3)
b2:
  v4 = load.i8 v1 align 0
  jmp b3(v4)
b3(v5: i8):
  v6 = iconst.i8 7
  v7 = icmp.eq v5, v6
  br v7, b4, b5
b4:
  v8 = iconst.i64 1
  ret v8
b5:
  v9 = iconst.i8 3
  v10 = icmp.eq v5, v9
  br v10, b6, b7
b6:
  v11 = iconst.i64 2
  ret v11
b7:
  v12 = iconst.i64 0
  ret v12
)";
    let mut a64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a64), "arm64");
    // No UXTB (UBFM Wd, Wn, #0, #7: 0x53001C00 mask 0xFFFFFC00).
    assert_eq(elf_text_count(&a64, 0xFFFFFC00, 0x53001C00), 0);
}

// arm64: collective callee-saved pair opening allocates callee-saved pairs for multiple call-crossing
// values that individually sit below SAVE_COST, without saving extra callee-saved pairs for rare paths.
@test
fn arm64_collective_callee_saved_pairs_open_when_combined_gain_pays() {
    let lir = M"(lir ptr 8
sym @h fn global
sym @big fn global
fn @big
  sig (i64, i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64):
  v5 = iconst.i64 0
  v6 = icmp.eq v0, v5
  br v6, b3, b1
b1:
  v7 = icmp.eq v1, v5
  br v7, b3, b2
b2:
  v8 = call.i64 @h(v0) : (i64) -> i64
  v9 = add.i64 v8, v1
  v10 = call.i64 @h(v9) : (i64) -> i64
  v11 = add.i64 v10, v2
  v12 = call.i64 @h(v11) : (i64) -> i64
  v13 = add.i64 v12, v3
  v14 = call.i64 @h(v13) : (i64) -> i64
  v15 = add.i64 v14, v4
  v16 = add.i64 v15, v0
  v17 = add.i64 v16, v1
  v18 = add.i64 v17, v2
  v19 = add.i64 v18, v3
  ret v19
b3:
  ret v5
)";
    let mut a64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a64), "arm64");
    // Entry params v0..v4 cross calls: collective pair opening saves at least two callee-saved pairs
    // (STP x22, x21: 0xA90057F6 mask 0xFFC07FFF or pre-index 0xA98057F6 mask 0xFF807FFF).
    assert(elf_text_count(&a64, 0xFF007FFF, 0xA90057F6) >= 1, "opens x21/x22 pair");
    let mut x64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut x64), "x86_64");
}

// arm64: a narrow block parameter fed by `trunc.i8` of a wider `load.i32` (a `FOLD_VIEW` of a wider value)
// must NOT be marked clean above 8 bits, because bits 8..31 of the loaded word may be non-zero.
@test
fn arm64_narrow_block_param_from_truncated_wide_load_keeps_uxtb() {
    let lir = M"(lir ptr 8
sym @f fn global
fn @f
  sig (ptr, ptr, i8) -> i64
b0(v0: ptr, v1: ptr, v2: i8):
  br v2, b1, b2
b1:
  v3 = load.i32 v0 align 2
  v4 = trunc.i8 v3
  jmp b3(v4)
b2:
  v5 = load.i8 v1 align 0
  jmp b3(v5)
b3(v6: i8):
  v7 = iconst.i8 7
  v8 = icmp.eq v6, v7
  br v8, b4, b5
b4:
  v9 = iconst.i64 1
  ret v9
b5:
  v10 = iconst.i8 3
  v11 = icmp.eq v6, v10
  br v11, b6, b7
b6:
  v12 = iconst.i64 2
  ret v12
b7:
  v13 = iconst.i64 0
  ret v13
)";
    let mut a64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a64), "arm64");
    // Must still mask/zero-extend the narrow parameter (UXTB: 0x53001C00 mask 0xFFFFFC00, or AND Wd, Wn, #0xff).
    assert(
        elf_text_count(&a64, 0xFFFFFC00, 0x53001C00) >= 1 || elf_text_count(&a64, 0xFFFFFC00, 0x12001C00) >= 1,
        "truncated wide load must not skip 8-bit mask",
    );
}

// arm64: inline 72-byte memcpy at a large (>1008) or 8-byte aligned offset materializes base pointers
// into x16/x17 and emits 32-byte `ldp/stp q30, q31` pairs instead of falling back to single-Q copies.
@test
fn arm64_copy_mem_large_and_unaligned_offset_uses_qpair() {
    let lir = M"(lir ptr 8
sym @f fn global
fn @f
  sig (ptr) -> void
  slot s0 size 1120 align 3
  slot s1 size 80 align 3
b0(v0: ptr):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = ptradd v1+1032
  v4 = ptradd v2+8
  v5 = iconst.i64 72
  memcpy v4, v3, v5
  memcpy v0, v4, v5
  ret
)";
    let mut a64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a64), "arm64");
    // LDP q30, q31, [Xn, #imm]: 0xAD407C1E (mask 0xFFC07C1F) and STP q30, q31, [Xn, #imm]: 0xAD007C1E.
    assert(elf_text_count(&a64, 0xFFC07C1F, 0xAD407C1E) >= 2, "emits at least two ldp q30, q31");
    assert(elf_text_count(&a64, 0xFFC07C1F, 0xAD007C1E) >= 2, "emits at least two stp q30, q31");
}

// arm64: two selects on different conditions of the same `cmp wA, wB` separated by non-flag ALU
// (`lsl`, `orr`) reuse NZCV without re-emitting `cmp`, and 32-bit `csel wD` marks the result clean
// so `zext.i64` emits no redundant `mov wD, wS`.
@test
fn arm64_same_operand_cmp_reuses_nzcv_and_32bit_csel_is_clean() {
    let lir = M"(lir ptr 8
sym @f fn global
fn @f
  sig (i32, i32) -> i64
b0(v0: i32, v1: i32):
  v2 = icmp.ult v0, v1
  v3 = select.i32 v2, v0, v1
  v4 = zext.i64 v3
  v5 = iconst.i64 31
  v6 = shl.i64 v4, v5
  v7 = iconst.i64 -9223372036854775808
  v8 = or.i64 v6, v7
  v9 = icmp.ugt v0, v1
  v10 = select.i32 v9, v0, v1
  v11 = zext.i64 v10
  v12 = or.i64 v8, v11
  ret v12
)";
    let mut a64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a64), "arm64");
    // Only one 32-bit CMP reg (SUBS WZR, Wn, Wm: 0x6B00001F mask 0xFFE0FC1F).
    assert_eq(elf_text_count(&a64, 0xFFE0FC1F, 0x6B00001F), 1);
    // Two 32-bit CSEL (0x1A800000 mask 0xFFE00C00) and zero 32-bit MOV reg (ORR Wd, WZR, Wm: 0x2A0003E0 mask 0xFFE0FFE0).
    assert_eq(elf_text_count(&a64, 0xFFE00C00, 0x1A800000), 2);
    assert_eq(elf_text_count(&a64, 0xFFE0FFE0, 0x2A0003E0), 0);
}

// arm64: a `FOLD_CCMP` chain of 4 comparisons feeding a select must NOT multiply `own_need` by all
// leaf operands (since `conj_flags` unlocks each comparison before the next `ccmp`), so 8 live
// values across the chain stay in scratch registers with zero stack spills.
@test
fn arm64_conj_chain_own_need_does_not_starve_scratch_regs() {
    let lir = M"(lir ptr 8
sym @f fn global
fn @f
  sig (i64, i64, i64, i64, i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64, v6: i64, v7: i64):
  v8 = icmp.ult v0, v1
  v9 = icmp.ult v2, v3
  v10 = and.i8 v8, v9
  v11 = icmp.ult v4, v5
  v12 = and.i8 v10, v11
  v13 = icmp.ult v6, v7
  v14 = and.i8 v12, v13
  v15 = select.i64 v14, v0, v1
  v16 = add.i64 v15, v2
  v17 = add.i64 v16, v3
  v18 = add.i64 v17, v4
  v19 = add.i64 v18, v5
  v20 = add.i64 v19, v6
  v21 = add.i64 v20, v7
  ret v21
)";
    let mut a64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a64), "arm64");
    // Leaf function with 8 live values and 4-compare ccmp chain: zero stack frame (`sub sp, sp, #imm`: 0xD10003FF mask 0xFF8003FF).
    assert_eq(elf_text_count(&a64, 0xFF8003FF, 0xD10003FF), 0);
}

// arm64: loop-invariant `slotaddr` feeding indexed `ptradd` inside a loop is hoisted out of the loop
// (no `add xD, sp, #imm` inside the loop body), while a loop using only direct `[sp, #imm]` loads/stores
// keeps `slotaddr` rematerialized with zero `add xD, sp, #imm` instructions.
@test
fn arm64_loop_invariant_slotaddr_hoisted_for_indexed_access() {
    let indexed = M"(lir ptr 8
sym @indexed fn global
fn @indexed
  sig (i64, i64) -> i64
  slot s0 size 64 align 3
  slot s1 size 64 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = iconst.i64 0
  v5 = iconst.i64 8
  v6 = iconst.i64 1
  jmp b1(v4)
b1(v7: i64):
  v8 = icmp.ult v7, v5
  br v8, b2, b3
b2:
  v9 = add.i64 v7, v0
  v10 = ptradd v2, v7 * 8
  store v9, v10 align 3
  v11 = add.i64 v9, v1
  v12 = ptradd v3, v7 * 8
  store v11, v12 align 3
  v13 = add.i64 v7, v6
  jmp b1(v13)
b3:
  jmp b4(v4, v4)
b4(v14: i64, v15: i64):
  v16 = icmp.ult v14, v5
  br v16, b5, b6
b5:
  v17 = ptradd v2, v14 * 8
  v18 = load.i64 v17 align 3
  v19 = ptradd v3, v14 * 8
  v20 = load.i64 v19 align 3
  v21 = add.i64 v18, v20
  v22 = add.i64 v15, v21
  v23 = add.i64 v14, v6
  jmp b4(v23, v22)
b6:
  v24 = load.i64 v3+16 align 3
  v25 = add.i64 v15, v24
  ret v25
)";
    let mut a64 = Vector::<u8>::new();
    assert(object_of(indexed, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a64), "arm64");
    // Check `add xD, sp, #imm` (0x910003E0 mask 0xFF8003E0), ignoring `add x29, sp, #imm` (rd=29).
    let (off, sz) = elf_text(&a64);
    let mut sp_adds: u32 = 0;
    let mut back_from: usize = 0;
    let mut back_to: usize = 0;
    for w in 0..sz / 4 {
        let ins = le_at(&a64, off + w * 4, 4) as u32;
        if (ins & 0xFF8003E0) == 0x910003E0 && (ins & 31) != 29 {
            sp_adds += 1;
        }
        // Backward unconditional `b` (0x14000000 mask 0xFC000000 with negative imm26) or backward `b.cond`.
        if (ins & 0xFC000000) == 0x14000000 && (ins & 0x02000000) != 0 {
            let rel = (ins & 0x03FFFFFF | 0xFC000000) as i32;
            back_from = w;
            back_to = (w as i32 + rel) as usize;
            for lw in back_to..back_from + 1 {
                let lins = le_at(&a64, off + lw * 4, 4) as u32;
                assert(
                    !((lins & 0xFF8003E0) == 0x910003E0 && (lins & 31) != 29),
                    "no `add xD, sp, #imm` inside indexed loop",
                );
            }
        }
    }
    assert(back_from > back_to, "found backward loop branch");
    // Only the hoisted slot base(s) in b0 (at most 2, not 4+ repeated in the two loops).
    assert(sp_adds <= 2, "slotaddr hoisted once before loops");

    // Direct `[sp, #imm]` accesses inside a loop still fold with zero `add xD, sp, #imm`.
    let direct = M"(lir ptr 8
sym @direct fn global
fn @direct
  sig (i64) -> i64
  slot s0 size 16 align 3
  slot s1 size 16 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  store v0, v1 align 3
  store v0, v2 align 3
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3, v3)
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v0
  br v7, b2, b3
b2:
  v8 = load.i64 v1 align 3
  v9 = load.i64 v2 align 3
  v10 = add.i64 v8, v9
  v11 = add.i64 v6, v10
  store v11, v2 align 3
  v12 = add.i64 v5, v4
  jmp b1(v12, v11)
b3:
  ret v6
)";
    let mut da64 = Vector::<u8>::new();
    assert(object_of(direct, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut da64), "direct");
    let (doff, dsz) = elf_text(&da64);
    for w in 0..dsz / 4 {
        let ins = le_at(&da64, doff + w * 4, 4) as u32;
        assert(
            !((ins & 0xFF8003E0) == 0x910003E0 && (ins & 31) != 29),
            "direct [sp, #imm] loop emits zero add xD, sp, #imm",
        );
    }

    let drv = M"(#include <stdint.h>
int64_t indexed(int64_t, int64_t);
__attribute__((noinline)) void poison_stack(void) {
  volatile uint8_t buf[256];
  for (int i = 0; i < 256; i++) buf[i] = 0xCC;
}
int main(void) {
  poison_stack();
  // s0[i] = i + 3, s1[i] = i + 10; sum_{i=0..7}(2*i + 13) + s1[2] = (56 + 104) + 12 = 172
  if (indexed(3, 7) != 172) return 1;
  poison_stack();
  // s0[i] = i + 10, s1[i] = i + 15; sum(2*i + 25) + 17 = (56 + 200) + 17 = 273
  if (indexed(10, 5) != 273) return 2;
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(indexed, drv), 0);
    }
}

// Regalloc: an inner-loop invariant value evicts an idle outer CSR holder inside the hot inner loop
// instead of reloading from `[sp, #off]` on every iteration, and both outer and inner values stay exact.
@test
fn arm64_inner_loop_invariant_evicts_idle_outer_holder() {
    let lir = M"(lir ptr 8
sym @evict_inner fn global
sym @touch fn global ext
fn @evict_inner
  sig (i64, i64, i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64):
  v6 = add.i64 v0, v1
  v7 = add.i64 v1, v2
  v8 = add.i64 v2, v3
  v9 = add.i64 v3, v4
  v10 = add.i64 v4, v5
  v11 = add.i64 v5, v0
  v12 = xor.i64 v6, v7
  v13 = xor.i64 v8, v9
  v14 = xor.i64 v10, v11
  v15 = iconst.i64 0
  v16 = iconst.i64 1
  jmp b1(v15, v15)
b1(v17: i64, v18: i64):
  v19 = icmp.ult v17, v0
  br v19, b2, b6
b2:
  v20 = call.i64 @touch(v18) : (i64) -> i64
  v21 = add.i64 v20, v6
  v22 = add.i64 v21, v7
  v23 = add.i64 v22, v8
  v24 = add.i64 v23, v9
  v25 = add.i64 v24, v10
  v26 = add.i64 v25, v11
  v27 = add.i64 v26, v12
  v28 = add.i64 v27, v13
  jmp b3(v15, v28)
b3(v29: i64, v30: i64):
  v31 = icmp.ult v29, v1
  br v31, b4, b5
b4:
  v32 = call.i64 @touch(v30) : (i64) -> i64
  v33 = add.i64 v32, v14
  v34 = add.i64 v33, v14
  v35 = add.i64 v29, v16
  jmp b3(v35, v34)
b5:
  v36 = add.i64 v30, v6
  v37 = add.i64 v36, v7
  v38 = add.i64 v37, v8
  v39 = add.i64 v38, v9
  v40 = add.i64 v39, v10
  v41 = add.i64 v40, v11
  v42 = add.i64 v41, v12
  v43 = add.i64 v42, v13
  v44 = add.i64 v17, v16
  jmp b1(v44, v43)
b6:
  v45 = add.i64 v18, v14
  ret v45
)";
    let mut a64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a64), "arm64");
    let mut x64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut x64), "x86_64");
    // Locate the inner loop (contains `bl` followed closely by a backward `b`) and verify zero `[sp, #imm]`
    // 64-bit loads (`ldr xT, [sp, #imm]`: 0xF94003E0 mask 0xFFC003E0) inside the inner loop body.
    let (off, sz) = elf_text(&a64);
    let mut checked = false;
    for w in 0..sz / 4 {
        let ins = le_at(&a64, off + w * 4, 4) as u32;
        if (ins & 0xFC000000) == 0x14000000 && (ins & 0x02000000) != 0 {
            let rel = (ins & 0x03FFFFFF | 0xFC000000) as i32;
            let to = (w as i32 + rel) as usize;
            if w - to < 12 {
                let mut sp_loads: u32 = 0;
                for lw in to..w + 1 {
                    let lins = le_at(&a64, off + lw * 4, 4) as u32;
                    if (lins & 0xFFC003E0) == 0xF94003E0 {
                        sp_loads += 1;
                    }
                }
                assert_eq(sp_loads, 0);
                checked = true;
            }
        }
    }
    assert(checked, "checked inner loop body");

    let drv = M"(#include <stdint.h>
int64_t evict_inner(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t);
__attribute__((noinline)) int64_t touch(int64_t x) { return x + 1; }
__attribute__((noinline)) void poison_stack(void) {
  volatile uint8_t buf[256];
  for (int i = 0; i < 256; i++) buf[i] = 0xAA;
}
static int64_t ref(int64_t a, int64_t b, int64_t c, int64_t d, int64_t e, int64_t f) {
  int64_t v6 = a + b, v7 = b + c, v8 = c + d, v9 = d + e, v10 = e + f, v11 = f + a;
  int64_t v12 = v6 ^ v7, v13 = v8 ^ v9, v14 = v10 ^ v11;
  int64_t sum = v6 + v7 + v8 + v9 + v10 + v11 + v12 + v13;
  int64_t acc = 0;
  for (int64_t i = 0; i < a; i++) {
    acc = touch(acc) + sum;
    for (int64_t j = 0; j < b; j++) {
      acc = touch(acc) + v14 + v14;
    }
    acc += sum;
  }
  return acc + v14;
}
int main(void) {
  poison_stack();
  if (evict_inner(4, 5, 7, 11, 13, 17) != ref(4, 5, 7, 11, 13, 17)) return 1;
  poison_stack();
  if (evict_inner(0, 5, 1, 2, 3, 4) != ref(0, 5, 1, 2, 3, 4)) return 2;
  poison_stack();
  if (evict_inner(3, 0, 9, 8, 7, 6) != ref(3, 0, 9, 8, 7, 6)) return 3;
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// arm64: an `il::dispatch_of` chain at entry lowers to a zero-frame jump stub (`ldrb w16; cmp w16, #k;
// b.lo/b.ne +8; b target; b .base`) for both `C_UGE` and exact `C_EQ` levels, with `.base` merged past
// all stripped checks. Runs natively on arm64 across levels 0..=3.
@test
fn arm64_dispatch_stub_jumps_for_uge_and_eq() {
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
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "linux arm64 obj",
    );
    assert(holds_name(&obj, "pick.base"), "emits pick.base");
    // `b.lo #8` (`0x54000043`) for `C_UGE` and `b.ne #8` (`0x54000041`) for `C_EQ`.
    assert_eq(elf_text_count(&obj, 0xFFFFFFFF, 0x54000043), 1);
    assert_eq(elf_text_count(&obj, 0xFFFFFFFF, 0x54000041), 1);
    if !cli::has_cc() || tgt::host_isa() != tgt::axis_index("aarch64", true) {
        return;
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
    assert_eq(run_native_with(lir, drv, 0), 0);
}
