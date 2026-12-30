// Native backend tests for AArch64 MIR peepholes and compaction.
import tests::codegen::native_test::helpers as *;
import lir::ir as *;
import lir::parse as lparse;
import target::native as nat;
import target::table as tgt;
import target::a64 as a64;
import target::a64mir as a64mir;
import tests::cli_harness as cli;

// On arm64: `trunc.i8 (lshr.i64 x, 48)` used by both `zext.i64` and unsigned `icmp` emits one `ubfx`
// with no duplicate `uxtb`; `(x as u32 & 0x80000000) != 0` emits `tbnz w, #31`; and a 16-byte by-value
// aggregate param + return with consecutive chunk stores emits zero stack spills.
@test
fn arm64_ubfx_trunc_tbnz_bit31_and_agg_no_spill() {
    let lir = M"(lir ptr 8
sym @extract_and_cmp fn global
sym @test_bit31 fn global
sym @agg_remap fn global
fn @extract_and_cmp
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 48
  v2 = lshr.i64 v0, v1
  v3 = trunc.i8 v2
  v4 = iconst.i8 93
  v5 = zext.i64 v3
  v6 = icmp.uge v3, v4
  br v6, b1, b2
b1:
  v7 = iconst.i64 999
  ret v7
b2:
  v8 = iconst.i64 24
  v9 = mul.i64 v5, v8
  ret v9
fn @test_bit31
  sig (i64) -> i32
b0(v0: i64):
  v1 = trunc.i32 v0
  v2 = iconst.i32 -2147483648
  v3 = and.i32 v1, v2
  v4 = iconst.i32 0
  v5 = icmp.ne v3, v4
  br v5, b1, b2
b1:
  v6 = iconst.i32 1
  ret v6
b2:
  v7 = iconst.i32 0
  ret v7
fn @agg_remap
  layout l0 size 16 align 2 [0 i32, 4 i32, 8 i32, 12 i16, 14 i8, 15 i8]
  sig (l0) -> l0
b0(v0: ptr, v1: ptr):
  v2 = load.i64 v0 align 2
  v3 = load.i64 v0+8 align 2
  v4 = iconst.i64 48
  v5 = lshr.i64 v3, v4
  v6 = trunc.i8 v5
  v7 = zext.i64 v6
  v8 = add.i64 v2, v7
  store v8, v1 align 0
  store v3, v1+8 align 0
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "arm64 object",
    );
    // Scan emitted 32-bit arm64 instructions for `ubfx x_, x0, #48, #8`, `tbnz w0, #31`, no `uxtb`,
    // and no stack frame allocation (`sub sp, sp, #imm`) or `[sp]` spill (`str x_, [sp, #imm]`).
    let mut has_ubfx = false;
    let mut has_tbnz31 = false;
    let mut has_uxtb = false;
    let mut has_sub_sp = false;
    let mut has_str_sp = false;
    let mut off: usize = 0;
    while off + 4 <= obj.len() {
        let w = obj[off] as u32 | obj[off + 1] as u32 << 8 | obj[off + 2] as u32 << 16 | obj[off + 3] as u32 << 24;
        if (w & 0xFFFFFFE0) == 0xD370DC00 {
            has_ubfx = true;
        }
        if (w & 0xFFF8001F) == 0x37F80000 {
            has_tbnz31 = true;
        }
        if (w & 0xFFFFFC00) == 0x53001C00 {
            has_uxtb = true;
        }
        if (w & 0xFF0003FF) == 0xD10003FF {
            has_sub_sp = true;
        }
        if (w & 0xFFC003E0) == 0xF90003E0 {
            has_str_sp = true;
        }
        off += 4;
    }
    assert(has_ubfx, "expected ubfx x_, x0, #48, #8");
    assert(has_tbnz31, "expected tbnz w0, #31");
    assert(!has_uxtb, "unexpected uxtb");
    assert(!has_sub_sp, "unexpected sub sp");
    assert(!has_str_sp, "unexpected str to sp");
    // Cross-target object emission compatibility (x86-64 and wasm32).
    let mut xobj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut xobj),
        "x86_64 object",
    );
    let mut wobj = Vector::<u8>::new();
    let wlir = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&wlir, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut wobj),
        "wasm32 object",
    );
    let drv = M"(#include <stdint.h>
typedef struct { uint32_t a, b, c; uint16_t aux; uint8_t op, ty; } Inst;
uint64_t extract_and_cmp(uint64_t);
int32_t test_bit31(uint64_t);
Inst agg_remap(Inst);
int main(void) {
  static const uint64_t vs[4] = {0, 0x0005000080000000ULL, 0x005d000000000001ULL, 0xff2a0000800000ffULL};
  for (int i = 0; i < 4; i++) {
    uint8_t op = (uint8_t)(vs[i] >> 48);
    uint64_t want = op >= 93 ? 999 : (uint64_t)op * 24;
    if (extract_and_cmp(vs[i]) != want) return 1;
    if (test_bit31(vs[i]) != (((uint32_t)vs[i] & 0x80000000u) != 0)) return 2;
  }
  Inst in = {10, 20, 30, 40, 50, 60};
  Inst out = agg_remap(in);
  if (out.a != 60 || out.b != 20 || out.c != 30 || out.aux != 40 || out.op != 50 || out.ty != 60) return 3;
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// On arm64, zero-extending an `i8` value in place records `z8_mask` so a second unsigned use of
// the same value in the same block does not emit a duplicate `uxtb`.
@test
fn a64_zext_tracker_eliminates_duplicate_uxtb() {
    let lir = M"(lir ptr 8
sym @f fn global
fn @f
  sig (i8) -> i64
b0(v0: i8):
  v1 = iconst.i8 1
  v2 = sub.i8 v0, v1
  v3 = zext.i64 v2
  v4 = iconst.i8 32
  v5 = icmp.ult v2, v4
  v6 = zext.i64 v5
  v7 = iconst.i64 8
  v8 = shl.i64 v6, v7
  v9 = or.i64 v3, v8
  ret v9
)";
    let mut a64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a64), "arm64");
    let (off, sz) = elf_text(&a64);
    let mut uxtb_n: u32 = 0;
    for w in 0..sz / 4 {
        let ins = le_at(&a64, off + w * 4, 4) as u32;
        if (ins & 0xFFFFFC00) == 0x53001C00 {
            uxtb_n += 1;
        }
    }
    assert(uxtb_n <= 1, "at most one uxtb emitted");
    let drv = M"(#include <stdint.h>
int64_t f(uint8_t);
int main(void) {
  for (int x = 0; x < 256; x++) {
    uint8_t d = (uint8_t)(x - 1);
    int64_t want = (int64_t)d | ((int64_t)(d < 32) << 8);
    if (f((uint8_t)x) != want) return 1 + x;
  }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// On arm64, `zbits[32]` tracks exact zero-extended widths across `ldrh`, `lsr`, `and`, `cset`, and
// 32-bit ALU ops to elide redundant `uxtb`/`uxth`/`mov w, w`, while never misclassifying signed
// loads (`ldrsb`/`ldrsh`/`ldrsw`) as zero-extended.
@test
fn a64_zbits_elides_redundant_uxth_and_mov_w_and_keeps_signed_loads() {
    let lir = M"(lir ptr 8
sym @uxth_dup fn global
sym @add32_zext fn global
sym @signed_loads fn global
fn @uxth_dup
  sig (i16) -> i64
b0(v0: i16):
  v1 = iconst.i16 3
  v2 = add.i16 v0, v1
  v3 = zext.i64 v2
  v4 = iconst.i16 100
  v5 = icmp.ult v2, v4
  v6 = zext.i64 v5
  v7 = iconst.i64 16
  v8 = shl.i64 v6, v7
  v9 = or.i64 v3, v8
  ret v9
fn @add32_zext
  sig (i32, i32) -> i64
b0(v0: i32, v1: i32):
  v2 = add.i32 v0, v1
  v3 = zext.i64 v2
  ret v3
fn @signed_loads
  sig (ptr, ptr, ptr) -> i64
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.i8 v0 align 1
  v4 = sext.i64 v3
  v5 = trunc.i8 v4
  v6 = zext.i64 v5
  v7 = load.i16 v1 align 2
  v8 = sext.i64 v7
  v9 = trunc.i16 v8
  v10 = zext.i64 v9
  v11 = load.i32 v2 align 4
  v12 = sext.i64 v11
  v13 = trunc.i32 v12
  v14 = zext.i64 v13
  v15 = add.i64 v6, v10
  v16 = add.i64 v15, v14
  ret v16
)";
    let mut a64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a64), "arm64");
    let (off, sz) = elf_text(&a64);
    let mut uxth_n: u32 = 0;
    let mut self_movw_n: u32 = 0;
    for w in 0..sz / 4 {
        let ins = le_at(&a64, off + w * 4, 4) as u32;
        if (ins & 0xFFFFFC00) == 0x53003C00 {
            uxth_n += 1;
        }
        if (ins & 0xFFE0FFE0) == 0x2A0003E0 && (ins & 31) == (ins >> 16 & 31) {
            self_movw_n += 1;
        }
    }
    // `uxth_dup` needs at most 1 `uxth` (`signed_loads` may emit 1 for the trunc-after-sext), and
    // `add32_zext` must emit zero redundant self `mov wR, wR`.
    assert(uxth_n <= 2, "redundant uxth elided");
    assert_eq(self_movw_n, 0);

    let drv = M"(#include <stdint.h>
int64_t uxth_dup(uint16_t);
int64_t add32_zext(uint32_t, uint32_t);
int64_t signed_loads(int8_t *, int16_t *, int32_t *);
int main(void) {
  uint16_t xs[] = {0, 1, 96, 97, 100, 65533, 65535};
  for (int i = 0; i < 7; i++) {
    uint16_t d = (uint16_t)(xs[i] + 3);
    int64_t want = (int64_t)d | ((int64_t)(d < 100) << 16);
    if (uxth_dup(xs[i]) != want) return 1 + i;
  }
  if (add32_zext(0xFFFFFFFEu, 5u) != 3) return 20;
  if (add32_zext(0x80000000u, 0x80000000u) != 0) return 21;
  if (add32_zext(0x7FFFFFFFu, 0x80000000u) != 0xFFFFFFFFLL) return 22;
  int8_t b = -1;
  int16_t h = -2;
  int32_t w = -3;
  int64_t got = signed_loads(&b, &h, &w);
  int64_t want = (int64_t)(uint8_t)b + (int64_t)(uint16_t)h + (int64_t)(uint32_t)w;
  if (got != want) return 30;
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// On arm64, adjacent stack-slot stores/loads (such as spills/reloads at `[sp, #off]`) are paired
// by the post-ISel peephole into `stp`/`ldp` signed-offset instructions.
@test
fn a64_peephole_pairs_sp_spills_and_reloads_into_stp_ldp() {
    let lir = M"(lir ptr 8
sym @sink fn global ext
sym @pair_sp fn global
fn @pair_sp
  sig (i64, i64, i64, i64, f64, f64) -> i64
  slot s0 size 48 align 4
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: f64, v5: f64):
  v6 = slotaddr s0
  store v0, v6 align 3
  store v1, v6+8 align 3
  store v2, v6+16 align 3
  store v3, v6+24 align 3
  store v4, v6+32 align 3
  store v5, v6+40 align 3
  v7 = call.i64 @sink(v6) : (ptr) -> i64
  v8 = load.i64 v6 align 3
  v9 = load.i64 v6+8 align 3
  v10 = load.i64 v6+16 align 3
  v11 = load.i64 v6+24 align 3
  v12 = load.f64 v6+32 align 3
  v13 = load.f64 v6+40 align 3
  v14 = add.i64 v8, v9
  v15 = add.i64 v10, v11
  v16 = add.i64 v14, v15
  v17 = fadd.f64 v12, v13
  v18 = fptosi.i64 v17
  v19 = add.i64 v16, v18
  v20 = add.i64 v19, v7
  ret v20
)";
    let mut a64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a64), "arm64");
    let (off, sz) = elf_text(&a64);
    let mut stp_sp_x: u32 = 0;
    let mut ldp_sp_x: u32 = 0;
    let mut stp_sp_d: u32 = 0;
    let mut ldp_sp_d: u32 = 0;
    for w in 0..sz / 4 {
        let ins = le_at(&a64, off + w * 4, 4) as u32;
        if (ins & 0xFFC003E0) == 0xA90003E0 {
            stp_sp_x += 1;
        }
        if (ins & 0xFFC003E0) == 0xA94003E0 {
            ldp_sp_x += 1;
        }
        if (ins & 0xFFC003E0) == 0x6D0003E0 {
            stp_sp_d += 1;
        }
        if (ins & 0xFFC003E0) == 0x6D4003E0 {
            ldp_sp_d += 1;
        }
    }
    assert(stp_sp_x >= 2, "64-bit GP spills paired into stp [sp]");
    assert(ldp_sp_x >= 2, "64-bit GP reloads paired into ldp [sp]");
    assert(stp_sp_d >= 1, "64-bit FP spills paired into stp d, [sp]");
    assert(ldp_sp_d >= 1, "64-bit FP reloads paired into ldp d, [sp]");

    let drv = M"(#include <stdint.h>
int64_t pair_sp(int64_t, int64_t, int64_t, int64_t, double, double);
__attribute__((noinline)) int64_t sink(int64_t *p) {
  return p[0] + p[1] * 2 + p[2] * 3 + p[3] * 4;
}
int main(void) {
  int64_t r = pair_sp(10, 20, 30, 40, 1.5, 2.5);
  int64_t want = (10 + 40 + 90 + 160) + (10 + 20 + 30 + 40) + 4;
  return r == want ? 0 : 1;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }

    // Also verify register-allocator stack spills/reloads across a call (which LIR `pair_next`
    // cannot see) are paired into `stp`/`ldp [sp, #off]` by the post-ISel peephole.
    let spill_lir = M"(lir ptr 8
sym @noop fn global ext
sym @noop8 fn global ext
sym @spill_call fn global
fn @spill_call
  sig (i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = add.i64 v0, v1
  v5 = add.i64 v1, v2
  v6 = add.i64 v2, v3
  v7 = add.i64 v3, v0
  v8 = sub.i64 v0, v1
  v9 = sub.i64 v1, v2
  v10 = sub.i64 v2, v3
  v11 = sub.i64 v3, v0
  v12 = xor.i64 v0, v2
  v13 = xor.i64 v1, v3
  v14 = add.i64 v4, v6
  v15 = add.i64 v5, v7
  v16 = add.i64 v8, v10
  v17 = add.i64 v9, v11
  v18 = call.i64 @noop(v0) : (i64) -> i64
  v19 = call.i64 @noop8(v10, v11, v12, v13, v14, v15, v16, v17) : (i64, i64, i64, i64, i64, i64, i64, i64) -> i64
  v20 = add.i64 v18, v19
  v21 = add.i64 v20, v4
  v22 = add.i64 v21, v5
  v23 = add.i64 v22, v6
  v24 = add.i64 v23, v7
  v25 = add.i64 v24, v8
  v26 = add.i64 v25, v9
  ret v26
)";
    let mut sp_obj = Vector::<u8>::new();
    assert(
        object_of(spill_lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut sp_obj),
        "arm64 spill",
    );
    let (soff, ssz) = elf_text(&sp_obj);
    // Count signed-offset `stp`/`ldp [sp, #off]` excluding CSR saves/restores (`rt >= 19`).
    let mut body_stp: u32 = 0;
    let mut body_ldp: u32 = 0;
    for w in 0..ssz / 4 {
        let ins = le_at(&sp_obj, soff + w * 4, 4) as u32;
        let rt = ins & 31;
        if (ins & 0xFFC003E0) == 0xA90003E0 && rt < 19 {
            body_stp += 1;
        }
        if (ins & 0xFFC003E0) == 0xA94003E0 && rt < 19 {
            body_ldp += 1;
        }
    }
    assert(body_stp >= 1, "regalloc spills paired into stp [sp]");
    assert(body_ldp >= 1, "regalloc reloads paired into ldp [sp]");
    let spill_drv = M"(#include <stdint.h>
int64_t spill_call(int64_t, int64_t, int64_t, int64_t);
__attribute__((noinline)) int64_t noop(int64_t x) { return x * 5 + 3; }
__attribute__((noinline)) int64_t noop8(int64_t a, int64_t b, int64_t c, int64_t d, int64_t e, int64_t f, int64_t g, int64_t h) {
  return a + b * 2 + c * 3 + d * 4 + e * 5 + f * 6 + g * 7 + h * 8;
}
int main(void) {
  int64_t a = 11, b = 23, c = 37, d = 53;
  int64_t v4 = a + b, v5 = b + c, v6 = c + d, v7 = d + a;
  int64_t v8 = a - b, v9 = b - c, v10 = c - d, v11 = d - a;
  int64_t v12 = a ^ c, v13 = b ^ d;
  int64_t v14 = v4 + v6, v15 = v5 + v7, v16 = v8 + v10, v17 = v9 + v11;
  int64_t want = noop(a) + noop8(v10, v11, v12, v13, v14, v15, v16, v17) + v4 + v5 + v6 + v7 + v8 + v9;
  return spill_call(a, b, c, d) == want ? 0 : 1;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(spill_lir, spill_drv), 0);
        assert_eq(run_wasm(spill_lir, spill_drv), 0);
    }
}

// On arm64, load-after-store forwarding eliminates `str`+`ldr` to the same non-volatile address,
// preserves zero-extension semantics for dirty `strb`->`ldrb` and `strh`->`ldrh`, and never
// forwards across `volatile` memory operations.
@test
fn a64_peephole_forwards_load_after_store_and_preserves_volatile() {
    let lir = M"(lir ptr 8
sym @fwd_i64 fn global
sym @fwd_i8 fn global
sym @fwd_i16 fn global
sym @vol_no_fwd fn global
fn @fwd_i64
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  store v1, v0 align 8
  v2 = load.i64 v0 align 8
  ret v2
fn @fwd_i8
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = trunc.i8 v1
  store v2, v0 align 1
  v3 = load.i8 v0 align 1
  v4 = zext.i64 v3
  ret v4
fn @fwd_i16
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = trunc.i16 v1
  store v2, v0 align 2
  v3 = load.i16 v0 align 2
  v4 = zext.i64 v3
  ret v4
fn @vol_no_fwd
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  store v1, v0 align 8 volatile
  v2 = load.i64 v0 align 8 volatile
  ret v2
)";
    let mut a64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a64), "arm64");
    let (off, sz) = elf_text(&a64);
    let mut ldr_x: u32 = 0;
    let mut ldr_b: u32 = 0;
    let mut ldr_h: u32 = 0;
    for w in 0..sz / 4 {
        let ins = le_at(&a64, off + w * 4, 4) as u32;
        if (ins & 0xFFC00000) == 0xF9400000 {
            ldr_x += 1;
        }
        if (ins & 0xFFC00000) == 0x39400000 {
            ldr_b += 1;
        }
        if (ins & 0xFFC00000) == 0x79400000 {
            ldr_h += 1;
        }
    }
    // `fwd_i64` forwards `str x`->`ldr x`, leaving only `vol_no_fwd`'s volatile `ldr x` (1 total).
    // `fwd_i8` and `fwd_i16` forward to `uxtb`/`uxth`, leaving 0 `ldrb` and 0 `ldrh`.
    assert_eq(ldr_x, 1);
    assert_eq(ldr_b, 0);
    assert_eq(ldr_h, 0);

    let drv = M"(#include <stdint.h>
int64_t fwd_i64(int64_t *, int64_t);
int64_t fwd_i8(uint8_t *, int64_t);
int64_t fwd_i16(uint16_t *, int64_t);
int64_t vol_no_fwd(int64_t *, int64_t);
int main(void) {
  int64_t q = 0;
  if (fwd_i64(&q, 0x123456789ABCDEF0LL) != 0x123456789ABCDEF0LL || q != 0x123456789ABCDEF0LL) return 1;
  uint8_t b = 0;
  for (int i = 0; i < 256; i++) {
    int64_t dirty = (int64_t)0xDEADBEEF00000000ULL | (int64_t)(0xAB00 | i);
    if (fwd_i8(&b, dirty) != i || b != (uint8_t)i) return 10 + i;
  }
  uint16_t h = 0;
  int64_t d16 = (int64_t)0xCAFEBABE1234ABCDULL;
  if (fwd_i16(&h, d16) != 0xABCD || h != 0xABCD) return 2;
  int64_t v = 0;
  if (vol_no_fwd(&v, 99) != 99 || v != 99) return 3;
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// On arm64, the post-ISel peephole eliminates redundant self-moves (`mov xR, xR` and clean
// `mov wR, wR`) while preserving semantics across register shuffles.
@test
fn a64_peephole_eliminates_redundant_movs() {
    let lir = M"(lir ptr 8
sym @rot_mov fn global
fn @rot_mov
  sig (i64, i64, i32) -> i64
  slot s0 size 16 align 3
b0(v0: i64, v1: i64, v2: i32):
  v3 = slotaddr s0
  store v0, v3 align 3
  v4 = load.i64 v3 align 3
  v5 = add.i32 v2, v2
  v6 = zext.i64 v5
  v7 = add.i64 v4, v1
  v8 = add.i64 v7, v6
  ret v8
)";
    let mut a64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a64), "arm64");
    let (off, sz) = elf_text(&a64);
    let mut self_mov: u32 = 0;
    for w in 0..sz / 4 {
        let ins = le_at(&a64, off + w * 4, 4) as u32;
        if ((ins & 0xFFE0FFE0) == 0xAA0003E0 || (ins & 0xFFE0FFE0) == 0x2A0003E0) && (ins & 31) == (ins >> 16 & 31) {
            self_mov += 1;
        }
    }
    assert_eq(self_mov, 0);

    let drv = M"(#include <stdint.h>
int64_t rot_mov(int64_t, int64_t, uint32_t);
int main(void) {
  if (rot_mov(100, 23, 0x80000005u) != 133) return 1;
  if (rot_mov(-50, 70, 7) != 34) return 2;
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// On arm64, compacting instructions in the post-ISel peephole keeps every branch target, jump
// table `adr` offset, internal `memcpy` branch, relocation (`R_BRANCH26`, `R_PAGE21`/`R_PAGEOFF12`),
// and DWARF line table monotonic and valid.
@test
fn a64_peephole_compaction_preserves_branches_relocs_jumptable_and_lines() {
    let lir = M"(lir ptr 8
sym @gdata data global
sym @helper fn global ext
sym @compact_all fn global
data @gdata size 8 align 3 bytes 0700000000000000
fn @compact_all
  sig (i32, i64, ptr, ptr, i64) -> i64
  slot s0 size 32 align 4
b0(v0: i32, v1: i64, v2: ptr, v3: ptr, v4: i64):
  v5 = slotaddr s0
  store v1, v5 align 3
  v6 = load.i64 v5 align 3
  store v6, v5+8 align 3
  v7 = load.i64 v5+8 align 3
  memcpy v2, v3, v4
  v8 = symaddr @gdata
  v9 = load.i64 v8 align 3
  v10 = add.i64 v7, v9
  v11 = call.i64 @helper(v10) : (i64) -> i64
  switch v0 [0 -> b1, 1 -> b2, 2 -> b3, 3 -> b4, 4 -> b5, 5 -> b6] else b7
b1:
  v12 = iconst.i64 11
  jmp b8(v12)
b2:
  v13 = iconst.i64 22
  jmp b8(v13)
b3:
  v14 = iconst.i64 33
  jmp b8(v14)
b4:
  v15 = iconst.i64 44
  jmp b8(v15)
b5:
  v16 = iconst.i64 55
  jmp b8(v16)
b6:
  v17 = iconst.i64 66
  jmp b8(v17)
b7:
  v18 = iconst.i64 77
  jmp b8(v18)
b8(v19: i64):
  v20 = add.i64 v11, v19
  ret v20
)";
    // Also exercise debug line-table remapping (`p.debug = true`) on the same compacted body.
    let mut err = String::new();
    let mut pkg = lparse::parse(lir, &mut err).unwrap();
    pkg.debug = true;
    let fid = pkg.add_file("compact.spc");
    for d in 0..pkg.bodies.len() {
        let b = pkg.bodies.index_mut(d);
        b.lines.push(Loc { file: fid, line: 0, col: 0 });
        for i in 0..b.insts.len() {
            b.lines.push(Loc { file: fid, line: (i + 1) as u32, col: 1 });
            b.locs[i] = (i + 1) as u32;
        }
    }
    let os = tgt::axis_index("linux", false);
    let isa = tgt::axis_index("aarch64", true);
    assert(nat::prepare(&mut pkg, os, isa, &mut err), err.as_str());
    let mut fs_ = Vector::<u32>::new();
    let mut ds = Vector::<u32>::new();
    for i in 0..pkg.syms.len() {
        let s = pkg.syms[i];
        if s.def != NONE {
            if s.kind == SK_FUNC {
                fs_.push(i as u32);
            } else {
                ds.push(i as u32);
            }
        }
    }
    let mut a64 = Vector::<u8>::new();
    assert(nat::object(&pkg, os, isa, fs_[0..fs_.len()], ds[0..ds.len()], "", &mut a64, &mut err), err.as_str());
    assert(a64.len() > 0, "debug object emitted");

    let drv = M"(#include <stdint.h>
#include <string.h>
int64_t compact_all(int32_t, int64_t, void *, const void *, int64_t);
__attribute__((noinline)) int64_t helper(int64_t x) { return x * 2; }
int main(void) {
  uint8_t src[80], dst[80];
  for (int i = 0; i < 80; i++) { src[i] = (uint8_t)(i * 3 + 1); dst[i] = 0; }
  int64_t want_tag[7] = {11, 22, 33, 44, 55, 66, 77};
  int64_t lens[7] = {0, 3, 15, 24, 48, 72, 80};
  for (int c = 0; c < 7; c++) {
    memset(dst, 0, sizeof(dst));
    int64_t r = compact_all(c, 100 + c, dst, src, lens[c]);
    int64_t want = (100 + c + 7) * 2 + want_tag[c];
    if (r != want) return 1 + c;
    if (memcmp(dst, src, (size_t)lens[c]) != 0) return 20 + c;
  }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// Direct unit tests for ARM64 MIR Pass 2C: `cset` + `cbz`/`cbnz` fusion (with register-liveness
// gated `cset` deletion and NZCV-clobber guard) and `sub` + `cbnz`/`cbz` -> `subs` + `b.ne`/`b.eq`
// macro-op fusion (with NZCV-liveness safety guard).
@test
fn a64_mir_cset_cbz_and_sub_cbnz_peephole() {
    let mut buf = a64mir::MirBuf::new();
    let mut out = Vector::<u32>::new();
    let mut remap = Vector::<u32>::new();

    // Case 1: `cmp x0, x1; cset w9, eq; cbz w9, +12; mov w0, #1; ret; mov w0, #2; ret`
    // `w9` is dead at both `ret` sites -> `cset` is deleted and `cbz` becomes `b.ne`.
    let code1: [u32; 7] = [
        a64::addsub_reg(true, 1, true, a64::ZR, 0, 1, 0, 0),
        a64::cset(false, 9, a64::EQ),
        a64::cbz(false, false, 9, 12),
        a64::movw(false, 2, 0, 1, 0),
        a64::RET,
        a64::movw(false, 2, 0, 2, 0),
        a64::RET,
    ];
    let fl1: [u8; 7] = [0, 0, 2, 0, 2, 1, 2];
    remap.resize_default(8);
    buf.fix_tgt.truncate(0);
    assert(a64mir::optimize(&mut buf, code1[0..7], fl1[0..7], &mut out, &mut remap), "case 1 fused");
    assert_eq(out.len(), 6);
    assert_eq(out[1] & 0xFF00001F, 0x54000000 | a64::NE);

    // Case 2: `cset w9, lt; cbnz w9, +12; ...; mov w0, w9; ret` -> `w9` is LIVE at target:
    // `cbnz` still becomes `b.lt`, while `cset w9, lt` MUST be kept.
    let code2: [u32; 7] = [
        a64::addsub_reg(true, 1, true, a64::ZR, 0, 1, 0, 0),
        a64::cset(false, 9, a64::LT),
        a64::cbz(false, true, 9, 12),
        a64::movw(false, 2, 0, 0, 0),
        a64::RET,
        a64::mov_reg(false, 0, 9),
        a64::RET,
    ];
    let fl2: [u8; 7] = [0, 0, 2, 0, 2, 1, 2];
    remap.resize_default(8);
    assert(a64mir::optimize(&mut buf, code2[0..7], fl2[0..7], &mut out, &mut remap), "case 2 rewrites branch");
    assert_eq(out.len(), 7);
    assert_eq(out[1], code2[1]);
    assert_eq(out[2] & 0xFF00001F, 0x54000000 | a64::LT);

    // Case 3: NZCV overwritten between `cset w9, eq` and `cbz w9` -> MUST NOT fuse.
    let code3: [u32; 8] = [
        a64::addsub_reg(true, 1, true, a64::ZR, 0, 1, 0, 0),
        a64::cset(false, 9, a64::EQ),
        a64::addsub_reg(true, 1, true, a64::ZR, 2, 3, 0, 0),
        a64::cbz(false, false, 9, 12),
        a64::movw(false, 2, 0, 1, 0),
        a64::RET,
        a64::movw(false, 2, 0, 2, 0),
        a64::RET,
    ];
    let fl3: [u8; 8] = [0, 0, 0, 2, 0, 2, 1, 2];
    remap.resize_default(9);
    let c3 = a64mir::optimize(&mut buf, code3[0..8], fl3[0..8], &mut out, &mut remap);
    if c3 {
        // Even if dead-flag elim removed the unused `cmp x2, x3`? No, Pass 1B sees `cbz` is not WFLAGS.
        // Either way, `cbz` must remain a `cbz` (or if `cmp x2, x3` stayed, untouched).
        let mut saw_cbz = false;
        for i in 0..out.len() {
            saw_cbz = saw_cbz || (out[i] & 0x7E000000) == 0x34000000;
        }
        assert(saw_cbz, "cbz preserved when flags clobbered");
    }

    // Case 4: `sub w9, w9, #1; cbnz w9, -4; mov w0, #0; ret` (NZCV dead) -> `subs` + `b.ne`.
    let code4: [u32; 4] = [
        a64::sub_imm(false, 9, 9, 1),
        a64::cbz(false, true, 9, -4),
        a64::movw(false, 2, 0, 0, 0),
        a64::RET,
    ];
    let fl4: [u8; 4] = [1, 2, 0, 2];
    remap.resize_default(5);
    assert(a64mir::optimize(&mut buf, code4[0..4], fl4[0..4], &mut out, &mut remap), "case 4 upgraded");
    assert_eq(out.len(), 4);
    assert((out[0] & 0x20000000) != 0, "sub upgraded to subs");
    assert_eq(out[1] & 0xFF00001F, 0x54000000 | a64::NE);

    // Case 5: `cmp w0, w1; sub w9, w9, #1; cbz w9, +12; cset w0, lt; ret; mov w0, #0; ret`
    // NZCV is LIVE on fallthrough (`cset w0, lt`) -> `sub` MUST NOT be upgraded to `subs`.
    let code5: [u32; 7] = [
        a64::addsub_reg(false, 1, true, a64::ZR, 0, 1, 0, 0),
        a64::sub_imm(false, 9, 9, 1),
        a64::cbz(false, false, 9, 12),
        a64::cset(false, 0, a64::LT),
        a64::RET,
        a64::movw(false, 2, 0, 0, 0),
        a64::RET,
    ];
    let fl5: [u8; 7] = [0, 0, 2, 0, 2, 1, 2];
    remap.resize_default(8);
    assert(!a64mir::optimize(&mut buf, code5[0..7], fl5[0..7], &mut out, &mut remap), "case 5 keeps live NZCV");
}

// End-to-end ARM64 codegen & runtime test for pointer `FOLD_CCMP` chains, live `cset` + `b.cond`
// flag reuse, `sub` + `cbnz` -> `subs` + `b.ne` countdown loops, and value preservation across a
// cold call inside a high-register-pressure loop.
@test
fn a64_ptr_ccmp_sub_cbnz_and_cold_loop_run() {
    let lir_ccmp = M"(lir ptr 8
sym @ptr_or_branch fn global
fn @ptr_or_branch
  sig (ptr, ptr) -> i64
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 0
  v3 = inttoptr.ptr v2
  v4 = icmp.ne v0, v3
  v5 = icmp.ne v1, v3
  v6 = or.i8 v4, v5
  br v6, b1, b2
b1:
  v7 = iconst.i64 11
  ret v7
b2:
  v8 = iconst.i64 22
  ret v8
)";
    let mut a64_obj = Vector::<u8>::new();
    let linux = tgt::axis_index("linux", false);
    let aarch64 = tgt::axis_index("aarch64", true);
    assert(object_of(lir_ccmp, linux, aarch64, TAIL, &mut a64_obj), "ptr_or_branch a64 object");
    // Must emit `ccmp` (`(w & 0x1FE00410) == 0x1A400000`) and ZERO `cset` (`(w & 0x7FFF0FE0) == 0x1A9F07E0`).
    assert(elf_text_count(&a64_obj, 0x1FE00410, 0x1A400000) >= 1, "ptr || ptr emits ccmp");
    assert_eq(elf_text_count(&a64_obj, 0x7FFF0FE0, 0x1A9F07E0), 0);

    let lir_sub = M"(lir ptr 8
sym @sub_countdown fn global
fn @sub_countdown
  sig (i32) -> i64
b0(v0: i32):
  v1 = iconst.i64 0
  jmp b1(v0, v1)
b1(v2: i32, v3: i64):
  v4 = iconst.i32 1
  v5 = sub.i32 v2, v4
  v6 = zext.i64 v5
  v7 = add.i64 v3, v6
  v8 = iconst.i32 0
  v9 = icmp.ne v5, v8
  br v9, b1(v5, v7), b2
b2:
  ret v7
)";
    let mut sub_obj = Vector::<u8>::new();
    assert(object_of(lir_sub, linux, aarch64, TAIL, &mut sub_obj), "sub_countdown a64 object");
    // Release MIR upgrades `sub w, w, #1; cbnz w` to `subs w, w, #1; b.ne` (zero `cbnz`).
    assert_eq(elf_text_count(&sub_obj, 0x7F000000, 0x35000000), 0);
    assert(elf_text_count(&sub_obj, 0x7F800000, 0x71000000) >= 1, "subs immediate present");

    let lir = M"(lir ptr 8
sym @cold_bump fn global
sym @ptr_or_branch fn global
sym @cset_live_branch fn global
sym @sub_countdown fn global
sym @cold_loop_preserve fn global
fn @ptr_or_branch
  sig (ptr, ptr) -> i64
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 0
  v3 = inttoptr.ptr v2
  v4 = icmp.ne v0, v3
  v5 = icmp.ne v1, v3
  v6 = or.i8 v4, v5
  br v6, b1, b2
b1:
  v7 = iconst.i64 11
  ret v7
b2:
  v8 = iconst.i64 22
  ret v8
fn @cset_live_branch
  sig (i64, i64, ptr) -> i64
b0(v0: i64, v1: i64, v2: ptr):
  v3 = icmp.eq v0, v1
  store v3, v2 align 0
  br v3, b1, b2
b1:
  v4 = iconst.i64 100
  ret v4
b2:
  v5 = iconst.i64 200
  ret v5
fn @sub_countdown
  sig (i32) -> i64
b0(v0: i32):
  v1 = iconst.i64 0
  jmp b1(v0, v1)
b1(v2: i32, v3: i64):
  v4 = iconst.i32 1
  v5 = sub.i32 v2, v4
  v6 = zext.i64 v5
  v7 = add.i64 v3, v6
  v8 = iconst.i32 0
  v9 = icmp.ne v5, v8
  br v9, b1(v5, v7), b2
b2:
  ret v7
fn @cold_loop_preserve
  sig (i64, i64, i64, i64, i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64, v6: i64, v7: i64):
  v8 = iconst.i64 0
  jmp b1(v8, v8)
b1(v9: i64, v10: i64):
  v11 = icmp.ult v9, v0
  br v11, b2, b5
b2:
  v12 = icmp.eq v9, v7
  br v12, b3, b4(v10)
b3: cold
  v13 = call.i64 @cold_bump(v9, v1) : (i64, i64) -> i64
  v14 = add.i64 v10, v13
  jmp b4(v14)
b4(v15: i64):
  v16 = add.i64 v15, v1
  v17 = add.i64 v16, v2
  v18 = add.i64 v17, v3
  v19 = add.i64 v18, v4
  v20 = add.i64 v19, v5
  v21 = add.i64 v20, v6
  v22 = iconst.i64 1
  v23 = add.i64 v9, v22
  jmp b1(v23, v21)
b5:
  ret v10
)";
    let drv = M"(#include <stdint.h>
int64_t cold_bump(int64_t i, int64_t a0) { return i * 100 + a0 * 7 + 3; }
int64_t ptr_or_branch(void *p, void *q);
int64_t cset_live_branch(int64_t a, int64_t b, uint8_t *out);
int64_t sub_countdown(uint32_t n);
int64_t cold_loop_preserve(int64_t n, int64_t a0, int64_t a1, int64_t a2, int64_t a3, int64_t a4, int64_t a5, int64_t trig);
int main(void) {
  int x = 0;
  if (ptr_or_branch(0, 0) != 22) return 1;
  if (ptr_or_branch(&x, 0) != 11) return 2;
  if (ptr_or_branch(0, &x) != 11) return 3;
  if (ptr_or_branch(&x, &x) != 11) return 4;
  uint8_t flag = 99;
  if (cset_live_branch(42, 42, &flag) != 100 || flag != 1) return 5;
  if (cset_live_branch(42, 43, &flag) != 200 || flag != 0) return 6;
  if (sub_countdown(1) != 0) return 7;
  if (sub_countdown(10) != 45) return 8;
  int64_t base = 10 * (1 + 2 + 3 + 4 + 5 + 6);
  if (cold_loop_preserve(10, 1, 2, 3, 4, 5, 6, -1) != base) return 9;
  if (cold_loop_preserve(10, 1, 2, 3, 4, 5, 6, 4) != base + cold_bump(4, 1)) return 10;
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native_with(lir, drv, TAIL), 0);
    }
}

// `ccmn_imm` encodes ARM64 `CCMN (immediate)` and `FOLD_CCMP` uses it for negative constants (-31..-1)
// across both signed and unsigned/equality 32-bit and 64-bit comparisons.
@test
fn a64_ccmn_imm_negative_constants() {
    // Direct encoding check: `ccmn w12, #1, #4, ne` and `ccmn x5, #31, #2, lt`.
    assert_eq(a64::ccmn_imm(false, 12, 1, 4, a64::NE), 0x3A411984u32);
    assert_eq(a64::ccmn_imm(true, 5, 31, 2, a64::LT), 0xBA5FB8A2u32);

    let lir = M"(lir ptr 8
sym @and32_m1 fn global
sym @or32_m1 fn global
sym @and32_m31 fn global
sym @and64_m1 fn global
sym @or64_m31 fn global
sym @all32_m1 fn global
sym @all32_m31 fn global
sym @all64_m1 fn global
sym @all64_m31 fn global
fn @and32_m1
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 2
  v3 = and.i32 v0, v2
  v4 = iconst.i32 0
  v5 = icmp.ne v3, v4
  v6 = iconst.i32 4294967295
  v7 = icmp.ne v1, v6
  v8 = and.i8 v5, v7
  v9 = zext.i32 v8
  ret v9
fn @or32_m1
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = icmp.eq v0, v2
  v4 = iconst.i32 4294967295
  v5 = icmp.eq v1, v4
  v6 = or.i8 v3, v5
  v7 = zext.i32 v6
  ret v7
fn @and32_m31
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = icmp.ne v0, v2
  v4 = iconst.i32 4294967265
  v5 = icmp.ult v1, v4
  v6 = and.i8 v3, v5
  v7 = zext.i32 v6
  ret v7
fn @and64_m1
  sig (i64, i64) -> i32
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.ne v0, v2
  v4 = iconst.i64 -1
  v5 = icmp.ne v1, v4
  v6 = and.i8 v3, v5
  v7 = zext.i32 v6
  ret v7
fn @or64_m31
  sig (i64, i64) -> i32
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.eq v0, v2
  v4 = iconst.i64 -31
  v5 = icmp.uge v1, v4
  v6 = or.i8 v3, v5
  v7 = zext.i32 v6
  ret v7
fn @all32_m1
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = iconst.i32 4294967295
  v4 = icmp.ne v0, v2
  v5 = icmp.eq v1, v3
  v6 = and.i8 v4, v5
  v7 = zext.i32 v6
  v8 = icmp.ne v0, v2
  v9 = icmp.ne v1, v3
  v10 = and.i8 v8, v9
  v11 = zext.i32 v10
  v12 = iconst.i32 1
  v13 = shl.i32 v11, v12
  v14 = or.i32 v7, v13
  v15 = icmp.ne v0, v2
  v16 = icmp.slt v1, v3
  v17 = and.i8 v15, v16
  v18 = zext.i32 v17
  v19 = iconst.i32 2
  v20 = shl.i32 v18, v19
  v21 = or.i32 v14, v20
  v22 = icmp.ne v0, v2
  v23 = icmp.sle v1, v3
  v24 = and.i8 v22, v23
  v25 = zext.i32 v24
  v26 = iconst.i32 3
  v27 = shl.i32 v25, v26
  v28 = or.i32 v21, v27
  v29 = icmp.ne v0, v2
  v30 = icmp.sgt v1, v3
  v31 = and.i8 v29, v30
  v32 = zext.i32 v31
  v33 = iconst.i32 4
  v34 = shl.i32 v32, v33
  v35 = or.i32 v28, v34
  v36 = icmp.ne v0, v2
  v37 = icmp.sge v1, v3
  v38 = and.i8 v36, v37
  v39 = zext.i32 v38
  v40 = iconst.i32 5
  v41 = shl.i32 v39, v40
  v42 = or.i32 v35, v41
  v43 = icmp.ne v0, v2
  v44 = icmp.ult v1, v3
  v45 = and.i8 v43, v44
  v46 = zext.i32 v45
  v47 = iconst.i32 6
  v48 = shl.i32 v46, v47
  v49 = or.i32 v42, v48
  v50 = icmp.ne v0, v2
  v51 = icmp.ule v1, v3
  v52 = and.i8 v50, v51
  v53 = zext.i32 v52
  v54 = iconst.i32 7
  v55 = shl.i32 v53, v54
  v56 = or.i32 v49, v55
  v57 = icmp.ne v0, v2
  v58 = icmp.ugt v1, v3
  v59 = and.i8 v57, v58
  v60 = zext.i32 v59
  v61 = iconst.i32 8
  v62 = shl.i32 v60, v61
  v63 = or.i32 v56, v62
  v64 = icmp.ne v0, v2
  v65 = icmp.uge v1, v3
  v66 = and.i8 v64, v65
  v67 = zext.i32 v66
  v68 = iconst.i32 9
  v69 = shl.i32 v67, v68
  v70 = or.i32 v63, v69
  ret v70
fn @all32_m31
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = iconst.i32 4294967265
  v4 = icmp.ne v0, v2
  v5 = icmp.eq v1, v3
  v6 = and.i8 v4, v5
  v7 = zext.i32 v6
  v8 = icmp.ne v0, v2
  v9 = icmp.ne v1, v3
  v10 = and.i8 v8, v9
  v11 = zext.i32 v10
  v12 = iconst.i32 1
  v13 = shl.i32 v11, v12
  v14 = or.i32 v7, v13
  v15 = icmp.ne v0, v2
  v16 = icmp.slt v1, v3
  v17 = and.i8 v15, v16
  v18 = zext.i32 v17
  v19 = iconst.i32 2
  v20 = shl.i32 v18, v19
  v21 = or.i32 v14, v20
  v22 = icmp.ne v0, v2
  v23 = icmp.sle v1, v3
  v24 = and.i8 v22, v23
  v25 = zext.i32 v24
  v26 = iconst.i32 3
  v27 = shl.i32 v25, v26
  v28 = or.i32 v21, v27
  v29 = icmp.ne v0, v2
  v30 = icmp.sgt v1, v3
  v31 = and.i8 v29, v30
  v32 = zext.i32 v31
  v33 = iconst.i32 4
  v34 = shl.i32 v32, v33
  v35 = or.i32 v28, v34
  v36 = icmp.ne v0, v2
  v37 = icmp.sge v1, v3
  v38 = and.i8 v36, v37
  v39 = zext.i32 v38
  v40 = iconst.i32 5
  v41 = shl.i32 v39, v40
  v42 = or.i32 v35, v41
  v43 = icmp.ne v0, v2
  v44 = icmp.ult v1, v3
  v45 = and.i8 v43, v44
  v46 = zext.i32 v45
  v47 = iconst.i32 6
  v48 = shl.i32 v46, v47
  v49 = or.i32 v42, v48
  v50 = icmp.ne v0, v2
  v51 = icmp.ule v1, v3
  v52 = and.i8 v50, v51
  v53 = zext.i32 v52
  v54 = iconst.i32 7
  v55 = shl.i32 v53, v54
  v56 = or.i32 v49, v55
  v57 = icmp.ne v0, v2
  v58 = icmp.ugt v1, v3
  v59 = and.i8 v57, v58
  v60 = zext.i32 v59
  v61 = iconst.i32 8
  v62 = shl.i32 v60, v61
  v63 = or.i32 v56, v62
  v64 = icmp.ne v0, v2
  v65 = icmp.uge v1, v3
  v66 = and.i8 v64, v65
  v67 = zext.i32 v66
  v68 = iconst.i32 9
  v69 = shl.i32 v67, v68
  v70 = or.i32 v63, v69
  ret v70
fn @all64_m1
  sig (i64, i64) -> i32
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 -1
  v4 = icmp.ne v0, v2
  v5 = icmp.eq v1, v3
  v6 = and.i8 v4, v5
  v7 = zext.i32 v6
  v8 = icmp.ne v0, v2
  v9 = icmp.ne v1, v3
  v10 = and.i8 v8, v9
  v11 = zext.i32 v10
  v12 = iconst.i32 1
  v13 = shl.i32 v11, v12
  v14 = or.i32 v7, v13
  v15 = icmp.ne v0, v2
  v16 = icmp.slt v1, v3
  v17 = and.i8 v15, v16
  v18 = zext.i32 v17
  v19 = iconst.i32 2
  v20 = shl.i32 v18, v19
  v21 = or.i32 v14, v20
  v22 = icmp.ne v0, v2
  v23 = icmp.sle v1, v3
  v24 = and.i8 v22, v23
  v25 = zext.i32 v24
  v26 = iconst.i32 3
  v27 = shl.i32 v25, v26
  v28 = or.i32 v21, v27
  v29 = icmp.ne v0, v2
  v30 = icmp.sgt v1, v3
  v31 = and.i8 v29, v30
  v32 = zext.i32 v31
  v33 = iconst.i32 4
  v34 = shl.i32 v32, v33
  v35 = or.i32 v28, v34
  v36 = icmp.ne v0, v2
  v37 = icmp.sge v1, v3
  v38 = and.i8 v36, v37
  v39 = zext.i32 v38
  v40 = iconst.i32 5
  v41 = shl.i32 v39, v40
  v42 = or.i32 v35, v41
  v43 = icmp.ne v0, v2
  v44 = icmp.ult v1, v3
  v45 = and.i8 v43, v44
  v46 = zext.i32 v45
  v47 = iconst.i32 6
  v48 = shl.i32 v46, v47
  v49 = or.i32 v42, v48
  v50 = icmp.ne v0, v2
  v51 = icmp.ule v1, v3
  v52 = and.i8 v50, v51
  v53 = zext.i32 v52
  v54 = iconst.i32 7
  v55 = shl.i32 v53, v54
  v56 = or.i32 v49, v55
  v57 = icmp.ne v0, v2
  v58 = icmp.ugt v1, v3
  v59 = and.i8 v57, v58
  v60 = zext.i32 v59
  v61 = iconst.i32 8
  v62 = shl.i32 v60, v61
  v63 = or.i32 v56, v62
  v64 = icmp.ne v0, v2
  v65 = icmp.uge v1, v3
  v66 = and.i8 v64, v65
  v67 = zext.i32 v66
  v68 = iconst.i32 9
  v69 = shl.i32 v67, v68
  v70 = or.i32 v63, v69
  ret v70
fn @all64_m31
  sig (i64, i64) -> i32
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 -31
  v4 = icmp.ne v0, v2
  v5 = icmp.eq v1, v3
  v6 = and.i8 v4, v5
  v7 = zext.i32 v6
  v8 = icmp.ne v0, v2
  v9 = icmp.ne v1, v3
  v10 = and.i8 v8, v9
  v11 = zext.i32 v10
  v12 = iconst.i32 1
  v13 = shl.i32 v11, v12
  v14 = or.i32 v7, v13
  v15 = icmp.ne v0, v2
  v16 = icmp.slt v1, v3
  v17 = and.i8 v15, v16
  v18 = zext.i32 v17
  v19 = iconst.i32 2
  v20 = shl.i32 v18, v19
  v21 = or.i32 v14, v20
  v22 = icmp.ne v0, v2
  v23 = icmp.sle v1, v3
  v24 = and.i8 v22, v23
  v25 = zext.i32 v24
  v26 = iconst.i32 3
  v27 = shl.i32 v25, v26
  v28 = or.i32 v21, v27
  v29 = icmp.ne v0, v2
  v30 = icmp.sgt v1, v3
  v31 = and.i8 v29, v30
  v32 = zext.i32 v31
  v33 = iconst.i32 4
  v34 = shl.i32 v32, v33
  v35 = or.i32 v28, v34
  v36 = icmp.ne v0, v2
  v37 = icmp.sge v1, v3
  v38 = and.i8 v36, v37
  v39 = zext.i32 v38
  v40 = iconst.i32 5
  v41 = shl.i32 v39, v40
  v42 = or.i32 v35, v41
  v43 = icmp.ne v0, v2
  v44 = icmp.ult v1, v3
  v45 = and.i8 v43, v44
  v46 = zext.i32 v45
  v47 = iconst.i32 6
  v48 = shl.i32 v46, v47
  v49 = or.i32 v42, v48
  v50 = icmp.ne v0, v2
  v51 = icmp.ule v1, v3
  v52 = and.i8 v50, v51
  v53 = zext.i32 v52
  v54 = iconst.i32 7
  v55 = shl.i32 v53, v54
  v56 = or.i32 v49, v55
  v57 = icmp.ne v0, v2
  v58 = icmp.ugt v1, v3
  v59 = and.i8 v57, v58
  v60 = zext.i32 v59
  v61 = iconst.i32 8
  v62 = shl.i32 v60, v61
  v63 = or.i32 v56, v62
  v64 = icmp.ne v0, v2
  v65 = icmp.uge v1, v3
  v66 = and.i8 v64, v65
  v67 = zext.i32 v66
  v68 = iconst.i32 9
  v69 = shl.i32 v67, v68
  v70 = or.i32 v63, v69
  ret v70
)";
    let mut o64 = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut o64),
        "arm64 object",
    );
    // All 45 chains (5 small + 4 * 10) emit `CCMN (immediate)` (`0x3A400800` / `0xBA400800`), with zero
    // register `CCMP` (`0x7A400000` / `0xFA400000`) fallback.
    assert_eq(elf_texts_count(&o64, 0x7FE00C10, 0x3A400800), 45);
    assert_eq(elf_texts_count(&o64, 0x7FE00C10, 0x7A400000), 0);

    if !cli::has_cc() {
        return;
    }
    let drv = M"(#include <stdint.h>
#include <limits.h>
int32_t and32_m1(int32_t, int32_t);
int32_t or32_m1(int32_t, int32_t);
int32_t and32_m31(int32_t, int32_t);
int32_t and64_m1(int64_t, int64_t);
int32_t or64_m31(int64_t, int64_t);
int32_t all32_m1(int32_t, int32_t);
int32_t all32_m31(int32_t, int32_t);
int32_t all64_m1(int64_t, int64_t);
int32_t all64_m31(int64_t, int64_t);
static int32_t ref32(int32_t a, int32_t b, int32_t k) {
  if (a == 0) return 0;
  uint32_t ub = (uint32_t)b, uk = (uint32_t)k;
  int32_t r = 0;
  if (b == k) r |= 1 << 0;
  if (b != k) r |= 1 << 1;
  if (b <  k) r |= 1 << 2;
  if (b <= k) r |= 1 << 3;
  if (b >  k) r |= 1 << 4;
  if (b >= k) r |= 1 << 5;
  if (ub <  uk) r |= 1 << 6;
  if (ub <= uk) r |= 1 << 7;
  if (ub >  uk) r |= 1 << 8;
  if (ub >= uk) r |= 1 << 9;
  return r;
}
static int32_t ref64(int64_t a, int64_t b, int64_t k) {
  if (a == 0) return 0;
  uint64_t ub = (uint64_t)b, uk = (uint64_t)k;
  int32_t r = 0;
  if (b == k) r |= 1 << 0;
  if (b != k) r |= 1 << 1;
  if (b <  k) r |= 1 << 2;
  if (b <= k) r |= 1 << 3;
  if (b >  k) r |= 1 << 4;
  if (b >= k) r |= 1 << 5;
  if (ub <  uk) r |= 1 << 6;
  if (ub <= uk) r |= 1 << 7;
  if (ub >  uk) r |= 1 << 8;
  if (ub >= uk) r |= 1 << 9;
  return r;
}
int main(void) {
  const int32_t v32[] = {0, 1, -1, -2, -30, -31, -32, INT32_MIN, INT32_MIN + 1, INT32_MAX - 1, INT32_MAX};
  const int64_t v64[] = {0, 1, -1, -2, -30, -31, -32, INT64_MIN, INT64_MIN + 1, INT64_MAX - 1, INT64_MAX};
  for (int ai = 0; ai < 2; ai++) {
    int32_t a32 = ai ? 2 : 0;
    int64_t a64 = ai ? 1 : 0;
    for (int i = 0; i < (int)(sizeof(v32) / sizeof(v32[0])); i++) {
      int32_t x = v32[i];
      if (and32_m1(a32, x) != (((a32 & 2) != 0) && (x != -1))) return 1;
      if (or32_m1(a32, x) != ((a32 == 0) || (x == -1))) return 2;
      if (and32_m31(a32, x) != ((a32 != 0) && ((uint32_t)x < (uint32_t)-31))) return 3;
      if (all32_m1(a32, x) != ref32(a32, x, -1)) return 4;
      if (all32_m31(a32, x) != ref32(a32, x, -31)) return 5;
    }
    for (int i = 0; i < (int)(sizeof(v64) / sizeof(v64[0])); i++) {
      int64_t x = v64[i];
      if (and64_m1(a64, x) != ((a64 != 0) && (x != -1))) return 6;
      if (or64_m31(a64, x) != ((a64 == 0) || ((uint64_t)x >= (uint64_t)-31))) return 7;
      if (all64_m1(a64, x) != ref64(a64, x, -1)) return 8;
      if (all64_m31(a64, x) != ref64(a64, x, -31)) return 9;
    }
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// Constant `O_MULO` (unsigned and signed, 32-bit and 64-bit) avoids `umulh`/`smulh` for 0, 1, -1,
// powers of two, and unsigned limits fitting in 2 instructions (`*2` -> `adds`, `*4`/`*8` -> `tst+lsl`,
// `*3`/`*24`/`*40`/`*80` -> `cmp + shift-add`).
@test
fn arm64_const_mulo_avoids_umulh_and_preserves_overflow_flags() {
    let lir = M"(lir ptr 8
sym @um64_0 fn global
sym @um64_1 fn global
sym @um64_2 fn global
sym @um64_8 fn global
sym @um64_3 fn global
sym @um64_24 fn global
sym @um64_40 fn global
sym @um64_13 fn global
sym @um32_2 fn global
sym @um32_8 fn global
sym @um32_24 fn global
sym @sm64_m1 fn global
sym @sm64_2 fn global
sym @sm64_8 fn global
sym @sm32_2 fn global
sym @sm32_8 fn global
fn @um64_0
  sig (i64, ptr) -> i64
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 0
  v3, v4 = mulo.u.i64 v0, v2
  store v4, v1 align 0
  ret v3
fn @um64_1
  sig (i64, ptr) -> i64
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 1
  v3, v4 = mulo.u.i64 v0, v2
  store v4, v1 align 0
  ret v3
fn @um64_2
  sig (i64, ptr) -> i64
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 2
  v3, v4 = mulo.u.i64 v0, v2
  store v4, v1 align 0
  ret v3
fn @um64_8
  sig (i64, ptr) -> i64
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 8
  v3, v4 = mulo.u.i64 v0, v2
  store v4, v1 align 0
  ret v3
fn @um64_3
  sig (i64, ptr) -> i64
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 3
  v3, v4 = mulo.u.i64 v0, v2
  store v4, v1 align 0
  ret v3
fn @um64_24
  sig (i64, ptr) -> i64
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 24
  v3, v4 = mulo.u.i64 v0, v2
  store v4, v1 align 0
  ret v3
fn @um64_40
  sig (i64, ptr) -> i64
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 40
  v3, v4 = mulo.u.i64 v0, v2
  store v4, v1 align 0
  ret v3
fn @um64_13
  sig (i64, ptr) -> i64
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 13
  v3, v4 = mulo.u.i64 v0, v2
  store v4, v1 align 0
  ret v3
fn @um32_2
  sig (i32, ptr) -> i32
b0(v0: i32, v1: ptr):
  v2 = iconst.i32 2
  v3, v4 = mulo.u.i32 v0, v2
  store v4, v1 align 0
  ret v3
fn @um32_8
  sig (i32, ptr) -> i32
b0(v0: i32, v1: ptr):
  v2 = iconst.i32 8
  v3, v4 = mulo.u.i32 v0, v2
  store v4, v1 align 0
  ret v3
fn @um32_24
  sig (i32, ptr) -> i32
b0(v0: i32, v1: ptr):
  v2 = iconst.i32 24
  v3, v4 = mulo.u.i32 v0, v2
  store v4, v1 align 0
  ret v3
fn @sm64_m1
  sig (i64, ptr) -> i64
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 -1
  v3, v4 = mulo.s.i64 v0, v2
  store v4, v1 align 0
  ret v3
fn @sm64_2
  sig (i64, ptr) -> i64
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 2
  v3, v4 = mulo.s.i64 v0, v2
  store v4, v1 align 0
  ret v3
fn @sm64_8
  sig (i64, ptr) -> i64
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 8
  v3, v4 = mulo.s.i64 v0, v2
  store v4, v1 align 0
  ret v3
fn @sm32_2
  sig (i32, ptr) -> i32
b0(v0: i32, v1: ptr):
  v2 = iconst.i32 2
  v3, v4 = mulo.s.i32 v0, v2
  store v4, v1 align 0
  ret v3
fn @sm32_8
  sig (i32, ptr) -> i32
b0(v0: i32, v1: ptr):
  v2 = iconst.i32 8
  v3, v4 = mulo.s.i32 v0, v2
  store v4, v1 align 0
  ret v3
)";
    let mut o = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), TAIL | OMIT_FP, &mut o),
        "arm64 object",
    );
    // Only `um64_13` (`u64::MAX / 13` takes >2 mov insts) falls back to `umulh` (`0x9BC07C00`),
    // and zero `smulh` (`0x9B407C00`) is emitted across all signed power-of-2 / -1 cases.
    assert_eq(elf_texts_count(&o, 0xFFE0FC00, 0x9BC07C00), 1);
    assert_eq(elf_texts_count(&o, 0xFFE0FC00, 0x9B407C00), 0);
    if !cli::has_cc() {
        return;
    }
    let drv = M"(#include <stdint.h>
#include <limits.h>
uint64_t um64_0(uint64_t, uint8_t *);
uint64_t um64_1(uint64_t, uint8_t *);
uint64_t um64_2(uint64_t, uint8_t *);
uint64_t um64_8(uint64_t, uint8_t *);
uint64_t um64_3(uint64_t, uint8_t *);
uint64_t um64_24(uint64_t, uint8_t *);
uint64_t um64_40(uint64_t, uint8_t *);
uint64_t um64_13(uint64_t, uint8_t *);
uint32_t um32_2(uint32_t, uint8_t *);
uint32_t um32_8(uint32_t, uint8_t *);
uint32_t um32_24(uint32_t, uint8_t *);
int64_t sm64_m1(int64_t, uint8_t *);
int64_t sm64_2(int64_t, uint8_t *);
int64_t sm64_8(int64_t, uint8_t *);
int32_t sm32_2(int32_t, uint8_t *);
int32_t sm32_8(int32_t, uint8_t *);
#define CHKU64(fn, x, k, code) do { \
  uint8_t ov = 99; uint64_t r = fn((x), &ov); \
  uint64_t er; int eov = __builtin_mul_overflow((uint64_t)(x), (uint64_t)(k), &er); \
  if (r != er || ov != (uint8_t)eov) return (code); \
} while (0)
#define CHKU32(fn, x, k, code) do { \
  uint8_t ov = 99; uint32_t r = fn((x), &ov); \
  uint32_t er; int eov = __builtin_mul_overflow((uint32_t)(x), (uint32_t)(k), &er); \
  if (r != er || ov != (uint8_t)eov) return (code); \
} while (0)
#define CHKS64(fn, x, k, code) do { \
  uint8_t ov = 99; int64_t r = fn((x), &ov); \
  int64_t er; int eov = __builtin_mul_overflow((int64_t)(x), (int64_t)(k), &er); \
  if (r != er || ov != (uint8_t)eov) return (code); \
} while (0)
#define CHKS32(fn, x, k, code) do { \
  uint8_t ov = 99; int32_t r = fn((x), &ov); \
  int32_t er; int eov = __builtin_mul_overflow((int32_t)(x), (int32_t)(k), &er); \
  if (r != er || ov != (uint8_t)eov) return (code); \
} while (0)
int main(void) {
  const uint64_t u64s[] = {
    0, 1, 2, 7, 100, UINT64_MAX / 40, UINT64_MAX / 40 + 1, UINT64_MAX / 24, UINT64_MAX / 24 + 1,
    UINT64_MAX / 13, UINT64_MAX / 13 + 1, UINT64_MAX / 8, UINT64_MAX / 8 + 1,
    UINT64_MAX / 3, UINT64_MAX / 3 + 1, UINT64_MAX / 2, UINT64_MAX / 2 + 1, UINT64_MAX
  };
  for (int i = 0; i < (int)(sizeof(u64s) / sizeof(u64s[0])); i++) {
    uint64_t x = u64s[i];
    CHKU64(um64_0, x, 0, 1);
    CHKU64(um64_1, x, 1, 2);
    CHKU64(um64_2, x, 2, 3);
    CHKU64(um64_8, x, 8, 4);
    CHKU64(um64_3, x, 3, 5);
    CHKU64(um64_24, x, 24, 6);
    CHKU64(um64_40, x, 40, 7);
    CHKU64(um64_13, x, 13, 8);
  }
  const uint32_t u32s[] = {
    0, 1, UINT32_MAX / 24, UINT32_MAX / 24 + 1, UINT32_MAX / 8, UINT32_MAX / 8 + 1,
    UINT32_MAX / 2, UINT32_MAX / 2 + 1, UINT32_MAX
  };
  for (int i = 0; i < (int)(sizeof(u32s) / sizeof(u32s[0])); i++) {
    uint32_t x = u32s[i];
    CHKU32(um32_2, x, 2, 9);
    CHKU32(um32_8, x, 8, 10);
    CHKU32(um32_24, x, 24, 11);
  }
  const int64_t s64s[] = {
    0, 1, -1, 2, -2, INT64_MIN, INT64_MIN + 1, INT64_MAX, INT64_MAX - 1,
    INT64_MIN / 2, INT64_MIN / 2 - 1, INT64_MAX / 2, INT64_MAX / 2 + 1,
    INT64_MIN / 8, INT64_MIN / 8 - 1, INT64_MAX / 8, INT64_MAX / 8 + 1
  };
  for (int i = 0; i < (int)(sizeof(s64s) / sizeof(s64s[0])); i++) {
    int64_t x = s64s[i];
    CHKS64(sm64_m1, x, -1, 12);
    CHKS64(sm64_2, x, 2, 13);
    CHKS64(sm64_8, x, 8, 14);
  }
  const int32_t s32s[] = {
    0, 1, -1, INT32_MIN, INT32_MAX, INT32_MIN / 2, INT32_MIN / 2 - 1,
    INT32_MAX / 2, INT32_MAX / 2 + 1, INT32_MIN / 8, INT32_MIN / 8 - 1, INT32_MAX / 8, INT32_MAX / 8 + 1
  };
  for (int i = 0; i < (int)(sizeof(s32s) / sizeof(s32s[0])); i++) {
    int32_t x = s32s[i];
    CHKS32(sm32_2, x, 2, 15);
    CHKS32(sm32_8, x, 8, 16);
  }
  return 0;
}
)";
    assert_eq(run_native_with(lir, drv, TAIL | OMIT_FP), 0);
}

// Non-power-of-2 constant strides (`(2^a +/- 1) << s`: 3, 5, 6, 7, 9, 10, 12, 24, 40, 48, 56, 80, 96)
// lower to 1-2 shift-add/sub ALU instructions with zero `madd`/`mul` multiplier ops.
@test
fn arm64_stride_shift_add_avoids_madd_on_non_pow2_structs() {
    let lir = M"(lir ptr 8
sym @p24 fn global
sym @p56 fn global
sym @p40 fn global
sym @p80 fn global
sym @p12_u32 fn global
sym @m24 fn global
sym @m56 fn global
sym @madd24 fn global
sym @msub56 fn global
fn @p24
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = ptradd v0, v1 * 24
  v3 = load.i64 v2 align 3
  ret v3
fn @p56
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = ptradd v0, v1 * 56
  v3 = load.i64 v2 align 3
  ret v3
fn @p40
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = ptradd v0, v1 * 40
  v3 = load.i64 v2 align 3
  ret v3
fn @p80
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = ptradd v0, v1 * 80
  v3 = load.i64 v2 align 3
  ret v3
fn @p12_u32
  sig (ptr, i32) -> i32
b0(v0: ptr, v1: i32):
  v2 = iconst.i32 1
  v3 = add.i32 v1, v2
  v4 = zext.i64 v3
  v5 = ptradd v0, v4 * 12
  v6 = load.i32 v5 align 2
  ret v6
fn @m24
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 24
  v2 = mul.i64 v0, v1
  ret v2
fn @m56
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 56
  v2 = mul.i64 v0, v1
  ret v2
fn @madd24
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 24
  v3 = mul.i64 v1, v2
  v4 = add.i64 v0, v3
  ret v4
fn @msub56
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 56
  v3 = mul.i64 v1, v2
  v4 = sub.i64 v0, v3
  ret v4
)";
    let mut o = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), TAIL | OMIT_FP, &mut o),
        "arm64 object",
    );
    // Zero 3-source multiply (`madd`/`msub`/`mul`/`umaddl`/`smaddl`: `0x1B000000` family).
    assert_eq(elf_texts_count(&o, 0x1F000000, 0x1B000000), 0);
    if !cli::has_cc() {
        return;
    }
    let drv = M"(#include <stdint.h>
int64_t p24(const void *, int64_t);
int64_t p56(const void *, int64_t);
int64_t p40(const void *, int64_t);
int64_t p80(const void *, int64_t);
int32_t p12_u32(const void *, uint32_t);
int64_t m24(int64_t);
int64_t m56(int64_t);
int64_t madd24(int64_t, int64_t);
int64_t msub56(int64_t, int64_t);
int main(void) {
  int64_t buf[64];
  for (int i = 0; i < 64; i++) buf[i] = 1000 + i * 17;
  if (p24(buf, 3) != buf[9]) return 1;
  if (p56(buf, 2) != buf[14]) return 2;
  if (p40(buf, 4) != buf[20]) return 3;
  if (p80(buf, 3) != buf[30]) return 4;
  int32_t b32[32];
  for (int i = 0; i < 32; i++) b32[i] = 500 + i;
  if (p12_u32(b32, 4) != b32[15]) return 5;
  if (m24(17) != 408 || m24(-5) != -120) return 6;
  if (m56(13) != 728 || m56(-3) != -168) return 7;
  if (madd24(100, 7) != 268 || msub56(1000, 9) != 496) return 8;
  return 0;
}
)";
    assert_eq(run_native_with(lir, drv, TAIL | OMIT_FP), 0);
}

// Multi-use shifted `add + ldr/str` folds into register-indexed addressing and deletes the dead `add`,
// and `adrp + add + ldr/str` folds the page offset directly into the load/store.
@test
fn arm64_addressing_folds_shifted_add_and_pageoff_loads() {
    let lir = M"(lir ptr 8
sym @gpair data global
data @gpair size 24 align 3 bytes 010000000000000002000000000000000300000000000000
sym @rmw_idx fn global
sym @load_g0 fn global
sym @load_g16 fn global
fn @rmw_idx
  sig (ptr, i32) -> i64
b0(v0: ptr, v1: i32):
  v2 = zext.i64 v1
  v3 = ptradd v0, v2 * 8
  v4 = load.i64 v3 align 3
  v5 = iconst.i64 5
  v6 = add.i64 v4, v5
  store v6, v3 align 3
  v7 = load.i64 v0 align 3
  v8 = zext.i64 v1
  v9 = add.i64 v6, v7
  v10 = add.i64 v9, v8
  ret v10
fn @load_g0
  sig () -> i64
b0:
  v0 = symaddr @gpair
  v1 = load.i64 v0 align 3
  ret v1
fn @load_g16
  sig () -> i64
b0:
  v0 = symaddr @gpair
  v1 = ptradd v0+16
  v2 = load.i64 v1 align 3
  ret v2
)";
    let mut o = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), TAIL | OMIT_FP, &mut o),
        "arm64 object",
    );
    // `rmw_idx` folds both load and store into `[x0, w1, uxtw #3]` with zero shifted extended-reg `add` (`imm3 = 3`),
    // and folds `v10 = add.i64 v9, zext(v1)` into one unshifted `add x, x, w, uxtw #0` (`imm3 = 0`).
    assert_eq(elf_texts_count(&o, 0xFFE01C00, 0x8B200C00), 0);
    assert_eq(elf_texts_count(&o, 0xFFE01C00, 0x8B200000), 1);
    // `load_g0` and `load_g16` fold `@PAGEOFF` directly into `ldr`: zero `add xR, xR, #0` (`0x91000000` with imm12=0).
    assert_eq(elf_texts_count(&o, 0xFFFFFC00, 0x91000000), 0);
    if !cli::has_cc() {
        return;
    }
    let drv = M"(#include <stdint.h>
int64_t rmw_idx(int64_t *, uint32_t);
int64_t load_g0(void);
int64_t load_g16(void);
int main(void) {
  int64_t a[4] = {10, 20, 30, 40};
  if (rmw_idx(a, 2) != 47 || a[2] != 35) return 1;
  if (load_g0() != 1 || load_g16() != 3) return 2;
  return 0;
}
)";
    assert_eq(run_native_with(lir, drv, TAIL | OMIT_FP), 0);
}

// Peepholes eliminate redundant `tst w, #0xff`, `cset + cmp/tst + csel`, dead `and x, #0xffffffff`,
// and duplicate `cmp` across conditional branches.
@test
fn arm64_bool_tst_and32_csel_and_dup_cmp_peepholes() {
    let lir = M"(lir ptr 8
sym @not_cmp_sel fn global
sym @ldrb_branch fn global
sym @and32_dead fn global
sym @dup_cmp_br fn global
fn @not_cmp_sel
  sig (i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = icmp.eq v0, v1
  v5 = iconst.i8 1
  v6 = xor.i8 v4, v5
  v7 = select.i64 v6, v2, v3
  ret v7
fn @ldrb_branch
  sig (ptr, i64, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64):
  v3 = load.i8 v0 align 0
  v4 = iconst.i8 0
  v5 = icmp.ne v3, v4
  br v5, b1, b2
b1:
  ret v1
b2:
  ret v2
fn @and32_dead
  sig (i32) -> i64
b0(v0: i32):
  v1 = iconst.i32 7
  v2 = add.i32 v0, v1
  v3 = zext.i64 v2
  v4 = iconst.i64 4294967295
  v5 = and.i64 v3, v4
  ret v5
fn @dup_cmp_br
  sig (i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = icmp.sgt v0, v1
  br v4, b1, b2
b1:
  ret v2
b2:
  v5 = icmp.eq v0, v1
  v6 = select.i64 v5, v3, v0
  ret v6
)";
    let mut o = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), TAIL | OMIT_FP, &mut o),
        "arm64 object",
    );
    // Zero `tst w, #0xff` (`0x72001C1F`) and zero `and x, x, #0xffffffff` (`0x92407C00`).
    assert_eq(elf_texts_count(&o, 0xFFFFFC1F, 0x72001C1F), 0);
    assert_eq(elf_texts_count(&o, 0xFFFFFC00, 0x92407C00), 0);
    // `dup_cmp_br` keeps only one 64-bit reg-reg `cmp` (`0xEB00001F` with shift 0).
    assert_eq(elf_texts_count(&o, 0xFFE0FC1F, 0xEB00001F), 2);
    if !cli::has_cc() {
        return;
    }
    let drv = M"(#include <stdint.h>
int64_t not_cmp_sel(int64_t, int64_t, int64_t, int64_t);
int64_t ldrb_branch(const uint8_t *, int64_t, int64_t);
uint64_t and32_dead(uint32_t);
int64_t dup_cmp_br(int64_t, int64_t, int64_t, int64_t);
int main(void) {
  if (not_cmp_sel(5, 5, 11, 22) != 22 || not_cmp_sel(5, 6, 11, 22) != 11) return 1;
  uint8_t b0 = 0, b1 = 1;
  if (ldrb_branch(&b0, 10, 20) != 20 || ldrb_branch(&b1, 10, 20) != 10) return 2;
  if (and32_dead(0xFFFFFFFDu) != 4u) return 3;
  if (dup_cmp_br(10, 5, 99, 77) != 99) return 4;
  if (dup_cmp_br(5, 5, 99, 77) != 77) return 5;
  if (dup_cmp_br(3, 5, 99, 77) != 3) return 6;
  return 0;
}
)";
    assert_eq(run_native_with(lir, drv, TAIL | OMIT_FP), 0);
}

// Entry-block `O_RETADDR` reads `x30` directly (leaving leaf functions frameless without `stp x29, x30`),
// and 2-word tuple returns with a narrower trailing field (`(i64, i32)`) pass/return in registers without
// stack-slot `str` + `ldp` stalls.
@test
fn arm64_retaddr_reads_entry_lr_and_tuple_return_avoids_stack() {
    let lir = M"(lir ptr 8
sym @leaf_ra fn global
sym @mk_pair fn global
sym @use_pair fn global
fn @leaf_ra
  sig () -> ptr
b0:
  v0 = retaddr
  ret v0
fn @mk_pair
  layout l0 size 16 align 3 [0 i64, 8 i32]
  sig (i64, i32) -> l0
b0(v0: i64, v1: i32, v2: ptr):
  v3 = iconst.i64 1
  v4 = add.i64 v0, v3
  v5 = iconst.i32 2
  v6 = add.i32 v1, v5
  store v4, v2 align 3
  store v6, v2+8 align 2
  ret
fn @use_pair
  layout l0 size 16 align 3 [0 i64, 8 i32]
  sig (i64, i32) -> i64
  slot s0 size 16 align 3
b0(v0: i64, v1: i32):
  v2 = slotaddr s0
  call @mk_pair(v0, v1, v2) : (i64, i32) -> l0
  v3 = load.i64 v2 align 3
  v4 = load.i32 v2+8 align 2
  v5 = zext.i64 v4
  v6 = add.i64 v3, v5
  ret v6
)";
    let mut o = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), TAIL | OMIT_FP, &mut o),
        "arm64 object",
    );
    // `leaf_ra` reads `x30` directly (`mov x0, x30` = `0xAA1E03E0`) with zero `ldr [x29, #8]` (`0xF94007A0`).
    assert_eq(elf_texts_count(&o, 0xFFFFFFFF, 0xAA1E03E0), 1);
    assert_eq(elf_texts_count(&o, 0xFFFFFFE0, 0xF94007A0), 0);
    // `mk_pair` and `use_pair` perform zero stack-relative `str`/`ldr` (`sp` = 31) on the tuple slot.
    assert_eq(elf_texts_count(&o, 0xFFC003E0, 0xF90003E0), 0);
    assert_eq(elf_texts_count(&o, 0xFFC003E0, 0xB90003E0), 0);
    assert_eq(elf_texts_count(&o, 0xFFC003E0, 0xF94003E0), 0);
    if !cli::has_cc() {
        return;
    }
    let drv = M"(#include <stdint.h>
void *leaf_ra(void);
int64_t use_pair(int64_t, uint32_t);
int main(void) {
  if (leaf_ra() == 0) return 1;
  if (use_pair(100, 25) != 128) return 2;
  return 0;
}
)";
    assert_eq(run_native_with(lir, drv, TAIL | OMIT_FP), 0);
}

// Variable-size warm `O_MEMSET` / `O_MEMCPY` on ARM64 call per-object shared NEON leaf stubs
// (`__sc_out.mset0` / `__sc_out.mcpy`) instead of duplicating the 40+ instruction sequence inline.
@test
fn arm64_mem_fast_call_emits_shared_leaf_stubs() {
    let lir = M"(lir ptr 8
sym @fill_and_copy fn global
fn @fill_and_copy
  sig (ptr, ptr, i64) -> i64
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i8 0
  memset v0, v3, v2
  memcpy v1, v0, v2
  ret v2
)";
    let mut o = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), TAIL | OMIT_FP, &mut o),
        "arm64 object",
    );
    for needle in ["__sc_out.mset0", "__sc_out.mcpy"] {
        let mut found = false;
        if o.len() >= needle.len() {
            for k in 0..o.len() - needle.len() + 1 {
                let mut eq = true;
                for j in 0..needle.len() {
                    if o[k + j] != needle[j] {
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
        assert(found, needle);
    }
}

// Cold trap blocks sit after epilogues, >4KB stack probes emit 1-instruction `sub sp, sp, #0x1, lsl #12`,
// loop-invariant 32-bit immediates hoist out of loops, and truncated rotate idioms lower to `ror`.
@test
fn gap2_gap5_gap6_arm64_cold_trap_probe_imm_and_ror() {
    let lir = M"(lir ptr 8
sym @trap fn global cold ext
sym @probe_and_ror fn global
fn @probe_and_ror
  sig (i32, i64, i32) -> i32
  slot s0 size 8192 align 2
b0(v0: i32, v1: i64, v2: i32):
  v3 = slotaddr s0
  v4 = iconst.i32 0
  v5 = iconst.i32 1
  v6 = iconst.i32 305419896
  v7 = iconst.i32 31
  v8 = iconst.i64 0
  store v0, v3 align 2
  jmp b1(v4, v0)
b1(v9: i32, v10: i32):
  v11 = icmp.ult v9, v2
  br v11, b2, b5(v10)
b2:
  v12, v13 = addo.u.i32 v10, v6
  br v13, b4, b3
b3:
  v14 = trunc.i32 v1
  v15 = lshr.i32 v12, v14
  v16 = sub.i64 v8, v1
  v17 = trunc.i32 v16
  v18 = and.i32 v17, v7
  v19 = shl.i32 v12, v18
  v20 = or.i32 v15, v19
  v21 = add.i32 v9, v5
  jmp b1(v21, v20)
b4: cold
  call @trap() : () -> void
  unreachable
b5(v22: i32):
  v23 = load.i32 v3 align 2
  v24 = xor.i32 v22, v23
  ret v24
)";
    let mut oa = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut oa),
        "arm64 object builds",
    );
    // 1-instruction page probe: `sub sp, sp, #0x1, lsl #12` (0xd14007ff).
    assert(a64_words(&oa, 0xffffffff, 0xd14007ff) >= 1, "arm64 1-instruction stack probe");
    // 32-bit variable rotate: `ror wD, wN, wM` (0x1ac02c00, mask 0xffe0fc00).
    assert(a64_words(&oa, 0xffe0fc00, 0x1ac02c00) >= 1, "arm64 ror instruction emitted");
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
#include <stdlib.h>
void trap(void) { abort(); }
uint32_t probe_and_ror(uint32_t, uint64_t, uint32_t);
int main(void) {
  uint32_t acc = 8u;
  uint64_t r = 3u;
  for (uint32_t i = 0; i < 4; i++) {
    acc += 305419896u;
    acc = (acc >> (uint32_t)r) | (acc << ((uint32_t)(-r) & 31u));
  }
  return probe_and_ror(8u, 3u, 4u) == (acc ^ 8u) ? 0 : 1;
}
)";
    assert_eq(run_native_with(lir, drv, 0), 0);
}

// A select on a materialized `icmp` result from an earlier block tests that bool against 0 (`cmp w_bool, #0`);
// a subsequent folded `icmp` on the same SSA operands must not treat those flags as `cmp a, b`.
@test
fn a64_folded_cmp_does_not_reuse_materialized_bool_test() {
    if !cli::has_cc() {
        return;
    }
    let lir = M"(lir ptr 8
sym @sign_hi fn global
fn @sign_hi
  sig (i32, ptr) -> void
b0(v0: i32, v1: ptr):
  v2 = iconst.i32 1
  v3 = iconst.i32 2
  v4 = iconst.i64 1
  v5 = iconst.i64 -1
  v6 = icmp.eq v0, v2
  v7 = icmp.eq v0, v3
  v8 = or.i8 v6, v7
  br v8, b2, b1
b1:
  v9 = iconst.i64 0
  store v9, v1 align 3
  store v9, v1+8 align 3
  ret
b2:
  v10 = select.i64 v6, v4, v5
  v11 = iconst.i64 0
  v12 = icmp.ne v0, v2
  v13 = select.i64 v12, v5, v11
  store v10, v1 align 3
  store v13, v1+8 align 3
  ret
)";
    let drv = M"(#include <stdint.h>
void sign_hi(int32_t, int64_t *);
int main(void) {
  int64_t out[2] = {99, 99};
  sign_hi(1, out);
  if (out[0] != 1 || out[1] != 0) return 1;
  sign_hi(2, out);
  if (out[0] != -1 || out[1] != -1) return 2;
  sign_hi(3, out);
  if (out[0] != 0 || out[1] != 0) return 3;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

@test
fn a64_store_forwarding_suppresses_partial_ldp() {
    // A narrower store to one half of an adjacent 8+8 load pair must suppress `ldp` pairing (both
    // straight-line and across a loop latch) to avoid partial store-to-load forwarding stalls, while
    // adjacent loads with no recent partial store still merge into `ldp`.
    let partial_lir = M"(lir ptr 8
sym @partial_hazard fn global
fn @partial_hazard
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  store v1, v0+8 align 3
  v2 = load.i64 v0+8 align 3
  v3 = load.i64 v0+16 align 3
  v4 = add.i64 v2, v3
  ret v4
)";
    let loop_lir = M"(lir ptr 8
sym @loop_hazard fn global
fn @loop_hazard
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jmp b1(v2)
b1(v4: i64):
  v5 = load.i64 v0+8 align 3
  v6 = load.i64 v0+16 align 3
  v7 = add.i64 v5, v6
  store v7, v0+8 align 3
  v8 = add.i64 v4, v3
  v9 = icmp.ult v8, v1
  br v9, b1(v8), b2
b2:
  ret v7
)";
    let clean_lir = M"(lir ptr 8
sym @no_hazard fn global
fn @no_hazard
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i64 v0+8 align 3
  v2 = load.i64 v0+16 align 3
  v3 = add.i64 v1, v2
  ret v3
)";
    let linux = tgt::axis_index("linux", false);
    let a64 = tgt::axis_index("aarch64", true);
    let mut o_part = Vector::<u8>::new();
    let mut o_loop = Vector::<u8>::new();
    let mut o_clean = Vector::<u8>::new();
    assert(object_of(partial_lir, linux, a64, TAIL | OMIT_FP, &mut o_part), "partial_hazard emits");
    assert(object_of(loop_lir, linux, a64, TAIL | OMIT_FP, &mut o_loop), "loop_hazard emits");
    assert(object_of(clean_lir, linux, a64, TAIL | OMIT_FP, &mut o_clean), "no_hazard emits");
    // Signed-offset 64-bit GP `ldp`: opc=10, V=0, mode=010 (signed offset), L=1 -> 0xA9400000 (mask 0xFFC00000).
    assert_eq(elf_text_count(&o_part, 0xFFC00000, 0xA9400000), 0u32);
    assert_eq(elf_text_count(&o_loop, 0xFFC00000, 0xA9400000), 0u32);
    assert(elf_text_count(&o_clean, 0xFFC00000, 0xA9400000) >= 1u32, "clean adjacent loads still emit ldp");
}

@test
fn a64_mir_decode_pair_ldst_rejects_adds() {
    // Regression: `a64mir::decode_pair_ldst` must check bit 25 (`0x3B800000`, not `0x39800000`)
    // so `adds rd, rn, rm` (`0xAB000000`) after `add rn, rbase, #imm` is never misdecoded as
    // signed-offset `stp` and rewritten into a stray store by `pass4_fold_add_ldst`.
    let lir = M"(lir ptr 8
sym @add_then_addo fn global
fn @add_then_addo
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 3
  v3 = iconst.i64 24
  v4 = shl.i64 v0, v2
  v5 = add.i64 v4, v3
  v6, v7 = addo.u.i64 v5, v1
  br v7, b1, b2
b1:
  v8 = iconst.i64 -1
  ret v8
b2:
  ret v6
)";
    let linux = tgt::axis_index("linux", false);
    let a64 = tgt::axis_index("aarch64", true);
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, linux, a64, TAIL | OMIT_FP, &mut obj), "add_then_addo emits");
    // Must keep 64-bit shifted-reg `adds` (`0xAB000000`, mask `0xFF200000`) and emit zero signed-offset `stp` (`0xA9000000`, mask `0xFFC00000`).
    assert(elf_text_count(&obj, 0xFF200000, 0xAB000000) >= 1u32, "adds preserved");
    assert_eq(elf_text_count(&obj, 0xFFC00000, 0xA9000000), 0u32);
    let drv = "#include <stdint.h>\nuint64_t add_then_addo(uint64_t, uint64_t);\nint main(void) {\n  if (add_then_addo(0, 100) != 124) return 1;\n  if (add_then_addo(5, 100) != 164) return 2;\n  if (add_then_addo(0, UINT64_MAX) != UINT64_MAX) return 3;\n  return 0;\n}\n";
    if cli::has_cc() {
        assert_eq(run_native_with(lir, drv, TAIL | OMIT_FP), 0);
    }
}

// Regression test for a64mir `movi.2d v31, #0` killing `vcopy_of[31]`: a spilled 128-bit vector
// reloaded into paired stores (`stp q30, q31` -> `vcopy_of[31] = 30`) immediately followed by a
// 32-byte zero fill (`movi.2d v31, #0; stp q31, q31`) must keep the zeroed slot all-zero.
@test
fn a64mir_movi_v31_zero_kills_vcopy_of_v31() {
    if !cli::has_cc() {
        return;
    }
    let lir = M"(lir ptr 8
sym @clobber fn global
sym @check_slots fn global
fn @check_slots
  sig (i32) -> i32
  slot s0 size 64 align 4
  slot s1 size 64 align 4
  slot s2 size 32 align 4
b0(v0: i32):
  v1 = splat.v4i32 v0
  v2 = call.i32 @clobber(v0) : (i32) -> i32
  v3 = call.i32 @clobber(v2) : (i32) -> i32
  v4 = slotaddr s0
  v5 = slotaddr s1
  v6 = slotaddr s2
  store v1, v4+0 align 4
  store v1, v4+16 align 4
  store v1, v4+32 align 4
  store v1, v4+48 align 4
  store v1, v5+0 align 4
  store v1, v5+16 align 4
  store v1, v5+32 align 4
  store v1, v5+48 align 4
  v7 = iconst.i8 0
  v8 = iconst.i64 32
  memset v6, v7, v8
  v9 = load.i32 v4+0 align 2
  v10 = load.i32 v5+48 align 2
  v11 = load.i32 v6+0 align 2
  v12 = load.i32 v6+28 align 2
  v13 = call.i32 @clobber(v3) : (i32) -> i32
  store v1, v4+0 align 4
  v14 = add.i32 v11, v12
  v15 = xor.i32 v9, v10
  v16 = add.i32 v14, v15
  v17 = add.i32 v16, v13
  ret v17
)";
    let drv = M"(#include <stdint.h>
int32_t clobber(int32_t x) { return x ^ 0; }
int32_t check_slots(int32_t);
int main(void) {
  int32_t r = check_slots(-1);
  return r == -1 ? 0 : 1;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// Regression test for arm64 `O_BITCAST` from 16-byte vectors (`v2i64`, `v16i8`) to `i128`:
// must preserve both low and high 64-bit halves via the vector-to-GP pair path, not the 8-byte `fmov`.
@test
fn a64_bitcast_v16_to_i128() {
    if !cli::has_cc() {
        return;
    }
    let lir = M"(lir ptr 8
sym @bc_v2i64 fn global
sym @bc_v16i8 fn global
fn @bc_v2i64
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v2i64 v0+0 align 8
  v4 = bitcast.i128 v3
  v5 = trunc.i64 v4
  v6 = iconst.i64 64
  v7 = zext.i128 v6
  v8 = lshr.i128 v4, v7
  v9 = trunc.i64 v8
  store v5, v1+0 align 8
  store v9, v2+0 align 8
  ret
fn @bc_v16i8
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v16i8 v0+0 align 1
  v4 = bitcast.i128 v3
  v5 = trunc.i64 v4
  v6 = iconst.i64 64
  v7 = zext.i128 v6
  v8 = lshr.i128 v4, v7
  v9 = trunc.i64 v8
  store v5, v1+0 align 8
  store v9, v2+0 align 8
  ret
)";
    let drv = M"(#include <stdint.h>
void bc_v2i64(const void *, uint64_t *, uint64_t *);
void bc_v16i8(const void *, uint64_t *, uint64_t *);
int main(void) {
  uint64_t in[2] = { 0x0123456789abcdefULL, 0xfedcba9876543210ULL };
  uint64_t lo = 0, hi = 0;
  bc_v2i64(in, &lo, &hi);
  if (lo != in[0] || hi != in[1]) return 1;
  lo = 0; hi = 0;
  bc_v16i8(in, &lo, &hi);
  if (lo != in[0] || hi != in[1]) return 2;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}
