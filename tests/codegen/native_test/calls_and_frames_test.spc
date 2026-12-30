// Native backend tests for calls, frames, shrink-wrapping, IPRA, and tail calls.
import tests::codegen::native_test::helpers as *;
import lir::ir as *;
import lir::parse as lparse;
import target::native as nat;
import target::table as tgt;
import target::a64 as a64;
import codegen::obj as ob;
import tests::cli_harness as cli;
import std::platform::fs;
import stdio;

// Two calls in a row in a rare block save the values that live past them once, before the first, and
// restore them once, after the second: one `stp` and one `ldp` of x registers at sp on arm64, one store
// and one load per register on x86-64. The values come back over a callee that writes every
// caller-saved register.
@test
fn back_to_back_rare_calls_save_once() {
    let lir = M"(lir ptr 8
sym @twice fn global
sym @clob fn global
fn @twice
  sig (i64, i64, i8) -> i64
b0(v0: i64, v1: i64, v2: i8):
  v3 = add.i64 v0, v1
  v4 = mul.i64 v0, v1
  br v2, b1, b2
b1: unlikely
  call @clob() : () -> void
  call @clob() : () -> void
  jmp b2
b2:
  v5 = sub.i64 v3, v4
  ret v5
)";
    let mut o = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut o),
        "the arm64 object",
    );
    // STP and LDP of x registers at sp (signed offset).
    assert_eq(elf_text_count(&o, 0xFFC003E0, 0xA90003E0), 1);
    assert_eq(elf_text_count(&o, 0xFFC003E0, 0xA94003E0), 1);
    let mut x = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut x),
        "the x86-64 object",
    );
    let (at, size) = elf_text(&x);
    let mut stores: u32 = 0;
    let mut loads: u32 = 0;
    for k in at..at + size - 3 {
        // MOV [rsp + disp], r64 and MOV r64, [rsp + disp]: REX.W, 89 or 8B, mod 00 or 01 with rm 100, SIB 24.
        if (x[k] & 0xFB) == 0x48 && (x[k + 2] & 0x87) == 0x04 && x[k + 3] == 0x24 {
            stores += (x[k + 1] == 0x89) as u32;
            loads += (x[k + 1] == 0x8B) as u32;
        }
    }
    assert(stores >= 1 && stores <= 2 && loads <= 2, "saved at most once across both calls");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int64_t twice(int64_t, int64_t, int8_t);
static int n;
void clob(void) {
#if defined(__aarch64__)
  __asm__ volatile("mov x0, #7\n mov x1, #7\n mov x2, #7\n mov x3, #7\n mov x4, #7\n mov x5, #7\n mov x6, #7\n mov x7, #7\n mov x8, #7\n mov x9, #7\n mov x10, #7\n mov x11, #7\n mov x12, #7\n mov x13, #7\n mov x14, #7\n mov x15, #7" ::: "x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x14", "x15");
#elif defined(__x86_64__)
  __asm__ volatile("mov $7, %%eax\n mov $7, %%ecx\n mov $7, %%edx\n mov $7, %%esi\n mov $7, %%edi\n mov $7, %%r8d\n mov $7, %%r9d\n mov $7, %%r10d\n mov $7, %%r11d" ::: "rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11");
#endif
  n++;
}
int main(void) {
  if (twice(9, 4, 0) != -23) return 1;
  if (twice(9, 4, 1) != -23 || n != 2) return 2;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Values that live across calls of rare blocks (`v4`, `v5`, three each) take the callee-saved registers the
// body saves already, at no cost (`Live::pick_kept`), in place of scratch ones that each call would save
// around itself: `v1` lives across the warm call, so the frame saves a callee-saved pair, which `v4` and `v5`
// hold once `v1` dies. `v6` and `v7`, across one rare call each while no saved register is free, keep
// scratch ones: a new callee-saved pair costs more than their saves. The values come back over a callee
// that writes every caller-saved register.
@test
fn values_across_three_rare_calls_take_callee_saved_registers() {
    let lir = M"(lir ptr 8
sym @thrice fn global
sym @id fn global
sym @clob fn global
fn @thrice
  sig (i64, i64, i8) -> i64
b0(v0: i64, v1: i64, v2: i8):
  v3 = call.i64 @id(v0) : (i64) -> i64
  v4 = add.i64 v3, v1
  v5 = mul.i64 v3, v1
  br v2, b1, b2
b1: unlikely
  call @clob() : () -> void
  jmp b2
b2:
  v6 = sub.i64 v4, v5
  br v2, b3, b4
b3: unlikely
  call @clob() : () -> void
  jmp b4
b4:
  v7 = add.i64 v6, v4
  br v2, b5, b6
b5: unlikely
  call @clob() : () -> void
  jmp b6
b6:
  v8 = add.i64 v7, v5
  v9 = add.i64 v8, v4
  ret v9
)";
    let mut o = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut o),
        "the arm64 object",
    );
    // STP and STR of x registers at sp (signed offset, unsigned offset): the frame saves (no excess
    // stack spills across the three rare calls).
    assert(
        elf_text_count(&o, 0xFFC003E0, 0xA90003E0) + elf_text_count(&o, 0xFFC003E0, 0xF90003E0) <= 4,
        "at most 4 stack saves",
    );
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int64_t thrice(int64_t, int64_t, int8_t);
static int n;
int64_t id(int64_t x) { return x; }
void clob(void) {
#if defined(__aarch64__)
  __asm__ volatile("mov x0, #7\n mov x1, #7\n mov x2, #7\n mov x3, #7\n mov x4, #7\n mov x5, #7\n mov x6, #7\n mov x7, #7\n mov x8, #7\n mov x9, #7\n mov x10, #7\n mov x11, #7\n mov x12, #7\n mov x13, #7\n mov x14, #7\n mov x15, #7" ::: "x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x14", "x15");
#elif defined(__x86_64__)
  __asm__ volatile("mov $7, %%eax\n mov $7, %%ecx\n mov $7, %%edx\n mov $7, %%esi\n mov $7, %%edi\n mov $7, %%r8d\n mov $7, %%r9d\n mov $7, %%r10d\n mov $7, %%r11d" ::: "rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11");
#endif
  n++;
}
int main(void) {
  if (thrice(9, 4, 0) != 39) return 1;
  if (thrice(9, 4, 1) != 39 || n != 3) return 2;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A safepoint tick's runtime calls go through the register-keeping thunks the object that defines
// `__sc_preempt_check` makes (`__sc_tk.both` for the pair, the second call's result in w16 or r11d): the
// rare block saves nothing around them, though integers, a float and the counter live across it, and the
// values come back over runtime functions that write every caller-saved register.
@test
fn tick_calls_take_the_thunks_and_keep_every_register() {
    let lir = M"(lir ptr 8
sym @hook fn global
sym @__sc_preempt_check fn global
sym @__sc_cancel_tick fn global
sym @spin fn global
fn @__sc_preempt_check
  sig () -> i32
b0:
  call @hook() : () -> void
  v0 = iconst.i32 2048
  ret v0
fn @__sc_cancel_tick
  sig () -> i32
b0:
  call @hook() : () -> void
  v0 = iconst.i32 7
  ret v0
fn @spin
  sig (i64, i64, i64, f64, ptr) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: f64, v4: ptr):
  v5 = iconst.i64 0
  v6 = iconst.i32 0
  v7 = fconst.f64 0x0
  jmp b1(v5, v5, v6, v7)
b1(v8: i64, v9: i64, v10: i32, v11: f64):
  v12 = icmp.ult v8, v0
  br v12, b2, b5
b2:
  v13 = mul.i64 v8, v1
  v14 = add.i64 v9, v13
  v15 = add.i64 v14, v2
  v16 = fadd.f64 v11, v3
  v17 = iconst.i32 2097152
  v18 = sub.i32 v10, v17
  v19 = icmp.eq v18, v6
  br v19, b3, b4(v6)
b3: unlikely
  v20 = call.i32 @__sc_preempt_check() : () -> i32
  v21 = call.i32 @__sc_cancel_tick() : () -> i32
  jmp b4(v21)
b4(v22: i32):
  v23 = zext.i64 v22
  v24 = add.i64 v15, v23
  v25 = iconst.i64 1
  v26 = add.i64 v8, v25
  jmp b1(v26, v24, v18, v16)
b5:
  store v11, v4 align 3
  ret v9
)";
    let mut o = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut o),
        "the arm64 object",
    );
    // MOV w16, w0 (the 4 thunks' results); BL (the hooks' 2, `spin`'s 1, the 4 thunks' 6); STP of x
    // registers at sp (the 4 thunks' 32).
    assert_eq(elf_texts_count(&o, 0xFFFFFFFF, 0x2A0003F0), 4);
    assert_eq(elf_texts_count(&o, 0xFC000000, 0x94000000), 9);
    assert_eq(elf_texts_count(&o, 0xFFC003E0, 0xA90003E0), 32);
    let mut x = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut x),
        "the x86-64 object",
    );
    let mut texts = Vector::<(usize, usize)>::new();
    elf_texts(&x, &mut texts);
    let mut r11: u32 = 0;
    for q in 0..texts.len() {
        let (at, size) = texts[q];
        for k in at..at + size - 2 {
            // MOV r11d, eax: the 4 thunks' results.
            r11 += (x[k] == 0x41 && x[k + 1] == 0x89 && x[k + 2] == 0xC3) as u32;
        }
    }
    assert_eq(r11, 4);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int64_t spin(int64_t, int64_t, int64_t, double, double *);
static int hooks;
void hook(void) {
#if defined(__aarch64__)
  __asm__ volatile("mov x0, #7\n mov x1, #7\n mov x2, #7\n mov x3, #7\n mov x4, #7\n mov x5, #7\n mov x6, #7\n mov x7, #7\n mov x8, #7\n mov x9, #7\n mov x10, #7\n mov x11, #7\n mov x12, #7\n mov x13, #7\n mov x14, #7\n mov x15, #7\n movi v0.16b, #7\n movi v1.16b, #7\n movi v2.16b, #7\n movi v3.16b, #7\n movi v4.16b, #7\n movi v5.16b, #7\n movi v6.16b, #7\n movi v7.16b, #7\n movi v8.16b, #7\n movi v9.16b, #7\n movi v10.16b, #7\n movi v11.16b, #7\n movi v12.16b, #7\n movi v13.16b, #7\n movi v14.16b, #7\n movi v15.16b, #7\n movi v16.16b, #7\n movi v17.16b, #7\n movi v18.16b, #7\n movi v19.16b, #7\n movi v20.16b, #7\n movi v21.16b, #7\n movi v22.16b, #7\n movi v23.16b, #7\n movi v24.16b, #7\n movi v25.16b, #7\n movi v26.16b, #7\n movi v27.16b, #7\n movi v28.16b, #7\n movi v29.16b, #7\n movi v30.16b, #7\n movi v31.16b, #7" ::: "x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x14", "x15", "v0", "v1", "v2", "v3", "v4", "v5", "v6", "v7", "v8", "v9", "v10", "v11", "v12", "v13", "v14", "v15", "v16", "v17", "v18", "v19", "v20", "v21", "v22", "v23", "v24", "v25", "v26", "v27", "v28", "v29", "v30", "v31");
#elif defined(__x86_64__)
  __asm__ volatile("mov $7, %%eax\n mov $7, %%ecx\n mov $7, %%edx\n mov $7, %%esi\n mov $7, %%edi\n mov $7, %%r8d\n mov $7, %%r9d\n mov $7, %%r10d\n mov $7, %%r11d\n pcmpeqd %%xmm0, %%xmm0\n pcmpeqd %%xmm1, %%xmm1\n pcmpeqd %%xmm2, %%xmm2\n pcmpeqd %%xmm3, %%xmm3\n pcmpeqd %%xmm4, %%xmm4\n pcmpeqd %%xmm5, %%xmm5\n pcmpeqd %%xmm6, %%xmm6\n pcmpeqd %%xmm7, %%xmm7\n pcmpeqd %%xmm8, %%xmm8\n pcmpeqd %%xmm9, %%xmm9\n pcmpeqd %%xmm10, %%xmm10\n pcmpeqd %%xmm11, %%xmm11\n pcmpeqd %%xmm12, %%xmm12\n pcmpeqd %%xmm13, %%xmm13\n pcmpeqd %%xmm14, %%xmm14\n pcmpeqd %%xmm15, %%xmm15" ::: "rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7", "xmm8", "xmm9", "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15");
#endif
  hooks++;
}
int main(void) {
  double f = 0;
  int64_t want = 0;
  for (int64_t i = 0; i < 5000; i++) want += i * 3 + 11;
  if (spin(5000, 3, 11, 0.5, &f) != want + 14 || f != 2500.0 || hooks != 4) return 1;
  if (spin(100, 3, 11, 0.5, &f) != 15950 || f != 50.0 || hooks != 4) return 2;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Sixteen 16-byte vectors live across a rare block's call: those the scratch v registers cannot hold take
// v8..v15, whose bytes past the low 8 a callee need not keep, so the call saves them whole around itself.
// The callee writes every vector register.
@test
fn wide_vectors_in_callee_saved_registers_survive_rare_calls() {
    let lir = M"(lir ptr 8
sym @many fn global
sym @clob fn global
fn @many
  sig (ptr, ptr, i8) -> void
b0(v0: ptr, v1: ptr, v2: i8):
  v3 = load.v4i32 v0+0 align 0
  v4 = load.v4i32 v0+16 align 0
  v5 = load.v4i32 v0+32 align 0
  v6 = load.v4i32 v0+48 align 0
  v7 = load.v4i32 v0+64 align 0
  v8 = load.v4i32 v0+80 align 0
  v9 = load.v4i32 v0+96 align 0
  v10 = load.v4i32 v0+112 align 0
  v11 = load.v4i32 v0+128 align 0
  v12 = load.v4i32 v0+144 align 0
  v13 = load.v4i32 v0+160 align 0
  v14 = load.v4i32 v0+176 align 0
  v15 = load.v4i32 v0+192 align 0
  v16 = load.v4i32 v0+208 align 0
  v17 = load.v4i32 v0+224 align 0
  v18 = load.v4i32 v0+240 align 0
  br v2, b1, b2
b1: unlikely
  call @clob() : () -> void
  jmp b2
b2:
  v19 = add.v4i32 v3, v4
  v20 = add.v4i32 v19, v5
  v21 = add.v4i32 v20, v6
  v22 = add.v4i32 v21, v7
  v23 = add.v4i32 v22, v8
  v24 = add.v4i32 v23, v9
  v25 = add.v4i32 v24, v10
  v26 = add.v4i32 v25, v11
  v27 = add.v4i32 v26, v12
  v28 = add.v4i32 v27, v13
  v29 = add.v4i32 v28, v14
  v30 = add.v4i32 v29, v15
  v31 = add.v4i32 v30, v16
  v32 = add.v4i32 v31, v17
  v33 = add.v4i32 v32, v18
  store v33, v1 align 0
  ret
)";
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
void many(const int32_t *, int32_t *, int8_t);
static int n;
void clob(void) {
#if defined(__aarch64__)
  __asm__ volatile("movi v0.16b, #7 \n movi v1.16b, #7 \n movi v2.16b, #7 \n movi v3.16b, #7 \n movi v4.16b, #7 \n movi v5.16b, #7 \n movi v6.16b, #7 \n movi v7.16b, #7 \n movi v8.16b, #7 \n movi v9.16b, #7 \n movi v10.16b, #7 \n movi v11.16b, #7 \n movi v12.16b, #7 \n movi v13.16b, #7 \n movi v14.16b, #7 \n movi v15.16b, #7 \n movi v16.16b, #7 \n movi v17.16b, #7 \n movi v18.16b, #7 \n movi v19.16b, #7 \n movi v20.16b, #7 \n movi v21.16b, #7 \n movi v22.16b, #7 \n movi v23.16b, #7 \n movi v24.16b, #7 \n movi v25.16b, #7 \n movi v26.16b, #7 \n movi v27.16b, #7 \n movi v28.16b, #7 \n movi v29.16b, #7 \n movi v30.16b, #7 \n movi v31.16b, #7" ::: "v0", "v1", "v2", "v3", "v4", "v5", "v6", "v7", "v8", "v9", "v10", "v11", "v12", "v13", "v14", "v15", "v16", "v17", "v18", "v19", "v20", "v21", "v22", "v23", "v24", "v25", "v26", "v27", "v28", "v29", "v30", "v31");
#elif defined(__x86_64__)
  __asm__ volatile("pcmpeqd %%xmm0, %%xmm0 \n pcmpeqd %%xmm1, %%xmm1 \n pcmpeqd %%xmm2, %%xmm2 \n pcmpeqd %%xmm3, %%xmm3 \n pcmpeqd %%xmm4, %%xmm4 \n pcmpeqd %%xmm5, %%xmm5 \n pcmpeqd %%xmm6, %%xmm6 \n pcmpeqd %%xmm7, %%xmm7 \n pcmpeqd %%xmm8, %%xmm8 \n pcmpeqd %%xmm9, %%xmm9 \n pcmpeqd %%xmm10, %%xmm10 \n pcmpeqd %%xmm11, %%xmm11 \n pcmpeqd %%xmm12, %%xmm12 \n pcmpeqd %%xmm13, %%xmm13 \n pcmpeqd %%xmm14, %%xmm14 \n pcmpeqd %%xmm15, %%xmm15" ::: "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7", "xmm8", "xmm9", "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15");
#endif
  n++;
}
int main(void) {
  int32_t in[64], out[4], want[4] = {0, 0, 0, 0};
  for (int i = 0; i < 64; i++) { in[i] = i * 7 + 1; want[i % 4] += in[i]; }
  for (int f = 0; f < 2; f++) {
    many(in, out, (int8_t)f);
    for (int l = 0; l < 4; l++) if (out[l] != want[l]) return 1 + f;
  }
  return n == 1 ? 0 : 3;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Returned values that take the return register or a dying argument's home: a shift loop unrolled by 4
// whose remainder loop and exit take the registers its last values leave (`home_dying` when the value
// already took a loop parameter's register over), a bit count and a constant minus a leading zero count
// that the return reads (`next_reg`, a constant's temporary given to the result: `take_dying`), a select
// of a sum or 0 that writes over the sum (x86-64 `select_op`).
@test
fn returned_values_take_their_registers_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @shl fn global
sym @pop fn global
sym @lg2 fn global
sym @inc_or_zero fn global
fn @shl
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 4
  v2 = iconst.i32 1
  v3 = iconst.i32 0
  v4 = iconst.i32 -4
  v5 = and.i32 v0, v4
  v6 = icmp.ne v5, v3
  br v6, b2(v3, v2), b3(v3, v2)
b1(v7: i32, v8: i32):
  v9 = shl.i32 v7, v2
  v10 = add.i32 v8, v2
  v11 = icmp.ult v10, v0
  br v11, b1(v9, v10), b5
b2(v12: i32, v13: i32):
  v14 = shl.i32 v13, v1
  v15 = add.i32 v12, v1
  v16 = icmp.ne v15, v5
  br v16, b2(v15, v14), b3(v15, v14)
b3(v17: i32, v18: i32):
  v19 = icmp.ult v17, v0
  br v19, b1(v18, v17), b4(v18)
b4(v20: i32):
  ret v20
b5:
  ret v9
fn @pop
  sig (i64) -> i64
b0(v0: i64):
  v1 = popcnt.i64 v0
  ret v1
fn @lg2
  sig (i32) -> i32
b0(v0: i32):
  v1 = clz.i32 v0
  v2 = iconst.i32 32
  v3 = sub.i32 v2, v1
  ret v3
fn @inc_or_zero
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = add.i64 v1, v2
  v4 = iconst.i64 0
  v5 = icmp.ne v0, v4
  v6 = select.i64 v5, v3, v4
  ret v6
)";
    let drv = M"(#include <stdint.h>
uint32_t shl(uint32_t);
int64_t pop(int64_t);
uint32_t lg2(uint32_t);
int64_t inc_or_zero(int64_t, int64_t);
int main(void) {
  for (int64_t c = -1; c < 2; c++)
    for (int64_t x = -2; x < 3; x++)
      if (inc_or_zero(c, x) != (c != 0 ? x + 1 : 0)) return 4;
  for (uint32_t n = 0; n < 40; n++)
    if (shl(n) != (n < 32 ? 1u << n : 0u)) return 1;
  for (int k = 0; k < 64; k++) {
    uint64_t x = 0x9E3779B97F4A7C15ull >> k;
    if (pop((int64_t)x) != __builtin_popcountll(x)) return 2;
    uint32_t y = (uint32_t)(x >> 32) >> (k & 31);
    if (lg2(y) != (y == 0 ? 0u : 32u - (uint32_t)__builtin_clz(y))) return 3;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_popcnt(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A function's calls weigh how often their blocks run per entry (`place::calls_of`, `ob::CALL_UNIT` per
// run, `lv::Live::frequencies`' estimate): the call in the loop's header eight times, the one after the
// loop half a time (the header's two edges share its runs, and the one that leaves the loop brings eight
// times less). Each object format carries
// the records in its section the link reads and drops (`ob::CALLS_ELF`, `ob::CALLS_MACHO`, `ob::CALLS_COFF`),
// with the format's symbol numbers; without functions in sections of their own, none.
@test
fn an_objects_calls_weigh_their_blocks_runs() {
    let lir = M"(lir ptr 8
sym @f fn global
sym @g fn global
sym @h fn global
fn @f
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  jmp b1(v1, v1)
b1(v3: i64, v4: i64):
  v5 = call.i64 @g(v3) : (i64) -> i64
  v6 = add.i64 v4, v5
  v7 = add.i64 v3, v2
  v8 = icmp.ult v7, v0
  br v8, b1(v7, v6), b2
b2:
  v9 = call.i64 @h(v6) : (i64) -> i64
  ret v9
)";
    for (os, isa) in [("linux", "aarch64"), ("linux", "x86_64"), ("macos", "aarch64"), ("windows", "x86_64")] {
        let mut obj = Vector::<u8>::new();
        assert(object_of(lir, tgt::axis_index(os, false), tgt::axis_index(isa, true), SPLIT, &mut obj), "the object");
        let (off, size) = calls_section(&obj);
        assert_eq(size, 24);
        let (f, g, h) = (sym_named(&obj, "f"), sym_named(&obj, "g"), sym_named(&obj, "h"));
        assert(f != NONE && g != NONE && h != NONE, "the symbols");
        assert_eq(le_at(&obj, off, 4) as u32, f);
        assert_eq(le_at(&obj, off + 4, 4) as u32, g);
        assert_eq(le_at(&obj, off + 8, 4) as u32, 8 * ob::CALL_UNIT);
        assert_eq(le_at(&obj, off + 12, 4) as u32, f);
        assert_eq(le_at(&obj, off + 16, 4) as u32, h);
        assert_eq(le_at(&obj, off + 20, 4) as u32, ob::CALL_UNIT);
        obj.truncate(0);
        assert(object_of(lir, tgt::axis_index(os, false), tgt::axis_index(isa, true), 0, &mut obj), "the object");
        assert_eq(calls_section(&obj).1, 0);
    }
}

// The file offset and size of the call records' section of object `o` (ELF, Mach-O or COFF); size 0 when
// it has none.
fn calls_section(o: &Vector<u8>) (usize, usize) {
    if le_at(o, 0, 4) == 0x464C457F {
        let shoff = le_at(o, 0x28, 8) as usize;
        let shsize = le_at(o, 0x3A, 2) as usize;
        let strs = le_at(o, shoff + le_at(o, 0x3E, 2) as usize * shsize + 0x18, 8) as usize;
        for k in 0..le_at(o, 0x3C, 2) as usize {
            let sh = shoff + k * shsize;
            if cstr_is(o, strs + le_at(o, sh, 4) as usize, ob::CALLS_ELF) {
                return (le_at(o, sh + 0x18, 8) as usize, le_at(o, sh + 0x20, 8) as usize);
            }
        }
        return (0, 0);
    }
    if le_at(o, 0, 4) == 0xFEEDFACF {
        // The one segment command after the header: its sections, 80 bytes each.
        for k in 0..le_at(o, 32 + 64, 4) as usize {
            let sh = 32 + 72 + 80 * k;
            if cstr_is(o, sh, ob::CALLS_MACHO) && cstr_is(o, sh + 16, "__DWARF") {
                return (le_at(o, sh + 48, 4) as usize, le_at(o, sh + 40, 8) as usize);
            }
        }
        return (0, 0);
    }
    assert_eq(le_at(o, 0, 2), 0x8664);
    let strs = le_at(o, 8, 4) as usize + 18 * le_at(o, 12, 4) as usize;
    for k in 0..le_at(o, 2, 2) as usize {
        let sh = 20 + 40 * k;
        // A long name: "/" and its offset in the string table, in decimal.
        if o[sh] == b'/' {
            let mut v: usize = 0;
            let mut i = sh + 1;
            while i < sh + 8 && o[i] >= b'0' && o[i] <= b'9' {
                v = v * 10 + (o[i] - b'0') as usize;
                i += 1;
            }
            if cstr_is(o, strs + v, ob::CALLS_COFF) {
                return (le_at(o, sh + 20, 4) as usize, le_at(o, sh + 16, 4) as usize);
            }
        }
    }
    return (0, 0);
}

// Whether the NUL-terminated name at `at` of `o` is `s`.
const fn cstr_is(o: &Vector<u8>, at: usize, s: str) bool {
    for i in 0..s.len() {
        if at + i >= o.len() || o[at + i] != s.byte_at(i) {
            return false;
        }
    }
    return at + s.len() < o.len() && o[at + s.len()] == 0;
}

// The symbol table index of the symbol named `name` (Mach-O: `_name`) of object `o` (ELF, Mach-O or COFF),
// NONE when it has none.
const fn sym_named(o: &Vector<u8>, name: str) u32 {
    if le_at(o, 0, 4) == 0x464C457F {
        let shoff = le_at(o, 0x28, 8) as usize;
        let shsize = le_at(o, 0x3A, 2) as usize;
        for k in 0..le_at(o, 0x3C, 2) as usize {
            let sh = shoff + k * shsize;
            if le_at(o, sh + 4, 4) != 2 {
                continue;
            }
            let strs = le_at(o, shoff + le_at(o, sh + 0x28, 4) as usize * shsize + 0x18, 8) as usize;
            let off = le_at(o, sh + 0x18, 8) as usize;
            for q in 0..le_at(o, sh + 0x20, 8) as usize / 24 {
                if cstr_is(o, strs + le_at(o, off + 24 * q, 4) as usize, name) {
                    return q as u32;
                }
            }
        }
        return NONE;
    }
    if le_at(o, 0, 4) == 0xFEEDFACF {
        let mut at: usize = 32;
        for _ in 0..le_at(o, 16, 4) as usize {
            if le_at(o, at, 4) == 2 {
                let (symoff, nsyms, stroff) = (
                    le_at(o, at + 8, 4) as usize,
                    le_at(o, at + 12, 4) as usize,
                    le_at(o, at + 16, 4) as usize
                );
                for k in 0..nsyms {
                    let n = stroff + le_at(o, symoff + 16 * k, 4) as usize;
                    if o[n] == b'_' && cstr_is(o, n + 1, name) {
                        return k as u32;
                    }
                }
            }
            at += le_at(o, at + 4, 4) as usize;
        }
        return NONE;
    }
    let (symtab, nsym) = (le_at(o, 8, 4) as usize, le_at(o, 12, 4) as usize);
    let mut k: usize = 0;
    // Each step reads a symbol and skips its auxiliary records.
    while k < nsym {
        let y = symtab + 18 * k;
        let inline = le_at(o, y, 4) != 0;
        if inline && cstr_is(o, y, name) || !inline && cstr_is(
            o,
            symtab + 18 * nsym + le_at(o, y + 4, 4) as usize,
            name,
        ) {
            return k as u32;
        }
        k += 1 + o[y + 17] as usize;
    }
    return NONE;
}

// A call's aggregate result in registers that loads alone read stays in those registers: the loads fold
// into no memory operand (`lv::result_load`) and its slot has no memory (`rslot`); the swap of the two parts
// for the return breaks its cycle through r11 (x86-64 `scratch`). `n`, read before the call only, takes no
// callee-saved register (its range ends at its last read in the call's block, `lv::Live::last_read`): arm64
// saves no x19. It gives the C results.
@test
fn call_results_in_registers_stay_there() {
    let lir = M"(lir ptr 8
sym @fp fn global
fn @fp
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (i32) -> l0
  slot s0 size 16 align 3
b0(v0: i32, v1: ptr):
  v2 = slotaddr s0
  v3 = iconst.i32 0
  v4 = iconst.i32 1
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  v7 = icmp.eq v0, v3
  br v7, b2, b1
b1:
  v8 = sub.i32 v0, v4
  call @fp(v8, v2) : (i32) -> l0
  v9 = load.i64 v2 align 3
  v10 = load.i64 v2+8 align 3
  v11 = add.i64 v9, v10
  store v10, v1 align 3
  store v11, v1+8 align 3
  ret
b2:
  store v5, v1 align 3
  store v6, v1+8 align 3
  ret
)";
    let drv = "#include <stdint.h>\ntypedef struct { uint64_t a, b; } P;\nP fp(uint32_t);\nint main(void) {\n  uint64_t a = 0, b = 1;\n  for (uint32_t n = 0; n < 60; n++) {\n    P p = fp(n);\n    if (p.a != a || p.b != b) return 1;\n    uint64_t t = a + b; a = b; b = t;\n  }\n  return 0;\n}\n";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    assert(!rsp_moves(&obj), "a store of the result");
    let mut a64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a64), "the object");
    // `stp xN, x19, [sp, #-d]!`: x19 saved.
    assert_eq(elf_text_count(&a64, 0xFFC07C00, 0xA9804C00), 0);
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// 32- and 64-byte vectors passed to and returned from calls, in a body that holds them in registers: with
// AVX2 and 32-byte vector registers (`vec 32`) in ymm registers, with AVX-512 and 64-byte ones (`vec 64`)
// in zmm registers, which no `vzeroupper` before the call or the return clears; a sibling call too.
@test
fn wide_vectors_cross_calls() {
    let lir = M"(lir ptr 8
sym @twice fn global noinline
sym @again fn global noinline
sym @wide fn global
fn @twice
  sig (v8i32) -> v8i32
b0(v0: v8i32):
  v1 = add.v8i32 v0, v0
  ret v1
fn @again
  sig (v8i32) -> v8i32
b0(v0: v8i32):
  v1 = sub.v8i32 v0, v0
  v2 = add.v8i32 v1, v0
  v3 = call.v8i32 @twice(v2) : (v8i32) -> v8i32
  ret v3
fn @wide
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v8i32 v1 align 0
  v3 = add.v8i32 v2, v2
  v4 = call.v8i32 @twice(v3) : (v8i32) -> v8i32
  v5 = call.v8i32 @again(v4) : (v8i32) -> v8i32
  v6 = add.v8i32 v5, v2
  store v6, v0 align 0
  ret
)";
    let drv = M"(#include <stdint.h>
void wide(int32_t *, const int32_t *);
int main(void) {
  int32_t a[8], o[8];
  for (int i = 0; i < 8; i++) a[i] = i * 1000 - 3000;
  wide(o, a);
  for (int i = 0; i < 8; i++) if (o[i] != a[i] * 9) return i + 1;
  return 0;
}
)";
    let ymm = format("lir ptr 8 vec 32\n{}", lir.slice(10, lir.len()));
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(&ymm, tgt::axis_index("linux", false), x64, WIDE | TAIL, &mut obj), "the AVX2 object");
    assert(
        object_of(&ymm, tgt::axis_index("windows", false), x64, WIDE | TAIL, &mut obj),
        "the Microsoft x64 AVX2 object",
    );
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_native_with(lir, drv, TAIL), 0);
    assert_eq(run_wide(&ymm, drv), 0);
    // The same with 16 lanes.
    let zlir = String::from_str(lir).replace("v8i32", "v16i32");
    let zmm = format("lir ptr 8 vec 64\n{}", zlir.as_str().slice(10, zlir.len()));
    let zdrv = String::from_str(drv).replace("[8]", "[16]").replace("i < 8", "i < 16");
    assert(object_of(&zmm, tgt::axis_index("linux", false), x64, Z512 | TAIL, &mut obj), "the AVX-512 object");
    assert(
        object_of(&zmm, tgt::axis_index("windows", false), x64, Z512 | TAIL, &mut obj),
        "the Microsoft x64 AVX-512 object",
    );
    assert_eq(run_native(&zlir, &zdrv), 0);
    assert_eq(run_zmm(&zmm, &zdrv), 0);
}

// A rare block's call whose result a later join reads, in a body with more long-lived values than
// register homes: the result holds a register over those blocks (`Live::spans`), which it takes at its
// call. The registers saved around a rare call (`save_scratch`) come back after it, so a register that
// held the result from the block's start would come back over it.
@test
fn a_rare_calls_result_takes_its_register_at_the_call() {
    let n: u32 = 13;
    let mut lir = String::from(
        "lir ptr 8\nsym @bump fn global\nsym @late fn global\nfn @late\n  sig (ptr, i64) -> i64\nb0(v0: ptr, v1: i64):\n  v2 = call.i64 @bump(v1) : (i64) -> i64\n",
    );
    for k in 0..n {
        lir.push_str(format("  v{} = load.i64 v0+{} align 3\n", 3 + k, 8 * k).as_str());
    }
    let z = 3 + n;
    lir.push_str(
        format(
            "  v{} = iconst.i64 0\n  v{} = iconst.i64 2\n  v{} = icmp.ult v1, v{}\n  br v{}, b1, b4(v2)\n",
            z,
            z + 1,
            z + 2,
            z + 1,
            z + 2,
        ).as_str(),
    );
    lir.push_str(
        format(
            "b1: unlikely\n  v{} = call.i64 @bump(v2) : (i64) -> i64\n  v{} = call.i64 @bump(v{}) : (i64) -> i64\n  v{} = icmp.eq v1, v{}\n  br v{}, b2, b3(v{})\n",
            z + 3,
            z + 4,
            z + 3,
            z + 5,
            z,
            z + 5,
            z + 4,
        ).as_str(),
    );
    lir.push_str(format("b2:\n  v{} = add.i64 v{}, v{}\n  jmp b3(v{})\n", z + 6, z + 4, z + 1, z + 6).as_str());
    // A join reads the first call's result: no block before it leaves that in a register.
    lir.push_str(
        format("b3(v{}: i64):\n  v{} = add.i64 v{}, v{}\n  jmp b4(v{})\n", z + 7, z + 8, z + 3, z + 7, z + 8).as_str(),
    );
    let mut cur = z + 9;
    lir.push_str(format("b4(v{}: i64):\n", cur).as_str());
    for k in 0..n {
        lir.push_str(format("  v{} = add.i64 v{}, v{}\n", cur + 1, cur, 3 + k).as_str());
        cur += 1;
    }
    // The pointer and the count live to the end too.
    lir.push_str(
        format(
            "  v{} = load.i64 v0 align 3\n  v{} = add.i64 v{}, v{}\n  v{} = add.i64 v{}, v1\n  ret v{}\n",
            cur + 1,
            cur + 2,
            cur,
            cur + 1,
            cur + 3,
            cur + 2,
            cur + 3,
        ).as_str(),
    );
    let mut obj = Vector::<u8>::new();
    let a64 = tgt::axis_index("aarch64", true);
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(&lir, tgt::axis_index("macos", false), a64, 0, &mut obj), "the macOS arm64 object");
    assert(object_of(&lir, tgt::axis_index("linux", false), a64, 0, &mut obj), "the Linux arm64 object");
    assert(object_of(&lir, tgt::axis_index("linux", false), x64, 0, &mut obj), "the Linux x86-64 object");
    assert(object_of(&lir, tgt::axis_index("windows", false), x64, 0, &mut obj), "the Windows object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nuint64_t late(const uint64_t *, uint64_t);\nuint64_t bump(uint64_t x) { return x * 3 + 1; }\nint main(void) {\n  uint64_t a[13], s = 0;\n  for (int k = 0; k < 13; k++) { a[k] = (uint64_t)k * 1000003 + 1; s += a[k]; }\n  s += a[0];\n  /* bump: 0, 1, 4, 13, 40. */\n  if (late(a, 0) != 4 + 13 + 2 + s) return 1;\n  if (late(a, 1) != 13 + 40 + s + 1) return 2;\n  if (late(a, 5) != 16 + s + 5) return 3;\n  return 0;\n}\n";
    assert_eq(run_native(&lir, drv), 0);
}

// Sibling calls (`Package.tail`): a call whose result its block returns at once jumps to its callee after
// the caller's epilogue, so mutual recursion ten million deep runs in a constant stack; through a pointer
// too, after a call that keeps a value in a callee-saved register, which the epilogue restores, and before
// a block that returns at the body's end, which keeps the epilogue. They compile for x86-64 on every host.
@test
fn sibling_calls_run_in_a_constant_stack() {
    let lir = M"(lir ptr 8
sym @g fn global noinline
sym @even fn global
sym @odd fn global
sym @apply fn global
sym @framed fn global
sym @pick fn global
fn @g
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = mul.i64 v0, v1
  ret v2
fn @even
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.eq v0, v1
  br v2, b1, b2
b1:
  v3 = iconst.i64 1
  ret v3
b2:
  v4 = iconst.i64 1
  v5 = sub.i64 v0, v4
  v6 = call.i64 @odd(v5) : (i64) -> i64
  ret v6
fn @odd
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.eq v0, v1
  br v2, b1, b2
b1:
  ret v1
b2:
  v3 = iconst.i64 1
  v4 = sub.i64 v0, v3
  v5 = call.i64 @even(v4) : (i64) -> i64
  ret v5
fn @apply
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = call.ind.i64 v0(v1) : (i64) -> i64
  ret v2
fn @framed
  sig (i64) -> i64
b0(v0: i64):
  v1 = call.i64 @g(v0, v0) : (i64, i64) -> i64
  v2 = add.i64 v1, v0
  v3 = call.i64 @g(v2, v1) : (i64, i64) -> i64
  ret v3
fn @pick
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 10
  v2 = icmp.sgt v0, v1
  br v2, b2, b1
b1:
  v3 = iconst.i64 2
  v4 = call.i64 @g(v0, v3) : (i64, i64) -> i64
  ret v4
b2:
  ret v0
)";
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("linux", false), x64, TAIL, &mut obj), "the System V object");
    assert(object_of(lir, tgt::axis_index("windows", false), x64, TAIL, &mut obj), "the Microsoft x64 object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int64_t even(int64_t);
int64_t odd(int64_t);
int64_t apply(int64_t (*)(int64_t), int64_t);
int64_t framed(int64_t);
int64_t pick(int64_t);
static int64_t neg(int64_t x) { return -x; }
int main(void) {
  if (even(10000000) != 1 || odd(10000001) != 1 || even(7) != 0) return 1;
  if (apply(neg, 5) != -5) return 2;
  if (framed(3) != 108) return 3;
  if (pick(4) != 8 || pick(11) != 11) return 4;
  return 0;
}
)";
    assert_eq(run_native_with(lir, drv, TAIL), 0);
}

// x86-64 shrink-wrapping of a call outside rare blocks: the entry tests and returns without a frame, and
// the frame's set-up runs before the call's block alone (in place, not in a stub, which jumps to the
// block). The block the call's block alone reaches comes after it. A value that lives across the call is
// saved around it, the frame still on the call's path; three of them cost more than a frame at the entry
// (`Live::frame_pays`), which keeps it.
@test
fn a_warm_call_sets_the_frame_up_in_its_block_alone() {
    let lir = M"(lir ptr 8
sym @half fn global
sym @leaf fn global
fn @half
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.eq v0, v1
  br v2, b2, b1
b1:
  v3 = call.i64 @leaf(v0) : (i64) -> i64
  v4 = icmp.eq v3, v1
  br v4, b2, b3
b2:
  ret v1
b3:
  v5 = add.i64 v3, v3
  ret v5
fn @leaf
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = lshr.i64 v0, v1
  ret v2
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    // `half` starts with `test rdi, rdi`, not a push or `sub rsp`.
    let (off, _) = elf_text(&obj);
    assert(obj[off] == 0x48 && obj[off + 1] == 0x85 && obj[off + 2] == 0xFF, "no frame before the test");
    // `push rbp; mov rbp, rsp`, not followed by a jump (a stub's).
    let pro: [u8; 4] = [0x55, 0x48, 0x89, 0xE5];
    assert(holds(&obj, pro[0..4]), "the prologue");
    let mut stub = false;
    for k in 0..obj.len() - 4 {
        stub = stub || obj[k] == 0x55 && obj[k + 1] == 0x48 && obj[k + 2] == 0x89 && obj[k + 3] == 0xE5 && (obj[k + 4] == 0xE9 || obj[k + 4] == 0xEB);
    }
    assert(!stub, "the prologue in place");
    let kept = M"(lir ptr 8
sym @keep fn global
sym @leaf fn global ext
fn @keep
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.eq v0, v1
  br v2, b2, b1
b1:
  v3 = call.i64 @leaf(v0) : (i64) -> i64
  v4 = add.i64 v3, v0
  ret v4
b2:
  ret v1
)";
    let mut ko = Vector::<u8>::new();
    assert(
        object_of(kept, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut ko),
        "the kept object",
    );
    let (ko0, _) = elf_text(&ko);
    assert(ko[ko0] == 0x48 && ko[ko0 + 1] == 0x85 && ko[ko0 + 2] == 0xFF, "no frame before the test, one value saved");
    let many = M"(lir ptr 8
sym @many fn global
sym @leaf fn global ext
fn @many
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = icmp.eq v0, v3
  br v4, b2, b1
b1:
  v5 = call.i64 @leaf(v0) : (i64) -> i64
  v6 = add.i64 v5, v0
  v7 = add.i64 v6, v1
  v8 = add.i64 v7, v2
  ret v8
b2:
  ret v3
)";
    let mut mo = Vector::<u8>::new();
    assert(
        object_of(many, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut mo),
        "the object of three values",
    );
    let (mo0, _) = elf_text(&mo);
    assert(mo[mo0] == 0x48 && mo[mo0 + 1] == 0x85 && mo[mo0 + 2] == 0xFF, "shrink-wrapped test first");
    assert(holds(&mo, pro[0..4]), "the prologue on the call path");
    let drv = "#include <stdint.h>\nint64_t half(int64_t);\nint main(void) {\n  if (half(0) != 0 || half(1) != 0 || half(10) != 10 || half(-4) != -4) return 1;\n  return 0;\n}\n";
    if cli::has_cc() && tgt::host_isa() == tgt::axis_index("x86_64", true) {
        assert_eq(run_native(lir, drv), 0);
    }
}

// A call outside rare blocks sets the frame up on its path on arm64 too: the entry tests the parameter in
// the register it arrived in and returns with no frame (its first word is no `stp` that moves sp), and a
// value that lives across the call holds a callee-saved register on the call's path, which the frame's
// setup saves. Of five such values, three hold callee-saved registers there, and two stay in the registers
// they arrived in (x2 and x3) up to the call, which saves them around itself with one `stp`. The call's
// argument is still in x0, the register the edge's move read: no move brings it back. The functions give
// the C results on the host.
@test
fn a_call_outside_rare_blocks_sets_the_frame_up_on_its_path() {
    let one = M"(lir ptr 8
sym @keep fn global
sym @leaf fn global ext
fn @keep
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.eq v0, v1
  br v2, b2, b1
b1:
  v3 = call.i64 @leaf(v0) : (i64) -> i64
  v4 = add.i64 v3, v0
  ret v4
b2:
  ret v1
)";
    let five = M"(lir ptr 8
sym @five fn global
sym @leaf fn global ext
fn @five
  sig (i64, i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64):
  v5 = iconst.i64 0
  v6 = icmp.eq v0, v5
  br v6, b2, b1
b1:
  v7 = call.i64 @leaf(v0) : (i64) -> i64
  v8 = add.i64 v7, v0
  v9 = add.i64 v8, v1
  v10 = add.i64 v9, v2
  v11 = add.i64 v10, v3
  v12 = add.i64 v11, v4
  ret v12
b2:
  ret v5
)";
    let a64 = tgt::axis_index("aarch64", true);
    let mut o1 = Vector::<u8>::new();
    assert(object_of(one, tgt::axis_index("linux", false), a64, 0, &mut o1), "the object of one value");
    let (t1, _) = elf_text(&o1);
    // `cbz` or `cbnz` of x0.
    assert((le_at(&o1, t1, 4) as u32 & 0x7E00001F) == 0x34000000, "the entry tests x0, with no frame");
    // `stp x20, x19, [sp, #-32]!`.
    assert(elf_text_count(&o1, 0xFFFFFFFF, 0xA9BE4FF4) == 1, "the frame on the call's path, with the value's register");
    // `mov x19, x0`, then `bl`: x0 still holds the argument, which no move brings back.
    let kept: [u8; 8] = [0xF3, 0x03, 0x00, 0xAA, 0, 0, 0, 0x94];
    assert(holds(&o1, kept[0..8]), "the argument stays in the register the value left");
    let mut o5 = Vector::<u8>::new();
    assert(object_of(five, tgt::axis_index("linux", false), a64, 0, &mut o5), "the object of five values");
    let (t5, _) = elf_text(&o5);
    assert((le_at(&o5, t5, 4) as u32 & 0x7E00001F) == 0x34000000, "the entry tests x0, with no frame, five values");
    // Pre-indexed frame setup on the call's path (`stp x*, x*, [sp, #-imm]!`), and zero caller-saved
    // stack spills (all 5 values live in callee-saved registers x19..x23).
    assert_eq(elf_text_count(&o5, 0xFFC003E0, 0xA98003E0), 1);
    assert_eq(elf_text_count(&o5, 0xFFC003E0, 0xF90003E0), 0);
    // No move restores x0 right before `bl`: x0 still holds the argument it arrived in.
    assert_eq(elf_text_count(&o5, 0xFFE0FFFF, 0xAA0003E0), 0);
    let both = M"(lir ptr 8
sym @keep fn global
sym @five fn global
sym @leaf fn global ext
fn @keep
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.eq v0, v1
  br v2, b2, b1
b1:
  v3 = call.i64 @leaf(v0) : (i64) -> i64
  v4 = add.i64 v3, v0
  ret v4
b2:
  ret v1
fn @five
  sig (i64, i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64):
  v5 = iconst.i64 0
  v6 = icmp.eq v0, v5
  br v6, b2, b1
b1:
  v7 = call.i64 @leaf(v0) : (i64) -> i64
  v8 = add.i64 v7, v0
  v9 = add.i64 v8, v1
  v10 = add.i64 v9, v2
  v11 = add.i64 v10, v3
  v12 = add.i64 v11, v4
  ret v12
b2:
  ret v5
)";
    // `leaf` writes every caller-saved register it may: a value not saved around the call is lost.
    let drv = "#include <stdint.h>\nint64_t keep(int64_t);\nint64_t five(int64_t, int64_t, int64_t, int64_t, int64_t);\n__attribute__((noinline)) int64_t leaf(int64_t x) {\n  volatile int64_t a[16];\n  for (int i = 0; i < 16; i++) a[i] = x * (i + 3);\n  int64_t s = 0;\n  for (int i = 0; i < 16; i++) s += a[i];\n  return s - x * 183 + 100;\n}\nint main(void) {\n  if (keep(0) != 0 || keep(7) != 2 || keep(-3) != 142) return 1;\n  if (five(0, 1, 2, 3, 4) != 0 || five(5, 1, 2, 3, 4) != 40) return 2;\n  return 0;\n}\n";
    if cli::has_cc() {
        assert_eq(run_native(both, drv), 0);
    }
}

// Values that live past several calls outside rare blocks hold callee-saved registers on the calls' path
// alone: the entry tests and returns with no frame, the edge into that path sets the frame up, saves the
// registers and moves the values into them (on arm64 from the registers they arrived in: the entry
// moves nothing), and no call saves a register around itself; the unwind rules of that path name the
// saved registers. A call in a loop: the frame is set up once, before the loop. The functions give the
// C results on the host.
@test
fn values_past_several_calls_hold_callee_saved_registers_on_the_calls_path() {
    let head = "lir ptr 8\nsym @two fn global\nsym @lp fn global\nsym @leaf fn global ext\n";
    let two = M"(fn @two
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.eq v0, v2
  br v3, b2, b1
b1:
  v4 = call.i64 @leaf(v0) : (i64) -> i64
  v5 = call.i64 @leaf(v4) : (i64) -> i64
  v6 = call.i64 @leaf(v5) : (i64) -> i64
  v7 = add.i64 v6, v1
  v8 = add.i64 v7, v0
  ret v8
b2:
  ret v1
)";
    let lp = M"(fn @lp
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.eq v0, v2
  br v3, b4, b1(v2, v2)
b1(v4: i64, v5: i64):
  v6 = icmp.ult v4, v0
  br v6, b2, b3
b2:
  v7 = call.i64 @leaf(v4) : (i64) -> i64
  v8 = add.i64 v5, v7
  v9 = iconst.i64 1
  v10 = add.i64 v4, v9
  jmp b1(v10, v8)
b3:
  v11 = add.i64 v5, v1
  ret v11
b4:
  ret v1
)";
    let texts: [String; 2] = [format("{}{}", head, two), format("{}{}", head, lp)];
    let linux = tgt::axis_index("linux", false);
    for k in 0..2usize {
        let mut o = Vector::<u8>::new();
        assert(object_of(&texts[k], linux, tgt::axis_index("aarch64", true), 0, &mut o), "the arm64 object");
        let (t, _) = elf_text(&o);
        assert((le_at(&o, t, 4) as u32 & 0xFFC00000) != 0xA9800000, "arm64: no frame at the entry");
        // `stp x29, x30, [sp, #n]`, after the callee-saved pair's `stp` that moves sp.
        assert(elf_text_count(&o, 0xFFC07FFF, 0xA9007BFD) == 1, "arm64: the frame set up once");
        let mut x = Vector::<u8>::new();
        assert(object_of(&texts[k], linux, tgt::axis_index("x86_64", true), 0, &mut x), "the x86-64 object");
        // `test rdi, rdi` first; `push rbp; mov rbp, rsp; push rbx` once.
        let (xt, _) = elf_text(&x);
        assert(x[xt] == 0x48 && x[xt + 1] == 0x85 && x[xt + 2] == 0xFF, "x86-64: no frame before the test");
        let pro: [u8; 5] = [0x55, 0x48, 0x89, 0xE5, 0x53];
        assert(holds(&x, pro[0..5]), "x86-64: the frame and a pushed register");
        // `cbz` or `cbnz` of x0: the parameter stays in the register it arrives in up to the frame's edge.
        assert((le_at(&o, t, 4) as u32 & 0x7E00001F) == 0x34000000, "arm64: the entry tests x0");
        if k == 0 {
            // `mov x19, x0; mov x20, x1; bl`; `mov rbx, rdi; mov [rsp], rsi; call`: the first argument is
            // still in the register the edge's move read (the second folds its single post-call read).
            let ain: [u8; 12] = [0xF3, 0x03, 0x00, 0xAA, 0xF4, 0x03, 0x01, 0xAA, 0, 0, 0, 0x94];
            assert(holds(&o, ain[0..12]), "arm64: no move of the argument back");
            let xin: [u8; 8] = [0x48, 0x89, 0xFB, 0x48, 0x89, 0x34, 0x24, 0xE8];
            let xin_csr: [u8; 7] = [0x48, 0x89, 0xFB, 0x49, 0x89, 0xF4, 0xE8];
            assert(holds(&x, xin[0..8]) || holds(&x, xin_csr[0..7]), "x86-64: no move of the argument back");
            // Three `bl` in a row; `call; mov rdi, rax; call; mov rdi, rax; call`.
            let bls: [u8; 12] = [0, 0, 0, 0x94, 0, 0, 0, 0x94, 0, 0, 0, 0x94];
            assert(holds(&o, bls[0..12]), "arm64: no register saved around a call");
            let calls: [u8; 21] = [
                0xE8,
                0,
                0,
                0,
                0,
                0x48,
                0x89,
                0xC7,
                0xE8,
                0,
                0,
                0,
                0,
                0x48,
                0x89,
                0xC7,
                0xE8,
                0,
                0,
                0,
                0,
            ];
            assert(holds(&x, calls[0..21]), "x86-64: no register saved around a call");
            // The unwind rules of the framed code name the saved registers: the CFA is x29 + 16 with x29,
            // x30, x19 and x20 below it; rbp + 16 with rbp and rbx below it.
            let arules: [u8; 13] = [0x0C, 0x1D, 0x10, 0x9D, 0x02, 0x9E, 0x01, 0x05, 0x13, 0x03, 0x05, 0x14, 0x04];
            assert(holds(&o, arules[0..13]), "arm64: the unwind rules of the saved pair");
            let xrules: [u8; 8] = [0x0E, 0x10, 0x86, 0x02, 0x0D, 0x06, 0x83, 0x03];
            assert(holds(&x, xrules[0..8]), "x86-64: the unwind rules of the pushed registers");
        }
    }
    let drv = "#include <stdint.h>\nint64_t two(int64_t, int64_t);\nint64_t lp(int64_t, int64_t);\n__attribute__((noinline)) int64_t leaf(int64_t x) {\n  volatile int64_t a[16];\n  for (int i = 0; i < 16; i++) a[i] = x * (i + 3);\n  int64_t s = 0;\n  for (int i = 0; i < 16; i++) s += a[i];\n  return s - x * 183 + 100;\n}\nint main(void) {\n  if (two(0, 9) != 9 || two(5, 9) != 4239) return 1;\n  if (lp(0, 7) != 7 || lp(3, 7) != 262) return 2;\n  return 0;\n}\n";
    if cli::has_cc() {
        assert_eq(run_native(format("{}{}{}", head, two, lp).as_str(), drv), 0);
    }
}

// A register saved around a call is loaded back only when it still holds the saved value. Here a block
// parameter's last read on the call's path is before the call, and a rare block laid out after the
// call's block reads it too, so the save takes it for live; the call's result, which lives past its
// block, takes the parameter's register. The result must reach its readers.
@test
fn a_saved_register_the_result_took_is_not_loaded_back() {
    let lir = M"(lir ptr 8
sym @pick fn global
sym @leaf fn global ext
sym @slow fn global ext
fn @pick
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = ptradd v0+8
  v4 = icmp.eq v1, v2
  br v4, b6, b1(v3)
b1(v5: ptr):
  v6 = iconst.i64 100
  v7 = load.i64 v5 align 3
  v8 = add.i64 v7, v1
  v9 = icmp.ult v8, v6
  br v9, b3, b2
b2: unlikely
  v10 = load.i64 v5 align 3
  v11 = call.i64 @slow(v10) : (i64) -> i64
  jmp b3
b3:
  v12 = load.i64 v5 align 3
  v13 = load.i64 v5 align 3
  v14 = add.i64 v12, v13
  v15 = call.i64 @leaf(v14) : (i64) -> i64
  v16 = icmp.ult v15, v6
  br v16, b4, b5
b4:
  v17 = load.i64 v0 align 3
  v18 = add.i64 v15, v17
  ret v18
b5:
  v19 = sub.i64 v15, v6
  ret v19
b6:
  ret v2
)";
    // `leaf` and `slow` write every caller-saved register they may.
    let drv = "#include <stdint.h>\nint64_t pick(int64_t *, int64_t);\nstatic int64_t seen;\n__attribute__((noinline)) int64_t leaf(int64_t x) {\n  volatile int64_t a[16];\n  for (int i = 0; i < 16; i++) a[i] = x + i;\n  int64_t s = 0;\n  for (int i = 0; i < 16; i++) s += a[i];\n  return (s - 120) / 16 * 3;\n}\n__attribute__((noinline)) int64_t slow(int64_t x) {\n  volatile int64_t a[16];\n  for (int i = 0; i < 16; i++) a[i] = x + i;\n  seen += a[15];\n  return seen;\n}\nint main(void) {\n  int64_t x[2] = {7, 7}, y[2] = {50, 50};\n  if (pick(x, 0) != 0) return 1;\n  if (pick(x, 5) != 49) return 2;\n  if (pick(y, 5) != 200) return 3;\n  if (pick(x, 200) != 49 || seen != 22) return 4;\n  if (pick(y, 300) != 200 || seen != 87) return 5;\n  return 0;\n}\n";
    let mut a64 = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a64),
        "the arm64 object",
    );
    let mut x64 = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut x64),
        "the x86-64 object",
    );
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// Panics with one message share the object's thunk of it (`__sc_pk.<k>`: the message's address, then a
// jump to `__sc_panic`, in the cold text): each site is one call (arm64 `bl`) and loads no message. Each
// site still panics with its message.
@test
fn panics_of_one_message_share_a_thunk() {
    let lir = M"(lir ptr 8
sym @divs fn global
fn @divs
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = icmp.eq v1, v3
  br v4, b4, b1
b1:
  v5 = udiv.i64 v0, v1
  v6 = icmp.eq v2, v3
  br v6, b5, b2
b2:
  v7 = udiv.i64 v0, v2
  v8 = add.i64 v5, v7
  v9 = icmp.ugt v8, v0
  br v9, b6, b3
b3:
  ret v8
b4: cold
  panic "attempt to divide by zero"
b5: cold
  panic "attempt to divide by zero"
b6: cold
  panic "attempt to add with overflow"
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the arm64 object",
    );
    // In `.text` (the thunks are in the cold text): no `adrp` of a message, one `bl` per site.
    assert_eq(elf_text_count(&obj, 0x9F000000, 0x90000000), 0);
    assert_eq(elf_text_count(&obj, 0xFC000000, 0x94000000), 3);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\n#include <stdlib.h>\n#include <stdio.h>\nint64_t divs(int64_t, int64_t, int64_t);\nvoid __sc_panic(const char *m) { puts(m); fflush(stdout); exit(divs(12, 4, 3) == 7 ? 3 : 9); }\nint main(int argc, char **argv) {\n  (void)argv;\n  if (divs(12, 4, 3) != 7) return 1;\n  return (int)divs(1, argc == 1 ? 0 : 1, 1);\n}\n";
    assert_eq(run_native(lir, drv), 3);
}

// A call's aggregate result in registers whose parts the loads right after it read whole, from a slot
// nothing else uses (`place::result_loads`): the loads take the result's registers and the call stores
// nothing; of one part and of two. A slot that a later load reads too keeps the stores, as does one whose
// load folds into its user (x86-64's memory operand, `lv.pfold`). Two loads of one part each keep the
// value. The C side checks each sum.
@test
fn call_results_stay_in_their_registers_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @mk fn global noinline
sym @pair fn global noinline
sym @one fn global
sym @two fn global
sym @kept fn global
sym @folded fn global
sym @dup fn global
fn @mk
  layout l0 size 8 align 2 [0 i32, 4 i32]
  sig (i32) -> l0
b0(v0: i32, v1: ptr):
  v2 = iconst.i32 7
  v3 = mul.i32 v0, v2
  store v0, v1 align 2
  store v3, v1+4 align 2
  ret
fn @pair
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (i64) -> l0
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 3
  v3 = shl.i64 v0, v2
  store v0, v1 align 3
  store v3, v1+8 align 3
  ret
fn @one
  layout l0 size 8 align 2 [0 i32, 4 i32]
  sig (i32) -> i64
  slot s0 size 8 align 2
b0(v0: i32):
  v1 = slotaddr s0
  call @mk(v0, v1) : (i32) -> l0
  v2 = load.i64 v1 align 2
  v3 = iconst.i64 32
  v4 = lshr.i64 v2, v3
  v5 = add.i64 v2, v4
  ret v5
fn @two
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (i64) -> i64
  slot s0 size 16 align 3
b0(v0: i64):
  v1 = slotaddr s0
  call @pair(v0, v1) : (i64) -> l0
  v2 = load.i64 v1 align 3
  v3 = load.i64 v1+8 align 3
  v4 = sub.i64 v3, v2
  ret v4
fn @kept
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (i64) -> i64
  slot s0 size 16 align 3
b0(v0: i64):
  v1 = slotaddr s0
  call @pair(v0, v1) : (i64) -> l0
  v2 = load.i64 v1 align 3
  v3 = iconst.i64 0
  v4 = icmp.eq v2, v3
  br v4, b1, b2
b1:
  ret v3
b2:
  v5 = load.i64 v1+8 align 3
  ret v5
fn @folded
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (i64, i64) -> i64
  slot s0 size 16 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  call @pair(v0, v2) : (i64) -> l0
  v3 = load.i64 v2+8 align 3
  v4 = add.i64 v1, v3
  v5 = load.i64 v2 align 3
  v6 = sub.i64 v4, v5
  ret v6
fn @dup
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (i64) -> i64
  slot s0 size 16 align 3
b0(v0: i64):
  v1 = slotaddr s0
  call @pair(v0, v1) : (i64) -> l0
  v2 = load.i64 v1 align 3
  v3 = load.i64 v1 align 3
  v4 = load.i64 v1+8 align 3
  v5 = mul.i64 v2, v4
  v6 = add.i64 v5, v3
  v7 = mul.i64 v6, v3
  ret v7
)";
    let drv = M"(#include <stdint.h>
int64_t one(int32_t);
int64_t two(int64_t);
int64_t kept(int64_t);
int64_t folded(int64_t, int64_t);
int64_t dup(int64_t);
int main(void) {
  uint64_t o = (uint64_t)(uint32_t)5 | (uint64_t)(uint32_t)35 << 32;
  if ((uint64_t)one(5) != o + (o >> 32)) return 1;
  if (two(9) != 72 - 9) return 2;
  if (kept(4) != 32 || kept(0) != 0) return 3;
  if (folded(5, 100) != 100 + 40 - 5) return 4;
  if (dup(5) != (5 * 40 + 5) * 5) return 5;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Indirect calls whose target is in a register no argument takes, in one an argument takes (moved first),
// and a sibling one, each reading its arguments right.
@test
fn indirect_calls_through_registers_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @via3 fn global
sym @via0 fn global
sym @tail fn global
fn @via3
  sig (i64, i64, ptr) -> i64
b0(v0: i64, v1: i64, v2: ptr):
  v3 = call.ind.i64 v2(v0, v1) : (i64, i64) -> i64
  v4 = iconst.i64 1
  v5 = add.i64 v3, v4
  ret v5
fn @via0
  sig (ptr, i64, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64):
  v3 = call.ind.i64 v0(v2, v1) : (i64, i64) -> i64
  v4 = iconst.i64 2
  v5 = mul.i64 v3, v4
  ret v5
fn @tail
  sig (ptr, i64, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64):
  v3 = call.ind.i64 v0(v2, v1) : (i64, i64) -> i64
  ret v3
)";
    let drv = "#include <stdint.h>\ntypedef int64_t (*F)(int64_t, int64_t);\nint64_t via3(int64_t, int64_t, F);\nint64_t via0(F, int64_t, int64_t);\nint64_t tail(F, int64_t, int64_t);\nstatic int64_t sub(int64_t a, int64_t b) { return a - b; }\nint main(void) {\n  if (via3(10, 3, sub) != 8) return 1;\n  if (via0(sub, 10, 3) != -14) return 2;\n  if (tail(sub, 10, 3) != -7) return 3;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_native_with(lir, drv, TAIL), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A call result the target returns in registers (an `i128`, a struct of two words) goes to its use as the
// words of those registers (`lir::lower::Lower::word_result`): in an optimized build no 16-byte copy moves
// it through memory (System V x86-64's `movdqu` or `movups`, AAPCS64's `ldr` or `str` of a q register).
@test
fn register_results_copy_no_memory() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "[lib]\nname = \"w\"\n");
    p.mkfile(
        "src/lib.spc",
        M"(extern "C" {
    fn ext5(a: i64, x: i128) i128;
    fn exts(a: i64) P;
}

pub struct P {
    pub a: i64,
    pub b: i64,
}

@export("pass5")
pub fn pass5(x: i128) i128 {
    return unsafe ext5(3, x);
}

@export("pps")
pub fn pps(a: i64) P {
    return unsafe exts(a);
}

@export("sum5")
pub fn sum5(x: i128) i64 {
    let r = unsafe ext5(3, x);
    return ((r >> 64) as i64).wrapping_add(r as i64);
}
)",
    );
    for arch in ["x86_64", "aarch64"] {
        let r = cli::superc_in(p.dir(), format("build --lib --profile=release --target=linux --arch={}", arch).as_str());
        if !r.ok() {
            r.show();
        }
        assert(r.ok(), arch);
        let o = file_bytes(format("{}/build/release-lib/raw/lib.o", p.dir()).as_str());
        let mut texts = Vector::<(usize, usize)>::new();
        elf_texts(&o, &mut texts);
        assert_eq(texts.len(), 3);
        let mut copies: u32 = 0;
        for t in 0..texts.len() {
            let (at, size) = texts[t];
            for k in at..at + size {
                if arch == "x86_64" && k + 2 < at + size {
                    // movdqu (F3 0F 6F, F3 0F 7F) and movups (0F 10, 0F 11, no prefix).
                    copies += (o[k] == 0xF3 && o[k + 1] == 0x0F && (o[k + 2] == 0x6F || o[k + 2] == 0x7F)) as u32;
                    copies += (o[k] == 0x0F && (o[k + 1] == 0x10 || o[k + 1] == 0x11) && (k == at || o[k - 1] != 0xF3 && o[k - 1] != 0xF2 && o[k - 1] != 0x66)) as u32;
                } else if arch == "aarch64" && (k - at) % 4 == 0 {
                    // LDR and STR of a q register at an unsigned offset, LDUR and STUR of one, LDP and STP
                    // of two.
                    let w = le_at(&o, k, 4) as u32;
                    copies += ((w & 0xFF800000) == 0x3D800000 || (w & 0xFF800C00) == 0x3C800000 || (w & 0xFE000000) == 0xAC000000) as u32;
                }
            }
        }
        assert_eq(copies, 0);
    }
}

// The bytes of the file at `path`, none when it cannot be read.
fn file_bytes(path: str) Vector<u8> {
    let mut out = Vector::<u8>::new();
    let f = stdio::fopen(path, "rb");
    if f == null {
        return out;
    }
    let mut buf: [u8; 4096] = [0; 4096];
    // Each read takes up to 4096 bytes: at most the file's size over 4096 reads, for an object of at most
    // 4 GiB.
    for _ in 0..1u32 << 20 {
        let n = unsafe stdio::fread((&mut buf[0]) as *mut u8, 1, 4096, f);
        for i in 0..n {
            out.push(unsafe buf[i]);
        }
        if n < 4096 {
            break;
        }
    }
    unsafe stdio::fclose(f);
    return out;
}

// Calls whose arguments the backends move without a copy, run against the C driver: an aggregate result
// into the caller's memory, from a body that returns nothing (`fwd_sret`, a sibling call), an aggregate
// argument by its address, swapped with a scalar one (`fwd_ref`), constant stack arguments and swapped
// register ones (`swap_many`), stack arguments from the registers the register arguments then take
// (`regs_many`), and a sum of stack parameters (`sum10`, which x86-64 adds from memory).
@test
fn calls_pass_results_and_arguments_in_place() {
    let lir = M"(lir ptr 8
sym @mk fn global ext
sym @take fn global ext
sym @many fn global ext
sym @fwd_sret fn global
sym @fwd_ref fn global
sym @swap_many fn global
sym @regs_many fn global
sym @sum10 fn global
fn @fwd_sret
  layout l0 size 40 align 3 [0 i64, 8 i64, 16 i64, 24 i64, 32 i64]
  sig (ptr, i64) -> void
  ref p0 40 noalias
b0(v0: ptr, v1: i64):
  call @mk(v1, v0) : (i64) -> l0
  ret
fn @fwd_ref
  layout l0 size 40 align 3 [0 i64, 8 i64, 16 i64, 24 i64, 32 i64]
  sig (i64, ptr) -> i64
  ref p1 40 readonly
b0(v0: i64, v1: ptr):
  v2 = call.i64 @take(v1, v0) : (l0, i64) -> i64
  ret v2
fn @swap_many
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 2
  v5 = call.i64 @many(v1, v0, v2, v2, v2, v2, v2, v2, v3, v4) : (i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64
  ret v5
fn @regs_many
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = call.i64 @many(v0, v1, v0, v1, v0, v1, v0, v1, v0, v1) : (i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64
  v3 = add.i64 v2, v0
  ret v3
fn @sum10
  sig (i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64, v6: i64, v7: i64, v8: i64, v9: i64):
  v10 = add.i64 v0, v1
  v11 = add.i64 v10, v2
  v12 = add.i64 v11, v3
  v13 = add.i64 v12, v4
  v14 = add.i64 v13, v5
  v15 = add.i64 v14, v6
  v16 = sub.i64 v15, v7
  v17 = sub.i64 v16, v8
  v18 = add.i64 v9, v17
  ret v18
)";
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("linux", false), x64, TAIL, &mut obj), "the System V object");
    assert(object_of(lir, tgt::axis_index("windows", false), x64, TAIL, &mut obj), "the Microsoft x64 object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
struct B { int64_t a, b, c, d, e; };
struct B mk(int64_t a) { struct B r = {a, a + 1, a + 2, a + 3, a + 4}; return r; }
int64_t take(struct B b, int64_t k) { return b.a * k + b.e; }
int64_t many(int64_t a, int64_t b, int64_t c, int64_t d, int64_t e, int64_t f, int64_t g, int64_t h, int64_t i, int64_t j) {
  return a + 2 * b + 3 * c + 4 * d + 5 * e + 6 * f + 7 * g + 8 * h + 9 * i + 10 * j;
}
void fwd_sret(struct B *, int64_t);
int64_t fwd_ref(int64_t, const struct B *);
int64_t swap_many(int64_t, int64_t);
int64_t regs_many(int64_t, int64_t);
int64_t sum10(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t);
int main(void) {
  struct B b = {0, 0, 0, 0, 0};
  fwd_sret(&b, 7);
  if (b.a != 7 || b.c != 9 || b.e != 11) return 1;
  if (fwd_ref(3, &b) != 32 || b.a != 7) return 2;
  if (swap_many(3, 5) != 40) return 3;
  if (regs_many(3, 5) != 228) return 4;
  if (sum10(1, 2, 4, 8, 16, 32, 64, 128, 256, 512) != 127 - 128 - 256 + 512) return 5;
  return 0;
}
)";
    assert_eq(run_native_with(lir, drv, TAIL), 0);
    assert_eq(run_native(lir, drv), 0);
}

// A narrow call result comes extended (C's `zeroext`, `signext`): an unsigned one is used as it is on wasm32
// (`@useu`: call, i32.const 300, i32.add, no mask between), a signed one goes back to its bits zero-extended
// (`@uses` masks it). Both give the C results for C callees.
@test
fn narrow_call_results_keep_their_extension() {
    let lir = M"(lir ptr 8
sym @gu fn global
sym @gs fn global
sym @useu fn global
sym @uses fn global
fn @useu
  sig (i32) -> i32
b0(v0: i32):
  v1 = call.i8 @gu(v0) : (i32) -> i8
  v2 = zext.i32 v1
  v3 = iconst.i32 300
  v4 = add.i32 v2, v3
  ret v4
fn @uses
  sig (i32) -> i32
b0(v0: i32):
  v1 = call.i8 @gs(v0) : (i32) -> i8.s
  v2 = zext.i32 v1
  v3 = iconst.i32 300
  v4 = add.i32 v2, v3
  ret v4
)";
    let mut obj = Vector::<u8>::new();
    let w = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&w, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    // i32.const 300, i32.add right after the call's index (a 5-byte LEB, its relocation).
    let use_u: [u8; 6] = [0x80, 0x00, 0x41, 0xAC, 0x02, 0x6A];
    let mask: [u8; 8] = [0x80, 0x00, 0x41, 0xFF, 0x01, 0x71, 0x41, 0xAC];
    assert(holds(&obj, use_u[0..6]) && holds(&obj, mask[0..8]), "useu, uses");
    let drv = M"(#include <stdint.h>
uint8_t gu(int32_t x) { return (uint8_t)(x * 37); }
int8_t gs(int32_t x) { return (int8_t)(x * 37); }
int32_t useu(int32_t);
int32_t uses(int32_t);
int main(void) {
  for (int32_t x = 0; x < 20; x++) {
    if (useu(x) != (uint8_t)(x * 37) + 300) return 1;
    if (uses(x) != (uint8_t)(int8_t)(x * 37) + 300) return 2;
  }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// x86-64: code that ends in a call that does not return (a panic) has no epilogue after it, in a body that
// only panics and after a shrink-wrapped rare panic; under Microsoft x64 a trap follows such a last call, so
// its return address stays in the function for the unwinder. The division still runs.
@test
fn code_that_ends_in_a_panic_has_no_epilogue() {
    let src = M"(lir ptr 8
sym @p fn global
sym @q fn global
fn @p
  sig (i64) -> i64
b0(v0: i64):
  panic "no value"
fn @q
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = icmp.eq v1, v2
  br v3, b2, b1
b1:
  v4 = udiv.i32 v0, v1
  ret v4
b2: cold
  panic "attempt to divide by zero"
)";
    let x64 = tgt::axis_index("x86_64", true);
    // With and without a frame pointer: after each call (E8 rel32) no `leave`, `pop rbp`, `add rsp` or `ret`.
    for opts in [0u32, OMIT_FP] {
        let mut obj = Vector::<u8>::new();
        assert(object_of(src, tgt::axis_index("linux", false), x64, opts, &mut obj), "the x86-64 object");
        let mut epi = false;
        for x in 0..obj.len() - 8 {
            let e = obj[x + 5];
            epi = epi || obj[x] == 0xE8 && word_at(&obj, x as u32 + 1, 4) == 0 && (e == 0xC9 || e == 0x5D || e == 0xC3 || e == 0x48 && obj[x + 6] == 0x83 && obj[x + 7] == 0xC4);
        }
        assert(!epi, "no epilogue after a panic");
    }
    let mut win = Vector::<u8>::new();
    assert(object_of(src, tgt::axis_index("windows", false), x64, 0, &mut win), "the Microsoft x64 object");
    let t = coff_section(&win, ".text");
    let (n, at) = ((t >> 32) as u32, t as u32);
    // Each call (E8 rel32) is followed by a trap or by the shrink-wrapped stub's `sub rsp`.
    let mut calls: u32 = 0;
    let mut trapped: u32 = 0;
    for x in at..at + n - 5 {
        if win[x as usize] == 0xE8 && word_at(&win, x + 1, 4) == 0 {
            calls += 1;
            trapped += (win[(x + 5) as usize] == 0xCC) as u32;
        }
    }
    assert(calls >= 2 && trapped >= 2, "a trap after each last call");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\n#include <stdlib.h>\nint32_t q(int32_t, int32_t);\nvoid __sc_panic(const char *m) { (void)m; exit(7); }\nint main(void) {\n  if (q(17, 5) != 3) return 1;\n  q(1, 0);\n  return 2;\n}\n";
    assert_eq(run_native(src, drv), 7);
}

// arm64, with sibling calls: a body whose only call outside its rare blocks is right before the return of
// its result (a sibling call's shape) sets its frame up on the rare path alone: the warm path ends in the sibling call's
// `b` with no `stp x29, x30` before it. Both paths run.
@test
fn a_tail_call_leaves_the_warm_path_without_a_frame() {
    let src = M"(lir ptr 8
sym @g fn global
sym @slow fn global
sym @f fn global
fn @f
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.eq v0, v1
  br v2, b1, b2
b1: unlikely
  call @slow() : () -> void
  jmp b2
b2:
  v3 = call.i64 @g(v0) : (i64) -> i64
  ret v3
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(src, tgt::axis_index("macos", false), tgt::axis_index("aarch64", true), TAIL, &mut obj),
        "the arm64 object",
    );
    let mut jump = NONE;
    let mut frame = NONE;
    for x in 0..obj.len() / 4 {
        let w = word_at(&obj, x as u32 * 4, 4);
        if (w & 0xFC000000) == 0x14000000 && jump == NONE {
            jump = x as u32;
        }
        // `stp x29, x30, [sp, #imm]` or `[sp, #imm]!` of any immediate.
        if (w & 0xFF407FFF) == 0xA9007BFD && frame == NONE {
            frame = x as u32;
        }
    }
    assert(jump != NONE && (frame == NONE || jump < frame), "the warm path jumps before any frame");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nint64_t f(int64_t);\nstatic int slowed;\nvoid slow(void) { slowed = 1; }\nint64_t g(int64_t x) { return x + 3; }\nint main(void) {\n  if (f(4) != 7 || slowed) return 1;\n  if (f(0) != 3 || !slowed) return 2;\n  return 0;\n}\n";
    assert_eq(run_native_with(src, drv, TAIL), 0);
}

// Four values in caller-saved registers live past a call in a rare block: arm64 saves them around it
// two per `stp` and brings them back two per `ldp`, from the stack pointer when the offsets fit 7 bits
// (`near`), else from x17 set to the run of saved bytes (`far`, whose 4096-byte slot lies below it).
@test
fn a_rare_calls_saved_registers_go_in_pairs() {
    let mut lir = String::from(
        "lir ptr 8\nsym @bump fn global noinline\nsym @fill fn global noinline\nsym @near fn global\nsym @far fn global\nfn @bump\n  sig (i64) -> i64\nb0(v0: i64):\n  v1 = iconst.i64 1\n  v2 = add.i64 v0, v1\n  ret v2\nfn @fill\n  sig (ptr) -> void\nb0(v0: ptr):\n  v1 = iconst.i64 9\n  store v1, v0 align 3\n  ret\n",
    );
    for f in 0..2u32 {
        let far = f == 1;
        if far {
            lir.push_str("fn @far\n  sig (ptr, i64) -> i64\n  slot s0 size 4096 align 3\n");
        } else {
            lir.push_str("fn @near\n  sig (ptr, i64) -> i64\n");
        }
        lir.push_str(
            "b0(v0: ptr, v1: i64):\n  v2 = load.i64 v0 align 3\n  v3 = load.i64 v0+8 align 3\n  v4 = load.i64 v0+16 align 3\n  v5 = load.i64 v0+24 align 3\n  v6 = iconst.i64 0\n  v7 = icmp.eq v1, v6\n  br v7, b1, b2(v1)\nb1: unlikely\n",
        );
        if far {
            lir.push_str("  v8 = slotaddr s0\n  call @fill(v8) : (ptr) -> void\n  v9 = load.i64 v8 align 3\n");
        } else {
            lir.push_str("  v8 = iconst.i64 8\n  v9 = call.i64 @bump(v8) : (i64) -> i64\n");
        }
        lir.push_str(
            "  jmp b2(v9)\nb2(v10: i64):\n  v11 = add.i64 v2, v3\n  v12 = add.i64 v11, v4\n  v13 = add.i64 v12, v5\n  v14 = add.i64 v13, v10\n  ret v14\n",
        );
    }
    let mut obj = Vector::<u8>::new();
    let a64 = tgt::axis_index("aarch64", true);
    assert(
        object_of(&lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the Linux x86-64 object",
    );
    assert(object_of(&lir, tgt::axis_index("linux", false), a64, 0, &mut obj), "the Linux arm64 object");
    // `stp xa, xb, [sp, #off]` and `ldp` of x0..x15: two pairs in `near`.
    assert_eq(elf_text_count(&obj, 0xFFC043F0, 0xA90003E0), 2);
    assert_eq(elf_text_count(&obj, 0xFFC043F0, 0xA94003E0), 2);
    // The same from x17: two pairs in `far`.
    assert_eq(elf_text_count(&obj, 0xFFC043F0, 0xA9000220), 2);
    assert_eq(elf_text_count(&obj, 0xFFC043F0, 0xA9400220), 2);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nint64_t near(const int64_t *, int64_t);\nint64_t far(const int64_t *, int64_t);\nint main(void) {\n  int64_t a[4] = {1, 20, 300, 4000};\n  if (near(a, 5) != 4326) return 1;\n  if (near(a, 0) != 4330) return 2;\n  if (far(a, 5) != 4326) return 3;\n  if (far(a, 0) != 4330) return 4;\n  return 0;\n}\n";
    assert_eq(run_native(&lir, drv), 0);
}

// A call in a rare block saves the caller-saved registers whose values a path from it reads, not the
// ones their ranges alone keep there: `b1` joins `b3`, which lies inside the ranges of `v5` and `v6`
// (`b4`, laid out after it, reads them), so both are in registers at the call; no path from `b1` reads
// them. It stores through `v0` after the call. arm64 saves that one register, so no pair.
@test
fn a_rare_call_saves_only_the_values_read_after_it() {
    let lir = M"(lir ptr 8
sym @bump fn global noinline
sym @pick fn global
fn @bump
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = add.i64 v0, v1
  ret v2
fn @pick
  sig (ptr, i64, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64):
  v3 = load.i64 v0 align 3
  v4 = load.i64 v0+8 align 3
  v5 = load.i64 v0+16 align 3
  v6 = load.i64 v0+24 align 3
  v7 = iconst.i64 0
  v8 = icmp.eq v1, v7
  br v8, b2, b1
b1: unlikely
  v9 = iconst.i64 8
  v10 = call.i64 @bump(v9) : (i64) -> i64
  store v10, v0 align 3
  jmp b3
b2:
  v11 = add.i64 v3, v4
  store v11, v0 align 3
  v12 = icmp.ne v2, v7
  br v12, b4, b3
b3:
  v13 = iconst.i64 1
  ret v13
b4:
  v14 = add.i64 v5, v6
  ret v14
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
    // `stp xa, xb, [sp, #off]` and `ldp` of x0..x15: none. `str xa, [sp, #off]` and `ldr`: one each.
    assert_eq(elf_text_count(&obj, 0xFFC043F0, 0xA90003E0), 0);
    assert_eq(elf_text_count(&obj, 0xFFC043F0, 0xA94003E0), 0);
    assert_eq(elf_text_count(&obj, 0xFFC003F0, 0xF90003E0), 1);
    assert_eq(elf_text_count(&obj, 0xFFC003F0, 0xF94003E0), 1);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nint64_t pick(int64_t *, int64_t, int64_t);\nint main(void) {\n  int64_t a[4] = {1, 20, 300, 4000};\n  int64_t r = pick(a, 0, 0);\n  if (r != 1 || a[0] != 21) return 1;\n  a[0] = 1;\n  r = pick(a, 0, 1);\n  if (r != 4300 || a[0] != 21) return 2;\n  a[0] = 1;\n  r = pick(a, 1, 1);\n  return !(r == 1 && a[0] == 9);\n}\n";
    assert_eq(run_native(lir, drv), 0);
}
// A 256-bit value in a vector scratch home that lives across a call in a rare block is saved around the
// call whole: a save of its low 16 bytes alone loses lanes 4 to 7. Under Microsoft x64 a callee-saved
// home of it is saved too (the callee keeps only its low 16 bytes): a `vmovdqu` of a ymm register to the
// stack and back (VEX C5, L=1 F3 0F 7F and 6F, an rsp-based address).
@test
fn a_rare_call_saves_a_256_bit_value_whole() {
    let lir = M"(lir ptr 8
sym @bump fn global noinline
sym @twice fn global
sym @twice_always fn global
fn @bump
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = add.i64 v0, v1
  ret v2
fn @twice
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = load.v8f32 v0 align 2
  v3 = iconst.i64 0
  v4 = icmp.ne v1, v3
  br v4, b1, b2
b1: unlikely
  v5 = call.i64 @bump(v1) : (i64) -> i64
  store v5, v0+32 align 3
  jmp b2
b2:
  v6 = fadd.v8f32 v2, v2
  store v6, v0 align 2
  ret
fn @twice_always
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = load.v8f32 v0 align 2
  v3 = call.i64 @bump(v1) : (i64) -> i64
  store v3, v0+32 align 3
  v4 = fadd.v8f32 v2, v2
  store v4, v0 align 2
  ret
)";
    let mut wo = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("windows", false), tgt::axis_index("x86_64", true), WIDE, &mut wo),
        "the Microsoft x64 object",
    );
    let mut saves = 0u32;
    let mut loads = 0u32;
    for at in 0..wo.len() - 4 {
        let ymm = wo[at] == 0xC5 && (wo[at + 1] & 0x7F) == 0x7E && (wo[at + 3] & 0xC7) != 0xC4 && (wo[at + 3] & 7) == 4 && wo[at + 4] == 0x24;
        saves += (ymm && wo[at + 2] == 0x7F) as u32;
        loads += (ymm && wo[at + 2] == 0x6F) as u32;
    }
    assert(saves >= 1 && loads >= 1, "the ymm home saved whole");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nstruct s { float l[8]; int64_t n; };\nvoid twice(struct s *, int64_t);\nvoid twice_always(struct s *, int64_t);\nint main(void) {\n  struct s v;\n  for (int i = 0; i < 8; i++) v.l[i] = (float)(i + 1);\n  v.n = 0;\n  twice(&v, 5);\n  if (v.n != 6) return 1;\n  for (int i = 0; i < 8; i++) if (v.l[i] != (float)(2 * (i + 1))) return 2 + i;\n  twice_always(&v, 9);\n  if (v.n != 10) return 10;\n  for (int i = 0; i < 8; i++) if (v.l[i] != (float)(4 * (i + 1))) return 11 + i;\n  return 0;\n}\n";
    assert_eq(run_wide(lir, drv), 0);
}

// An overflow flag that lives past its block, a call after it in that block, holds a register of the plan
// from its block's start: the sum that sets it writes that register (`seg_take` binds a flag at its
// definition), so the branch in the next block reads the flag, not what a temporary held before the call. `@chk` gives the C results; it
// compiles for every native target.
@test
fn a_flag_that_lives_across_a_call_is_set_in_its_register() {
    let lir = M"(lir ptr 8
sym @twice fn global
sym @chk fn global
fn @chk
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2, v3 = addo.s.i64 v0, v1
  v4 = call.i64 @twice(v2) : (i64) -> i64
  jmp b1
b1:
  br v3, b2, b3
b2:
  v5 = iconst.i64 -1
  ret v5
b3:
  ret v4
)";
    let mut obj = Vector::<u8>::new();
    let a64 = tgt::axis_index("aarch64", true);
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("macos", false), a64, 0, &mut obj), "the macOS arm64 object");
    assert(object_of(lir, tgt::axis_index("linux", false), a64, 0, &mut obj), "the Linux arm64 object");
    assert(object_of(lir, tgt::axis_index("linux", false), x64, 0, &mut obj), "the Linux x86-64 object");
    assert(object_of(lir, tgt::axis_index("windows", false), x64, 0, &mut obj), "the Windows object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int64_t chk(int64_t, int64_t);
int64_t twice(int64_t x) { volatile int64_t junk[8] = {1, 1, 1, 1, 1, 1, 1, 1}; return x * 2 + junk[3] - 1; }
int main(void) {
  if (chk(3, 4) != 14) return 1;
  if (chk(INT64_MAX, 1) != -1) return 2;
  if (chk(-5, 5) != 0) return 3;
  if (chk(INT64_MIN, -1) != -1) return 4;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// An indirect call's target that lives past the call in the argument register it arrived in (a call in a
// rare block saves that home around itself) is read before the argument moves write that register:
// never from the register after them. The function gives the C results on the host.
@test
fn an_indirect_calls_target_is_read_before_the_arguments_overwrite_it() {
    let lir = M"(lir ptr 8
sym @walk fn global
fn @walk
  sig (ptr, i64, ptr) -> i64
b0(v0: ptr, v1: i64, v2: ptr):
  v3 = iconst.i64 0
  v4 = icmp.eq v1, v3
  br v4, b1, b2
b1: unlikely
  v5 = call.ind.i64 v2(v0, v1, v1) : (ptr, i64, i64) -> i64
  v6 = call.ind.i64 v2(v0, v5, v1) : (ptr, i64, i64) -> i64
  ret v6
b2:
  ret v1
)";
    let mut o = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut o),
        "the arm64 object",
    );
    // No `mov x16, x2`: x2 holds the third argument by then.
    assert_eq(elf_text_count(&o, 0xFFFFFFFF, 0xAA0203F0), 0);
    let mut x = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut x),
        "the x86-64 object",
    );
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int64_t walk(void *, int64_t, int64_t (*)(void *, int64_t, int64_t));
static int64_t add3(void *c, int64_t a, int64_t b) { return *(int64_t *)c + a + 2 * b; }
int main(void) {
  int64_t k = 100;
  if (walk(&k, 0, add3) != 200) return 1;
  if (walk(&k, 5, add3) != 5) return 2;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// A call that takes an aggregate from the stores into its slot reads each stored value, also one that
// is a view of another (an integer read as a pointer): a call in a rare block before it saves the
// register that holds that value. `grow` writes the caller-saved registers.
@test
fn a_relayed_view_lives_past_a_rare_call() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @take fn global ext
sym @grow fn global ext
sym @pass fn global
fn @pass
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (i64, i64, i64) -> i64
  slot s0 size 16 align 3
b0(v0: i64, v1: i64, v2: i64):
  v3 = add.i64 v0, v1
  v4 = inttoptr.ptr v3
  v5 = iconst.i64 0
  v6 = icmp.eq v2, v5
  br v6, b1, b2
b1: unlikely
  v7 = call.i64 @grow(v2) : (i64) -> i64
  jmp b2
b2:
  v8 = slotaddr s0
  store v4, v8 align 3
  store v1, v8+8 align 3
  v9 = call.i64 @take(v8, v2) : (l0, i64) -> i64
  ret v9
)";
    let drv = M"(#include <stdint.h>
struct pair { void *p; int64_t n; };
int64_t pass(int64_t, int64_t, int64_t);
int64_t take(struct pair s, int64_t k) { return (int64_t)s.p * 3 + s.n + k; }
__attribute__((noinline)) int64_t grow(int64_t x) {
#if defined(__aarch64__)
  __asm__ volatile("mov x1, #0\nmov x2, #0\nmov x3, #0\nmov x4, #0\nmov x5, #0\nmov x6, #0\nmov x7, #0\nmov x9, #0\nmov x10, #0\nmov x11, #0\nmov x12, #0\nmov x13, #0\nmov x14, #0\nmov x15, #0" : : : "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x9", "x10", "x11", "x12", "x13", "x14", "x15");
#elif defined(__x86_64__)
  __asm__ volatile("xor %%ecx, %%ecx\nxor %%edx, %%edx\nxor %%esi, %%esi\nxor %%edi, %%edi\nxor %%r8d, %%r8d\nxor %%r9d, %%r9d\nxor %%r10d, %%r10d\nxor %%r11d, %%r11d" : : : "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "cc");
#endif
  return x + 1;
}
int main(void) {
  if (pass(5, 6, 2) != 11 * 3 + 6 + 2) return 1;
  if (pass(5, 6, 0) != 11 * 3 + 6) return 2;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// Microsoft x64: a callee keeps the low 16 bytes of xmm6..xmm15 only, and an AVX body zeroes the upper
// halves before each call (VZEROUPPER). A 32-byte value that lives across a rare block's call in one of
// those registers is stored whole before the call and loaded after it (VMOVDQU of a ymm register at the
// stack pointer). `@keep` gives the C result on the path with the call and on the path without it.
@test
fn wide_vectors_survive_a_rare_blocks_call() {
    let lir = M"(lir ptr 8
sym @ext fn global
sym @keep fn global
fn @keep
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = load.v8f32 v0 align 0
  v4 = fadd.v8f32 v3, v3
  v5 = iconst.i64 0
  v6 = icmp.ne v2, v5
  br v6, b1, b2
b1: unlikely
  v7 = call.i64 @ext(v2) : (i64) -> i64
  jmp b2
b2:
  v8 = fadd.v8f32 v4, v3
  store v8, v1 align 0
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("windows", false), tgt::axis_index("x86_64", true), WIDE, &mut obj),
        "the Microsoft x64 object",
    );
    // VEX.256.F3.0F 7F (a store) and 6F (a load) with a base of rsp.
    let mut saves: u32 = 0;
    let mut loads: u32 = 0;
    for i in 0..obj.len() - 5 {
        let ymm_sp = obj[i] == 0xC5 && (obj[i + 1] & 0x7F) == 0x7E && (obj[i + 3] & 0x07) == 4 && obj[i + 4] == 0x24;
        saves += (ymm_sp && obj[i + 2] == 0x7F) as u32;
        loads += (ymm_sp && obj[i + 2] == 0x6F) as u32;
    }
    assert(saves != 0 && loads != 0, "a ymm register saved around the call");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(long long ext(long long x) { return x + 1; }
void keep(const float *, float *, long long);
int main(void) {
  float in[8], o[8];
  for (int k = 0; k < 8; k++) in[k] = k + 1;
  for (int call = 0; call < 2; call++) {
    for (int k = 0; k < 8; k++) o[k] = 0;
    keep(in, o, call);
    for (int k = 0; k < 8; k++) if (o[k] != 3 * in[k]) return 1 + 8 * call + k;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wide(lir, drv), 0);
}

// A value two arms of a loop pass on takes a register though one arm, a rare block whose 64-byte copy
// reads many registers, has no room for one more home (four loop values hold registers through it): the
// register is the value's at that block's terminator alone. `@f`'s x86-64 loop adds no value from the
// stack (`add r64, [rsp + d]`: 03 with a SIB byte 24). The body gives the C results on both paths.
@test
fn a_value_joined_after_a_full_rare_block_takes_a_register() {
    let lir = M"(lir ptr 8
sym @f fn global
fn @f
  sig (ptr, ptr, ptr, ptr, i64, i64) -> i64
b0(v0: ptr, v1: ptr, v2: ptr, v3: ptr, v4: i64, v5: i64):
  v6 = iconst.i64 0
  v7 = iconst.i64 1
  jmp b1(v6, v6, v6, v6)
b1(v8: i64, v9: i64, v10: i64, v11: i64):
  v12 = ptradd v0, v8 * 8
  v13 = load.i64 v12 align 3
  v14 = icmp.ult v9, v5
  br v14, b2, b3
b2:
  v15 = add.i64 v10, v11
  v16 = add.i64 v15, v13
  v17 = ptradd v1, v9 * 8
  store v16, v17 align 3
  v18 = and.i64 v13, v7
  jmp b4(v18)
b3: unlikely
  v19 = load.v16f32 v2 align 0
  store v19, v3 align 0
  jmp b4(v7)
b4(v20: i64):
  v21 = add.i64 v9, v20
  v22 = add.i64 v8, v7
  v23 = add.i64 v10, v9
  v24 = xor.i64 v11, v8
  v25 = icmp.ult v22, v4
  br v25, b1(v22, v21, v23, v24), b5(v21, v23, v24)
b5(v26: i64, v27: i64, v28: i64):
  v29 = add.i64 v26, v27
  v30 = add.i64 v29, v28
  ret v30
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    let mut adds: u32 = 0;
    for x in 0..obj.len() - 3 {
        adds += ((obj[x] & 0xF8) == 0x48 && obj[x + 1] == 0x03 && obj[x + 2] < 0xC0 && (obj[x + 2] & 7) == 4 && obj[x + 3] == 0x24) as u32;
    }
    assert_eq(adds, 0);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
#include <string.h>
int64_t f(const int64_t *, int64_t *, const float *, float *, int64_t, int64_t);
int main(void) {
  int64_t a[24], out[24];
  float src[16], dst[16];
  for (int k = 0; k < 24; k++) a[k] = k * 7 % 5;
  for (int k = 0; k < 16; k++) src[k] = (float)k + 0.5f;
  for (int lim = 0; lim < 12; lim += 3) {
    int64_t want[24], k = 0, s1 = 0, s2 = 0;
    int copied = 0;
    memset(out, 0, sizeof out);
    memset(want, 0, sizeof want);
    memset(dst, 0, sizeof dst);
    for (int i = 0; i < 24; i++) {
      int64_t j = 1;
      if (k < lim) {
        want[k] = s1 + s2 + a[i];
        j = a[i] & 1;
      } else {
        copied = 1;
      }
      s1 += k;
      s2 ^= i;
      k += j;
    }
    if (f(a, out, src, dst, 24, lim) != k + s1 + s2) return 1 + lim;
    if (memcmp(out, want, sizeof out) != 0) return 20 + lim;
    if (copied != (memcmp(dst, src, sizeof dst) == 0)) return 40 + lim;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// A body whose result goes through its caller's address and that calls a C routine (a copy of 320
// bytes, past X64_MEM_INLINE, no `call` instruction): x86-64 keeps the address in its slot, not in the
// register it arrives in, which the routine's arguments and the routine write (`sret_keep`).
@test
fn a_result_address_outlives_a_routine_call() {
    let fill = M"(lir ptr 8
sym @fill fn global noinline
sym @run fn global
fn @fill
  sig (ptr, ptr) -> v16i32
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 320
  memcpy v0, v1, v2
  v3 = load.v16i32 v1 align 0
  ret v3
)";
    let run = M"(fn @run
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = call.v16i32 @fill(v1, v2) : (ptr, ptr) -> v16i32
  store v3, v0 align 0
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(fill, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    // `mov [rsp + d], rdi` or `mov csr, rdi` (`rbx`/`r12`..`r15`): the address survives `call memcpy`.
    let mut saved = false;
    for k in 0..obj.len() - 3 {
        saved = saved || obj[k] == 0x48 && obj[k + 1] == 0x89 && (obj[k + 2] == 0x3C || obj[k + 2] == 0x7C || obj[k + 2] == 0xBC) && obj[k + 3] == 0x24;
        saved = saved || obj[k] == 0x48 && obj[k + 1] == 0x89 && obj[k + 2] == 0xFB;
        saved = saved || obj[k] == 0x49 && obj[k + 1] == 0x89 && obj[k + 2] >= 0xFC;
    }
    assert(saved, "the result's address is preserved across memcpy");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = format("{}{}", fill, run);
    let drv = M"(#include <stdint.h>
void run(int32_t *, int32_t *, const int32_t *);
int main(void) {
  int32_t a[80], d[80], o[16];
  for (int i = 0; i < 80; i++) { a[i] = i * 7 - 100; d[i] = 0; }
  run(o, d, a);
  for (int i = 0; i < 80; i++) if (d[i] != a[i]) return 1 + i;
  for (int i = 0; i < 16; i++) if (o[i] != a[i]) return 90 + i;
  return 0;
}
)";
    assert_eq(run_native(&lir, drv), 0);
}

// Internal `@cold` functions use the preserve-most ABI on arm64 (preserving x2..x15 and q8..q29), eliminating
// caller spill stubs around rare calls while remaining C-ABI compatible for indirect calls (`O_CALLIND`).
@test
fn cold_preserve_most_preserves_caller_regs_and_c_abi() {
    let lir = M"(lir ptr 8
sym @clobber fn global noinline
sym @cold2 fn global noinline cold
sym @cold3 fn global noinline cold
sym @caller fn global
fn @clobber
  sig (i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = add.i64 v0, v1
  v5 = xor.i64 v2, v3
  v6 = mul.i64 v4, v5
  v7 = add.i64 v6, v2
  ret v7
fn @cold2
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = load.i64 v0 align 3
  v3 = iconst.i64 13
  v4 = iconst.i64 29
  v5 = call.i64 @clobber(v2, v1, v3, v4) : (i64, i64, i64, i64) -> i64
  store v5, v0 align 3
  ret v5
fn @cold3
  sig (ptr, i64, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64):
  v3 = load.i64 v0 align 3
  v4 = iconst.i64 37
  v5 = call.i64 @clobber(v3, v1, v2, v4) : (i64, i64, i64, i64) -> i64
  store v5, v0 align 3
  ret v5
fn @caller
  sig (ptr, i64, i64, i64, i64, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64):
  v6 = add.i64 v1, v2
  v7 = add.i64 v2, v3
  v8 = add.i64 v3, v4
  v9 = add.i64 v4, v5
  v10 = xor.i64 v6, v7
  v11 = xor.i64 v8, v9
  v12 = iconst.i64 0
  v13 = icmp.ne v1, v12
  br v13, b1, b2
b1: unlikely
  v14 = call.i64 @cold2(v0, v1) : (ptr, i64) -> i64
  v15 = call.i64 @cold3(v0, v14, v2) : (ptr, i64, i64) -> i64
  v16 = symaddr @cold2
  v17 = call.ind.i64 v16(v0, v15) : (ptr, i64) -> i64
  jmp b2
b2:
  v18 = load.i64 v0 align 3
  v19 = add.i64 v6, v7
  v20 = add.i64 v8, v9
  v21 = add.i64 v10, v11
  v22 = add.i64 v19, v20
  v23 = add.i64 v22, v21
  v24 = add.i64 v23, v18
  ret v24
)";
    let targets: [(str, str); 4] = [
        ("macos", "aarch64"),
        ("linux", "aarch64"),
        ("linux", "x86_64"),
        ("windows", "x86_64"),
    ];
    for t in targets {
        let mut obj = Vector::<u8>::new();
        assert(object_of(lir, tgt::axis_index(t.0, false), tgt::axis_index(t.1, true), 0, &mut obj), t.0);
    }
    if cli::has_cc() {
        let drv = M"(#include <stdint.h>
int64_t caller(int64_t *slot, int64_t a, int64_t b, int64_t c, int64_t d, int64_t e);
static int64_t ref_clob(int64_t a, int64_t b, int64_t c, int64_t d) {
  return (a + b) * (c ^ d) + c;
}
int main(void) {
  int64_t s0 = 7;
  int64_t r0 = caller(&s0, 0, 2, 3, 5, 11);
  int64_t v6 = 2, v7 = 5, v8 = 8, v9 = 16;
  int64_t exp0 = v6 + v7 + v8 + v9 + (v6 ^ v7) + (v8 ^ v9) + 7;
  if (r0 != exp0) return 1;
  int64_t s1 = 7;
  int64_t r1 = caller(&s1, 1, 2, 3, 5, 11);
  int64_t m1 = ref_clob(7, 1, 13, 29);
  int64_t m2 = ref_clob(m1, m1, 2, 37);
  int64_t m3 = ref_clob(m2, m2, 13, 29);
  int64_t w6 = 3, w7 = 5, w8 = 8, w9 = 16;
  int64_t exp1 = w6 + w7 + w8 + w9 + (w6 ^ w7) + (w8 ^ w9) + m3;
  if (s1 != m3 || r1 != exp1) return 2;
  return 0;
}
)";
        assert_eq(run_native(lir, drv), 0);
    }
    if nat::supported(tgt::host_os(), tgt::host_isa()) {
        let p = cli::proj_new();
        p.mkfile("build.toml", "bin = \"app\"\nroot = \"main.spc\"\n");
        p.mkfile(
            "main.spc",
            M"(
@noinline
fn scramble(a: u64, b: u64, c: u64, d: u64) u64 {
    return (a ^ 0x55AA55AAu64).wrapping_mul(b.wrapping_add(c)) ^ d.wrapping_mul(17);
}

@cold
fn cold_two(dst: &mut u64, x: u64) u64 {
    let r = scramble(*dst, x, 13, 29);
    *dst = r;
    return r;
}

@cold
fn cold_three(dst: &mut u64, x: u64, y: u64) u64 {
    let r = scramble(*dst, x, y, 37);
    *dst = r;
    return r;
}

@noinline
fn exercise(v: &mut Vector<u32>, flag: bool, a: u64, b: u64, c: u64, d: u64, e: u64) u64 {
    let s1 = a.wrapping_add(b);
    let s2 = b.wrapping_add(c);
    let s3 = c.wrapping_add(d);
    let s4 = d.wrapping_add(e);
    let s5 = s1 ^ s2;
    let s6 = s3 ^ s4;
    let mut acc: u64 = 7;
    if unlikely(flag) {
        let t = cold_two(&mut acc, a);
        let u = cold_three(&mut acc, t, b);
        let f: fn(&mut u64, u64) u64 = cold_two;
        let _ = f(&mut acc, u);
    }
    v.push(s1 as u32);
    v.push(s2 as u32);
    v.push(s3 as u32);
    v.push(s4 as u32);
    return s1.wrapping_add(s2).wrapping_add(s3).wrapping_add(s4).wrapping_add(s5).wrapping_add(s6).wrapping_add(acc);
}

fn main() i32 {
    let mut v = Vector::<u32>::new();
    let r0 = exercise(&mut v, false, 1, 2, 3, 5, 11);
    let r1 = exercise(&mut v, true, 1, 2, 3, 5, 11);
    if v.len() != 8 || v[0] != 3 || v[3] != 16 || v[7] != 16 {
        return 1;
    }
    let mut exp: u64 = 7;
    exp = scramble(exp, 1, 13, 29);
    exp = scramble(exp, exp, 2, 37);
    exp = scramble(exp, exp, 13, 29);
    if r1.wrapping_sub(r0) != exp.wrapping_sub(7) {
        return 2;
    }
    return 0;
}
)",
        );
        assert_eq(cli::superc_in(p.dir(), "run -O2").exit, 0);
    }
}

// Shrink-wrapping: a large body (>256 instructions, >4 warm calls in its slow path) with a call-free,
// slot-free early-return fast path returns (`ret`) BEFORE any CSR-save prologue (`stp ..., [sp, #-off]!`),
// and executes both fast and slow paths cleanly on arm64, x86-64, Windows, and Wasm.
@test
fn arm64_large_early_return_function_shrink_wraps_before_csr_saves() {
    let mut lir = String::from_str(
        "lir ptr 8\nsym @big_early fn global\nsym @work fn global ext\nfn @big_early\n  sig (i64, i64, i64, i64) -> i64\nb0(v0: i64, v1: i64, v2: i64, v3: i64):\n  v4 = iconst.i64 0\n  v5 = icmp.eq v0, v4\n  br v5, b1, b2\nb1:\n  v6 = iconst.i64 7\n  v7 = add.i64 v1, v6\n  ret v7\nb2:\n",
    );
    let mut cur: u32 = 0;
    let mut nxt: u32 = 8;
    // Emit 6 warm calls and ~280 ALU instructions in the slow path so `b.insts.len() > 256` and `warm > 4`.
    for c in 0..6u32 {
        let call_v = nxt;
        nxt += 1;
        lir.format_into("  v{} = call.i64 @work(v{}) : (i64) -> i64\n", call_v, cur);
        let mut acc = call_v;
        for s in 0..45u32 {
            let rhs = (c + s) % 4;
            let dst = nxt;
            nxt += 1;
            lir.format_into("  v{} = add.i64 v{}, v{}\n", dst, acc, rhs);
            acc = dst;
        }
        cur = acc;
    }
    lir.format_into("  ret v{}\n", cur);

    let mut a64 = Vector::<u8>::new();
    assert(object_of(&lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a64), "arm64");
    let mut x64 = Vector::<u8>::new();
    assert(object_of(&lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut x64), "x86_64");
    let mut win = Vector::<u8>::new();
    assert(object_of(&lir, tgt::axis_index("windows", false), tgt::axis_index("x86_64", true), 0, &mut win), "win64");
    // On arm64: the early-return `ret` (0xD65F03C0) must precede the first pre-indexed `stp ..., [sp, #-off]!`
    // (0xA98003E0 mask 0xFFE003E0 -> pre-index 64-bit stp with base SP=31).
    let (off, sz) = elf_text(&a64);
    let mut first_ret: usize = sz;
    let mut first_stp: usize = sz;
    for w in 0..sz / 4 {
        let ins = le_at(&a64, off + w * 4, 4) as u32;
        if ins == 0xD65F03C0 && first_ret == sz {
            first_ret = w;
        }
        if (ins & 0xFFC003E0) == 0xA98003E0 && first_stp == sz {
            first_stp = w;
        }
    }
    assert(first_ret < sz && first_stp < sz, "found both ret and stp prologue");
    assert(first_ret < first_stp, "early-return ret precedes CSR-save prologue");

    let drv = M"(#include <stdint.h>
int64_t big_early(int64_t, int64_t, int64_t, int64_t);
__attribute__((noinline)) int64_t work(int64_t x) { return x * 3 + 1; }
__attribute__((noinline)) void poison_stack(void) {
  volatile uint8_t buf[256];
  for (int i = 0; i < 256; i++) buf[i] = 0x5A;
}
static int64_t ref(int64_t a, int64_t b, int64_t c, int64_t d) {
  if (a == 0) return b + 7;
  int64_t args[4] = {a, b, c, d};
  int64_t cur = a;
  for (int k = 0; k < 6; k++) {
    cur = work(cur);
    for (int s = 0; s < 45; s++) cur += args[(k + s) % 4];
  }
  return cur;
}
int main(void) {
  poison_stack();
  if (big_early(0, 41, 99, 100) != 48) return 1;
  poison_stack();
  if (big_early(0, -7, 1, 2) != 0) return 2;
  poison_stack();
  if (big_early(2, 3, 5, 7) != ref(2, 3, 5, 7)) return 3;
  poison_stack();
  if (big_early(11, -4, 9, 13) != ref(11, -4, 9, 13)) return 4;
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(&lir, drv), 0);
        assert_eq(run_wasm(&lir, drv), 0);
    }
}

// arm64 CSR-only shrink-wrap: when warm code uses local stack slots (both small <= 504 and large > 504)
// and returns early, entry allocates only the stack frame (`sub sp, sp, #imm`) without saving x19..x28
// or x29/x30; callee-saved register saves/restores run only on edges into/out of the rare call region.
@test
fn arm64_csr_only_shrink_wrap_defers_csr_saves_past_warm_slot() {
    let lir_small = M"(lir ptr 8
sym @work fn global ext
sym @csr_sw fn global
fn @csr_sw
  slot s0 size 32 align 3
  sig (i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = slotaddr s0
  store v1, v4 align 3
  v5 = iconst.i64 8
  v6 = ptradd v4, v5 * 1
  store v2, v6 align 3
  v7 = iconst.i64 0
  v8 = icmp.eq v0, v7
  br v8, b1, b2
b1:
  v9 = load.i64 v4 align 3
  v10 = load.i64 v6 align 3
  v11 = add.i64 v9, v10
  ret v11
b2: unlikely
  v12 = call.i64 @work(v0) : (i64) -> i64
  v13 = call.i64 @work(v1) : (i64) -> i64
  v14 = call.i64 @work(v2) : (i64) -> i64
  v15 = add.i64 v12, v13
  v16 = add.i64 v15, v14
  v17 = add.i64 v16, v3
  store v17, v4 align 3
  jmp b1
)";
    let lir_large = M"(lir ptr 8
sym @work fn global ext
sym @csr_sw_big fn global
fn @csr_sw_big
  slot s0 size 640 align 3
  sig (i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = slotaddr s0
  store v1, v4 align 3
  v5 = iconst.i64 0
  v6 = icmp.eq v0, v5
  br v6, b1, b2
b1:
  v7 = load.i64 v4 align 3
  v8 = add.i64 v7, v2
  ret v8
b2: unlikely
  v9 = call.i64 @work(v0) : (i64) -> i64
  v10 = call.i64 @work(v1) : (i64) -> i64
  v11 = add.i64 v9, v10
  v12 = add.i64 v11, v3
  ret v12
)";
    for lir in [lir_small, lir_large] {
        let mut elf = Vector::<u8>::new();
        assert(
            object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut elf),
            "elf a64",
        );
        let mut macho = Vector::<u8>::new();
        assert(
            object_of(lir, tgt::axis_index("macos", false), tgt::axis_index("aarch64", true), 0, &mut macho),
            "macho a64",
        );
        let (off, sz) = elf_text(&elf);
        assert(sz >= 16, "non-empty arm64 text");
        // Entry word must be `sub sp, sp, #imm` (0xD10003FF mask 0xFF8003FF), NOT a pre-indexed `stp ..., [sp, #-off]!`.
        let first = le_at(&elf, off, 4) as u32;
        assert_eq(first & 0xFF8003FF, 0xD10003FF);
        // Deferred CSR-save stub must appear later (signed-offset `stp x29, x30, [sp/x16, #off]`: 0xA900781D mask 0xFFC07C1F).
        let mut fp_stp: usize = sz;
        for w in 0..sz / 4 {
            let ins = le_at(&elf, off + w * 4, 4) as u32;
            if (ins & 0xFFC07C1F) == 0xA900781D && ((ins >> 5 & 0x1F) == 31 || (ins >> 5 & 0x1F) == 16) {
                fp_stp = w;
                break;
            }
        }
        assert(fp_stp > 0 && fp_stp < sz, "deferred x29/x30 stp emitted past warm entry");
    }
    if nat::supported(tgt::host_os(), tgt::host_isa()) {
        let p = cli::proj_new();
        p.mkfile("build.toml", "bin = \"app\"\nroot = \"main.spc\"\n");
        p.mkfile(
            "main.spc",
            M"(
@noinline
fn slow_work(x: i64) i64 {
    return x.wrapping_mul(3).wrapping_add(7);
}

@noinline
fn fast_slot_slow_call(flag: i64, a: i64, b: i64, c: i64) i64 {
    let mut buf: [i64; 4] = [a, b, c, a.wrapping_add(b)];
    let p = &mut buf[0] as *mut i64;
    if unlikely(flag != 0) {
        let r0 = slow_work(flag);
        let r1 = slow_work(a);
        let r2 = slow_work(b);
        unsafe *p = r0.wrapping_add(r1).wrapping_add(r2).wrapping_add(c);
    }
    return unsafe *p + buf[1] + buf[2];
}

@noinline
fn big_slot_slow_call(flag: i64, a: i64, b: i64, c: i64) i64 {
    let mut buf: [i64; 80] = [0; 80];
    buf[0] = a;
    buf[79] = b;
    if unlikely(flag != 0) {
        let r0 = slow_work(flag);
        let r1 = slow_work(a);
        return r0.wrapping_add(r1).wrapping_add(c).wrapping_add(buf[79]);
    }
    return buf[0].wrapping_add(buf[79]).wrapping_add(c);
}

fn main() i32 {
    if fast_slot_slow_call(0, 10, 20, 30) != 60 {
        return 1;
    }
    if fast_slot_slow_call(2, 10, 20, 30) != (13 + 37 + 67 + 30) + 20 + 30 {
        return 2;
    }
    if big_slot_slow_call(0, 5, 9, 11) != 25 {
        return 3;
    }
    if big_slot_slow_call(4, 5, 9, 11) != (19 + 22 + 11 + 9) {
        return 4;
    }
    return 0;
}
)",
        );
        assert_eq(cli::superc_in(p.dir(), "run -O2").exit, 0);
    }
}

// x86-64 `preserve_most`: `@cold` internal functions save all caller-saved GP and XMM registers (except
// return registers) on both SysV and Win64, land in the cold text section, and reject `@naked` cold bodies.
@test
fn x64_preserve_most_saves_caller_regs_and_rejects_naked() {
    let lir = M"(lir ptr 8
sym @clob fn global ext
sym @cold_pm fn global cold
sym @caller fn global
fn @cold_pm
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = call.i64 @clob(v0, v1) : (i64, i64) -> i64
  ret v2
fn @caller
  sig (i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = add.i64 v1, v2
  v5 = add.i64 v2, v3
  v6 = iconst.i64 0
  v7 = icmp.ne v0, v6
  br v7, b1, b2
b1: unlikely
  v8 = call.i64 @cold_pm(v0, v1) : (i64, i64) -> i64
  jmp b3(v8)
b2:
  jmp b3(v6)
b3(v9: i64):
  v10 = add.i64 v4, v5
  v11 = add.i64 v10, v9
  ret v11
)";
    // SysV x86-64 ELF: `@cold_pm` is placed in `.text.unlikely` and pushes rcx/rsi/rdi/r8/r9/r10/r11.
    let mut elf = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut elf), "sysv x64");
    let mut texts = Vector::<(usize, usize)>::new();
    elf_texts(&elf, &mut texts);
    assert(texts.len() >= 2, "both .text and .text.unlikely emitted");
    // Find the cold section (second text section) and verify rbp + rcx + rsi + rdi + r8..r11 pushes.
    let (coff, csz) = texts[1];
    assert(csz >= 16, "cold preserve_most body non-empty");
    assert_eq(elf[coff], 0x55);
    let mut has_rcx = false;
    let mut has_rsi = false;
    let mut has_rdi = false;
    let mut has_r11 = false;
    let scan = csz.min(48);
    for k in 0..scan {
        if elf[coff + k] == 0x51 {
            has_rcx = true;
        }
        if elf[coff + k] == 0x56 {
            has_rsi = true;
        }
        if elf[coff + k] == 0x57 {
            has_rdi = true;
        }
        if k + 1 < scan && elf[coff + k] == 0x41 && elf[coff + k + 1] == 0x53 {
            has_r11 = true;
        }
    }
    assert(has_rcx && has_rsi && has_rdi && has_r11, "SysV preserve_most pushes caller-saved GP regs");

    // Win64 COFF: compiles cleanly with preserve_most + valid UNWIND_INFO.
    let mut win = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("windows", false), tgt::axis_index("x86_64", true), 0, &mut win), "win64 x64");

    // Naked `@cold` internal function must be refused on x86-64.
    let naked_lir = M"(lir ptr 8
sym @bad fn global cold
fn @bad
  sig () -> void
b0:
  unreachable
)";
    let mut err = String::new();
    let mut p = lparse::parse(naked_lir, &mut err).unwrap();
    p.bodies.index_mut(0).naked = true;
    let mut obj = Vector::<u8>::new();
    let mut why = String::new();
    let mut fs = Vector::<u32>::new();
    for s in 0..p.syms.len() as u32 {
        if p.syms[s as usize].kind == SK_FUNC && p.syms[s as usize].def != NONE {
            fs.push(s);
        }
    }
    let ds = Vector::<u32>::new();
    let ok = nat::object(
        &p,
        tgt::axis_index("linux", false),
        tgt::axis_index("x86_64", true),
        &fs,
        &ds,
        "",
        &mut obj,
        &mut why,
    );
    assert(!ok && why.contains("naked"), "x86-64 refuses naked cold preserve-most");
}

// `place::const_call_key` must skip compiler intrinsics even when called with all-constant arguments in a
// cold block: otherwise `const_thunk` emits an `__sc_ct.*` jump to an undefined external symbol such as
// `_tile_dpbssd`.
@test
fn cold_const_intrinsic_does_not_emit_const_thunk() {
    let lir = M"(lir ptr 8
sym @_tile_dpbssd fn global
sym @cold_amx fn global
fn @cold_amx
  sig (i8) -> void
b0(v0: i8):
  v1 = iconst.i8 0
  v2 = icmp.ne v0, v1
  br v2, b1, b2
b1: cold
  v3 = iconst.i32 0
  v4 = iconst.i32 4
  v5 = iconst.i32 6
  call @_tile_dpbssd(v3, v4, v5) : (i32, i32, i32) -> void
  ret
b2:
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "linux x64");
    let text = unsafe str::from_raw(obj.as_ptr(), obj.len());
    assert(!text.contains("__sc_ct."), "no cold const-call thunk for an intrinsic");
    assert(!text.contains("_tile_dpbssd"), "no undefined _tile_dpbssd reference");

    // Verify `ob::parts_of` drops trailing inter-function alignment padding between split functions so
    // identical functions keep equal section sizes regardless of the next function's alignment.
    let mut o = ob::Obj::new();
    o.code_fill = 0xCC;
    let body: [u8; 48] = [0x90; 48];
    let s1 = o.sym("twin_a");
    let _ = o.define_led(s1, ob::S_TEXT, 6, 0, 48, ob::SF_GLOBAL | ob::SF_FUNC);
    o.put(ob::S_TEXT, body[0..48]);
    let s2 = o.sym("twin_b");
    let _ = o.define_led(s2, ob::S_TEXT, 6, 0, 48, ob::SF_GLOBAL | ob::SF_FUNC);
    o.put(ob::S_TEXT, body[0..48]);
    let s3 = o.sym("after");
    let _ = o.define_led(s3, ob::S_TEXT, 4, 0, 16, ob::SF_GLOBAL | ob::SF_FUNC);
    o.put(ob::S_TEXT, body[0..16]);
    let mut parts = Vector::<ob::Part>::new();
    let mut first = Vector::<u32>::new();
    ob::parts_of(&o, ob::SPLIT_FUNCS, &mut parts, &mut first);
    assert_eq(parts.len(), 3usize);
    assert_eq(parts[0].hi - parts[0].lo, 48u64);
    assert_eq(parts[1].hi - parts[1].lo, 48u64);
}

// Count ELF RELA relocations across all `.rela.text*` sections targeting symbol `want`.
const fn elf_reloc_count(o: &Vector<u8>, want: str) u32 {
    if o.len() < 64 {
        return 0;
    }
    let shoff = le_at(o, 0x28, 8) as usize;
    let shsize = le_at(o, 0x3A, 2) as usize;
    let shnum = le_at(o, 0x3C, 2) as usize;
    let shstr = le_at(o, shoff + le_at(o, 0x3E, 2) as usize * shsize + 0x18, 8) as usize;
    let mut sym_off: usize = 0;
    let mut sym_ent: usize = 0;
    let mut str_off: usize = 0;
    for k in 0..shnum {
        let sh = shoff + k * shsize;
        let ty = le_at(o, sh + 4, 4);
        if ty == 2 {
            sym_off = le_at(o, sh + 0x18, 8) as usize;
            sym_ent = le_at(o, sh + 0x38, 8) as usize;
            let link = le_at(o, sh + 0x28, 4) as usize;
            str_off = le_at(o, shoff + link * shsize + 0x18, 8) as usize;
        }
    }
    if sym_ent == 0 {
        return 0;
    }
    let mut count: u32 = 0;
    for k in 0..shnum {
        let sh = shoff + k * shsize;
        if le_at(o, sh + 4, 4) != 4 {
            continue;
        }
        let sname = shstr + le_at(o, sh, 4) as usize;
        if o[sname] != b'.' || o[sname + 1] != b'r' || o[sname + 2] != b'e' || o[sname + 3] != b'l' || o[sname + 4] != b'a' || o[sname + 5] != b'.' || o[sname + 6] != b't' {
            continue;
        }
        let roff = le_at(o, sh + 0x18, 8) as usize;
        let rsz = le_at(o, sh + 0x20, 8) as usize;
        let rent = le_at(o, sh + 0x38, 8) as usize;
        if rent == 0 {
            continue;
        }
        let nr = rsz / rent;
        for r in 0..nr {
            let sym_i = (le_at(o, roff + r * rent + 8, 8) >> 32) as usize;
            let noff = str_off + le_at(o, sym_off + sym_i * sym_ent, 4) as usize;
            let mut eq = true;
            for j in 0..want.len() {
                if noff + j >= o.len() || o[noff + j] != want[j] {
                    eq = false;
                    break;
                }
            }
            if eq && noff + want.len() < o.len() && o[noff + want.len()] == 0 {
                count += 1;
            }
        }
    }
    return count;
}

// `TK_BOTH` pairs `__sc_preempt_check` + `__sc_cancel_tick` even when BOTH return values are live, and
// chooses GP-only thunks (`__sc_tk.both_gp`, `__sc_tk.pre_gp`) when no vector/FP register is live across
// the tick vs full thunks (`__sc_tk.both`, `__sc_tk.pre`) when a vector/FP register is live.
@test
fn tick_both_live_returns_and_gp_only_thunks() {
    let lir = M"(lir ptr 8
sym @hook fn global
sym @__sc_preempt_check fn global
sym @__sc_cancel_tick fn global
sym @both_gp_live fn global
sym @both_fp_live fn global
sym @pre_gp_live fn global
sym @pre_fp_live fn global
fn @__sc_preempt_check
  sig () -> i32
b0:
  call @hook() : () -> void
  v0 = iconst.i32 2048
  ret v0
fn @__sc_cancel_tick
  sig () -> i32
b0:
  call @hook() : () -> void
  v0 = iconst.i32 7
  ret v0
fn @both_gp_live
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i32 1
  v5 = iconst.i32 0
  jmp b1(v3, v3, v4)
b1(v6: i64, v7: i64, v8: i32):
  v9 = icmp.ult v6, v0
  br v9, b2, b5
b2:
  v10 = mul.i64 v6, v1
  v11 = add.i64 v7, v10
  v12 = add.i64 v11, v2
  v13 = sub.i32 v8, v4
  v14 = icmp.eq v13, v5
  br v14, b3, b4(v5, v13)
b3: unlikely
  v15 = call.i32 @__sc_preempt_check() : () -> i32
  v16 = call.i32 @__sc_cancel_tick() : () -> i32
  jmp b4(v16, v15)
b4(v17: i32, v18: i32):
  v19 = zext.i64 v17
  v20 = zext.i64 v18
  v21 = add.i64 v12, v19
  v22 = add.i64 v21, v20
  v23 = iconst.i64 1
  v24 = add.i64 v6, v23
  jmp b1(v24, v22, v18)
b5:
  ret v7
fn @both_fp_live
  sig (i64, i64, i64, f64, ptr) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: f64, v4: ptr):
  v5 = iconst.i64 0
  v6 = iconst.i32 1
  v7 = iconst.i32 0
  v8 = fconst.f64 0x0
  jmp b1(v5, v5, v6, v8)
b1(v9: i64, v10: i64, v11: i32, v12: f64):
  v13 = icmp.ult v9, v0
  br v13, b2, b5
b2:
  v14 = mul.i64 v9, v1
  v15 = add.i64 v10, v14
  v16 = add.i64 v15, v2
  v17 = fadd.f64 v12, v3
  v18 = sub.i32 v11, v6
  v19 = icmp.eq v18, v7
  br v19, b3, b4(v7, v18)
b3: unlikely
  v20 = call.i32 @__sc_preempt_check() : () -> i32
  v21 = call.i32 @__sc_cancel_tick() : () -> i32
  jmp b4(v21, v20)
b4(v22: i32, v23: i32):
  v24 = zext.i64 v22
  v25 = zext.i64 v23
  v26 = add.i64 v16, v24
  v27 = add.i64 v26, v25
  v28 = iconst.i64 1
  v29 = add.i64 v9, v28
  jmp b1(v29, v27, v23, v17)
b5:
  store v12, v4 align 3
  ret v10
fn @pre_gp_live
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i32 1
  jmp b1(v2, v2, v3)
b1(v4: i64, v5: i64, v6: i32):
  v7 = icmp.ult v4, v0
  br v7, b2, b5
b2:
  v8 = add.i64 v5, v1
  v9 = iconst.i32 1
  v10 = sub.i32 v6, v9
  v11 = iconst.i32 0
  v12 = icmp.eq v10, v11
  br v12, b3, b4(v10)
b3: unlikely
  v13 = call.i32 @__sc_preempt_check() : () -> i32
  jmp b4(v13)
b4(v14: i32):
  v15 = zext.i64 v14
  v16 = add.i64 v8, v15
  v17 = iconst.i64 1
  v18 = add.i64 v4, v17
  jmp b1(v18, v16, v14)
b5:
  ret v5
fn @pre_fp_live
  sig (i64, i64, f64, ptr) -> i64
b0(v0: i64, v1: i64, v2: f64, v3: ptr):
  v4 = iconst.i64 0
  v5 = iconst.i32 1
  v6 = fconst.f64 0x0
  jmp b1(v4, v4, v5, v6)
b1(v7: i64, v8: i64, v9: i32, v10: f64):
  v11 = icmp.ult v7, v0
  br v11, b2, b5
b2:
  v12 = add.i64 v8, v1
  v13 = fadd.f64 v10, v2
  v14 = iconst.i32 1
  v15 = sub.i32 v9, v14
  v16 = iconst.i32 0
  v17 = icmp.eq v15, v16
  br v17, b3, b4(v15)
b3: unlikely
  v18 = call.i32 @__sc_preempt_check() : () -> i32
  jmp b4(v18)
b4(v19: i32):
  v20 = zext.i64 v19
  v21 = add.i64 v12, v20
  v22 = iconst.i64 1
  v23 = add.i64 v7, v22
  jmp b1(v23, v21, v19, v13)
b5:
  store v10, v3 align 3
  ret v8
)";
    let mut o64 = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut o64),
        "arm64 object",
    );
    assert_eq(elf_reloc_count(&o64, "__sc_tk.both_gp"), 1);
    assert_eq(elf_reloc_count(&o64, "__sc_tk.both"), 1);
    assert_eq(elf_reloc_count(&o64, "__sc_tk.pre_gp"), 1);
    assert_eq(elf_reloc_count(&o64, "__sc_tk.pre"), 1);
    // Only the two `both` thunks themselves call `__sc_cancel_tick`, never the caller loops.
    assert_eq(elf_reloc_count(&o64, "__sc_cancel_tick"), 2);

    let mut ox = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut ox),
        "x86-64 object",
    );
    assert_eq(elf_reloc_count(&ox, "__sc_tk.both_gp"), 1);
    assert_eq(elf_reloc_count(&ox, "__sc_tk.both"), 1);
    assert_eq(elf_reloc_count(&ox, "__sc_tk.pre_gp"), 1);
    assert_eq(elf_reloc_count(&ox, "__sc_tk.pre"), 1);
    assert_eq(elf_reloc_count(&ox, "__sc_cancel_tick"), 2);

    if !cli::has_cc() {
        return;
    }
    let drv = M"(#include <stdint.h>
int64_t both_gp_live(int64_t, int64_t, int64_t);
int64_t both_fp_live(int64_t, int64_t, int64_t, double, double *);
int64_t pre_gp_live(int64_t, int64_t);
int64_t pre_fp_live(int64_t, int64_t, double, double *);
static int hooks;
void hook(void) {
#if defined(__aarch64__)
  __asm__ volatile("mov x0, #7\n mov x1, #7\n mov x2, #7\n mov x3, #7\n mov x4, #7\n mov x5, #7\n mov x6, #7\n mov x7, #7\n mov x8, #7\n mov x9, #7\n mov x10, #7\n mov x11, #7\n mov x12, #7\n mov x13, #7\n mov x14, #7\n mov x15, #7\n movi v0.16b, #7\n movi v1.16b, #7\n movi v2.16b, #7\n movi v3.16b, #7\n movi v4.16b, #7\n movi v5.16b, #7\n movi v6.16b, #7\n movi v7.16b, #7\n movi v8.16b, #7\n movi v9.16b, #7\n movi v10.16b, #7\n movi v11.16b, #7\n movi v12.16b, #7\n movi v13.16b, #7\n movi v14.16b, #7\n movi v15.16b, #7\n movi v16.16b, #7\n movi v17.16b, #7\n movi v18.16b, #7\n movi v19.16b, #7\n movi v20.16b, #7\n movi v21.16b, #7\n movi v22.16b, #7\n movi v23.16b, #7\n movi v24.16b, #7\n movi v25.16b, #7\n movi v26.16b, #7\n movi v27.16b, #7\n movi v28.16b, #7\n movi v29.16b, #7\n movi v30.16b, #7\n movi v31.16b, #7" ::: "x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x14", "x15", "v0", "v1", "v2", "v3", "v4", "v5", "v6", "v7", "v8", "v9", "v10", "v11", "v12", "v13", "v14", "v15", "v16", "v17", "v18", "v19", "v20", "v21", "v22", "v23", "v24", "v25", "v26", "v27", "v28", "v29", "v30", "v31");
#elif defined(__x86_64__)
  __asm__ volatile("mov $7, %%eax\n mov $7, %%ecx\n mov $7, %%edx\n mov $7, %%esi\n mov $7, %%edi\n mov $7, %%r8d\n mov $7, %%r9d\n mov $7, %%r10d\n mov $7, %%r11d\n pcmpeqd %%xmm0, %%xmm0\n pcmpeqd %%xmm1, %%xmm1\n pcmpeqd %%xmm2, %%xmm2\n pcmpeqd %%xmm3, %%xmm3\n pcmpeqd %%xmm4, %%xmm4\n pcmpeqd %%xmm5, %%xmm5\n pcmpeqd %%xmm6, %%xmm6\n pcmpeqd %%xmm7, %%xmm7\n pcmpeqd %%xmm8, %%xmm8\n pcmpeqd %%xmm9, %%xmm9\n pcmpeqd %%xmm10, %%xmm10\n pcmpeqd %%xmm11, %%xmm11\n pcmpeqd %%xmm12, %%xmm12\n pcmpeqd %%xmm13, %%xmm13\n pcmpeqd %%xmm14, %%xmm14\n pcmpeqd %%xmm15, %%xmm15" ::: "rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7", "xmm8", "xmm9", "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15");
#endif
  hooks++;
}
static int64_t expected_both(int64_t n, int64_t a, int64_t b) {
  int64_t acc = 0;
  uint32_t spc = 1;
  for (int64_t i = 0; i < n; i++) {
    acc += i * a + b;
    spc -= 1u;
    uint32_t can = 0;
    if (spc == 0) { spc = 2048u; can = 7u; }
    acc += (int64_t)can + (int64_t)spc;
  }
  return acc;
}
static int64_t expected_pre(int64_t n, int64_t a) {
  int64_t acc = 0;
  uint32_t spc = 1;
  for (int64_t i = 0; i < n; i++) {
    acc += a;
    spc -= 1u;
    if (spc == 0) spc = 2048u;
    acc += (int64_t)spc;
  }
  return acc;
}
int main(void) {
  double f1 = 0.0, f2 = 0.0;
  int64_t r1 = pre_gp_live(2050, 13);
  if (r1 != expected_pre(2050, 13)) return 1;
  if (hooks != 2) return 2;
  int64_t r2 = pre_fp_live(2050, 17, 0.25, &f2);
  if (r2 != expected_pre(2050, 17)) return 3;
  if (f2 != 2050.0 * 0.25) return 4;
  if (hooks != 4) return 5;
  int64_t r3 = both_gp_live(2050, 3, 11);
  if (r3 != expected_both(2050, 3, 11)) return 6;
  if (hooks != 8) return 7;
  int64_t r4 = both_fp_live(2050, 3, 11, 0.5, &f1);
  if (r4 != expected_both(2050, 3, 11)) return 8;
  if (f1 != 2050.0 * 0.5) return 9;
  if (hooks != 12) return 10;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// Release-mode safepoint tick stubs outline `bl __sc_tk.* + mov wR, w16/w17` into shared cold
// `__sc_out.tk.<id>` helpers, shrinking warm text while preserving all live registers.
@test
fn arm64_tick_stubs_outline_to_cold_helpers() {
    let lir = M"(lir ptr 8
sym @hook fn global
sym @__sc_preempt_check fn global
sym @__sc_cancel_tick fn global
sym @spin_tk fn global
fn @__sc_preempt_check
  sig () -> i32
b0:
  call @hook() : () -> void
  v0 = iconst.i32 2048
  ret v0
fn @__sc_cancel_tick
  sig () -> i32
b0:
  call @hook() : () -> void
  v0 = iconst.i32 7
  ret v0
fn @spin_tk
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i32 0
  v4 = iconst.i32 2097152
  jmp b1(v2, v2, v4)
b1(v5: i64, v6: i64, v7: i32):
  v8 = icmp.ult v5, v0
  br v8, b2, b5
b2:
  v9 = add.i64 v6, v1
  v10 = iconst.i32 2097152
  v11 = sub.i32 v7, v10
  v12 = icmp.eq v11, v3
  br v12, b3, b4(v3)
b3: unlikely
  v13 = call.i32 @__sc_preempt_check() : () -> i32
  v14 = call.i32 @__sc_cancel_tick() : () -> i32
  jmp b4(v14)
b4(v15: i32):
  v16 = zext.i64 v15
  v17 = add.i64 v9, v16
  v18 = iconst.i64 1
  v19 = add.i64 v5, v18
  jmp b1(v19, v17, v11)
b5:
  ret v6
)";
    let mut o = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), TAIL | OMIT_FP, &mut o),
        "arm64 object",
    );
    // The object emits a shared cold `__sc_out.tk.0` helper symbol.
    let needle = "__sc_out.tk.0";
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
    assert(found, "cold outlined tick helper symbol present");
    if !cli::has_cc() {
        return;
    }
    let drv = M"(#include <stdint.h>
void hook(void) { }
int64_t spin_tk(int64_t, int64_t);
int main(void) {
  if (spin_tk(3, 10) != 37) return 1;
  return 0;
}
)";
    assert_eq(run_native_with(lir, drv, TAIL | OMIT_FP), 0);
}

// Batched native regression for rotated nested/multi-continue latches (`rotate_latches` with `cr.fix`
// backward branches and `need_ft_b`), inline shrink-wrap prologue/epilogue (`inlined_pro`), and
// multi-register return coalescing (`plan_rhint`).
@test
fn native_rotated_latches_shrink_wrap_and_multi_ret() {
    let lir = M"(lir ptr 8
sym @probe_nested fn global
sym @fallthrough_multi fn global
sym @shrink_wrap_fast fn global
sym @slow_helper fn global noinline
fn @slow_helper
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 3
  v2 = mul.i64 v0, v1
  v3 = iconst.i64 5
  v4 = add.i64 v2, v3
  ret v4
fn @probe_nested
  sig (ptr, i64, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = icmp.eq v1, v3
  br v5, b7, b1(v3, v1)
b1(v6: i64, v7: i64):
  v8 = ptradd v0, v6 * 8 inbounds
  v9 = load.i64 v8 align 3
  v10 = icmp.eq v9, v2
  br v10, b6, b2
b2:
  v11 = and.i64 v9, v4
  v12 = and.i64 v2, v4
  v13 = icmp.ne v11, v12
  br v13, b5, b3
b3:
  v14 = icmp.ult v9, v2
  br v14, b5, b4
b4:
  jmp b5
b5:
  v15 = add.i64 v6, v4
  v16 = sub.i64 v7, v4
  v17 = icmp.ne v16, v3
  br v17, b1(v15, v16), b7
b6:
  ret v6
b7:
  v18 = iconst.i64 18446744073709551615
  ret v18
fn @fallthrough_multi
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = iconst.i64 2
  v4 = iconst.i64 3
  v5 = iconst.i64 7
  v6 = icmp.eq v0, v1
  br v6, b6, b1(v1, v1)
b1(v7: i64, v8: i64):
  v9 = and.i64 v7, v5
  v10 = icmp.eq v9, v2
  br v10, b5(v8), b2
b2:
  v11 = icmp.eq v9, v3
  br v11, b5(v8), b3
b3:
  v12 = icmp.eq v9, v4
  br v12, b5(v8), b4
b4:
  v13 = add.i64 v8, v7
  jmp b5(v13)
b5(v14: i64):
  v15 = add.i64 v7, v2
  v16 = icmp.ult v15, v0
  br v16, b1(v15, v14), b7
b6:
  ret v1
b7:
  ret v14
fn @shrink_wrap_fast
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.eq v0, v2
  br v3, b1, b2
b1:
  v4 = add.i64 v1, v1
  ret v4
b2:
  v5 = call.i64 @slow_helper(v0) : (i64) -> i64
  v6 = call.i64 @slow_helper(v1) : (i64) -> i64
  v7 = add.i64 v5, v6
  v8 = add.i64 v7, v0
  v9 = add.i64 v8, v1
  ret v9
)";
    let mut o = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), TAIL | OMIT_FP, &mut o),
        "arm64 object",
    );
    assert(o.len() > 0, "non-empty arm64 object");
    if !cli::has_cc() {
        return;
    }
    let drv = M"(#include <stdint.h>
int64_t probe_nested(const int64_t *, int64_t, int64_t);
int64_t fallthrough_multi(int64_t);
int64_t shrink_wrap_fast(int64_t, int64_t);
int main(void) {
  int64_t a[6] = {10, 21, 30, 42, 55, 60};
  if (probe_nested(a, 6, 42) != 3) return 1;
  if (probe_nested(a, 6, 99) != -1) return 2;
  if (probe_nested(a, 0, 10) != -1) return 3;
  int64_t want = 0;
  for (int64_t i = 0; i < 20; i++) {
    int64_t r = i & 7;
    if (r != 1 && r != 2 && r != 3) want += i;
  }
  if (fallthrough_multi(20) != want) return 4;
  if (fallthrough_multi(0) != 0) return 5;
  if (shrink_wrap_fast(0, 17) != 34) return 6;
  if (shrink_wrap_fast(4, 5) != (17 + 20 + 4 + 5)) return 7;
  return 0;
}
)";
    assert_eq(run_native_with(lir, drv, TAIL | OMIT_FP), 0);
}

@test
fn cold_jump_back_does_not_clobber_held_reg() {
    let lir = M"(lir ptr 8
sym @pm_slow fn local cold
sym @pm_sel fn local cold
sym @pm_pin fn local cold
sym @caller fn global noinline
fn @pm_slow
  sig (i64, i32) -> i32
b0(v0: i64, v1: i32):
  v2 = trunc.i32 v0
  v3 = add.i32 v2, v1
  ret v3
fn @pm_sel
  sig (i64, i64, i64, i32, i32) -> i32
b0(v0: i64, v1: i64, v2: i64, v3: i32, v4: i32):
  v5 = iconst.i32 100
  v6 = mul.i32 v3, v5
  v7 = add.i32 v6, v4
  ret v7
fn @pm_pin
  sig (i64, i64, i64, i32) -> i32
b0(v0: i64, v1: i64, v2: i64, v3: i32):
  v4 = iconst.i32 1
  v5 = add.i32 v3, v4
  ret v5
fn @caller
  sig (i64, i64, i64, i32, i32) -> i32
b0(v0: i64, v1: i64, v2: i64, v3: i32, v4: i32):
  v5 = iconst.i32 0
  v6 = icmp.ne v3, v5
  v7 = iconst.i32 10
  v8 = icmp.uge v4, v7
  br v8, b1, b2(v4)
b1: unlikely
  v9 = call.i32 @pm_slow(v0, v4) : (i64, i32) -> i32
  jmp b2(v9)
b2(v10: i32):
  br v6, b3, b4(v10)
b3: unlikely
  v11 = call.i32 @pm_sel(v0, v1, v2, v3, v10) : (i64, i64, i64, i32, i32) -> i32
  jmp b4(v11)
b4(v12: i32):
  v13 = iconst.i64 0
  v14 = icmp.ne v1, v13
  br v14, b5, b6(v12)
b5: unlikely
  v15 = call.i32 @pm_pin(v0, v1, v2, v12) : (i64, i64, i64, i32) -> i32
  jmp b6(v15)
b6(v16: i32):
  v17 = add.i32 v16, v3
  ret v17
)";
    for os in ["linux", "windows"] {
        let mut obj = Vector::<u8>::new();
        assert(object_of(lir, tgt::axis_index(os, false), tgt::axis_index("x86_64", true), 0, &mut obj), "x64 obj");
    }
    let mut obj_a64 = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj_a64),
        "a64 obj",
    );
    if !cli::has_cc() {
        return;
    }
    let drv = M"(#include <stdint.h>
int32_t caller(int64_t, int64_t, int64_t, int32_t, int32_t);
int main(void) {
  if (caller(5, 0, 0, 7, 3) != 703 + 7) return 1;
  if (caller(5, 1, 0, 7, 3) != 703 + 1 + 7) return 2;
  if (caller(5, 0, 0, 7, 12) != 717 + 7) return 3;
  if (caller(5, 1, 0, 7, 12) != 717 + 1 + 7) return 4;
  if (caller(5, 1, 0, 0, 12) != 17 + 1) return 5;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// x86-64 CSR-only shrink-wrap (`warm_sp`): when warm code uses local stack slots and returns early, entry
// allocates `sub rsp, total` without pushing CSRs; callee-saved register saves/restores run only around the
// rare call region (SysV: both returning-to-warm and cold-exit; Win64: cold-exit with multi-entry .pdata).
@test
fn x64_csr_only_shrink_wrap_defers_csr_saves_past_warm_slot() {
    let lir_return = M"(lir ptr 8
sym @work fn global ext
sym @csr_sw fn global
fn @csr_sw
  slot s0 size 32 align 3
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = slotaddr s0
  store v1, v3 align 3
  v4 = iconst.i64 0
  v5 = icmp.eq v0, v4
  br v5, b1, b2
b1:
  v6 = load.i64 v3 align 3
  v7 = add.i64 v6, v2
  ret v7
b2: unlikely
  v8 = call.i64 @work(v0) : (i64) -> i64
  v9 = call.i64 @work(v1) : (i64) -> i64
  v10 = call.i64 @work(v2) : (i64) -> i64
  v11 = add.i64 v8, v9
  v12 = add.i64 v11, v10
  store v12, v3 align 3
  jmp b1
)";
    let lir_cold_exit = M"(lir ptr 8
sym @work fn global ext
sym @csr_sw_exit fn global
fn @csr_sw_exit
  slot s0 size 64 align 3
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  store v1, v2 align 3
  v3 = iconst.i64 0
  v4 = icmp.eq v0, v3
  br v4, b1, b2
b1:
  v5 = load.i64 v2 align 3
  v6 = add.i64 v5, v1
  ret v6
b2: unlikely
  v7 = call.i64 @work(v0) : (i64) -> i64
  v8 = call.i64 @work(v1) : (i64) -> i64
  jmp b3(v7, v8, v0)
b3(v9: i64, v10: i64, v11: i64): unlikely
  v12 = call.i64 @work(v9) : (i64) -> i64
  v13 = add.i64 v10, v12
  v14 = iconst.i64 1
  v15 = sub.i64 v11, v14
  v16 = iconst.i64 0
  v17 = icmp.sgt v15, v16
  br v17, b3(v9, v13, v15), b4(v13)
b4(v18: i64): unlikely
  ret v18
)";
    // SysV: both returning-to-warm and cold-exit start with `sub rsp, imm` (48 83 EC / 48 81 EC), not a push,
    // both with and without OMIT_FP.
    for opts in [0u32, OMIT_FP] {
        for lir in [lir_return, lir_cold_exit] {
            let mut elf = Vector::<u8>::new();
            assert(
                object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), opts, &mut elf),
                "linux x64",
            );
            let (off, sz) = elf_text(&elf);
            assert(sz >= 16, "non-empty x64 text");
            assert_eq(elf[off], 0x48u8);
            assert(elf[off + 1] == 0x83u8 || elf[off + 1] == 0x81u8, "entry begins with sub rsp, imm");
            assert_eq(elf[off + 2], 0xECu8);
        }
    }
    // Win64: cold-exit-only CSR shrink-wrap starts with `sub rsp, imm` and emits >= 2 .pdata entries.
    for opts in [0u32, OMIT_FP] {
        let mut coff = Vector::<u8>::new();
        assert(
            object_of(
                lir_cold_exit,
                tgt::axis_index("windows", false),
                tgt::axis_index("x86_64", true),
                opts,
                &mut coff,
            ),
            "win x64",
        );
        let tx = coff_section(&coff, ".text");
        let toff = (tx as u32) as usize;
        assert(tx >> 32 >= 16, "non-empty win x64 text");
        assert_eq(coff[toff], 0x48u8);
        assert(coff[toff + 1] == 0x83u8 || coff[toff + 1] == 0x81u8, "win64 entry begins with sub rsp, imm");
        assert_eq(coff[toff + 2], 0xECu8);
        let pd = coff_section(&coff, ".pdata");
        let xd = coff_section(&coff, ".xdata");
        assert(pd >> 32 >= 24, "win64 csr_sw emits warm + framed .pdata entries");
        let p0 = pd as u32;
        let x0 = xd as u32;
        // Entry .pdata starts at 0 with prolog size == sub rsp, imm (4 or 7 bytes).
        assert_eq(word_at(&coff, p0, 4), 0);
        let u0 = x0 + word_at(&coff, p0 + 8, 4);
        assert(word_at(&coff, u0 + 1, 1) >= 4, "warm entry prolog size");
        // Second .pdata entry covers the framed cold region past the warm entry.
        assert(word_at(&coff, p0 + 12, 4) > 0, "framed cold entry past warm code");
    }
    if cli::has_cc() {
        let drv = M"(#include <stdint.h>
int64_t work(int64_t x) { return x * 3 + 7; }
int64_t csr_sw(int64_t, int64_t, int64_t);
int main(void) {
  if (csr_sw(0, 10, 20) != 30) return 1;
  if (csr_sw(1, 2, 3) != (10 + 13 + 16) + 3) return 2;
  return 0;
}
)";
        assert_eq(run_native(lir_return, drv), 0);
        let drv2 = M"(#include <stdint.h>
int64_t work(int64_t x) { return x * 3 + 7; }
int64_t csr_sw_exit(int64_t, int64_t);
int main(void) {
  if (csr_sw_exit(0, 10) != 20) return 1;
  if (csr_sw_exit(1, 2) != (13 + 37)) return 2;
  if (csr_sw_exit(2, 2) != (13 + 46 + 46)) return 3;
  return 0;
}
)";
        assert_eq(run_native(lir_cold_exit, drv2), 0);
    }
}

// x86-64 bottom-up IPRA (SysV and Win64): internal leaf callees report their exact clobber mask so callers
// keep live values in untouched scratch registers across calls without spilling or pushing CSRs.
@test
fn x64_ipra_preserves_scratch_regs_across_internal_calls() {
    assert(nat::supports_ipra(tgt::axis_index("linux", false), tgt::axis_index("x86_64", true)), "linux x64 ipra");
    assert(nat::supports_ipra(tgt::axis_index("windows", false), tgt::axis_index("x86_64", true)), "win x64 ipra");
    let lir_internal_3 = M"(lir ptr 8
sym @leaf fn local noinline
sym @caller fn global noinline
fn @leaf
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 5
  v2 = add.i64 v0, v1
  ret v2
fn @caller
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = call.i64 @leaf(v0) : (i64) -> i64
  v4 = add.i64 v3, v1
  v5 = add.i64 v4, v2
  ret v5
)";
    let lir_external_3 = M"(lir ptr 8
sym @leaf fn global ext
sym @caller fn global noinline
fn @caller
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = call.i64 @leaf(v0) : (i64) -> i64
  v4 = add.i64 v3, v1
  v5 = add.i64 v4, v2
  ret v5
)";
    // Linux SysV: verify @caller eliminates CSR pushes (`push rbx` = 0x53) and shrinks vs external ABI.
    let mut o_int_l = Vector::<u8>::new();
    let mut o_ext_l = Vector::<u8>::new();
    assert(
        object_of(
            lir_internal_3,
            tgt::axis_index("linux", false),
            tgt::axis_index("x86_64", true),
            OMIT_FP,
            &mut o_int_l,
        ),
        "internal linux x64",
    );
    assert(
        object_of(
            lir_external_3,
            tgt::axis_index("linux", false),
            tgt::axis_index("x86_64", true),
            OMIT_FP,
            &mut o_ext_l,
        ),
        "external linux x64",
    );
    let (off_ext_l, _) = elf_text(&o_ext_l);
    let (off_int_l, _) = elf_text(&o_int_l);
    let fs_ext = elf_funcs(&o_ext_l);
    let fs_int = elf_funcs(&o_int_l);
    assert_eq(fs_ext.len(), 1);
    assert_eq(fs_int.len(), 2);
    // External @caller pushes rbx (0x53); IPRA @caller (fs_int[1]) keeps v1, v2 in scratch regs (no push).
    assert_eq(o_ext_l[off_ext_l + fs_ext[0].0], 0x53u8);
    assert(o_int_l[off_int_l + fs_int[1].0] != 0x53u8, "SysV IPRA eliminates CSR push in @caller");
    assert(fs_int[1].1 < fs_ext[0].1, "SysV IPRA shrinks @caller");
    // Windows x64: 2-arg @caller keeps v1 in untouched r8/r9 instead of pushing rbx (0x53).
    let lir_internal_2 = M"(lir ptr 8
sym @leaf fn local noinline
sym @caller fn global noinline
fn @leaf
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 5
  v2 = add.i64 v0, v1
  ret v2
fn @caller
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = call.i64 @leaf(v0) : (i64) -> i64
  v3 = add.i64 v2, v1
  ret v3
)";
    let lir_external_2 = M"(lir ptr 8
sym @leaf fn global ext
sym @caller fn global noinline
fn @caller
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = call.i64 @leaf(v0) : (i64) -> i64
  v3 = add.i64 v2, v1
  ret v3
)";
    let mut o_int_w = Vector::<u8>::new();
    let mut o_ext_w = Vector::<u8>::new();
    assert(
        object_of(
            lir_internal_2,
            tgt::axis_index("windows", false),
            tgt::axis_index("x86_64", true),
            OMIT_FP,
            &mut o_int_w,
        ),
        "internal win x64",
    );
    assert(
        object_of(
            lir_external_2,
            tgt::axis_index("windows", false),
            tgt::axis_index("x86_64", true),
            OMIT_FP,
            &mut o_ext_w,
        ),
        "external win x64",
    );
    let tx_ext_w = coff_section(&o_ext_w, ".text");
    let tx_int_w = coff_section(&o_int_w, ".text");
    assert_eq(o_ext_w[(tx_ext_w as u32) as usize], 0x53u8);
    let int_w_off = (tx_int_w as u32) as usize;
    let int_w_sz = (tx_int_w >> 32) as usize;
    assert(int_w_sz > 0, "non-empty win64 IPRA text");
    let mut has_push_rbx = false;
    for b_idx in 0..int_w_sz {
        if o_int_w[int_w_off + b_idx] == 0x53u8 {
            has_push_rbx = true;
        }
    }
    assert(!has_push_rbx, "Win64 IPRA eliminates push rbx in @caller");
    if cli::has_cc() {
        let drv = M"(#include <stdint.h>
int64_t caller(int64_t, int64_t, int64_t);
int main(void) {
  if (caller(10, 20, 30) != 65) return 1;
  if (caller(-5, 100, 200) != 300) return 2;
  return 0;
}
)";
        assert_eq(run_native(lir_internal_3, drv), 0);
    }
}

// `place::const_call_key` is gated on `p.tail` so `-O0` builds skip `__sc_ct.*` cold thunks
// while optimizing builds (`TAIL`) still emit them.
@test
fn cold_const_call_skips_thunk_at_o0() {
    let lir = M"(lir ptr 8
sym @fail_fn fn global
sym @check_fn fn global
fn @check_fn
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.eq v0, v1
  br v2, b1, b2
b1: cold
  v3 = iconst.i64 11
  v4 = iconst.i64 22
  v5 = iconst.i64 33
  call @fail_fn(v3, v4, v5) : (i64, i64, i64) -> void
  unreachable
b2:
  ret v0
)";
    let mac = tgt::axis_index("macos", false);
    let a64 = tgt::axis_index("aarch64", true);
    let lin = tgt::axis_index("linux", false);
    let x64 = tgt::axis_index("x86_64", true);
    let mut obj_o0_a64 = Vector::<u8>::new();
    assert(object_of(lir, mac, a64, 0, &mut obj_o0_a64), "a64 -O0");
    let t0_a64 = unsafe str::from_raw(obj_o0_a64.as_ptr(), obj_o0_a64.len());
    assert(!t0_a64.contains("__sc_ct."), "a64 -O0 must not emit __sc_ct. thunk");

    let mut obj_o2_a64 = Vector::<u8>::new();
    assert(object_of(lir, mac, a64, TAIL, &mut obj_o2_a64), "a64 -O2");
    let t2_a64 = unsafe str::from_raw(obj_o2_a64.as_ptr(), obj_o2_a64.len());
    assert(t2_a64.contains("__sc_ct."), "a64 -O2 must still emit __sc_ct. thunk");

    let mut obj_o0_x64 = Vector::<u8>::new();
    assert(object_of(lir, lin, x64, 0, &mut obj_o0_x64), "x64 -O0");
    let t0_x64 = unsafe str::from_raw(obj_o0_x64.as_ptr(), obj_o0_x64.len());
    assert(!t0_x64.contains("__sc_ct."), "x64 -O0 must not emit __sc_ct. thunk");
}

// Shrink-wrapped x86-64 function with an extracted warm-only pure `noreturn` panic block
// (`noret_at == body_n < old_body_n`) and a framed loop whose exit threads through an epilogue
// jump in `f.thru`. `f.thru` must record `old_body_n` so normal framed returns do not collide
// with `nr_lo[0] == noret_at` and jump into the panic stub.
@test
fn x64_shrink_wrap_noret_epilogue_thru_not_misrouted() {
    if !cli::has_cc() {
        return;
    }
    let lir = M"(lir ptr 8
sym @die fn global ext
sym @step fn global ext
sym @cancel fn global ext
sym @run_loop fn global
fn @run_loop
  sig (i64, i64, i64, i64) -> void
b0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = iconst.i64 63
  v5, v6 = addo.u.i64 v0, v4
  br v6, b7, b1
b1:
  v7 = iconst.i64 6
  v8 = lshr.i64 v5, v7
  v9 = iconst.i64 0
  v10 = icmp.eq v1, v9
  br v10, b2, b3(v9)
b2:
  ret
b3(v11: i64):
  v12 = call.i64 @step(v11, v8, v2, v3) : (i64, i64, i64, i64) -> i64
  v13 = iconst.i64 0
  v14 = icmp.ne v12, v13
  br v14, b5, b4
b4:
  v15 = iconst.i64 1
  v16 = add.i64 v11, v15
  v17 = icmp.ult v16, v1
  br v17, b3(v16), b6
b5:
  call @cancel(v2, v3) : (i64, i64) -> void
  jmp b6
b6:
  ret
b7: cold
  call @die() : () -> void
  unreachable
)";
    let drv = M"(#include <stdint.h>
#include <stdlib.h>
static int64_t g_sum = 0;
static int g_canceled = 0;
void die(void) { exit(99); }
int64_t step(int64_t i, int64_t w, int64_t a, int64_t b) {
  g_sum += (i + 1) * w + a + b;
  return i == 5 ? 1 : 0;
}
void cancel(int64_t a, int64_t b) { g_canceled += (int)(a + b); }
void run_loop(int64_t n, int64_t cnt, int64_t a, int64_t b);
int main(void) {
  run_loop(128, 0, 1, 2);
  if (g_sum != 0 || g_canceled != 0) return 1;
  run_loop(128, 3, 1, 2);
  // w = (128 + 63) >> 6 = 2; sum = (1+2+3)*2 + 3*3 = 21
  if (g_sum != 21 || g_canceled != 0) return 2;
  run_loop(128, 10, 1, 2);
  // runs i=0..5 -> adds (1+2+3+4+5+6)*2 + 6*3 = 60, then cancels (+3)
  if (g_sum != 81 || g_canceled != 3) return 3;
  return 0;
}
)";
    assert_eq(run_native_with(lir, drv, OMIT_FP | TAIL), 0);
    assert_eq(run_native_with(lir, drv, 0), 0);
}

// `compute_blk_in_z32` must visit `MBF_AFTER` blocks and clear `z32` across `MBF_AFTER`
// boundaries so a 64-bit value initialized to 0 in a warm entry block and updated to a
// >32-bit value inside a call-containing loop is not truncated by a 32-bit `movl` copy
// after rejoining a call-free merge block.
@test
fn x64_z32_not_stale_across_mbf_after_call_loop() {
    if !cli::has_cc() {
        return;
    }
    let lir = M"(lir ptr 8
sym @fetch_byte fn global ext
sym @read_le64 fn global
fn @read_le64
  sig (ptr, i32, i32) -> i64
b0(v0: ptr, v1: i32, v2: i32):
  v3 = iconst.i64 0
  v4 = iconst.i32 0
  v5 = icmp.eq v1, v4
  br v5, b2(v3), b1(v4, v3)
b1(v6: i32, v7: i64):
  v8 = call.i64 @fetch_byte(v0, v6) : (ptr, i32) -> i64
  v9 = iconst.i32 3
  v10 = shl.i32 v6, v9
  v11 = zext.i64 v10
  v12 = shl.i64 v8, v11
  v13 = or.i64 v7, v12
  v14 = iconst.i32 1
  v15 = add.i32 v6, v14
  v16 = icmp.ult v15, v1
  br v16, b1(v15, v13), b2(v13)
b2(v17: i64):
  v18 = iconst.i32 0
  v19 = icmp.eq v2, v18
  br v19, b3, b4
b3:
  ret v17
b4:
  v20 = iconst.i64 1
  v21 = add.i64 v17, v20
  ret v21
)";
    let drv = M"(#include <stdint.h>
int64_t fetch_byte(const uint8_t *p, uint32_t i) { return (int64_t)p[i]; }
int64_t read_le64(const uint8_t *p, uint32_t n, uint32_t add1);
int main(void) {
  static const uint8_t b[8] = {0x9a, 0x78, 0x56, 0x34, 0x12, 0xab, 0xcd, 0x01};
  int64_t got = read_le64(b, 8, 0);
  int64_t want = (int64_t)0x01cdab123456789aULL;
  if (got != want) return 1;
  if (read_le64(b, 8, 1) != want + 1) return 2;
  if (read_le64(b, 0, 0) != 0) return 3;
  return 0;
}
)";
    assert_eq(run_native_with(lir, drv, OMIT_FP | TAIL), 0);
    assert_eq(run_native_with(lir, drv, 0), 0);
}

// `try_fold_mulx` must rewrite `RAX` operands to `RDX` when deleting `mov rax, rdx` or
// retargeting `mov rax, X` to `mov rdx, X` (for example wide unsigned squaring `a * a`).
@test
fn x64_mulx_fold_preserves_rax_aliasing() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(
@noinline
pub fn sq_hi_lo(a: u64) (u64, u64) {
    let w = (a as u128) * (a as u128);
    return ((w >> 64) as u64, w as u64);
}
pub fn main() i32 {
    let (hi, lo) = sq_hi_lo(0x123456789ABCDEF0u64);
    if hi != 0x014B66DC33F6ACDCu64 || lo != 0xA5E20890F2A52100u64 {
        return 1;
    }
    return 0;
}
)",
    );
    let r = cli::superc_in(
        p.dir(),
        "inspect -O3 --asm --target=windows --arch=x86_64 --target-cpu=x86-64-v3 --fn=sq_hi_lo main.spc",
    );
    assert(r.ok(), r.text());
    let txt = r.text();
    // If `mulx` was folded from `mov rax, rdi; mul rax`, it must use `%rdx` or `%rdi`, never stale `%rax`.
    assert(!txt.contains("mulxq %rax,"), format("mulx read stale rax:\n{}", txt).as_str());
    let b = p.native_build("--profile=release", "main.spc");
    assert(b.ok(), b.text());
    assert_eq(p.run_bin(), 0);
}

// `reloc_rip` in `x64mir_simd` must use `c.rip_at` and `-(c.len() - c.rip_at)` instead of
// `c.len() - 4` / `-4` so RIP-relative vector comparisons that append a trailing `imm8`
// (AVX-512 `vpcmp*` and AVX/SSE `vcmpps`/`vcmppd`) relocate the `disp32` field instead of
// shifting one byte into `imm8`.
@test
fn x64_simd_reloc_rip_accounts_for_trailing_imm8() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::simd as simd;

@noinline
pub fn choose_i16x32(m: u64, a: [i16; 32], b: [i16; 32]) [i16; 32] {
    let x = Simd::<i16, 32>::from_array(a);
    let y = Simd::<i16, 32>::from_array(b);
    return simd::choose(Mask::<32>::from_bits_truncate(m), x, y).to_array();
}

pub fn main() i32 {
    let a = [7i16; 32];
    let b = [11i16; 32];
    let c = choose_i16x32(0xAAAAAAAAu64, a, b);
    if c[0] != 11 || c[1] != 7 || c[30] != 11 || c[31] != 7 {
        return 1;
    }
    return 0;
}
)",
    );
    let r = cli::superc_in(p.dir(), "inspect -O3 --asm --target=windows --arch=x86_64 --target-cpu=x86-64-v4 main.spc");
    assert(r.ok(), r.text());
    let txt = r.text();
    assert(txt.contains("vpcmpd"), format("expected AVX-512 vpcmpd in:\n{}", txt).as_str());
    for line in txt.lines() {
        if line.contains("vpcmpd") && line.contains("(%rip)") {
            assert(line.contains("-5"), format("bad trailing-imm8 RIP addend:\n{}", line).as_str());
        }
    }
    let b = p.native_build("--profile=release", "main.spc");
    assert(b.ok(), b.text());
    assert_eq(p.run_bin(), 0);
}

// `forward_fp_rsp_leaf` and local RSP forwarding must preserve `ins.src0` and omit `MIF_TIED`
// on 3-operand AVX `MI_FP_ALU_RM` instructions (`vmulss [rsp], xmm_a, xmm_b`) instead of
// overwriting `src0` with `dst` and clobbering/dropping the first operand.
@test
fn x64_avx_fp_rsp_forwarding_preserves_src0() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::simd as simd;

@noinline
pub fn reduce_mul_f32x2(a: [f32; 2]) f32 {
    let v = Simd::<f32, 2>::from_array(a);
    return simd::reduce_mul_tree(v);
}

pub fn main() i32 {
    let r = reduce_mul_f32x2([3.0f32, 5.0f32]);
    if r != 15.0f32 {
        return 1;
    }
    return 0;
}
)",
    );
    let r = cli::superc_in(p.dir(), "inspect -O3 --asm --target=windows --arch=x86_64 --target-cpu=x86-64-v3 main.spc");
    assert(r.ok(), r.text());
    let txt = r.text();
    // Must not multiply an uninitialized `%xmm0` against `%xmm0` or drop the lane-1 shuffle.
    assert(txt.contains("vpshufd"), format("expected lane-1 shuffle in:\n{}", txt).as_str());
    assert(!txt.contains("vmulss %xmm0, %xmm0, %xmm0"), format("corrupted AVX src0:\n{}", txt).as_str());
    let b = p.native_build("--profile=release", "main.spc");
    assert(b.ok(), b.text());
    assert_eq(p.run_bin(), 0);
}

// `resolve_addr` must not peel an `O_ADD`/`O_SUB` index expression onto an inner operand that
// `add_lea_shl` marked `skip_inst = true` (leaving `use_vreg(inner) == NO_REG` and silently
// dropping the index register from `[base + (j + n - k) * 8]`).
@test
fn x64_resolve_addr_does_not_drop_skipped_add_lea_index() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(@noinline
pub fn read_window(un: &[u64; 5], j: usize, n: usize) u64
    requires 2 <= n && n <= 4 && j <= 4 - n
{
    let u2 = un[j + n];
    let u1 = un[j + n - 1];
    let u0 = un[j + n - 2];
    return u2 ^ u1.wrapping_mul(3) ^ u0.wrapping_mul(7);
}

pub fn main() i32 {
    let arr: [u64; 5] = [11, 23, 37, 53, 71];
    let got = read_window(&arr, 2, 2);
    let want = 71u64 ^ (53u64 * 3) ^ (37u64 * 7);
    if got != want {
        return 1;
    }
    return 0;
}
)",
    );
    let r = cli::superc_in(p.dir(), "inspect -O0 --asm --target=windows --arch=x86_64 --fn=read_window main.spc");
    assert(r.ok(), r.text());
    let txt = r.text();
    assert(!txt.contains("-8(%rcx)"), format("dropped index register on un[j + n - 1]:\n{}", txt).as_str());
    assert(!txt.contains("-16(%rcx)"), format("dropped index register on un[j + n - 2]:\n{}", txt).as_str());
    let b = p.native_build("--profile=debug", "main.spc");
    assert(b.ok(), b.text());
    assert_eq(p.run_bin(), 0);
}

// `hoist_zero_vec` inserts a hoisted zero vector into an earlier staging block and shifts
// `Isel::sinsts`; it must also shift every already-emitted synthetic edge-copy block whose
// staging index is greater than `cur_sb` so loop backedge `MI_JMP` blocks keep their target.
@test
fn x64_hoist_zero_vec_shifts_edge_copy_blocks() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(@noinline
pub fn count_eq(xs: []u8, key: u8) usize {
    let mut n: usize = 0;
    for i in 0..xs.len() {
        n += (xs[i] == key) as usize;
    }
    return n;
}

pub fn main() i32 {
    let mut buf: [u8; 256] = [0; 256];
    for i in 0..256 {
        buf[i] = (i & 3) as u8;
    }
    if count_eq(buf[0..256], 2) != 64 {
        return 1;
    }
    return 0;
}
)",
    );
    let r3 = cli::superc_in(
        p.dir(),
        "inspect -O3 --asm --target=windows --arch=x86_64 --target-cpu=x86-64-v3 --fn=count_eq main.spc",
    );
    assert(r3.ok(), r3.text());
    let t3 = r3.text();
    assert(
        t3.contains("addq $64,") && t3.contains("jb .-"),
        format("missing inner loop backedge on v3:\n{}", t3).as_str(),
    );
    let r4 = cli::superc_in(
        p.dir(),
        "inspect -O3 --asm --target=windows --arch=x86_64 --target-cpu=x86-64-v4 --fn=count_eq main.spc",
    );
    assert(r4.ok(), r4.text());
    let t4 = r4.text();
    assert(
        t4.contains("addq $128,") && t4.contains("jb .-"),
        format("missing inner loop backedge on v4:\n{}", t4).as_str(),
    );
    let b = p.native_build("--profile=release", "main.spc");
    assert(b.ok(), b.text());
    assert_eq(p.run_bin(), 0);
}

// Reclaiming a single-use `L_STACK` aggregate slot in `abi_calls` must not lower `cr.spill_base`
// once scratch slots (`cr.spill_top != 0`, e.g. SysV `L_REG` aggregate parameter homes or Win64
// `L_REF_STACK` copies) have already been allocated at `>= cr.spill_base`; otherwise those
// `MEM_RSP` offsets stick past `subq $frame, %rsp` and overwrite saved registers and the return address.
@test
fn x64_l_stack_elision_preserves_frame_for_scratch_slots() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(struct Mat2 {
    a00: u64,
    a01: u64,
    a10: u64,
    a11: u64,
}

extend Mat2 {
    @noinline
    fn combine(self: Mat2, other: Mat2) Mat2 {
        return Mat2 {
            a00: self.a00.wrapping_mul(other.a00).wrapping_add(self.a01.wrapping_mul(other.a10)),
            a01: self.a00.wrapping_mul(other.a01).wrapping_add(self.a01.wrapping_mul(other.a11)),
            a10: self.a10.wrapping_mul(other.a00).wrapping_add(self.a11.wrapping_mul(other.a10)),
            a11: self.a10.wrapping_mul(other.a01).wrapping_add(self.a11.wrapping_mul(other.a11)),
        };
    }
}

@noinline
fn mat_from_seed(x: &u64) Mat2 {
    let v = *x;
    return Mat2 {
        a00: v.wrapping_mul(3).wrapping_add(1),
        a01: v.wrapping_mul(7).wrapping_add(2),
        a10: v.wrapping_mul(5).wrapping_add(3),
        a11: v.wrapping_mul(11).wrapping_add(5),
    };
}

@noinline
fn apply_fold<F: fn(Mat2, &u64) Mat2>(a: Mat2, x: &u64, f: F) Mat2 {
    return f(a, x);
}

struct Pair {
    lo: u64,
    hi: u64,
}

@noinline
fn win_callee(a: u64, b: u64, c: u64, d: u64, p: Pair, xs: []u64, out: Option<&mut u64>) u64 {
    let s = a + b + c + d + p.lo + p.hi + xs[0];
    switch out {
        Some(ptr) => {
            *ptr = s;
        },
        None => {},
    }
    return s;
}

@noinline
fn win_forward(a: u64, b: u64, c: u64, d: u64, p: Pair, xs: &Vector<u64>, out: &mut u64) u64 {
    return win_callee(a, b, c, d, p, xs.as_slice(), Some(out));
}

pub fn main() i32 {
    let x: u64 = 7;
    let id = Mat2 { a00: 1, a01: 0, a10: 0, a11: 1 };
    let r = apply_fold(id, &x, |acc: Mat2, s: &u64| acc.combine(mat_from_seed(s)));
    if r.a00 != 22 || r.a01 != 51 || r.a10 != 38 || r.a11 != 82 {
        return 1;
    }
    let mut v = Vector::<u64>::new();
    v.push(100);
    let mut dst: u64 = 0;
    let s = win_forward(1, 2, 3, 4, Pair { lo: 10, hi: 20 }, &v, &mut dst);
    if s != 140 || dst != 140 {
        return 2;
    }
    return 0;
}
)",
    );
    let r_lin = cli::superc_in(p.dir(), "inspect -O1 --asm --target=linux --arch=x86_64 main.spc");
    assert(r_lin.ok(), r_lin.text());
    let t_lin = r_lin.text();
    // On SysV x86-64, the closure stores `acc` fields into `64(%rsp)` and `80(%rsp)`; the frame must be >= 96.
    assert(
        !t_lin.contains("subq $64, %rsp\n  0008:  movq %rdi, 64(%rsp)"),
        format("SysV closure stores past frame:\n{}", t_lin).as_str(),
    );
    let r_win = cli::superc_in(p.dir(), "inspect -O1 --asm --target=windows --arch=x86_64 --fn=win_forward main.spc");
    assert(r_win.ok(), r_win.text());
    let t_win = r_win.text();
    // On Win64, `win_forward` copies `p` and `xs.as_slice()` into `L_REF_STACK` scratch slots; frame must exceed 128B.
    assert(
        !t_win.contains("subq $128, %rsp") || !t_win.contains(", 128(%rsp)"),
        format("Win64 win_forward stores past frame:\n{}", t_win).as_str(),
    );
    let b = p.native_build("--profile=test", "main.spc");
    assert(b.ok(), b.text());
    assert_eq(p.run_bin(), 0);
}

// Folding `add(add(sub(x, c1), y), c2)` or `sub(add(sub(x, c1), y), c2)` in `x64mir_isel` must
// check that the inner `add_lea_shl` operand is `O_SHL`/`O_MUL`, not `op != O_ADD`; otherwise an
// inner `O_SUB` displacement is fed to `lea_scaled_parts`, dropping `c1` and scaling `x` by 2.
@test
fn x64_add_lea_does_not_misclassify_inner_sub_as_scaled() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(const LINE_BASE: i32 = -5;
const LINE_RANGE: u32 = 14;
const OPCODE_BASE: u32 = 13;

@noinline
pub fn row_op_add(off: u32, r_line: u32, at: &mut u32, line: &mut u32) u64 {
    let ad = off - *at;
    let ld = r_line as i64 - (*line) as i64;
    *at = off;
    *line = r_line;
    if ld >= LINE_BASE as i64 && ld < LINE_BASE as i64 + LINE_RANGE as i64 {
        let op = (ld - LINE_BASE as i64) as u64 + LINE_RANGE as u64 * ad as u64 + OPCODE_BASE as u64;
        if op <= 255 {
            return op;
        }
    }
    return 0;
}

@noinline
pub fn row_op_sub(x: i64, y: i64) i64 {
    let a = x - (-5);
    let b = a + y;
    return b - 13;
}

pub fn main() i32 {
    let mut at: u32 = 0;
    let mut line: u32 = 20;
    if row_op_add(13, 20, &mut at, &mut line) != 200 {
        return 1;
    }
    if row_op_sub(10, 100) != 102 {
        return 2;
    }
    return 0;
}
)",
    );
    let ra = cli::superc_in(p.dir(), "inspect -O1 --asm --target=linux --arch=x86_64 --fn=row_op_add main.spc");
    assert(ra.ok(), ra.text());
    let ta = ra.text();
    assert(!ta.contains(",2),"), format("row_op_add miscompiled inner sub as scale-2 lea:\n{}", ta).as_str());
    let rs = cli::superc_in(p.dir(), "inspect -O1 --asm --target=linux --arch=x86_64 --fn=row_op_sub main.spc");
    assert(rs.ok(), rs.text());
    let ts = rs.text();
    assert(!ts.contains(",2),"), format("row_op_sub miscompiled inner sub as scale-2 lea:\n{}", ts).as_str());
    let b = p.native_build("--profile=test", "main.spc");
    assert(b.ok(), b.text());
    assert_eq(p.run_bin(), 0);
}
