// Native backend tests for register allocation, coalescing, spilling, and loops.
import tests::codegen::native_test::helpers as *;
import lir::ir as *;
import lir::parse as lparse;
import target::native as nat;
import target::table as tgt;
import target::a64 as a64;
import codegen::live as lv;
import tests::cli_harness as cli;

// A loop header's parameter keeps its home past its last use to the back edge, which writes it again;
// here its last use is the checked increment in the back edge's own block.
@test
fn loop_parameters_keep_their_homes() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @id fn global\nsym @f fn global\nfn @f\n  sig (ptr, i64) -> i64\nb0(v0: ptr, v1: i64):\n  v2 = iconst.i64 0\n  v3 = iconst.i64 1\n  jmp b1(v2, v2, v0)\nb1(v4: i64, v5: i64, v6: ptr):\n  v7 = icmp.ult v4, v1\n  br v7, b2, b3\nb2:\n  v8 = load.i64 v6 align 3\n  v9 = call.i64 @id(v8) : (i64) -> i64\n  v10 = add.i64 v5, v9\n  v11 = ptradd v6+8\n  v12, v13 = addo.u.i64 v4, v3\n  br v13, b4, b1(v12, v10, v11)\nb3:\n  ret v5\nb4: cold\n  panic \"attempt to add with overflow\"\n";
    let drv = "#include <stdint.h>\nint64_t f(const int64_t *, int64_t);\nint64_t id(int64_t x) { return x; }\nvoid __sc_panic(const char *m) { (void)m; __builtin_trap(); }\nint main(void) {\n  int64_t a[4] = {1, 2, 3, 4};\n  return f(a, 4) == 10 ? 0 : 1;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Values a loop keeps past their last use in its last block hold their homes over the back edge: a
// later value of that block takes no register or slot of theirs.
@test
fn loop_kept_values_keep_their_homes() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @id fn global\nsym @f fn global\nfn @f\n  sig (ptr, ptr, ptr, ptr, ptr, ptr, ptr, ptr, i64) -> i64\nb0(v0: ptr, v1: ptr, v2: ptr, v3: ptr, v4: ptr, v5: ptr, v6: ptr, v7: ptr, v8: i64):\n  v9 = iconst.i64 0\n  v10 = iconst.i64 1\n  jmp b1(v9, v9)\nb1(v11: i64, v12: i64):\n  v13 = icmp.ult v11, v8\n  br v13, b2, b3\nb2:\n  v14 = load.i64 v0 align 3\n  v15 = load.i64 v1 align 3\n  v16 = load.i64 v2 align 3\n  v17 = load.i64 v3 align 3\n  v18 = load.i64 v4 align 3\n  v19 = load.i64 v5 align 3\n  v20 = load.i64 v6 align 3\n  v21 = load.i64 v7 align 3\n  v22 = add.i64 v14, v15\n  v23 = add.i64 v22, v16\n  v24 = add.i64 v23, v17\n  v25 = add.i64 v24, v18\n  v26 = add.i64 v25, v19\n  v27 = add.i64 v26, v20\n  v28 = add.i64 v27, v21\n  v29 = add.i64 v12, v28\n  v30 = call.i64 @id(v29) : (i64) -> i64\n  v31 = call.i64 @id(v11) : (i64) -> i64\n  v32 = add.i64 v31, v10\n  jmp b1(v32, v30)\nb3:\n  ret v12\n";
    let drv = "#include <stdint.h>\nint64_t f(const int64_t *, const int64_t *, const int64_t *, const int64_t *, const int64_t *, const int64_t *, const int64_t *, const int64_t *, int64_t);\nint64_t id(int64_t x) { return x; }\nint main(void) {\n  int64_t a[8] = {1, 2, 3, 4, 5, 6, 7, 8};\n  return f(a, a + 1, a + 2, a + 3, a + 4, a + 5, a + 6, a + 7, 3) == 108 ? 0 : 1;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Loops whose exit passes a value the back edge passes on too (a swap: Euclid's remainders, Fibonacci
// pairs), ending on a register test or on flags: one edge's moves among the other's run before the branch
// (arm64 `homes_free`), the test's register kept.
@test
fn loops_ending_on_a_swap_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @gcd fn global
sym @fibm fn global
fn @gcd
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = icmp.eq v1, v2
  br v3, b2(v0), b1(v0, v1)
b1(v4: i32, v5: i32):
  v6 = urem.i32 v4, v5
  v7 = icmp.eq v6, v2
  br v7, b2(v5), b1(v5, v6)
b2(v8: i32):
  ret v8
fn @fibm
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jmp b1(v2, v3, v0)
b1(v4: i64, v5: i64, v6: i64):
  v7 = add.i64 v4, v5
  v8 = urem.i64 v7, v1
  v9 = sub.i64 v6, v3
  v10 = icmp.ult v9, v3
  br v10, b2(v5), b1(v5, v8, v9)
b2(v11: i64):
  ret v11
)";
    let drv = "#include <stdint.h>\nuint32_t gcd(uint32_t, uint32_t);\nuint64_t fibm(uint64_t, uint64_t);\nint main(void) {\n  for (uint32_t a = 0; a < 60; a++)\n    for (uint32_t b = 0; b < 60; b++) {\n      uint32_t x = a, y = b;\n      while (y != 0) { uint32_t r = x % y; x = y; y = r; }\n      if (gcd(a, b) != x) return 1;\n    }\n  for (uint64_t n = 1; n < 40; n++) {\n    uint64_t p = 0, q = 1, k = n;\n    for (;;) { uint64_t s = (p + q) % 1000003; k--; if (k < 1) break; p = q; q = s; }\n    if (fibm(n, 1000003) != q) return 2;\n  }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A value a loop's entry edge passes that no block the loop reaches reads takes the same register as the
// loop's parameter (`lv::Live::assign`; arm64), its early return laid out before the loop
// (`early_returns`): `@gcd`'s `a`, which that return reads, is the loop's first parameter in x0, so only the
// loop's two moves stay (no copy on the entry or the exit). It gives the C results.
@test
fn loop_parameters_take_the_registers_of_values_dead_in_the_loop() {
    let lir = M"(lir ptr 8
sym @gcd fn global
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
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj), "the object");
    // Register copies (`mov`: ORR with the zero register, either width).
    assert_eq(elf_text_count(&obj, 0x7FE0FFE0, 0x2A0003E0), 2);
    let drv = "#include <stdint.h>\nuint32_t gcd(uint32_t, uint32_t);\nint main(void) {\n  for (uint32_t a = 0; a < 40; a++)\n    for (uint32_t b = 0; b < 40; b++) {\n      uint32_t x = a, y = b;\n      while (y != 0) { uint32_t r = x % y; x = y; y = r; }\n      if (gcd(a, b) != x) return 1;\n    }\n  return 0;\n}\n";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// A call's result that the back edge passes to the loop's parameter, read past the loop across another
// call, takes a callee-saved register, and the parameter, whose last read is the call, takes it too
// (`lv::Live::assign`, `over`): one copy to the argument register and one from the result register per
// round, none on the back edge (arm64 and x86-64). In `@scan` the call is in a rare block, which saves
// the scratch homes around it: its result, in the parameter's register, stays (`scratch_gone`). It gives
// the C results.
@test
fn a_call_result_a_loop_passes_back_shares_the_parameters_register() {
    let lir = M"(lir ptr 8
sym @g fn global
sym @h fn global
sym @f fn global
sym @skip fn global
sym @scan fn global
fn @f
  sig (i64, i32) -> i64
b0(v0: i64, v1: i32):
  v2 = iconst.i32 0
  v3 = iconst.i32 1
  jmp b1(v0, v1)
b1(v4: i64, v5: i32):
  v6 = call.i64 @g(v4) : (i64) -> i64
  v7 = sub.i32 v5, v3
  v8 = icmp.ne v7, v2
  br v8, b1(v6, v7), b2
b2:
  call @h() : () -> void
  ret v6
fn @scan
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 1
  v3 = iconst.i8 0
  jmp b1(v1)
b1(v4: i64):
  v5 = ptradd v0, v4 * 1 inbounds nonnull
  v6 = load.i8 v5 align 0
  v7 = icmp.eq v6, v3
  br v7, b5, b2
b2:
  v8 = icmp.slt v6, v3
  br v8, b3, b4
b3: unlikely
  v9 = call.i64 @skip(v0, v4) : (ptr, i64) -> i64
  jmp b6(v9)
b4:
  v10 = add.i64 v4, v2
  jmp b6(v10)
b5:
  ret v4
b6(v11: i64):
  jmp b1(v11)
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj), "the object");
    // Register copies (`mov`: ORR with the zero register, either width): at most 10 across `f` and `scan`.
    assert(elf_text_count(&obj, 0x7FE0FFE0, 0x2A0003E0) <= 10, "at most 10 register copies");
    obj.truncate(0);
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the x86-64 object",
    );
    // f: `call g; mov r12, rax; sub ebx, 1` (or `decl ebx`), no move on the back edge. scan: `call skip; jmp` (result
    // stays directly in rax), `call skip; mov rdi, [rsp]; leave; jmp` when the cold call shrink-wraps, or `call skip; mov rsi, rax`.
    let fr: [u8; 6] = [0x49, 0x89, 0xC4, 0x83, 0xEB, 0x01];
    let fr_dec: [u8; 5] = [0x49, 0x89, 0xC4, 0xFF, 0xCB];
    let sr: [u8; 8] = [0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xC6];
    let sr_direct: [u8; 6] = [0xE8, 0x00, 0x00, 0x00, 0x00, 0xEB];
    let sr_shrink: [u8; 11] = [0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x3C, 0x24, 0xC9, 0xEB];
    assert(holds(&obj, fr[0..6]) || holds(&obj, fr_dec[0..5]), "f's result in its parameter's register");
    assert(
        holds(&obj, sr[0..8]) || holds(&obj, sr_direct[0..6]) || holds(&obj, sr_shrink[0..11]),
        "scan's result kept after the call",
    );
    let drv = M"(#include <stdint.h>
uint64_t f(uint64_t, uint32_t);
uintptr_t scan(const char *, uintptr_t);
static int hs;
uint64_t g(uint64_t x) { return x * 3 + 1; }
void h(void) { hs++; }
uintptr_t skip(const char *s, uintptr_t i) { return (s[i] & 0xF0) == 0xE0 ? i + 3 : i + 2; }
int main(void) {
  for (uint32_t n = 1; n < 30; n++) {
    uint64_t x = n * 7;
    for (uint32_t k = 0; k < n; k++) x = x * 3 + 1;
    if (f(n * 7, n) != x) return 1;
  }
  if (hs != 29) return 2;
  const char *t = "a\xC3\xA9" "b\xE2\x82\xAC" "cd";
  return scan(t, 0) == 9 && scan(t, 4) == 9 ? 0 : 3;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        // wasm32's pointer sums take a 32-bit index: `@scan`'s positions are 32-bit there.
        let at = lir.find("fn @scan") as usize;
        let w = format("{}{}", lir.slice(0, at), String::from_str(lir.slice(at, lir.len())).replace("i64", "i32"));
        assert_eq(run_wasm(&w, drv), 0);
    }
}

// An edge that passes only constants past a loop has its moves in a stub at the first place no block falls
// into (`lv::Live::late`); a block with no code falls into the next, so that is not such a place: `b27`,
// whose arguments already sit in `b1`'s parameter registers (`lv::Live::assign`), has none after
// loop `b14` ends with a jump. The stub of `b0`'s edge to `b27` went between them and jumped to itself
// (arm64: a `b` one word back, to its move). It gives the C results.
@test
fn late_edge_stubs_skip_blocks_without_code() {
    let lir = M"(lir ptr 8
sym @sv fn global
sym @sift fn global
sym @oops fn global
sym @tick fn global
sym @cancel fn global
sym @slot data global
sym @msg data global
fn @sv
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (ptr, i64, i8) -> void
  ref p0 24 noalias
  owned p0 0
  bool p2
  slot s0 size 16 align 3
b0(v0: ptr, v1: i64, v2: i8):
  v3 = iconst.i32 0
  v4 = iconst.i32 2048
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  v7 = iconst.i32 1
  v8 = slotaddr s0
  v9 = symaddr @msg
  v10 = iconst.i64 33
  v11 = load.i64 v0+8 align 3 tbaa 4
  v12 = sub.i64 v11, v1
  v13 = lshr.i64 v12, v6
  v14 = icmp.ne v13, v5
  br v14, b14(v4, v13), b27(v4)
b1(v15: i64, v16: i32):
  v17 = icmp.ugt v15, v6
  br v17, b3, b2
b2:
  ret
b3:
  v18 = sub.i32 v16, v7
  v19 = icmp.eq v18, v3
  br v19, b23, b24(v18, v3)
b4:
  v20 = sub.i64 v15, v6
  v21 = add.i64 v1, v20
  v22 = load.i64 v0+8 align 3 tbaa 4
  v23 = icmp.ult v1, v21
  v24 = select.i64 v23, v21, v1
  v25 = icmp.ule v22, v24
  br v25, b6, b5
b5:
  v26 = load.ptr v0 align 3 tbaa 8
  v27 = ptradd v26, v1 * 8
  v28 = load.i64 v27 align 3 tbaa 4
  v29 = ptradd v26, v21 * 8
  v30 = load.i64 v29 align 3 tbaa 4
  store v30, v27 align 3 tbaa 4
  store v28, v29 align 3 tbaa 4
  call @sift(v0, v1, v5, v20, v2) : (ptr, i64, i64, i64, i8) -> void
  jmp b1(v20, v77)
b6: unlikely
  store v9, v8 align 3
  store v10, v8+8 align 3
  call @oops(v8) : (l0) -> void
  unreachable
b7:
  v31 = iconst.ptr 0
  v32 = symaddr @slot
  v33 = load.ptr v32 align 3 tbaa 8
  v34 = icmp.ne v33, v31
  br v34, b8, b10
b8:
  v35 = load.i32 v33+32 align 2 tbaa 3
  v36 = icmp.ne v35, v3
  v37 = select.ptr v36, v31, v33
  v38 = icmp.eq v37, v31
  br v38, b10, b9
b9:
  store v3, v37+316 align 2 tbaa 3
  v39 = load.i32 v37+304 align 2 tbaa 3
  v40 = add.i32 v39, v7
  store v40, v37+304 align 2 tbaa 3
  jmp b10
b10:
  v41 = symaddr @slot
  v42 = load.ptr v41 align 3 tbaa 8
  v43 = icmp.ne v42, v31
  br v43, b11, b13
b11:
  v44 = load.i32 v42+32 align 2 tbaa 3
  v45 = icmp.ne v44, v3
  v46 = select.ptr v45, v31, v42
  v47 = icmp.eq v46, v31
  br v47, b13, b12
b12:
  v48 = load.i32 v46+304 align 2 tbaa 3
  v49 = sub.i32 v48, v7
  store v49, v46+304 align 2 tbaa 3
  store v7, v46+316 align 2 tbaa 3
  ret
b13:
  ret
b14(v50: i32, v51: i64):
  v52 = sub.i32 v50, v7
  v53 = icmp.eq v52, v3
  br v53, b25, b26(v52, v3)
b15:
  v54 = sub.i64 v51, v6
  call @sift(v0, v1, v54, v12, v2) : (ptr, i64, i64, i64, i8) -> void
  v55 = icmp.ne v54, v5
  br v55, b14(v82, v54), b27(v82)
b16:
  v56 = iconst.ptr 0
  v57 = symaddr @slot
  v58 = load.ptr v57 align 3 tbaa 8
  v59 = icmp.ne v58, v56
  br v59, b17, b19
b17:
  v60 = load.i32 v58+32 align 2 tbaa 3
  v61 = icmp.ne v60, v3
  v62 = select.ptr v61, v56, v58
  v63 = icmp.eq v62, v56
  br v63, b19, b18
b18:
  store v3, v62+316 align 2 tbaa 3
  v64 = load.i32 v62+304 align 2 tbaa 3
  v65 = add.i32 v64, v7
  store v65, v62+304 align 2 tbaa 3
  jmp b19
b19:
  v66 = symaddr @slot
  v67 = load.ptr v66 align 3 tbaa 8
  v68 = icmp.ne v67, v56
  br v68, b20, b22
b20:
  v69 = load.i32 v67+32 align 2 tbaa 3
  v70 = icmp.ne v69, v3
  v71 = select.ptr v70, v56, v67
  v72 = icmp.eq v71, v56
  br v72, b22, b21
b21:
  v73 = load.i32 v71+304 align 2 tbaa 3
  v74 = sub.i32 v73, v7
  store v74, v71+304 align 2 tbaa 3
  store v7, v71+316 align 2 tbaa 3
  ret
b22:
  ret
b23: unlikely
  v75 = call.i32 @tick() : () -> i32
  v76 = call.i32 @cancel() : () -> i32
  jmp b24(v75, v76)
b24(v77: i32, v78: i32):
  v79 = icmp.eq v78, v7
  br v79, b7, b4
b25: unlikely
  v80 = call.i32 @tick() : () -> i32
  v81 = call.i32 @cancel() : () -> i32
  jmp b26(v80, v81)
b26(v82: i32, v83: i32):
  v84 = icmp.eq v83, v7
  br v84, b16, b15
b27(v85: i32):
  jmp b1(v12, v85)
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj), "the object");
    assert_eq(elf_text_count(&obj, 0xFFFFFFFF, 0x17FFFFFF), 0);
    let drv = "#include <stdint.h>\n#include <stdlib.h>\nstruct V { int64_t *p; uint64_t n; };\nstruct M { const void *s; int64_t n; };\nvoid sv(struct V *, uint64_t, uint8_t);\nvoid *slot = 0;\nchar msg[33];\nstatic uint64_t l[64], c;\nvoid sift(struct V *v, uint64_t f, uint64_t k, uint64_t n, uint8_t u) { l[c++] = k * 1000 + n + f * 100000 + u * 10000000; }\nvoid oops(struct M m) { exit(3); }\nint tick(void) { return 2048; }\nint cancel(void) { return 0; }\nint main(void) {\n  static int64_t a[40], w[40];\n  for (uint64_t len = 0; len < 40; len++)\n    for (uint64_t f = 0; f <= len && f < 3; f++) {\n      struct V v = {a, len};\n      for (uint64_t i = 0; i < len; i++) a[i] = w[i] = (int64_t)(i * 7 % 13);\n      c = 0;\n      sv(&v, f, (uint8_t)(len & 1));\n      uint64_t n = len - f, q = 0, x = f * 100000 + (len & 1) * 10000000;\n      for (uint64_t k = n / 2; k > 0; k--, q++)\n        if (l[q] != (k - 1) * 1000 + n + x) return 1;\n      for (uint64_t e = n; e > 1; e--, q++) {\n        int64_t s = w[f]; w[f] = w[f + e - 1]; w[f + e - 1] = s;\n        if (l[q] != e - 1 + x) return 2;\n      }\n      if (c != q) return 4;\n      for (uint64_t i = 0; i < len; i++)\n        if (a[i] != w[i]) return 5;\n    }\n  return 0;\n}\n";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// The late edges' stubs go at the first place no block falls into, and a far conditional branch's test
// (arm64, retried with every conditional branch over a `b`) jumps past that `b` to the next block: that is
// such a place. `b2`'s bit test to `b4`, 40 KB away past `b3`, makes the retry; the stub of `b0`'s late edge
// into `b2` went between the `b` and `b3`, so an odd count re-entered `b2` with 4.
@test
fn late_edge_stubs_skip_far_branch_landings() {
    let mut lir = String::from_str(
        "lir ptr 8\nsym @f fn global\nfn @f\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n  v2 = iconst.i64 0\n  v3 = iconst.i64 1\n  v4 = iconst.i64 4\n  v5 = icmp.ne v1, v2\n  br v5, b1(v2), b2(v4)\nb1(v6: i64):\n  v7 = add.i64 v6, v3\n  v8 = icmp.ult v7, v0\n  br v8, b1(v7), b2(v7)\nb2(v9: i64):\n  v10 = and.i64 v9, v3\n  v11 = icmp.ne v10, v2\n  br v11, b3, b4(v9)\nb3:\n  v12 = add.i64 v9, v3\n",
    );
    for k in 0..9999u32 {
        lir.format_into("  v{} = add.i64 v{}, v3\n", 13 + k, 12 + k);
    }
    lir.push_str("  jmp b4(v10011)\nb4(v10012: i64):\n  ret v10012\n");
    if cli::has_cc() {
        assert_eq(
            run_native(
                &lir,
                "long long f(long long, long long);\nint main(void) {\n  if (f(5, 1) != 10005) return 1;\n  if (f(4, 1) != 4) return 2;\n  if (f(9, 0) != 4) return 3;\n  return 0;\n}\n",
            ),
            0,
        );
    }
}

// System V: a body with a result in memory that calls an intrinsic keeps the result's pointer in its slot
// (`x64gen::kept_sret` takes no body with a call): the intrinsic's code reads its argument in edi (`movd
// %edi, %xmm`), which the call moves there over the pointer (mov rdi, rsi: 48 89 F7). The slot's store (mov
// [rsp + d], rdi: 48 89 3C 24 or 48 89 7C 24) stays; the result arrives whole on an x86-64 host.
@test
fn a_result_pointer_stays_in_its_slot_past_an_intrinsic() {
    let lir = M"(lir ptr 8
sym @_mm_cvtsi32_si128 fn global
sym @mk fn global
fn @mk
  sig (i32) -> v8i32
b0(v0: i32):
  v1 = call.v2i64 @_mm_cvtsi32_si128(v0) : (i32) -> v2i64
  v2 = vextract.0.i64 v1
  v3 = trunc.i32 v2
  v4 = splat.v8i32 v3
  ret v4
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    let mv32: [u8; 2] = [0x89, 0xF7];
    let save_rax: [u8; 3] = [0x48, 0x89, 0xF8];
    let at0: [u8; 4] = [0x48, 0x89, 0x3C, 0x24];
    let atd: [u8; 4] = [0x48, 0x89, 0x7C, 0x24];
    assert(
        holds(&obj, mv32[0..2]) && (holds(&obj, save_rax[0..3]) || holds(&obj, at0[0..4]) || holds(&obj, atd[0..4])),
        "the pointer preserved past the intrinsic",
    );
    let drv = M"(#include <stdint.h>
typedef struct { int32_t v[8]; } V8;
V8 mk(int32_t);
int main(void) {
  V8 r = mk(-77);
  for (int k = 0; k < 8; k++) if (r.v[k] != -77) return 1 + k;
  return 0;
}
)";
    if cli::has_cc() && tgt::host_isa() == tgt::axis_index("x86_64", true) {
        assert_eq(run_native(lir, drv), 0);
    }
}

// A loop that carries 18 vectors, more than the caller-saved vector homes: on arm64 the others take
// v8..v15, whose low halves the prologue saves; none goes through memory, and each sum is right.
@test
fn many_loop_vectors_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @acc fn global\nfn @acc\n  sig (ptr, i64, ptr) -> void\nb0(v0: ptr, v1: i64, v2: ptr):\n  v3 = iconst.i32 0\n  v4 = splat.v4i32 v3\n  v5 = iconst.i64 0\n  jmp b1(v5, v4, v4, v4, v4, v4, v4, v4, v4, v4, v4, v4, v4, v4, v4, v4, v4, v4, v4)\nb1(v6: i64, v7: v4i32, v8: v4i32, v9: v4i32, v10: v4i32, v11: v4i32, v12: v4i32, v13: v4i32, v14: v4i32, v15: v4i32, v16: v4i32, v17: v4i32, v18: v4i32, v19: v4i32, v20: v4i32, v21: v4i32, v22: v4i32, v23: v4i32, v24: v4i32):\n  v25 = icmp.ult v6, v1\n  br v25, b2, b3\nb2:\n  v26 = iconst.i64 288\n  v27 = mul.i64 v6, v26\n  v28 = ptradd v0, v27 * 1\n  v29 = load.v4i32 v28+0 align 2\n  v30 = add.v4i32 v7, v29\n  v31 = load.v4i32 v28+16 align 2\n  v32 = add.v4i32 v8, v31\n  v33 = load.v4i32 v28+32 align 2\n  v34 = add.v4i32 v9, v33\n  v35 = load.v4i32 v28+48 align 2\n  v36 = add.v4i32 v10, v35\n  v37 = load.v4i32 v28+64 align 2\n  v38 = add.v4i32 v11, v37\n  v39 = load.v4i32 v28+80 align 2\n  v40 = add.v4i32 v12, v39\n  v41 = load.v4i32 v28+96 align 2\n  v42 = add.v4i32 v13, v41\n  v43 = load.v4i32 v28+112 align 2\n  v44 = add.v4i32 v14, v43\n  v45 = load.v4i32 v28+128 align 2\n  v46 = add.v4i32 v15, v45\n  v47 = load.v4i32 v28+144 align 2\n  v48 = add.v4i32 v16, v47\n  v49 = load.v4i32 v28+160 align 2\n  v50 = add.v4i32 v17, v49\n  v51 = load.v4i32 v28+176 align 2\n  v52 = add.v4i32 v18, v51\n  v53 = load.v4i32 v28+192 align 2\n  v54 = add.v4i32 v19, v53\n  v55 = load.v4i32 v28+208 align 2\n  v56 = add.v4i32 v20, v55\n  v57 = load.v4i32 v28+224 align 2\n  v58 = add.v4i32 v21, v57\n  v59 = load.v4i32 v28+240 align 2\n  v60 = add.v4i32 v22, v59\n  v61 = load.v4i32 v28+256 align 2\n  v62 = add.v4i32 v23, v61\n  v63 = load.v4i32 v28+272 align 2\n  v64 = add.v4i32 v24, v63\n  v65 = iconst.i64 1\n  v66 = add.i64 v6, v65\n  jmp b1(v66, v30, v32, v34, v36, v38, v40, v42, v44, v46, v48, v50, v52, v54, v56, v58, v60, v62, v64)\nb3:\n  store v7, v2+0 align 2\n  store v8, v2+16 align 2\n  store v9, v2+32 align 2\n  store v10, v2+48 align 2\n  store v11, v2+64 align 2\n  store v12, v2+80 align 2\n  store v13, v2+96 align 2\n  store v14, v2+112 align 2\n  store v15, v2+128 align 2\n  store v16, v2+144 align 2\n  store v17, v2+160 align 2\n  store v18, v2+176 align 2\n  store v19, v2+192 align 2\n  store v20, v2+208 align 2\n  store v21, v2+224 align 2\n  store v22, v2+240 align 2\n  store v23, v2+256 align 2\n  store v24, v2+272 align 2\n  ret\n";
    let drv = "#include <stdint.h>\nvoid acc(const uint32_t *, int64_t, uint32_t *);\nint main(void) {\n  static uint32_t a[5 * 18 * 4];\n  uint32_t d[18 * 4];\n  for (int k = 0; k < 5 * 18 * 4; k++) a[k] = (uint32_t)(k * 2654435761u);\n  acc(a, 5, d);\n  for (int k = 0; k < 18 * 4; k++) {\n    uint32_t s = 0;\n    for (int r = 0; r < 5; r++) s += a[r * 18 * 4 + k];\n    if (d[k] != s) return 1;\n  }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// x86-64: a commutative operation whose result the return's part takes writes over the operand already in
// that register (`or rax, rdx`, no copy after); a loop's products that replace its header parameters share
// their registers in the plan, so the invariant bound and the exit's parameters keep registers too (no
// frame for slots). Each runs as before.
@test
fn x86_results_and_loop_steps_keep_their_registers() {
    let lir = M"(lir ptr 8
sym @dm fn global
sym @fact fn global
fn @dm
  layout l0 size 8 align 2 [0 i32, 4 i32]
  sig (i32, i32) -> l0
b0(v0: i32, v1: i32, v2: ptr):
  v3 = iconst.i64 32
  v4 = udiv.i32 v0, v1
  v5 = mul.i32 v4, v1
  v6 = sub.i32 v0, v5
  v7 = zext.i64 v6
  v8 = shl.i64 v7, v3
  v9 = zext.i64 v4
  v10 = or.i64 v8, v9
  store v10, v2 align 2
  ret
fn @fact
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = iconst.i64 0
  v3 = iconst.i64 -4
  v4 = and.i64 v0, v3
  v5 = icmp.ne v4, v2
  br v5, b3, b2(v0, v1)
b1(v6: i64, v7: i64):
  v8 = mul.i64 v7, v6
  v9 = sub.i64 v6, v1
  v10 = icmp.eq v9, v2
  br v10, b7, b1(v9, v8)
b2(v11: i64, v12: i64):
  v13 = icmp.eq v11, v2
  br v13, b6(v12), b1(v11, v12)
b3:
  v14 = sub.i64 v0, v4
  v15 = iconst.i64 2
  v16 = iconst.i64 3
  v17 = iconst.i64 4
  jmp b4(v0, v1, v1, v1, v1)
b4(v18: i64, v19: i64, v20: i64, v21: i64, v22: i64):
  v23 = sub.i64 v18, v1
  v24 = sub.i64 v18, v15
  v25 = sub.i64 v18, v16
  v26 = mul.i64 v19, v18
  v27 = mul.i64 v20, v23
  v28 = mul.i64 v21, v24
  v29 = mul.i64 v22, v25
  v30 = sub.i64 v18, v17
  v31 = icmp.ugt v30, v14
  br v31, b4(v30, v26, v27, v28, v29), b5
b5:
  v32 = mul.i64 v26, v27
  v33 = mul.i64 v32, v28
  v34 = mul.i64 v33, v29
  jmp b2(v14, v34)
b6(v35: i64):
  ret v35
b7:
  ret v8
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the x86-64 object",
    );
    // dm: or rax, rdi; leave; ret. fact: no `sub rsp, imm8` (no slot).
    let orr: [u8; 5] = [0x48, 0x09, 0xF8, 0xC9, 0xC3];
    let sub_rsp: [u8; 3] = [0x48, 0x83, 0xEC];
    assert(holds(&obj, orr[0..5]), "dm's or");
    assert(!holds(&obj, sub_rsp[0..3]), "fact's slots");
    let drv = M"(#include <stdint.h>
struct qr { uint32_t q, r; };
struct qr dm(uint32_t, uint32_t);
uint64_t fact(uint64_t);
int main(void) {
  for (uint32_t a = 0; a < 50; a++) {
    struct qr x = dm(a * 977u + 13u, a % 7u + 1u);
    if (x.q != (a * 977u + 13u) / (a % 7u + 1u) || x.r != (a * 977u + 13u) % (a % 7u + 1u)) return 1;
    uint64_t f = 1;
    for (uint64_t k = 1; k <= a; k++) f *= k;
    if (fact(a) != f) return 2;
  }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// Float loop values across calls: callee-saved xmm homes under Microsoft x64 (the prologue saves them, so
// the C caller's live doubles survive), memory under System V, v8..v15 on arm64.
@test
fn float_loop_values_live_across_calls() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @g fn global\nsym @fl fn global\nfn @fl\n  sig (i64) -> f64\nb0(v0: i64):\n  v1 = iconst.i64 0\n  v2 = fconst.f64 0x3ff0000000000000\n  v3 = fconst.f64 0x4000000000000000\n  jmp b1(v1, v2, v3, v3)\nb1(v4: i64, v5: f64, v6: f64, v7: f64):\n  v8 = call.f64 @g(v4) : (i64) -> f64\n  v9 = fadd.f64 v5, v8\n  v10 = fmul.f64 v6, v3\n  v11 = fsub.f64 v7, v8\n  v12 = iconst.i64 1\n  v13 = add.i64 v4, v12\n  v14 = icmp.slt v13, v0\n  br v14, b1(v13, v9, v10, v11), b2\nb2:\n  v15 = fadd.f64 v9, v10\n  v16 = fadd.f64 v15, v11\n  ret v16\n";
    let drv = "#include <stdint.h>\ndouble fl(int64_t);\ndouble g(int64_t i) { return (double)i * 0.5; }\nint main(void) {\n  double s = 0, t = 1, u = 3, w = 7;\n  for (int k = 0; k < 4; k++) {\n    double r = fl(10);\n    s += r;\n    t *= 1.5;\n    u -= 0.25;\n    w += t;\n  }\n  return s == 4 * 2051.0 && t == 5.0625 && u == 2.0 && w == 19.1875 ? 0 : 1;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Six sums a loop updates on one side of a branch, then passes through a block that jumps back to the
// header: that block's parameters share the header parameters' registers (`Live::assign`) or slots (`back_share`), and
// the updates write them in place.
@test
fn sums_through_a_join_into_the_loop_header_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @acc fn global\nfn @acc\n  sig (i64) -> i64\nb0(v0: i64):\n  v1 = iconst.i64 0\n  v2 = iconst.i64 1\n  v3 = iconst.i64 3\n  v4 = iconst.i64 5\n  jmp b1(v1, v1, v1, v1, v1, v1, v1)\nb1(v5: i64, v6: i64, v7: i64, v8: i64, v9: i64, v10: i64, v11: i64):\n  v12 = icmp.slt v5, v0\n  br v12, b2, b5\nb2:\n  v13 = and.i64 v5, v2\n  v14 = icmp.ne v13, v1\n  br v14, b3, b4(v6, v7, v8, v9, v10, v11)\nb3:\n  v15 = add.i64 v6, v5\n  v16 = add.i64 v7, v3\n  v17 = add.i64 v8, v13\n  v18 = mul.i64 v5, v4\n  v19 = add.i64 v9, v18\n  v20 = sub.i64 v10, v5\n  v21 = xor.i64 v11, v5\n  jmp b4(v15, v16, v17, v19, v20, v21)\nb4(v22: i64, v23: i64, v24: i64, v25: i64, v26: i64, v27: i64):\n  v28 = add.i64 v5, v2\n  jmp b1(v28, v22, v23, v24, v25, v26, v27)\nb5:\n  v29 = mul.i64 v7, v3\n  v30 = mul.i64 v8, v4\n  v31 = iconst.i64 7\n  v32 = mul.i64 v9, v31\n  v33 = iconst.i64 11\n  v34 = mul.i64 v10, v33\n  v35 = iconst.i64 13\n  v36 = mul.i64 v11, v35\n  v37 = add.i64 v6, v29\n  v38 = add.i64 v37, v30\n  v39 = add.i64 v38, v32\n  v40 = add.i64 v39, v34\n  v41 = add.i64 v40, v36\n  ret v41\n";
    let drv = "#include <stdint.h>\nint64_t acc(int64_t);\nstatic int64_t want(int64_t n) {\n  int64_t a = 0, b = 0, c = 0, d = 0, e = 0, f = 0;\n  for (int64_t i = 0; i < n; i++) {\n    if (i & 1) { a += i; b += 3; c += i & 1; d += i * 5; e -= i; f ^= i; }\n  }\n  return a + b * 3 + c * 5 + d * 7 + e * 11 + f * 13;\n}\nint main(void) {\n  int64_t ns[4] = {0, 1, 10, 1001};\n  for (int k = 0; k < 4; k++) if (acc(ns[k]) != want(ns[k])) return k + 1;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A loop whose latch exits on its other edge: the next counter is defined in the counter's register when
// no path from that exit reads the counter before the header (`probe`; the header's own exit reads it
// first), and not when one does (`last` reads the counter the latch leaves with).
@test
fn a_latch_exit_that_reads_no_counter_lets_the_step_take_its_register() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @probe fn global\nsym @last fn global\nfn @probe\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n  v2 = iconst.i64 0\n  v3 = iconst.i64 1\n  v4 = iconst.i64 3\n  v5 = iconst.i64 10\n  v6 = iconst.i64 -1\n  jmp b1(v2)\nb1(v7: i64):\n  v8 = mul.i64 v7, v4\n  v9 = icmp.eq v8, v1\n  br v9, b3, b2\nb2:\n  v10 = add.i64 v7, v3\n  v11 = icmp.slt v10, v0\n  br v11, b1(v10), b4\nb3:\n  v12 = mul.i64 v7, v5\n  ret v12\nb4:\n  ret v6\nfn @last\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n  v2 = iconst.i64 0\n  v3 = iconst.i64 1\n  v4 = iconst.i64 3\n  v5 = iconst.i64 10\n  v6 = iconst.i64 100\n  jmp b1(v2)\nb1(v7: i64):\n  v8 = mul.i64 v7, v4\n  v9 = icmp.eq v8, v1\n  br v9, b3, b2\nb2:\n  v10 = add.i64 v7, v3\n  v11 = icmp.slt v10, v0\n  br v11, b1(v10), b4\nb3:\n  v12 = mul.i64 v7, v5\n  ret v12\nb4:\n  v13 = mul.i64 v7, v6\n  ret v13\n";
    let drv = "#include <stdint.h>\nint64_t probe(int64_t, int64_t);\nint64_t last(int64_t, int64_t);\nint main(void) {\n  if (probe(10, 9) != 30 || probe(10, 27) != 90 || probe(10, 11) != -1 || probe(1, 0) != 0) return 1;\n  if (last(10, 9) != 30 || last(10, 11) != 900 || last(1, 5) != 0) return 2;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// x86-64: the registers a loop's values take are capped by the largest need of the loop's blocks, not of
// the body: `@acc`'s last block multiplies with an overflow test, which needs 8 registers, while its loop keeps 7 values,
// all in registers (no `[rsp]` move). It gives the C results.
@test
fn x86_loop_homes_take_their_blocks_cap() {
    let lir = M"(lir ptr 8
sym @acc fn global
fn @acc
  sig (ptr, i64, ptr) -> void
b0(v0: ptr, v1: i64, v2: ptr):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3, v3, v3, v3, v3)
b1(v5: i64, v6: i64, v7: i64, v8: i64, v9: i64):
  v10 = icmp.ult v5, v1
  br v10, b2, b3
b2:
  v11 = ptradd v0, v5 * 8
  v12 = load.i64 v11 align 3
  v13 = add.i64 v6, v12
  v14 = xor.i64 v7, v12
  v15 = sub.i64 v8, v12
  v16 = or.i64 v9, v12
  v17 = add.i64 v5, v4
  jmp b1(v17, v13, v14, v15, v16)
b3:
  v18 = add.i64 v6, v7
  v19 = add.i64 v18, v8
  v20 = add.i64 v19, v9
  store v20, v2 align 3
  jmp b4
b4:
  v21 = load.i64 v2 align 3
  v22, v23 = mulo.u.i64 v21, v21
  v24 = zext.i64 v23
  v25 = add.i64 v22, v24
  store v25, v2+8 align 3
  ret
)";
    let drv = M"(#include <stdint.h>
void acc(const uint64_t *, int64_t, uint64_t *);
int main(void) {
  static uint64_t s[9];
  uint64_t a = 0, b = 0, c = 0, d = 0;
  for (int k = 0; k < 9; k++) {
    s[k] = (uint64_t)k * 0x9E3779B97F4A7C15u + 3;
    a += s[k]; b ^= s[k]; c -= s[k]; d |= s[k];
  }
  uint64_t r[2] = {5, 7};
  acc(s, 9, r);
  uint64_t w = a + b + c + d;
  uint64_t q;
  int o = __builtin_mul_overflow(w, w, &q);
  return r[0] != w || r[1] != q + (uint64_t)o;
}
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    assert(!rsp_moves(&obj), "a spill");
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// arm64: the side of a `cbnz` taken when the register is 0, which that branch alone enters, starts with it 0
// (`zin`): its `return 0` moves nothing (no `mov w0, #0`, 52800000). A parameter whose range holds no
// instruction that writes an argument register keeps the register it arrives in (`quiet_param`): `@half`'s
// `n` stays in x0 across its blocks (no `mov xN, x0`). x86-64 reads a float constant operand from its data
// (`mulsd xmm0, [rip + d]`: F2 0F 59 05). They give the C results.
@test
fn zero_sides_argument_homes_and_constant_operands() {
    let lir = M"(lir ptr 8
sym @deref fn global
sym @half fn global
sym @scale fn global
fn @deref
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = iconst.ptr 0
  v2 = icmp.ne v0, v1
  br v2, b1, b2
b1:
  v3 = load.i32 v0 align 2
  ret v3
b2:
  v4 = iconst.i32 0
  ret v4
fn @half
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 1
  v3 = icmp.eq v0, v1
  br v3, b2, b1
b1:
  v4 = sub.i32 v0, v2
  v5 = call.i32 @half(v4) : (i32) -> i32
  v6 = add.i32 v5, v2
  ret v6
b2:
  ret v2
fn @scale
  sig (f64) -> f64
b0(v0: f64):
  v1 = fconst.f64 0x4004000000000000
  v2 = fmul.f64 v0, v1
  ret v2
)";
    let drv = "#include <stdint.h>\nint32_t deref(const int32_t *);\nint32_t half(int32_t);\ndouble scale(double);\nint main(void) {\n  int32_t x = 7;\n  if (deref(&x) != 7 || deref(0) != 0) return 1;\n  if (half(0) != 1 || half(9) != 10) return 2;\n  if (scale(2.0) != 5.0) return 3;\n  return 0;\n}\n";
    let mut a64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a64), "the object");
    assert_eq(elf_text_count(&a64, 0xFFFFFFFF, 0x52800000), 0);
    assert_eq(elf_text_count(&a64, 0xFFFFFFE0, 0xAA0003E0), 0);
    let mut x64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut x64), "the object");
    let mulk: [u8; 4] = [0xF2, 0x0F, 0x59, 0x05];
    assert(holds(&x64, mulk[0..4]), "a constant operand");
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// x86-64: a loop's chain of sums from its accumulator to the value the back edge passes it stays in the
// accumulator's register (`x64gen::step_chain`): every `addss` (F3, maybe a REX, 0F 58) writes one register,
// and at most one register `movaps` (0F 28, the result into xmm0) is left. It gives the C sum.
@test
fn a_loops_chain_of_sums_stays_in_its_accumulators_register() {
    let lir = M"(lir ptr 8
sym @sum2 fn global
fn @sum2
  sig (ptr, i64) -> f32
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = fconst.f32 0x0
  v4 = iconst.i64 2
  jmp b1(v2, v3)
b1(v5: i64, v6: f32):
  v7 = ptradd v0, v5 * 4
  v8 = load.f32 v7 align 2
  v9 = load.f32 v7+4 align 2
  v10 = fadd.f32 v6, v8
  v11 = fadd.f32 v10, v9
  v12 = add.i64 v5, v4
  v13 = icmp.ult v12, v1
  br v13, b1(v12, v11), b2
b2:
  ret v11
)";
    let drv = "float sum2(const float *, long);\nint main(void) {\n  float a[6] = {1, 2, 3, 4, 5, 6};\n  return sum2(a, 6) != 21.0f;\n}\n";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    let mut dst = Vector::<u32>::new();
    let mut copies = 0u32;
    for at in 0..obj.len() - 4 {
        let rex = (obj[at + 1] & 0xF0) == 0x40;
        let k = at + 1 + rex as usize;
        if obj[at] == 0xF3 && obj[k] == 0x0F && obj[k + 1] == 0x58 {
            let r = if rex {
                (obj[at + 1] >> 2 & 1) as u32
            } else {
                0
            };
            dst.push(r << 3 | (obj[k + 2] >> 3 & 7) as u32);
        }
        copies += (obj[at] == 0x0F && obj[at + 1] == 0x28 && obj[at + 2] >= 0xC0) as u32;
    }
    assert(dst.len() == 2 && dst[0] == dst[1] && copies <= 1, "the chain");
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// x86-64 with AVX-512 keeps a loop's values in xmm16..xmm31 too (EVEX forms): 22 accumulators (10 `v4f32`
// sums, 6 `v4i32` sums and xors of loads shifted by an immediate, 4 `f64` sums, 2 `v2f64` differences) stay
// in registers, no frame (no `sub rsp`: 48 83 EC or 48 81 EC), where SSE2's 16 registers spill. It gives the
// C results.
@test
fn a_loops_many_accumulators_take_the_upper_vector_registers() {
    let mut t = String::from(
        "lir ptr 8\nsym @acc fn global\nfn @acc\n  sig (ptr, i64, ptr) -> void\nb0(v0: ptr, v1: i64, v2: ptr):\n  v3 = iconst.i64 0\n  v4 = iconst.i64 1\n  v5 = iconst.i32 3\n  v6 = splat.v4i32 v5\n  v7 = fconst.f32 0x0\n  v8 = splat.v4f32 v7\n  v9 = iconst.i32 0\n  v10 = splat.v4i32 v9\n  v11 = fconst.f64 0x0\n  v12 = splat.v2f64 v11\n  jmp b1(v3, v0",
    );
    let ty: [str; 4] = ["v4f32", "v4i32", "f64", "v2f64"];
    let zero: [u32; 4] = [8, 10, 11, 12];
    // Accumulator `k`'s kind (an index of `ty`) and offset in a 320-byte record.
    let kind = |k: u32| if k < 10 {
        0u32
    } else if k < 16 {
        1u32
    } else if k < 20 {
        2u32
    } else {
        3u32
    };
    let off = |k: u32| if k < 16 {
        16 * k
    } else if k < 20 {
        256 + 8 * (k - 16)
    } else {
        288 + 16 * (k - 20)
    };
    for k in 0..22u32 {
        t.format_into(", v{}", unsafe zero[kind(k) as usize]);
    }
    t.push_str(")\nb1(v13: i64, v14: ptr");
    for k in 0..22u32 {
        t.format_into(", v{}: {}", 15 + k, unsafe ty[kind(k) as usize]);
    }
    t.push_str("):\n  v37 = icmp.ult v13, v1\n  br v37, b2, b3\nb2:\n");
    let mut n: u32 = 38;
    let mut next = Vector::<u32>::new();
    for k in 0..22u32 {
        let tk = unsafe ty[kind(k) as usize];
        t.format_into("  v{} = load.{} v14+{} align 2\n", n, tk, off(k));
        let x = n;
        n += 1;
        if kind(k) == 1 && (k - 10) % 2 == 1 {
            t.format_into("  v{} = shl.v4i32 v{}, v6\n  v{} = xor.v4i32 v{}, v{}\n", n, x, n + 1, 15 + k, n);
            n += 2;
        } else {
            let op = if kind(k) == 1 {
                "add"
            } else if kind(k) == 3 {
                "fsub"
            } else {
                "fadd"
            };
            t.format_into("  v{} = {}.{} v{}, v{}\n", n, op, tk, 15 + k, x);
            n += 1;
        }
        next.push(n - 1);
    }
    t.format_into("  v{} = add.i64 v13, v4\n  v{} = ptradd v14+320\n  jmp b1(v{}, v{}", n, n + 1, n, n + 1);
    for k in 0..22usize {
        t.format_into(", v{}", next[k]);
    }
    t.push_str(")\nb3:\n");
    for k in 0..22u32 {
        t.format_into("  store v{}, v2+{} align 2\n", 15 + k, off(k));
    }
    t.push_str("  ret\n");
    let drv = M"(#include <stdint.h>
#include <string.h>
typedef struct { float f[40]; uint32_t u[24]; double d[8]; } B;
void acc(const B *, int64_t, B *);
static void fill(B *b, int it) {
  for (int j = 0; j < 40; j++) b->f[j] = (float)((it * 7 + j) % 13) - 6.0f;
  for (int j = 0; j < 24; j++) b->u[j] = (uint32_t)it * 2654435761u + (uint32_t)j * 40503u;
  for (int j = 0; j < 8; j++) b->d[j] = (double)((it * 5 + j) % 11) * 0.5;
}
int main(void) {
  static B in[5];
  B out, ref;
  for (int it = 0; it < 5; it++) fill(&in[it], it);
  fill(&out, 9);
  memset(&ref, 0, sizeof ref);
  for (int it = 0; it < 5; it++) {
    for (int j = 0; j < 40; j++) ref.f[j] += in[it].f[j];
    for (int j = 0; j < 24; j++) ref.u[j] = j / 4 % 2 == 0 ? ref.u[j] + in[it].u[j] : ref.u[j] ^ in[it].u[j] << 3;
    for (int j = 0; j < 4; j++) ref.d[j] += in[it].d[j];
    for (int j = 4; j < 8; j++) ref.d[j] -= in[it].d[j];
  }
  acc(in, 5, &out);
  return memcmp(&out, &ref, sizeof out) != 0;
}
)";
    let mut obj = Vector::<u8>::new();
    let (linux, x64) = (tgt::axis_index("linux", false), tgt::axis_index("x86_64", true));
    let s8: [u8; 3] = [0x48, 0x83, 0xEC];
    let s32: [u8; 3] = [0x48, 0x81, 0xEC];
    assert(object_of(&t, linux, x64, 0, &mut obj), "the SSE2 object");
    assert(holds(&obj, s8[0..3]) || holds(&obj, s32[0..3]), "SSE2 spills");
    assert(object_of(&t, linux, x64, Z512, &mut obj), "the AVX-512 object");
    assert(!holds(&obj, s8[0..3]) && !holds(&obj, s32[0..3]), "no frame with AVX-512");
    assert(object_of(&t, tgt::axis_index("windows", false), x64, Z512, &mut obj), "the Microsoft x64 AVX-512 object");
    if !cli::has_cc() {
        return;
    }
    assert_eq(run_native(&t, drv), 0);
    assert_eq(run_wide(&t, drv), 0);
    assert_eq(run_zmm(&t, drv), 0);
}

// A loop's entry values made for the entry edge alone take their header parameters' registers
// (`Live::assign`): 20 `v4f32` sums loaded before the loop, more than the temporaries, spill none
// with AVX-512 (no `sub rsp`: 48 83 EC or 48 81 EC). It gives the C sums.
@test
fn a_loops_loaded_entry_values_take_its_registers() {
    let mut t = String::from(
        "lir ptr 8\nsym @sums fn global\nfn @sums\n  sig (ptr, i64, ptr) -> void\nb0(v0: ptr, v1: i64, v2: ptr):\n  v3 = iconst.i64 0\n  v4 = iconst.i64 1\n",
    );
    for k in 0..20u32 {
        t.format_into("  v{} = load.v4f32 v2+{} align 2\n", 5 + k, 16 * k);
    }
    t.push_str("  jmp b1(v3, v0");
    for k in 0..20u32 {
        t.format_into(", v{}", 5 + k);
    }
    t.push_str(")\nb1(v25: i64, v26: ptr");
    for k in 0..20u32 {
        t.format_into(", v{}: v4f32", 27 + k);
    }
    t.push_str("):\n  v47 = icmp.ult v25, v1\n  br v47, b2, b3\nb2:\n");
    for k in 0..20u32 {
        t.format_into(
            "  v{} = load.v4f32 v26+{} align 2\n  v{} = fadd.v4f32 v{}, v{}\n",
            48 + 2 * k,
            16 * k,
            49 + 2 * k,
            27 + k,
            48 + 2 * k,
        );
    }
    t.push_str("  v88 = add.i64 v25, v4\n  v89 = ptradd v26+320\n  jmp b1(v88, v89");
    for k in 0..20u32 {
        t.format_into(", v{}", 49 + 2 * k);
    }
    t.push_str(")\nb3:\n");
    for k in 0..20u32 {
        t.format_into("  store v{}, v2+{} align 2\n", 27 + k, 16 * k);
    }
    t.push_str("  ret\n");
    let mut obj = Vector::<u8>::new();
    let s8: [u8; 3] = [0x48, 0x83, 0xEC];
    let s32: [u8; 3] = [0x48, 0x81, 0xEC];
    assert(
        object_of(&t, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), Z512, &mut obj),
        "the AVX-512 object",
    );
    assert(!holds(&obj, s8[0..3]) && !holds(&obj, s32[0..3]), "no frame with AVX-512");
    let drv = M"(#include <stdint.h>
void sums(const float *, int64_t, float *);
int main(void) {
  static float in[3][80];
  float out[80], ref[80];
  for (int i = 0; i < 3; i++) for (int j = 0; j < 80; j++) in[i][j] = (float)((i * 7 + j) % 13) - 6.0f;
  for (int j = 0; j < 80; j++) out[j] = ref[j] = (float)(j % 5);
  for (int i = 0; i < 3; i++) for (int j = 0; j < 80; j++) ref[j] += in[i][j];
  sums(&in[0][0], 3, out);
  for (int j = 0; j < 80; j++) if (out[j] != ref[j]) return 1;
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(&t, drv), 0);
        assert_eq(run_zmm(&t, drv), 0);
    }
}

// A second loop's parameters share the registers of the values its one entry passes, also when those
// continue the first loop's parameters (`Live::assign`): a 128-bit sum of
// products over an unrolled loop and its remainder loop keeps every value in a register on x86-64 without
// a frame pointer, no frame below the saved registers (no `sub rsp`: 48 83 EC or 48 81 EC). It gives the C
// sum.
@test
fn a_remainder_loop_takes_its_entrys_registers() {
    let lir = M"(lir ptr 8
sym @mac fn global
fn @mac
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  layout l1 size 16 align 3 [0 i64, 8 i64]
  sig (l0, i64) -> l1
b0(v0: ptr, v1: i64, v2: ptr):
  v3 = load.i64 v0+8 align 3
  v4 = load.ptr v0 align 3
  v5 = iconst.i64 4
  v6 = iconst.i64 0
  v7 = iconst.i64 1
  v8 = iconst.i64 -4
  v9 = and.i64 v3, v8
  v10 = icmp.ne v9, v6
  br v10, b3(v6, v6, v6), b1(v6, v6, v6)
b1(v11: i64, v12: i64, v13: i64):
  v14 = icmp.ult v11, v3
  br v14, b2(v11, v12, v13), b4(v12, v13)
b2(v15: i64, v16: i64, v17: i64):
  v18 = ptradd v4, v15 * 8
  v19 = load.i64 v18 align 3
  v20 = mul.i64 v19, v1
  v21 = mulhu.i64 v19, v1
  v22, v23 = addo.u.i64 v16, v20
  v24, v25 = addo.u.i64 v17, v21
  v26 = zext.i64 v23
  v27, v28 = addo.u.i64 v24, v26
  v29 = add.i64 v15, v7
  v30 = icmp.ult v29, v3
  br v30, b2(v29, v22, v27), b4(v22, v27)
b3(v31: i64, v32: i64, v33: i64):
  v34 = ptradd v4, v31 * 8
  v35 = load.i64 v34 align 3
  v36 = mul.i64 v35, v1
  v37 = mulhu.i64 v35, v1
  v38, v39 = addo.u.i64 v32, v36
  v40, v41 = addo.u.i64 v33, v37
  v42 = zext.i64 v39
  v43, v44 = addo.u.i64 v40, v42
  v45 = load.i64 v34+8 align 3
  v46 = mul.i64 v45, v1
  v47 = mulhu.i64 v45, v1
  v48, v49 = addo.u.i64 v38, v46
  v50, v51 = addo.u.i64 v43, v47
  v52 = zext.i64 v49
  v53, v54 = addo.u.i64 v50, v52
  v55 = load.i64 v34+16 align 3
  v56 = mul.i64 v55, v1
  v57 = mulhu.i64 v55, v1
  v58, v59 = addo.u.i64 v48, v56
  v60, v61 = addo.u.i64 v53, v57
  v62 = zext.i64 v59
  v63, v64 = addo.u.i64 v60, v62
  v65 = load.i64 v34+24 align 3
  v66 = mul.i64 v65, v1
  v67 = mulhu.i64 v65, v1
  v68, v69 = addo.u.i64 v58, v66
  v70, v71 = addo.u.i64 v63, v67
  v72 = zext.i64 v69
  v73, v74 = addo.u.i64 v70, v72
  v75 = add.i64 v31, v5
  v76 = icmp.ne v75, v9
  br v76, b3(v75, v68, v73), b1(v75, v68, v73)
b4(v77: i64, v78: i64):
  store v77, v2 align 3
  store v78, v2+8 align 3
  ret
)";
    let drv = "#include <stdint.h>\ntypedef struct { const uint64_t *p; int64_t n; } S;\ntypedef struct { uint64_t lo, hi; } R;\nR mac(S, uint64_t);\nint main(void) {\n  uint64_t s[7] = {~0ull, 2, ~0ull, 4, 5, ~0ull, 7};\n  unsigned __int128 t = 0;\n  for (int i = 0; i < 7; i++) t += (unsigned __int128)s[i] * 0x123456789abcdefull;\n  R r = mac((S){s, 7}, 0x123456789abcdefull);\n  return !(r.lo == (uint64_t)t && r.hi == (uint64_t)(t >> 64));\n}\n";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), OMIT_FP, &mut obj),
        "the object",
    );
    let s8: [u8; 3] = [0x48, 0x83, 0xEC];
    let s32: [u8; 3] = [0x48, 0x81, 0xEC];
    assert(!holds(&obj, s8[0..3]) && !holds(&obj, s32[0..3]), "no frame below the saved registers");
    // The remainder loop's high sum (`adc`) is written over its accumulator, which ends there
    // (`lv::Live.two`): 16 register copies in all, 19 with a register of its own.
    assert(x64_copies(&obj) <= 16, "the sums are made in place");
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// arm64: a value made in the register of an operand that dies at it (`take_dying`), before a conversion
// that keeps its bits and whose result the plan holds in that same register (`next_reg` binds the result
// there): the result keeps the register. The 0 or 1 of two comparisons of a byte, zero-extended into a
// join's parameter, is made over the byte. It gives the C results.
@test
fn a_dying_operands_register_stays_the_next_conversions() {
    let lir = M"(lir ptr 8
sym @kind fn global
fn @kind
  sig (ptr, i32) -> i32
b0(v0: ptr, v1: i32):
  v2 = iconst.i8 64
  v3 = iconst.i8 0
  v4 = iconst.i8 6
  v5 = iconst.i8 7
  v6 = iconst.i32 1
  v7 = load.i8 v0+15 align 0
  v8 = and.i8 v7, v2
  v9 = icmp.eq v8, v3
  br v9, b2, b1
b1:
  v10 = zext.i32 v7
  v11 = or.i32 v1, v6
  v12 = udiv.i32 v10, v11
  jmp b3(v12)
b2:
  v13 = icmp.eq v7, v4
  v14 = icmp.eq v7, v5
  v15 = or.i8 v13, v14
  v16 = zext.i32 v15
  jmp b3(v16)
b3(v17: i32):
  v18 = add.i32 v17, v1
  ret v18
)";
    let drv = "#include <stdint.h>\nint32_t kind(uint8_t *, int32_t);\nint main(void) {\n  uint8_t p[16] = {0};\n  p[15] = 6;\n  if (kind(p, 10) != 11) return 1;\n  p[15] = 7;\n  if (kind(p, 10) != 11) return 2;\n  p[15] = 5;\n  if (kind(p, 10) != 10) return 3;\n  p[15] = 200;\n  if (kind(p, 10) != 28) return 4;\n  return 0;\n}\n";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj), "the object");
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// Late edges alike (one target, the same arguments) share one stub of moves: `@find`'s two edges into
// the scalar search from 0 (`b1(v3)`, from the entry and the first vector block) take one stub that
// zeroes the counter: one stub of `xor r32, r32` then a jump on x86-64 (the vector loop, which follows its
// entry, starts in line), one of `mov x, #0` then `b` on arm64. It finds the C index.
@test
fn alike_late_edges_share_one_stub() {
    let lir = M"(lir ptr 8
sym @find fn global
fn @find
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0, i8) -> i64
b0(v0: ptr, v1: i8):
  v2 = load.ptr v0 align 3
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = load.i64 v0+8 align 3
  v6 = iconst.i64 -32
  v7 = and.i64 v5, v6
  v8 = icmp.ne v7, v3
  br v8, b4, b1(v3)
b1(v9: i64): novec
  v10 = icmp.ult v9, v5
  br v10, b3(v9), b2
b2:
  ret v5
b3(v11: i64):
  v12 = ptradd v2, v11 * 1 inbounds nonnull
  v13 = load.i8 v12 align 0
  v14 = icmp.eq v13, v1
  v15 = add.i64 v11, v4
  br v14, b6, b7
b4:
  v16 = splat.v16i8 v1
  v17 = iconst.i8 0
  v18 = iconst.i64 32
  v19 = load.v16i8 v2 align 0
  v20 = vcmp.eq.v16i8 v19, v16
  v21 = load.v16i8 v2+16 align 0
  v22 = vcmp.eq.v16i8 v21, v16
  v23 = or.v16i8 v20, v22
  v24 = vop.reduce_or.i8 (v23)
  v25 = icmp.eq v24, v17
  br v25, b5(v3), b1(v3)
b5(v26: i64):
  v27 = add.i64 v26, v18
  v28 = icmp.ult v27, v7
  br v28, b8, b9
b6:
  ret v11
b7: novec
  v29 = icmp.ult v15, v5
  br v29, b3(v15), b2
b8: novec
  v30 = ptradd v2, v26 * 1
  v31 = load.v16i8 v30+32 align 0
  v32 = vcmp.eq.v16i8 v31, v16
  v33 = load.v16i8 v30+48 align 0
  v34 = vcmp.eq.v16i8 v33, v16
  v35 = or.v16i8 v32, v34
  v36 = vop.reduce_or.i8 (v35)
  v37 = icmp.eq v36, v17
  br v37, b5(v27), b1(v27)
b9:
  jmp b1(v7)
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), OMIT_FP, &mut obj),
        "the System V object",
    );
    // xor r32, r32 (REX.RB for r8 to r15) then jmp.
    let mut zx: u32 = 0;
    let mut x: usize = 0;
    while x + 4 <= obj.len() {
        let r = obj[x] == 0x45;
        let o = if r {
            x + 1
        } else {
            x
        };
        let m = obj[o + 1];
        if (obj[o] == 0x31 || obj[o] == 0x33) && m >= 0xC0 && (m >> 3 & 7) == (m & 7) && (obj[o + 2] == 0xEB || obj[o + 2] == 0xE9) {
            zx += 1;
        }
        x += 1;
    }
    assert(zx <= 1, "at most one shared zero-stub");
    let mut ao = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut ao),
        "the arm64 object",
    );
    // MOVZ x, #0 (D2800000 under the register field) then B.
    let mut za: u32 = 0;
    let mut y: usize = 0;
    while y + 8 <= ao.len() {
        let w = ao[y] as u32 | ao[y + 1] as u32 << 8 | ao[y + 2] as u32 << 16 | ao[y + 3] as u32 << 24;
        let n = ao[y + 4] as u32 | ao[y + 5] as u32 << 8 | ao[y + 6] as u32 << 16 | ao[y + 7] as u32 << 24;
        if (w & 0xFFFFFFE0) == 0xD2800000 && (n & 0xFC000000) == 0x14000000 {
            za += 1;
        }
        y += 4;
    }
    assert(za <= 1, "at most one shared zero-stub");
    let drv = M"(#include <stdint.h>
#include <string.h>
typedef struct { const uint8_t *p; int64_t n; } S;
int64_t find(S, uint8_t);
int main(void) {
  static uint8_t a[100];
  for (int i = 0; i < 100; i++) a[i] = (uint8_t)(i * 7 + 3);
  for (int64_t n = 0; n <= 100; n += 11)
    for (int c = 0; c < 256; c += 5) {
      int64_t w = n;
      for (int64_t k = 0; k < n; k++) if (a[k] == c) { w = k; break; }
      S s = {a, n};
      if (find(s, (uint8_t)c) != w) return 1;
    }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// The instructions that hold the most registers on x86-64 besides the homes, each with values that live
// past it in rax and rdx and a result a call later reads: an unsigned 64-bit division, checked product and
// high product, a narrow division and checked sum (their operands extended). They compile for x86-64 on
// every host (`end_inst` asserts each one's count against `need`) and run on the host.
@test
fn register_hungry_instructions_compile_and_run() {
    let lir = "lir ptr 8\nsym @id fn global\nsym @dv fn global\nsym @mo fn global\nsym @mh fn global\nsym @nr fn global\nfn @dv\n  sig (i64, i64, ptr) -> i64\nb0(v0: i64, v1: i64, v2: ptr):\n  v3 = load.i64 v2 align 3\n  v4 = udiv.i64 v0, v1\n  v5 = load.i64 v2+8 align 3\n  v6 = add.i64 v3, v5\n  v7 = call.i64 @id(v6) : (i64) -> i64\n  v8 = add.i64 v7, v4\n  ret v8\nfn @mo\n  sig (i64, i64, ptr) -> i64\nb0(v0: i64, v1: i64, v2: ptr):\n  v3 = load.i64 v2 align 3\n  v4, v5 = mulo.u.i64 v0, v1\n  v6 = zext.i64 v5\n  v7 = load.i64 v2+8 align 3\n  v8 = add.i64 v3, v7\n  v9 = call.i64 @id(v8) : (i64) -> i64\n  v10 = add.i64 v9, v4\n  v11 = add.i64 v10, v6\n  ret v11\nfn @mh\n  sig (i64, i64, ptr) -> i64\nb0(v0: i64, v1: i64, v2: ptr):\n  v3 = load.i64 v2 align 3\n  v4 = mulhu.i64 v0, v1\n  v5 = load.i64 v2+8 align 3\n  v6 = add.i64 v3, v5\n  v7 = call.i64 @id(v6) : (i64) -> i64\n  v8 = add.i64 v7, v4\n  ret v8\nfn @nr\n  sig (i64, i64, ptr) -> i64\nb0(v0: i64, v1: i64, v2: ptr):\n  v3 = load.i64 v2 align 3\n  v4 = trunc.i8 v0\n  v5 = trunc.i8 v1\n  v6 = sdiv.i8 v4, v5\n  v7, v8 = addo.s.i8 v4, v5\n  v9 = sext.i64 v6\n  v10 = sext.i64 v7\n  v11 = zext.i64 v8\n  v12 = load.i64 v2+8 align 3\n  v13 = add.i64 v3, v12\n  v14 = call.i64 @id(v13) : (i64) -> i64\n  v15 = add.i64 v14, v9\n  v16 = add.i64 v15, v10\n  v17 = add.i64 v16, v11\n  ret v17\n";
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("linux", false), x64, 0, &mut obj), "the System V object");
    assert(object_of(lir, tgt::axis_index("windows", false), x64, 0, &mut obj), "the Microsoft x64 object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nint64_t id(int64_t x) { return x; }\nuint64_t dv(uint64_t, uint64_t, const int64_t *);\nuint64_t mo(uint64_t, uint64_t, const int64_t *);\nuint64_t mh(uint64_t, uint64_t, const int64_t *);\nint64_t nr(int64_t, int64_t, const int64_t *);\nstatic int64_t n(int8_t a, int8_t b) { int8_t s = (int8_t)(uint8_t)((uint8_t)a + (uint8_t)b); return 3 + a / b + s + (a + b != s); }\nint main(void) {\n  const int64_t m[2] = {1, 2};\n  unsigned __int128 p = (unsigned __int128)UINT64_MAX * 3;\n  if (dv(1000, 7, m) != 3 + 1000 / 7 || mh(UINT64_MAX, 3, m) != 3 + (uint64_t)(p >> 64)) return 1;\n  if (mo(UINT64_MAX, 3, m) != 3 + (uint64_t)p + 1 || mo(6, 7, m) != 3 + 42) return 2;\n  if (nr(100, 7, m) != n(100, 7) || nr(100, 60, m) != n(100, 60) || nr(-100, -60, m) != n(-100, -60)) return 3;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// A leaf with more long-lived values than x0..x15 hold beside its instructions' registers: the first
// instruction while the parameters arrive in x0..x7, a select of a folded comparison with constant
// operands, values that live past both into a join. Its homes leave each instruction what `a64gen`'s
// `need` counts, which `end_inst` asserts. It compiles for arm64 on every host and runs on the host.
@test
fn a_leafs_homes_leave_each_instruction_its_registers() {
    let lir = "lir ptr 8\nsym @hungry fn global\nfn @hungry\n  sig (ptr, i64, i64, i64, i64, i64, i64, i64) -> i64\nb0(v0: ptr, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64, v6: i64, v7: i64):\n  v8 = load.i32 v0+64 align 2\n  v9 = iconst.i32 0\n  v10 = iconst.ptr 0\n  v11 = icmp.ne v8, v9\n  v12 = select.ptr v11, v10, v0\n  v13 = load.i64 v0 align 3\n  v14 = load.i64 v0+8 align 3\n  v15 = load.i64 v0+16 align 3\n  br v11, b1, b2\nb1:\n  v16 = add.i64 v1, v2\n  jmp b3(v16)\nb2:\n  v17 = load.i64 v12+24 align 3\n  jmp b3(v17)\nb3(v18: i64):\n  v19 = add.i64 v18, v3\n  v20 = add.i64 v19, v4\n  v21 = add.i64 v20, v5\n  v22 = add.i64 v21, v6\n  v23 = add.i64 v22, v7\n  v24 = add.i64 v23, v13\n  v25 = add.i64 v24, v14\n  v26 = add.i64 v25, v15\n  v27 = add.i64 v26, v1\n  v28 = add.i64 v27, v2\n  ret v28\n";
    let mut obj = Vector::<u8>::new();
    let a64 = tgt::axis_index("aarch64", true);
    assert(object_of(lir, tgt::axis_index("macos", false), a64, 0, &mut obj), "the macOS object");
    assert(object_of(lir, tgt::axis_index("linux", false), a64, 0, &mut obj), "the Linux object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nint64_t hungry(const int64_t *, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t);\nint main(void) {\n  int64_t m[9] = {10, 20, 30, 40, 0, 0, 0, 0, 0};\n  if (hungry(m, 1, 2, 3, 4, 5, 6, 7) != 40 + 3 + 4 + 5 + 6 + 7 + 60 + 1 + 2) return 1;\n  m[8] = 1;\n  if (hungry(m, 1, 2, 3, 4, 5, 6, 7) != 3 + 3 + 4 + 5 + 6 + 7 + 60 + 1 + 2) return 2;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// More values live through a loop than the register homes hold, and a call on one path of each iteration:
// the values without a home take registers over the loop's blocks that do not call (`Live::spans`),
// loaded on the edge out of the call's block, and each keeps its stack home. The loop's sum follows the
// C driver's; the function compiles for every native target.
@test
fn values_past_the_homes_hold_registers_between_calls() {
    let n: u32 = 24;
    let mut lir = String::from(
        "lir ptr 8\nsym @bump fn global\nsym @segs fn global\nfn @segs\n  sig (ptr, i64) -> i64\nb0(v0: ptr, v1: i64):\n",
    );
    for k in 0..n {
        lir.push_str(format("  v{} = load.i64 v0+{} align 3\n", 2 + k, 8 * k).as_str());
    }
    let z = 2 + n;
    lir.push_str(
        format(
            "  v{} = iconst.i64 0\n  v{} = iconst.i64 1\n  v{} = iconst.i64 7\n  jmp b1(v{}, v{})\n",
            z,
            z + 1,
            z + 2,
            z,
            z,
        ).as_str(),
    );
    let i = z + 3;
    let acc = z + 4;
    lir.push_str(
        format("b1(v{}: i64, v{}: i64):\n  v{} = icmp.ult v{}, v1\n  br v{}, b2, b5\n", i, acc, z + 5, i, z + 5).as_str(),
    );
    lir.push_str(
        format(
            "b2:\n  v{} = and.i64 v{}, v{}\n  v{} = icmp.eq v{}, v{}\n  br v{}, b3, b4(v{})\n",
            z + 6,
            i,
            z + 2,
            z + 7,
            z + 6,
            z,
            z + 7,
            acc,
        ).as_str(),
    );
    lir.push_str(format("b3:\n  v{} = call.i64 @bump(v{}) : (i64) -> i64\n  jmp b4(v{})\n", z + 8, acc, z + 8).as_str());
    let mut cur = z + 9;
    lir.push_str(format("b4(v{}: i64):\n", cur).as_str());
    for k in 0..n {
        lir.push_str(format("  v{} = add.i64 v{}, v{}\n", cur + 1, cur, 2 + k).as_str());
        cur += 1;
    }
    lir.push_str(
        format("  v{} = add.i64 v{}, v{}\n  jmp b1(v{}, v{})\nb5:\n", cur + 1, i, z + 1, cur + 1, cur).as_str(),
    );
    cur += 1;
    let mut last = acc;
    for k in 0..n {
        lir.push_str(format("  v{} = add.i64 v{}, v{}\n", cur + 1, last, 2 + k).as_str());
        cur += 1;
        last = cur;
    }
    lir.push_str(format("  ret v{}\n", last).as_str());
    let mut obj = Vector::<u8>::new();
    let a64 = tgt::axis_index("aarch64", true);
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(&lir, tgt::axis_index("macos", false), a64, 0, &mut obj), "the macOS arm64 object");
    assert(object_of(&lir, tgt::axis_index("linux", false), x64, 0, &mut obj), "the Linux x86-64 object");
    assert(object_of(&lir, tgt::axis_index("windows", false), x64, 0, &mut obj), "the Windows object");
    assert(object_of(&lir, tgt::axis_index("linux", false), a64, 0, &mut obj), "the Linux arm64 object");
    // arm64: the 24 values live across the call; 10 hold x19..x28, and the others hold x9..x15 and the
    // argument registers in the blocks that do not call, so the sums read few of them from the stack
    // (`ldr x, [sp, #n]`: F94003E0 under the offset and the register).
    let mut loads: u32 = 0;
    let mut at: usize = 0;
    while at + 4 <= obj.len() {
        let w = obj[at] as u32 | obj[at + 1] as u32 << 8 | obj[at + 2] as u32 << 16 | obj[at + 3] as u32 << 24;
        loads += ((w & 0xFFC003E0) == 0xF94003E0) as u32;
        at += 4;
    }
    assert(loads <= 26, format("{} stack loads", loads).as_str());
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nuint64_t segs(const uint64_t *, uint64_t);\nuint64_t bump(uint64_t x) { return x * 3 + 1; }\nint main(void) {\n  uint64_t a[24], s = 0, acc = 0;\n  for (int k = 0; k < 24; k++) { a[k] = (uint64_t)k * 1000003 + 1; s += a[k]; }\n  for (uint64_t i = 0; i < 37; i++) { if ((i & 7) == 0) acc = bump(acc); acc += s; }\n  if (segs(a, 37) != acc + s) return 1;\n  if (segs(a, 0) != s) return 2;\n  return 0;\n}\n";
    assert_eq(run_native(&lir, drv), 0);
}

// A loop whose latch ends in a branch and passes its own parameter back to the header's (a value an arm of
// the body may change): the latch's parameter shares the header parameter's register (`Live::assign`),
// so neither the edge into the latch that passes the value on nor the edge back moves it. The one register
// move left on arm64 is the result's into x0.
@test
fn a_branch_latch_shares_the_header_parameters_register() {
    let lir = "lir ptr 8\nsym @drain fn global\nfn @drain\n  sig (ptr, i64, i64) -> i64\nb0(v0: ptr, v1: i64, v2: i64):\n  v3 = iconst.i64 0\n  v4 = iconst.i64 1\n  jmp b1(v3, v2)\nb1(v5: i64, v6: i64):\n  v7 = ptradd v0, v5 * 8\n  v8 = load.i64 v7 align 3\n  v9 = icmp.eq v8, v3\n  br v9, b3(v6), b2\nb2:\n  v10 = sub.i64 v6, v4\n  jmp b3(v10)\nb3(v11: i64):\n  v12 = add.i64 v5, v4\n  v13 = icmp.ult v12, v1\n  br v13, b1(v12, v11), b4(v11)\nb4(v14: i64):\n  ret v14\n";
    let mut obj = Vector::<u8>::new();
    let a64 = tgt::axis_index("aarch64", true);
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("linux", false), x64, 0, &mut obj), "the Linux x86-64 object");
    assert(object_of(lir, tgt::axis_index("windows", false), x64, 0, &mut obj), "the Windows object");
    assert(object_of(lir, tgt::axis_index("linux", false), a64, 0, &mut obj), "the Linux arm64 object");
    // `mov xd, xm`.
    assert(elf_text_count(&obj, 0xFFE0FFE0, 0xAA0003E0) <= 1, "the loop moves its value between registers");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nint64_t drain(const int64_t *, int64_t, int64_t);\nint main(void) {\n  int64_t a[6] = {1, 0, 2, 3, 0, 4};\n  if (drain(a, 6, 10) != 6) return 1;\n  if (drain(a, 1, 10) != 9) return 2;\n  if (drain(a + 1, 1, 10) != 10) return 3;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// A value whose one use is the next instruction, a zero extension with a register home (it lives past
// its block): the value is made in that home (`next_reg`), so the extension copies nothing from another
// register. On arm64 no `mov wd, wm` between two registers is left.
@test
fn a_conversions_operand_is_made_in_its_home() {
    let lir = "lir ptr 8\nsym @widen fn global\nfn @widen\n  sig (ptr, i64) -> i64\nb0(v0: ptr, v1: i64):\n  v2 = load.i32 v0 align 2\n  v3 = load.i32 v0+4 align 2\n  v4 = mul.i32 v2, v3\n  v5 = zext.i64 v4\n  v6 = icmp.ult v5, v1\n  br v6, b1, b2\nb1:\n  v7 = add.i64 v5, v1\n  jmp b3(v7)\nb2:\n  v8 = sub.i64 v5, v1\n  jmp b3(v8)\nb3(v9: i64):\n  v10 = add.i64 v9, v5\n  ret v10\n";
    let mut obj = Vector::<u8>::new();
    let a64 = tgt::axis_index("aarch64", true);
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("linux", false), x64, 0, &mut obj), "the Linux x86-64 object");
    assert(object_of(lir, tgt::axis_index("linux", false), a64, 0, &mut obj), "the Linux arm64 object");
    let (off, size) = elf_text(&obj);
    let mut copies: u32 = 0;
    for k in 0..size / 4 {
        let w = le_at(&obj, off + k * 4, 4) as u32;
        // `mov wd, wm` with two registers.
        copies += ((w & 0xFFE0FFE0) == 0x2A0003E0 && (w >> 16 & 31) != (w & 31)) as u32;
    }
    assert_eq(copies, 0);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nint64_t widen(const uint32_t *, int64_t);\nint main(void) {\n  uint32_t a[2] = {70000, 70000};\n  uint32_t b[2] = {3, 5};\n  /* 70000 * 70000 wraps to 605032704 in 32 bits. */\n  if (widen(a, 1) != 605032704 - 1 + 605032704) return 1;\n  if (widen(b, 100) != 15 + 100 + 15) return 2;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// A loop's count-down made in the header, read by nothing else and passed back from the latch, with a
// rare call it lives across: it is made in its header parameter's register (`Live::assign`), so the
// edge back moves nothing. On arm64 the count stays in x2, where it arrives: no move writes x2. The rare
// block runs when the count's low three bits are 0.
@test
fn a_step_in_the_header_takes_its_parameters_register() {
    let lir = "lir ptr 8\nsym @bump fn global\nsym @ticks fn global\nfn @ticks\n  sig (ptr, i64, i32) -> i64\nb0(v0: ptr, v1: i64, v2: i32):\n  v3 = iconst.i64 0\n  v4 = iconst.i32 1\n  v5 = iconst.i32 7\n  v6 = iconst.i32 0\n  v7 = iconst.i64 1\n  jmp b1(v3, v3, v2)\nb1(v8: i64, v9: i64, v10: i32):\n  v11 = sub.i32 v10, v4\n  v12 = and.i32 v11, v5\n  v13 = icmp.eq v12, v6\n  br v13, b2, b3\nb2: unlikely\n  v14 = call.i64 @bump(v9) : (i64) -> i64\n  jmp b3\nb3:\n  v15 = ptradd v0, v8 * 8\n  v16 = load.i64 v15 align 3\n  v17 = add.i64 v9, v16\n  v18 = add.i64 v8, v7\n  v19 = icmp.ult v18, v1\n  br v19, b1(v18, v17, v11), b4\nb4:\n  ret v17\n";
    let mut obj = Vector::<u8>::new();
    let a64 = tgt::axis_index("aarch64", true);
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("linux", false), x64, 0, &mut obj), "the Linux x86-64 object");
    assert(object_of(lir, tgt::axis_index("windows", false), x64, 0, &mut obj), "the Windows object");
    assert(object_of(lir, tgt::axis_index("linux", false), a64, 0, &mut obj), "the Linux arm64 object");
    let (off, size) = elf_text(&obj);
    let mut copies: u32 = 0;
    for k in 0..size / 4 {
        let w = le_at(&obj, off + k * 4, 4) as u32;
        // `mov xd, xm` into x2, the count's register.
        copies += ((w & 0xFFE0FFFF) == 0xAA0003E2) as u32;
    }
    assert_eq(copies, 0);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nint64_t ticks(const int64_t *, int64_t, int32_t);\nstatic int calls;\nint64_t bump(int64_t x) { calls++; return x; }\nint main(void) {\n  int64_t a[16], s = 0;\n  for (int k = 0; k < 16; k++) { a[k] = k * 1000003 + 1; s += a[k]; }\n  /* The count runs 19 down to 4: 16 and 8 call. */\n  if (ticks(a, 16, 20) != s || calls != 2) return 1;\n  if (ticks(a, 1, 9) != a[0] || calls != 3) return 2;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// A loop whose exit edge moves two values (the block after it has its homes from an edge that skips the
// loop) and whose edge back moves none: the exit's moves run on the exit's path, not before the branch on
// every iteration (`place::Core::colder`), and the conditional branch is the edge back's. On arm64 a
// conditional branch goes back, and no register move stands right before it.
@test
fn a_loop_exits_moves_stay_off_the_edge_back() {
    let lir = "lir ptr 8\nsym @last fn global\nfn @last\n  sig (ptr, i64) -> i64\nb0(v0: ptr, v1: i64):\n  v2 = iconst.i64 0\n  v3 = iconst.i64 1\n  v4 = icmp.eq v1, v2\n  br v4, b2(v1, v3), b1(v2, v2)\nb1(v5: i64, v6: i64):\n  v7 = ptradd v0, v5 * 8\n  v8 = load.i64 v7 align 3\n  v9 = add.i64 v6, v8\n  v10 = add.i64 v5, v3\n  v11 = icmp.ult v10, v1\n  br v11, b1(v10, v9), b2(v8, v9)\nb2(v12: i64, v13: i64):\n  v14 = mul.i64 v12, v13\n  ret v14\n";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the Linux x86-64 object",
    );
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the Linux arm64 object",
    );
    let (off, size) = elf_text(&obj);
    let mut back: u32 = 0;
    for k in 1..size / 4 {
        let w = le_at(&obj, off + k * 4, 4) as u32;
        // `b.cond` with a negative offset.
        if (w & 0xFF800010) == 0x54800000 {
            back += 1;
            let p = le_at(&obj, off + (k - 1) * 4, 4) as u32;
            assert((p & 0xFFE0FFE0) != 0xAA0003E0, "a move before the branch back");
        }
    }
    assert_eq(back, 1);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nint64_t last(const int64_t *, int64_t);\nint main(void) {\n  int64_t a[5] = {3, 1, 4, 1, 5};\n  if (last(a, 5) != 5 * 14 || last(a, 1) != 3 * 3 || last(a, 0) != 0) return 1;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// A vector join that a store writes to memory: the join's parameter takes an xmm register home on x86-64,
// and the store writes that register, as it does an xmm-held vector of any other home. A loop's vector
// sum that a reduction after the loop reads lane by lane in memory: it takes no register of the loop's
// parameter as its home, but a slot. They compile for x86-64 on every host and run on the host.
@test
fn a_stored_vector_join_runs() {
    let lir = M"(lir ptr 8
sym @pick fn global
sym @vsum fn global
fn @pick
  sig (i8, ptr) -> void
b0(v0: i8, v1: ptr):
  br v0, b1, b2
b1:
  v2 = load.v4f32 v1 align 2
  jmp b3(v2)
b2:
  v3 = load.v4f32 v1+16 align 2
  jmp b3(v3)
b3(v4: v4f32):
  store v4, v1+32 align 2
  ret
fn @vsum
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = wconst.v2i64 0x0, 0x0
  v3 = iconst.i64 0
  v4 = iconst.i64 2
  jmp b1(v3, v2)
b1(v5: i64, v6: v2i64):
  v7 = ptradd v0, v5 * 8
  v8 = load.v2i64 v7 align 3
  v9 = add.v2i64 v6, v8
  v10 = add.i64 v5, v4
  v11 = icmp.ult v10, v1
  br v11, b1(v10, v9), b2
b2:
  v12 = vop.reduce_add.i64 (v9)
  ret v12
)";
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("linux", false), x64, 0, &mut obj), "the System V object");
    obj.truncate(0);
    assert(object_of(lir, tgt::axis_index("windows", false), x64, 0, &mut obj), "the Microsoft x64 object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nvoid pick(signed char, float *);\nint64_t vsum(const int64_t *, int64_t);\nint main(void) {\n  float a[12] = {1, 2, 3, 4, 5, 6, 7, 8, 0, 0, 0, 0};\n  pick(1, a);\n  if (a[8] != 1 || a[11] != 4) return 1;\n  pick(0, a);\n  if (a[8] != 5 || a[11] != 8) return 2;\n  const int64_t q[6] = {1, 2, 3, 4, 5, -6};\n  if (vsum(q, 6) != 9 || vsum(q, 2) != 3) return 3;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// Loops that step pointers (`lir::loops::pointer_ivs`), each step the first read of its pointer after an
// access at offset 0: a pair of 8-byte loads, single 4-byte loads, a pair of stores, single stores,
// 16-byte vectors in pairs and alone, scalar floats loaded and stored, a step down, a step past a pair's immediate (an `add`), and a
// pointer read after its step (an `add`). arm64 steps them in the access (post-indexed `ldp`, `ldr`, `stp`, `str`).
@test
fn loops_that_step_pointers_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @pairs fn global
sym @words fn global
sym @scatter fn global
sym @store1 fn global
sym @vsum fn global
sym @back fn global
sym @far fn global
sym @reread fn global
sym @vone fn global
sym @fscale fn global
sym @ffill fn global
fn @pairs
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = ptradd v0, v1 * 16
  v4 = icmp.eq v1, v2
  br v4, b2(v2), b1(v2, v0)
b1(v5: i64, v6: ptr):
  v7 = load.i64 v6 align 3
  v8 = load.i64 v6+8 align 3
  v9 = mul.i64 v7, v8
  v10 = add.i64 v5, v9
  v11 = ptradd v6+16
  v12 = icmp.ne v11, v3
  br v12, b1(v10, v11), b2(v10)
b2(v13: i64):
  ret v13
fn @words
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = iconst.i32 0
  v3 = ptradd v0, v1 * 4
  v4 = iconst.i64 0
  v5 = icmp.eq v1, v4
  v6 = iconst.i32 31
  br v5, b2(v2), b1(v2, v0)
b1(v7: i32, v8: ptr):
  v9 = load.i32 v8 align 2
  v10 = mul.i32 v7, v6
  v11 = add.i32 v10, v9
  v12 = ptradd v8+4
  v13 = icmp.ne v12, v3
  br v13, b1(v11, v12), b2(v11)
b2(v14: i32):
  ret v14
fn @scatter
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = ptradd v0, v1 * 16
  v4 = icmp.eq v1, v2
  v5 = iconst.i64 1
  br v4, b2, b1(v2, v0)
b1(v6: i64, v7: ptr):
  v8 = sub.i64 v2, v6
  store v6, v7 align 3
  store v8, v7+8 align 3
  v9 = add.i64 v6, v5
  v10 = ptradd v7+16
  v11 = icmp.ne v10, v3
  br v11, b1(v9, v10), b2
b2:
  ret
fn @store1
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = ptradd v0, v1 * 4
  v4 = icmp.eq v1, v2
  v5 = iconst.i32 7
  v6 = iconst.i32 5
  br v4, b2, b1(v6, v0)
b1(v7: i32, v8: ptr):
  store v7, v8 align 2
  v9 = mul.i32 v7, v5
  v10 = ptradd v8+4
  v11 = icmp.ne v10, v3
  br v11, b1(v9, v10), b2
b2:
  ret
fn @vsum
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = ptradd v0, v1 * 32
  v4 = wconst.v4i32 0x0, 0x0
  v5 = icmp.eq v1, v2
  br v5, b2(v4), b1(v4, v0)
b1(v6: v4i32, v7: ptr):
  v8 = load.v4i32 v7 align 2
  v9 = load.v4i32 v7+16 align 2
  v10 = add.v4i32 v6, v8
  v11 = add.v4i32 v10, v9
  v12 = ptradd v7+32
  v13 = icmp.ne v12, v3
  br v13, b1(v11, v12), b2(v11)
b2(v14: v4i32):
  v15 = vop.reduce_add.i32 (v14)
  ret v15
fn @back
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = ptradd v0, v1 * 16
  v4 = ptradd v3-16
  v5 = ptradd v0-16
  v6 = iconst.i64 3
  jmp b1(v2, v4)
b1(v7: i64, v8: ptr):
  v9 = load.i64 v8 align 3
  v10 = load.i64 v8+8 align 3
  v11 = mul.i64 v7, v6
  v12 = add.i64 v11, v9
  v13 = sub.i64 v12, v10
  v14 = ptradd v8-16
  v15 = icmp.ne v14, v5
  br v15, b1(v13, v14), b2(v13)
b2(v16: i64):
  ret v16
fn @far
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = ptradd v0, v1 * 4096
  v4 = icmp.eq v1, v2
  br v4, b2(v2), b1(v2, v0)
b1(v5: i64, v6: ptr):
  v7 = load.i64 v6 align 3
  v8 = load.i64 v6+8 align 3
  v9 = sub.i64 v7, v8
  v10 = add.i64 v5, v9
  v11 = ptradd v6+4096
  v12 = icmp.ne v11, v3
  br v12, b1(v10, v11), b2(v10)
b2(v13: i64):
  ret v13
fn @reread
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = ptradd v0, v1 * 16
  v4 = ptradd v3-16
  jmp b1(v2, v0)
b1(v5: i64, v6: ptr):
  v7 = load.i64 v6 align 3
  v8 = load.i64 v6+8 align 3
  v9 = add.i64 v7, v8
  v10 = add.i64 v5, v9
  v11 = ptradd v6+16
  v12 = icmp.ne v6, v4
  br v12, b1(v10, v11), b2(v10)
b2(v13: i64):
  ret v13
fn @vone
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = ptradd v0, v1 * 16
  v4 = wconst.v4i32 0x0, 0x0
  v5 = icmp.eq v1, v2
  br v5, b2(v4), b1(v4, v0)
b1(v6: v4i32, v7: ptr):
  v8 = load.v4i32 v7 align 2
  v9 = add.v4i32 v6, v8
  v10 = ptradd v7+16
  v11 = icmp.ne v10, v3
  br v11, b1(v9, v10), b2(v9)
b2(v12: v4i32):
  v13 = vop.reduce_add.i32 (v12)
  ret v13
fn @fscale
  sig (ptr, ptr, i64, f64) -> f64
b0(v0: ptr, v1: ptr, v2: i64, v3: f64):
  v4 = iconst.i64 0
  v5 = ptradd v1, v2 * 8
  v6 = fconst.f64 0x0
  v7 = icmp.eq v2, v4
  br v7, b2(v6), b1(v6, v1, v0)
b1(v8: f64, v9: ptr, v10: ptr):
  v11 = load.f64 v9 align 3
  v12 = fmul.f64 v11, v3
  store v12, v10 align 3
  v13 = fadd.f64 v8, v12
  v14 = ptradd v9+8
  v15 = ptradd v10+8
  v16 = icmp.ne v14, v5
  br v16, b1(v13, v14, v15), b2(v13)
b2(v17: f64):
  ret v17
fn @ffill
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = ptradd v0, v2 * 8
  v5 = icmp.eq v2, v3
  br v5, b2, b1(v0)
b1(v6: ptr):
  v7 = load.f64 v1 align 3
  store v7, v6 align 3
  v8 = ptradd v6+8
  v9 = icmp.ne v8, v4
  br v9, b1(v8), b2
b2:
  ret
)";
    let drv = "#include <stdint.h>\nlong long pairs(const long long *, long long);\nint words(const int *, long long);\nvoid scatter(long long *, long long);\nvoid store1(int *, long long);\nint vsum(const int *, long long);\nlong long back(const long long *, long long);\nlong long far(const long long *, long long);\nlong long reread(const long long *, long long);\nint vone(const int *, long long);\ndouble fscale(double *, const double *, long long, double);\nvoid ffill(double *, const double *, long long);\nstatic long long a[2048];\nstatic double fd[64], fo[64];\nstatic long long s[64];\nint main(void) {\n  for (int i = 0; i < 2048; i++) a[i] = (long long)((i * 2654435761u) % 1000u) - 500;\n  const long long ns[4] = {1, 3, 8, 4};\n  for (int k = 0; k < 4; k++) {\n    long long n = ns[k];\n    long long e = 0;\n    for (long long i = 0; i < n; i++) e += a[2 * i] * a[2 * i + 1];\n    if (pairs(a, n) != e) return 1;\n    const int *w = (const int *)a;\n    uint32_t ew = 0;\n    for (long long i = 0; i < 4 * n; i++) ew = ew * 31u + (uint32_t)w[i];\n    if ((uint32_t)words(w, 4 * n) != ew) return 2;\n    scatter(s, n);\n    for (long long i = 0; i < n; i++) if (s[2 * i] != i || s[2 * i + 1] != -i) return 3;\n    int *q = (int *)s;\n    store1(q, 2 * n);\n    uint32_t x = 5;\n    for (long long i = 0; i < 2 * n; i++) { if ((uint32_t)q[i] != x) return 4; x *= 7u; }\n    uint32_t ev = 0;\n    for (long long i = 0; i < 8 * n; i++) ev += (uint32_t)w[i];\n    if ((uint32_t)vsum(w, n) != ev) return 5;\n    long long eb = 0;\n    for (long long i = n - 1; i >= 0; i--) eb = eb * 3 + a[2 * i] - a[2 * i + 1];\n    if (back(a, n) != eb) return 6;\n    long long ef = 0;\n    for (long long i = 0; i < (n < 4 ? n : 4); i++) ef += a[512 * i] - a[512 * i + 1];\n    if (far(a, n < 4 ? n : 4) != ef) return 7;\n    long long er = 0;\n    for (long long i = 0; i < n; i++) er += a[2 * i] + a[2 * i + 1];\n    if (reread(a, n) != er) return 8;\n    uint32_t eo = 0;\n    for (long long i = 0; i < 4 * n; i++) eo += (uint32_t)w[i];\n    if ((uint32_t)vone(w, n) != eo) return 10;\n    for (int i = 0; i < 64; i++) fd[i] = (double)(i * 3 - 50) / 8.0;\n    double ef2 = 0.0;\n    for (long long i = 0; i < 2 * n; i++) ef2 += fd[i] * 1.5;\n    if (fscale(fo, fd, 2 * n, 1.5) != ef2) return 11;\n    for (long long i = 0; i < 2 * n; i++) if (fo[i] != fd[i] * 1.5) return 12;\n    ffill(fo, &fd[5], 3 * n);\n    for (long long i = 0; i < 3 * n; i++) if (fo[i] != fd[5]) return 13;\n  }\n  if (pairs(a, 0) != 0 || words((const int *)a, 0) != 0 || vsum((const int *)a, 0) != 0 || far(a, 0) != 0) return 9;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// The parameters of the block after a loop, which an edge before the loop also enters, take the loop's
// parameter registers; the loop leaves through a block of its own, so its steps outlive the loop and hold
// those registers last. Values the block computes next take other registers: the last parameter lives on.
@test
fn a_loop_exit_keeps_the_registers_it_shares_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @lev fn global
fn @lev
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 64
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 2
  v5 = icmp.ugt v0, v1
  br v5, b1(v0, v2, v2), b3(v0, v2, v2)
b1(v6: i64, v7: i64, v8: i64):
  v9 = sub.i64 v6, v3
  v10 = lshr.i64 v9, v4
  v11 = add.i64 v7, v10
  v12 = shl.i64 v10, v3
  v13 = sub.i64 v6, v12
  v14 = add.i64 v8, v3
  v15 = icmp.ugt v13, v1
  br v15, b1(v13, v11, v14), b2
b2:
  jmp b3(v13, v11, v14)
b3(v16: i64, v17: i64, v18: i64):
  v19 = shl.i64 v17, v3
  v20 = lshr.i64 v19, v4
  v21 = and.i64 v19, v1
  v22 = xor.i64 v20, v16
  v23 = add.i64 v22, v21
  v24 = mul.i64 v23, v18
  v25 = add.i64 v24, v18
  ret v25
)";
    let drv = "#include <stdint.h>\nuint64_t lev(uint64_t);\nstatic uint64_t ref(uint64_t bl) {\n  uint64_t k = 0, n = 0;\n  while (bl > 64) { uint64_t t = (bl - 1) >> 2; k += t; bl -= t << 1; n++; }\n  uint64_t a = k << 1;\n  return (((a >> 2) ^ bl) + (a & 64)) * n + n;\n}\nint main(void) {\n  uint64_t xs[6] = {0, 64, 65, 100, 1000, 123456789};\n  for (int i = 0; i < 6; i++) if (lev(xs[i]) != ref(xs[i])) return i + 1;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A branch past a loop that passes only constants to the block after it moves them in a stub past the last
// block (`lv::Live::late`): the block's parameters take registers after the loop. `cnt` counts matches
// (the integer constants on an empty slice), `fsum` adds floats (a float constant).
@test
fn constants_into_a_block_past_a_loop_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @cnt fn global
sym @fsum fn global
fn @cnt
  sig (ptr, i64, i8) -> i64
b0(v0: ptr, v1: i64, v2: i8):
  v3 = iconst.i64 0
  v4 = iconst.i64 7
  v5 = icmp.eq v1, v3
  br v5, b3(v3, v4), b1(v3, v3)
b1(v6: i64, v7: i64):
  v8 = ptradd v0, v6 * 1
  v9 = load.i8 v8 align 0
  v10 = icmp.eq v9, v2
  v11 = zext.i64 v10
  v12 = add.i64 v7, v11
  v13 = iconst.i64 1
  v14 = add.i64 v6, v13
  v15 = icmp.ult v14, v1
  br v15, b1(v14, v12), b2
b2:
  jmp b3(v12, v14)
b3(v16: i64, v17: i64):
  v18 = iconst.i64 1000
  v19 = mul.i64 v17, v18
  v20 = add.i64 v16, v19
  ret v20
fn @fsum
  sig (ptr, i64) -> f64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = fconst.f64 0x4004000000000000
  v4 = icmp.eq v1, v2
  br v4, b3(v3), b1(v2, v3)
b1(v5: i64, v6: f64):
  v7 = ptradd v0, v5 * 8
  v8 = load.f64 v7 align 3
  v9 = fadd.f64 v6, v8
  v10 = iconst.i64 1
  v11 = add.i64 v5, v10
  v12 = icmp.ult v11, v1
  br v12, b1(v11, v9), b2
b2:
  jmp b3(v9)
b3(v13: f64):
  v14 = fconst.f64 0x4000000000000000
  v15 = fmul.f64 v13, v14
  ret v15
)";
    let drv = "#include <stdint.h>\nint64_t cnt(const uint8_t *, int64_t, uint8_t);\ndouble fsum(const double *, int64_t);\nint main(void) {\n  uint8_t s[5] = {4, 1, 4, 4, 9};\n  if (cnt(s, 0, 4) != 7000 || cnt(s, 5, 4) != 5003 || cnt(s, 2, 9) != 2000) return 1;\n  double d[3] = {1.0, 0.5, 4.0};\n  if (fsum(d, 0) != 5.0 || fsum(d, 3) != 16.0) return 2;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// `skip`'s branches before and after its loop pass the same constant to the block past the loop, one edge
// record for both (`SHARE`): the branch before the loop moves in a stub (`lv::Live::late`), the one after
// the loop, the block's only other way in, in place.
@test
fn a_shared_edge_past_a_loop_runs() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @skip fn global
fn @skip
  sig (ptr, i64, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 5
  v5 = icmp.eq v1, v3
  br v5, b4(v4), b1(v3, v3)
b1(v6: i64, v7: i64):
  v8 = ptradd v0, v6 * 8
  v9 = load.i64 v8 align 3
  v10 = add.i64 v7, v9
  v11 = iconst.i64 1
  v12 = add.i64 v6, v11
  v13 = icmp.ult v12, v1
  br v13, b1(v12, v10), b2
b2:
  v14 = icmp.eq v2, v3
  br v14, b4(v4), b3
b3:
  ret v10
b4(v15: i64):
  v16 = iconst.i64 100
  v17 = mul.i64 v15, v16
  ret v17
)";
    let drv = "#include <stdint.h>\nint64_t skip(const int64_t *, int64_t, int64_t);\nint main(void) {\n  int64_t s[3] = {1, 2, 4};\n  if (skip(s, 0, 1) != 500 || skip(s, 3, 0) != 500 || skip(s, 3, 1) != 7) return 1;\n  return 0;\n}\n";
    assert_eq(run_native_with(lir, drv, SHARE), 0);
}

// A loop whose product by a constant is the first addend of a sum (arm64 `madd`, the constant kept in a
// register) parses decimal digits.
@test
fn a_loop_of_products_added_to_runs() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @parse fn global
fn @parse
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i32 0
  v4 = iconst.i32 10
  v5 = iconst.i8 48
  v6 = iconst.i64 1
  v7 = icmp.eq v1, v2
  br v7, b2(v3), b1(v2, v3)
b1(v8: i64, v9: i32):
  v10 = ptradd v0, v8 * 1
  v11 = load.i8 v10 align 0
  v12 = sub.i8 v11, v5
  v13 = zext.i32 v12
  v14 = mul.i32 v9, v4
  v15 = add.i32 v14, v13
  v16 = add.i64 v8, v6
  v17 = icmp.ult v16, v1
  br v17, b1(v16, v15), b2(v15)
b2(v18: i32):
  ret v18
)";
    let drv = "#include <stdint.h>\nint32_t parse(const char *, int64_t);\nint main(void) {\n  if (parse(\"1234567\", 7) != 1234567) return 1;\n  if (parse(\"\", 0) != 0) return 2;\n  if (parse(\"90\", 2) != 90) return 3;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// A result in registers whose parts swap the parameters' registers (a cycle the moves break through a
// free register, the result needing no memory), integer and float, and one a return of memory reads.
@test
fn results_that_swap_registers_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @order fn global
sym @forder fn global
sym @kept fn global
fn @order
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (i64, i64) -> l0
b0(v0: i64, v1: i64, v2: ptr):
  v3 = icmp.slt v0, v1
  br v3, b2, b1
b1:
  store v1, v2 align 3
  store v0, v2+8 align 3
  ret
b2:
  store v0, v2 align 3
  store v1, v2+8 align 3
  ret
fn @forder
  layout l0 size 16 align 3 [0 f64, 8 f64]
  sig (f64, f64) -> l0
b0(v0: f64, v1: f64, v2: ptr):
  v3 = fcmp.olt v0, v1
  br v3, b2, b1
b1:
  store v1, v2 align 3
  store v0, v2+8 align 3
  ret
b2:
  store v0, v2 align 3
  store v1, v2+8 align 3
  ret
fn @kept
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (i64, i64) -> l0
b0(v0: i64, v1: i64, v2: ptr):
  store v1, v2 align 3
  store v0, v2+8 align 3
  v3 = load.i64 v2 align 3
  v4 = add.i64 v3, v0
  store v4, v2+8 align 3
  ret
)";
    let drv = "#include <stdint.h>\ntypedef struct { int64_t a, b; } P;\ntypedef struct { double a, b; } F;\nP order(int64_t, int64_t);\nF forder(double, double);\nP kept(int64_t, int64_t);\nint main(void) {\n  P p = order(9, 4);\n  if (p.a != 4 || p.b != 9) return 1;\n  p = order(-3, 5);\n  if (p.a != -3 || p.b != 5) return 2;\n  F f = forder(2.5, -1.0);\n  if (f.a != -1.0 || f.b != 2.5) return 3;\n  p = kept(3, 10);\n  if (p.a != 10 || p.b != 13) return 4;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A loop's step takes its parameter's register as a temporary (`def_shared`, `step_into`) where the plan
// gives that register to another value later in the block (here a block counter's sum, `-fblock-counts`):
// the step moves to its home before, and the loop's compare and edge read it there.
const STEP_UNDER_PLAN: str<'static> = M"(const NAMES: [str; 4] = ["rax", "rcx", "rdx", "rbx"];

fn rename(text: str, from: []u8, to: []u8, out: &mut String) {
    let mut i: usize = 0;
    while i < text.len() {
        if text.byte_at(i) != b'%' {
            out.push_byte(text.byte_at(i));
            i += 1;
            continue;
        }
        let mut j = i + 1;
        while j < text.len() && text.byte_at(j) >= b'a' && text.byte_at(j) <= b'z' {
            j += 1;
        }
        let nm = text.slice(i + 1, j);
        let mut r: u8 = 99;
        for q in 0..from.len() {
            if nm == unsafe NAMES[from[q] as usize] {
                r = to[q];
            }
        }
        out.push_byte(b'%');
        out.push_str(if r == 99 { nm } else { unsafe NAMES[r as usize] });
        i = j;
    }
}

fn main() i32 {
    let mut s = String::new();
    let f: [u8; 2] = [0, 1];
    let t: [u8; 2] = [2, 3];
    rename("mov %rax, %rcx; add %rdx, %rax", f[0..2], t[0..2], &mut s);
    return (s.as_str() != "mov %rdx, %rbx; add %rdx, %rdx") as i32;
}
)";

@test
fn a_loop_step_in_its_parameters_register_moves_before_the_plan_takes_it() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("main.spc", STEP_UNDER_PLAN);
    // The code generators run before the link; skip the target whose ISA/ABI the host build covers below.
    for t in ["--target=linux --arch=x86_64", "--target=windows --arch=x86_64", "--target=linux --arch=aarch64"] {
        if t == "--target=linux --arch=x86_64" && PLATFORM == Platform::Linux && ARCH == Arch::X86_64 || t == "--target=windows --arch=x86_64" && PLATFORM == Platform::Windows && ARCH == Arch::X86_64 || t == "--target=linux --arch=aarch64" && ARCH == Arch::AArch64 {
            continue;
        }
        let r = cli::superc_env_in(
            p.dir(),
            "SC_NATIVE_STATS",
            "1",
            format("build --profile=release -fblock-counts {} main.spc -o bin", t).as_str(),
        );
        if !r.out_has("main native") {
            r.show();
        }
        assert(r.out_has("main native"), t);
    }
    if !nat::supported(tgt::host_os(), tgt::host_isa()) {
        return;
    }
    let hr = cli::superc_env_in(
        p.dir(),
        "SC_NATIVE_STATS",
        "1",
        "build --profile=release -fblock-counts main.spc -o bin",
    );
    assert(hr.ok() && hr.out_has("main native"), "the program builds natively");
    assert_eq(p.run_bin(), 0);
}

// Forty loops in one function, each counter stepping in its parameter's register and each loop holding a
// float constant in a register: every loop's registers free at its end, so the last loop has as many as
// the first.
@test
fn many_loops_free_their_registers() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let mut lir = String::from_str(
        "lir ptr 8\nsym @many fn global\nfn @many\n  sig (i64) -> i64\nb0(v0: i64):\n  v1 = iconst.i64 0\n  v2 = iconst.i64 1\n  v3 = fconst.f64 0x0\n  v4 = fconst.f64 0x3ff8000000000000\n  jmp b1(v1, v1, v3)\n",
    );
    // Loop j: header b(3j+1), body b(3j+2), exit b(3j+3); values from 9j + 5.
    let n: u32 = 40;
    for j in 0..n {
        let h = 3 * j + 1;
        let v = 9 * j + 5;
        lir.format_into("b{}(v{}: i64, v{}: i64, v{}: f64):\n", h, v, v + 1, v + 2);
        lir.format_into("  v{} = icmp.ult v{}, v0\n  br v{}, b{}, b{}\n", v + 3, v, v + 3, h + 1, h + 2);
        lir.format_into("b{}:\n  v{} = iconst.i64 {}\n  v{} = add.i64 v{}, v{}\n", h + 1, v + 4, j, v + 5, v + 1, v);
        lir.format_into("  v{} = add.i64 v{}, v{}\n  v{} = fadd.f64 v{}, v4\n", v + 6, v + 5, v + 4, v + 7, v + 2);
        lir.format_into("  v{} = add.i64 v{}, v2\n  jmp b{}(v{}, v{}, v{})\n", v + 8, v, h, v + 8, v + 6, v + 7);
        if j + 1 < n {
            lir.format_into("b{}:\n  jmp b{}(v1, v{}, v{})\n", h + 2, h + 3, v + 1, v + 2);
        } else {
            lir.format_into(
                "b{}:\n  v{} = fptosi.i64 v{}\n  v{} = add.i64 v{}, v{}\n  ret v{}\n",
                h + 2,
                v + 9,
                v + 2,
                v + 10,
                v + 1,
                v + 9,
                v + 10,
            );
        }
    }
    // Per loop with n = 4: 0 + 1 + 2 + 3 + 4j, and 4 * 1.5 = 6.
    let drv = "#include <stdint.h>\nint64_t many(int64_t);\nint main(void) { return many(4) == 3360 + 240 ? 0 : 1; }\n";
    assert_eq(run_native(&lir, drv), 0);
    assert_eq(run_wasm(&lir, drv), 0);
}

// A wasm32 local that no access left reads loses its writes (`stack_values`): `@cls`'s byte differences,
// each tested once in a branch, share a local whose write before the first branch stayed a `local.tee`; it
// goes (i32.const 65, i32.sub, i32.const 255, i32.and, i32.const 25, i32.le_u) and so does the local. Each
// gives the C result.
@test
fn locals_nothing_reads_lose_their_writes() {
    let lir = M"(lir ptr 8
sym @cls fn global
fn @cls
  sig (i8) -> i8
b0(v0: i8):
  v1 = iconst.i8 65
  v2 = sub.i8 v0, v1
  v3 = iconst.i8 25
  v4 = icmp.ule v2, v3
  br v4, b3, b1
b1:
  v5 = iconst.i8 97
  v6 = sub.i8 v0, v5
  v7 = icmp.ule v6, v3
  br v7, b3, b2
b2:
  v8 = iconst.i8 0
  ret v8
b3:
  v9 = iconst.i8 1
  ret v9
)";
    let mut obj = Vector::<u8>::new();
    let w = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&w, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    let test: [u8; 11] = [0x41, 0xC1, 0x00, 0x6B, 0x41, 0xFF, 0x01, 0x71, 0x41, 0x19, 0x4D];
    assert(holds(&obj, test[0..11]), "cls");
    let drv = M"(#include <stdint.h>
uint8_t cls(uint8_t);
int main(void) {
  for (int c = 0; c < 256; c++)
    if (cls((uint8_t)c) != ((c >= 65 && c <= 90) || (c >= 97 && c <= 122))) return 1;
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// A store's value that only it reads is computed after the store's address on wasm32 (`lv::FOLD_SINK`):
// `@make`'s sums (local.get 0, local.get 1, i32.const 1, i32.add, i32.store), `@add`'s sum of two loads.
// `@keep`'s load comes before a store to its address, so it stays there (the old value). A select computes its
// sides and its comparison's operands where it reads them: `@pick` is local.get 1, local.get 2, i32.const 7,
// i32.add, local.get 0, i32.const 1, i32.and, select. `@clamp`'s inner select moves into the outer one's false
// side (local.get 1, local.get 2, local.get 0, ... select, ... select, no local); `@live`'s inner false side
// lives to the outer select (`uses_at`), past a value of its own local. `@deep`'s three sums of
// loads would fold past FOLD_DEPTH, so none moves. All give the C results.
@test
fn store_values_follow_their_addresses() {
    let lir = M"(lir ptr 8
sym @make fn global
sym @add fn global
sym @keep fn global
sym @pick fn global
sym @deep fn global
sym @clamp fn global
sym @live fn global
fn @make
  sig (ptr, i32) -> void
b0(v0: ptr, v1: i32):
  v2 = iconst.i32 1
  v3 = iconst.i32 2
  v4 = add.i32 v1, v2
  v5 = add.i32 v1, v3
  store v1, v0 align 2
  store v4, v0+4 align 2
  store v5, v0+8 align 2
  ret
fn @add
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.i32 v1 align 2
  v4 = load.i32 v2 align 2
  v5 = add.i32 v3, v4
  store v5, v0 align 2
  ret
fn @keep
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.i32 v0 align 2
  v3 = iconst.i32 5
  store v3, v0 align 2
  store v2, v1 align 2
  ret
fn @pick
  sig (i32, i32, i32) -> i32
b0(v0: i32, v1: i32, v2: i32):
  v3 = iconst.i32 1
  v4 = and.i32 v0, v3
  v5 = iconst.i32 0
  v6 = icmp.ne v4, v5
  v7 = iconst.i32 7
  v8 = add.i32 v2, v7
  v9 = select.i32 v6, v1, v8
  ret v9
fn @deep
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.i32 v0 align 2
  v2 = load.i32 v0+4 align 2
  v3 = add.i32 v1, v2
  v4 = load.i32 v0+8 align 2
  v5 = load.i32 v0+12 align 2
  v6 = add.i32 v4, v5
  v7 = load.i32 v0+16 align 2
  v8 = load.i32 v0+20 align 2
  v9 = add.i32 v7, v8
  v10 = iconst.i32 100
  v11 = icmp.ult v9, v10
  v12 = select.i32 v11, v3, v6
  ret v12
fn @clamp
  sig (i32, i32, i32) -> i32
b0(v0: i32, v1: i32, v2: i32):
  v3 = icmp.slt v0, v1
  v4 = icmp.sgt v0, v2
  v5 = select.i32 v4, v2, v0
  v6 = select.i32 v3, v1, v5
  ret v6
fn @live
  sig (ptr, i32, i32) -> i32
b0(v0: ptr, v1: i32, v2: i32):
  v3 = iconst.i32 1
  v4 = add.i32 v1, v3
  store v4, v0 align 2
  v5 = mul.i32 v2, v2
  v6 = icmp.sgt v2, v1
  v7 = select.i32 v6, v2, v4
  v8 = icmp.slt v5, v1
  v9 = select.i32 v8, v5, v7
  ret v9
)";
    let mut obj = Vector::<u8>::new();
    let w = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&w, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    let make: [u8; 9] = [0x20, 0x00, 0x20, 0x01, 0x41, 0x01, 0x6A, 0x36, 0x02];
    assert(holds(&obj, make[0..9]), "make");
    // local.get 0, local.get 1, i32.load, local.get 2, i32.load, i32.add, i32.store.
    let add: [u8; 14] = [0x20, 0x00, 0x20, 0x01, 0x28, 0x02, 0x00, 0x20, 0x02, 0x28, 0x02, 0x00, 0x6A, 0x36];
    assert(holds(&obj, add[0..14]), "add");
    let pick: [u8; 14] = [0x20, 0x01, 0x20, 0x02, 0x41, 0x07, 0x6A, 0x20, 0x00, 0x41, 0x01, 0x71, 0x1B, 0x0B];
    assert(holds(&obj, pick[0..14]), "pick");
    let clamp: [u8; 7] = [0x00, 0x20, 0x01, 0x20, 0x02, 0x20, 0x00];
    assert(holds(&obj, clamp[0..7]), "clamp");
    let drv = M"(#include <stdint.h>
void make(uint32_t *, uint32_t);
void add(uint32_t *, const uint32_t *, const uint32_t *);
void keep(uint32_t *, uint32_t *);
uint32_t pick(uint32_t, uint32_t, uint32_t);
uint32_t deep(const uint32_t *);
int32_t clamp(int32_t, int32_t, int32_t);
int32_t live(int32_t *, int32_t, int32_t);
int main(void) {
  for (int32_t x = -3; x < 4; x++)
    for (int32_t y = -3; y < 4; y++) {
      int32_t m;
      if (live(&m, x, y) != (y * y < x ? y * y : y > x ? y : x + 1) || m != x + 1) return 7;
    }
  for (int32_t x = -3; x < 4; x++)
    if (clamp(x, -1, 2) != (x < -1 ? -1 : x > 2 ? 2 : x)) return 6;
  for (uint32_t x = 0; x < 4; x++)
    if (pick(x, 3, 10) != ((x & 1) ? 3 : 17)) return 4;
  static const uint32_t d[2][6] = {{1, 2, 3, 4, 50, 49}, {1, 2, 3, 4, 50, 50}};
  if (deep(d[0]) != 3 || deep(d[1]) != 7) return 5;
  uint32_t q[3], x = 40, y = 2, s, a = 9, b = 0;
  make(q, 7);
  if (q[0] != 7 || q[1] != 8 || q[2] != 9) return 1;
  add(&s, &x, &y);
  if (s != 42) return 2;
  keep(&a, &b);
  if (a != 5 || b != 9) return 3;
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// A loop's back edge with arguments is a `br_if` after its moves on wasm32 when the exit reads none of the
// locals they write (`early_moves`): `@bits` counts set bits, its exit reading the new sum. `@old` exits
// with the parameters' old values (it may not move them first) and `@swap` swaps its two parameters, its
// exit reading the first, which one move writes. `@early` leaves before its loop with 0 for the exit's
// parameter: a `br_if` after that move, though the loop's sum takes the same local (the loop's values are not
// live where it starts). `@pref`'s back edge and exit both qualify (its test reads the old count, so the
// sum keeps a local of its own): the exit, whose argument is in its parameter's local already, branches
// (`br_if 1`), the back edge's move after it. All give the C results.
@test
fn loops_branch_back_after_their_moves_when_the_exit_allows() {
    let lir = M"(lir ptr 8
sym @bits fn global
sym @old fn global
sym @swap fn global
sym @early fn global
sym @pref fn global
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
fn @old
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
  v9 = iconst.i32 1000
  v10 = mul.i32 v4, v9
  v11 = add.i32 v10, v3
  ret v11
fn @swap
  sig (i32, i32, i32) -> i32
b0(v0: i32, v1: i32, v2: i32):
  v3 = iconst.i32 1
  jmp b1(v0, v1, v2)
b1(v4: i32, v5: i32, v6: i32):
  v7 = sub.i32 v6, v3
  v8 = icmp.ne v7, v3
  br v8, b1(v5, v4, v7), b2
b2:
  ret v4
fn @early
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 2
  v3 = iconst.i32 1
  v4 = icmp.ult v0, v2
  br v4, b3(v1), b1(v0, v1)
b1(v5: i32, v6: i32):
  v7 = add.i32 v6, v5
  v8 = sub.i32 v5, v3
  v9 = icmp.ugt v8, v3
  br v9, b1(v8, v7), b2
b2:
  jmp b3(v7)
b3(v10: i32):
  v11 = add.i32 v10, v0
  ret v11
fn @pref
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = iconst.i32 1
  v4 = icmp.eq v1, v2
  br v4, b2(v1), b1(v2)
b1(v5: i32):
  v6 = add.i32 v5, v3
  v7 = icmp.ult v5, v0
  br v7, b1(v6), b2(v6)
b2(v8: i32):
  v9 = add.i32 v8, v1
  ret v9
)";
    let drv = M"(#include <stdint.h>
uint32_t bits(uint32_t);
uint32_t old(uint32_t);
uint32_t swap(uint32_t, uint32_t, uint32_t);
uint32_t early(uint32_t);
uint32_t pref(uint32_t, uint32_t);
int main(void) {
  for (uint32_t n = 0; n < 6; n++)
    for (uint32_t m = 0; m < 3; m++)
      if (pref(n, m) != (m == 0 ? 0 : n + 1 + m)) return 5;
  for (uint32_t n = 0; n < 9; n++)
    if (early(n) != (n < 2 ? 0 : n * (n + 1) / 2 - 1) + n) return 4;
  static const uint32_t v[6] = {1, 2, 3, 0x80000000u, 0xFFFFFFFFu, 0x12345678u};
  for (int i = 0; i < 6; i++) {
    uint32_t x = v[i], s = 0;
    for (;;) {
      uint32_t n = s + (x & 1);
      if ((x >> 1) == 0) {
        if (old(v[i]) != s * 1000 + x) return 2;
        s = n;
        break;
      }
      s = n;
      x >>= 1;
    }
    if (bits(v[i]) != s) return 1;
  }
  for (uint32_t n = 2; n < 8; n++)
    if (swap(7, 9, n) != ((n - 2) % 2 ? 9 : 7)) return 3;
  return 0;
}
)";
    // `@bits`'s back edge is `br_if 0`, its exit after it: the sum (in local 0), which the loop (`loop
    // (result i32)`, the code's end) gives, no `return` and no `unreachable` after it.
    let mut obj = Vector::<u8>::new();
    let w = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&w, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    let head: [u8; 2] = [0x03, 0x7F];
    let tail: [u8; 6] = [0x0D, 0x00, 0x20, 0x00, 0x0B, 0x0B];
    assert(holds(&obj, head[0..2]) && holds(&obj, tail[0..6]), "bits");
    // `@early`: i32.lt_u, i32.const 0, local.set 1, br_if 0.
    let early: [u8; 7] = [0x49, 0x41, 0x00, 0x21, 0x01, 0x0D, 0x00];
    assert(holds(&obj, early[0..7]), "early");
    // `@pref`: i32.ge_u, br_if 1, local.get 3, local.set 2, br 0.
    let pref: [u8; 9] = [0x4F, 0x0D, 0x01, 0x20, 0x03, 0x21, 0x02, 0x0C, 0x00];
    assert(holds(&obj, pref[0..9]), "pref");
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// A wasm32 block parameter shares the local of an argument that its block never reads (here `x`, which the
// unlikely blocks laid out after it read), but only while no other parameter took it: `@two`'s parameters get `x` from different
// edges (the first parameter from `b1`, the second from `b3`) and stay apart, as in C.
@test
fn parameters_given_one_argument_on_two_edges_stay_apart() {
    let lir = M"(lir ptr 8
sym @two fn global
fn @two
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 1
  v3 = add.i32 v0, v2
  v4 = iconst.i32 2
  v5 = add.i32 v1, v4
  v6 = icmp.slt v0, v1
  br v6, b1, b2
b1:
  v7 = iconst.i32 5
  jmp b5(v3, v7)
b2: unlikely
  v8 = iconst.i32 100
  v9 = icmp.slt v1, v8
  br v9, b3, b4
b3: unlikely
  jmp b5(v5, v3)
b4: unlikely
  v10 = iconst.i32 7
  v11 = mul.i32 v3, v10
  ret v11
b5(v12: i32, v13: i32):
  v14 = iconst.i32 3
  v15 = mul.i32 v13, v14
  v16 = sub.i32 v12, v15
  ret v16
)";
    let drv = M"(#include <stdint.h>
int32_t two(int32_t, int32_t);
static int32_t want(int32_t a, int32_t b) {
  int32_t x = a + 1, y = b + 2;
  if (a < b) return x - 15;
  if (b < 100) return y - 3 * x;
  return x * 7;
}
int main(void) {
  static const int32_t v[6] = {-3, 0, 4, 9, 150, 1000};
  for (int i = 0; i < 6; i++)
    for (int k = 0; k < 6; k++)
      if (two(v[i], v[k]) != want(v[i], v[k])) return 1;
  return 0;
}
)";
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A load whose address dies at it takes the address's register (`def_over`): under Microsoft x64, whose
// caller-saved registers (but the scratch r10 and r11) are rax, rcx, rdx, r8 and r9, a 128-bit sum of two
// aggregates C's convention (`used`) passes by reference into a third (four words loaded through two dying
// pointers next to the live result's) needs no spill, so the body keeps no frame (no `sub rsp`, 48 83 EC).
@test
fn a_load_takes_its_dying_addresss_register() {
    let lir = M"(lir ptr 8
sym @add2 fn global used
fn @add2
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
    let mut win = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("windows", false), tgt::axis_index("x86_64", true), OMIT_FP, &mut win),
        "the object",
    );
    let t = coff_section(&win, ".text");
    let (n, at) = ((t >> 32) as u32, t as u32);
    let mut frame = false;
    for x in at..at + n - 3 {
        frame = frame || win[x as usize] == 0x48 && win[(x + 1) as usize] == 0x83 && win[(x + 2) as usize] == 0xEC;
    }
    assert(!frame, "no frame");
}

// Values loaded before a branch remain live across either a bypass edge or a loop with many heavier
// values. Stores check each old value independently, so a wrong spill cannot hide in a checksum.
@test
fn split_register_homes_survive_bypass_edges_and_loops() {
    let mut lir = String::from_str(
        "lir ptr 8\nsym @f fn global\nfn @f\n  sig (ptr, ptr, i64) -> void\nb0(v0: ptr, v1: ptr, v2: i64):\n",
    );
    for k in 0..32 {
        lir.format_into("  v{} = load.i64 v0+{} align 3\n", 3 + k, k * 8);
    }
    lir.push_str("  v35 = iconst.i64 0\n  v36 = icmp.eq v2, v35\n  br v36, b3, b1\nb1:\n");
    for k in 0..32 {
        lir.format_into("  v{} = load.i64 v0+{} align 3\n", 37 + k, (32 + k) * 8);
    }
    lir.push_str("  jmp b2(v2)\nb2(v69: i64):\n");
    for k in 0..32 {
        lir.format_into("  v{} = add.i64 v{}, v69\n  store v{}, v1+{} align 3\n", 70 + k, 37 + k, 70 + k, (32 + k) * 8);
    }
    lir.push_str(
        "  v102 = iconst.i64 1\n  v103 = sub.i64 v69, v102\n  v104 = icmp.ne v103, v35\n  br v104, b2(v103), b3\nb3:\n",
    );
    for k in 0..32 {
        // Reverse reads force different next-use distances under register pressure.
        lir.format_into("  store v{}, v1+{} align 3\n", 34 - k, (31 - k) * 8);
    }
    lir.push_str("  ret\n");
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(&lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "x64 pressure object",
    );
    if cli::has_cc() {
        assert_eq(
            run_native(
                &lir,
                M"(#include <stdint.h>
void f(uint64_t *, uint64_t *, uint64_t);
int main(void) {
  uint64_t a[64], b[64];
  for (int i = 0; i < 64; ++i) a[i] = (uint64_t)i * UINT64_C(0x9E3779B97F4A7C15);
  for (int n = 0; n < 4; ++n) {
    for (int i = 0; i < 64; ++i) b[i] = 0;
    f(a, b, (uint64_t)n);
    for (int i = 0; i < 32; ++i) if (a[i] != b[i]) return 1;
    for (int i = 32; i < 64; ++i) if (b[i] != (n ? a[i] + 1 : 0)) return 2;
  }
  return 0;
}
)",
            ),
            0,
        );
    }
}

// A loop counter that register pressure leaves in the stack, read only by its decrement (a preemption
// tick's shape) and stored before a branch in the loop, keeps the decrement in its own slot
// (`place::step_slot`): the back edge copies no slot to another (arm64: no `ldr` of w16 or x16 from sp).
// It gives the C results.
@test
fn spilled_loop_parameters_take_their_steps_in_their_own_slots() {
    let mut lir = String::from_str(
        "lir ptr 8\nsym @f fn global\nfn @f\n  sig (ptr, i32) -> i64\nb0(v0: ptr, v1: i32):\n",
    );
    for k in 0..32 {
        lir.format_into("  v{} = load.i64 v0+{} align 3\n", 2 + k, k * 8);
    }
    lir.push_str(
        "  v34 = iconst.i32 0\n  v35 = iconst.i32 1\n  v36 = iconst.i64 0\n  jmp b1(v1, v36)\nb1(v37: i32, v38: i64):\n  v39 = sub.i32 v37, v35\n  v40 = icmp.eq v39, v34\n  br v40, b6, b2\nb2:\n",
    );
    // Each loaded value is read four times per iteration: all are heavier than the counter and its decrement,
    // which a branch makes the loop store (`b3` and `b4` do not keep the register state).
    let mut x: u32 = 38;
    for r in 0..4u32 {
        if r == 2 {
            lir.format_into(
                "  v105 = iconst.i64 1\n  v106 = and.i64 v{}, v105\n  v107 = icmp.eq v106, v36\n  br v107, b3, b4\nb3:\n",
                x,
            );
        }
        let v = if r < 2 {
            41 + r * 32
        } else {
            108 + (r - 2) * 32
        };
        for k in 0..32u32 {
            lir.format_into(
                "  v{} = {}.i64 v{}, v{}\n",
                v + k,
                if r % 2 == 0 {
                    "add"
                } else {
                    "xor"
                },
                x,
                2 + k,
            );
            x = v + k;
        }
    }
    lir.format_into("  jmp b5(v{})\nb4:\n  jmp b5(v104)\nb5(v172: i64):\n  jmp b1(v39, v172)\nb6:\n  ret v38\n", x);
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(&lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the object",
    );
    assert_eq(elf_text_count(&obj, 0xBFC003FF, 0xB94003F0), 0);
    if cli::has_cc() {
        assert_eq(
            run_native(
                &lir,
                M"(#include <stdint.h>
uint64_t f(const uint64_t *, uint32_t);
int main(void) {
  uint64_t a[32];
  for (int i = 0; i < 32; ++i) a[i] = (uint64_t)(i + 1) * UINT64_C(0x9E3779B97F4A7C15);
  for (uint32_t n = 1; n < 6; ++n) {
    uint64_t acc = 0;
    for (uint32_t c = n; c - 1 != 0; --c)
      for (int r = 0; r < 2 && (r == 0 || (acc & 1) == 0); ++r) {
        for (int i = 0; i < 32; ++i) acc += a[i];
        for (int i = 0; i < 32; ++i) acc ^= a[i];
      }
    if (f(a, n) != acc) return (int)n;
  }
  return 0;
}
)",
            ),
            0,
        );
    }
}

// A loop's sum (`h = (h ^ a[k]) * K`, the parameter's register shared by its chain, `step_chain`) read past
// the loop, beside more values kept across calls than registers: the chain's last value has its own register
// or slot there, not the parameter's caller-saved one that a call's arguments write (x86-64).
@test
fn a_step_chain_read_past_its_loop_keeps_its_value() {
    let lir = "lir ptr 8\nsym @chain fn global\nsym @g fn global noinline\nfn @g\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n  v2 = iconst.i64 3\n  v3 = mul.i64 v0, v2\n  v4 = add.i64 v3, v1\n  ret v4\nfn @chain\n  sig (ptr, i64, i64) -> i64\nb0(v0: ptr, v1: i64, v2: i64):\n  v3 = iconst.i64 0\n  v4 = iconst.i64 1\n  v5 = iconst.i64 1099511628211\n  v6 = iconst.i64 50\n  v7 = iconst.i64 3\n  v8 = mul.i64 v2, v7\n  v9 = iconst.i64 5\n  v10 = mul.i64 v2, v9\n  v11 = iconst.i64 7\n  v12 = mul.i64 v2, v11\n  v13 = iconst.i64 9\n  v14 = mul.i64 v2, v13\n  v15 = iconst.i64 11\n  v16 = mul.i64 v2, v15\n  v17 = iconst.i64 13\n  v18 = mul.i64 v2, v17\n  v19 = iconst.i64 15\n  v20 = mul.i64 v2, v19\n  v21 = iconst.i64 17\n  v22 = mul.i64 v2, v21\n  v23 = iconst.i64 19\n  v24 = mul.i64 v2, v23\n  v25 = iconst.i64 21\n  v26 = mul.i64 v2, v25\n  v27 = iconst.i64 23\n  v28 = mul.i64 v2, v27\n  v29 = iconst.i64 25\n  v30 = mul.i64 v2, v29\n  jmp b1(v2, v3, v3, v3, v3, v3, v3, v3, v3, v3, v3)\nb1(v31: i64, v32: i64, v33: i64, v34: i64, v35: i64, v36: i64, v37: i64, v38: i64, v39: i64, v40: i64, v41: i64):\n  v42 = icmp.uge v32, v1\n  br v42, b4, b2\nb2:\n  v43 = ptradd v0, v32 * 8\n  v44 = load.i64 v43 align 3\n  v45 = xor.i64 v31, v44\n  v46 = mul.i64 v45, v5\n  v47 = add.i64 v34, v8\n  v48 = add.i64 v35, v10\n  v49 = add.i64 v36, v12\n  v50 = add.i64 v37, v14\n  v51 = add.i64 v38, v16\n  v52 = add.i64 v39, v18\n  v53 = add.i64 v40, v20\n  v54 = add.i64 v41, v22\n  v55 = add.i64 v32, v4\n  v56 = icmp.ult v55, v6\n  br v56, b1(v46, v55, v33, v47, v48, v49, v50, v51, v52, v53, v54), b3\nb3:\n  v57 = call.i64 @g(v1, v2) : (i64, i64) -> i64\n  v58 = xor.i64 v57, v8\n  v59 = xor.i64 v58, v10\n  v60 = xor.i64 v59, v12\n  v61 = xor.i64 v60, v14\n  v62 = xor.i64 v61, v16\n  v63 = xor.i64 v62, v18\n  v64 = xor.i64 v63, v20\n  v65 = xor.i64 v64, v22\n  v66 = xor.i64 v65, v24\n  v67 = xor.i64 v66, v26\n  v68 = xor.i64 v67, v28\n  v69 = xor.i64 v68, v30\n  v70 = call.i64 @g(v69, v46) : (i64, i64) -> i64\n  v71 = add.i64 v70, v8\n  v72 = add.i64 v71, v10\n  v73 = add.i64 v72, v12\n  v74 = add.i64 v73, v14\n  v75 = add.i64 v74, v16\n  v76 = add.i64 v75, v18\n  v77 = add.i64 v76, v20\n  v78 = add.i64 v77, v22\n  v79 = add.i64 v78, v24\n  v80 = add.i64 v79, v26\n  v81 = add.i64 v80, v28\n  v82 = add.i64 v81, v30\n  v83 = xor.i64 v82, v46\n  v84 = add.i64 v83, v55\n  v85 = xor.i64 v84, v47\n  v86 = xor.i64 v85, v48\n  v87 = xor.i64 v86, v49\n  v88 = xor.i64 v87, v50\n  v89 = xor.i64 v88, v51\n  v90 = xor.i64 v89, v52\n  v91 = xor.i64 v90, v53\n  v92 = xor.i64 v91, v54\n  ret v92\nb4:\n  v93 = iconst.i64 -1\n  ret v93\n";
    let drv = "#include <stdint.h>\nint64_t chain(const uint64_t *, int64_t, int64_t);\nstatic uint64_t model(const uint64_t *a, uint64_t len, uint64_t s) {\n  uint64_t p[12]; p[0] = s * 3ULL; p[1] = s * 5ULL; p[2] = s * 7ULL; p[3] = s * 9ULL; p[4] = s * 11ULL; p[5] = s * 13ULL; p[6] = s * 15ULL; p[7] = s * 17ULL; p[8] = s * 19ULL; p[9] = s * 21ULL; p[10] = s * 23ULL; p[11] = s * 25ULL;\n  uint64_t h = s, q = 0, sa[8] = {0};\n  for (uint64_t k = 0; k < 50; k++) { if (k >= len) return (uint64_t)-1; h = (h ^ a[k]) * 1099511628211ULL; for (int j = 0; j < 8; j++) sa[j] += p[j % 12]; }\n  q = 50;\n  uint64_t x = len * 3 + s;\n  for (int k = 0; k < 12; k++) x ^= p[k];\n  uint64_t y = x * 3 + h;\n  for (int k = 0; k < 12; k++) y += p[k];\n  uint64_t r = (y ^ h) + q;\n  for (int j = 0; j < 8; j++) r ^= sa[j];\n  return r;\n}\nint main(void) {\n  uint64_t a[64];\n  for (int k = 0; k < 64; k++) a[k] = (uint64_t)k * 2654435761u;\n  for (int64_t s = 0; s < 4; s++) if ((uint64_t)chain(a, 64, s) != model(a, 64, s)) return 1 + (int)s;\n  return 0;\n}\n";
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

// A branch to a block whose parameters share registers with a loop's (`b4` passes them back to `b1`, `b2`
// passes it `v8`) moves before the branch only when the other path reads none of those registers: the
// other path of `b3` (`b5`, laid out after `b4`) reads the loop's `v8`, so the move of 1 into `v15` waits
// for the branch (`early_moves`).
@test
fn moves_into_a_merge_keep_the_other_paths_values() {
    let lir = M"(lir ptr 8
sym @f fn global
fn @f
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = iconst.i64 5
  v4 = iconst.i64 7
  v5 = iconst.i64 3
  jmp b1(v1, v1, v4)
b1(v6: i64, v7: i64, v8: i64):
  v9 = icmp.ult v6, v0
  br v9, b2, b6
b2:
  v10 = and.i64 v6, v5
  v11 = icmp.ne v10, v5
  br v11, b3, b4(v7, v8)
b3:
  v12 = and.i64 v6, v2
  v13 = icmp.eq v12, v1
  br v13, b5, b4(v7, v2)
b4(v14: i64, v15: i64):
  v16 = add.i64 v6, v2
  jmp b1(v16, v14, v15)
b5:
  v17 = mul.i64 v7, v3
  v18 = add.i64 v17, v8
  v19 = add.i64 v6, v2
  jmp b1(v19, v18, v8)
b6:
  v20 = mul.i64 v7, v3
  v21 = add.i64 v20, v8
  ret v21
)";
    let drv = "#include <stdint.h>\nint64_t f(int64_t);\nstatic int64_t g(int64_t n) {\n  int64_t x = 0, y = 7;\n  for (int64_t i = 0; i < n; i++) {\n    if ((i & 3) == 3) { } else if (i & 1) { y = 1; } else { x = x * 5 + y; }\n  }\n  return x * 5 + y;\n}\nint main(void) {\n  for (int64_t n = 0; n < 40; n++) if (f(n) != g(n)) return 1 + (int)n;\n  return 0;\n}\n";
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_native(lir, drv), 0);
}

// A block the layout puts after the block it jumps to (`b5`, after the return's block `b6`) reads a value
// that is live into that block (the result's pointer, which the return gives back), and is not rare: the
// value's range runs to the later block's end (`Live::rare_entries`, for every such edge), so it keeps
// its register to the jump. `@scaled` returns what the C driver expects on each path; it compiles for
// every native target.
@test
fn a_value_read_in_a_block_laid_out_after_its_successor_lives_to_the_jump() {
    let lir = M"(lir ptr 8
sym @scaled fn global
fn @scaled
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i8, 17 i8, 18 i8, 19 i8, 20 i8]
  sig (l0, i32) -> l0
b0(v0: ptr, v1: i32, v2: ptr):
  v3 = iconst.i8 1
  v4 = iconst.i8 0
  v5 = iconst.i64 0
  v6 = iconst.i64 24
  v7 = load.i8 v0+16 align 0
  v8 = icmp.ne v7, v3
  br v8, b2(v8), b1
b1:
  v9 = load.i8 v0+20 align 0 bool
  jmp b2(v9)
b2(v10: i8):
  br v10, b5, b3
b3:
  v11 = load.i8 v0+18 align 0
  v12 = zext.i32 v11
  v13 = icmp.ult v12, v1
  br v13, b4(v12), b4(v1)
b4(v14: i32):
  v15 = trunc.i8 v14
  store v3, v2+16 align 0
  v16 = load.i8 v0+17 align 0
  store v16, v2+17 align 0
  store v15, v2+18 align 0
  store v4, v2+19 align 0
  store v5, v2 align 3
  store v5, v2+8 align 3
  store v4, v2+20 align 0
  jmp b6
b5:
  memcpy.overlap v2, v0, v6
  jmp b6
b6:
  ret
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
typedef struct { int64_t lo, hi; uint8_t st, deg, m, rng, tog; } P;
P scaled(P, uint32_t);
int main(void) {
  P a = {3, 4, 1, 2, 9, 1, 0}, b = {3, 4, 2, 2, 9, 1, 0}, c = {3, 4, 1, 2, 9, 1, 1};
  P r = scaled(a, 5);
  if (r.st != 1 || r.deg != 2 || r.m != 5 || r.rng != 0 || r.lo != 0 || r.hi != 0 || r.tog != 0) return 1;
  r = scaled(a, 12);
  if (r.m != 9) return 2;
  r = scaled(b, 5);
  if (r.st != 2 || r.m != 9 || r.lo != 3 || r.hi != 4 || r.rng != 1) return 3;
  r = scaled(c, 5);
  if (r.st != 1 || r.m != 9 || r.tog != 1 || r.lo != 3) return 4;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// A sum of bytes that lives past its block, read by unsigned comparisons in two blocks and by an
// extension: it is extended once, in its own register at the first reader in its block, and the readers
// after take it as it is. arm64 has one `uxtb` (53001C00 under the registers); x86-64 compiles it too. It
// gives the C results.
@test
fn a_narrow_value_in_its_register_is_extended_once() {
    let lir = M"(lir ptr 8
sym @cls fn global
fn @cls
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i8 v0 align 0
  v2 = load.i8 v0+1 align 0
  v3 = add.i8 v1, v2
  v4 = iconst.i8 7
  v5 = icmp.ult v3, v4
  br v5, b1, b2
b1:
  v6 = iconst.i8 3
  v7 = icmp.ugt v3, v6
  br v7, b3, b2
b2:
  v8 = iconst.i64 100
  ret v8
b3:
  v9 = zext.i64 v3
  ret v9
)";
    let mut obj = Vector::<u8>::new();
    let a64 = tgt::axis_index("aarch64", true);
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("linux", false), x64, 0, &mut obj), "the Linux x86-64 object");
    assert(object_of(lir, tgt::axis_index("windows", false), x64, 0, &mut obj), "the Windows object");
    assert(object_of(lir, tgt::axis_index("linux", false), a64, 0, &mut obj), "the Linux arm64 object");
    let mut ext: u32 = 0;
    let mut at: usize = 0;
    while at + 4 <= obj.len() {
        let w = obj[at] as u32 | obj[at + 1] as u32 << 8 | obj[at + 2] as u32 << 16 | obj[at + 3] as u32 << 24;
        ext += ((w & 0xFFFFFC00) == 0x53001C00) as u32;
        at += 4;
    }
    assert_eq(ext, 1);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int64_t cls(const uint8_t *);
int main(void) {
  uint8_t a[2] = {2, 3}, b[2] = {1, 1}, c[2] = {200, 61}, d[2] = {250, 4};
  if (cls(a) != 5) return 1;
  if (cls(b) != 100) return 2;
  if (cls(c) != 5) return 3;
  if (cls(d) != 100) return 4;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// A loop that steps a pointer and sums into accumulators holds each of them in one register around the
// back edge: the step and the sum write over the value they replace (`lv::over_inst`, `lv::Live.three`).
// arm64 then steps the pointer in its last access (a post-indexed `ldp` and `ldrb`) and accumulates in
// place (`uadalp` over the accumulator): each accumulator initializes with `movi #0` directly on the
// entry edge, leaving zero vector copies.
// `@u8sum` sums bytes: 32 at a time, then one at a time; it compiles for every native target.
@test
fn a_loops_pointer_and_accumulators_keep_their_registers() {
    let lir = M"(lir ptr 8
sym @u8sum fn global
fn @u8sum
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 -32
  v3 = and.i64 v1, v2
  v4 = iconst.i64 0
  v5 = iconst.i32 0
  v6 = ptradd v0, v1 * 1
  v7 = icmp.ne v3, v4
  br v7, b1, b4(v0, v5)
b1:
  v8 = wconst.v4i32 0x0, 0x0
  v9 = ptradd v0, v3 * 1
  jmp b2(v8, v8, v0)
b2(v10: v4i32, v11: v4i32, v12: ptr):
  v13 = load.v16i8 v12 align 0
  v14 = load.v16i8 v12+16 align 0
  v15 = vsumw.v4i32 v10, v13
  v16 = vsumw.v4i32 v11, v14
  v17 = ptradd v12+32
  v18 = icmp.ult v17, v9
  br v18, b2(v15, v16, v17), b3
b3:
  v19 = add.v4i32 v15, v16
  v20 = vop.reduce_add.i32 (v19)
  jmp b4(v9, v20)
b4(v21: ptr, v22: i32):
  v23 = icmp.ult v21, v6
  br v23, b5(v21, v22), b6(v22)
b5(v24: ptr, v25: i32):
  v26 = load.i8 v24 align 0
  v27 = zext.i32 v26
  v28 = add.i32 v25, v27
  v29 = ptradd v24+1
  v30 = icmp.ult v29, v6
  br v30, b5(v29, v28), b6(v28)
b6(v31: i32):
  ret v31
)";
    let mut obj = Vector::<u8>::new();
    let a64 = tgt::axis_index("aarch64", true);
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("linux", false), x64, 0, &mut obj), "the Linux x86-64 object");
    assert(object_of(lir, tgt::axis_index("windows", false), x64, 0, &mut obj), "the Windows object");
    assert(object_of(lir, tgt::axis_index("linux", false), a64, 0, &mut obj), "the Linux arm64 object");
    // LDP post-indexed; LDRB post-indexed; ORR Vd.16B, Vn.16B, Vn.16B (a vector copy); MOVI Vd.16B, #0.
    let pairs = a64_words(&obj, 0xFFC00000, 0xACC00000);
    let bytes = a64_words(&obj, 0xFFE00C00, 0x38400400);
    let copies = a64_words(&obj, 0xFFE0FC00, 0x4EA01C00);
    let zeros = a64_words(&obj, 0xFFFFFFE0, 0x4F00E400);
    assert_eq(pairs, 1);
    assert_eq(bytes, 1);
    assert_eq(copies, 0);
    assert_eq(zeros, 2);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int32_t u8sum(const uint8_t *, int64_t);
int main(void) {
  static uint8_t a[1000];
  static const int64_t ns[6] = {0, 5, 32, 77, 96, 1000};
  for (int i = 0; i < 1000; i++) a[i] = (uint8_t)(i * 7 + 3);
  for (int k = 0; k < 6; k++) {
    int32_t want = 0;
    for (int64_t i = 0; i < ns[k]; i++) want += a[i];
    if (u8sum(a, ns[k]) != want) return k + 1;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// Values stay in the registers they are in. `@slsum`: the parts of a slice passed in registers, which the
// entry's loads take, stay there (`lv::Live.part_in`), and nothing is stored. `@keep`: a cast of a pointer
// that ends there takes its register, though the plan held it (no other value of the plan takes it in the
// block: `lv::Live.solo`); the second load of the pair moves to the result register, which the address
// that ended there leaves without a store. `@dm`: the sum is made in the result register, which a
// parameter that ended before held. `@ix`: an indexed pointer sum that lives on takes the register of an
// operand that ends there. arm64 then copies three registers: the loop's stepped pointer, read after its
// step, and the sum into the result register (`@slsum`); the loaded word into it (`@keep`).
@test
fn values_stay_in_the_registers_they_are_in() {
    let lir = M"(lir ptr 8
sym @slsum fn global
sym @keep fn global
sym @dm fn global
sym @ix fn global
fn @slsum
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0) -> i32
b0(v0: ptr):
  v1 = load.ptr v0 align 0
  v2 = load.i64 v0+8 align 0
  v3 = iconst.i32 0
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = icmp.eq v2, v4
  br v6, b3, b1(v1, v2, v3)
b1(v7: ptr, v8: i64, v9: i32):
  v10 = ptradd v7+4
  v11 = sub.i64 v8, v5
  v12 = load.i32 v7 align 2
  v13 = add.i32 v9, v12
  v14 = icmp.eq v11, v4
  br v14, b2(v13), b1(v10, v11, v13)
b2(v15: i32):
  ret v15
b3:
  ret v3
fn @keep
  sig (ptr, ptr) -> i64
b0(v0: ptr, v1: ptr):
  v2 = load.ptr v0 align 3
  v3 = load.i64 v0+8 align 3
  v4 = iconst.i64 0
  v5 = icmp.ne v3, v4
  br v5, b1, b2
b1:
  v6 = ptrtoint.i64 v2
  store v6, v1 align 3
  ret v3
b2:
  ret v4
fn @dm
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = icmp.eq v1, v2
  br v3, b2, b1
b1:
  v4 = udiv.i32 v0, v1
  v5 = urem.i32 v0, v1
  v6 = add.i32 v4, v5
  ret v6
b2:
  ret v2
fn @ix
  sig (ptr, i64) -> ptr
b0(v0: ptr, v1: i64):
  v2 = ptradd v0, v1 * 8
  jmp b1
b1:
  ret v2
)";
    let mut obj = Vector::<u8>::new();
    let a64 = tgt::axis_index("aarch64", true);
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("linux", false), x64, 0, &mut obj), "the Linux x86-64 object");
    assert(object_of(lir, tgt::axis_index("windows", false), x64, 0, &mut obj), "the Windows object");
    assert(object_of(lir, tgt::axis_index("linux", false), a64, 0, &mut obj), "the Linux arm64 object");
    // ORR Xd/Wd, zr, Xm/Wm (a register copy); STR Xt, [sp, #imm].
    let copies = a64_words(&obj, 0x7FE0FFE0, 0x2A0003E0);
    let stores = a64_words(&obj, 0xFFC003E0, 0xF90003E0);
    assert(copies <= 3, "at most 3 register copies");
    assert_eq(stores, 0);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
struct sl { const int32_t *p; int64_t n; };
int32_t slsum(struct sl);
int64_t keep(void **, uint64_t *);
int32_t dm(uint32_t, uint32_t);
const int64_t *ix(const int64_t *, int64_t);
int main(void) {
  static const int32_t w[5] = {3, 5, 7, 11, 13};
  struct sl s = {w, 5}, e = {w, 0};
  if (slsum(s) != 39 || slsum(e) != 0) return 1;
  void *q[2] = {(void *)w, (void *)(uintptr_t)9};
  uint64_t out = 0;
  if (keep(q, &out) != 9 || out != (uint64_t)(uintptr_t)w) return 2;
  q[1] = 0;
  out = 1;
  if (keep(q, &out) != 0 || out != 1) return 3;
  if (dm(47, 5) != 11 || dm(47, 0) != 0) return 4;
  static const int64_t v[3] = {4, 0, 21};
  if (ix(v, 2) != v + 2 || ix(v + 1, 0) != v + 1) return 5;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// A reference to an element of one of two tables, made on each side of a branch and read past it: the
// indexed address is made in the register of the block parameter that takes its reference, which a value
// read on both sides held before (no read of it is left on that side), and the 32-bit index is extended
// and multiplied by the element size in the one sum (arm64: `umaddl`). arm64 copies no register.
@test
fn a_reference_to_an_element_is_made_in_its_register() {
    let lir = M"(lir ptr 8
sym @elt fn global
fn @elt
  sig (ptr, i32, i32) -> i64
b0(v0: ptr, v1: i32, v2: i32):
  v3 = load.ptr v0 align 3
  v4 = zext.i64 v1
  v5 = icmp.ult v1, v2
  br v5, b1, b2
b1:
  v6 = load.ptr v3 align 3
  v7 = ptradd v6, v4 * 24
  v8 = ptradd v7 nonnull
  jmp b3(v8)
b2:
  v9 = load.ptr v3+8 align 3
  v10 = ptradd v9, v4 * 24
  v11 = ptradd v10 nonnull
  jmp b3(v11)
b3(v12: ptr):
  v13 = load.i64 v12+8 align 3
  ret v13
)";
    let mut obj = Vector::<u8>::new();
    let a64 = tgt::axis_index("aarch64", true);
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("linux", false), x64, 0, &mut obj), "the Linux x86-64 object");
    assert(object_of(lir, tgt::axis_index("windows", false), x64, 0, &mut obj), "the Windows object");
    assert(object_of(lir, tgt::axis_index("linux", false), a64, 0, &mut obj), "the Linux arm64 object");
    // ORR Xd/Wd, zr, Xm/Wm (a register copy); UMADDL.
    assert_eq(a64_words(&obj, 0x7FE0FFE0, 0x2A0003E0), 0);
    assert_eq(a64_words(&obj, 0xFFE08000, 0x9BA00000), 2);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
struct e { int64_t a, b, c; };
struct t { const struct e *lo, *hi; };
int64_t elt(const struct t *const *, uint32_t, uint32_t);
int main(void) {
  static const struct e lo[3] = {{1, 2, 3}, {4, 5, 6}, {7, 8, 9}};
  static const struct e hi[3] = {{10, 20, 30}, {40, 50, 60}, {70, 80, 90}};
  static const struct t t = {lo, hi};
  const struct t *p = &t;
  if (elt(&p, 0, 3) != 2 || elt(&p, 2, 3) != 8) return 1;
  if (elt(&p, 1, 1) != 50 || elt(&p, 2, 0) != 80) return 2;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// A conversion that keeps its operand's bits (a truncation, a pointer made an integer, a zero extension of
// a load) reads its operand's register: no copy, also when the operand lives on. A truncation's reader
// ignores the bits above it and a zero extension's reads zeros there, past calls too, where the value
// waits in a callee-saved register or in its home. The functions give the C results on the host.
@test
fn a_conversion_reads_its_operands_register() {
    let views = M"(fn @views
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = load.i32 v0 align 2
  v3 = zext.i64 v2
  v4 = trunc.i32 v1
  v5 = add.i32 v4, v2
  v6 = zext.i64 v5
  v7 = add.i64 v6, v3
  v8 = add.i64 v7, v1
  v9 = ptrtoint.i64 v0
  v10 = add.i64 v8, v9
  v11 = load.i64 v0+8 align 3
  v12 = add.i64 v10, v11
  ret v12
)";
    let one = format("lir ptr 8\nsym @views fn global\n{}", views);
    let linux = tgt::axis_index("linux", false);
    let mut o = Vector::<u8>::new();
    assert(object_of(&one, linux, tgt::axis_index("aarch64", true), 0, &mut o), "the arm64 object");
    // No `mov xd, xm` and no `mov wd, wm`.
    assert_eq(elf_text_count(&o, 0xFFE0FFE0, 0xAA0003E0), 0);
    assert_eq(elf_text_count(&o, 0xFFE0FFE0, 0x2A0003E0), 0);
    let mut x = Vector::<u8>::new();
    assert(object_of(&one, linux, tgt::axis_index("x86_64", true), 0, &mut x), "the x86-64 object");
    // `mov ecx, [rdi]; lea eax, [rsi + rcx]`: the sum reads the parameter's low half and the load.
    // `add rax, rdi`: the pointer's register is the integer's, with zero GP copies.
    let sum: [u8; 5] = [0x8B, 0x0F, 0x8D, 0x04, 0x0E];
    let ptr: [u8; 3] = [0x48, 0x01, 0xF8];
    assert(holds(&x, sum[0..5]) && holds(&x, ptr[0..3]), "x86-64: the operands' registers");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let past = M"(fn @past
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = load.i32 v0 align 2
  v3 = zext.i64 v2
  v4 = trunc.i32 v1
  v5 = call.i64 @leaf(v1) : (i64) -> i64
  v6 = zext.i64 v4
  v7 = add.i64 v5, v6
  v8 = add.i64 v7, v3
  v9 = trunc.i8 v1
  v10 = zext.i64 v9
  v11 = add.i64 v8, v10
  v12 = call.i64 @leaf(v11) : (i64) -> i64
  v13 = add.i64 v12, v3
  v14 = load.i8 v0 align 0
  v15 = zext.i64 v14
  v16 = add.i64 v13, v15
  v17 = trunc.i16 v1
  v18 = zext.i64 v17
  v19 = add.i64 v16, v18
  v20 = call.i64 @leaf(v19) : (i64) -> i64
  v21 = zext.i32 v14
  v22 = zext.i64 v21
  v23 = add.i64 v20, v22
  v24 = add.i64 v23, v1
  ret v24
)";
    let lir = format("lir ptr 8\nsym @views fn global\nsym @past fn global\nsym @leaf fn global ext\n{}{}", views, past);
    let drv = M"(#include <stdint.h>
uint64_t views(void *, uint64_t);
uint64_t past(void *, uint64_t);
uint64_t leaf(uint64_t x) { return x * 3 + 1; }
int main(void) {
  uint64_t m[2] = {UINT64_C(0xFFFFFFF0FFFFFFF5), 7};
  uint64_t n = UINT64_C(0xFFFFFFFF80000081);
  uint32_t w = (uint32_t)m[0];
  uint8_t c = (uint8_t)m[0];
  if (views(m, n) != (uint64_t)(uint32_t)((uint32_t)n + w) + w + n + (uint64_t)(uintptr_t)m + m[1]) return 1;
  uint64_t a = leaf(n) + (uint32_t)n + w + (uint8_t)n;
  uint64_t b = leaf(a) + w + c + (uint16_t)n;
  if (past(m, n) != leaf(b) + c + n) return 2;
  return 0;
}
)";
    assert_eq(run_native(&lir, drv), 0);
}

// A loop's accumulators that step through intrinsics keep their registers. arm64: a `vbslq` whose mask
// lives on writes its result over the operand that ends there (`bif`, `bit`), and the minimum that operand
// is, made in a register of its own, takes the accumulator's (`chain_home`): the loop copies no vector
// register. x86-64: a result made in a register of its own that the next intrinsic writes the step over
// takes the accumulator's too. Both give the C results.
@test
fn accumulators_stepped_through_intrinsics_keep_their_registers() {
    let a64 = M"(lir ptr 8
sym @vmaxq_f32 fn global
sym @vceqq_f32 fn global
sym @vminnmq_f32 fn global
sym @vmaxnmq_f32 fn global
sym @vbslq_f32 fn global
sym @mm fn global
fn @mm
  sig (ptr, i64, ptr) -> void
b0(v0: ptr, v1: i64, v2: ptr):
  v3 = iconst.i64 0
  v4 = iconst.i64 4
  v5 = load.v4f32 v2 align 0
  v6 = load.v4f32 v2+16 align 0
  jmp b1(v3, v5, v6)
b1(v7: i64, v8: v4f32, v9: v4f32):
  v10 = ptradd v0, v7 * 4
  v11 = load.v4f32 v10 align 0
  v12 = call.v4f32 @vmaxq_f32(v8, v8) : (v4f32, v4f32) -> v4f32
  v13 = call.v4i32 @vceqq_f32(v11, v11) : (v4f32, v4f32) -> v4i32
  v14 = call.v4f32 @vminnmq_f32(v12, v11) : (v4f32, v4f32) -> v4f32
  v15 = call.v4f32 @vbslq_f32(v13, v14, v12) : (v4i32, v4f32, v4f32) -> v4f32
  v16 = call.v4f32 @vmaxq_f32(v9, v9) : (v4f32, v4f32) -> v4f32
  v17 = call.v4f32 @vmaxnmq_f32(v16, v11) : (v4f32, v4f32) -> v4f32
  v18 = call.v4f32 @vbslq_f32(v13, v17, v16) : (v4i32, v4f32, v4f32) -> v4f32
  v19 = add.i64 v7, v4
  v20 = icmp.ult v19, v1
  br v20, b1(v19, v15, v18), b2(v15, v18)
b2(v21: v4f32, v22: v4f32):
  store v21, v2 align 0
  store v22, v2+16 align 0
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(a64, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj), "the object");
    // Vector register copies (`mov vd.16b, vn.16b`: ORR of a register with itself).
    let mut copies: u32 = 0;
    for r in 0..32u32 {
        copies += elf_text_count(&obj, 0xFFFFFFE0, 0x4EA01C00 | r << 16 | r << 5);
    }
    assert_eq(copies, 0);
    // `bif` (6EE01C00) for both selects, no `bsl` (6E601C00).
    assert_eq(elf_text_count(&obj, 0xFFE0FC00, 0x6EE01C00), 2);
    assert_eq(elf_text_count(&obj, 0xFFE0FC00, 0x6E601C00), 0);
    let x64 = M"(lir ptr 8
sym @_mm_min_ps fn global
sym @_mm_max_ps fn global
sym @_mm_add_ps fn global
sym @_mm_sub_ps fn global
sym @mm fn global
fn @mm
  sig (ptr, i64, ptr) -> void
b0(v0: ptr, v1: i64, v2: ptr):
  v3 = iconst.i64 0
  v4 = iconst.i64 4
  v5 = load.v4f32 v2 align 0
  v6 = load.v4f32 v2+16 align 0
  jmp b1(v3, v5, v6)
b1(v7: i64, v8: v4f32, v9: v4f32):
  v10 = ptradd v0, v7 * 4
  v11 = load.v4f32 v10 align 0
  v12 = call.v4f32 @_mm_min_ps(v11, v8) : (v4f32, v4f32) -> v4f32
  v13 = call.v4f32 @_mm_add_ps(v12, v11) : (v4f32, v4f32) -> v4f32
  v14 = call.v4f32 @_mm_max_ps(v11, v9) : (v4f32, v4f32) -> v4f32
  v15 = call.v4f32 @_mm_sub_ps(v14, v11) : (v4f32, v4f32) -> v4f32
  v16 = add.i64 v7, v4
  v17 = icmp.ult v16, v1
  br v17, b1(v16, v13, v15), b2(v13, v15)
b2(v18: v4f32, v19: v4f32):
  store v18, v2 align 0
  store v19, v2+16 align 0
  ret
)";
    assert(object_of(x64, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    let drv = M"(#include <math.h>
#include <string.h>
void mm(const float *, long, float *);
int main(void) {
  float x[16], acc[8], lo[4], hi[4];
  for (int k = 0; k < 16; k++) x[k] = (float)((k * 37) % 23) - 11.0f;
  for (int k = 0; k < 4; k++) { acc[k] = lo[k] = 100.0f; acc[4 + k] = hi[k] = -100.0f; }
  mm(x, 16, acc);
  for (int k = 0; k < 16; k++) {
#if defined(__aarch64__)
    lo[k % 4] = fminf(lo[k % 4], x[k]);
    hi[k % 4] = fmaxf(hi[k % 4], x[k]);
#else
    lo[k % 4] = (x[k] < lo[k % 4] ? x[k] : lo[k % 4]) + x[k];
    hi[k % 4] = (x[k] > hi[k % 4] ? x[k] : hi[k % 4]) - x[k];
#endif
  }
  return memcmp(acc, lo, 16) != 0 ? 1 : memcmp(acc + 4, hi, 16) != 0 ? 2 : 0;
}
)";
    if cli::has_cc() && tgt::host_isa() == tgt::axis_index("aarch64", true) {
        assert_eq(run_native(a64, drv), 0);
    }
    if cli::has_cc() && tgt::host_isa() == tgt::axis_index("x86_64", true) {
        assert_eq(run_native(x64, drv), 0);
    }
}

// An intrinsic's template reads a constant argument as an immediate of its instructions: no general
// register takes it, and the intrinsic writes vector registers alone. x86-64, in a body of 32-byte
// registers (`Body.cpu`): the templates compute in ymm registers (VROUNDPS with its immediate), the sum by
// halves takes the upper half first (VEXTRACTF128), and the body has no frame. arm64: a store's template
// reads its vector where it is (no copy to v0), and a general temporary of a loop claims no callee-saved
// vector register (no d8 and d9 pair in the prologue). Both give the C results.
@test
fn intrinsics_take_immediates_and_registers_as_they_are() {
    let x64 = M"(lir ptr 8
sym @_mm256_andnot_ps fn global
sym @_mm256_round_ps fn global
sym @_mm256_min_ps fn global
sym @roots fn global
fn @roots
  sig (ptr, i64, ptr) -> f32
  cpu 32 917504 9 1028 0 319 1
b0(v0: ptr, v1: i64, v2: ptr):
  v3 = iconst.i64 0
  v4 = iconst.i64 8
  v5 = fconst.f32 0x80000000
  v6 = splat.v8f32 v5
  v7 = fconst.f32 0x0
  v8 = splat.v8f32 v7
  v9 = iconst.i32 9
  jmp b1(v3, v8)
b1(v10: i64, v11: v8f32):
  v12 = ptradd v0, v10 * 4
  v13 = load.v8f32 v12 align 0
  v14 = call.v8f32 @_mm256_andnot_ps(v6, v13) : (v8f32, v8f32) -> v8f32
  v15 = call.v8f32 @_mm256_round_ps(v14, v9) : (v8f32, i32) -> v8f32
  v16 = call.v8f32 @_mm256_min_ps(v15, v13) : (v8f32, v8f32) -> v8f32
  v17 = fadd.v8f32 v11, v16
  v18 = ptradd v2, v10 * 4
  store v15, v18 align 0
  v19 = add.i64 v10, v4
  v20 = icmp.ult v19, v1
  br v20, b1(v19, v17), b2(v17)
b2(v21: v8f32):
  v22 = vop.reduce_add_tree.f32 (v21)
  ret v22
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(x64, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    assert(holds_vex3(&obj, 0x08, 9), "vroundps with its immediate");
    assert(holds_vex3(&obj, 0x19, 1), "vextractf128");
    // `mov $9, %edi`; `sub $n, %rsp`.
    let imm: [u8; 5] = [0xBF, 9, 0, 0, 0];
    let frame: [u8; 3] = [0x48, 0x83, 0xEC];
    assert(!holds(&obj, imm[0..5]), "the immediate in no register");
    assert(!holds(&obj, frame[0..3]), "no frame");
    let a64 = M"(lir ptr 8
sym @vst1q_lane_f32 fn global
sym @lanes fn global
fn @lanes
  sig (ptr, ptr, i64) -> i64
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i32 2
  v5 = iconst.i64 4
  jmp b1(v3, v3)
b1(v6: i64, v7: i64):
  v8 = ptradd v1, v6 * 4
  v9 = load.v4f32 v8 align 0
  v10 = ptradd v0, v6 * 4
  call @vst1q_lane_f32(v10, v9, v4) : (ptr, v4f32, i32) -> void
  v11 = add.i64 v7, v6
  v12 = add.i64 v6, v5
  v13 = icmp.ult v12, v2
  br v13, b1(v12, v11), b2(v11)
b2(v14: i64):
  ret v14
)";
    assert(object_of(a64, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj), "the object");
    // `st1 { v.s }[2], [x]` once; no `mov w1, #2`, no `mov v0.16b, vn.16b`, no `stp d9, d8, [sp, #-16]!`.
    assert_eq(elf_text_count(&obj, 0xFFFFFC00, 0x4D008000), 1);
    assert_eq(elf_text_count(&obj, 0xFFFFFFFF, 0x52800041), 0);
    let mut copies: u32 = 0;
    for r in 1..32u32 {
        copies += elf_text_count(&obj, 0xFFFFFFFF, 0x4EA01C00 | r << 16 | r << 5);
    }
    assert_eq(copies, 0);
    assert_eq(elf_text_count(&obj, 0xFFFFFFFF, 0x6DBF23E9), 0);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <math.h>
#include <string.h>
float roots(const float *, long, float *);
long lanes(float *, const float *, long);
int main(void) {
  float x[24], o[24], w[24], acc[8], y[16], z[16];
  for (int k = 0; k < 24; k++) x[k] = (float)((k * 37) % 23) * 0.75f - 8.0f;
  for (int k = 0; k < 8; k++) acc[k] = 0.0f;
  for (int k = 0; k < 24; k++) {
    w[k] = floorf(fabsf(x[k]));
    acc[k % 8] += w[k] < x[k] ? w[k] : x[k];
  }
  for (int h = 4; h != 0; h /= 2)
    for (int j = 0; j < h; j++) acc[j] += acc[j + h];
#if defined(__x86_64__)
  if (roots(x, 24, o) != acc[0] || memcmp(o, w, sizeof o) != 0) return 1;
#else
  for (int k = 0; k < 16; k++) { y[k] = -1.0f; z[k] = k % 4 == 0 ? x[k + 2] : -1.0f; }
  if (lanes(y, x, 16) != 0 + 4 + 8 + 12 || memcmp(y, z, sizeof y) != 0) return 2;
#endif
  return 0;
}
)";
    if tgt::host_isa() == tgt::axis_index("aarch64", true) {
        assert_eq(run_native(a64, drv), 0);
    }
    assert_eq(run_x64_feature(x64, drv, "avx2", 0), 0);
}

// Under Microsoft x64, an intrinsic's result that lives on takes a register its template does not name:
// when that is one of the callee-saved xmm6..xmm13, the prologue saves it (MOVDQU to the stack).
@test
fn a_template_result_in_a_callee_saved_register_is_saved() {
    let lir = M"(lir ptr 8
sym @_mm_add_ps fn global
sym @_mm_mul_ps fn global
sym @_mm_sub_ps fn global
sym @_mm_min_ps fn global
sym @_mm_max_ps fn global
sym @k fn global
fn @k
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v4f32 v0 align 0
  v3 = load.v4f32 v0+16 align 0
  v4 = call.v4f32 @_mm_add_ps(v2, v3) : (v4f32, v4f32) -> v4f32
  v5 = call.v4f32 @_mm_mul_ps(v2, v3) : (v4f32, v4f32) -> v4f32
  v6 = call.v4f32 @_mm_sub_ps(v2, v3) : (v4f32, v4f32) -> v4f32
  v7 = call.v4f32 @_mm_min_ps(v2, v3) : (v4f32, v4f32) -> v4f32
  v8 = call.v4f32 @_mm_max_ps(v2, v3) : (v4f32, v4f32) -> v4f32
  v9 = call.v4f32 @_mm_sub_ps(v3, v2) : (v4f32, v4f32) -> v4f32
  v10 = call.v4f32 @_mm_add_ps(v2, v2) : (v4f32, v4f32) -> v4f32
  v11 = call.v4f32 @_mm_add_ps(v4, v5) : (v4f32, v4f32) -> v4f32
  v12 = call.v4f32 @_mm_add_ps(v6, v7) : (v4f32, v4f32) -> v4f32
  v13 = call.v4f32 @_mm_add_ps(v9, v10) : (v4f32, v4f32) -> v4f32
  v14 = call.v4f32 @_mm_add_ps(v8, v11) : (v4f32, v4f32) -> v4f32
  v15 = call.v4f32 @_mm_add_ps(v12, v13) : (v4f32, v4f32) -> v4f32
  v16 = call.v4f32 @_mm_add_ps(v15, v14) : (v4f32, v4f32) -> v4f32
  store v16, v1 align 0
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("windows", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the object",
    );
    // Each of xmm6..xmm13 a ModRM names as a register operand (mod 3) of a packed-single operation
    // (0F 28 MOVAPS, 0F 58 ADDPS, 0F 59 MULPS, 0F 5C SUBPS, 0F 5D MINPS, 0F 5F MAXPS; REX for xmm8 and up)
    // has its MOVDQU to the stack (F3 [REX] 0F 7F, ModRM of the register with a SIB byte of rsp).
    let mut used: u32 = 0;
    let mut saved: u32 = 0;
    for i in 1..obj.len() - 5 {
        let op = obj[i + 1];
        if obj[i] == 0x0F && (op == 0x28 || op == 0x58 || op == 0x59 || op == 0x5C || op == 0x5D || op == 0x5F) && obj[i + 2] >= 0xC0 {
            let rex = if (obj[i - 1] & 0xF0) == 0x40 {
                obj[i - 1]
            } else {
                0u8
            };
            let r = (obj[i + 2] >> 3 & 7) as u32 + (rex >> 2 & 1) as u32 * 8;
            let m = (obj[i + 2] & 7) as u32 + (rex & 1) as u32 * 8;
            used |= 1u32 << r | 1u32 << m;
        }
        if obj[i] == 0x0F && op == 0x7F && (obj[i + 2] & 7) == 4 && obj[i + 2] < 0xC0 && obj[i + 3] == 0x24 {
            let rex = if (obj[i - 1] & 0xF0) == 0x40 {
                obj[i - 1]
            } else {
                0u8
            };
            let f3 = obj[i - 1] == 0xF3 || rex != 0 && i >= 2 && obj[i - 2] == 0xF3;
            if f3 {
                saved |= 1u32 << (obj[i + 2] >> 3 & 7) as u32 + (rex >> 2 & 1) as u32 * 8;
            }
        }
    }
    assert((used & 0x3FC0) != 0, "a callee-saved register holds a result");
    assert_eq(used & 0x3FC0 & ~saved, 0);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <string.h>
void k(const float *, float *);
int main(void) {
  float x[8], o[4], w[4];
  for (int i = 0; i < 8; i++) x[i] = (float)((i * 5) % 7) - 2.5f;
  k(x, o);
  for (int i = 0; i < 4; i++) {
    float a = x[i], b = x[4 + i];
    w[i] = (((a - b) + (a < b ? a : b)) + ((b - a) + (a + a))) + ((a > b ? a : b) + ((a + b) + (a * b)));
  }
  return memcmp(o, w, sizeof o) != 0;
}
)";
    if tgt::host_isa() == tgt::axis_index("x86_64", true) {
        assert_eq(run_native(lir, drv), 0);
    }
}

// A body compiled for more processor features than the build's (`Body.cpu`, the text's `cpu` line: a
// run-time copy of vector code, a `@target_feature` function) computes with its own registers and
// instructions: x86-64 holds its 32-byte vectors in ymm registers (VADDPS, VZEROUPPER before it returns)
// beside a body of the build's features, which adds 16-byte parts (ADDPS).
@test
fn a_body_for_more_features_computes_in_its_own_registers() {
    let lir = M"(lir ptr 8
sym @wide fn global
sym @base fn global
fn @wide
  sig (ptr, ptr) -> void
  cpu 32 917504 9 1028 0 319 1
b0(v0: ptr, v1: ptr):
  v2 = load.v8f32 v0 align 0
  v3 = load.v8f32 v1 align 0
  v4 = fadd.v8f32 v2, v3
  v5 = fmul.v8f32 v4, v2
  store v5, v1 align 0
  ret
fn @base
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v4f32 v0 align 0
  v3 = load.v4f32 v1 align 0
  v4 = fadd.v4f32 v2, v3
  v5 = fmul.v4f32 v4, v2
  store v5, v1 align 0
  v6 = load.v4f32 v0+16 align 0
  v7 = load.v4f32 v1+16 align 0
  v8 = fadd.v4f32 v6, v7
  v9 = fmul.v4f32 v8, v6
  store v9, v1+16 align 0
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    // VEX's two-byte form with the 256-bit length (bit 2 of its second byte) and opcode 58; the legacy
    // ADDPS (0F 58) not after a VEX prefix.
    let mut wide: u32 = 0;
    let mut parts: u32 = 0;
    for x in 2..obj.len() - 2 {
        wide += (obj[x] == 0xC5 && (obj[x + 1] & 4) != 0 && obj[x + 2] == 0x58) as u32;
        parts += (obj[x] == 0x0F && obj[x + 1] == 0x58 && obj[x - 1] != 0xC5 && obj[x - 2] != 0xC5 && obj[x - 2] != 0xC4) as u32;
    }
    assert_eq(wide, 1);
    assert_eq(parts, 2);
    let zu: [u8; 3] = [0xC5, 0xF8, 0x77];
    assert(holds(&obj, zu[0..3]), "vzeroupper");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <string.h>
void wide(const float *, float *);
void base(const float *, float *);
int main(void) {
  float x[8], y[8], z[8];
  for (int k = 0; k < 8; k++) {
    x[k] = (float)(k * 5 % 7) - 3.0f;
    y[k] = z[k] = (float)(k * 3 % 5) - 2.0f;
  }
  wide(x, y);
  base(x, z);
  return memcmp(y, z, 32) != 0;
}
)";
    assert_eq(run_x64_feature(lir, drv, "avx2", 0), 0);
}

// x86-64: an intrinsic's argument that a register holds stays there when that register is the name of
// another argument which itself stays in its own register. Under Microsoft x64 `@mm`'s loads take xmm0,
// xmm1 and xmm2: the minimum reads its first argument in xmm1, the template's name of its second, and
// writes over it, so the body holds no move between vector registers. It gives the C result.
@test
fn an_intrinsic_argument_stays_in_another_arguments_name() {
    let lir = M"(lir ptr 8
sym @_mm_min_epu8 fn global
sym @_mm_max_epu8 fn global
sym @mm fn global
fn @mm
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v2i64 v0 align 0
  v3 = load.v2i64 v0+16 align 0
  v4 = load.v2i64 v0+32 align 0
  v5 = call.v2i64 @_mm_min_epu8(v3, v4) : (v2i64, v2i64) -> v2i64
  v6 = call.v2i64 @_mm_max_epu8(v2, v5) : (v2i64, v2i64) -> v2i64
  store v6, v1 align 0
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
    let drv = M"(#include <stdint.h>
void mm(const uint8_t *, uint8_t *);
int main(void) {
  uint8_t in[48], out[16];
  for (int k = 0; k < 48; k++) in[k] = (uint8_t)(k * 37 + 11);
  mm(in, out);
  for (int k = 0; k < 16; k++) {
    uint8_t m = in[16 + k] < in[32 + k] ? in[16 + k] : in[32 + k];
    if (out[k] != (in[k] > m ? in[k] : m)) return 1 + k;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// x86-64: outside a loop, a temporary takes a callee-saved register the body saves already and that holds
// nothing, before a value moves to its slot. `@g`'s loop holds one of its sums in rbx (the arguments and
// the other loop values hold the caller-saved registers); after the loop the third address goes there,
// and one value alone moves to the stack and back (the sum, for a comparison's byte register). It gives
// the C results.
@test
fn x64_temporaries_after_a_loop_take_its_saved_registers() {
    let lir = M"(lir ptr 8
sym @g fn global
fn @g
  sig (ptr, ptr, ptr, i64) -> i64
b0(v0: ptr, v1: ptr, v2: ptr, v3: i64):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  jmp b1(v4, v4, v4, v4)
b1(v6: i64, v7: i64, v8: i64, v9: i64):
  v10 = ptradd v0, v6 * 8
  v11 = load.i64 v10 align 3
  v12 = add.i64 v7, v11
  v13 = ptradd v1, v6 * 8
  v14 = load.i64 v13 align 3
  v15 = add.i64 v8, v14
  v16 = ptradd v2, v6 * 8
  v17 = load.i64 v16 align 3
  v18 = add.i64 v9, v17
  v19 = add.i64 v6, v5
  v20 = icmp.ult v19, v3
  br v20, b1(v19, v12, v15, v18), b2(v12, v15, v18)
b2(v21: i64, v22: i64, v23: i64):
  v24 = add.i64 v21, v22
  v25 = add.i64 v24, v23
  v26 = ptradd v0, v3 * 1
  v27 = ptradd v1, v3 * 1
  v28 = ptradd v2, v3 * 1
  v29 = icmp.ule v26, v27
  v30 = icmp.ule v27, v28
  v31 = icmp.ule v28, v26
  v32 = or.i8 v29, v30
  v33 = and.i8 v32, v31
  v34 = zext.i64 v33
  v35 = add.i64 v25, v34
  v36 = load.i64 v0 align 3
  v37 = add.i64 v35, v36
  v38 = load.i64 v1 align 3
  v39 = add.i64 v37, v38
  v40 = load.i64 v2 align 3
  v41 = add.i64 v39, v40
  v42 = add.i64 v41, v3
  ret v42
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    // `mov` between a general register and a slot (89 or 8B, the operand at rsp: a SIB byte 24).
    let mut slots: u32 = 0;
    for i in 0..obj.len() - 2 {
        slots += ((obj[i] == 0x89 || obj[i] == 0x8B) && obj[i + 1] < 0xC0 && (obj[i + 1] & 7) == 4 && obj[i + 2] == 0x24) as u32;
    }
    assert(slots <= 2, "one value moves to its slot and back");
    if !cli::has_cc() || tgt::host_isa() != tgt::axis_index("x86_64", true) {
        return; // a C driver links it, on a host that runs it
    }
    let drv = M"(#include <stdint.h>
int64_t g(const int64_t *, const int64_t *, const int64_t *, int64_t);
int main(void) {
  int64_t x[12];
  for (int k = 0; k < 12; k++) x[k] = k + 1;
  if (g(x, x + 4, x + 8, 4) != 78 + 0 + 1 + 5 + 9 + 4) return 1;
  if (g(x + 4, x + 8, x, 4) != 78 + 1 + 5 + 9 + 1 + 4) return 2;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// arm64: a lane-wise instruction on v registers leaves the general registers to the homes, as a scalar one
// does (`own_need`: the fixed 8 is for what runs in memory). `@mix`, a leaf, keeps nine general values over
// a loop of a 16-byte vector load, a sum and a store: all nine take scratch registers, and its code saves no
// x19..x28 (no `stp` of one at the stack pointer, pre-indexed or not). The body gives the C results.
@test
fn arm64_a_vector_loop_leaves_the_scratch_registers_to_the_homes() {
    let lir = M"(lir ptr 8
sym @mix fn global
fn @mix
  sig (ptr, ptr, i64) -> i64
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 4
  jmp b1(v3, v3, v3, v3, v3, v3)
b1(v5: i64, v6: i64, v7: i64, v8: i64, v9: i64, v10: i64):
  v11 = ptradd v0, v5 * 4
  v12 = load.v4f32 v11 align 2
  v13 = fadd.v4f32 v12, v12
  v14 = ptradd v1, v5 * 4
  store v13, v14 align 2
  v15 = add.i64 v6, v5
  v16 = xor.i64 v7, v15
  v17 = add.i64 v8, v16
  v18 = xor.i64 v9, v17
  v19 = add.i64 v10, v18
  v20 = add.i64 v5, v4
  v21 = icmp.ult v20, v2
  br v21, b1(v20, v15, v16, v17, v18, v19), b2(v15, v16, v17, v18, v19)
b2(v22: i64, v23: i64, v24: i64, v25: i64, v26: i64):
  v27 = add.i64 v22, v23
  v28 = add.i64 v27, v24
  v29 = add.i64 v28, v25
  v30 = add.i64 v29, v26
  ret v30
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj), "the object");
    let mut saves: u32 = 0;
    let mut x: usize = 0;
    while x + 4 <= obj.len() {
        let w = obj[x] as u32 | obj[x + 1] as u32 << 8 | obj[x + 2] as u32 << 16 | obj[x + 3] as u32 << 24;
        // `stp xt, xt2, [sp, #imm]` (A9 00) and its pre-indexed form (A9 80), 64-bit, base register 31.
        let stp = (w & 0xFFC003E0) == 0xA90003E0 || (w & 0xFFC003E0) == 0xA98003E0;
        let (t1, t2) = (w & 31, w >> 10 & 31);
        saves += (stp && (t1 >= 19 && t1 <= 28 || t2 >= 19 && t2 <= 28)) as u32;
        x += 4;
    }
    assert_eq(saves, 0);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int64_t mix(const float *, float *, int64_t);
int main(void) {
  float a[16], s[16];
  for (int k = 0; k < 16; k++) a[k] = (float)k + 0.5f;
  int64_t s1 = 0, s2 = 0, s3 = 0, s4 = 0, s5 = 0;
  for (int64_t i = 0; i < 16; i += 4) {
    s1 += i;
    s2 ^= s1;
    s3 += s2;
    s4 ^= s3;
    s5 += s4;
  }
  if (mix(a, s, 16) != s1 + s2 + s3 + s4 + s5) return 1;
  for (int k = 0; k < 16; k++)
    if (s[k] != a[k] + a[k]) return 2 + k;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// x86-64: a value that waits in memory while a loop holds every register takes one for a later loop when
// the edge that loads it falls into the next block (`Live::edge_load`: one load, no block of its own).
// `@f`'s first loop reads twelve values; the thirteenth, read on each pass of the second loop, is loaded
// once before that loop: no `and` of the second loop reads the stack. The body gives the C result.
@test
fn x64_a_value_read_in_a_later_loop_is_loaded_on_the_edge_into_it() {
    let lir = M"(lir ptr 8
sym @f fn global
fn @f
  sig (ptr, i64, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = load.i64 v0 align 3
  v6 = load.i64 v0+8 align 3
  v7 = load.i64 v0+16 align 3
  v8 = load.i64 v0+24 align 3
  v9 = load.i64 v0+32 align 3
  v10 = load.i64 v0+40 align 3
  v11 = load.i64 v0+48 align 3
  v12 = load.i64 v0+56 align 3
  v13 = load.i64 v0+64 align 3
  v14 = load.i64 v0+72 align 3
  v15 = load.i64 v0+80 align 3
  v16 = load.i64 v0+88 align 3
  v17 = load.i64 v0+96 align 3
  jmp b1(v3, v3)
b1(v18: i64, v19: i64):
  v20 = xor.i64 v19, v5
  v21 = add.i64 v20, v6
  v22 = xor.i64 v21, v7
  v23 = add.i64 v22, v8
  v24 = xor.i64 v23, v9
  v25 = add.i64 v24, v10
  v26 = xor.i64 v25, v11
  v27 = add.i64 v26, v12
  v28 = xor.i64 v27, v13
  v29 = add.i64 v28, v14
  v30 = xor.i64 v29, v15
  v31 = add.i64 v30, v16
  v32 = add.i64 v18, v4
  v33 = icmp.ult v32, v1
  br v33, b1(v32, v31), b2
b2:
  v34 = icmp.ult v3, v2
  br v34, b3(v3, v3), b4(v3)
b3(v35: i64, v36: i64):
  v37 = add.i64 v36, v35
  v38 = and.i64 v37, v17
  v39 = add.i64 v35, v4
  v40 = icmp.ult v39, v2
  br v40, b3(v39, v38), b4(v38)
b4(v41: i64):
  v42 = add.i64 v41, v31
  ret v42
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    // `and r64, [rsp + disp]`: REX.W, 23, a ModRM with a SIB byte, the SIB of rsp alone.
    let mut ands: u32 = 0;
    for x in 0..obj.len() - 3 {
        ands += ((obj[x] & 0xF8) == 0x48 && obj[x + 1] == 0x23 && obj[x + 2] < 0xC0 && (obj[x + 2] & 7) == 4 && obj[x + 3] == 0x24) as u32;
    }
    assert_eq(ands, 0);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int64_t f(const uint64_t *, uint64_t, uint64_t);
int main(void) {
  uint64_t a[13];
  for (int k = 0; k < 13; k++) a[k] = 0x9E3779B97F4A7C15ull * (uint64_t)(k + 1);
  for (uint64_t n = 1; n < 6; n += 2) {
    uint64_t s = 0, acc = 0, i = 0, j = 0;
    do {
      for (int k = 0; k < 12; k++) s = k % 2 == 0 ? s ^ a[k] : s + a[k];
      i++;
    } while (i < n);
    uint64_t m = n - 1;
    while (j < m) {
      acc = (acc + j) & a[12];
      j++;
    }
    if ((uint64_t)f(a, n, m) != acc + s) return (int)n;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// x86-64: the plan leaves an instruction the registers it takes, not a fixed four (`Gen::needs`): a block
// of sums, each of two operands and a result, keeps nine values in registers. `@f`'s loop reads seven
// values, its sum and its counter: no sum of the loop reads the stack (it read one of the seven there
// when every block kept eight). The body gives the C result.
@test
fn x64_a_block_of_sums_keeps_nine_values_in_registers() {
    let lir = M"(lir ptr 8
sym @f fn global
fn @f
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = load.i64 v0 align 3
  v5 = load.i64 v0+8 align 3
  v6 = load.i64 v0+16 align 3
  v7 = load.i64 v0+24 align 3
  v8 = load.i64 v0+32 align 3
  v9 = load.i64 v0+40 align 3
  v10 = load.i64 v0+48 align 3
  jmp b1(v2, v2)
b1(v11: i64, v12: i64):
  v13 = xor.i64 v12, v4
  v14 = add.i64 v13, v5
  v15 = xor.i64 v14, v6
  v16 = add.i64 v15, v7
  v17 = xor.i64 v16, v8
  v18 = add.i64 v17, v9
  v19 = xor.i64 v18, v10
  v20 = add.i64 v11, v3
  v21 = icmp.ult v20, v1
  br v21, b1(v20, v19), b2
b2:
  ret v19
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    // `add` or `xor r64, [rsp + disp]`: REX.W, 03 or 33, a ModRM with a SIB byte, the SIB of rsp alone.
    let mut sums: u32 = 0;
    for x in 0..obj.len() - 3 {
        sums += ((obj[x] & 0xF8) == 0x48 && (obj[x + 1] == 0x03 || obj[x + 1] == 0x33) && obj[x + 2] < 0xC0 && (obj[x + 2] & 7) == 4 && obj[x + 3] == 0x24) as u32;
    }
    assert_eq(sums, 0);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int64_t f(const uint64_t *, uint64_t);
int main(void) {
  uint64_t a[7];
  for (int k = 0; k < 7; k++) a[k] = 0x9E3779B97F4A7C15ull * (uint64_t)(k + 1);
  for (uint64_t n = 1; n < 6; n += 2) {
    uint64_t s = 0, i = 0;
    do {
      for (int k = 0; k < 7; k++) s = k % 2 == 0 ? s ^ a[k] : s + a[k];
      i++;
    } while (i < n);
    if ((uint64_t)f(a, n) != s) return (int)n;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// Raised `SEG_PARTS`: a value live across three sequential loops where different registers are free in
// each loop receives three distinct register segments (impossible under `SEG_PARTS == 2`) and compiles
// cleanly across arm64 and x86-64.
@test
fn multi_loop_value_gets_three_disjoint_segments() {
    let lir = M"(lir ptr 8
sym @f fn global
fn @f
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = add.i64 v0, v1
  v3 = iconst.i64 0
  jmp b1(v3, v0)
b1(v4: i64, v5: i64):
  v6 = add.i64 v5, v2
  v7 = iconst.i64 1
  v8 = add.i64 v4, v4
  v9 = add.i64 v8, v4
  v10 = add.i64 v9, v4
  v11 = add.i64 v10, v4
  v12 = add.i64 v6, v11
  v13 = add.i64 v4, v7
  v14 = icmp.ult v13, v1
  br v14, b1(v13, v12), b2(v3, v12)
b2(v15: i64, v16: i64):
  v17 = add.i64 v16, v2
  v18 = add.i64 v15, v15
  v19 = add.i64 v18, v15
  v20 = add.i64 v19, v15
  v21 = add.i64 v20, v15
  v22 = add.i64 v17, v21
  v23 = add.i64 v15, v7
  v24 = icmp.ult v23, v1
  br v24, b2(v23, v22), b3(v3, v22)
b3(v25: i64, v26: i64):
  v27 = add.i64 v26, v2
  v28 = add.i64 v25, v7
  v29 = icmp.ult v28, v1
  br v29, b3(v28, v27), b4
b4:
  ret v27
)";
    let mut err = String::new();
    let p = lparse::parse(lir, &mut err).unwrap();
    let b = &p.bodies[0];
    let ni = b.insts.len();
    let mut live = lv::Live::new();
    live.run(b);
    let np = live.order.len();
    let mut want = Vector::<u8>::new();
    want.resize_default(live.end.len());
    // Force each of the three loops to leave a different register class free for `v2` (inst 0):
    //   - `xc = 1 << 19`: occupied by higher-weight params v4 (b1) and v10 (b2) -> free in b3!
    //   - `xs = 1 << 9`: blocked in b2 and b3 by `cfirst` -> free in b1!
    //   - `xw = 1 << 1`: blocked in b1 and b3 by `wfirst` -> free in b2!
    fill(&mut live.cfirst, np, NONE);
    fill(&mut live.clast, np, NONE);
    fill(&mut live.wfirst, np, NONE);
    fill(&mut live.wlast, np, NONE);
    live.cfirst[live.pos[2] as usize] = b.blocks[2].start;
    live.clast[live.pos[2] as usize] = b.blocks[2].start;
    live.cfirst[live.pos[3] as usize] = b.blocks[3].start;
    live.clast[live.pos[3] as usize] = b.blocks[3].start;
    live.wfirst[live.pos[1] as usize] = b.blocks[1].start;
    live.wlast[live.pos[1] as usize] = b.blocks[1].start;
    live.wfirst[live.pos[3] as usize] = b.blocks[3].start;
    live.wlast[live.pos[3] as usize] = b.blocks[3].start;
    want[0] = lv::WANT_CALLEE | lv::WANT_SCRATCH;
    want[ni + 2] = lv::WANT_CALLEE;
    want[ni + 4] = lv::WANT_CALLEE;
    let mut arr = Vector::<u64>::new();
    arr.resize_default(b.blocks[0].param_len as usize + 1);
    live.assign(
        b,
        &want,
        lv::Caps { xc: 1, xs: 1, xj: 3, vc: 0, vs: 0, vj: 0, vu: 0 },
        lv::Sets { xc: 1 << 19, xs: 1 << 9, xw: 1 << 1, vc: 0, vs: 0, xa: 0, vu: 0, first: 0, pair: 0 },
        &arr,
        0,
    );
    let s1 = live.seg_of(0, live.pos[1]);
    let s2 = live.seg_of(0, live.pos[2]);
    let s3 = live.seg_of(0, live.pos[3]);
    assert(s1 != NONE && s2 != NONE && s3 != NONE, "v2 gets a register segment in all three loops");
    let r1 = live.seg_r[s1 as usize];
    let r2 = live.seg_r[s2 as usize];
    let r3 = live.seg_r[s3 as usize];
    assert(r1 != r2 && r2 != r3 && r1 != r3, "v2 holds three distinct registers across the three loops");
    assert(live.seg_mem[0], "multi-segment value keeps a stack home");
    // Also compiles cleanly on arm64 and x86-64.
    let mut a64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a64), "arm64");
    let mut x64 = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut x64), "x86_64");
}

// Regression test for arm64 `keeps_test`/`early_moves` with a spilled (`H_SLOT`) loop-header
// parameter updated on the back-edge of a `T_CC` branch while its pre-update value is passed
// on the loop-exit fallthrough edge: the back-edge store must not be hoisted before the branch.
@test
fn a64_early_moves_spilled_loop_param() {
    if !cli::has_cc() {
        return;
    }
    let lir = M"(lir ptr 8
sym @loop_spilled_param fn global
fn @loop_spilled_param
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = load.i64 v0+0 align 8
  v3 = load.i64 v0+8 align 8
  v4 = load.i64 v0+16 align 8
  v5 = load.i64 v0+24 align 8
  v6 = load.i64 v0+32 align 8
  v7 = load.i64 v0+40 align 8
  v8 = load.i64 v0+48 align 8
  v9 = load.i64 v0+56 align 8
  v10 = load.i64 v0+64 align 8
  v11 = load.i64 v0+72 align 8
  v12 = load.i64 v0+80 align 8
  v13 = load.i64 v0+88 align 8
  v14 = load.i64 v0+96 align 8
  v15 = load.i64 v0+104 align 8
  v16 = load.i64 v0+112 align 8
  v17 = load.i64 v0+120 align 8
  v18 = load.i64 v0+128 align 8
  v19 = load.i64 v0+136 align 8
  v20 = load.i64 v0+144 align 8
  v21 = load.i64 v0+152 align 8
  v22 = load.i64 v0+160 align 8
  v23 = load.i64 v0+168 align 8
  v24 = load.i64 v0+176 align 8
  v25 = load.i64 v0+184 align 8
  v26 = iconst.i64 0
  v27 = iconst.i64 100
  jmp b1(v26, v27, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25)
b1(v28: i64, v29: i64, v30: i64, v31: i64, v32: i64, v33: i64, v34: i64, v35: i64, v36: i64, v37: i64, v38: i64, v39: i64, v40: i64, v41: i64, v42: i64, v43: i64, v44: i64, v45: i64, v46: i64, v47: i64, v48: i64, v49: i64, v50: i64, v51: i64, v52: i64, v53: i64):
  v54 = iconst.i64 1
  v55 = add.i64 v28, v54
  v56 = iconst.i64 512
  v57 = add.i64 v29, v56
  v58 = xor.i64 v30, v55
  v59 = add.i64 v31, v58
  v60 = xor.i64 v32, v59
  v61 = add.i64 v33, v60
  v62 = xor.i64 v34, v61
  v63 = add.i64 v35, v62
  v64 = xor.i64 v36, v63
  v65 = add.i64 v37, v64
  v66 = xor.i64 v38, v65
  v67 = add.i64 v39, v66
  v68 = xor.i64 v40, v67
  v69 = add.i64 v41, v68
  v70 = xor.i64 v42, v69
  v71 = add.i64 v43, v70
  v72 = xor.i64 v44, v71
  v73 = add.i64 v45, v72
  v74 = xor.i64 v46, v73
  v75 = add.i64 v47, v74
  v76 = xor.i64 v48, v75
  v77 = add.i64 v49, v76
  v78 = xor.i64 v50, v77
  v79 = add.i64 v51, v78
  v80 = xor.i64 v52, v79
  v81 = add.i64 v53, v80
  v82 = icmp.ult v55, v1
  br v82, b1(v55, v57, v58, v59, v60, v61, v62, v63, v64, v65, v66, v67, v68, v69, v70, v71, v72, v73, v74, v75, v76, v77, v78, v79, v80, v81), b2(v29, v81, v53)
b2(v83: i64, v84: i64, v85: i64):
  v86 = xor.i64 v83, v85
  v87 = add.i64 v86, v84
  v88 = add.i64 v83, v87
  v89 = sub.i64 v88, v87
  ret v89
)";
    let drv = M"(#include <stdint.h>
int64_t loop_spilled_param(const int64_t *, int64_t);
int main(void) {
  int64_t init[24];
  for (int i = 0; i < 24; i++) init[i] = i * 17 + 3;
  // After n=5 iterations: p1 starts at 100, enters iter 4 as 100 + 4*512 = 2148,
  // updates to v31 = 2660 on back-edge, and exits passing pre-update p1 = 2148.
  int64_t got = loop_spilled_param(init, 5);
  return got == 2148 ? 0 : 1;
}
)";
    assert_eq(run_native(lir, drv), 0);
}
