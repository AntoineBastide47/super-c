// Native backend tests for scalar arithmetic, shifts, bitops, atomics, and memops.
import tests::codegen::native_test::helpers as *;
import lir::ir as *;
import lir::eval as leval;
import lir::parse as lparse;
import lir::verify as verify;
import target::native as nat;
import target::table as tgt;
import target::a64 as a64;
import tests::cli_harness as cli;
import std::cpu;
import std::cpu::detect;

@test
fn arithmetic_and_a_loop_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @sum_to fn global\nsym @mid fn global\nfn @sum_to\n  sig (i32) -> i64\nb0(v0: i32):\n  v1 = iconst.i64 0\n  v2 = iconst.i32 0\n  v3 = iconst.i32 1\n  jmp b1(v2, v1)\nb1(v4: i32, v5: i64):\n  v6 = icmp.ult v4, v0\n  br v6, b3, b2\nb2:\n  ret v5\nb3:\n  v7 = zext.i64 v4\n  v8 = add.i64 v5, v7\n  v9 = add.i32 v4, v3\n  jmp b1(v9, v8)\nfn @mid\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n  v2, v3 = addo.s.i64 v0, v1\n  br v3, b2, b1\nb1:\n  v4 = iconst.i64 2\n  v5 = sdiv.i64 v2, v4\n  ret v5\nb2:\n  v6 = iconst.i64 -1\n  ret v6\n";
    let drv = "#include <stdint.h>\nint64_t sum_to(int32_t);\nint64_t mid(int64_t, int64_t);\nint main(void) {\n  if (sum_to(10) != 45) return 1;\n  if (mid(10, 31) != 20) return 2;\n  if (mid(INT64_MAX, 1) != -1) return 3;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// The system operations run as the processor's instructions: the spin hint and the barriers, the cycle
// counter, the floating-point control state against the driver's own read of it; on x86-64 CPUID and
// XGETBV against the driver's, on arm64 RDSVL where SME is. wasm32 has the spin hint and the barriers.
@test
fn system_operations_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let common = "lir ptr 8\nsym @sysops fn global\nsym @spin fn global\nsym @machine fn global\nfn @sysops\n  sig (ptr) -> i64\nb0(v0: ptr):\n  sys.spin\n  sys.barrier\n  sys.keep v0\n  sys.fpsave v0\n  v1 = sys.cycles.i64\n  v2 = sys.cycles.i64\n  v3 = sub.i64 v2, v1\n  ret v3\nfn @spin\n  sig (ptr) -> void\nb0(v0: ptr):\n  sys.spin\n  sys.barrier\n  sys.keep v0\n  ret\n";
    let x64 = "fn @machine\n  sig (ptr, i32) -> i64\nb0(v0: ptr, v1: i32):\n  v2 = iconst.i32 0\n  sys.cpuid v0, v1, v2\n  v3 = iconst.i64 0\n  v4 = icmp.ne v1, v2\n  br v4, b2, b1\nb1:\n  ret v3\nb2:\n  v5 = sys.xgetbv.i64 v2\n  ret v5\n";
    let a64 = "fn @machine\n  sig (ptr, i32) -> i64\nb0(v0: ptr, v1: i32):\n  v2 = iconst.i64 0\n  v3 = iconst.i32 0\n  v4 = icmp.ne v1, v3\n  br v4, b2, b1\nb1:\n  ret v2\nb2:\n  v5 = sys.svl.i64\n  ret v5\n";
    let drv = M"(#include <stdint.h>
#include <string.h>
#if defined(__APPLE__) && defined(__aarch64__)
#include <sys/sysctl.h>
#elif defined(__linux__) && defined(__aarch64__)
#include <sys/auxv.h>
#endif
int64_t sysops(void *);
void spin(void *);
int64_t machine(void *, int32_t);
int main(void) {
  uint64_t buf[2] = {0, 0};
#if defined(__x86_64__) || defined(__aarch64__)
  if (sysops(buf) < 0) return 1;
#endif
#if defined(__x86_64__)
  uint32_t m = 0;
  uint16_t cw = 0;
  __asm__ volatile("stmxcsr %0" : "=m"(m));
  __asm__ volatile("fnstcw %0" : "=m"(cw));
  if ((uint32_t)buf[0] != m || (uint16_t)(buf[0] >> 32) != cw) return 2;
  uint32_t r[4] = {0, 0, 0, 0};
  uint32_t a, b, c, d;
  (void)machine(r, 0);
  __asm__ volatile("cpuid" : "=a"(a), "=b"(b), "=c"(c), "=d"(d) : "a"(0), "c"(0));
  if (r[0] != a || r[1] != b || r[2] != c || r[3] != d) return 3;
  (void)machine(r, 1);
  if ((r[2] >> 27 & 1) != 0) {
    uint32_t lo, hi;
    __asm__ volatile("xgetbv" : "=a"(lo), "=d"(hi) : "c"(0));
    if ((uint64_t)machine(r, 1) != ((uint64_t)hi << 32 | lo)) return 4;
  }
#elif defined(__aarch64__)
  uint64_t f = 0;
  __asm__ volatile("mrs %0, fpcr" : "=r"(f));
  if (buf[0] != f) return 2;
  int sme = 0;
#if defined(__APPLE__)
  size_t n = sizeof(sme);
  if (sysctlbyname("hw.optional.arm.FEAT_SME", &sme, &n, 0, 0) != 0) sme = 0;
#elif defined(__linux__)
  sme = (getauxval(AT_HWCAP2) >> 23 & 1) != 0;
#endif
  if (sme) {
    uint64_t v = 0;
    __asm__ volatile(".arch_extension sme\n\trdsvl %0, #1" : "=r"(v));
    if ((uint64_t)machine(buf, 1) != v || v == 0) return 3;
  }
#else
  spin(buf);
#endif
  return 0;
}
)";
    let isa = tgt::isa(tgt::host_isa()).name;
    if isa == "x86_64" || isa == "aarch64" {
        let text = format(
            "{}{}",
            common,
            if isa == "x86_64" {
                x64
            } else {
                a64
            },
        );
        assert_eq(run_native(&text, drv), 0);
    }
    let w = "lir ptr 8\nsym @spin fn global\nfn @spin\n  sig (ptr) -> void\nb0(v0: ptr):\n  sys.spin\n  sys.barrier\n  sys.keep v0\n  ret\n";
    assert_eq(run_wasm(w, drv), 0);
}

@test
fn wide_integers_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @div fn global\nsym @mul fn global\nsym @shr fn global\nfn @div\n  sig (i64, i64, i64, ptr) -> i64\nb0(v0: i64, v1: i64, v2: i64, v3: ptr):\n  v4 = zext.i128 v0\n  v5 = wconst.i128 0x40, 0x0\n  v6 = shl.i128 v4, v5\n  v7 = zext.i128 v1\n  v8 = or.i128 v6, v7\n  v9 = zext.i128 v2\n  v10 = urem.i128 v8, v9\n  v11 = trunc.i64 v10\n  store v11, v3 align 3\n  v12 = udiv.i128 v8, v9\n  v13 = trunc.i64 v12\n  ret v13\nfn @mul\n  sig (i64, i64, ptr) -> i64\nb0(v0: i64, v1: i64, v2: ptr):\n  v3 = zext.i128 v0\n  v4 = zext.i128 v1\n  v5 = mul.i128 v3, v4\n  v6 = wconst.i128 0x40, 0x0\n  v7 = lshr.i128 v5, v6\n  v8 = trunc.i64 v7\n  store v8, v2 align 3\n  v9 = trunc.i64 v5\n  ret v9\nfn @shr\n  sig (i64, i64, i32) -> i64\nb0(v0: i64, v1: i64, v2: i32):\n  v3 = sext.i128 v1\n  v4 = wconst.i128 0x40, 0x0\n  v5 = shl.i128 v3, v4\n  v6 = zext.i128 v0\n  v7 = or.i128 v5, v6\n  v8 = zext.i128 v2\n  v9 = ashr.i128 v7, v8\n  v10 = trunc.i64 v9\n  ret v10\n";
    // Microsoft x64 code divides through the runtime's `__sc_<name>` (`std::rt::builtins`), which a C
    // driver alone does not link: the driver defines them.
    let drv = "#include <stdint.h>\n#ifdef _WIN32\ntypedef unsigned __int128 u128;\nvoid __sc_udivti3(u128 *o, const u128 *a, const u128 *b) { *o = *a / *b; }\nvoid __sc_umodti3(u128 *o, const u128 *a, const u128 *b) { *o = *a % *b; }\n#endif\nint64_t div(int64_t, int64_t, int64_t, int64_t *);\nint64_t mul(int64_t, int64_t, int64_t *);\nint64_t shr(int64_t, int64_t, int32_t);\nint main(void) {\n  int64_t r = 0;\n  if (div(3, 5, 7, &r) != (int64_t)(((unsigned __int128)3 << 64 | 5) / 7) || r != (int64_t)(((unsigned __int128)3 << 64 | 5) % 7)) return 1;\n  int64_t h = 0;\n  if (mul(-1, -1, &h) != 1 || h != -2) return 2;\n  if (shr(0, -2, 65) != -1 || shr(0, 4, 1) != 0 || shr(0, 4, 64) != 4 || shr(8, 0, 3) != 1) return 3;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A run of 8-byte stores of 0 at consecutive offsets (x86-64: a zeroed xmm register stored 16 bytes at a
// time, an odd last store alone; arm64: a zeroed q register stored by `stp q` per 32 bytes from a 16-byte
// offset, the rest by `stp xzr`), and one a volatile store breaks, write those bytes alone; a rare block
// the layout puts after such a run, of lower instructions, keeps its stores.
@test
fn runs_of_zero_stores_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @zero5 fn global\nsym @zero4 fn global\nsym @zcold fn global\nsym @zero9 fn global\nfn @zero9\n  sig (ptr) -> void\nb0(v0: ptr):\n  v1 = iconst.i64 0\n  store v1, v0+16 align 0\n  store v1, v0+24 align 0\n  store v1, v0+32 align 0\n  store v1, v0+40 align 0\n  store v1, v0+48 align 0\n  store v1, v0+56 align 0\n  store v1, v0+64 align 0\n  store v1, v0+72 align 0\n  store v1, v0+80 align 0\n  ret\nfn @zero5\n  sig (ptr) -> void\nb0(v0: ptr):\n  v1 = iconst.i64 0\n  store v1, v0+8 align 0\n  store v1, v0+16 align 0\n  store v1, v0+24 align 0\n  store v1, v0+32 align 0\n  store v1, v0+40 align 0\n  ret\nfn @zero4\n  sig (ptr) -> void\nb0(v0: ptr):\n  v1 = iconst.i64 0\n  store v1, v0 align 0\n  store v1, v0+8 align 0\n  store v1, v0+16 align 0 volatile\n  store v1, v0+24 align 0\n  ret\nfn @zcold\n  sig (ptr, i8) -> void\nb0(v0: ptr, v1: i8):\n  v2 = iconst.i64 0\n  v3 = iconst.i64 7\n  br v1, b1, b2\nb1: unlikely\n  store v3, v0+40 align 0\n  ret\nb2:\n  store v2, v0 align 0\n  store v2, v0+8 align 0\n  store v2, v0+16 align 0\n  store v2, v0+24 align 0\n  ret\n";
    let drv = "#include <stdint.h>\nvoid zero5(uint64_t *);\nvoid zero4(uint64_t *);\nvoid zcold(uint64_t *, int8_t);\nvoid zero9(uint64_t *);\nint main(void) {\n  uint64_t z[13];\n  for (int i = 0; i < 13; i++) z[i] = 5;\n  zero9(z);\n  for (int i = 0; i < 13; i++) if (z[i] != (i >= 2 && i < 11 ? 0 : 5)) return 7;\n  uint64_t a[7];\n  for (int i = 0; i < 7; i++) a[i] = 0x1111111111111111ull * (i + 1);\n  zero5(a);\n  if (a[0] != 0x1111111111111111ull || a[6] != 0x7777777777777777ull) return 1;\n  for (int i = 1; i < 6; i++) if (a[i] != 0) return 2;\n  uint64_t b[5];\n  for (int i = 0; i < 5; i++) b[i] = 9;\n  zero4(b);\n  for (int i = 0; i < 4; i++) if (b[i] != 0) return 3;\n  if (b[4] != 9) return 4;\n  uint64_t c[6] = {1, 1, 1, 1, 1, 1};\n  zcold(c, 0);\n  if (c[0] != 0 || c[3] != 0 || c[5] != 1) return 5;\n  zcold(c, 1);\n  if (c[5] != 7) return 6;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Atomic read-modify-writes that return the old value, compare-and-swaps that store and that do not, and
// acquire and sequentially consistent loads of 8 to 64 bits: arm64 with LSE (`ldadd`, `cas`) and without
// (exclusive load and store loops), with RCpc (`ldapr`) and without.
@test
fn atomic_operations_of_every_width_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @at fn global
fn @at
  sig (ptr, ptr, ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr, v3: ptr, v4: ptr):
  v5 = iconst.i8 53
  v6 = armw.add.i8 v5, v0 acq_rel
  v7 = iconst.i8 17
  v8 = armw.sub.i8 v7, v0 relaxed
  v9 = iconst.i8 90
  v10 = armw.and.i8 v9, v0 seq_cst
  v11 = iconst.i8 129
  v12 = armw.or.i8 v11, v0 acquire
  v13 = iconst.i8 126
  v14 = armw.xor.i8 v13, v0 release
  v15 = iconst.i8 108
  v16 = armw.xchg.i8 v15, v0 seq_cst
  v17 = iconst.i8 108
  v18 = iconst.i8 71
  v19 = acas v0, v17, v18 seq_cst seq_cst
  v20 = iconst.i8 19
  v21 = acas v0, v17, v20 acquire relaxed
  v22 = aload.i8 v0 acquire
  v23 = aload.i8 v0 seq_cst
  v24 = iconst.i16 53
  v25 = armw.add.i16 v24, v1 acq_rel
  v26 = iconst.i16 17
  v27 = armw.sub.i16 v26, v1 relaxed
  v28 = iconst.i16 90
  v29 = armw.and.i16 v28, v1 seq_cst
  v30 = iconst.i16 129
  v31 = armw.or.i16 v30, v1 acquire
  v32 = iconst.i16 126
  v33 = armw.xor.i16 v32, v1 release
  v34 = iconst.i16 108
  v35 = armw.xchg.i16 v34, v1 seq_cst
  v36 = iconst.i16 108
  v37 = iconst.i16 71
  v38 = acas v1, v36, v37 seq_cst seq_cst
  v39 = iconst.i16 19
  v40 = acas v1, v36, v39 acquire relaxed
  v41 = aload.i16 v1 acquire
  v42 = aload.i16 v1 seq_cst
  v43 = iconst.i32 53
  v44 = armw.add.i32 v43, v2 acq_rel
  v45 = iconst.i32 17
  v46 = armw.sub.i32 v45, v2 relaxed
  v47 = iconst.i32 90
  v48 = armw.and.i32 v47, v2 seq_cst
  v49 = iconst.i32 129
  v50 = armw.or.i32 v49, v2 acquire
  v51 = iconst.i32 126
  v52 = armw.xor.i32 v51, v2 release
  v53 = iconst.i32 108
  v54 = armw.xchg.i32 v53, v2 seq_cst
  v55 = iconst.i32 108
  v56 = iconst.i32 71
  v57 = acas v2, v55, v56 seq_cst seq_cst
  v58 = iconst.i32 19
  v59 = acas v2, v55, v58 acquire relaxed
  v60 = aload.i32 v2 acquire
  v61 = aload.i32 v2 seq_cst
  v62 = iconst.i64 53
  v63 = armw.add.i64 v62, v3 acq_rel
  v64 = iconst.i64 17
  v65 = armw.sub.i64 v64, v3 relaxed
  v66 = iconst.i64 90
  v67 = armw.and.i64 v66, v3 seq_cst
  v68 = iconst.i64 129
  v69 = armw.or.i64 v68, v3 acquire
  v70 = iconst.i64 126
  v71 = armw.xor.i64 v70, v3 release
  v72 = iconst.i64 108
  v73 = armw.xchg.i64 v72, v3 seq_cst
  v74 = iconst.i64 108
  v75 = iconst.i64 71
  v76 = acas v3, v74, v75 seq_cst seq_cst
  v77 = iconst.i64 19
  v78 = acas v3, v74, v77 acquire relaxed
  v79 = aload.i64 v3 acquire
  v80 = aload.i64 v3 seq_cst
  store v6, v4+0 align 0
  store v8, v4+8 align 0
  store v10, v4+16 align 0
  store v12, v4+24 align 0
  store v14, v4+32 align 0
  store v16, v4+40 align 0
  store v19, v4+48 align 0
  store v21, v4+56 align 0
  store v22, v4+64 align 0
  store v23, v4+72 align 0
  store v25, v4+80 align 0
  store v27, v4+88 align 0
  store v29, v4+96 align 0
  store v31, v4+104 align 0
  store v33, v4+112 align 0
  store v35, v4+120 align 0
  store v38, v4+128 align 0
  store v40, v4+136 align 0
  store v41, v4+144 align 0
  store v42, v4+152 align 0
  store v44, v4+160 align 0
  store v46, v4+168 align 0
  store v48, v4+176 align 0
  store v50, v4+184 align 0
  store v52, v4+192 align 0
  store v54, v4+200 align 0
  store v57, v4+208 align 0
  store v59, v4+216 align 0
  store v60, v4+224 align 0
  store v61, v4+232 align 0
  store v63, v4+240 align 0
  store v65, v4+248 align 0
  store v67, v4+256 align 0
  store v69, v4+264 align 0
  store v71, v4+272 align 0
  store v73, v4+280 align 0
  store v76, v4+288 align 0
  store v78, v4+296 align 0
  store v79, v4+304 align 0
  store v80, v4+312 align 0
  ret
)";
    let drv = "#include <stdint.h>\n#include <string.h>\nvoid at(void *, void *, void *, void *, unsigned char *);\n#define CHECK(T, at0, x) { T v = (T)(x); T w; uint64_t o = at0; \\\n  memcpy(&w, r + o, sizeof(T)); if (w != v) return 1; v = (T)(v + 0x35); o += 8; \\\n  memcpy(&w, r + o, sizeof(T)); if (w != v) return 2; v = (T)(v - 0x11); o += 8; \\\n  memcpy(&w, r + o, sizeof(T)); if (w != v) return 3; v = (T)(v & 0x5A); o += 8; \\\n  memcpy(&w, r + o, sizeof(T)); if (w != v) return 4; v = (T)(v | 0x81); o += 8; \\\n  memcpy(&w, r + o, sizeof(T)); if (w != v) return 5; v = (T)(v ^ 0x7E); o += 8; \\\n  memcpy(&w, r + o, sizeof(T)); if (w != v) return 6; o += 8; \\\n  if (r[o] != 1) return 7; o += 8; \\\n  if (r[o] != 0) return 8; o += 8; \\\n  memcpy(&w, r + o, sizeof(T)); if (w != 0x47) return 9; o += 8; \\\n  memcpy(&w, r + o, sizeof(T)); if (w != 0x47) return 10; }\nint main(void) {\n  uint8_t a = 0xF3; uint16_t b = 0x8123; uint32_t c = 0x80001234u; uint64_t d = 0x8000000012345678ull;\n  unsigned char r[320];\n  memset(r, 0xEE, sizeof r);\n  at(&a, &b, &c, &d, r);\n  CHECK(uint8_t, 0, 0xF3) CHECK(uint16_t, 80, 0x8123) CHECK(uint32_t, 160, 0x80001234u)\n  CHECK(uint64_t, 240, 0x8000000012345678ull)\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_native_with(lir, drv, LSE | RCPC), 0);
}

// Trailing zeros and set bits of 8 to 64 bits; the minimum and maximum of two values, signed and unsigned,
// by every comparison and both sides of its select, and of a value and a constant within and past an 8-bit
// immediate; and the lane-by-lane forms (minimum, maximum and their reductions of 8-byte lanes, the absolute
// value, minimum, maximum, trailing zeros and set bits of a 4-byte vector's lanes): arm64 with FEAT_CSSC
// (`ctz`, `cnt`, `smin`, `umax`, `abs` of general registers, on a host that has it) and without.
@test
fn counts_minimums_and_maximums_of_every_width_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @absl8 fn global
sym @absg8 fn global
sym @absl16 fn global
sym @absg16 fn global
sym @absl32 fn global
sym @absg32 fn global
sym @absl64 fn global
sym @absg64 fn global
sym @ctz8 fn global
sym @popcnt8 fn global
sym @smin8 fn global
sym @smax8 fn global
sym @umax8 fn global
sym @umax28 fn global
sym @smax28 fn global
sym @umin8 fn global
sym @smaxk8 fn global
sym @smink8 fn global
sym @ctz16 fn global
sym @popcnt16 fn global
sym @smin16 fn global
sym @smax16 fn global
sym @umax16 fn global
sym @umax216 fn global
sym @smax216 fn global
sym @umin16 fn global
sym @smaxk16 fn global
sym @umink16 fn global
sym @smink16 fn global
sym @umaxk16 fn global
sym @sminb16 fn global
sym @ctz32 fn global
sym @popcnt32 fn global
sym @smin32 fn global
sym @smax32 fn global
sym @umax32 fn global
sym @umax232 fn global
sym @smax232 fn global
sym @umin32 fn global
sym @smaxk32 fn global
sym @umink32 fn global
sym @smink32 fn global
sym @umaxk32 fn global
sym @sminb32 fn global
sym @ctz64 fn global
sym @popcnt64 fn global
sym @smin64 fn global
sym @smax64 fn global
sym @umax64 fn global
sym @umax264 fn global
sym @smax264 fn global
sym @umin64 fn global
sym @smaxk64 fn global
sym @umink64 fn global
sym @smink64 fn global
sym @umaxk64 fn global
sym @sminb64 fn global
sym @vminmax fn global
fn @ctz8
  sig (i8) -> i8
b0(v0: i8):
  v1 = ctz.i8 v0
  ret v1
fn @popcnt8
  sig (i8) -> i8
b0(v0: i8):
  v1 = popcnt.i8 v0
  ret v1
fn @smin8
  sig (i8, i8) -> i8
b0(v0: i8, v1: i8):
  v2 = icmp.slt v0, v1
  v3 = select.i8 v2, v0, v1
  ret v3
fn @smax8
  sig (i8, i8) -> i8
b0(v0: i8, v1: i8):
  v2 = icmp.sgt v0, v1
  v3 = select.i8 v2, v0, v1
  ret v3
fn @umax8
  sig (i8, i8) -> i8
b0(v0: i8, v1: i8):
  v2 = icmp.ult v0, v1
  v3 = select.i8 v2, v1, v0
  ret v3
fn @umax28
  sig (i8, i8) -> i8
b0(v0: i8, v1: i8):
  v2 = icmp.uge v0, v1
  v3 = select.i8 v2, v0, v1
  ret v3
fn @smax28
  sig (i8, i8) -> i8
b0(v0: i8, v1: i8):
  v2 = icmp.sle v0, v1
  v3 = select.i8 v2, v1, v0
  ret v3
fn @umin8
  sig (i8, i8) -> i8
b0(v0: i8, v1: i8):
  v2 = icmp.ugt v0, v1
  v3 = select.i8 v2, v1, v0
  ret v3
fn @smaxk8
  sig (i8) -> i8
b0(v0: i8):
  v1 = iconst.i8 -100
  v2 = icmp.sgt v0, v1
  v3 = select.i8 v2, v0, v1
  ret v3
fn @smink8
  sig (i8) -> i8
b0(v0: i8):
  v1 = iconst.i8 -128
  v2 = icmp.slt v0, v1
  v3 = select.i8 v2, v0, v1
  ret v3
fn @ctz16
  sig (i16) -> i16
b0(v0: i16):
  v1 = ctz.i16 v0
  ret v1
fn @popcnt16
  sig (i16) -> i16
b0(v0: i16):
  v1 = popcnt.i16 v0
  ret v1
fn @smin16
  sig (i16, i16) -> i16
b0(v0: i16, v1: i16):
  v2 = icmp.slt v0, v1
  v3 = select.i16 v2, v0, v1
  ret v3
fn @smax16
  sig (i16, i16) -> i16
b0(v0: i16, v1: i16):
  v2 = icmp.sgt v0, v1
  v3 = select.i16 v2, v0, v1
  ret v3
fn @umax16
  sig (i16, i16) -> i16
b0(v0: i16, v1: i16):
  v2 = icmp.ult v0, v1
  v3 = select.i16 v2, v1, v0
  ret v3
fn @umax216
  sig (i16, i16) -> i16
b0(v0: i16, v1: i16):
  v2 = icmp.uge v0, v1
  v3 = select.i16 v2, v0, v1
  ret v3
fn @smax216
  sig (i16, i16) -> i16
b0(v0: i16, v1: i16):
  v2 = icmp.sle v0, v1
  v3 = select.i16 v2, v1, v0
  ret v3
fn @umin16
  sig (i16, i16) -> i16
b0(v0: i16, v1: i16):
  v2 = icmp.ugt v0, v1
  v3 = select.i16 v2, v1, v0
  ret v3
fn @smaxk16
  sig (i16) -> i16
b0(v0: i16):
  v1 = iconst.i16 -100
  v2 = icmp.sgt v0, v1
  v3 = select.i16 v2, v0, v1
  ret v3
fn @umink16
  sig (i16) -> i16
b0(v0: i16):
  v1 = iconst.i16 200
  v2 = icmp.ult v0, v1
  v3 = select.i16 v2, v0, v1
  ret v3
fn @smink16
  sig (i16) -> i16
b0(v0: i16):
  v1 = iconst.i16 -128
  v2 = icmp.slt v0, v1
  v3 = select.i16 v2, v0, v1
  ret v3
fn @umaxk16
  sig (i16) -> i16
b0(v0: i16):
  v1 = iconst.i16 255
  v2 = icmp.ugt v0, v1
  v3 = select.i16 v2, v0, v1
  ret v3
fn @sminb16
  sig (i16) -> i16
b0(v0: i16):
  v1 = iconst.i16 1000
  v2 = icmp.slt v0, v1
  v3 = select.i16 v2, v0, v1
  ret v3
fn @ctz32
  sig (i32) -> i32
b0(v0: i32):
  v1 = ctz.i32 v0
  ret v1
fn @popcnt32
  sig (i32) -> i32
b0(v0: i32):
  v1 = popcnt.i32 v0
  ret v1
fn @smin32
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = icmp.slt v0, v1
  v3 = select.i32 v2, v0, v1
  ret v3
fn @smax32
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = icmp.sgt v0, v1
  v3 = select.i32 v2, v0, v1
  ret v3
fn @umax32
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = icmp.ult v0, v1
  v3 = select.i32 v2, v1, v0
  ret v3
fn @umax232
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = icmp.uge v0, v1
  v3 = select.i32 v2, v0, v1
  ret v3
fn @smax232
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = icmp.sle v0, v1
  v3 = select.i32 v2, v1, v0
  ret v3
fn @umin32
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = icmp.ugt v0, v1
  v3 = select.i32 v2, v1, v0
  ret v3
fn @smaxk32
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 -100
  v2 = icmp.sgt v0, v1
  v3 = select.i32 v2, v0, v1
  ret v3
fn @umink32
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 200
  v2 = icmp.ult v0, v1
  v3 = select.i32 v2, v0, v1
  ret v3
fn @smink32
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 -128
  v2 = icmp.slt v0, v1
  v3 = select.i32 v2, v0, v1
  ret v3
fn @umaxk32
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 255
  v2 = icmp.ugt v0, v1
  v3 = select.i32 v2, v0, v1
  ret v3
fn @sminb32
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 1000
  v2 = icmp.slt v0, v1
  v3 = select.i32 v2, v0, v1
  ret v3
fn @ctz64
  sig (i64) -> i64
b0(v0: i64):
  v1 = ctz.i64 v0
  ret v1
fn @popcnt64
  sig (i64) -> i64
b0(v0: i64):
  v1 = popcnt.i64 v0
  ret v1
fn @smin64
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.slt v0, v1
  v3 = select.i64 v2, v0, v1
  ret v3
fn @smax64
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.sgt v0, v1
  v3 = select.i64 v2, v0, v1
  ret v3
fn @umax64
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.ult v0, v1
  v3 = select.i64 v2, v1, v0
  ret v3
fn @umax264
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.uge v0, v1
  v3 = select.i64 v2, v0, v1
  ret v3
fn @smax264
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.sle v0, v1
  v3 = select.i64 v2, v1, v0
  ret v3
fn @umin64
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.ugt v0, v1
  v3 = select.i64 v2, v1, v0
  ret v3
fn @smaxk64
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 -100
  v2 = icmp.sgt v0, v1
  v3 = select.i64 v2, v0, v1
  ret v3
fn @umink64
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 200
  v2 = icmp.ult v0, v1
  v3 = select.i64 v2, v0, v1
  ret v3
fn @smink64
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 -128
  v2 = icmp.slt v0, v1
  v3 = select.i64 v2, v0, v1
  ret v3
fn @umaxk64
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 255
  v2 = icmp.ugt v0, v1
  v3 = select.i64 v2, v0, v1
  ret v3
fn @sminb64
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1000
  v2 = icmp.slt v0, v1
  v3 = select.i64 v2, v0, v1
  ret v3
fn @vminmax
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v2i64 v0 align 0
  v3 = load.v2i64 v0+16 align 0
  v4 = vop.min.s.v2i64 (v2, v3)
  store v4, v1 align 0
  v5 = vop.max.v2i64 (v2, v3)
  store v5, v1+16 align 0
  v6 = vop.reduce_min.i64 (v2)
  store v6, v1+32 align 0
  v7 = vop.reduce_max.s.i64 (v3)
  store v7, v1+40 align 0
  v8 = load.v4i8 v0+32 align 0
  v9 = load.v4i8 v0+36 align 0
  v10 = vop.wrapping_abs.s.v4i8 (v8)
  store v10, v1+48 align 0
  v11 = vop.min.v4i8 (v8, v9)
  store v11, v1+52 align 0
  v12 = vop.max.s.v4i8 (v8, v9)
  store v12, v1+56 align 0
  v13 = vop.trailing_zeros.v4i8 (v8)
  store v13, v1+60 align 0
  v14 = vop.count_ones.v4i8 (v9)
  store v14, v1+64 align 0
  ret
fn @absl8
  sig (i8) -> i8
b0(v0: i8):
  v1 = iconst.i8 0
  v2 = icmp.slt v0, v1
  v3 = neg.i8 v0
  v4 = select.i8 v2, v3, v0
  ret v4
fn @absg8
  sig (i8) -> i8
b0(v0: i8):
  v1 = iconst.i8 0
  v2 = icmp.sge v0, v1
  v3 = sub.i8 v1, v0
  v4 = select.i8 v2, v0, v3
  ret v4
fn @absl16
  sig (i16) -> i16
b0(v0: i16):
  v1 = iconst.i16 0
  v2 = icmp.slt v0, v1
  v3 = neg.i16 v0
  v4 = select.i16 v2, v3, v0
  ret v4
fn @absg16
  sig (i16) -> i16
b0(v0: i16):
  v1 = iconst.i16 0
  v2 = icmp.sge v0, v1
  v3 = sub.i16 v1, v0
  v4 = select.i16 v2, v0, v3
  ret v4
fn @absl32
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = icmp.slt v0, v1
  v3 = neg.i32 v0
  v4 = select.i32 v2, v3, v0
  ret v4
fn @absg32
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = icmp.sge v0, v1
  v3 = sub.i32 v1, v0
  v4 = select.i32 v2, v0, v3
  ret v4
fn @absl64
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.slt v0, v1
  v3 = neg.i64 v0
  v4 = select.i64 v2, v3, v0
  ret v4
fn @absg64
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.sge v0, v1
  v3 = sub.i64 v1, v0
  v4 = select.i64 v2, v0, v3
  ret v4
)";
    let drv = M"(#include <stdint.h>
#include <string.h>
uint8_t ctz8(uint8_t); uint8_t popcnt8(uint8_t);
uint8_t smin8(int8_t, int8_t);
uint8_t smax8(int8_t, int8_t);
uint8_t smax28(int8_t, int8_t);
uint8_t umax8(uint8_t, uint8_t);
uint8_t umax28(uint8_t, uint8_t);
uint8_t umin8(uint8_t, uint8_t);
uint8_t smaxk8(int8_t); uint8_t smink8(int8_t);
uint16_t ctz16(uint16_t); uint16_t popcnt16(uint16_t);
uint16_t smin16(int16_t, int16_t);
uint16_t smax16(int16_t, int16_t);
uint16_t smax216(int16_t, int16_t);
uint16_t umax16(uint16_t, uint16_t);
uint16_t umax216(uint16_t, uint16_t);
uint16_t umin16(uint16_t, uint16_t);
uint16_t smaxk16(int16_t); uint16_t smink16(int16_t);
uint16_t umink16(uint16_t); uint16_t umaxk16(uint16_t); uint16_t sminb16(int16_t);
uint32_t ctz32(uint32_t); uint32_t popcnt32(uint32_t);
uint32_t smin32(int32_t, int32_t);
uint32_t smax32(int32_t, int32_t);
uint32_t smax232(int32_t, int32_t);
uint32_t umax32(uint32_t, uint32_t);
uint32_t umax232(uint32_t, uint32_t);
uint32_t umin32(uint32_t, uint32_t);
uint32_t smaxk32(int32_t); uint32_t smink32(int32_t);
uint32_t umink32(uint32_t); uint32_t umaxk32(uint32_t); uint32_t sminb32(int32_t);
uint64_t ctz64(uint64_t); uint64_t popcnt64(uint64_t);
uint64_t smin64(int64_t, int64_t);
uint64_t smax64(int64_t, int64_t);
uint64_t smax264(int64_t, int64_t);
uint64_t umax64(uint64_t, uint64_t);
uint64_t umax264(uint64_t, uint64_t);
uint64_t umin64(uint64_t, uint64_t);
uint64_t smaxk64(int64_t); uint64_t smink64(int64_t);
uint64_t umink64(uint64_t); uint64_t umaxk64(uint64_t); uint64_t sminb64(int64_t);
uint8_t absl8(int8_t); uint8_t absg8(int8_t);
uint16_t absl16(int16_t); uint16_t absg16(int16_t);
uint32_t absl32(int32_t); uint32_t absg32(int32_t);
uint64_t absl64(int64_t); uint64_t absg64(int64_t);
void vminmax(const unsigned char *, unsigned char *);
static const uint64_t v[] = {0, 1, 2, 3, 0x7F, 0x80, 0x81, 0xFF, 0x100, 0x7FFF, 0x8000, 0xFFFF, 0x12345678, 0x7FFFFFFF,
  0x80000000, 0xFFFFFFFF, 0x100000000ull, 0x7FFFFFFFFFFFFFFFull, 0x8000000000000000ull, 0xFFFFFFFFFFFFFFFFull,
  0xFFFFFFFFFFFFFF9Cull, 0xFFFFFFFFFFFFFF80ull, 0xC8, 0x3E8, 0xFFFFFFFFFFFFFC18ull};
#define N (int)(sizeof v / sizeof v[0])
int main(void) {
  for (int i = 0; i < N; i++) {
    uint8_t x = (uint8_t)v[i];
    int8_t sx = (int8_t)x;
    if (ctz8(x) != (x ? (uint8_t)__builtin_ctzll(x) : 8)) return 801;
    if (popcnt8(x) != (uint8_t)__builtin_popcountll(x)) return 802;
    if ((sx < -100 ? -100 : sx) != (int8_t)smaxk8(sx)) return 805;
    if ((sx < -128 ? sx : -128) != (int8_t)smink8(sx)) return 806;
    for (int j = 0; j < N; j++) {
      uint8_t y = (uint8_t)v[j];
      int8_t sy = (int8_t)y;
      if ((int8_t)smin8(sx, sy) != (sx < sy ? sx : sy)) return 810;
      if ((int8_t)smax8(sx, sy) != (sx > sy ? sx : sy)) return 811;
      if ((int8_t)smax28(sx, sy) != (sx <= sy ? sy : sx)) return 812;
      if (umax8(x, y) != (x < y ? y : x)) return 813;
      if (umax28(x, y) != (x >= y ? x : y)) return 814;
      if (umin8(x, y) != (x > y ? y : x)) return 815;
    }
  }
  for (int i = 0; i < N; i++) {
    uint16_t x = (uint16_t)v[i];
    int16_t sx = (int16_t)x;
    if (ctz16(x) != (x ? (uint16_t)__builtin_ctzll(x) : 16)) return 1601;
    if (popcnt16(x) != (uint16_t)__builtin_popcountll(x)) return 1602;
    if ((sx < -100 ? -100 : sx) != (int16_t)smaxk16(sx)) return 1605;
    if ((sx < -128 ? sx : -128) != (int16_t)smink16(sx)) return 1606;
    if ((x < 200 ? x : 200) != umink16(x)) return 1607;
    if ((x > 255 ? x : 255) != umaxk16(x)) return 1608;
    if ((sx < 1000 ? sx : 1000) != (int16_t)sminb16(sx)) return 1609;
    for (int j = 0; j < N; j++) {
      uint16_t y = (uint16_t)v[j];
      int16_t sy = (int16_t)y;
      if ((int16_t)smin16(sx, sy) != (sx < sy ? sx : sy)) return 1610;
      if ((int16_t)smax16(sx, sy) != (sx > sy ? sx : sy)) return 1611;
      if ((int16_t)smax216(sx, sy) != (sx <= sy ? sy : sx)) return 1612;
      if (umax16(x, y) != (x < y ? y : x)) return 1613;
      if (umax216(x, y) != (x >= y ? x : y)) return 1614;
      if (umin16(x, y) != (x > y ? y : x)) return 1615;
    }
  }
  for (int i = 0; i < N; i++) {
    uint32_t x = (uint32_t)v[i];
    int32_t sx = (int32_t)x;
    if (ctz32(x) != (x ? (uint32_t)__builtin_ctzll(x) : 32)) return 3201;
    if (popcnt32(x) != (uint32_t)__builtin_popcountll(x)) return 3202;
    if ((sx < -100 ? -100 : sx) != (int32_t)smaxk32(sx)) return 3205;
    if ((sx < -128 ? sx : -128) != (int32_t)smink32(sx)) return 3206;
    if ((x < 200 ? x : 200) != umink32(x)) return 3207;
    if ((x > 255 ? x : 255) != umaxk32(x)) return 3208;
    if ((sx < 1000 ? sx : 1000) != (int32_t)sminb32(sx)) return 3209;
    for (int j = 0; j < N; j++) {
      uint32_t y = (uint32_t)v[j];
      int32_t sy = (int32_t)y;
      if ((int32_t)smin32(sx, sy) != (sx < sy ? sx : sy)) return 3210;
      if ((int32_t)smax32(sx, sy) != (sx > sy ? sx : sy)) return 3211;
      if ((int32_t)smax232(sx, sy) != (sx <= sy ? sy : sx)) return 3212;
      if (umax32(x, y) != (x < y ? y : x)) return 3213;
      if (umax232(x, y) != (x >= y ? x : y)) return 3214;
      if (umin32(x, y) != (x > y ? y : x)) return 3215;
    }
  }
  for (int i = 0; i < N; i++) {
    uint64_t x = (uint64_t)v[i];
    int64_t sx = (int64_t)x;
    if (ctz64(x) != (x ? (uint64_t)__builtin_ctzll(x) : 64)) return 6401;
    if (popcnt64(x) != (uint64_t)__builtin_popcountll(x)) return 6402;
    if ((sx < -100 ? -100 : sx) != (int64_t)smaxk64(sx)) return 6405;
    if ((sx < -128 ? sx : -128) != (int64_t)smink64(sx)) return 6406;
    if ((x < 200 ? x : 200) != umink64(x)) return 6407;
    if ((x > 255 ? x : 255) != umaxk64(x)) return 6408;
    if ((sx < 1000 ? sx : 1000) != (int64_t)sminb64(sx)) return 6409;
    for (int j = 0; j < N; j++) {
      uint64_t y = (uint64_t)v[j];
      int64_t sy = (int64_t)y;
      if ((int64_t)smin64(sx, sy) != (sx < sy ? sx : sy)) return 6410;
      if ((int64_t)smax64(sx, sy) != (sx > sy ? sx : sy)) return 6411;
      if ((int64_t)smax264(sx, sy) != (sx <= sy ? sy : sx)) return 6412;
      if (umax64(x, y) != (x < y ? y : x)) return 6413;
      if (umax264(x, y) != (x >= y ? x : y)) return 6414;
      if (umin64(x, y) != (x > y ? y : x)) return 6415;
    }
  }
  for (int i = 0; i < N; i++) {
    int8_t sx = (int8_t)v[i];
    uint8_t m = sx < 0 ? (uint8_t)(0 - (uint8_t)sx) : (uint8_t)sx;
    if (absl8(sx) != m || absg8(sx) != m) return 816;
  }
  for (int i = 0; i < N; i++) {
    int16_t sx = (int16_t)v[i];
    uint16_t m = sx < 0 ? (uint16_t)(0 - (uint16_t)sx) : (uint16_t)sx;
    if (absl16(sx) != m || absg16(sx) != m) return 1616;
  }
  for (int i = 0; i < N; i++) {
    int32_t sx = (int32_t)v[i];
    uint32_t m = sx < 0 ? (uint32_t)(0 - (uint32_t)sx) : (uint32_t)sx;
    if (absl32(sx) != m || absg32(sx) != m) return 3216;
  }
  for (int i = 0; i < N; i++) {
    int64_t sx = (int64_t)v[i];
    uint64_t m = sx < 0 ? (uint64_t)(0 - (uint64_t)sx) : (uint64_t)sx;
    if (absl64(sx) != m || absg64(sx) != m) return 6416;
  }
  int64_t a[2] = {-5, 0x7000000000000000ll}, b[2] = {3, -0x7000000000000000ll};
  int8_t c[4] = {-128, -3, 0, 100}, d[4] = {5, -4, -1, 127};
  unsigned char in[40], out[68];
  memcpy(in, a, 16); memcpy(in + 16, b, 16); memcpy(in + 32, c, 4); memcpy(in + 36, d, 4);
  vminmax(in, out);
  int64_t r[6]; memcpy(r, out, 48);
  if (r[0] != (a[0] < b[0] ? a[0] : b[0]) || r[1] != (a[1] < b[1] ? a[1] : b[1])) return 1;
  if ((uint64_t)r[2] != ((uint64_t)a[0] > (uint64_t)b[0] ? (uint64_t)a[0] : (uint64_t)b[0])) return 2;
  if ((uint64_t)r[3] != ((uint64_t)a[1] > (uint64_t)b[1] ? (uint64_t)a[1] : (uint64_t)b[1])) return 3;
  if ((uint64_t)r[4] != ((uint64_t)a[0] < (uint64_t)a[1] ? (uint64_t)a[0] : (uint64_t)a[1])) return 4;
  if (r[5] != (b[0] > b[1] ? b[0] : b[1])) return 5;
  for (int i = 0; i < 4; i++) {
    int8_t x = c[i], y = d[i];
    if ((int8_t)out[48 + i] != (int8_t)(x < 0 ? -x : x)) return 6;
    if (out[52 + i] != ((uint8_t)x < (uint8_t)y ? (uint8_t)x : (uint8_t)y)) return 7;
    if ((int8_t)out[56 + i] != (x > y ? x : y)) return 8;
    if (out[60 + i] != (x ? __builtin_ctz((uint8_t)x) : 8)) return 9;
    if (out[64 + i] != __builtin_popcount((uint8_t)y)) return 10;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
    if tgt::host_isa() == tgt::axis_index("aarch64", true) && detect::has(cpu::Feature::Cssc) {
        assert_eq(run_native_with(lir, drv, CSSC), 0);
    }
}

// Atomic read-modify-writes whose old value nothing reads (x86-64 `lock or`, `lock and`, `lock add`,
// `lock sub`, `lock xor` on the memory, with an immediate or a register) of 16, 32 and 64 bits.
@test
fn atomic_updates_without_their_old_values_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @rmw fn global\nfn @rmw\n  sig (ptr, ptr, ptr, i64) -> void\nb0(v0: ptr, v1: ptr, v2: ptr, v3: i64):\n  v4 = iconst.i32 4\n  v5 = armw.or.i32 v4, v0 relaxed\n  v6 = iconst.i32 -2\n  v7 = armw.and.i32 v6, v0 seq_cst\n  v8 = armw.add.i64 v3, v1 acq_rel\n  v9 = iconst.i16 5\n  v10 = armw.sub.i16 v9, v2 relaxed\n  v11 = iconst.i64 255\n  v12 = armw.xor.i64 v11, v1 release\n  ret\n";
    let drv = "#include <stdint.h>\nvoid rmw(uint32_t *, uint64_t *, uint16_t *, uint64_t);\nint main(void) {\n  uint32_t a = 0x13;\n  uint64_t b = 0x100000000ull;\n  uint16_t c = 3;\n  rmw(&a, &b, &c, 0x7777);\n  if (a != ((0x13u | 4u) & 0xFFFFFFFEu)) return 1;\n  if (b != ((0x100000000ull + 0x7777) ^ 255)) return 2;\n  if (c != (uint16_t)(3 - 5)) return 3;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// A 64-bit product of two 32-bit extensions, or of one and a constant within its range, is one widening
// multiply (arm64 `umull`, `smull`; not with a constant past the range, `umulb`); a sum,
// difference or bitwise operation of a value shifted by a constant takes it as a shifted operand, but
// not next to a product a multiply-add computes (`madsh`).
@test
fn widening_products_and_shifted_operands_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @umulw fn global\nsym @smulw fn global\nsym @addsh fn global\nsym @subsh fn global\nsym @orsh fn global\nsym @xorsh fn global\nsym @madsh fn global\nsym @umulk fn global\nsym @smulk fn global\nsym @umulb fn global\nfn @umulk\n  sig (i32) -> i64\nb0(v0: i32):\n  v1 = zext.i64 v0\n  v2 = iconst.i64 3435973837\n  v3 = mul.i64 v1, v2\n  ret v3\nfn @smulk\n  sig (i32) -> i64\nb0(v0: i32):\n  v1 = sext.i64 v0\n  v2 = iconst.i64 -7\n  v3 = mul.i64 v1, v2\n  ret v3\nfn @umulb\n  sig (i32) -> i64\nb0(v0: i32):\n  v1 = zext.i64 v0\n  v2 = iconst.i64 4294967297\n  v3 = mul.i64 v1, v2\n  ret v3\nfn @umulw\n  sig (i32, i32) -> i64\nb0(v0: i32, v1: i32):\n  v2 = zext.i64 v0\n  v3 = zext.i64 v1\n  v4 = mul.i64 v2, v3\n  ret v4\nfn @smulw\n  sig (i32, i32) -> i64\nb0(v0: i32, v1: i32):\n  v2 = sext.i64 v0\n  v3 = sext.i64 v1\n  v4 = mul.i64 v2, v3\n  ret v4\nfn @addsh\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n  v2 = iconst.i64 3\n  v3 = lshr.i64 v1, v2\n  v4 = add.i64 v3, v0\n  ret v4\nfn @subsh\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n  v2 = iconst.i64 5\n  v3 = shl.i64 v1, v2\n  v4 = sub.i64 v0, v3\n  ret v4\nfn @orsh\n  sig (i32, i32) -> i32\nb0(v0: i32, v1: i32):\n  v2 = iconst.i32 3\n  v3 = ashr.i32 v1, v2\n  v4 = or.i32 v0, v3\n  ret v4\nfn @xorsh\n  sig (i32, i32) -> i32\nb0(v0: i32, v1: i32):\n  v2 = iconst.i32 31\n  v3 = shl.i32 v1, v2\n  v4 = xor.i32 v3, v0\n  ret v4\nfn @madsh\n  sig (i64, i64, i64) -> i64\nb0(v0: i64, v1: i64, v2: i64):\n  v3 = iconst.i64 3\n  v4 = shl.i64 v0, v3\n  v5 = mul.i64 v1, v2\n  v6 = add.i64 v4, v5\n  ret v6\n";
    let drv = "#include <stdint.h>\nuint64_t umulw(uint32_t, uint32_t);\nint64_t smulw(int32_t, int32_t);\nuint64_t addsh(uint64_t, uint64_t);\nuint64_t subsh(uint64_t, uint64_t);\nint32_t orsh(int32_t, int32_t);\nuint32_t xorsh(uint32_t, uint32_t);\nuint64_t madsh(uint64_t, uint64_t, uint64_t);\nuint64_t umulk(uint32_t);\nint64_t smulk(int32_t);\nuint64_t umulb(uint32_t);\nint main(void) {\n  uint64_t s = 0x9E3779B97F4A7C15ull;\n  for (int i = 0; i < 1000; i++) {\n    s ^= s << 13; s ^= s >> 7; s ^= s << 17;\n    uint32_t a = (uint32_t)s, b = (uint32_t)(s >> 32);\n    if (umulw(a, b) != (uint64_t)a * b) return 1;\n    if (smulw((int32_t)a, (int32_t)b) != (int64_t)(int32_t)a * (int32_t)b) return 2;\n    if (addsh(s, s * 7) != s + ((s * 7) >> 3)) return 3;\n    if (subsh(s, s * 7) != s - ((s * 7) << 5)) return 4;\n    if (orsh((int32_t)a, (int32_t)b) != ((int32_t)a | ((int32_t)b >> 3))) return 5;\n    if (xorsh(a, b) != (a ^ (b << 31))) return 6;\n    if (madsh(s, a, b) != (s << 3) + (uint64_t)a * b) return 7;\n    if (umulk(a) != (uint64_t)a * 3435973837u) return 8;\n    if (smulk((int32_t)a) != (int64_t)(int32_t)a * -7) return 9;\n    if (umulb(a) != (uint64_t)a * 4294967297ull) return 10;\n  }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A select of a value and that value plus 1, negated or inverted, or of a value and 1 or all ones, is one
// conditional instruction (arm64 `cinc`, `cneg`, `csinv`, `csinc` with the zero register), in 8, 32 and
// 64 bits.
@test
fn conditional_increments_negations_and_inversions_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @iabs fn global\nsym @cinc fn global\nsym @cmp3 fn global\nsym @one fn global\nsym @ones fn global\nsym @inv fn global\nsym @dec fn global\nfn @iabs\n  sig (i64) -> i64\nb0(v0: i64):\n  v1 = iconst.i64 0\n  v2 = icmp.slt v0, v1\n  v3 = sub.i64 v1, v0\n  v4 = select.i64 v2, v3, v0\n  ret v4\nfn @cinc\n  sig (i32, i32, i32) -> i32\nb0(v0: i32, v1: i32, v2: i32):\n  v3 = icmp.ugt v0, v1\n  v4 = iconst.i32 1\n  v5 = add.i32 v2, v4\n  v6 = select.i32 v3, v2, v5\n  ret v6\nfn @cmp3\n  sig (i32, i32) -> i32\nb0(v0: i32, v1: i32):\n  v2 = icmp.slt v0, v1\n  v3 = icmp.sgt v0, v1\n  v4 = zext.i32 v3\n  v5 = iconst.i32 -1\n  v6 = select.i32 v2, v5, v4\n  ret v6\nfn @one\n  sig (i32, i32) -> i32\nb0(v0: i32, v1: i32):\n  v2 = iconst.i32 7\n  v3 = icmp.eq v0, v2\n  v4 = iconst.i32 1\n  v5 = select.i32 v3, v1, v4\n  ret v5\nfn @ones\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n  v2 = iconst.i64 0\n  v3 = icmp.sge v0, v2\n  v4 = iconst.i64 -1\n  v5 = select.i64 v3, v4, v1\n  ret v5\nfn @inv\n  sig (i32, i32) -> i32\nb0(v0: i32, v1: i32):\n  v2 = iconst.i32 100\n  v3 = icmp.ult v0, v2\n  v4 = iconst.i32 -1\n  v5 = xor.i32 v1, v4\n  v6 = select.i32 v3, v5, v1\n  ret v6\nfn @dec\n  sig (i8, i8) -> i8\nb0(v0: i8, v1: i8):\n  v2 = icmp.ugt v0, v1\n  v3 = iconst.i8 -1\n  v4 = sub.i8 v1, v3\n  v5 = select.i8 v2, v4, v1\n  ret v5\n";
    let drv = "#include <stdint.h>\nint64_t iabs(int64_t);\nint32_t cinc(int32_t, int32_t, int32_t);\nint32_t cmp3(int32_t, int32_t);\nint32_t one(int32_t, int32_t);\nint64_t ones(int64_t, int64_t);\nint32_t inv(int32_t, int32_t);\nuint8_t dec(uint8_t, uint8_t);\nint main(void) {\n  int64_t xs[6] = {0, 1, -1, INT64_C(1) << 40, -(INT64_C(1) << 40), INT64_MIN + 1};\n  for (int i = 0; i < 6; i++) {\n    if (iabs(xs[i]) != (xs[i] < 0 ? -xs[i] : xs[i])) return 1;\n    if (ones(xs[i], 5) != (xs[i] >= 0 ? -1 : 5)) return 5;\n  }\n  for (int32_t a = -3; a < 4; a++)\n    for (int32_t b = -3; b < 4; b++) {\n      if (cinc(a, b, 10) != ((uint32_t)a > (uint32_t)b ? 10 : 11)) return 2;\n      if (cmp3(a, b) != (a < b ? -1 : a > b)) return 3;\n      if (one(a + 5, b) != (a + 5 == 7 ? b : 1)) return 4;\n      if (inv(a * 60, b) != ((uint32_t)(a * 60) < 100 ? ~b : b)) return 6;\n    }\n  for (int a = 0; a < 256; a += 5)\n    for (int b = 0; b < 256; b += 7)\n      if (dec((uint8_t)a, (uint8_t)b) != (uint8_t)(a > b ? b + 1 : b)) return 7;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Selects between a value and its negation on the value's sign (x86-64: the negation's sign flag picks, no
// comparison) in 32 and 64 bits, the comparison either way round, `abs` and its negation; and comparisons
// that only 8-bit operations read (x86-64: `setcc` alone, no extension), widened after their `and`, stored,
// branched and selected on.
@test
fn absolute_values_and_byte_comparisons_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @abs32 fn global
sym @nabs64 fn global
sym @absm fn global
sym @nabs32 fn global
sym @all3 fn global
sym @any2 fn global
sym @flags fn global
fn @abs32
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = icmp.slt v0, v1
  v3 = sub.i32 v1, v0
  v4 = select.i32 v2, v3, v0
  ret v4
fn @nabs64
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.sge v0, v1
  v3 = neg.i64 v0
  v4 = select.i64 v2, v3, v0
  ret v4
fn @absm
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.sgt v1, v0
  v3 = sub.i64 v1, v0
  v4 = select.i64 v2, v3, v0
  ret v4
fn @nabs32
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = icmp.sle v0, v1
  v3 = neg.i32 v0
  v4 = select.i32 v2, v0, v3
  ret v4
fn @all3
  sig (i32, i32, i32) -> i64
b0(v0: i32, v1: i32, v2: i32):
  v3 = iconst.i32 1048579
  v4 = icmp.eq v0, v3
  v5 = iconst.i32 1048585
  v6 = icmp.ult v1, v5
  v7 = and.i8 v4, v6
  v8 = iconst.i32 0
  v9 = icmp.ne v2, v8
  v10 = and.i8 v7, v9
  v11 = zext.i64 v10
  ret v11
fn @any2
  sig (i32, i32) -> i64
b0(v0: i32, v1: i32):
  v2 = iconst.i32 1048579
  v3 = icmp.eq v0, v2
  v4 = icmp.ugt v1, v2
  v5 = or.i8 v3, v4
  v6 = zext.i64 v5
  ret v6
fn @flags
  sig (ptr, i32, i32) -> i32
b0(v0: ptr, v1: i32, v2: i32):
  v3 = icmp.slt v1, v2
  store v3, v0 align 0
  v4 = icmp.eq v1, v2
  v5 = or.i8 v3, v4
  v6 = iconst.i64 1
  v7 = ptradd v0, v6 * 1
  store v5, v7 align 0
  br v4, b1, b2
b1:
  v8 = iconst.i32 7
  ret v8
b2:
  v9 = iconst.i32 10
  v10 = iconst.i32 20
  v11 = select.i32 v3, v9, v10
  ret v11
)";
    let drv = "#include <stdint.h>\nint32_t abs32(int32_t);\nint64_t nabs64(int64_t);\nint64_t absm(int64_t);\nint32_t nabs32(int32_t);\nint64_t all3(uint32_t, uint32_t, uint32_t);\nint64_t any2(uint32_t, uint32_t);\nint32_t flags(uint8_t *, int32_t, int32_t);\nint main(void) {\n  int64_t xs[7] = {0, 1, -1, INT64_C(1) << 40, -(INT64_C(1) << 40), INT64_MIN, INT64_MAX};\n  for (int i = 0; i < 7; i++) {\n    int64_t x = xs[i];\n    int32_t y = (int32_t)(x >> 8) | (int32_t)x;\n    if (i == 5) y = INT32_MIN;\n    uint64_t ux = (uint64_t)x, uy = (uint32_t)y;\n    if (abs32(y) != (int32_t)(y < 0 ? 0u - (uint32_t)uy : (uint32_t)uy)) return 1;\n    if (nabs64(x) != (int64_t)(x >= 0 ? 0 - ux : ux)) return 2;\n    if (absm(x) != (int64_t)(x < 0 ? 0 - ux : ux)) return 3;\n    if (nabs32(y) != (y <= 0 ? y : (int32_t)(0u - (uint32_t)uy))) return 4;\n  }\n  for (uint32_t a = 0; a < 6; a++)\n    for (uint32_t b = 6; b < 12; b++)\n      for (uint32_t c = 0; c < 2; c++)\n        if (all3(a | 0x100000u, b | 0x100000u, c << 20) != (int64_t)(a == 3 && b < 9 && c != 0)) return 5;\n  for (uint32_t a = 0; a < 6; a++)\n    for (uint32_t b = 0; b < 6; b++)\n      if (any2(a | 0x100000u, b | 0x100000u) != (int64_t)(a == 3 || b > 3)) return 7;\n  for (int32_t a = -2; a < 3; a++)\n    for (int32_t b = -2; b < 3; b++) {\n      uint8_t m[2] = {9, 9};\n      int32_t r = flags(m, a * 0x10001, b * 0x10001);\n      if (m[0] != (a < b) || m[1] != (a <= b) || r != (a == b ? 7 : a < b ? 10 : 20)) return 6;\n    }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// An `and`, `or` or `xor` of an inverted value (`not`, or `xor` with all ones; arm64 `bic`, `orn`, `eon`) in
// 64, 32 and 8 bits, a right shift of a left shift by at most as much (arm64 `sbfx`, `ubfx`), and a field
// inserted into the other bits of a value (arm64 `bfi`; not with a mask that keeps bits of the field),
// also as a value's truncation extended under an extended field shifted above it (not with bits between
// them), with their results.
@test
fn inverted_operands_and_shifted_fields_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @bic64 fn global\nsym @orn32 fn global\nsym @eon64 fn global\nsym @bicx32 fn global\nsym @bic8 fn global\nsym @sbf32 fn global\nsym @ubf64 fn global\nsym @sbf64 fn global\nsym @ubf32 fn global\nsym @bfi32 fn global\nsym @bfi64 fn global\nsym @nobfi fn global\nsym @bfiz fn global\nsym @bfiz16 fn global\nsym @nobfiz fn global\nfn @bic64\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n  v2 = not.i64 v0\n  v3 = and.i64 v2, v1\n  ret v3\nfn @orn32\n  sig (i32, i32) -> i32\nb0(v0: i32, v1: i32):\n  v2 = not.i32 v1\n  v3 = or.i32 v0, v2\n  ret v3\nfn @eon64\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n  v2 = iconst.i64 -1\n  v3 = xor.i64 v1, v2\n  v4 = xor.i64 v0, v3\n  ret v4\nfn @bicx32\n  sig (i32, i32) -> i32\nb0(v0: i32, v1: i32):\n  v2 = iconst.i32 -1\n  v3 = xor.i32 v0, v2\n  v4 = and.i32 v1, v3\n  ret v4\nfn @bic8\n  sig (i8, i8) -> i8\nb0(v0: i8, v1: i8):\n  v2 = not.i8 v0\n  v3 = and.i8 v2, v1\n  ret v3\nfn @sbf32\n  sig (i32) -> i32\nb0(v0: i32):\n  v1 = iconst.i32 20\n  v2 = shl.i32 v0, v1\n  v3 = iconst.i32 24\n  v4 = ashr.i32 v2, v3\n  ret v4\nfn @ubf64\n  sig (i64) -> i64\nb0(v0: i64):\n  v1 = iconst.i64 3\n  v2 = shl.i64 v0, v1\n  v3 = iconst.i64 60\n  v4 = lshr.i64 v2, v3\n  ret v4\nfn @sbf64\n  sig (i64) -> i64\nb0(v0: i64):\n  v1 = iconst.i64 8\n  v2 = shl.i64 v0, v1\n  v3 = iconst.i64 8\n  v4 = ashr.i64 v2, v3\n  ret v4\nfn @ubf32\n  sig (i32) -> i32\nb0(v0: i32):\n  v1 = iconst.i32 0\n  v2 = shl.i32 v0, v1\n  v3 = iconst.i32 31\n  v4 = lshr.i32 v2, v3\n  ret v4\nfn @bfi32\n  sig (i32, i32) -> i32\nb0(v0: i32, v1: i32):\n  v2 = iconst.i32 4294902015\n  v3 = and.i32 v0, v2\n  v4 = iconst.i32 255\n  v5 = and.i32 v1, v4\n  v6 = iconst.i32 8\n  v7 = shl.i32 v5, v6\n  v8 = or.i32 v3, v7\n  ret v8\nfn @bfi64\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n  v2 = iconst.i64 65535\n  v3 = and.i64 v1, v2\n  v4 = iconst.i64 40\n  v5 = shl.i64 v3, v4\n  v6 = iconst.i64 -72056494526300161\n  v7 = and.i64 v0, v6\n  v8 = or.i64 v5, v7\n  ret v8\nfn @nobfi\n  sig (i32, i32) -> i32\nb0(v0: i32, v1: i32):\n  v2 = iconst.i32 4294901775\n  v3 = and.i32 v0, v2\n  v4 = iconst.i32 255\n  v5 = and.i32 v1, v4\n  v6 = iconst.i32 8\n  v7 = shl.i32 v5, v6\n  v8 = or.i32 v3, v7\n  ret v8\nfn @bfiz\n  sig (i64, i32) -> i64\nb0(v0: i64, v1: i32):\n  v2 = trunc.i32 v0\n  v3 = zext.i64 v2\n  v4 = zext.i64 v1\n  v5 = iconst.i64 32\n  v6 = shl.i64 v4, v5\n  v7 = or.i64 v6, v3\n  ret v7\nfn @bfiz16\n  sig (i32, i16) -> i32\nb0(v0: i32, v1: i16):\n  v2 = trunc.i16 v0\n  v3 = zext.i32 v2\n  v4 = zext.i32 v1\n  v5 = iconst.i32 16\n  v6 = shl.i32 v4, v5\n  v7 = or.i32 v3, v6\n  ret v7\nfn @nobfiz\n  sig (i32, i16) -> i32\nb0(v0: i32, v1: i16):\n  v2 = trunc.i8 v0\n  v3 = zext.i32 v2\n  v4 = zext.i32 v1\n  v5 = iconst.i32 16\n  v6 = shl.i32 v4, v5\n  v7 = or.i32 v3, v6\n  ret v7\n";
    let drv = "#include <stdint.h>\nint64_t bic64(int64_t, int64_t);\nint32_t orn32(int32_t, int32_t);\nint64_t eon64(int64_t, int64_t);\nint32_t bicx32(int32_t, int32_t);\nuint8_t bic8(uint8_t, uint8_t);\nint32_t sbf32(int32_t);\nuint64_t ubf64(uint64_t);\nint64_t sbf64(int64_t);\nuint32_t ubf32(uint32_t);\nuint32_t bfi32(uint32_t, uint32_t);\nuint64_t bfi64(uint64_t, uint64_t);\nuint32_t nobfi(uint32_t, uint32_t);\nuint64_t bfiz(uint64_t, uint32_t);\nuint32_t bfiz16(uint32_t, uint16_t);\nuint32_t nobfiz(uint32_t, uint16_t);\nint main(void) {\n  uint64_t s = 0x9E3779B97F4A7C15u;\n  for (int i = 0; i < 1000; i++) {\n    s ^= s << 13;\n    s ^= s >> 7;\n    s ^= s << 17;\n    uint64_t r = s * 0x2545F4914F6CDD1Du;\n    if (bic64((int64_t)s, (int64_t)r) != (int64_t)(~s & r)) return 1;\n    if (orn32((int32_t)s, (int32_t)r) != (int32_t)((uint32_t)s | ~(uint32_t)r)) return 2;\n    if (eon64((int64_t)s, (int64_t)r) != (int64_t)(s ^ ~r)) return 3;\n    if (bicx32((int32_t)s, (int32_t)r) != (int32_t)((uint32_t)r & ~(uint32_t)s)) return 4;\n    if (bic8((uint8_t)s, (uint8_t)r) != (uint8_t)(~(uint8_t)s & (uint8_t)r)) return 5;\n    if (sbf32((int32_t)s) != (int32_t)((uint32_t)s << 20) >> 24) return 6;\n    if (ubf64(s) != (s << 3) >> 60) return 7;\n    if (sbf64((int64_t)s) != (int64_t)(s << 8) >> 8) return 8;\n    if (ubf32((uint32_t)s) != (uint32_t)s >> 31) return 9;\n    if (bfi32((uint32_t)s, (uint32_t)r) != (((uint32_t)s & 0xffff00ffu) | (((uint32_t)r & 0xffu) << 8))) return 10;\n    if (bfi64(s, r) != ((s & ~(UINT64_C(0xffff) << 40)) | ((r & 0xffff) << 40))) return 11;\n    if (nobfi((uint32_t)s, (uint32_t)r) != (((uint32_t)s & 0xffff000fu) | (((uint32_t)r & 0xffu) << 8))) return 12;\n    if (bfiz(s, (uint32_t)r) != ((s & 0xffffffffu) | ((uint64_t)(uint32_t)r << 32))) return 13;\n    if (bfiz16((uint32_t)s, (uint16_t)r) != (((uint32_t)s & 0xffffu) | ((uint32_t)(uint16_t)r << 16))) return 14;\n    if (nobfiz((uint32_t)s, (uint16_t)r) != ((uint32_t)(uint8_t)s | ((uint32_t)(uint16_t)r << 16))) return 15;\n  }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Products of a loaded operand, in 32 and 64 bits, the load either side (x86-64: `imul` reads the memory),
// and a load's square and a load by a constant, which keep the load apart.
@test
fn products_of_loaded_operands_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @mul32 fn global
sym @mul64 fn global
sym @sq64 fn global
sym @mulk fn global
fn @mul32
  sig (ptr, i32) -> i32
b0(v0: ptr, v1: i32):
  v2 = load.i32 v0 align 2
  v3 = mul.i32 v1, v2
  ret v3
fn @mul64
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = load.i64 v0+8 align 3
  v3 = mul.i64 v2, v1
  ret v3
fn @sq64
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i64 v0 align 3
  v2 = mul.i64 v1, v1
  ret v2
fn @mulk
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.i32 v0 align 2
  v2 = iconst.i32 12345
  v3 = mul.i32 v1, v2
  ret v3
)";
    let drv = "#include <stdint.h>\nuint32_t mul32(const uint32_t *, uint32_t);\nuint64_t mul64(const uint64_t *, uint64_t);\nuint64_t sq64(const uint64_t *);\nuint32_t mulk(const uint32_t *);\nint main(void) {\n  uint64_t s = 0x9E3779B97F4A7C15u;\n  for (int i = 0; i < 100; i++) {\n    s ^= s << 13;\n    s ^= s >> 7;\n    s ^= s << 17;\n    uint64_t m[2] = {s, s * 31};\n    uint32_t w = (uint32_t)(s >> 7);\n    if (mul32(&w, (uint32_t)s) != w * (uint32_t)s) return 1;\n    if (mul64(m, s >> 3) != m[1] * (s >> 3)) return 2;\n    if (sq64(m) != s * s) return 3;\n    if (mulk(&w) != w * 12345u) return 4;\n  }\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Narrow results whose register holds other bits above them (a truncation, a comparison set in a byte):
// the caller extends them (x86-64 returns them as they are, as clang's callers expect), signed or not.
@test
fn narrow_results_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @lo8 fn global
sym @lo16 fn global
sym @hi8 fn global
sym @lt fn global
fn @lo8
  sig (i32) -> i8
b0(v0: i32):
  v1 = trunc.i8 v0
  ret v1
fn @lo16
  sig (i64) -> i16.s
b0(v0: i64):
  v1 = trunc.i16 v0
  ret v1
fn @hi8
  sig (i32) -> i8.s
b0(v0: i32):
  v1 = trunc.i8 v0
  ret v1
fn @lt
  sig (i32, i32) -> i8
b0(v0: i32, v1: i32):
  v2 = icmp.slt v0, v1
  ret v2
)";
    let drv = "#include <stdint.h>\n#include <stdbool.h>\nuint8_t lo8(uint32_t);\nint16_t lo16(int64_t);\nint8_t hi8(int32_t);\nbool lt(int32_t, int32_t);\nint main(void) {\n  if (lo8(0x12345678u) != 0x78) return 1;\n  if ((int)lo16(INT64_C(0x123456789ABCDEF0)) != (int)(int16_t)0xDEF0) return 2;\n  if ((int)hi8((int32_t)0x7FFFFF80) != -128) return 3;\n  if (lt(0x7FFFFF00, 1) != 0 || lt(-5, 3) != 1) return 4;\n  if (lt(-5, 3) + lt(3, -5) * 4 != 1) return 5;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Comparisons of 8- and 16-bit truncations of wider values, under every condition, against each other and
// a constant, into a value, a branch and a conditional comparison: each reads the low bits in the source's
// register (`lv::FOLD_TRUNC`).
@test
fn comparisons_of_truncations_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @c8 fn global
sym @z8 fn global
sym @j8 fn global
sym @c16 fn global
sym @z16 fn global
sym @j16 fn global
fn @c8
  sig (i64, i32) -> i64
b0(v0: i64, v1: i32):
  v2 = trunc.i8 v0
  v3 = trunc.i8 v1
  v4 = iconst.i8 5
  v5 = iconst.i64 0
  v6 = icmp.eq v2, v3
  v7 = zext.i64 v6
  v8 = iconst.i64 0
  v9 = shl.i64 v7, v8
  v10 = or.i64 v5, v9
  v11 = icmp.eq v2, v4
  v12 = zext.i64 v11
  v13 = iconst.i64 1
  v14 = shl.i64 v12, v13
  v15 = or.i64 v10, v14
  v16 = icmp.ne v2, v3
  v17 = zext.i64 v16
  v18 = iconst.i64 2
  v19 = shl.i64 v17, v18
  v20 = or.i64 v15, v19
  v21 = icmp.ne v2, v4
  v22 = zext.i64 v21
  v23 = iconst.i64 3
  v24 = shl.i64 v22, v23
  v25 = or.i64 v20, v24
  v26 = icmp.slt v2, v3
  v27 = zext.i64 v26
  v28 = iconst.i64 4
  v29 = shl.i64 v27, v28
  v30 = or.i64 v25, v29
  v31 = icmp.slt v2, v4
  v32 = zext.i64 v31
  v33 = iconst.i64 5
  v34 = shl.i64 v32, v33
  v35 = or.i64 v30, v34
  v36 = icmp.sle v2, v3
  v37 = zext.i64 v36
  v38 = iconst.i64 6
  v39 = shl.i64 v37, v38
  v40 = or.i64 v35, v39
  v41 = icmp.sle v2, v4
  v42 = zext.i64 v41
  v43 = iconst.i64 7
  v44 = shl.i64 v42, v43
  v45 = or.i64 v40, v44
  v46 = icmp.sgt v2, v3
  v47 = zext.i64 v46
  v48 = iconst.i64 8
  v49 = shl.i64 v47, v48
  v50 = or.i64 v45, v49
  v51 = icmp.sgt v2, v4
  v52 = zext.i64 v51
  v53 = iconst.i64 9
  v54 = shl.i64 v52, v53
  v55 = or.i64 v50, v54
  v56 = icmp.sge v2, v3
  v57 = zext.i64 v56
  v58 = iconst.i64 10
  v59 = shl.i64 v57, v58
  v60 = or.i64 v55, v59
  v61 = icmp.sge v2, v4
  v62 = zext.i64 v61
  v63 = iconst.i64 11
  v64 = shl.i64 v62, v63
  v65 = or.i64 v60, v64
  v66 = icmp.ult v2, v3
  v67 = zext.i64 v66
  v68 = iconst.i64 12
  v69 = shl.i64 v67, v68
  v70 = or.i64 v65, v69
  v71 = icmp.ult v2, v4
  v72 = zext.i64 v71
  v73 = iconst.i64 13
  v74 = shl.i64 v72, v73
  v75 = or.i64 v70, v74
  v76 = icmp.ule v2, v3
  v77 = zext.i64 v76
  v78 = iconst.i64 14
  v79 = shl.i64 v77, v78
  v80 = or.i64 v75, v79
  v81 = icmp.ule v2, v4
  v82 = zext.i64 v81
  v83 = iconst.i64 15
  v84 = shl.i64 v82, v83
  v85 = or.i64 v80, v84
  v86 = icmp.ugt v2, v3
  v87 = zext.i64 v86
  v88 = iconst.i64 16
  v89 = shl.i64 v87, v88
  v90 = or.i64 v85, v89
  v91 = icmp.ugt v2, v4
  v92 = zext.i64 v91
  v93 = iconst.i64 17
  v94 = shl.i64 v92, v93
  v95 = or.i64 v90, v94
  v96 = icmp.uge v2, v3
  v97 = zext.i64 v96
  v98 = iconst.i64 18
  v99 = shl.i64 v97, v98
  v100 = or.i64 v95, v99
  v101 = icmp.uge v2, v4
  v102 = zext.i64 v101
  v103 = iconst.i64 19
  v104 = shl.i64 v102, v103
  v105 = or.i64 v100, v104
  ret v105
fn @z8
  sig (i32) -> i32
b0(v0: i32):
  v1 = trunc.i8 v0
  v2 = iconst.i8 0
  v3 = icmp.eq v1, v2
  br v3, b1, b2
b1:
  v4 = iconst.i32 7
  ret v4
b2:
  v5 = iconst.i32 9
  ret v5
fn @j8
  sig (i64, i64) -> i32
b0(v0: i64, v1: i64):
  v2 = trunc.i8 v0
  v3 = trunc.i8 v1
  v4 = iconst.i8 3
  v5 = iconst.i8 0
  v6 = icmp.slt v2, v4
  v7 = icmp.ne v3, v5
  v8 = and.i8 v6, v7
  v9 = iconst.i32 11
  v10 = iconst.i32 13
  v11 = select.i32 v8, v9, v10
  ret v11
fn @c16
  sig (i64, i32) -> i64
b0(v0: i64, v1: i32):
  v2 = trunc.i16 v0
  v3 = trunc.i16 v1
  v4 = iconst.i16 5
  v5 = iconst.i64 0
  v6 = icmp.eq v2, v3
  v7 = zext.i64 v6
  v8 = iconst.i64 0
  v9 = shl.i64 v7, v8
  v10 = or.i64 v5, v9
  v11 = icmp.eq v2, v4
  v12 = zext.i64 v11
  v13 = iconst.i64 1
  v14 = shl.i64 v12, v13
  v15 = or.i64 v10, v14
  v16 = icmp.ne v2, v3
  v17 = zext.i64 v16
  v18 = iconst.i64 2
  v19 = shl.i64 v17, v18
  v20 = or.i64 v15, v19
  v21 = icmp.ne v2, v4
  v22 = zext.i64 v21
  v23 = iconst.i64 3
  v24 = shl.i64 v22, v23
  v25 = or.i64 v20, v24
  v26 = icmp.slt v2, v3
  v27 = zext.i64 v26
  v28 = iconst.i64 4
  v29 = shl.i64 v27, v28
  v30 = or.i64 v25, v29
  v31 = icmp.slt v2, v4
  v32 = zext.i64 v31
  v33 = iconst.i64 5
  v34 = shl.i64 v32, v33
  v35 = or.i64 v30, v34
  v36 = icmp.sle v2, v3
  v37 = zext.i64 v36
  v38 = iconst.i64 6
  v39 = shl.i64 v37, v38
  v40 = or.i64 v35, v39
  v41 = icmp.sle v2, v4
  v42 = zext.i64 v41
  v43 = iconst.i64 7
  v44 = shl.i64 v42, v43
  v45 = or.i64 v40, v44
  v46 = icmp.sgt v2, v3
  v47 = zext.i64 v46
  v48 = iconst.i64 8
  v49 = shl.i64 v47, v48
  v50 = or.i64 v45, v49
  v51 = icmp.sgt v2, v4
  v52 = zext.i64 v51
  v53 = iconst.i64 9
  v54 = shl.i64 v52, v53
  v55 = or.i64 v50, v54
  v56 = icmp.sge v2, v3
  v57 = zext.i64 v56
  v58 = iconst.i64 10
  v59 = shl.i64 v57, v58
  v60 = or.i64 v55, v59
  v61 = icmp.sge v2, v4
  v62 = zext.i64 v61
  v63 = iconst.i64 11
  v64 = shl.i64 v62, v63
  v65 = or.i64 v60, v64
  v66 = icmp.ult v2, v3
  v67 = zext.i64 v66
  v68 = iconst.i64 12
  v69 = shl.i64 v67, v68
  v70 = or.i64 v65, v69
  v71 = icmp.ult v2, v4
  v72 = zext.i64 v71
  v73 = iconst.i64 13
  v74 = shl.i64 v72, v73
  v75 = or.i64 v70, v74
  v76 = icmp.ule v2, v3
  v77 = zext.i64 v76
  v78 = iconst.i64 14
  v79 = shl.i64 v77, v78
  v80 = or.i64 v75, v79
  v81 = icmp.ule v2, v4
  v82 = zext.i64 v81
  v83 = iconst.i64 15
  v84 = shl.i64 v82, v83
  v85 = or.i64 v80, v84
  v86 = icmp.ugt v2, v3
  v87 = zext.i64 v86
  v88 = iconst.i64 16
  v89 = shl.i64 v87, v88
  v90 = or.i64 v85, v89
  v91 = icmp.ugt v2, v4
  v92 = zext.i64 v91
  v93 = iconst.i64 17
  v94 = shl.i64 v92, v93
  v95 = or.i64 v90, v94
  v96 = icmp.uge v2, v3
  v97 = zext.i64 v96
  v98 = iconst.i64 18
  v99 = shl.i64 v97, v98
  v100 = or.i64 v95, v99
  v101 = icmp.uge v2, v4
  v102 = zext.i64 v101
  v103 = iconst.i64 19
  v104 = shl.i64 v102, v103
  v105 = or.i64 v100, v104
  ret v105
fn @z16
  sig (i32) -> i32
b0(v0: i32):
  v1 = trunc.i16 v0
  v2 = iconst.i16 0
  v3 = icmp.eq v1, v2
  br v3, b1, b2
b1:
  v4 = iconst.i32 7
  ret v4
b2:
  v5 = iconst.i32 9
  ret v5
fn @j16
  sig (i64, i64) -> i32
b0(v0: i64, v1: i64):
  v2 = trunc.i16 v0
  v3 = trunc.i16 v1
  v4 = iconst.i16 3
  v5 = iconst.i16 0
  v6 = icmp.slt v2, v4
  v7 = icmp.ne v3, v5
  v8 = and.i8 v6, v7
  v9 = iconst.i32 11
  v10 = iconst.i32 13
  v11 = select.i32 v8, v9, v10
  ret v11
)";
    let drv = M"(#include <stdint.h>
int64_t c8(int64_t, int32_t);
int32_t z8(int32_t);
int32_t j8(int64_t, int64_t);
int64_t c16(int64_t, int32_t);
int32_t z16(int32_t);
int32_t j16(int64_t, int64_t);
static int64_t want8(int64_t x, int32_t y) {
  int8_t sa = (int8_t)x, sb = (int8_t)y, sk = 5;
  uint8_t ua = (uint8_t)x, ub = (uint8_t)y, uk = 5;
  int64_t r = 0; int bit = 0;
  r |= (int64_t)(ua == ub) << bit++;
  r |= (int64_t)(ua == uk) << bit++;
  r |= (int64_t)(ua != ub) << bit++;
  r |= (int64_t)(ua != uk) << bit++;
  r |= (int64_t)(sa < sb) << bit++;
  r |= (int64_t)(sa < sk) << bit++;
  r |= (int64_t)(sa <= sb) << bit++;
  r |= (int64_t)(sa <= sk) << bit++;
  r |= (int64_t)(sa > sb) << bit++;
  r |= (int64_t)(sa > sk) << bit++;
  r |= (int64_t)(sa >= sb) << bit++;
  r |= (int64_t)(sa >= sk) << bit++;
  r |= (int64_t)(ua < ub) << bit++;
  r |= (int64_t)(ua < uk) << bit++;
  r |= (int64_t)(ua <= ub) << bit++;
  r |= (int64_t)(ua <= uk) << bit++;
  r |= (int64_t)(ua > ub) << bit++;
  r |= (int64_t)(ua > uk) << bit++;
  r |= (int64_t)(ua >= ub) << bit++;
  r |= (int64_t)(ua >= uk) << bit++;
  return r;
}
static int64_t want16(int64_t x, int32_t y) {
  int16_t sa = (int16_t)x, sb = (int16_t)y, sk = 5;
  uint16_t ua = (uint16_t)x, ub = (uint16_t)y, uk = 5;
  int64_t r = 0; int bit = 0;
  r |= (int64_t)(ua == ub) << bit++;
  r |= (int64_t)(ua == uk) << bit++;
  r |= (int64_t)(ua != ub) << bit++;
  r |= (int64_t)(ua != uk) << bit++;
  r |= (int64_t)(sa < sb) << bit++;
  r |= (int64_t)(sa < sk) << bit++;
  r |= (int64_t)(sa <= sb) << bit++;
  r |= (int64_t)(sa <= sk) << bit++;
  r |= (int64_t)(sa > sb) << bit++;
  r |= (int64_t)(sa > sk) << bit++;
  r |= (int64_t)(sa >= sb) << bit++;
  r |= (int64_t)(sa >= sk) << bit++;
  r |= (int64_t)(ua < ub) << bit++;
  r |= (int64_t)(ua < uk) << bit++;
  r |= (int64_t)(ua <= ub) << bit++;
  r |= (int64_t)(ua <= uk) << bit++;
  r |= (int64_t)(ua > ub) << bit++;
  r |= (int64_t)(ua > uk) << bit++;
  r |= (int64_t)(ua >= ub) << bit++;
  r |= (int64_t)(ua >= uk) << bit++;
  return r;
}
int main(void) {
  static const int64_t xs[] = {0, 1, 5, 6, -1, -5, 127, 128, 255, 256, 0x7FFF, 0x8000, 0xFFFF, 0x10005, -0x10000, 0x123456789ABCDEF0};
  for (int i = 0; i < 16; i++)
    for (int j = 0; j < 16; j++) {
      int64_t x = xs[i], y = xs[j];
      if (c8(x, (int32_t)y) != want8(x, (int32_t)y)) return 8;
      if (z8((int32_t)x) != ((int8_t)x == 0 ? 7 : 9)) return 9;
      if (j8(x, y) != ((int8_t)x < 3 && (int8_t)y != 0 ? 11 : 13)) return 10;
      if (c16(x, (int32_t)y) != want16(x, (int32_t)y)) return 16;
      if (z16((int32_t)x) != ((int16_t)x == 0 ? 7 : 9)) return 17;
      if (j16(x, y) != ((int16_t)x < 3 && (int16_t)y != 0 ? 11 : 13)) return 18;
    }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Sums and differences of two-word values: the high words with the low words' carry or borrow (`addo`,
// `subo` and the extension of their flag), 64 and 32 bits, either operand order, a constant high word, and
// a comparison between, which sets the flags, so that sum does not fold (`lv::FOLD_ADC`: `adc`, `sbc`,
// x86-64 `sbb`).
@test
fn sums_with_a_carry_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @add64 fn global
sym @sub64 fn global
sym @add32 fn global
sym @addk fn global
sym @mixed fn global
fn @add64
  sig (ptr, i64, i64, i64, i64) -> void
b0(v0: ptr, v1: i64, v2: i64, v3: i64, v4: i64):
  v5, v6 = addo.u.i64 v1, v3
  v7, v8 = addo.u.i64 v2, v4
  v9 = zext.i64 v6
  v10, v11 = addo.u.i64 v9, v7
  store v5, v0 align 3
  store v10, v0+8 align 3
  ret
fn @sub64
  sig (ptr, i64, i64, i64, i64) -> void
b0(v0: ptr, v1: i64, v2: i64, v3: i64, v4: i64):
  v5, v6 = subo.u.i64 v1, v3
  v7 = sub.i64 v2, v4
  v8 = zext.i64 v6
  v9 = sub.i64 v7, v8
  store v5, v0 align 3
  store v9, v0+8 align 3
  ret
fn @add32
  sig (ptr, i32, i32, i32, i32) -> void
b0(v0: ptr, v1: i32, v2: i32, v3: i32, v4: i32):
  v5, v6 = addo.u.i32 v1, v3
  v7 = zext.i32 v6
  v8 = add.i32 v2, v4
  v9 = add.i32 v8, v7
  store v5, v0 align 2
  store v9, v0+4 align 2
  ret
fn @addk
  sig (ptr, i64, i64, i64) -> void
b0(v0: ptr, v1: i64, v2: i64, v3: i64):
  v4 = iconst.i64 0
  v5, v6 = addo.u.i64 v1, v3
  v7 = add.i64 v2, v4
  v8 = zext.i64 v6
  v9 = add.i64 v7, v8
  store v5, v0 align 3
  store v9, v0+8 align 3
  ret
fn @mixed
  sig (ptr, i64, i64, i64, i64) -> void
b0(v0: ptr, v1: i64, v2: i64, v3: i64, v4: i64):
  v5, v6 = addo.u.i64 v1, v3
  v7 = icmp.ult v2, v4
  v8 = add.i64 v2, v4
  v9 = zext.i64 v6
  v10 = add.i64 v8, v9
  v11 = zext.i64 v7
  store v5, v0 align 3
  store v10, v0+8 align 3
  store v11, v0+16 align 3
  ret
)";
    let drv = M"(#include <stdint.h>
void add64(uint64_t *, uint64_t, uint64_t, uint64_t, uint64_t);
void sub64(uint64_t *, uint64_t, uint64_t, uint64_t, uint64_t);
void add32(uint32_t *, uint32_t, uint32_t, uint32_t, uint32_t);
void addk(uint64_t *, uint64_t, uint64_t, uint64_t);
void mixed(uint64_t *, uint64_t, uint64_t, uint64_t, uint64_t);
int main(void) {
  static const uint64_t xs[] = {0, 1, 2, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 0x100000000ull, 0x7FFFFFFFFFFFFFFFull, 0x8000000000000000ull, 0xFFFFFFFFFFFFFFFEull, 0xFFFFFFFFFFFFFFFFull, 0x123456789ABCDEFull};
  for (int i = 0; i < 12; i++)
    for (int j = 0; j < 12; j++) {
      uint64_t x = xs[i], y = xs[j], h1 = xs[(i + 3) % 12], h2 = xs[(j + 5) % 12];
      unsigned __int128 a = (unsigned __int128)h1 << 64 | x, b = (unsigned __int128)h2 << 64 | y;
      uint64_t r[3];
      add64(r, x, h1, y, h2);
      unsigned __int128 s = a + b;
      if (r[0] != (uint64_t)s || r[1] != (uint64_t)(s >> 64)) return 1;
      sub64(r, x, h1, y, h2);
      unsigned __int128 d = a - b;
      if (r[0] != (uint64_t)d || r[1] != (uint64_t)(d >> 64)) return 2;
      uint32_t q[2];
      add32(q, (uint32_t)x, (uint32_t)h1, (uint32_t)y, (uint32_t)h2);
      uint64_t s32 = ((uint64_t)(uint32_t)h1 << 32 | (uint32_t)x) + ((uint64_t)(uint32_t)h2 << 32 | (uint32_t)y);
      if (q[0] != (uint32_t)s32 || q[1] != (uint32_t)(s32 >> 32)) return 3;
      addk(r, x, h1, y);
      unsigned __int128 sk = a + y;
      if (r[0] != (uint64_t)sk || r[1] != (uint64_t)(sk >> 64)) return 4;
      mixed(r, x, h1, y, h2);
      uint64_t lo = x + y, hi = h1 + h2 + (lo < x);
      if (r[0] != lo || r[1] != hi || r[2] != (h1 < h2)) return 5;
    }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Sums and differences of four words with the carry or borrow of each word into the next, as std's limb
// loop gives them (`IntBits::add_carry`, `sub_borrow`): the loads between the words, each word's carry
// the `or` of its two sums' (`lv::FOLD_ADC`'s chains). arm64 adds with ADDS, ADCS and ADC and subtracts
// with SUBS, SBCS and SBC, its loads in pairs across the sums; the carry or borrow out is one CSET, and a
// branch on it reads the flags; a difference from 0 is NEGS and NGC. x86-64 chains ADD and ADC, SUB and
// SBB, its carry out one SETB. Exact sums and differences of the C driver's words, natively and on wasm32.
@test
fn carry_chains_keep_the_carry_in_the_flags() {
    let lir = M"(lir ptr 8
sym @add4 fn global
sym @sub4 fn global
sym @fits2 fn global
sym @neg2 fn global
fn @add4
  sig (ptr, ptr, ptr) -> i64
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.i64 v0 align 3
  v4 = load.i64 v1 align 3
  v5, v6 = addo.u.i64 v3, v4
  v7 = zext.i64 v6
  v8 = load.i64 v0+8 align 3
  v9 = load.i64 v1+8 align 3
  v10, v11 = addo.u.i64 v8, v9
  v12 = zext.i64 v11
  v13, v14 = addo.u.i64 v10, v7
  v15 = zext.i64 v14
  v16 = or.i64 v12, v15
  v17 = load.i64 v0+16 align 3
  v18 = load.i64 v1+16 align 3
  v19, v20 = addo.u.i64 v17, v18
  v21 = zext.i64 v20
  v22, v23 = addo.u.i64 v19, v16
  v24 = zext.i64 v23
  v25 = or.i64 v21, v24
  v26 = load.i64 v0+24 align 3
  v27 = load.i64 v1+24 align 3
  v28, v29 = addo.u.i64 v26, v27
  v30 = zext.i64 v29
  v31, v32 = addo.u.i64 v28, v25
  v33 = zext.i64 v32
  v34 = or.i64 v30, v33
  store v5, v2 align 3
  store v13, v2+8 align 3
  store v22, v2+16 align 3
  store v31, v2+24 align 3
  ret v34
fn @sub4
  sig (ptr, ptr, ptr) -> i64
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.i64 v0 align 3
  v4 = load.i64 v1 align 3
  v5, v6 = subo.u.i64 v3, v4
  v7 = zext.i64 v6
  v8 = load.i64 v0+8 align 3
  v9 = load.i64 v1+8 align 3
  v10, v11 = subo.u.i64 v8, v9
  v12 = zext.i64 v11
  v13, v14 = subo.u.i64 v10, v7
  v15 = zext.i64 v14
  v16 = or.i64 v12, v15
  v17 = load.i64 v0+16 align 3
  v18 = load.i64 v1+16 align 3
  v19, v20 = subo.u.i64 v17, v18
  v21 = zext.i64 v20
  v22, v23 = subo.u.i64 v19, v16
  v24 = zext.i64 v23
  v25 = or.i64 v21, v24
  v26 = load.i64 v0+24 align 3
  v27 = load.i64 v1+24 align 3
  v28, v29 = subo.u.i64 v26, v27
  v30 = zext.i64 v29
  v31, v32 = subo.u.i64 v28, v25
  v33 = zext.i64 v32
  v34 = or.i64 v30, v33
  store v5, v2 align 3
  store v13, v2+8 align 3
  store v22, v2+16 align 3
  store v31, v2+24 align 3
  ret v34
fn @fits2
  sig (ptr, ptr) -> i32
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 0
  v3 = load.i64 v0 align 3
  v4 = load.i64 v1 align 3
  v5, v6 = addo.u.i64 v3, v4
  v7 = zext.i64 v6
  v8 = load.i64 v0+8 align 3
  v9 = load.i64 v1+8 align 3
  v10, v11 = addo.u.i64 v8, v9
  v12 = zext.i64 v11
  v13, v14 = addo.u.i64 v10, v7
  v15 = zext.i64 v14
  v16 = or.i64 v12, v15
  v17 = icmp.ne v16, v2
  br v17, b1, b2
b1:
  v18 = iconst.i32 0
  ret v18
b2:
  v19 = iconst.i32 1
  ret v19
fn @neg2
  sig (ptr, i64, i64) -> void
b0(v0: ptr, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4, v5 = subo.u.i64 v3, v1
  v6 = zext.i64 v5
  v7 = sub.i64 v3, v2
  v8 = sub.i64 v7, v6
  store v4, v0 align 3
  store v8, v0+8 align 3
  ret
)";
    let mut a = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a),
        "the arm64 object",
    );
    assert_eq(elf_text_count(&a, 0xFFE0FC00, 0xBA000000), 4); // ADCS: three in add4, one in fits2
    assert_eq(elf_text_count(&a, 0xFFE0FC00, 0xFA000000), 3); // SBCS
    assert_eq(elf_text_count(&a, 0xFFE0FC00, 0x9A000000), 0); // ADC: every word's carry goes on
    assert_eq(elf_text_count(&a, 0xFFE0FFE0, 0xDA0003E0), 1); // NGC (SBC from xzr)
    assert_eq(elf_text_count(&a, 0xFFE0FFE0, 0xEB0003E0), 1); // NEGS
    assert_eq(elf_text_count(&a, 0xFFFF0FE0, 0x1A9F07E0), 2); // CSET: each carry out, but the branch's
    assert(elf_text_count(&a, 0xFFC00000, 0xA9400000) >= 8, "the loads in pairs");
    let mut x = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut x),
        "the x86-64 object",
    );
    let (at, size) = elf_text(&x);
    let (mut adc, mut sbb, mut setb): (u32, u32, u32) = (0, 0, 0);
    for k in at..at + size - 2 {
        // ADC and SBB of 64 bits: REX.W, 11 or 13 (19 or 1B), mod 11 or a memory operand; SETB: 0F 92.
        let w = (x[k] & 0xF8) == 0x48;
        adc += (w && (x[k + 1] == 0x11 || x[k + 1] == 0x13)) as u32;
        sbb += (w && (x[k + 1] == 0x19 || x[k + 1] == 0x1B)) as u32;
        setb += (x[k] == 0x0F && x[k + 1] == 0x92) as u32;
    }
    assert(adc >= 4 && sbb >= 4, "the chains add with the carry");
    assert_eq(setb, 2);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
uint64_t add4(const uint64_t *, const uint64_t *, uint64_t *);
uint64_t sub4(const uint64_t *, const uint64_t *, uint64_t *);
int fits2(const uint64_t *, const uint64_t *);
void neg2(uint64_t *, uint64_t, uint64_t);
int main(void) {
  static const uint64_t ws[] = {0, 1, 2, 0x7FFFFFFFFFFFFFFFull, 0x8000000000000000ull, 0xFFFFFFFFFFFFFFFEull, 0xFFFFFFFFFFFFFFFFull, 0x123456789ABCDEFull};
  for (int i = 0; i < 8 * 8 * 8; i++) {
    uint64_t a[4], b[4], r[4], s[4];
    for (int k = 0; k < 4; k++) {
      a[k] = ws[(i >> (k % 3 * 3)) % 8];
      b[k] = ws[(i * 5 + k) % 8];
    }
    unsigned c = 0, d = 0;
    for (int k = 0; k < 4; k++) {
      unsigned __int128 t = (unsigned __int128)a[k] + b[k] + c;
      s[k] = (uint64_t)t;
      c = (unsigned)(t >> 64);
    }
    if (add4(a, b, r) != c) return 1;
    for (int k = 0; k < 4; k++) if (r[k] != s[k]) return 2;
    for (int k = 0; k < 4; k++) {
      unsigned __int128 t = (unsigned __int128)a[k] - b[k] - d;
      s[k] = (uint64_t)t;
      d = a[k] < b[k] || a[k] - b[k] < d;
    }
    if (sub4(a, b, r) != d) return 3;
    for (int k = 0; k < 4; k++) if (r[k] != s[k]) return 4;
    unsigned __int128 x = (unsigned __int128)a[1] << 64 | a[0], y = (unsigned __int128)b[1] << 64 | b[0];
    if (fits2(a, b) != (x + y >= x)) return 5;
    neg2(r, a[0], a[1]);
    if (r[0] != (uint64_t)-x || r[1] != (uint64_t)(-x >> 64)) return 6;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Sums and differences whose higher words add only the carry or borrow (`u256 + 1`, `- u64`), as std's
// limb loop gives them once the sums with 0 fold: each word goes on in the chain (`lv::adc_word`). arm64
// adds the word and xzr with ADCS and ADC and subtracts with SBCS and SBC; x86-64 with ADC and SBB of 0. A
// carry out that no next word takes is one CSET or SETB. Exact results of the C driver's words.
@test
fn carry_chains_take_words_alone() {
    let lir = M"(lir ptr 8
sym @inc4 fn global
sym @dec4 fn global
sym @inc2c fn global
fn @inc4
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 1
  v3 = load.i64 v0 align 3
  v4, v5 = addo.u.i64 v3, v2
  v6 = zext.i64 v5
  v7 = load.i64 v0+8 align 3
  v8, v9 = addo.u.i64 v7, v6
  v10 = zext.i64 v9
  v11 = load.i64 v0+16 align 3
  v12, v13 = addo.u.i64 v11, v10
  v14 = zext.i64 v13
  v15 = load.i64 v0+24 align 3
  v16, v17 = addo.u.i64 v15, v14
  store v4, v1 align 3
  store v8, v1+8 align 3
  store v12, v1+16 align 3
  store v16, v1+24 align 3
  ret
fn @dec4
  sig (ptr, i64, ptr) -> void
b0(v0: ptr, v1: i64, v2: ptr):
  v3 = load.i64 v0 align 3
  v4, v5 = subo.u.i64 v3, v1
  v6 = zext.i64 v5
  v7 = load.i64 v0+8 align 3
  v8, v9 = subo.u.i64 v7, v6
  v10 = zext.i64 v9
  v11 = load.i64 v0+16 align 3
  v12, v13 = subo.u.i64 v11, v10
  v14 = zext.i64 v13
  v15 = load.i64 v0+24 align 3
  v16, v17 = subo.u.i64 v15, v14
  store v4, v2 align 3
  store v8, v2+8 align 3
  store v12, v2+16 align 3
  store v16, v2+24 align 3
  ret
fn @inc2c
  sig (ptr, ptr) -> i64
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 1
  v3 = load.i64 v0 align 3
  v4, v5 = addo.u.i64 v3, v2
  v6 = zext.i64 v5
  v7 = load.i64 v0+8 align 3
  v8, v9 = addo.u.i64 v7, v6
  v10 = zext.i64 v9
  store v4, v1 align 3
  store v8, v1+8 align 3
  ret v10
)";
    let mut a = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a),
        "the arm64 object",
    );
    assert_eq(elf_text_count(&a, 0xFFFFFC00, 0xBA1F0000), 3); // ADCS of xzr: two in inc4, one in inc2c
    assert_eq(elf_text_count(&a, 0xFFFFFC00, 0x9A1F0000), 1); // ADC of xzr
    assert_eq(elf_text_count(&a, 0xFFFFFC00, 0xFA1F0000), 2); // SBCS of xzr
    assert_eq(elf_text_count(&a, 0xFFFFFC00, 0xDA1F0000), 1); // SBC of xzr
    assert_eq(elf_text_count(&a, 0xFFFF0FE0, 0x1A9F07E0), 1); // CSET: inc2c's carry out
    let mut x = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut x),
        "the x86-64 object",
    );
    let (at, size) = elf_text(&x);
    let (mut adc0, mut sbb0, mut setb): (u32, u32, u32) = (0, 0, 0);
    for k in at..at + size - 3 {
        // ADC and SBB of 64 bits and the immediate 0: REX.W, 83 /2 or /3 of a register, 00; SETB: 0F 92.
        let r0 = (x[k] & 0xF8) == 0x48 && x[k + 1] == 0x83 && (x[k + 2] & 0xC0) == 0xC0 && x[k + 3] == 0;
        adc0 += (r0 && (x[k + 2] >> 3 & 7) == 2) as u32;
        sbb0 += (r0 && (x[k + 2] >> 3 & 7) == 3) as u32;
        setb += (x[k] == 0x0F && x[k + 1] == 0x92) as u32;
    }
    assert_eq(adc0, 4);
    assert_eq(sbb0, 3);
    assert_eq(setb, 1);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
void inc4(const uint64_t *, uint64_t *);
void dec4(const uint64_t *, uint64_t, uint64_t *);
uint64_t inc2c(const uint64_t *, uint64_t *);
int main(void) {
  static const uint64_t ws[] = {0, 1, 0x7FFFFFFFFFFFFFFFull, 0xFFFFFFFFFFFFFFFEull, 0xFFFFFFFFFFFFFFFFull};
  for (int i = 0; i < 5 * 5 * 5 * 5; i++) {
    uint64_t a[4], r[4], s[4];
    for (int k = 0, n = i; k < 4; k++, n /= 5) a[k] = ws[n % 5];
    unsigned c = 1, d = 0;
    uint64_t w = ws[i % 5];
    for (int k = 0; k < 4; k++) {
      s[k] = a[k] + c;
      c = c && s[k] == 0;
    }
    inc4(a, r);
    for (int k = 0; k < 4; k++) if (r[k] != s[k]) return 1;
    for (int k = 0; k < 4; k++) {
      uint64_t b = k == 0 ? w : 0;
      s[k] = a[k] - b - d;
      d = a[k] < b || a[k] - b < d;
    }
    dec4(a, w, r);
    for (int k = 0; k < 4; k++) if (r[k] != s[k]) return 2;
    unsigned __int128 x = (unsigned __int128)a[1] << 64 | a[0], y = x + 1;
    if (inc2c(a, r) != (y == 0) || r[0] != (uint64_t)y || r[1] != (uint64_t)(y >> 64)) return 3;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A checked sum of four words whose words a later block stores (`checked_add`): each word's sum keeps its
// register to the branch on the carry, and each word loads into the register of the sum that writes over it
// (x86-64 `Gen::over_user`), so the pointers stay in their registers: no stack slot holds one. The sums and
// carries of the C driver's words.
@test
fn checked_word_sums_load_into_their_homes() {
    let lir = M"(lir ptr 8
sym @chk4 fn global
fn @chk4
  sig (ptr, ptr, ptr) -> i32
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.i64 v0 align 3
  v4 = load.i64 v1 align 3
  v5, v6 = addo.u.i64 v3, v4
  v7 = zext.i64 v6
  v8 = load.i64 v0+8 align 3
  v9 = load.i64 v1+8 align 3
  v10, v11 = addo.u.i64 v8, v9
  v12 = zext.i64 v11
  v13, v14 = addo.u.i64 v10, v7
  v15 = zext.i64 v14
  v16 = or.i64 v12, v15
  v17 = load.i64 v0+16 align 3
  v18 = load.i64 v1+16 align 3
  v19, v20 = addo.u.i64 v17, v18
  v21 = zext.i64 v20
  v22, v23 = addo.u.i64 v19, v16
  v24 = zext.i64 v23
  v25 = or.i64 v21, v24
  v26 = load.i64 v0+24 align 3
  v27 = load.i64 v1+24 align 3
  v28, v29 = addo.u.i64 v26, v27
  v30 = zext.i64 v29
  v31, v32 = addo.u.i64 v28, v25
  v33 = zext.i64 v32
  v34 = or.i64 v30, v33
  v35 = iconst.i64 0
  v36 = icmp.ne v34, v35
  br v36, b1, b2
b1:
  v37 = iconst.i32 0
  ret v37
b2:
  store v5, v2 align 3
  store v13, v2+8 align 3
  store v22, v2+16 align 3
  store v31, v2+24 align 3
  v38 = iconst.i32 1
  ret v38
)";
    let mut x = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut x),
        "the x86-64 object",
    );
    let (at, size) = elf_text(&x);
    let mut spills: u32 = 0;
    for k in at..at + size - 3 {
        // MOV to or from [rsp + d]: REX.W, 89 or 8B, a memory ModRM of r/m 100, the SIB of base rsp (24).
        spills += ((x[k] & 0xF8) == 0x48 && (x[k + 1] == 0x89 || x[k + 1] == 0x8B) && (x[k + 2] & 0x07) == 4 && (x[k + 2] & 0xC0) != 0xC0 && x[k + 3] == 0x24) as u32;
    }
    assert_eq(spills, 0);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int chk4(const uint64_t *, const uint64_t *, uint64_t *);
int main(void) {
  static const uint64_t ws[] = {0, 1, 0x7FFFFFFFFFFFFFFFull, 0xFFFFFFFFFFFFFFFFull};
  for (int i = 0; i < 4 * 4 * 4 * 4 * 4; i++) {
    uint64_t a[4], b[4], r[4] = {7, 7, 7, 7}, s[4];
    for (int k = 0, n = i; k < 4; k++, n /= 4) {
      a[k] = ws[n % 4];
      b[k] = ws[(n + i / 256) % 4];
    }
    unsigned c = 0;
    for (int k = 0; k < 4; k++) {
      unsigned __int128 t = (unsigned __int128)a[k] + b[k] + c;
      s[k] = (uint64_t)t;
      c = (unsigned)(t >> 64);
    }
    if (chk4(a, b, r) != !c) return 1;
    for (int k = 0; k < 4; k++) if (r[k] != (c ? 7 : s[k])) return 2;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A 128-bit division of two values joined from their words, its quotient split again, as `lir::pairs` gives
// an operation without a word form (`hi << 64 | lo`, `trunc(q >> 64)`): each join stores its two words and the
// high word loads from the quotient's memory (`lv::FOLD_PAIR`), no shift by the constant 64 (arm64 LSLV,
// LSRV; x86-64 SHL, SHR or SHLD by cl). The quotients and remainders of the C driver's values.
@test
fn joined_words_divide_without_shifts() {
    let lir = M"(lir ptr 8
sym @divmod2 fn global
fn @divmod2
  sig (ptr, i64, i64, i64, i64) -> void
b0(v0: ptr, v1: i64, v2: i64, v3: i64, v4: i64):
  v5 = wconst.i128 0x40, 0x0
  v6 = zext.i128 v1
  v7 = zext.i128 v2
  v8 = shl.i128 v7, v5
  v9 = or.i128 v8, v6
  v10 = zext.i128 v3
  v11 = zext.i128 v4
  v12 = shl.i128 v11, v5
  v13 = or.i128 v12, v10
  v14 = udiv.i128 v9, v13
  v15 = trunc.i64 v14
  v16 = lshr.i128 v14, v5
  v17 = trunc.i64 v16
  v18 = urem.i128 v9, v13
  v19 = trunc.i64 v18
  v20 = lshr.i128 v18, v5
  v21 = trunc.i64 v20
  store v15, v0 align 3
  store v17, v0+8 align 3
  store v19, v0+16 align 3
  store v21, v0+24 align 3
  ret
)";
    let mut a = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a),
        "the arm64 object",
    );
    assert_eq(elf_text_count(&a, 0xFFE0F800, 0x9AC02000), 0); // LSLV, LSRV
    let mut x = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut x),
        "the x86-64 object",
    );
    let (at, size) = elf_text(&x);
    let mut by_cl: u32 = 0;
    for k in at..at + size - 2 {
        // REX.W D3 /4 or /5 (SHL, SHR by cl); 0F A5 and AD (SHLD, SHRD by cl).
        by_cl += ((x[k] & 0xF8) == 0x48 && x[k + 1] == 0xD3 && (x[k + 2] >> 3 & 6) == 4 || x[k] == 0x0F && (x[k + 1] == 0xA5 || x[k + 1] == 0xAD)) as u32;
    }
    assert_eq(by_cl, 0);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    // Microsoft x64 code divides through the runtime's `__sc_<name>`, which the driver defines.
    let drv = M"(#include <stdint.h>
#ifdef _WIN32
typedef unsigned __int128 u128;
void __sc_udivti3(u128 *o, const u128 *a, const u128 *b) { *o = *a / *b; }
void __sc_umodti3(u128 *o, const u128 *a, const u128 *b) { *o = *a % *b; }
#endif
void divmod2(uint64_t *, uint64_t, uint64_t, uint64_t, uint64_t);
int main(void) {
  static const uint64_t ws[] = {0, 1, 3, 0x7FFFFFFFFFFFFFFFull, 0x8000000000000000ull, 0xFFFFFFFFFFFFFFFFull, 0x123456789ABCDEFull};
  for (int i = 0; i < 7 * 7 * 7 * 7; i++) {
    uint64_t al = ws[i % 7], ah = ws[i / 7 % 7], bl = ws[i / 49 % 7], bh = ws[i / 343];
    if (bl == 0 && bh == 0) continue;
    unsigned __int128 a = (unsigned __int128)ah << 64 | al, b = (unsigned __int128)bh << 64 | bl, q = a / b, r = a % b;
    uint64_t o[4];
    divmod2(o, al, ah, bl, bh);
    if (o[0] != (uint64_t)q || o[1] != (uint64_t)(q >> 64) || o[2] != (uint64_t)r || o[3] != (uint64_t)(r >> 64)) return 1;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Fills, copies and overlapping moves of run-time sizes (`memset`, `memcpy`, `memcpy` with MEM_OVERLAP):
// the C routines on arm64 and x86-64, the bulk memory forms on wasm32 (`memory.fill`, `memory.copy`).
// Right before a return, with sibling calls, the routine is one (no `BL` on arm64), but for a copy out of
// the frame (`stage`), which the epilogue would free first.
@test
fn memory_operations_of_run_time_sizes_run() {
    let lir = M"(lir ptr 8
sym @fill fn global
sym @copy fn global
sym @move fn global
sym @stage fn global
fn @fill
  sig (ptr, i8, i64) -> void
b0(v0: ptr, v1: i8, v2: i64):
  memset v0, v1, v2
  ret
fn @copy
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  memcpy v0, v1, v2
  ret
fn @move
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  memcpy.overlap v0, v1, v2
  ret
fn @stage
  sig (ptr, i64) -> void
  slot s0 size 64 align 3
b0(v0: ptr, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i8 9
  v4 = iconst.i64 64
  memset v2, v3, v4
  memcpy v0, v2, v1
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), TAIL, &mut obj),
        "the arm64 object",
    );
    assert_eq(elf_text_count(&obj, 0xFC000000, 0x94000000), 1);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
#include <string.h>
void fill(uint8_t *, int8_t, int64_t);
void copy(uint8_t *, const uint8_t *, int64_t);
void move(uint8_t *, const uint8_t *, int64_t);
void stage(uint8_t *, int64_t);
int main(void) {
  for (int64_t n = 0; n < 40; n++) {
    uint8_t a[64], b[64], c[64];
    for (int k = 0; k < 64; k++) { a[k] = (uint8_t)k; b[k] = (uint8_t)(200 - k); }
    memcpy(c, a, 64);
    fill(a + 3, (int8_t)0x5A, n);
    for (int k = 0; k < 64; k++) if (a[k] != (k >= 3 && k < 3 + n ? 0x5A : (uint8_t)k)) return 1;
    copy(b + 1, c + 2, n);
    for (int k = 0; k < 64; k++) if (b[k] != (k >= 1 && k < 1 + n ? (uint8_t)(k + 1) : (uint8_t)(200 - k))) return 2;
    move(c + 5, c + 1, n);
    for (int k = 0; k < 64; k++) if (c[k] != (k >= 5 && k < 5 + n ? (uint8_t)(k - 4) : (uint8_t)k)) return 3;
    memset(a, 0, 64);
    stage(a, n);
    for (int k = 0; k < 64; k++) if (a[k] != (k < n ? 9 : 0)) return 4;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_native_with(lir, drv, TAIL), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// An unsigned bound at a power of two tests the bits from it up (`tst` on arm64), and the top bit of 64 added or
// subtracted flips it (`eor` on arm64, `btc` on x86-64): no instruction moves either constant into a register.
// They give the C results.
@test
fn power_of_two_bounds_and_the_top_bit_move_no_constant() {
    let lir = M"(lir ptr 8
sym @hi fn global
sym @lo fn global
fn @hi
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 2305843009213693951
  v2 = icmp.ugt v0, v1
  br v2, b1, b2
b1:
  v3 = iconst.i64 -9223372036854775808
  v4 = add.i64 v0, v3
  ret v4
b2:
  v5 = iconst.i64 4294967296
  v6 = icmp.ult v0, v5
  v7 = zext.i64 v6
  ret v7
fn @lo
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 65536
  v2 = icmp.uge v0, v1
  br v2, b1, b2
b1:
  v3 = iconst.i64 -9223372036854775808
  v4 = sub.i64 v0, v3
  ret v4
b2:
  v5 = iconst.i64 8191
  v6 = icmp.ule v0, v5
  v7 = zext.i64 v6
  ret v7
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj), "the object");
    let (off, size) = elf_text(&obj);
    let (mut tst, mut eor) = (0u32, 0u32);
    for w in 0..size / 4 {
        let x = le_at(&obj, off + w * 4, 4) as u32;
        // No `movz`, `movn` or `movk`.
        assert((x & 0x1F800000) != 0x12800000, "a constant moved into a register");
        tst += ((x & 0xFFC0001F) == 0xF240001F) as u32;
        eor += ((x & 0xFFFFFC00) == 0xD2410000) as u32;
    }
    assert_eq(tst, 4);
    assert_eq(eor, 2);
    obj.truncate(0);
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the x86-64 object",
    );
    // `btc r, 63` twice, and no 8-byte immediate of the top bit.
    let mut btc: u32 = 0;
    for q in 0..obj.len() - 4 {
        btc += (obj[q] == 0x48 && obj[q + 1] == 0x0F && obj[q + 2] == 0xBA && (obj[q + 3] & 0xF8) == 0xF8 && obj[q + 4] == 0x3F) as u32;
    }
    assert_eq(btc, 2);
    let top: [u8; 8] = [0, 0, 0, 0, 0, 0, 0, 0x80];
    assert(!holds(&obj, top[0..8]), "the top bit moved into a register");
    let drv = M"(#include <stdint.h>
uint64_t hi(uint64_t);
uint64_t lo(uint64_t);
int main(void) {
  const uint64_t xs[] = {0, 1, 8191, 8192, 65535, 65536, 4294967295u, 4294967296u, 0x1fffffffffffffffu,
                         0x2000000000000000u, 0x8000000000000000u, 0xffffffffffffffffu};
  for (int i = 0; i < 12; i++) {
    uint64_t x = xs[i];
    if (hi(x) != (x > 0x1fffffffffffffffu ? x + 0x8000000000000000u : (uint64_t)(x < 4294967296u))) return 1 + i;
    if (lo(x) != (x >= 65536 ? x - 0x8000000000000000u : (uint64_t)(x <= 8191))) return 20 + i;
  }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// A load one comparison or operation reads folds into it (x86-64 `lv::FOLD_LDOP`): the memory against an
// immediate or a register either way, a byte, a global's (RIP-relative), the second operand of a `sub`,
// the first of an `and`; a store between the load and its use keeps the load.
@test
fn loads_read_by_one_operation_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @g data global
sym @cmi fn global
sym @crm fn global
sym @cmr fn global
sym @cb fn global
sym @addm fn global
sym @subm fn global
sym @andm fn global
sym @xg fn global
sym @kept fn global
fn @cmi
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.i32 v0+4 align 2
  v2 = iconst.i32 7
  v3 = icmp.eq v1, v2
  v4 = iconst.i32 10
  v5 = iconst.i32 20
  v6 = select.i32 v3, v4, v5
  ret v6
fn @crm
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = load.i64 v0+8 align 3
  v3 = icmp.ult v1, v2
  br v3, b1, b2
b1:
  ret v1
b2:
  ret v2
fn @cmr
  sig (ptr, i32) -> i32
b0(v0: ptr, v1: i32):
  v2 = load.i32 v0 align 2
  v3 = icmp.slt v2, v1
  v4 = zext.i32 v3
  ret v4
fn @cb
  sig (ptr, i8) -> i32
b0(v0: ptr, v1: i8):
  v2 = load.i8 v0+3 align 0
  v3 = icmp.eq v2, v1
  v4 = zext.i32 v3
  ret v4
fn @addm
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = load.i64 v0+8 align 3
  v3 = add.i64 v1, v2
  ret v3
fn @subm
  sig (ptr, i32) -> i32
b0(v0: ptr, v1: i32):
  v2 = load.i32 v0 align 2
  v3 = sub.i32 v1, v2
  ret v3
fn @andm
  sig (ptr, i32) -> i32
b0(v0: ptr, v1: i32):
  v2 = load.i32 v0+4 align 2
  v3 = and.i32 v2, v1
  ret v3
fn @xg
  sig (i32) -> i32
b0(v0: i32):
  v1 = symaddr @g
  v2 = load.i32 v1 align 2
  v3 = xor.i32 v0, v2
  v4 = iconst.i32 5
  v5 = load.i32 v1+4 align 2
  v6 = icmp.ugt v5, v4
  v7 = zext.i32 v6
  v8 = add.i32 v3, v7
  ret v8
fn @kept
  sig (ptr, i32) -> i32
b0(v0: ptr, v1: i32):
  v2 = load.i32 v0 align 2
  store v1, v0 align 2
  v3 = add.i32 v1, v2
  ret v3
data @g size 8 align 2 bytes f00f000009000000
)";
    let drv = "#include <stdint.h>\nint32_t cmi(const int32_t *);\nint64_t crm(const int64_t *, int64_t);\nint32_t cmr(const int32_t *, int32_t);\nint32_t cb(const uint8_t *, uint8_t);\nint64_t addm(const int64_t *, int64_t);\nint32_t subm(const int32_t *, int32_t);\nint32_t andm(const int32_t *, int32_t);\nint32_t xg(int32_t);\nint32_t kept(int32_t *, int32_t);\nint main(void) {\n  int32_t a[2] = {-3, 7};\n  int64_t q[2] = {0, 100};\n  uint8_t s[4] = {1, 2, 3, 200};\n  if (cmi(a) != 10) return 1;\n  a[1] = 8;\n  if (cmi(a) != 20) return 2;\n  if (crm(q, 99) != 99 || crm(q, 100) != 100 || crm(q, -1) != 100) return 3;\n  if (cmr(a, -2) != 1 || cmr(a, -3) != 0 || cmr(a, -4) != 0) return 4;\n  if (cb(s, 200) != 1 || cb(s, 3) != 0) return 5;\n  if (addm(q, -1) != 99) return 6;\n  if (subm(a, 10) != 13) return 7;\n  if (andm(a, 12) != 8) return 8;\n  if (xg(0xFF) != (0xFF ^ 0xFF0) + 1) return 9;\n  int32_t w = 4;\n  if (kept(&w, 9) != 13 || w != 9) return 10;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Products by 2^s + 1 and 2^s - 1 (a shifted sum, a shift and a difference; `lea` by 3, 5 and 9, then a
// shift by their multiples by 2^s; a product by all ones, which no shift within the width gives,
// multiplies), and
// loads and stores of consecutive bytes through one address (`ldp`, `stp`), with their results.
@test
fn constant_products_and_paired_accesses_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @k3 fn global\nsym @k7 fn global\nsym @k9w fn global\nsym @kn fn global\nsym @kw fn global\nsym @ks fn global\nsym @ksw fn global\nsym @swap4 fn global\nfn @k3\n  sig (i64) -> i64\nb0(v0: i64):\n  v1 = iconst.i64 3\n  v2 = mul.i64 v0, v1\n  ret v2\nfn @k7\n  sig (i64) -> i64\nb0(v0: i64):\n  v1 = iconst.i64 7\n  v2 = mul.i64 v0, v1\n  ret v2\nfn @k9w\n  sig (i32) -> i32\nb0(v0: i32):\n  v1 = iconst.i32 9\n  v2 = mul.i32 v0, v1\n  ret v2\nfn @kn\n  sig (i64) -> i64\nb0(v0: i64):\n  v1 = iconst.i64 -1\n  v2 = mul.i64 v0, v1\n  ret v2\nfn @kw\n  sig (i32) -> i32\nb0(v0: i32):\n  v1 = iconst.i32 4294967295\n  v2 = mul.i32 v0, v1\n  v3 = iconst.i32 2147483647\n  v4 = mul.i32 v0, v3\n  v5 = add.i32 v2, v4\n  ret v5\nfn @ks\n  sig (i64) -> i64\nb0(v0: i64):\n  v1 = iconst.i64 40\n  v2 = mul.i64 v0, v1\n  v3 = iconst.i64 12\n  v4 = mul.i64 v0, v3\n  v5 = iconst.i64 31\n  v6 = mul.i64 v0, v5\n  v7 = add.i64 v2, v4\n  v8 = add.i64 v7, v6\n  ret v8\nfn @ksw\n  sig (i32) -> i32\nb0(v0: i32):\n  v1 = iconst.i32 72\n  v2 = mul.i32 v0, v1\n  v3 = iconst.i32 10\n  v4 = mul.i32 v0, v3\n  v5 = add.i32 v2, v4\n  ret v5\nfn @swap4\n  sig (ptr) -> i64\nb0(v0: ptr):\n  v1 = load.i64 v0 align 3\n  v2 = load.i64 v0+8 align 3\n  v3 = load.i32 v0+16 align 2\n  v4 = load.i32 v0+20 align 2\n  store v2, v0 align 3\n  store v1, v0+8 align 3\n  store v4, v0+16 align 2\n  store v3, v0+20 align 2\n  v5 = sext.i64 v3\n  v6 = add.i64 v1, v5\n  ret v6\n";
    let drv = "#include <stdint.h>\nint64_t k3(int64_t);\nint64_t k7(int64_t);\nint32_t k9w(int32_t);\nint64_t kn(int64_t);\nint32_t kw(int32_t);\nint64_t ks(int64_t);\nint32_t ksw(int32_t);\nint64_t swap4(void *);\nstruct S { int64_t a, b; int32_t c, d; };\nint main(void) {\n  if (k3(-5) != -15 || k3(INT64_C(1) << 62) != (int64_t)(UINT64_C(3) << 62)) return 1;\n  if (k7(6) != 42 || k7(-1) != -7) return 2;\n  if (k9w(-3) != -27 || k9w(0x10000000) != (int32_t)0x90000000u) return 3;\n  if (kn(5) != -5 || kn(INT64_MIN) != INT64_MIN) return 5;\n  if (kw(3) != (int32_t)(3u * 0xFFFFFFFFu + 3u * 0x7FFFFFFFu)) return 6;\n  if (ks(-7) != -7 * 83 || ks(INT64_C(1) << 60) != (int64_t)(UINT64_C(83) << 60)) return 7;\n  if (ksw(-9) != -9 * 82 || ksw(0x7FFFFFF) != (int32_t)(0x7FFFFFFu * 82u)) return 8;\n  struct S s = {1, 2, -3, 4};\n  if (swap4(&s) != -2 || s.a != 2 || s.b != 1 || s.c != 4 || s.d != -3) return 4;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Rotations (`lv::FOLD_ROT`: a constant amount, a masked amount and its negation through extensions, a
// right one; 8 and 16 bits, by a constant and by a register either way, which arm64 rotates in a 32-bit
// register filled with the value's copies; a masked `xor` of shifts, which a 0 amount sets to 0, stays two
// shifts),
// high products of every width (`mulhs`, `mulhu`: a constant first in rax on x86-64), sums an address
// computes (`lv::FOLD_LEA`: a shifted index, a displacement, an inner sum, an operand that stays live) and
// products by constants (`lea` pairs, a shift and a sum, a negation), with their results; a sum on memory
// whose other operand folds into it (a shifted index, an inner sum), which x86-64 computes in a register,
// not on memory (`add [m], r`): its object builds for x86-64 on any host. A narrow result returns
// zero-extended: the driver reads it unsigned.
@test
fn rotations_high_products_and_address_sums_run() {
    let lir = M"(lir ptr 8
sym @rl64 fn global
sym @rr32 fn global
sym @rc64 fn global
sym @r8 fn global
sym @rc8 fn global
sym @r16r fn global
sym @rx fn global
sym @hs64 fn global
sym @hs32 fn global
sym @hs16 fn global
sym @hs8 fn global
sym @hu64 fn global
sym @hu32 fn global
sym @hv64 fn global
sym @lea fn global
sym @live fn global
sym @lsub fn global
sym @idx fn global
sym @ks fn global
sym @mi fn global
sym @ms fn global
fn @rl64
  sig (i64, i32) -> i64
b0(v0: i64, v1: i32):
  v2 = iconst.i32 63
  v3 = iconst.i32 64
  v4 = and.i32 v1, v2
  v5 = zext.i64 v4
  v6 = shl.i64 v0, v5
  v7 = sub.i32 v3, v4
  v8 = and.i32 v7, v2
  v9 = zext.i64 v8
  v10 = lshr.i64 v0, v9
  v11 = or.i64 v6, v10
  ret v11
fn @rr32
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 31
  v3 = and.i32 v1, v2
  v4 = lshr.i32 v0, v3
  v5 = neg.i32 v1
  v6 = and.i32 v5, v2
  v7 = shl.i32 v0, v6
  v8 = or.i32 v4, v7
  ret v8
fn @rc64
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 13
  v2 = iconst.i64 51
  v3 = shl.i64 v0, v1
  v4 = lshr.i64 v0, v2
  v5 = xor.i64 v3, v4
  ret v5
fn @r8
  sig (i8, i8) -> i8
b0(v0: i8, v1: i8):
  v2 = iconst.i8 7
  v3 = iconst.i8 8
  v4 = and.i8 v1, v2
  v5 = shl.i8 v0, v4
  v6 = sub.i8 v3, v4
  v7 = and.i8 v6, v2
  v8 = lshr.i8 v0, v7
  v9 = or.i8 v5, v8
  ret v9
fn @rc8
  sig (i8) -> i8
b0(v0: i8):
  v1 = iconst.i8 3
  v2 = iconst.i8 5
  v3 = shl.i8 v0, v1
  v4 = lshr.i8 v0, v2
  v5 = or.i8 v3, v4
  ret v5
fn @r16r
  sig (i16, i32) -> i16
b0(v0: i16, v1: i32):
  v2 = iconst.i32 15
  v3 = and.i32 v1, v2
  v4 = trunc.i16 v3
  v5 = lshr.i16 v0, v4
  v6 = neg.i32 v1
  v7 = and.i32 v6, v2
  v8 = trunc.i16 v7
  v9 = shl.i16 v0, v8
  v10 = or.i16 v5, v9
  ret v10
fn @rx
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 63
  v3 = and.i64 v1, v2
  v4 = shl.i64 v0, v3
  v5 = neg.i64 v1
  v6 = and.i64 v5, v2
  v7 = lshr.i64 v0, v6
  v8 = xor.i64 v4, v7
  ret v8
fn @hs64
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 6148914691236517206
  v2 = mulhs.i64 v0, v1
  ret v2
fn @hs32
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 -1840700269
  v2 = mulhs.i32 v0, v1
  ret v2
fn @hs16
  sig (i16.s) -> i16
b0(v0: i16):
  v1 = iconst.i16 21846
  v2 = mulhs.i16 v1, v0
  ret v2
fn @hs8
  sig (i8.s) -> i8
b0(v0: i8):
  v1 = iconst.i8 -109
  v2 = mulhs.i8 v0, v1
  ret v2
fn @hu64
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 -6148914691236517205
  v2 = mulhu.i64 v1, v0
  ret v2
fn @hu32
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 2863311531
  v2 = mulhu.i32 v0, v1
  ret v2
fn @hv64
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = mulhs.i64 v0, v1
  ret v2
fn @lea
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 3
  v3 = shl.i64 v1, v2
  v4 = add.i64 v0, v3
  v5 = iconst.i64 40
  v6 = add.i64 v4, v5
  ret v6
fn @live
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = add.i64 v0, v1
  v3 = xor.i64 v2, v0
  ret v3
fn @lsub
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = add.i32 v0, v1
  v3 = iconst.i32 9
  v4 = sub.i32 v2, v3
  ret v4
fn @idx
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = shl.i64 v0, v1
  v3 = iconst.i64 7
  v4 = add.i64 v2, v3
  ret v4
fn @ks
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 15
  v2 = mul.i64 v0, v1
  v3 = iconst.i64 13
  v4 = mul.i64 v0, v3
  v5 = iconst.i64 -9
  v6 = mul.i64 v0, v5
  v7 = iconst.i64 -16
  v8 = mul.i64 v0, v7
  v9 = iconst.i64 33
  v10 = mul.i64 v0, v9
  v11 = iconst.i64 45
  v12 = mul.i64 v0, v11
  v13 = add.i64 v2, v4
  v14 = xor.i64 v13, v6
  v15 = add.i64 v14, v8
  v16 = xor.i64 v15, v10
  v17 = add.i64 v16, v12
  ret v17
fn @mi
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 3
  v3 = shl.i64 v1, v2
  v4 = load.i64 v0 align 3
  v5 = add.i64 v4, v3
  store v5, v0 align 3
  ret
fn @ms
  sig (ptr, i64, i64) -> void
b0(v0: ptr, v1: i64, v2: i64):
  v3 = add.i64 v1, v2
  v4 = load.i64 v0+8 align 3
  v5 = add.i64 v4, v3
  store v5, v0+8 align 3
  ret
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the x86-64 object",
    );
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int64_t rl64(int64_t, int32_t);
int32_t rr32(int32_t, int32_t);
int64_t rc64(int64_t);
uint8_t r8(uint8_t, uint8_t);
uint8_t rc8(uint8_t);
uint16_t r16r(uint16_t, int32_t);
int64_t rx(int64_t, int64_t);
int64_t hs64(int64_t);
int32_t hs32(int32_t);
uint16_t hs16(int16_t);
uint8_t hs8(int8_t);
int64_t hu64(int64_t);
int32_t hu32(int32_t);
int64_t hv64(int64_t, int64_t);
int64_t lea(int64_t, int64_t);
int64_t live(int64_t, int64_t);
int32_t lsub(int32_t, int32_t);
int64_t idx(int64_t);
int64_t ks(int64_t);
void mi(int64_t *, int64_t);
void ms(int64_t *, int64_t, int64_t);
static uint64_t rot(uint64_t x, unsigned s, unsigned w) {
  uint64_t m = w == 64 ? ~UINT64_C(0) : (UINT64_C(1) << w) - 1;
  x &= m;
  s %= w;
  return s == 0 ? x : ((x << s) | (x >> (w - s))) & m;
}
int main(void) {
  static const int64_t xs[] = {0, 1, -1, 3, 0x5A, -0x80, INT64_MIN, INT64_MAX, INT64_C(0x123456789ABCDEF0), -INT64_C(1000000007)};
  for (int i = 0; i < 10; i++) {
    int64_t x = xs[i];
    uint64_t u = (uint64_t)x;
    for (int n = -3; n < 140; n++) {
      if ((uint64_t)rl64(x, n) != rot(u, (unsigned)n & 63, 64)) return 1;
      if ((uint32_t)rr32((int32_t)x, n) != (uint32_t)rot(u, (32 - ((unsigned)n & 31)) & 31, 32)) return 2;
      if (r8((uint8_t)x, (uint8_t)n) != (uint8_t)rot(u, (unsigned)n & 7, 8)) return 3;
      if (r16r((uint16_t)x, n) != (uint16_t)rot(u, (16 - ((unsigned)n & 15)) & 15, 16)) return 18;
      unsigned s = (unsigned)n & 63;
      if ((uint64_t)rx(x, n) != ((u << s) ^ (u >> ((0u - (unsigned)n) & 63)))) return 4;
    }
    if ((uint64_t)rc64(x) != rot(u, 13, 64)) return 5;
    if (rc8((uint8_t)x) != (uint8_t)rot(u, 3, 8)) return 19;
    if (hs64(x) != (int64_t)(((__int128)x * INT64_C(6148914691236517206)) >> 64)) return 6;
    if (hs32((int32_t)x) != (int32_t)(((int64_t)(int32_t)x * -1840700269) >> 32)) return 7;
    if (hs16((int16_t)x) != (uint16_t)(((int32_t)(int16_t)x * 21846) >> 16)) return 8;
    if (hs8((int8_t)x) != (uint8_t)(((int32_t)(int8_t)x * -109) >> 8)) return 9;
    if ((uint64_t)hu64(x) != (uint64_t)(((unsigned __int128)u * UINT64_C(0xAAAAAAAAAAAAAAAB)) >> 64)) return 10;
    if ((uint32_t)hu32((int32_t)x) != (uint32_t)(((uint64_t)(uint32_t)x * UINT64_C(0xAAAAAAAB)) >> 32)) return 11;
    for (int j = 0; j < 10; j++) {
      int64_t y = xs[j];
      uint64_t v = (uint64_t)y;
      if (hv64(x, y) != (int64_t)(((__int128)x * y) >> 64)) return 12;
      if ((uint64_t)lea(x, y) != u + (v << 3) + 40) return 13;
      if ((uint64_t)live(x, y) != ((u + v) ^ u)) return 14;
      if ((uint32_t)lsub((int32_t)x, (int32_t)y) != (uint32_t)u + (uint32_t)v - 9) return 15;
    }
    if ((uint64_t)idx(x) != (u << 1) + 7) return 16;
    if ((uint64_t)ks(x) != (((u * 15 + u * 13) ^ (u * (uint64_t)-9)) + u * (uint64_t)-16 ^ u * 33) + u * 45) return 17;
  }
  int64_t m[2] = {5, 7};
  mi(m, 3);
  ms(m, 10, -4);
  if (m[0] != 29 || m[1] != 13) return 20;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// An atomic's result takes the register of an operand that dies there: x86-64 `lock xadd` returns the old
// value in the register the constant was built in (no copy), arm64's compare-and-swap sets its flag in the
// pointer's register, which the return takes (no `mov x0`; an exclusive-access loop's old value cannot take
// the address's register, which the loop reads again). They give the C results.
@test
fn atomic_results_take_dying_operands_registers() {
    let swap = M"(sym @swap fn global
fn @swap
  sig (ptr, i32, i32) -> i8
b0(v0: ptr, v1: i32, v2: i32):
  v3 = acas v0, v1, v2 seq_cst seq_cst
  ret v3
)";
    let lir = format(
        M"(lir ptr 8
sym @inc fn global
fn @inc
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = iconst.i64 1
  v2 = armw.add.i64 v1, v0 relaxed
  ret v2
{})",
        swap,
    );
    let drv = "#include <stdint.h>\nint64_t inc(int64_t *);\nint8_t swap(int32_t *, int32_t, int32_t);\nint main(void) {\n  int64_t c = 41;\n  if (inc(&c) != 41 || c != 42) return 1;\n  int32_t x = 5;\n  if (swap(&x, 4, 9) != 0 || x != 5) return 2;\n  if (swap(&x, 5, 9) != 1 || x != 9) return 3;\n  return 0;\n}\n";
    let mut obj = Vector::<u8>::new();
    assert(object_of(&lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "the object");
    let mut a64 = Vector::<u8>::new();
    let one = format("lir ptr 8\n{}", swap);
    assert(
        object_of(&one, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut a64),
        "the object",
    );
    // `mov rax, rcx` (the old value copied) after `xadd`.
    let mut copied = false;
    for at in 0..obj.len() - 2 {
        copied = copied || obj[at] == 0x48 && (obj[at + 1] == 0x89 && obj[at + 2] == 0xC8 || obj[at + 1] == 0x8B && obj[at + 2] == 0xC1);
    }
    assert(!copied, "a copy of the old value");
    // `mov x0, xN`.
    assert_eq(elf_text_count(&a64, 0xFFE0FFFF, 0xAA0003E0), 0);
    if cli::has_cc() {
        assert_eq(run_native(&lir, drv), 0);
    }
}

// arm64: an atomic access whose offset address goes through x17 must compute x17 after loading its
// value operands, so reloading a spilled operand from a large (>32 KB) stack frame cannot clobber x17.
@test
fn atomic_rmw_in_large_frame_preserves_address_register() {
    let lir = M"(lir ptr 8
sym @clobber fn global
sym @set_bit fn global
fn @set_bit
  sig (ptr, i64) -> i64
  slot s0 size 36864 align 3
b0(v0: ptr, v1: i64):
  v2 = slotaddr s0
  v3 = call.i64 @clobber(v2, v1) : (ptr, i64) -> i64
  v4 = armw.or.i64 v1, v0+8 release
  v5 = add.i64 v4, v3
  ret v5
)";
    let drv = "#include <stdint.h>\nint64_t clobber(void *p, int64_t x) { ((volatile char *)p)[0] = (char)x; return x + 1; }\nint64_t set_bit(int64_t *a, int64_t m);\nint main(void) {\n  int64_t a[2] = { 0, 3 };\n  int64_t r = set_bit(a, 4);\n  if (a[1] != 7 || r != 8) return 1;\n  return 0;\n}\n";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// Widening products (`O_VMULW`) in registers: of the low and the high lanes, signed and unsigned, of 4-, 2-
// and 1-byte lanes, of an 8-byte vector, and a sum and a difference that accumulate them (arm64 SMULL,
// UMULL, the `2` forms, SMLAL2 and UMLSL; x86-64 PSHUFD and PMULDQ (SSE4.1) or PMULUDQ for 4-byte lanes,
// the others lane by lane; wasm `extmul`). A sum of a lane product and a zero-extended half (`FOLD_VMLA`
// and `FOLD_VWADD` both apply) accumulates the product into the extension (the sum of a folded product
// read as its accumulator stopped the compiler). With AVX2 and AVX-512 a product of 32 and 64 bytes: the
// low or high half of the operand extended (VEXTRACTI128 and VPMOVZXDQ).
@test
fn widening_products_run_in_registers() {
    let lir = M"(lir ptr 8
sym @mw fn global
fn @mw
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v4i32 v0 align 0
  v3 = load.v4i32 v0+16 align 0
  v4 = vmulw.s.v2i64 v2, v3
  store v4, v1 align 0
  v5 = vmulw.s.hi.v2i64 v2, v3
  store v5, v1+16 align 0
  v6 = vmulw.v2i64 v2, v3
  store v6, v1+32 align 0
  v7 = vmulw.hi.v2i64 v2, v3
  store v7, v1+48 align 0
  v8 = load.v8i16 v0 align 0
  v9 = load.v8i16 v0+16 align 0
  v10 = vmulw.s.hi.v4i32 v8, v9
  store v10, v1+64 align 0
  v11 = vmulw.v4i32 v8, v9
  store v11, v1+80 align 0
  v12 = load.v16i8 v0 align 0
  v13 = load.v16i8 v0+16 align 0
  v14 = vmulw.s.v8i16 v12, v13
  store v14, v1+96 align 0
  v15 = vmulw.hi.v8i16 v12, v13
  store v15, v1+112 align 0
  v16 = load.v2i32 v0+8 align 0
  v17 = load.v2i32 v0+24 align 0
  v18 = vmulw.s.v2i64 v16, v17
  store v18, v1+128 align 0
  v19 = load.v2i64 v0+32 align 0
  v20 = vmulw.s.hi.v2i64 v2, v3
  v21 = add.v2i64 v19, v20
  store v21, v1+144 align 0
  v22 = vmulw.v2i64 v2, v3
  v23 = sub.v2i64 v19, v22
  store v23, v1+160 align 0
  v24 = mul.v4i32 v2, v3
  v25 = wconst.v8i16 0x0, 0x0
  v26 = vziplo.v8i16 v8, v25
  v27 = bitcast.v4i32 v26
  v28 = add.v4i32 v24, v27
  store v28, v1+176 align 0
  ret
)";
    let drv = M"(#include <stdint.h>
#include <string.h>
void mw(const void *, void *);
int main(void) {
  unsigned char in[48], o[192];
  for (int k = 0; k < 48; k++) in[k] = (unsigned char)(k * 73 + 5);
  int32_t e[8] = {INT32_MIN, INT32_MAX, -1, 3, INT32_MIN, -7, -1, 0x7FFF0001};
  memcpy(in, e, 32);
  mw(in, o);
  int32_t a[4], b[4]; uint32_t ua[4], ub[4]; int64_t s[4], w[2], acc[2], m[2], q[2]; uint64_t u[4];
  memcpy(a, in, 16); memcpy(b, in + 16, 16); memcpy(ua, in, 16); memcpy(ub, in + 16, 16);
  memcpy(s, o, 32); memcpy(u, o + 32, 32);
  for (int k = 0; k < 4; k++) if (s[k] != (int64_t)a[k] * b[k] || u[k] != (uint64_t)ua[k] * ub[k]) return 1 + k;
  int16_t h[8], g[8]; uint16_t uh[8], ug[8]; int32_t r[4]; uint32_t ur[4];
  memcpy(h, in, 16); memcpy(g, in + 16, 16); memcpy(uh, in, 16); memcpy(ug, in + 16, 16);
  memcpy(r, o + 64, 16); memcpy(ur, o + 80, 16);
  for (int k = 0; k < 4; k++) if (r[k] != (int32_t)h[4 + k] * g[4 + k] || ur[k] != (uint32_t)uh[k] * ug[k]) return 5 + k;
  int8_t c[16], d[16]; uint8_t uc[16], ud[16]; int16_t p[8]; uint16_t up[8];
  memcpy(c, in, 16); memcpy(d, in + 16, 16); memcpy(uc, in, 16); memcpy(ud, in + 16, 16);
  memcpy(p, o + 96, 16); memcpy(up, o + 112, 16);
  for (int k = 0; k < 8; k++) if (p[k] != (int16_t)(c[k] * d[k]) || up[k] != (uint16_t)(uc[8 + k] * ud[8 + k])) return 9 + k;
  memcpy(w, o + 128, 16); memcpy(acc, in + 32, 16); memcpy(m, o + 144, 16); memcpy(q, o + 160, 16);
  for (int k = 0; k < 2; k++) {
    if (w[k] != (int64_t)a[2 + k] * b[2 + k]) return 17 + k;
    if ((uint64_t)m[k] != (uint64_t)acc[k] + (uint64_t)((int64_t)a[2 + k] * b[2 + k])) return 19 + k;
    if ((uint64_t)q[k] != (uint64_t)acc[k] - (uint64_t)ua[k] * ub[k]) return 21 + k;
  }
  uint32_t z[4];
  memcpy(z, o + 176, 16);
  for (int k = 0; k < 4; k++) if (z[k] != (uint32_t)a[k] * (uint32_t)b[k] + uh[k]) return 23 + k;
  return 0;
}
)";
    // 32- and 64-byte products with AVX2 and AVX-512: of a register's lanes whole, of a wider one's high half.
    let ymm = M"(lir ptr 8
sym @mw fn global
fn @mw
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v4i32 v0 align 0
  v3 = load.v4i32 v0+16 align 0
  v4 = vmulw.s.v4i64 v2, v3
  store v4, v1 align 0
  v5 = load.v8i32 v0 align 0
  v6 = load.v8i32 v0+32 align 0
  v7 = vmulw.hi.v4i64 v5, v6
  store v7, v1+32 align 0
  ret
)";
    let ydrv = M"(#include <stdint.h>
#include <string.h>
void mw(const void *, void *);
int main(void) {
  int32_t a[16]; uint32_t ua[16]; int64_t s[4]; uint64_t u[4]; unsigned char o[64];
  for (int k = 0; k < 16; k++) a[k] = (int32_t)(0x9E3779B9u * (uint32_t)(k + 1));
  a[0] = INT32_MIN; a[4] = INT32_MIN; a[12] = -1;
  memcpy(ua, a, 64);
  mw(a, o);
  memcpy(s, o, 32); memcpy(u, o + 32, 32);
  for (int k = 0; k < 4; k++) if (s[k] != (int64_t)a[k] * a[4 + k] || u[k] != (uint64_t)ua[4 + k] * ua[12 + k]) return 1 + k;
  return 0;
}
)";
    let zmm = M"(lir ptr 8
sym @mw fn global
fn @mw
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v8i32 v0 align 0
  v3 = load.v8i32 v0+32 align 0
  v4 = vmulw.v8i64 v2, v3
  store v4, v1 align 0
  v5 = load.v16i32 v0 align 0
  v6 = load.v16i32 v0+64 align 0
  v7 = vmulw.hi.v8i64 v5, v6
  store v7, v1+64 align 0
  ret
)";
    let zdrv = M"(#include <stdint.h>
#include <string.h>
void mw(const void *, void *);
int main(void) {
  uint32_t a[32]; uint64_t u[16]; unsigned char o[128];
  for (int k = 0; k < 32; k++) a[k] = 0x9E3779B9u * (uint32_t)(k + 1);
  a[0] = UINT32_MAX; a[24] = UINT32_MAX;
  mw(a, o);
  memcpy(u, o, 128);
  for (int k = 0; k < 8; k++) if (u[k] != (uint64_t)a[k] * a[8 + k] || u[8 + k] != (uint64_t)a[8 + k] * a[24 + k]) return 1 + k;
  return 0;
}
)";
    let x64 = tgt::axis_index("x86_64", true);
    let linux = tgt::axis_index("linux", false);
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, linux, x64, SSE41, &mut obj), "the x86-64 object");
    // PMULDQ (66 0F 38 28) and PMULUDQ (66 0F F4), one per 4-byte product: four signed, three unsigned.
    let mut smul: u32 = 0;
    let mut umul: u32 = 0;
    for k in 3..obj.len() {
        smul += (obj[k - 3] == 0x0F && obj[k - 2] == 0x38 && obj[k - 1] == 0x28 && (obj[k] & 0xC0) == 0xC0) as u32;
        umul += (obj[k - 2] == 0x0F && obj[k - 1] == 0xF4 && (obj[k] & 0xC0) == 0xC0) as u32;
    }
    assert(smul == 4 && umul == 3, format("PMULDQ, PMULUDQ: {} {}", smul, umul).as_str());
    assert(object_of(ymm, linux, x64, WIDE | SSE41, &mut obj), "the AVX2 object");
    assert(object_of(zmm, linux, x64, Z512, &mut obj), "the AVX-512 object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    // x86-64 multiplies signed 4-byte lanes with SSE4.1 only (`Package.vec_mulw`).
    if tgt::host_isa() != x64 {
        assert_eq(run_native(lir, drv), 0);
    }
    assert_eq(run_sse41(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
    assert_eq(run_fma(ymm, ydrv), 0);
    assert_eq(run_zmm(zmm, zdrv), 0);
}

// A scan with no bound vectorizes as aligned block loads (`lir::loops::aligned_scan`): through strings that
// end at the last byte of a readable page, or 1 or 2 bytes before it, the next page reserved without
// access, no load faults and each length (0 to 40) comes out.
@test
fn an_unbounded_scan_reads_no_page_past_its_string() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::platform::vm;

@noinline
fn len8(p: *const u8) usize {
    let mut i: usize = 0;
    unsafe {
        while *(p + i) != 0 {
            i += 1;
        }
    }
    return i;
}

fn main() i32 {
    let page = vm::page_size().unwrap();
    let mut m = vm::reserve(2 * page).unwrap();
    m.commit(0, page).unwrap();
    let mut bad: i32 = 0;
    for gap in 0..3usize {
        for len in 0..41usize {
            unsafe {
                let end = m.as_ptr() + page - 1 - gap;
                for k in 0..len {
                    *(end - len + k) = 65;
                }
                *end = 0;
                if len8(end - len) != len {
                    bad += 1;
                }
            }
        }
    }
    return bad;
}
)",
    );
    let r = cli::superc_env_in(p.dir(), "SC_LIR_PRINT", "len8", "build -O2 main.spc -o bin");
    let ok = r.ok() && r.out_has(" block");
    if !ok {
        r.show();
    }
    assert(ok, "an aligned block load");
    assert_eq(p.run_bin(), 0);
}

// A body past CALLER_MAX instructions still takes its checked slice indexes, whose warm path is a few
// instructions and a rare failure path (`il::cheap`): its loops vectorize.
@test
fn a_long_bodys_slice_indexes_inline() {
    let p = cli::proj_new();
    let mut src = String::from_str(
        "@noinline\nfn many(d: []mut i32, a0: []i32) i32 {\n    let n = d.len().min(a0.len());\n    let a = &a0[0..n];\n    let mut s: i32 = if n > 0 { a[0] } else { 0 };\n",
    );
    // Straight-line dynamic ops exceed CALLER_MAX (8000 LIR instructions) without creating 600 loops.
    for k in 0..2800 {
        src.format_into("    s = (s ^ (s >> 7)).wrapping_mul(1664525).wrapping_add({});\n", k);
    }
    src.push_str(
        "    for i in 0..n {\n        d[i] = a[i] + s;\n    }\n    for i in 0..n {\n        s = s.wrapping_add(a[i] ^ 1);\n    }\n    return s;\n}\n\nfn main() i32 {\n    let mut d = Vector::<i32>::new();\n    d.push(1);\n    let a = d.clone();\n    return many(&mut d, &a);\n}\n",
    );
    p.mkfile("main.spc", &src);
    let r = cli::superc_env_in(p.dir(), "SC_LIR_PRINT", "many", "build -O2 main.spc -o app");
    let ok = r.ok() && r.out_has("fn @") && !r.out_has("call.ptr @Slice") && !r.out_has("call.ptr @SliceMut") && r.out_has(
        "v4i32",
    );
    if !ok {
        r.show();
    }
    assert(ok, "no index call, vector loops");
}

// Branches on a value against zero (`cbz` on arm64) at every width, on one bit (`tbz`), and on the result of
// a subtraction (its flags on x86-64); an index scaled by 16; and a loop of eight values in registers
// across a call in a cold block (`@mix` takes every temporary register), which saves them around it.
@test
fn zero_tests_scales_and_cold_calls_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @z8 fn global
sym @z16 fn global
sym @z64 fn global
sym @bit fn global
sym @steps fn global
sym @at16 fn global
sym @mix fn global
sym @sums fn global
fn @z8
  sig (i8) -> i32
b0(v0: i8):
  v1 = iconst.i8 0
  v2 = iconst.i32 1
  v3 = iconst.i32 2
  v4 = icmp.ne v0, v1
  br v4, b1, b2
b1:
  ret v2
b2:
  ret v3
fn @z16
  sig (i16) -> i32
b0(v0: i16):
  v1 = iconst.i16 0
  v2 = iconst.i32 1
  v3 = iconst.i32 2
  v4 = icmp.eq v0, v1
  br v4, b1, b2
b1:
  ret v2
b2:
  ret v3
fn @z64
  sig (i64) -> i32
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i32 1
  v3 = iconst.i32 2
  v4 = icmp.eq v0, v1
  br v4, b1, b2
b1:
  ret v2
b2:
  ret v3
fn @bit
  sig (i64) -> i32
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 -9223372036854775808
  v3 = iconst.i64 16
  v4 = iconst.i32 1
  v5 = iconst.i32 2
  v6 = iconst.i32 4
  v7 = and.i64 v0, v2
  v8 = icmp.ne v7, v1
  br v8, b1, b2
b1:
  ret v4
b2:
  v9 = and.i64 v0, v3
  v10 = icmp.eq v9, v1
  br v10, b3, b4
b3:
  ret v5
b4:
  ret v6
fn @steps
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 1
  jmp b1(v0, v1)
b1(v3: i32, v4: i32):
  v5 = sub.i32 v3, v2
  v6 = add.i32 v4, v2
  v7 = icmp.eq v5, v1
  br v7, b2, b1(v5, v6)
b2:
  ret v6
fn @at16
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = ptradd v0, v1 * 16
  v3 = load.i64 v2+8 align 3
  ret v3
fn @mix
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 3
  v2 = mul.i64 v0, v1
  v3 = add.i64 v2, v1
  v4 = xor.i64 v3, v0
  v5 = mul.i64 v4, v3
  v6 = add.i64 v5, v2
  v7 = sub.i64 v6, v4
  v8 = mul.i64 v7, v6
  v9 = xor.i64 v8, v5
  v10 = add.i64 v9, v7
  v11 = mul.i64 v10, v2
  v12 = add.i64 v11, v3
  v13 = xor.i64 v12, v4
  v14 = add.i64 v13, v5
  v15 = add.i64 v14, v6
  v16 = add.i64 v15, v7
  v17 = add.i64 v16, v8
  v18 = add.i64 v17, v9
  v19 = add.i64 v18, v10
  v20 = add.i64 v19, v11
  v21 = iconst.i64 0
  v22 = and.i64 v20, v21
  ret v22
fn @sums
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = iconst.i64 7
  jmp b1(v1, v1, v1, v1, v1, v1, v1, v1)
b1(v4: i64, v5: i64, v6: i64, v7: i64, v8: i64, v9: i64, v10: i64, v11: i64):
  v12 = icmp.ult v4, v0
  br v12, b2, b5
b2:
  v13 = and.i64 v4, v3
  v14 = icmp.eq v13, v1
  br v14, b3, b4(v5)
b3: cold
  v15 = call.i64 @mix(v4) : (i64) -> i64
  v16 = add.i64 v5, v15
  jmp b4(v16)
b4(v17: i64):
  v18 = add.i64 v17, v4
  v19 = add.i64 v6, v18
  v20 = add.i64 v7, v19
  v21 = add.i64 v8, v20
  v22 = add.i64 v9, v21
  v23 = add.i64 v10, v22
  v24 = add.i64 v11, v23
  v25 = add.i64 v4, v2
  jmp b1(v25, v18, v19, v20, v21, v22, v23, v24)
b5:
  v26 = add.i64 v5, v6
  v27 = add.i64 v26, v7
  v28 = add.i64 v27, v8
  v29 = add.i64 v28, v9
  v30 = add.i64 v29, v10
  v31 = add.i64 v30, v11
  ret v31
)";
    let drv = M"(
#include <stdint.h>
int z8(int8_t);
int z16(int16_t);
int z64(int64_t);
int bit(int64_t);
int steps(int);
int64_t at16(int64_t *, int64_t);
int64_t sums(int64_t);
static int64_t model(int64_t n) {
    int64_t a[7] = {0};
    for (int64_t i = 0; i < n; i++) {
        int64_t s = a[0] + i;
        a[0] = s;
        for (int k = 1; k < 7; k++) {
            s = a[k] + s;
            a[k] = s;
        }
    }
    int64_t t = 0;
    for (int k = 0; k < 7; k++) {
        t += a[k];
    }
    return t;
}
int main(void) {
    int64_t t[6] = {1, 2, 3, 4, 5, 6};
    int ok = z8(0) == 2 && z8(-128) == 1 && z8(1) == 1 && z16(0) == 1 && z16(-32768) == 2 && z16(256) == 2;
    ok = ok && z64(0) == 1 && z64(INT64_MIN) == 2 && z64((int64_t)1 << 32) == 2;
    ok = ok && bit(INT64_MIN) == 1 && bit(16) == 4 && bit(15) == 2 && bit(0) == 2;
    ok = ok && steps(1) == 1 && steps(5) == 5 && at16(t, 0) == 2 && at16(t, 2) == 6;
    ok = ok && sums(0) == 0 && sums(1) == model(1) && sums(100) == model(100);
    return ok ? 0 : 1;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// A sum or difference with a constant of 12 bits shifted left by 12 (arm64's second immediate form):
// one instruction, no constant built in a register (no `movz wd, #imm, lsl #16`).
@test
fn a_shifted_immediate_adds_in_one_instruction() {
    let lir = "lir ptr 8\nsym @steps fn global\nfn @steps\n  sig (i32, i64) -> i64\nb0(v0: i32, v1: i64):\n  v2 = iconst.i32 2097152\n  v3 = sub.i32 v0, v2\n  v4 = iconst.i64 16773120\n  v5 = add.i64 v1, v4\n  v6 = zext.i64 v3\n  v7 = add.i64 v5, v6\n  ret v7\n";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the Linux x86-64 object",
    );
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the Linux arm64 object",
    );
    // `movz wd, #imm16, lsl #16` and its 64-bit form.
    assert_eq(elf_text_count(&obj, 0x7FE00000, 0x52A00000), 0);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nint64_t steps(int32_t, int64_t);\nint main(void) {\n  if (steps(2097152 + 5, 1) != 1 + 16773120 + 5) return 1;\n  /* 3 - 2097152 wraps in 32 bits and extends with zeros. */\n  if (steps(3, 0) != 16773120 + (int64_t)(uint32_t)(3 - 2097152)) return 2;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// A truncation to 8 bits that two comparisons read alone: arm64 makes it extended once
// (`Live.xtrunc`), so one `uxtb` serves both. A sum of 8 bits compared in one block and extended in a
// later one that another path reaches: the comparison's extension stays out of the sum's register (its
// range does not end in that block), and the later block extends it itself.
@test
fn narrow_values_extend_once_where_every_reader_follows() {
    let lir = "lir ptr 8\nsym @pick fn global\nsym @paths fn global\nfn @pick\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n  v2 = trunc.i8 v0\n  v3 = iconst.i8 3\n  v4 = icmp.eq v2, v3\n  br v4, b1, b2\nb1:\n  ret v1\nb2:\n  v5 = iconst.i8 200\n  v6 = icmp.ugt v2, v5\n  br v6, b3, b4\nb3:\n  v7 = add.i64 v1, v1\n  ret v7\nb4:\n  v8 = iconst.i64 0\n  ret v8\nfn @paths\n  sig (i64, i64, i64) -> i64\nb0(v0: i64, v1: i64, v2: i64):\n  v3 = trunc.i8 v0\n  v4 = trunc.i8 v1\n  v5 = add.i8 v3, v4\n  v6 = iconst.i64 0\n  v7 = icmp.eq v2, v6\n  br v7, b1, b2\nb1:\n  v8 = iconst.i8 5\n  v9 = icmp.ugt v5, v8\n  br v9, b3, b2\nb2:\n  v10 = zext.i64 v5\n  ret v10\nb3:\n  ret v6\n";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the Linux x86-64 object",
    );
    let one = "lir ptr 8\nsym @pick fn global\nfn @pick\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n  v2 = trunc.i8 v0\n  v3 = iconst.i8 3\n  v4 = icmp.eq v2, v3\n  br v4, b1, b2\nb1:\n  ret v1\nb2:\n  v5 = iconst.i8 200\n  v6 = icmp.ugt v2, v5\n  br v6, b3, b4\nb3:\n  v7 = add.i64 v1, v1\n  ret v7\nb4:\n  v8 = iconst.i64 0\n  ret v8\n";
    assert(
        object_of(one, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj),
        "the Linux arm64 object",
    );
    // `uxtb wd, wn`.
    assert_eq(elf_text_count(&obj, 0xFFFFFC00, 0x53001C00), 1);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = "#include <stdint.h>\nint64_t pick(int64_t, int64_t);\nint64_t paths(int64_t, int64_t, int64_t);\nint main(void) {\n  if (pick(3 + 256 * 5, 9) != 9 || pick(201, 9) != 18 || pick(201 + 256, 9) != 18 || pick(7, 9) != 0) return 1;\n  /* 255 + 2 is 1 in 8 bits, on the path that skips the comparison and on the one through it. */\n  if (paths(255, 2, 1) != 1 || paths(255, 2, 0) != 1) return 2;\n  if (paths(10, 0, 0) != 0 || paths(4, 1, 0) != 5) return 3;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// Funnel shifts, `x << k | y >> (w - k)` of two values by constants (`lv::rotate_of`: arm64 `extr`, x86-64
// `shld`), of 64 and 32 bits, through `or`, `xor` and `add`, the right-shifted value first or second, one
// that stays live, and one in a loop that reads the loop's old value only through its folded shift, whose
// result goes back to that value (`x64gen::step_reg` gives it the register only when nothing else reads
// it); and the high half of a product whose operand dies in the register `mul` reads on x86-64 (`tri`, a
// triangle number from its 128-bit product's words).
@test
fn funnel_shifts_and_word_products_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @f64 fn global
sym @f32 fn global
sym @fadd fn global
sym @flive fn global
sym @halve fn global
sym @tri fn global
fn @f64
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 13
  v3 = iconst.i64 51
  v4 = shl.i64 v0, v2
  v5 = lshr.i64 v1, v3
  v6 = or.i64 v4, v5
  ret v6
fn @f32
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 5
  v3 = iconst.i32 27
  v4 = lshr.i32 v1, v2
  v5 = shl.i32 v0, v3
  v6 = xor.i32 v4, v5
  ret v6
fn @fadd
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 63
  v3 = iconst.i64 1
  v4 = shl.i64 v1, v2
  v5 = lshr.i64 v0, v3
  v6 = add.i64 v5, v4
  ret v6
fn @flive
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 40
  v3 = iconst.i64 24
  v4 = shl.i64 v1, v2
  v5 = lshr.i64 v0, v3
  v6 = or.i64 v4, v5
  v7 = add.i64 v6, v0
  v8 = xor.i64 v7, v1
  ret v8
fn @halve
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 63
  jmp b1(v3, v0, v1)
b1(v6: i64, v7: i64, v8: i64):
  v9 = icmp.ult v6, v2
  br v9, b2, b3
b2:
  v10 = lshr.i64 v7, v4
  v11 = shl.i64 v8, v5
  v12 = or.i64 v11, v10
  v13 = lshr.i64 v8, v4
  v14 = add.i64 v6, v4
  jmp b1(v14, v12, v13)
b3:
  v15 = xor.i64 v7, v8
  ret v15
fn @tri
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = iconst.i64 63
  v3 = sub.i64 v0, v1
  v4 = mul.i64 v0, v3
  v5 = mulhu.i64 v0, v3
  v6 = lshr.i64 v4, v1
  v7 = shl.i64 v5, v2
  v8 = or.i64 v6, v7
  ret v8
)";
    let drv = M"(#include <stdint.h>
int64_t f64(int64_t, int64_t);
int32_t f32(int32_t, int32_t);
int64_t fadd(int64_t, int64_t);
int64_t flive(int64_t, int64_t);
int64_t halve(int64_t, int64_t, int64_t);
int64_t tri(int64_t);
int main(void) {
  uint64_t x = 0x9e3779b97f4a7c15u, y = 0xc2b2ae3d27d4eb4fu;
  uint32_t a = 0x85ebca6bu, b = 0x27d4eb2fu;
  if ((uint64_t)f64((int64_t)x, (int64_t)y) != (x << 13 | y >> 51)) return 1;
  if ((uint32_t)f32((int32_t)a, (int32_t)b) != (b >> 5 ^ a << 27)) return 2;
  if ((uint64_t)fadd((int64_t)x, (int64_t)y) != (x >> 1) + (y << 63)) return 3;
  if ((uint64_t)flive((int64_t)x, (int64_t)y) != (((y << 40 | x >> 24) + x) ^ y)) return 4;
  unsigned __int128 w = (unsigned __int128)y << 64 | x;
  for (int k = 0; k < 37; k++) w >>= 1;
  if ((uint64_t)halve((int64_t)x, (int64_t)y, 37) != ((uint64_t)w ^ (uint64_t)(w >> 64))) return 7;
  uint64_t n = 0x123456789u;
  if ((uint64_t)tri((int64_t)n) != (uint64_t)((unsigned __int128)n * (n - 1) >> 1)) return 5;
  if (tri(0) != 0 || tri(1) != 0 || tri(10) != 45) return 6;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// Loads and stores at an index that is a 32-bit value zero- or sign-extended (arm64 `uxtw`, `sxtw`; a
// negative index), or an 8- or 16-bit parameter zero-extended (Apple arm64: the caller extended it).
@test
fn extended_indexes_address_right() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @ld32 fn global
sym @lds32 fn global
sym @st32 fn global
sym @ld8 fn global
sym @ld16 fn global
fn @ld32
  sig (ptr, i32) -> i32
b0(v0: ptr, v1: i32):
  v2 = zext.i64 v1
  v3 = ptradd v0, v2 * 4
  v4 = load.i32 v3 align 2
  ret v4
fn @lds32
  sig (ptr, i32) -> i64
b0(v0: ptr, v1: i32):
  v2 = sext.i64 v1
  v3 = ptradd v0, v2 * 8
  v4 = load.i64 v3 align 3
  ret v4
fn @st32
  sig (ptr, i32, i16) -> void
b0(v0: ptr, v1: i32, v2: i16):
  v3 = zext.i64 v1
  v4 = ptradd v0, v3 * 2
  store v2, v4 align 1
  ret
fn @ld8
  sig (ptr, i8) -> i32
b0(v0: ptr, v1: i8):
  v2 = zext.i64 v1
  v3 = ptradd v0, v2 * 4
  v4 = load.i32 v3 align 2
  ret v4
fn @ld16
  sig (ptr, i16) -> i32
b0(v0: ptr, v1: i16):
  v2 = zext.i64 v1
  v3 = ptradd v0, v2 * 4
  v4 = load.i32 v3 align 2
  ret v4
)";
    let drv = "#include <stdint.h>\nint32_t ld32(const int32_t *, uint32_t);\nint64_t lds32(const int64_t *, int32_t);\nvoid st32(int16_t *, uint32_t, int16_t);\nint32_t ld8(const int32_t *, uint8_t);\nint32_t ld16(const int32_t *, uint16_t);\nstatic int32_t a[70000];\nstatic int64_t w[9] = {1, 2, 3, 4, 5, 6, 7, 8, 9};\nstatic int16_t h[8];\nint main(void) {\n  for (int i = 0; i < 70000; i++) a[i] = i * 3;\n  if (ld32(a, 65537) != 196611) return 1;\n  if (lds32(w + 4, -3) != 2 || lds32(w + 4, 4) != 9) return 2;\n  st32(h, 5, -7);\n  if (h[5] != -7 || h[4] != 0) return 3;\n  if (ld8(a, 255) != 765) return 4;\n  if (ld16(a, 65535) != 196605) return 5;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
}

// wasm32 extends a 64-bit operand at its one use in its block (`lv::FOLD_WIDEN`), no local: `@space`'s
// byte count of a shift is local.get 0, i64.extend_i32_u, i64.shr_u; its truncation, which only an `and`
// with a byte reads, is i32.wrap_i64 with no mask (`lv::FOLD_FREE_ZEXT`). `@wide` sign-extends. Both give
// the C results.
@test
fn extensions_to_64_bits_happen_at_their_use() {
    let lir = M"(lir ptr 8
sym @space fn global
sym @wide fn global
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
fn @wide
  sig (i32, i64) -> i64
b0(v0: i32, v1: i64):
  v2 = iconst.i64 3
  v3 = mul.i64 v1, v2
  v4 = sext.i64 v0
  v5 = add.i64 v3, v4
  ret v5
)";
    let mut obj = Vector::<u8>::new();
    let w = format("lir ptr 4\n{}", lir.slice(10, lir.len()));
    assert(
        object_of(&w, tgt::axis_index("wasm", false), tgt::axis_index("wasm32", true), 0, &mut obj),
        "the wasm object",
    );
    // local.get 0, i64.extend_i32_u, i64.shr_u, i32.wrap_i64, i32.and, end.
    let sp: [u8; 7] = [0x20, 0x00, 0xAD, 0x88, 0xA7, 0x71, 0x0B];
    assert(holds(&obj, sp[0..7]), "space");
    // local.get 0, i64.extend_i32_s, i64.add.
    let wd: [u8; 4] = [0x20, 0x00, 0xAC, 0x7C];
    assert(holds(&obj, wd[0..4]), "wide");
    let drv = M"(#include <stdint.h>
uint8_t space(uint8_t);
int64_t wide(int32_t, int64_t);
int main(void) {
  for (int c = 0; c < 256; c++)
    if (space((uint8_t)c) != (c == 32 || c == 9 || c == 10 || c == 13)) return 1;
  static const int32_t xs[4] = {-5, 0, 7, -2147483647 - 1};
  for (int k = 0; k < 4; k++)
    if (wide(xs[k], 1000000000000ll) != 3000000000000ll + xs[k]) return 2;
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// Byte swaps of 16, 32 and 64 bits (wasm32 has no instruction: rotates and masks, `byte_swap`) give C's
// `__builtin_bswap16`, `32` and `64`.
@test
fn byte_swaps_of_each_width_run() {
    let lir = M"(lir ptr 8
sym @sw16 fn global
sym @sw32 fn global
sym @sw64 fn global
fn @sw16
  sig (i16) -> i16
b0(v0: i16):
  v1 = bswap.i16 v0
  ret v1
fn @sw32
  sig (i32) -> i32
b0(v0: i32):
  v1 = bswap.i32 v0
  ret v1
fn @sw64
  sig (i64) -> i64
b0(v0: i64):
  v1 = bswap.i64 v0
  ret v1
)";
    let drv = M"(#include <stdint.h>
uint16_t sw16(uint16_t);
uint32_t sw32(uint32_t);
uint64_t sw64(uint64_t);
int main(void) {
  uint64_t x = 0x0123456789ABCDEFull;
  for (int k = 0; k < 64; k++) {
    x = x * 6364136223846793005ull + 1442695040888963407ull;
    if (sw16((uint16_t)x) != __builtin_bswap16((uint16_t)x)) return 1;
    if (sw32((uint32_t)x) != __builtin_bswap32((uint32_t)x)) return 2;
    if (sw64(x) != __builtin_bswap64(x)) return 3;
  }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// A count of leading zeros that only `clz ^ (width - 1)` reads, the top bit's index (x86-64: `bsr` alone,
// `lv::FOLD_BLEN`), of 32 and 64 bits, gives `2 * width - 1` for 0.
@test
fn top_bit_indexes_run() {
    let lir = M"(lir ptr 8
sym @top32 fn global
sym @top64 fn global
fn @top32
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 31
  v2 = clz.i32 v0
  v3 = xor.i32 v2, v1
  ret v3
fn @top64
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 63
  v2 = clz.i64 v0
  v3 = xor.i64 v2, v1
  ret v3
)";
    let drv = M"(#include <stdint.h>
int32_t top32(int32_t);
int64_t top64(int64_t);
int main(void) {
  if (top32(0) != 63 || top64(0) != 127) return 1;
  for (int k = 0; k < 64; k++) {
    uint64_t x = (1ull << k) | (k > 3 ? 5ull : 0ull);
    if (top64((int64_t)x) != k) return 2;
    if (k < 32 && top32((int32_t)(uint32_t)x) != k) return 3;
  }
  return 0;
}
)";
    if !cli::has_cc() {
        return; // a C driver links it
    }
    assert_eq(run_native(lir, drv), 0);
}

// Left shifts of zero extensions: when the shift moves every bit the extension clears out of the result,
// it shifts the narrow value's register (`lv::FOLD_ZSHL`), whose bits above the value are not 0 (the
// values are truncations); a shift that leaves some of them keeps the extension.
@test
fn shifts_of_zero_extensions_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @hi32 fn global
sym @hi40 fn global
sym @b24 fn global
sym @h8 fn global
fn @hi32
  sig (i64) -> i64
b0(v0: i64):
  v1 = trunc.i32 v0
  v2 = zext.i64 v1
  v3 = iconst.i64 32
  v4 = shl.i64 v2, v3
  ret v4
fn @hi40
  sig (i64) -> i64
b0(v0: i64):
  v1 = trunc.i32 v0
  v2 = zext.i64 v1
  v3 = iconst.i64 40
  v4 = shl.i64 v2, v3
  ret v4
fn @b24
  sig (i32) -> i32
b0(v0: i32):
  v1 = trunc.i8 v0
  v2 = zext.i32 v1
  v3 = iconst.i32 24
  v4 = shl.i32 v2, v3
  ret v4
fn @h8
  sig (i64) -> i64
b0(v0: i64):
  v1 = trunc.i16 v0
  v2 = zext.i64 v1
  v3 = iconst.i64 8
  v4 = shl.i64 v2, v3
  ret v4
)";
    let drv = M"(#include <stdint.h>
uint64_t hi32(uint64_t);
uint64_t hi40(uint64_t);
uint32_t b24(uint32_t);
uint64_t h8(uint64_t);
int main(void) {
  uint64_t xs[4] = {0, 0x123456789ABCDEF0u, 0xFFFFFFFFFFFFFFFFu, 0x80000001FFFF7F80u};
  for (int i = 0; i < 4; i++) {
    uint64_t x = xs[i];
    if (hi32(x) != (uint64_t)(uint32_t)x << 32) return 1;
    if (hi40(x) != (uint64_t)(uint32_t)x << 40) return 2;
    if (b24((uint32_t)x) != (uint32_t)(uint8_t)x << 24) return 3;
    if (h8(x) != (uint64_t)(uint16_t)x << 8) return 4;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// Narrow integer parameters and their zero extensions: wasm keeps every narrow integer zero-extended in an
// i32 local, so an unsigned parameter, which the caller extends, needs no mask and its extension is no
// copy (`lv::FOLD_FREE_ZEXT`); a signed one, which the caller sign-extends, is masked at the entry. The C
// driver passes values whose bits above the narrow type are set where the type is signed.
@test
fn narrow_parameters_extend_once_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @usum fn global
sym @ssum fn global
sym @mix fn global
fn @usum
  sig (i8, i16) -> i32
b0(v0: i8, v1: i16):
  v2 = zext.i32 v0
  v3 = zext.i32 v1
  v4 = add.i32 v2, v3
  ret v4
fn @ssum
  sig (i8.s, i16.s) -> i32
b0(v0: i8, v1: i16):
  v2 = zext.i32 v0
  v3 = zext.i32 v1
  v4 = add.i32 v2, v3
  ret v4
fn @mix
  sig (i8, i8.s) -> i32
b0(v0: i8, v1: i8):
  v2 = zext.i16 v0
  v3 = zext.i32 v2
  v4 = sext.i32 v1
  v5 = mul.i32 v3, v4
  v6 = zext.i32 v1
  v7 = add.i32 v5, v6
  ret v7
)";
    let drv = M"(#include <stdint.h>
int32_t usum(uint8_t, uint16_t);
int32_t ssum(int8_t, int16_t);
int32_t mix(uint8_t, int8_t);
int main(void) {
  if (usum(200, 60000) != 60200) return 1;
  if (ssum(-1, -2) != 255 + 65534) return 2;
  if (mix(250, -3) != 250 * -3 + 253) return 3;
  if (mix(7, 100) != 800) return 4;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A copy of 100 bytes whose regions may overlap (`memcpy.overlap`: an aggregate assignment) is inline on
// arm64 and x86-64: every chunk loaded before the first store, so it is right for a source before the
// destination, after it, and the same; one of 200 bytes calls `memmove`. Copies of 128 bytes to and from
// a slot at frame offset 928 pass the reach of arm64's pair forms (1008) at their fourth pair: its
// chunks go one by one (`far` reads and writes those 32 bytes through a pointer too, so a wrong offset
// shows). The functions give the C results on the host.
@test
fn an_overlapping_copy_of_100_bytes_is_inline() {
    let head = "lir ptr 8\nsym @assign fn global\nsym @far fn global\nsym @zero fn global\n";
    let zero = M"(fn @zero
  sig (ptr, ptr, i64) -> i64
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = add.i64 v2, v3
  memcpy.overlap v0, v1, v3
  ret v4
)";
    let far = M"(fn @far
  sig (ptr, ptr) -> void
  slot s0 size 928 align 4
  slot s1 size 128 align 4
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 128
  v3 = slotaddr s1
  memcpy.overlap v3, v1, v2
  v4 = slotaddr s1
  v5 = ptradd v4+96
  v6 = iconst.i64 32
  memcpy.overlap v0, v5, v6
  memcpy.overlap v5, v1, v6
  v7 = slotaddr s1
  v8 = ptradd v0+32
  memcpy.overlap v8, v7, v2
  ret
)";
    let assign = "fn @assign\n  sig (ptr, ptr) -> void\nb0(v0: ptr, v1: ptr):\n  v2 = iconst.i64 100\n  memcpy.overlap v0, v1, v2\n  ret\n";
    let long = "fn @assign\n  sig (ptr, ptr) -> void\nb0(v0: ptr, v1: ptr):\n  v2 = iconst.i64 200\n  memcpy.overlap v0, v1, v2\n  ret\n";
    let linux = tgt::axis_index("linux", false);
    let name: [u8; 7] = [b'm', b'e', b'm', b'm', b'o', b'v', b'e'];
    for isa in [tgt::axis_index("aarch64", true), tgt::axis_index("x86_64", true)] {
        let mut o = Vector::<u8>::new();
        assert(
            object_of(format("{}{}{}{}", head, assign, far, zero).as_str(), linux, isa, 0, &mut o),
            "the object of the copy",
        );
        assert(!holds(&o, name[0..7]), "the copy calls no routine");
        let mut o2 = Vector::<u8>::new();
        assert(
            object_of(format("{}{}{}{}", head, assign, far, zero).as_str(), linux, isa, 2, &mut o2),
            "the opt object of the copy",
        );
        assert(!holds(&o2, name[0..7]), "the opt copy calls no routine");
        let mut g = Vector::<u8>::new();
        assert(
            object_of(format("{}{}{}{}", head, long, far, zero).as_str(), linux, isa, 0, &mut g),
            "the object of the long copy",
        );
        assert(holds(&g, name[0..7]), "the long copy calls memmove");
    }
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
#include <string.h>
void assign(void *, void *);
void far(void *, void *);
int64_t zero(void *, void *, int64_t);
int main(void) {
  unsigned char a[228], b[100], c[228];
  unsigned char f[128], g[160];
  for (int i = 0; i < 128; i++) f[i] = (unsigned char)(i * 11 + 5);
  if (zero(g, f, 42) != 42) return 7;
  far(g, f);
  if (memcmp(g, f + 96, 32) != 0) return 5;
  if (memcmp(g + 32, f, 96) != 0 || memcmp(g + 128, f, 32) != 0) return 6;
  for (int i = 0; i < 228; i++) a[i] = c[i] = (unsigned char)(i * 7 + 3);
  assign(a + 64, a + 64);
  if (memcmp(a, c, 228) != 0) return 1;
  assign(b, a + 5);
  if (memcmp(b, c + 5, 100) != 0) return 2;
  assign(a + 20, a);
  if (memcmp(a + 20, c, 100) != 0 || memcmp(a, c, 20) != 0 || memcmp(a + 120, c + 120, 108) != 0) return 3;
  memcpy(a, c, 228);
  assign(a, a + 9);
  if (memcmp(a, c + 9, 100) != 0 || memcmp(a + 100, c + 100, 128) != 0) return 4;
  return 0;
}
)";
    assert_eq(run_native(format("{}{}{}{}", head, assign, far, zero).as_str(), drv), 0);
}

// The functions of `min_forms` for forms `forms` and vector types `tys` (their bytes `nbs`, the words of
// their -0.0 lanes `zs`): each loads vectors at its first two operands and stores their minimum, then their
// maximum, at the third.
fn min_forms(forms: []str, tys: []str, nbs: []u32, zs: []str) String {
    let mut t = String::from_str("lir ptr 8\n");
    for f in 0..forms.len() {
        for q in 0..tys.len() {
            let (p, ty) = (forms[f], tys[q]);
            t.format_into(
                "sym @{}_{} fn global\nfn @{}_{}\n  sig (ptr, ptr, ptr) -> void\nb0(v0: ptr, v1: ptr, v2: ptr):\n  v3 = load.{} v0 align 0\n  v4 = load.{} v1 align 0\n",
                p,
                ty,
                p,
                ty,
                ty,
                ty,
            );
            if p == "q" {
                // arm64: of both operands quieted.
                t.format_into(
                    "  v5 = vop.max.num.{} (v3, v3)\n  v6 = vop.max.num.{} (v4, v4)\n  v7 = vop.min.num.first.{} (v5, v6)\n  v8 = vop.max.num.first.{} (v5, v6)\n",
                    ty,
                    ty,
                    ty,
                    ty,
                );
            } else if p == "f" {
                // x86-64: of the first quieted.
                t.format_into(
                    "  v5 = wconst.{} {}\n  v6 = fadd.{} v3, v5\n  v7 = vop.min.num.first.{} (v6, v4)\n  v8 = vop.max.num.first.{} (v6, v4)\n",
                    ty,
                    zs[q],
                    ty,
                    ty,
                    ty,
                );
            } else if p == "nq" {
                // arm64: of a number and the second quieted.
                t.format_into(
                    "  v5 = vop.max.num.{} (v4, v4)\n  v6 = iconst.i64 0\n  v7 = vop.min.num.number.first.{} (v3, v5)\n  v8 = vop.max.num.number.first.{} (v3, v5)\n",
                    ty,
                    ty,
                    ty,
                );
            } else {
                // `e`: the minimumNumber's own (wasm32); `n` (x86-64) and `en` (wasm32): of a number.
                let op = if p == "e" {
                    ""
                } else if p == "n" {
                    ".num.number"
                } else {
                    ".number"
                };
                t.format_into(
                    "  v5 = iconst.i64 0\n  v6 = iconst.i64 0\n  v7 = vop.min{}.{} (v3, v4)\n  v8 = vop.max{}.{} (v3, v4)\n",
                    op,
                    ty,
                    op,
                    ty,
                );
            }
            t.format_into("  store v7, v2 align 0\n  store v8, v2+{} align 0\n  ret\n", nbs[q]);
        }
    }
    return t;
}

// A float minimumNumber and maximumNumber as the lowering and the optimizer make them (`lir::lower`
// `min_num`, `lir::opt` `float_known`) give the operation's bits on every target, over both zeros,
// infinities, a subnormal and quiet and signaling NaNs in either operand: arm64's of quieted operands,
// x86-64's of a quieted first operand (two NaNs give it: `.first`), wasm32's own; and of a first operand
// that holds numbers alone (`.number`), where x86-64 and wasm32 blend no lane for it.
@test
fn a_minimum_number_gives_its_bits_on_every_target() {
    let forms: [str; 6] = ["q", "f", "e", "nq", "n", "en"];
    let tys: [str; 3] = ["v4f32", "v2f64", "v8f32"];
    let nbs: [u32; 3] = [16, 16, 32];
    let z4 = "0x8000000080000000, 0x8000000080000000";
    let zs: [str; 3] = [
        z4,
        "0x8000000000000000, 0x8000000000000000",
        "0x8000000080000000, 0x8000000080000000, 0x8000000080000000, 0x8000000080000000",
    ];
    let lir = min_forms(forms[0..6], tys[0..3], nbs[0..3], zs[0..3]);
    // x86-64 with SSE2: a number first operand takes no unordered comparison (CMPPS 3); the minimumNumber
    // of any operands takes one, and with SSE4.1 a BLENDVPS.
    let x64 = tgt::axis_index("x86_64", true);
    let linux = tgt::axis_index("linux", false);
    for k in 0..3u32 {
        let one: [str; 1] = [
            if k == 0 {
                "n"
            } else {
                "f"
            },
        ];
        let opts: u32 = if k == 2 {
            SSE41
        } else {
            0
        };
        let text = min_forms(one[0..1], tys[0..1], nbs[0..1], zs[0..1]);
        let mut obj = Vector::<u8>::new();
        assert(object_of(&text, linux, x64, opts, &mut obj), "the x86-64 object");
        let mut unord = false;
        for x in 0..obj.len() - 4 {
            unord = unord || obj[x] == 0x0F && obj[x + 1] == 0xC2 && obj[x + 3] == 0x03;
        }
        assert_eq(unord, k != 0);
        let bps: [u8; 3] = [0x0F, 0x38, 0x14];
        assert_eq(holds(&obj, bps[0..3]), k == 2);
    }
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <string.h>
#include <stdint.h>
typedef void (*fn3)(const void *, const void *, void *);
#define D(p) void p##_v4f32(const void *, const void *, void *); void p##_v2f64(const void *, const void *, void *); void p##_v8f32(const void *, const void *, void *);
D(q) D(f) D(e) D(nq) D(n) D(en)
#if defined(__aarch64__)
#define G(t) q_##t
#define N(t) nq_##t
#elif defined(__x86_64__)
#define G(t) f_##t
#define N(t) n_##t
#else
#define G(t) e_##t
#define N(t) en_##t
#endif
/* The minimumNumber (the maximumNumber when max) of encodings a and b: a NaN gives the other operand, two
   give a quieted, -0 is below +0. */
static uint64_t ref(uint64_t a, uint64_t b, int max, int dbl) {
  uint64_t mag = dbl ? 0x7fffffffffffffffull : 0x7fffffffull, inf = dbl ? 0x7ff0000000000000ull : 0x7f800000ull;
  int an = (a & mag) > inf, bn = (b & mag) > inf;
  if (an && bn) return a | (dbl ? 1ull << 51 : 1ull << 22);
  if (an) return b;
  if (bn) return a;
  double x, y;
  if (dbl) { memcpy(&x, &a, 8); memcpy(&y, &b, 8); }
  else { float fx, fy; uint32_t a4 = (uint32_t)a, b4 = (uint32_t)b; memcpy(&fx, &a4, 4); memcpy(&fy, &b4, 4); x = fx; y = fy; }
  if (x == y) return max ? a & b : a | b;
  return (max ? x > y : x < y) ? a : b;
}
static const uint32_t S4[12] = {0x3f800000, 0xbf800000, 0, 0x80000000, 0x7f800000, 0xff800000, 0x40600000, 0x00000001, 0x7fc00000, 0x7f800001, 0xffc01234, 0x7fa00023};
static const uint64_t S8[12] = {0x3ff0000000000000ull, 0xbff0000000000000ull, 0, 0x8000000000000000ull, 0x7ff0000000000000ull, 0xfff0000000000000ull, 0x400c000000000000ull, 1, 0x7ff8000000000000ull, 0x7ff0000000000001ull, 0xfff8000000001234ull, 0x7ff4000000000023ull};
/* f over every pair of the values (the first operand's among the eight numbers when numbers). */
static int check(fn3 f, int lanes, int dbl, int numbers) {
  int es = dbl ? 8 : 4;
  for (int i = 0; i < 12; i++) for (int j = 0; j < 12; j++) {
    uint64_t a[8], b[8];
    unsigned char A[32], B[32], O[64];
    for (int k = 0; k < lanes; k++) {
      int ia = (i + k) % (numbers ? 8 : 12), ib = (j + 5 * k) % 12;
      a[k] = dbl ? S8[ia] : S4[ia];
      b[k] = dbl ? S8[ib] : S4[ib];
      memcpy(A + k * es, &a[k], es);
      memcpy(B + k * es, &b[k], es);
    }
    f(A, B, O);
    for (int k = 0; k < lanes; k++) {
      uint64_t lo = ref(a[k], b[k], 0, dbl), hi = ref(a[k], b[k], 1, dbl);
      if (memcmp(O + k * es, &lo, es) != 0 || memcmp(O + (lanes + k) * es, &hi, es) != 0) return 1;
    }
  }
  return 0;
}
int main(void) {
  if (check(G(v4f32), 4, 0, 0)) return 1;
  if (check(G(v2f64), 2, 1, 0)) return 2;
  if (check(G(v8f32), 8, 0, 0)) return 3;
  if (check(N(v4f32), 4, 0, 1)) return 4;
  if (check(N(v2f64), 2, 1, 1)) return 5;
  if (check(N(v8f32), 8, 0, 1)) return 6;
  return 0;
}
)";
    assert_eq(run_native(&lir, drv), 0);
    assert_eq(run_sse41(&lir, drv), 0);
    assert_eq(run_wide(&lir, drv), 0);
    assert_eq(run_wasm(&lir, drv), 0);
}

// A zero extension of a narrow `or` is the `or`'s own register only where its bits above the type are 0:
// `@fit` joins two bytes (a left shift by 8 of a byte extended to 16 bits fits), `@over` shifts by 9 (bit 16
// of the 32-bit operation is set, and the extension clears it), `@down` shifts right. Each gives the C
// result.
@test
fn a_narrow_join_extends_only_where_its_upper_bits_may_be_set() {
    let lir = M"(lir ptr 8
sym @fit fn global
sym @over fn global
sym @down fn global
fn @fit
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i8 v0 align 0
  v2 = load.i8 v0+1 align 0
  v3 = zext.i16 v1
  v4 = zext.i16 v2
  v5 = iconst.i16 8
  v6 = shl.i16 v4, v5
  v7 = or.i16 v3, v6
  v8 = zext.i64 v7
  ret v8
fn @over
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i8 v0 align 0
  v2 = load.i8 v0+1 align 0
  v3 = zext.i16 v1
  v4 = zext.i16 v2
  v5 = iconst.i16 9
  v6 = shl.i16 v4, v5
  v7 = or.i16 v3, v6
  v8 = zext.i64 v7
  ret v8
fn @down
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i16 v0 align 0
  v2 = load.i8 v0+1 align 0
  v3 = zext.i16 v2
  v4 = iconst.i16 3
  v5 = lshr.i16 v1, v4
  v6 = xor.i16 v5, v3
  v7 = zext.i64 v6
  ret v7
)";
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
#include <string.h>
int64_t fit(const uint8_t *);
int64_t over(const uint8_t *);
int64_t down(const uint8_t *);
int main(void) {
  for (int k = 0; k < 256; k += 17) {
    uint8_t b[2] = {(uint8_t)(k * 3 + 1), (uint8_t)(255 - k)};
    uint16_t w;
    memcpy(&w, b, 2);
    if (fit(b) != (int64_t)(uint16_t)(b[0] | b[1] << 8)) return 1;
    if (over(b) != (int64_t)(uint16_t)(b[0] | b[1] << 9)) return 2;
    if (down(b) != (int64_t)(uint16_t)((w >> 3) ^ b[1])) return 3;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// A loop counter carried extended (`lir::loops::wide_ivs`), whose extension is its 32-bit step's result
// (`lv::FOLD_ZX32`): the sums of every stride.
@test
fn extended_counters_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @strided fn global
fn @strided
  sig (ptr, i32, i32) -> i64
b0(v0: ptr, v1: i32, v2: i32):
  v3 = iconst.i32 0
  v4 = iconst.i64 0
  v5 = icmp.ne v1, v3
  br v5, b1(v4, v4), b3
b1(v6: i64, v7: i64):
  v8 = trunc.i32 v6
  v9 = ptradd v0, v6 * 8
  v10 = load.i64 v9 align 3
  v11 = add.i64 v7, v10
  v12 = add.i32 v8, v2
  v13 = icmp.ult v12, v1
  v14 = zext.i64 v12
  br v13, b1(v14, v11), b2(v11)
b2(v15: i64):
  ret v15
b3:
  ret v4
)";
    let drv = M"(#include <stdint.h>
int64_t strided(const int64_t *, uint32_t, uint32_t);
int main(void) {
  int64_t a[64];
  for (int i = 0; i < 64; i++) a[i] = i * 3 + 1;
  for (uint32_t n = 0; n < 64; n++) {
    for (uint32_t k = 1; k < 9; k++) {
      int64_t s = 0;
      for (uint32_t i = 0; i < n; i += k) s += a[i];
      if (strided(a, n, k) != s) return 1;
    }
  }
  /* A stride past the end: one element. */
  if (strided(a, 0x40, 0xFFFFFFF0u) != a[0]) return 2;
  return 0;
}
)";
    // The form is a 64-bit target's (`Package.wide_ivs`): no wasm32 run.
    assert_eq(run_native(lir, drv), 0);
}

// Scalar vector lowering (`vscalar`): `reverse_bits` compiles and matches the LIR model across targets
// without `O_BITREV` (x86-64, wasm32), and `minimum`/`maximum` keep signaling NaN bits unquieted while
// `min.num` quiets two NaNs.
@test
fn scalar_lowered_bitrev_and_fminmax_match_on_every_target() {
    let lir = M"(lir ptr 8
sym @check fn global
fn @check
  sig () -> i64
  slot s0 size 16 align 4
  slot s1 size 16 align 4
  slot s2 size 16 align 4
b0:
  v0 = slotaddr s0
  v1 = slotaddr s1
  v2 = slotaddr s2
  v3 = wconst.v2i64 0x0123456789abcdef, 0x80ff7f0100000001
  store v3, v0 align 4
  v4 = load.v8i8 v0 align 4
  v5 = vop.reverse_bits.v8i8 (v4)
  store v5, v2 align 4
  v6 = load.i64 v2 align 3
  v7 = load.v4i16 v0 align 4
  v8 = vop.reverse_bits.v4i16 (v7)
  store v8, v2 align 4
  v9 = load.i64 v2 align 3
  v10 = load.v2i32 v0 align 4
  v11 = vop.reverse_bits.v2i32 (v10)
  store v11, v2 align 4
  v12 = load.i64 v2 align 3
  v13 = vop.reverse_bits.v2i64 (v3)
  store v13, v2 align 4
  v14 = load.i64 v2 align 3
  v15 = load.i64 v2+8 align 3
  v16 = wconst.v4f32 0xffa0000080000000, 0x3f8000007fc00001
  v17 = wconst.v4f32 0x0000000000000000, 0xffa00000ffa00000
  v18 = vop.minimum.v4f32 (v16, v17)
  store v18, v0 align 4
  v19 = vop.maximum.v4f32 (v16, v17)
  store v19, v1 align 4
  v20 = vop.min.num.v4f32 (v16, v17)
  store v20, v2 align 4
  v21 = load.i64 v0 align 3
  v22 = load.i64 v0+8 align 3
  v23 = load.i64 v1 align 3
  v24 = load.i64 v1+8 align 3
  v25 = load.i64 v2 align 3
  v26 = load.i64 v2+8 align 3
  v27 = xor.i64 v6, v9
  v28 = xor.i64 v27, v12
  v29 = xor.i64 v28, v14
  v30 = xor.i64 v29, v15
  v31 = xor.i64 v30, v21
  v32 = xor.i64 v31, v22
  v33 = xor.i64 v32, v23
  v34 = xor.i64 v33, v24
  v35 = xor.i64 v34, v25
  v36 = xor.i64 v35, v26
  ret v36
)";
    let mut err = String::new();
    let parsed = lparse::parse(lir, &mut err);
    assert(parsed.is_some(), err.as_str());
    let base = parsed.unwrap();
    let mut e0 = leval::Eval::new(&base);
    let o0 = e0.run(base.find_symbol("check"), []);
    assert_eq(o0.kind, leval::EV_OK);
    let targets: [(str, str, u32); 4] = [
        ("linux", "x86_64", 8),
        ("windows", "x86_64", 8),
        ("macos", "aarch64", 8),
        ("wasm", "wasm32", 4),
    ];
    for t in targets {
        let (os_s, isa_s, ptr_b) = t;
        let os = tgt::axis_index(os_s, false);
        let isa = tgt::axis_index(isa_s, true);
        let text = if ptr_b == 4 {
            format("lir ptr 4\n{}", lir.slice(10, lir.len()))
        } else {
            String::from_str(lir)
        };
        let mut perr = String::new();
        let mut p = lparse::parse(&text, &mut perr).unwrap();
        assert(nat::prepare(&mut p, os, isa, &mut perr), perr.as_str());
        let mut v = verify::Verifier::new();
        assert(v.check(&p, "check", &p.bodies[0]), v.err.as_str());
        let mut e = leval::Eval::new(&p);
        let o = e.run(p.find_symbol("check"), []);
        assert_eq(o.kind, leval::EV_OK);
        assert_eq(o.value, o0.value);
        let mut obj = Vector::<u8>::new();
        assert(object_of(&text, os, isa, 0, &mut obj), os_s);
    }
}
