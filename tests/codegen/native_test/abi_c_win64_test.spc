// Native backend tests for C ABI, Win64, 128-bit ABI, TLS, and inline asm.
import tests::codegen::native_test::helpers as *;
import lir::ir as *;
import lir::parse as lparse;
import target::native as nat;
import target::table as tgt;
import target::win64 as w64;
import target::aapcs64 as aa;
import target::sysv as sv;
import target::wasmabi as wa;
import codegen::abi as ab;
import codegen::live as lv;
import tests::cli_harness as cli;
import std::platform::fs;
import module::loader;

// An aggregate passed in registers whose entry block only loads its parts: the loads take the registers
// when no call comes before them, and read its memory after one (the call writes the registers: its
// result arrives in the first one).
@test
fn register_passed_aggregate_parts_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @three fn global\nsym @before fn global\nsym @after fn global\nfn @before\n  layout l0 size 16 align 3 [0 i64, 8 i64]\n  sig (l0, i64) -> i64\nb0(v0: ptr, v1: i64):\n  v2 = load.i64 v0 align 3\n  v3 = load.i64 v0+8 align 3\n  v4 = call.i64 @three() : () -> i64\n  v5 = sub.i64 v2, v3\n  v6 = add.i64 v5, v4\n  v7 = add.i64 v6, v1\n  ret v7\nfn @after\n  layout l0 size 16 align 3 [0 i64, 8 i64]\n  sig (l0, i64) -> i64\nb0(v0: ptr, v1: i64):\n  v2 = call.i64 @three() : () -> i64\n  v3 = load.i64 v0 align 3\n  v4 = load.i64 v0+8 align 3\n  v5 = sub.i64 v3, v4\n  v6 = add.i64 v5, v2\n  v7 = add.i64 v6, v1\n  ret v7\n";
    let drv = "#include <stdint.h>\nstruct P { int64_t a, b; };\nint64_t before(struct P, int64_t);\nint64_t after(struct P, int64_t);\nint64_t three(void) { return 3000; }\nint main(void) {\n  struct P p = {50, 8};\n  if (before(p, 3) != 3045) return 1;\n  if (after(p, 4) != 3046) return 2;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A body whose one call is in a rare block, with aggregates in registers that its entry stores into slots,
// after a body of more blocks: the stores use the frame, so the frame is set up at the entry, not on the
// edge into the rare block (no shrink-wrapping).
@test
fn register_aggregates_stored_at_entry_keep_the_frame() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @steps fn global
sym @fail fn global
sym @need fn global
fn @steps
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = iconst.i64 3
  v3 = icmp.ult v0, v2
  br v3, b1, b2
b1:
  v4 = add.i64 v0, v1
  jmp b3(v4)
b2:
  v5 = sub.i64 v0, v1
  jmp b3(v5)
b3(v6: i64):
  v7 = icmp.eq v6, v2
  br v7, b4, b5
b4:
  v8 = mul.i64 v6, v2
  jmp b6(v8)
b5:
  v9 = xor.i64 v6, v2
  jmp b6(v9)
b6(v10: i64):
  ret v10
fn @need
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (ptr, l0, ptr, i32, i8, l0) -> i8
b0(v0: ptr, v1: ptr, v2: ptr, v3: i32, v4: i8, v5: ptr):
  br v4, b1, b2
b1:
  v6 = iconst.i8 1
  ret v6
b2: unlikely
  v7 = call.i8 @fail(v0, v1, v2, v3, v5) : (ptr, l0, ptr, i32, l0) -> i8
  ret v7
)";
    let drv = M"(#include <stdint.h>
struct S { const char *p; int64_t n; };
int64_t steps(int64_t);
int8_t need(void *, struct S, void *, int32_t, int8_t, struct S);
int8_t fail(void *c, struct S name, void *b, int32_t i, struct S what) {
  return (int8_t)(name.n + what.n + i + (c == b) + name.p[0] - what.p[0]);
}
int main(void) {
  struct S a = {"x", 5}, w = {"y", 7};
  int x = 0;
  if (steps(1) != 1 || steps(2) != 9 || steps(5) != 7) return 1;
  if (need(&x, a, &x, 2, 1, w) != 1) return 2;
  if (need(&x, a, &x, 2, 0, w) != 5 + 7 + 2 + 1 - 1) return 3;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// Aggregates a call takes in registers, built by stores into a slot no other access reads: the stores'
// values go to the argument registers (the last of each part, a constant, a float part, a slot two calls
// share); a slot read after the call keeps its stores, also one a call takes twice. A runtime call (`memset`) takes its operands from
// their registers, its fill byte extended.
@test
fn relayed_aggregate_arguments_and_runtime_calls_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @take fn global
sym @takef fn global
sym @relay fn global
sym @kept fn global
sym @take2 fn global
sym @peek fn global
sym @twice fn global
sym @fill fn global
fn @relay
  layout l0 size 16 align 3 [0 i64, 8 i64]
  layout l1 size 16 align 3 [0 f64, 8 i64]
  sig (i64, i64, f64) -> i64
  slot s0 size 16 align 3
  slot s1 size 16 align 3
b0(v0: i64, v1: i64, v2: f64):
  v3 = slotaddr s0
  v4 = iconst.i64 7
  store v0, v3 align 3
  store v4, v3+8 align 3
  store v1, v3+8 align 3
  v5 = call.i64 @take(v3, v0) : (l0, i64) -> i64
  store v5, v3 align 3
  store v4, v3+8 align 3
  v6 = call.i64 @take(v3, v1) : (l0, i64) -> i64
  v7 = slotaddr s1
  store v2, v7 align 3
  store v6, v7+8 align 3
  v8 = call.i64 @takef(v7) : (l1) -> i64
  v9 = add.i64 v8, v5
  ret v9
fn @kept
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (i64) -> i64
  slot s0 size 16 align 3
b0(v0: i64):
  v1 = slotaddr s0
  store v0, v1 align 3
  store v0, v1+8 align 3
  v2 = call.i64 @take(v1, v0) : (l0, i64) -> i64
  v3 = load.i64 v1+8 align 3
  v4 = add.i64 v2, v3
  ret v4
fn @twice
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (i64) -> i64
  slot s0 size 16 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 7
  store v0, v1 align 3
  store v2, v1+8 align 3
  v3 = call.i64 @take2(v1, v1) : (l0, l0) -> i64
  v4 = call.i64 @peek(v1) : (ptr) -> i64
  v5 = load.i64 v1+8 align 3
  v6 = add.i64 v3, v4
  v7 = add.i64 v6, v5
  ret v7
fn @fill
  sig (ptr, i32, i64) -> void
b0(v0: ptr, v1: i32, v2: i64):
  v3 = trunc.i8 v1
  memset v0, v3, v2
  ret
)";
    let drv = M"(#include <stdint.h>
#include <string.h>
struct P { int64_t a, b; };
struct Q { double d; int64_t b; };
int64_t relay(int64_t, int64_t, double);
int64_t kept(int64_t);
int64_t twice(int64_t);
void fill(unsigned char *, int, int64_t);
int64_t take(struct P p, int64_t k) { return p.a * 3 + p.b * 5 + k; }
int64_t take2(struct P p, struct P q) { return p.a * 3 + q.b * 5; }
int64_t peek(const struct P *p) { return p->a * 11 + p->b; }
int64_t takef(struct Q q) { return (int64_t)(q.d * 2) + q.b; }
int main(void) {
  int64_t t1 = 11 * 3 + 13 * 5 + 11;
  int64_t t2 = t1 * 3 + 7 * 5 + 13;
  if (relay(11, 13, 2.5) != 5 + t2 + t1) return 1;
  if (kept(4) != 4 * 3 + 4 * 5 + 4 + 4) return 2;
  if (twice(4) != 4 * 3 + 7 * 5 + 4 * 11 + 7 + 7) return 4;
  unsigned char b[40];
  memset(b, 1, sizeof b);
  fill(b + 3, 0x1A5, 29);
  for (int k = 0; k < 40; k++) {
    if (b[k] != (k >= 3 && k < 32 ? 0xA5 : 1)) return 3;
  }
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// A Microsoft x64 body that calls nothing and keeps no slot or spill needs no home area for callees: `@sum`
// (a vector loop and its scalar rest, the optimizer's output for a slice's sum) keeps every value in a
// caller-saved register (the slice's parts in the ones they arrive in: no `push rbx`), with no
// `sub rsp, 32`. It gives the C result.
@test
fn microsoft_x64_leaves_take_no_home_area() {
    let lir = M"(lir ptr 8
sym @sum fn global
fn @sum
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0) -> i32
b0(v0: ptr):
  v1 = load.ptr v0 align 3
  v2 = iconst.i32 0
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = load.i64 v0+8 align 3
  v6 = iconst.i64 -8
  v7 = and.i64 v5, v6
  v8 = icmp.ne v7, v3
  br v8, b3, b1(v3, v2)
b1(v9: i64, v10: i32): novec
  v11 = icmp.ult v9, v5
  br v11, b2(v9, v10), b7
b2(v12: i64, v13: i32):
  v14 = ptradd v1, v12 * 4 inbounds nonnull
  v15 = load.i32 v14 align 2
  v16 = add.i32 v13, v15
  v17 = add.i64 v12, v4
  v18 = icmp.ult v17, v5
  br v18, b2(v17, v16), b6(v16)
b3:
  v19 = wconst.v4i32 0x0, 0x0
  v20 = iconst.i64 8
  jmp b4(v3, v19, v19)
b4(v21: i64, v22: v4i32, v23: v4i32): novec
  v24 = ptradd v1, v21 * 4
  v25 = load.v4i32 v24 align 2
  v26 = add.v4i32 v22, v25
  v27 = load.v4i32 v24+16 align 2
  v28 = add.v4i32 v23, v27
  v29 = add.i64 v21, v20
  v30 = icmp.ult v29, v7
  br v30, b4(v29, v26, v28), b5
b5:
  v31 = add.v4i32 v26, v28
  v32 = vop.reduce_add.i32 (v31)
  jmp b1(v7, v32)
b6(v33: i32):
  ret v33
b7:
  ret v10
)";
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("windows", false), x64, OMIT_FP, &mut obj), "the Microsoft x64 object");
    let sub: [u8; 4] = [0x48, 0x83, 0xEC, 0x20];
    let push: [u8; 1] = [0x53];
    assert(!holds(&obj, sub[0..4]) && !holds(&obj, push[0..1]), "sum");
    let drv = M"(#include <stdint.h>
struct s { const int32_t *p; int64_t n; };
int32_t sum(struct s);
int main(void) {
  int32_t a[37];
  for (int k = 0; k < 37; k++) a[k] = k * 3 - 20;
  for (int n = 0; n <= 37; n++) {
    struct s v = {a, n};
    int32_t r = 0;
    for (int k = 0; k < n; k++) r += a[k];
    if (sum(v) != r) return 1;
  }
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
    }
}

// Variadic calls both ways: LIR calls a C function that reads an int, a long long, a double and an int,
// and C calls a LIR function that reads them. A `va_list` slot holds the largest one (AAPCS64's 32 bytes).
@test
fn variadic_calls_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @mix fn global ext
sym @call_mix fn global
sym @lsum fn global
fn @call_mix
  sig () -> i64
b0:
  v0 = iconst.i32 3
  v1 = iconst.i32 -7
  v2 = iconst.i64 1099511627776
  v3 = fconst.f64 0x4004000000000000
  v4 = iconst.i32 40
  v5 = call.i64 @mix(v0, v1, v2, v3, v4) : (i32, ... i32, i64, f64, i32) -> i64
  ret v5
fn @lsum
  sig (i32, ...) -> i64
  slot s0 size 32 align 3
b0(v0: i32):
  v1 = slotaddr s0
  vastart v1
  v2 = vaarg.i32 v1
  v3 = vaarg.i64 v1
  v4 = vaarg.f64 v1
  v5 = vaarg.i32 v1
  vaend v1
  v6 = sext.i64 v2
  v7 = add.i64 v6, v3
  v8 = fptosi.i64 v4
  v9 = add.i64 v7, v8
  v10 = sext.i64 v5
  v11 = add.i64 v9, v10
  v12 = sext.i64 v0
  v13 = mul.i64 v11, v12
  ret v13
)";
    let drv = "#include <stdarg.h>\n#include <stdint.h>\nint64_t call_mix(void);\nint64_t lsum(int, ...);\nint64_t mix(int n, ...) {\n  va_list ap;\n  va_start(ap, n);\n  int a = va_arg(ap, int);\n  long long b = va_arg(ap, long long);\n  double c = va_arg(ap, double);\n  int d = va_arg(ap, int);\n  va_end(ap);\n  return n * (a + b + (long long)c + d);\n}\nint main(void) {\n  int64_t want = 3 * (-7 + ((int64_t)1 << 40) + 2 + 40);\n  if (call_mix() != want) return 1;\n  if (lsum(3, -7, (long long)1 << 40, 2.5, 40) != want) return 2;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Variadic arguments past the argument registers: nine integers and nine floats, then an `__int128`, which
// the stack holds at 16-byte alignment (Apple and wasm keep every variadic argument in memory).
@test
fn variadic_arguments_past_the_registers_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @lmany fn global
fn @lmany
  sig (i32, ...) -> i64
  slot s0 size 32 align 3
b0(v0: i32):
  v1 = slotaddr s0
  vastart v1
  v2 = vaarg.i64 v1
  v3 = vaarg.i64 v1
  v4 = vaarg.i64 v1
  v5 = vaarg.i64 v1
  v6 = vaarg.i64 v1
  v7 = vaarg.i64 v1
  v8 = vaarg.i64 v1
  v9 = vaarg.i64 v1
  v10 = vaarg.i64 v1
  v11 = vaarg.f64 v1
  v12 = vaarg.f64 v1
  v13 = vaarg.f64 v1
  v14 = vaarg.f64 v1
  v15 = vaarg.f64 v1
  v16 = vaarg.f64 v1
  v17 = vaarg.f64 v1
  v18 = vaarg.f64 v1
  v19 = vaarg.f64 v1
  v20 = vaarg.i128 v1
  vaend v1
  v21 = add.i64 v2, v3
  v22 = add.i64 v21, v4
  v23 = add.i64 v22, v5
  v24 = add.i64 v23, v6
  v25 = add.i64 v24, v7
  v26 = add.i64 v25, v8
  v27 = add.i64 v26, v9
  v28 = add.i64 v27, v10
  v29 = fptosi.i64 v11
  v30 = add.i64 v28, v29
  v31 = fptosi.i64 v12
  v32 = add.i64 v30, v31
  v33 = fptosi.i64 v13
  v34 = add.i64 v32, v33
  v35 = fptosi.i64 v14
  v36 = add.i64 v34, v35
  v37 = fptosi.i64 v15
  v38 = add.i64 v36, v37
  v39 = fptosi.i64 v16
  v40 = add.i64 v38, v39
  v41 = fptosi.i64 v17
  v42 = add.i64 v40, v41
  v43 = fptosi.i64 v18
  v44 = add.i64 v42, v43
  v45 = fptosi.i64 v19
  v46 = add.i64 v44, v45
  v47 = trunc.i64 v20
  v48 = add.i64 v46, v47
  v49 = sext.i64 v0
  v50 = mul.i64 v48, v49
  ret v50
)";
    let drv = "#include <stdint.h>\nint64_t lmany(int, ...);\nint main(void) {\n  __int128 w = (__int128)1 << 70 | 33;\n  int64_t r = lmany(2, 1LL, 2LL, 3LL, 4LL, 5LL, 6LL, 7LL, 8LL, 9LL, 0.5, 1.5, 2.5, 3.5, 4.5, 5.5, 6.5, 7.5, 8.5, w);\n  return r == 2 * (45 + 36 + 33) ? 0 : 1;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A variadic body that calls only in a rare block, after a body of the same shape (arm64 shrink-wrapping):
// its entry stores the register save area (the standard convention), so it sets its frame up there, which
// the caller's frame relies on. The C side checks its own locals after the calls.
@test
fn a_variadic_body_with_rare_calls_keeps_its_frame_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @poll fn global ext
sym @first fn global
sym @second fn global
fn @first
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.eq v0, v1
  br v2, b1, b2
b1: cold
  v3 = call.i64 @poll() : () -> i64
  ret v3
b2:
  ret v0
fn @second
  sig (i64, ...) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.eq v0, v1
  br v2, b1, b2
b1: cold
  v3 = call.i64 @poll() : () -> i64
  ret v3
b2:
  ret v0
)";
    let drv = "#include <stdint.h>\nint64_t first(int64_t);\nint64_t second(int64_t, ...);\nint64_t poll(void) { return 0; }\nint main(void) {\n  volatile int64_t g[24];\n  for (int i = 0; i < 24; i++) g[i] = i + 1;\n  if (first(5) != 5 || second(7, 1, 2.0) != 7) return 1;\n  for (int i = 0; i < 24; i++) if (g[i] != i + 1) return 2;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Super-C's own convention under Microsoft x64 (`w64::classify`'s `sc`): a 16-byte aggregate (a slice)
// passes in two integer registers by position (rcx and rdx, then the next argument in r8) and returns in
// rax and rdx, where C's convention passes and returns it through memory. A function of that convention
// whose address the package takes gets a C entry, a thunk that calls it (`w64::thunks`), which the
// address names; a direct call names the function. The thunk is local to the object that takes the
// address: a unit's own part (`Sym.own`) and its other part each have their own. Only under Microsoft
// x64, and the objects build.
@test
fn slices_pass_in_two_registers_between_super_c_functions_on_windows() {
    let lir = M"(lir ptr 8
sym @sum fn global
sym @take fn global
sym @take2 fn global
sym @call fn global
fn @sum
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0, i32) -> l0
b0(v0: ptr, v1: i32, v2: ptr):
  v3 = load.ptr v0 align 3
  v4 = load.i64 v0+8 align 3
  v5 = zext.i64 v1
  v6 = add.i64 v4, v5
  store v3, v2 align 3
  store v6, v2+8 align 3
  ret
fn @take
  sig () -> ptr
b0:
  v0 = symaddr @sum
  ret v0
fn @take2
  sig () -> ptr
b0:
  v0 = symaddr @sum
  ret v0
fn @call
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (ptr, i64) -> i64
  slot s0 size 16 align 3
  slot s1 size 16 align 3
b0(v0: ptr, v1: i64):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = iconst.i32 3
  store v0, v2 align 3
  store v1, v2+8 align 3
  call @sum(v2, v4, v3) : (l0, i32) -> l0
  v5 = load.i64 v3+8 align 3
  ret v5
)";
    let mut err = String::new();
    let mut p = lparse::parse(lir, &mut err).unwrap();
    let b = &p.bodies[p.syms[p.find_symbol("sum") as usize].def as usize];
    let mut lay = ab::CallLayout::new();
    w64::classify(b, b.sig, 8, true, true, &mut lay);
    assert(
        lay.locs[0].kind == ab::L_REG && lay.locs[0].n == 2 && lay.locs[1].kind == ab::L_REG,
        "the slice in two registers",
    );
    assert_eq(lay.parts[lay.locs[0].p0 as usize].reg, w64::gp_arg(0));
    assert_eq(lay.parts[lay.locs[0].p0 as usize + 1].reg, w64::gp_arg(1));
    assert_eq(lay.parts[lay.locs[1].p0 as usize].reg, w64::gp_arg(2));
    assert(lay.ret.kind == ab::L_REG && lay.ret.n == 2, "the result in rax and rdx");
    w64::classify(b, b.sig, 8, false, false, &mut lay);
    assert(lay.locs[0].kind == ab::L_REF_REG && lay.ret.kind == ab::L_SRET, "C passes and returns it in memory");
    let x64 = tgt::axis_index("x86_64", true);
    assert(nat::prepare(&mut p, tgt::axis_index("windows", false), x64, &mut err), err.as_str());
    let th = p.find_symbol("sum.msabi");
    assert(th != NONE && p.syms[th as usize].used && p.syms[th as usize].def != NONE, "a C entry");
    let tk = &p.bodies[p.syms[p.find_symbol("take") as usize].def as usize];
    assert_eq(tk.syms[tk.insts[0].a as usize], th);
    let cl = &p.bodies[p.syms[p.find_symbol("call") as usize].def as usize];
    let sum = p.find_symbol("sum");
    let mut direct = false;
    let mut entry = false;
    for k in 0..cl.syms.len() {
        direct = direct || cl.syms[k] == sum;
        entry = entry || cl.syms[k] == th;
    }
    assert(direct && !entry, "a direct call names the function");
    // The thunk is local: it goes in the object of the code that takes the address, a unit's own.
    let mut u = lparse::parse(lir, &mut err).unwrap();
    let ut = u.find_symbol("take");
    u.syms.index_mut(ut as usize).unit = 0;
    u.syms.index_mut(ut as usize).own = true;
    assert(nat::prepare(&mut u, tgt::axis_index("windows", false), x64, &mut err), err.as_str());
    let uth = u.find_symbol("sum.msabi0");
    assert(uth != NONE && u.syms[uth as usize].unit == 0 && u.syms[uth as usize].own, "in the unit's own object");
    let mut q = lparse::parse(lir, &mut err).unwrap();
    assert(nat::prepare(&mut q, tgt::axis_index("linux", false), x64, &mut err), err.as_str());
    assert(q.find_symbol("sum.msabi") == NONE, "System V needs no entry");
    // Unit 0: `take` in its own part, `take2` in the other.
    let mut r = lparse::parse(lir, &mut err).unwrap();
    for name in ["sum", "take", "take2", "call"] {
        let s = r.find_symbol(name);
        r.syms.index_mut(s as usize).unit = 0;
        r.syms.index_mut(s as usize).own = name != "take2";
    }
    assert(nat::prepare(&mut r, tgt::axis_index("windows", false), x64, &mut err), err.as_str());
    // Named by object, 2 × the unit + 1 for the other part.
    let to = r.find_symbol("sum.msabi0");
    let ti = r.find_symbol("sum.msabi1");
    assert(to != NONE && r.syms[to as usize].own && r.syms[to as usize].unit == 0, "the own part's entry");
    assert(ti != NONE && !r.syms[ti as usize].own && r.syms[ti as usize].unit == 0, "the other part's entry");
    let t1 = &r.bodies[r.syms[r.find_symbol("take") as usize].def as usize];
    let t2 = &r.bodies[r.syms[r.find_symbol("take2") as usize].def as usize];
    assert(t1.syms[t1.insts[0].a as usize] == to && t2.syms[t2.insts[0].a as usize] == ti, "each part names its own");
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("windows", false), x64, 0, &mut obj), "the Microsoft x64 object");
    assert(object_of(lir, tgt::axis_index("linux", false), x64, 0, &mut obj), "the System V object");
}

// Small aggregates by value whose fields share an 8-byte chunk, in the form the optimizer gives them
// (`lir::opt`'s `agg_chunk`, `ret_chunks`): each parameter chunk is one load, which takes the chunk's
// register, and each result chunk one store, which the return moves into its register; a float's bits
// share a chunk with an integer. The C side reads each field.
@test
fn aggregate_fields_in_shared_chunks_cross_the_c_abi() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @padd fn global
sym @opt fn global
sym @fi fn global
sym @tri fn global
fn @padd
  layout l0 size 8 align 2 [0 i32, 4 i32]
  sig (l0, l0) -> l0
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = iconst.i64 32
  v4 = load.i64 v0 align 2
  v5 = load.i64 v1 align 2
  v6 = trunc.i32 v4
  v7 = trunc.i32 v5
  v8 = add.i32 v6, v7
  v9 = lshr.i64 v4, v3
  v10 = trunc.i32 v9
  v11 = lshr.i64 v5, v3
  v12 = trunc.i32 v11
  v13 = sub.i32 v10, v12
  v14 = zext.i64 v8
  v15 = zext.i64 v13
  v16 = shl.i64 v15, v3
  v17 = or.i64 v14, v16
  store v17, v2 align 2
  ret
fn @opt
  layout l0 size 8 align 2 [0 i8, 4 i32]
  sig (i32) -> l0
b0(v0: i32, v1: ptr):
  v2 = iconst.i32 5
  v3 = iconst.i64 0
  v4 = iconst.i64 32
  v5 = iconst.i64 1
  v6 = icmp.ugt v0, v2
  br v6, b2, b1
b1:
  store v3, v1 align 0
  ret
b2:
  v7 = zext.i64 v0
  v8 = shl.i64 v7, v4
  v9 = or.i64 v8, v5
  store v9, v1 align 0
  ret
fn @fi
  layout l0 size 8 align 2 [0 f32, 4 i32]
  sig (l0) -> l0
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 32
  v3 = load.i64 v0 align 2
  v4 = trunc.i32 v3
  v5 = bitcast.f32 v4
  v6 = fadd.f32 v5, v5
  v7 = lshr.i64 v3, v2
  v8 = trunc.i32 v7
  v9 = add.i32 v8, v8
  v10 = bitcast.i32 v6
  v11 = zext.i64 v10
  v12 = zext.i64 v9
  v13 = shl.i64 v12, v2
  v14 = or.i64 v11, v13
  store v14, v1 align 2
  ret
fn @tri
  layout l0 size 12 align 2 [0 i32, 4 i32, 8 i32]
  sig (i32) -> l0
b0(v0: i32, v1: ptr):
  v2 = iconst.i32 1
  v3 = iconst.i32 2
  v4 = iconst.i64 32
  v5 = add.i32 v0, v2
  v6 = add.i32 v0, v3
  v7 = zext.i64 v0
  v8 = zext.i64 v5
  v9 = shl.i64 v8, v4
  v10 = or.i64 v7, v9
  store v10, v1 align 2
  store v6, v1+8 align 2
  ret
)";
    let drv = M"(#include <stdint.h>
typedef struct { int32_t x, y; } P;
typedef struct { uint8_t some; uint32_t v; } O;
typedef struct { float f; int32_t i; } FI;
typedef struct { int32_t a, b, c; } T;
P padd(P, P);
O opt(uint32_t);
FI fi(FI);
T tri(int32_t);
int main(void) {
  P p = padd((P){7, -3}, (P){5, 9});
  O s = opt(9), n = opt(2);
  FI f = fi((FI){1.5f, -4});
  T t = tri(-1);
  if (p.x != 12 || p.y != -12) return 1;
  if (s.some != 1 || s.v != 9 || n.some != 0 || n.v != 0) return 2;
  if (f.f != 3.0f || f.i != -8) return 3;
  if (t.a != -1 || t.b != 0 || t.c != 1) return 4;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Aggregates by value both ways: one of two scalars, and one of a single double.
@test
fn aggregates_cross_the_c_abi() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @swap fn global
sym @half fn global
sym @cswap fn global ext
sym @via_c fn global
fn @swap
  layout l0 size 16 align 3 [0 i64, 8 f64]
  sig (l0) -> l0
b0(v0: ptr, v1: ptr):
  v2 = load.i64 v0 align 3
  v3 = load.f64 v0+8 align 3
  v4 = fptosi.i64 v3
  v5 = sitofp.f64 v2
  store v4, v1 align 3
  store v5, v1+8 align 3
  ret
fn @half
  layout l0 size 8 align 3 [0 f64]
  sig (l0) -> l0
b0(v0: ptr, v1: ptr):
  v2 = load.f64 v0 align 3
  v3 = fconst.f64 0x3fe0000000000000
  v4 = fmul.f64 v2, v3
  store v4, v1 align 3
  ret
fn @via_c
  layout l0 size 16 align 3 [0 i64, 8 f64]
  sig (i64) -> i64
  slot s0 size 16 align 3
  slot s1 size 16 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = sitofp.f64 v0
  store v0, v1 align 3
  store v3, v1+8 align 3
  call @cswap(v1, v2) : (l0) -> l0
  v4 = load.i64 v2 align 3
  ret v4
)";
    let drv = "#include <stdint.h>\ntypedef struct { int64_t a; double b; } P;\ntypedef struct { double d; } H;\nP swap(P);\nH half(H);\nint64_t via_c(int64_t);\nP cswap(P p) { P r = {(int64_t)p.b + 1, (double)p.a}; return r; }\nint main(void) {\n  P p = {7, 2.5};\n  P q = swap(p);\n  if (q.a != 2 || q.b != 7.0) return 1;\n  H h = {3.0};\n  if (half(h).d != 1.5) return 2;\n  if (via_c(41) != 42) return 3;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Aggregate arguments at addresses in registers load their parts in the call's parallel move. Each
// address arrives in the argument register that the other aggregate's parts take: `pass2`'s first part
// waits until the loads through its register's old value are done, `pass1`'s two loads form a cycle.
@test
fn aggregate_parts_load_through_argument_registers_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @two fn global ext
sym @one fn global ext
sym @pass2 fn global
sym @pass1 fn global
fn @pass2
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (ptr, ptr) -> i64
b0(v0: ptr, v1: ptr):
  v2 = call.i64 @two(v1, v0) : (l0, l0) -> i64
  ret v2
fn @pass1
  layout l0 size 8 align 3 [0 i64]
  sig (ptr, ptr) -> i64
b0(v0: ptr, v1: ptr):
  v2 = call.i64 @one(v1, v0) : (l0, l0) -> i64
  ret v2
)";
    let drv = "#include <stdint.h>\nstruct P { int64_t a, b; };\nstruct Q { int64_t a; };\nint64_t two(struct P x, struct P y) { return x.a + 10 * x.b + 100 * y.a + 1000 * y.b; }\nint64_t one(struct Q x, struct Q y) { return x.a + 10 * y.a; }\nint64_t pass2(struct P *, struct P *);\nint64_t pass1(struct Q *, struct Q *);\nint main(void) {\n  struct P p = {1, 2}, q = {3, 4};\n  if (pass2(&p, &q) != 2143) return 1;\n  struct Q r = {5}, s = {6};\n  if (pass1(&r, &s) != 56) return 2;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A vector wider than the C side's vector registers (16 bytes here) passes as C declares it, a struct of
// its lanes: through memory (System V: on the stack, the result through rdi; arm64 and Microsoft x64:
// by reference, the result through x8 or rcx). A bare `vector_size(32)` type is no such case: gcc and
// clang return one differently without AVX.
@test
fn wide_vectors_cross_the_c_abi() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = "lir ptr 8\nsym @tw fn global\nfn @tw\n  sig (v8f32) -> v8f32\nb0(v0: v8f32):\n  v1 = fadd.v8f32 v0, v0\n  ret v1\n";
    let drv = "typedef struct { _Alignas(32) float l[8]; } v8;\nv8 tw(v8);\nint main(void) {\n  v8 a = {{1, 2, 3, 4, 5, 6, 7, 8}};\n  v8 r = tw(a);\n  for (int i = 0; i < 8; i++) if (r.l[i] != 2 * a.l[i]) return 1;\n  return 0;\n}\n";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// A program of two modules, `main` and `lib`, that pass arrays, results, a widened f32, enums with payloads and
// borrowed dyn values across modules: built with each module alone native, the calls cross between C and native code
// both ways and must agree with C's ABI.
const MIXED_LIB: str<'static> = M"(pub interface Sh { fn area(self: &Self) i32; }
pub struct Row { pub w: i32 }
extend Row as Sh { pub fn area(self: &Self) i32 { return self.w; } }
@noinline
pub fn bump(mut a: [i32; 4]) i32 { a[0] = 9; return a[0] + a[3]; }
@noinline
pub fn quad(k: i32) [i32; 4] { return [k, k + 1, k + 2, k + 3]; }
@noinline
pub fn halves() [f32; 4] { return [0.5, 1.5, 2.5, 3.5]; }
@noinline
pub fn twice(x: f64) f64 { return 2.0 * x; }
@noinline
pub fn areas(v: &Vector<&dyn Sh>) i32 { return v.at(0).area() + v.at(1).area(); }
@noinline
pub fn pick(o: Option<u64>, d: u64) u64 { return o.unwrap_or(d); }
@noinline
pub fn pickf(o: Option<f64>, d: f64) f64 { return o.unwrap_or(d); }
@noinline
pub fn some(x: f64) Option<f64> { return Option::<f64>::Some(x); }
)";

const MIXED_MAIN: str<'static> = M"(import lib;
fn main() i32 {
    let a: [i32; 4] = [1, 2, 3, 4];
    if lib::bump(a) != 13 || a[0] != 1 { return 1; }
    if lib::quad(5)[3] != 8 || lib::halves()[2] != 2.5 { return 2; }
    let g: fn(f64) f64 = lib::twice;
    let x: f32 = 1.25;
    if g(x) != 2.5 { return 3; }
    let r = lib::Row { w: 3 };
    let q = lib::Row { w: 4 };
    let mut v: Vector<&dyn lib::Sh> = Vector::new();
    v.push(&r);
    v.push(&q);
    if lib::areas(&v) != 7 { return 4; }
    if lib::pick(Option::<u64>::Some(7), 5) != 7 || lib::pick(Option::<u64>::None, 5) != 5 { return 5; }
    if lib::pickf(Option::<f64>::None, 1.5) != 1.5 || lib::some(2.5).unwrap_or(0.0) != 2.5 { return 6; }
    return 0;
}
)";

// C values of `@layout` types pass as the scalars their header's typedefs name: a `double` handle in a
// vector register, an `unsigned long long` one and a pointer one in integer registers, from native code. The
// header's pointer constants (a cast to `void *`, and to a typedef of a pointer) are read too.
@test
fn header_scalars_cross_the_c_abi() {
    if !cli::has_cc() {
        return; // the C compiler builds it
    }
    if !nat::supported(tgt::host_os(), tgt::host_isa()) {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "h.h",
        "typedef double dv;\ntypedef unsigned long long hv;\ntypedef struct node *pv;\n#define VBAD ((void *)-2)\n#define HBAD ((pv)(long long)-1)\ndv mk(double x);\ndouble get(dv v);\ndv half(dv v, hv k, dv w);\nhv inc(hv k, dv v);\npv same(pv x);\n",
    );
    p.mkfile(
        "h.c",
        "#include \"h.h\"\ndv mk(double x) { return x; }\ndouble get(dv v) { return v; }\ndv half(dv v, hv k, dv w) { return v / 2 + k + w; }\nhv inc(hv k, dv v) { return k + (hv)v; }\npv same(pv x) { return x; }\n",
    );
    assert(p.c_lib("hs", "h.c"), "the C library builds");
    p.mkfile(
        "main.spc",
        format(
            "@link(\"-L{} -lhs\")\nextern \"C\" \"h.h\" {{\n    @layout(8, 8)\n    type dv;\n    @layout(8, 8)\n    type hv;\n    @layout(sizeof(usize), sizeof(usize))\n    type pv;\n    fn mk(x: f64) dv;\n    fn get(v: dv) f64;\n    fn half(v: dv, k: hv, w: dv) dv;\n    fn inc(k: hv, v: dv) hv;\n    fn same(x: pv) pv;\n    const VBAD: *mut void;\n    const HBAD: *mut void;\n}}\n\nfn main() i32 {{\n    let k = unsafe inc(unsafe Reflect::zeroed::<hv>(), unsafe mk(4.0));\n    let r = unsafe get(unsafe half(unsafe mk(3.0), k, unsafe mk(0.25)));\n    let q = unsafe same(unsafe Reflect::zeroed::<pv>());\n    if r != 5.75 || unsafe *(((&q) as *const pv) as *const usize) != 0 {{\n        return 1;\n    }}\n    if VBAD as usize != usize::MAX - 1 || HBAD as usize != usize::MAX {{\n        return 2;\n    }}\n    return 0;\n}}\n",
            p.dir(),
        ).as_str(),
    );
    assert(cli::superc_in(p.dir(), "build main.spc -o bin").ok(), "the program builds");
    assert_eq(p.run_bin(), 0);
}

// Header structs and unions of `@layout` types pass by value as the C compiler passes them, from native
// code: the header's members give their leaves (`bindgen::c_layout`): a double and an integer, three floats
// (a homogeneous aggregate on arm64), memory past 16 bytes, a union, a nested struct with an array.
@test
fn header_structs_cross_the_c_abi() {
    if !cli::has_cc() {
        return; // the C compiler builds it
    }
    if !nat::supported(tgt::host_os(), tgt::host_isa()) {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "h.h",
        "typedef struct { double a; long long b; } pair;\ntypedef struct { float x, y, z; } v3;\ntypedef struct { int a[6]; } big;\ntypedef union { double d; long long i; } num;\ntypedef struct { pair p; float f[2]; } nest;\npair mkp(double a, long long b);\ndouble sump(pair p);\nv3 mk3(float x, float y, float z);\nfloat dot3(v3 a, v3 b);\nbig mkb(int k);\nint sumb(big g);\nnum mku(long long i);\nlong long getu(num u);\nnest mkn(double a, long long b, float f);\ndouble sumn(nest n);\n",
    );
    p.mkfile(
        "h.c",
        "#include \"h.h\"\npair mkp(double a, long long b) { pair p = { a, b }; return p; }\ndouble sump(pair p) { return p.a + (double)p.b; }\nv3 mk3(float x, float y, float z) { v3 v = { x, y, z }; return v; }\nfloat dot3(v3 a, v3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }\nbig mkb(int k) { big g; for (int i = 0; i < 6; i++) g.a[i] = k + i; return g; }\nint sumb(big g) { int s = 0; for (int i = 0; i < 6; i++) s += g.a[i]; return s; }\nnum mku(long long i) { num u; u.i = i; return u; }\nlong long getu(num u) { return u.i; }\nnest mkn(double a, long long b, float f) { nest n = { { a, b }, { f, 2 * f } }; return n; }\ndouble sumn(nest n) { return n.p.a + (double)n.p.b + n.f[0] + n.f[1]; }\n",
    );
    assert(p.c_lib("hr", "h.c"), "the C library builds");
    p.mkfile(
        "main.spc",
        format(
            "@link(\"-L{} -lhr\")\nextern \"C\" \"h.h\" {{\n    @layout(16, 8)\n    type pair;\n    @layout(12, 4)\n    type v3;\n    @layout(24, 4)\n    type big;\n    @layout(8, 8)\n    type num;\n    @layout(24, 8)\n    type nest;\n    fn mkp(a: f64, b: i64) pair;\n    fn sump(p: pair) f64;\n    fn mk3(x: f32, y: f32, z: f32) v3;\n    fn dot3(a: v3, b: v3) f32;\n    fn mkb(k: i32) big;\n    fn sumb(g: big) i32;\n    fn mku(i: i64) num;\n    fn getu(u: num) i64;\n    fn mkn(a: f64, b: i64, f: f32) nest;\n    fn sumn(n: nest) f64;\n}}\n\nfn main() i32 {{\n    if unsafe sump(unsafe mkp(1.5, 2)) != 3.5 {{\n        return 1;\n    }}\n    if unsafe dot3(unsafe mk3(1.0, 2.0, 3.0), unsafe mk3(4.0, 5.0, 6.0)) != 32.0 {{\n        return 2;\n    }}\n    if unsafe sumb(unsafe mkb(3)) != 33 {{\n        return 3;\n    }}\n    if unsafe getu(unsafe mku(41)) != 41 {{\n        return 4;\n    }}\n    if unsafe sumn(unsafe mkn(1.5, 2, 0.25)) != 4.25 {{\n        return 5;\n    }}\n    return 0;\n}}\n",
            p.dir(),
        ).as_str(),
    );
    assert(cli::superc_in(p.dir(), "build main.spc -o bin").ok(), "the program builds");
    assert_eq(p.run_bin(), 0);
}

// A 128-bit integer that a C function takes, from the slot the LIR copies it into: Microsoft x64 passes
// the slot's address, the slot aligned to 16 bytes for C's `movaps` (`x64gen::Gen::by_address`), so the one
// copy is the LIR's: no `movdqu` copies it again. The C function gets the value on the host and on wasm32.
@test
fn a_c_128_bit_argument_is_one_aligned_copy() {
    let lir = M"(lir ptr 8
sym @pass fn global
sym @take fn global ext
fn @pass
  layout l0 size 16 align 3 [0 i128]
  sig (i64, i64) -> i64
  slot s0 size 16 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  store v0, v2 align 3
  store v1, v2+8 align 3
  v3 = call.i64 @take(v2) : (l0) -> i64
  ret v3
)";
    let mut w = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("windows", false), tgt::axis_index("x86_64", true), 0, &mut w),
        "the Microsoft x64 object",
    );
    let (mut lea16, mut movdqu): (u32, u32) = (0, 0);
    for k in 0..w.len() - 4 {
        // LEA rcx, [rsp + d8] (48 8D 4C 24 d8) of a multiple of 16; MOVDQU (F3, a REX or none, 0F 6F or 7F).
        lea16 += (w[k] == 0x48 && w[k + 1] == 0x8D && w[k + 2] == 0x4C && w[k + 3] == 0x24 && w[k + 4] % 16 == 0) as u32;
        let o = k + 1 + ((w[k + 1] & 0xF0) == 0x40) as usize;
        movdqu += (w[k] == 0xF3 && w[o] == 0x0F && (w[o + 1] == 0x6F || w[o + 1] == 0x7F)) as u32;
    }
    assert_eq(lea16, 1);
    assert_eq(movdqu, 0);
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int64_t pass(int64_t, int64_t);
int64_t take(__int128 x) { return (int64_t)(x >> 32); }
int main(void) {
  return pass(0x123456789ABCDEFll, 0x7766554433221100ll) != 0x3322110001234567ll;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// std's `i128` and `u128` (an aggregate of one i128 leaf: `abi::int128`) pass as C's `__int128`: AAPCS64
// takes an even register pair (Apple's variant the next two) and 16-byte stack alignment, System V the
// 16-byte stack alignment, Microsoft x64 a pointer to a copy and xmm0 for C's result (rax and rdx for
// Super-C's own convention), wasm32 two i64 and the result through a pointer. The functions take and
// give `__int128` with a C driver on the host and on wasm32, and call C with one.
@test
fn c_128_bit_integers_pass_as_the_c_compiler_passes_them() {
    let lir = M"(lir ptr 8
sym @five fn global
sym @nine fn global
sym @call5 fn global
sym @c5 fn global ext
fn @five
  layout l0 size 16 align 3 [0 i128]
  sig (i64, i64, i64, i64, i64, l0) -> l0
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: ptr, v6: ptr):
  v7 = load.i64 v5 align 3
  v8 = load.i64 v5+8 align 3
  v9 = add.i64 v7, v0
  v10 = add.i64 v8, v4
  store v9, v6 align 3
  store v10, v6+8 align 3
  ret
fn @nine
  layout l0 size 16 align 3 [0 i128]
  sig (i64, i64, i64, i64, i64, i64, i64, i64, i32, l0) -> l0
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64, v6: i64, v7: i64, v8: i32, v9: ptr, v10: ptr):
  v11 = load.i64 v9 align 3
  v12 = load.i64 v9+8 align 3
  v13 = sext.i64 v8
  v14 = add.i64 v11, v13
  v15 = add.i64 v12, v7
  store v14, v10 align 3
  store v15, v10+8 align 3
  ret
fn @call5
  layout l0 size 16 align 3 [0 i128]
  sig (l0) -> l0
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 1
  v3 = iconst.i64 2
  v4 = iconst.i64 3
  v5 = iconst.i64 4
  v6 = iconst.i64 5
  call @c5(v2, v3, v4, v5, v6, v0, v1) : (i64, i64, i64, i64, i64, l0) -> l0
  ret
)";
    let mut err = String::new();
    let p = lparse::parse(lir, &mut err).unwrap();
    let five = &p.bodies[p.syms[p.find_symbol("five") as usize].def as usize];
    let nine = &p.bodies[p.syms[p.find_symbol("nine") as usize].def as usize];
    let mut lay = ab::CallLayout::new();
    aa::classify(five, five.sig, 8, false, 16, false, &mut lay);
    assert(lay.locs[5].kind == ab::L_REG && lay.parts[lay.locs[5].p0 as usize].reg == 6, "AAPCS64: x6 and x7");
    aa::classify(five, five.sig, 8, true, 16, false, &mut lay);
    assert(lay.locs[5].kind == ab::L_REG && lay.parts[lay.locs[5].p0 as usize].reg == 5, "Apple: x5 and x6");
    aa::classify(nine, nine.sig, 8, false, 16, false, &mut lay);
    assert(lay.locs[9].kind == ab::L_STACK && lay.locs[9].off == 16, "AAPCS64: at 16, past an 8-byte slot");
    aa::classify(nine, nine.sig, 8, true, 16, false, &mut lay);
    assert(lay.locs[9].kind == ab::L_STACK && lay.locs[9].off == 16, "Apple: at 16, past 4 bytes");
    sv::classify(nine, nine.sig, 8, 16, false, &mut lay);
    assert(lay.locs[9].kind == ab::L_STACK && lay.locs[9].off == 32, "System V: at 32, past three slots");
    w64::classify(five, five.sig, 8, false, false, &mut lay);
    let r = lay.parts[lay.ret.p0 as usize];
    assert(
        lay.locs[5].kind == ab::L_REF_STACK && lay.ret.kind == ab::L_REG && r.v && r.size == 16,
        "Microsoft x64: xmm0",
    );
    w64::classify(five, five.sig, 8, true, true, &mut lay);
    assert(
        lay.ret.kind == ab::L_REG && lay.ret.n == 2 && !lay.parts[lay.ret.p0 as usize].v,
        "Super-C's own: rax and rdx",
    );
    let mut ws = wa::WSig::new();
    wa::classify(five, five.sig, 16, &mut ws);
    assert(ws.params[5].kind == wa::P_I128 && ws.params[5].leaf && ws.sret(), "wasm32: two i64");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
typedef __int128 i128;
typedef long long i64;
i128 five(i64, i64, i64, i64, i64, i128);
i128 nine(i64, i64, i64, i64, i64, i64, i64, i64, int, i128);
i128 call5(i128);
i128 c5(i64 a, i64 b, i64 c, i64 d, i64 e, i128 x) { return x * 3 + a + 10 * b + 100 * c + 1000 * d + 10000 * e; }
static i128 words(uint64_t lo, uint64_t hi) { return (i128)((unsigned __int128)hi << 64 | lo); }
int main(void) {
  i128 x = words(0xFEDCBA9876543210ull, 0x0123456789ABCDEFull);
  if (five(1, 2, 3, 4, 5, x) != words(0xFEDCBA9876543211ull, 0x0123456789ABCDF4ull)) return 1;
  if (nine(1, 2, 3, 4, 5, 6, 7, 8, -9, x) != words(0xFEDCBA9876543207ull, 0x0123456789ABCDF7ull)) return 2;
  if (call5(x) != c5(1, 2, 3, 4, 5, x)) return 3;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Microsoft x64 returns a 128-bit integer in xmm0 under C's convention (`win64`; functions C reaches): a
// call's result loads take its 8-byte halves
// from the register (`movq`, `psrldq`: `Gen::relay_halves`), the stores of a body's own result put them
// there (`movq`, `punpcklqdq`: `ret_moves`), and a result the body returns as the call gave it stays in xmm0
// (`passes_halves`). No 16-byte access moves either through memory but the copy of the argument the callee
// takes by address. The C driver checks the values on every host.
@test
fn microsoft_x64_takes_128_bit_results_from_xmm0() {
    let head = M"(lir ptr 8
sym @ext5 fn global ext
sym @pass5 fn global used
sym @sum5 fn global used
sym @mk fn global used
)";
    let pass = M"(fn @pass5
  layout l0 size 16 align 3 [0 i128]
  sig (l0) -> l0
  slot s0 size 16 align 3
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 3
  v3 = slotaddr s0
  call @ext5(v2, v0, v3) : (i64, l0) -> l0
  v4 = load.i64 v3 align 3
  v5 = load.i64 v3+8 align 3
  store v4, v1 align 0
  store v5, v1+8 align 0
  ret
)";
    let sum = M"(fn @sum5
  layout l0 size 16 align 3 [0 i128]
  sig (l0) -> i64
  slot s0 size 16 align 3
b0(v0: ptr):
  v1 = iconst.i64 3
  v2 = slotaddr s0
  call @ext5(v1, v0, v2) : (i64, l0) -> l0
  v3 = load.i64 v2 align 3
  v4 = load.i64 v2+8 align 3
  v5 = add.i64 v3, v4
  ret v5
)";
    let mk = M"(fn @mk
  layout l0 size 16 align 3 [0 i128]
  sig (i64, i64) -> l0
b0(v0: i64, v1: i64, v2: ptr):
  v3 = add.i64 v0, v1
  store v3, v2 align 0
  store v1, v2+8 align 0
  ret
)";
    let x64 = tgt::axis_index("x86_64", true);
    // Per function: its 16-byte moves (movdqu), byte shifts (psrldq) and unpacks (punpcklqdq).
    let want: [(str, u32, u32, u32); 3] = [(pass, 2, 0, 0), (sum, 2, 1, 0), (mk, 0, 0, 1)];
    for f in 0..3 {
        let (body, moves, shifts, unpacks) = want[f];
        let mut obj = Vector::<u8>::new();
        let text = format("{}{}", head, body);
        assert(object_of(&text, tgt::axis_index("windows", false), x64, 0, &mut obj), "the Microsoft x64 object");
        let (mut m, mut sh, mut un): (u32, u32, u32) = (0, 0, 0);
        for k in 0..obj.len() - 4 {
            let r = ast_pick_rex(obj[k + 1]);
            m += (obj[k] == 0xF3 && obj[k + 1 + r] == 0x0F && (obj[k + 2 + r] == 0x6F || obj[k + 2 + r] == 0x7F)) as u32;
            sh += (obj[k] == 0x66 && obj[k + 1] == 0x0F && obj[k + 2] == 0x73 && (obj[k + 3] & 0xF8) == 0xD8 && obj[k + 4] == 8) as u32;
            un += (obj[k] == 0x66 && obj[k + 1 + r] == 0x0F && obj[k + 2 + r] == 0x6C) as u32;
        }
        assert_eq(m, moves);
        assert_eq(sh, shifts);
        assert_eq(un, unpacks);
    }
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(typedef __int128 i128;
i128 ext5(long long a, i128 x) { return x * 3 + a; }
i128 pass5(i128 x);
long long sum5(i128 x);
i128 mk(long long a, long long b);
int main(void) {
  i128 x = (i128)0x0123456789ABCDEFll << 64 | (i128)(unsigned long long)0xFEDCBA9876543210ull;
  i128 y = x * 3 + 3;
  if (pass5(x) != y) return 1;
  if (sum5(x) != (long long)((unsigned long long)y + (unsigned long long)(y >> 64))) return 2;
  if (mk(5, -7) != ((i128)-7 << 64 | (i128)(unsigned long long)-2ll)) return 3;
  return 0;
}
)";
    let all = format("{}{}{}{}", head, pass, sum, mk);
    assert_eq(run_native(&all, drv), 0);
}

// 1 when byte `b` is a REX prefix (0x40 to 0x4F), else 0: the opcode follows it.
const fn ast_pick_rex(b: u8) usize {
    return ((b & 0xF0) == 0x40) as usize;
}

// std's `i128` and `u128` cross the C ABI as the C compiler's `__int128` passes them, from native code of
// both profiles: after five integers (an even register pair on AAPCS64), on the stack after a 4-byte
// argument (16-byte aligned), as a variadic argument after 4 bytes and alone, and returned; C calls the
// program's `@export` functions back with them.
@test
fn std_128_bit_integers_cross_the_c_abi() {
    if !cli::has_cc() {
        return; // the C compiler builds it
    }
    if !nat::supported(tgt::host_os(), tgt::host_isa()) {
        return;
    }
    let p = abi128_project();
    for prof in ["debug", "release"] {
        let r = cli::superc_in(p.dir(), format("build --profile={} main.spc -o bin", prof).as_str());
        if !r.ok() {
            r.show();
        }
        assert(r.ok(), prof);
        assert_eq(p.run_bin(), 0);
    }
}

// `std_128_bit_integers_cross_the_c_abi` through the emitted C (`--emit-c`), which the C compiler builds:
// `Int<128>` and `UInt<128>` are C's `__int128` in every C signature, function types included
// (`Mangler::param_ctype`, `ret_ctype`), converted from and to the limbs at each call, entry and return
// (`SC_C128_*` of `super_rt.h`).
@test
fn std_128_bit_integers_cross_the_c_abi_through_c() {
    if !cli::has_cc() {
        return; // the C compiler builds it
    }
    let p = abi128_project();
    let r = cli::superc_in(p.dir(), "build --emit-c main.spc --out-dir=build");
    if !r.ok() {
        r.show();
    }
    assert(r.ok(), "the C emits");
    let log = format("{}/.cc", p.dir());
    let rc = cli::cc_tree_link(
        format("{}/build/debug/raw", p.dir()).as_str(),
        format("{}/bin{}", p.dir(), unsafe str::from_cstr(cli::binext())).as_str(),
        "",
        &log,
    );
    if rc != 0 {
        eprintln("{}", cli::read_text(&log).as_str());
    }
    assert_eq(rc, 0);
    assert_eq(p.run_bin(), 0);
}

// The project of the 128-bit C ABI tests: a C library `h` that takes and gives `__int128` (also as
// variadic arguments), calls back two `@export` functions by name and functions through a pointer, gives a
// pointer to one of its own, and takes and gives a struct of two words, and a program that calls it.
fn abi128_project() cli::Proj {
    let p = cli::proj_new();
    p.mkfile(
        "h.c",
        M"(#include <stdarg.h>
typedef __int128 i128;
typedef unsigned __int128 u128;
typedef long long i64;
i128 s5(i64, i64, i64, i64, i64, i128);
u128 s9(i64, i64, i64, i64, i64, i64, i64, i64, int, u128);
i128 c5(i64 a, i64 b, i64 c, i64 d, i64 e, i128 x) { return x * 3 + a + 10 * b + 100 * c + 1000 * d + 10000 * e; }
u128 c9(i64 a, i64 b, i64 c, i64 d, i64 e, i64 f, i64 g, i64 h, int s, u128 x) { return x - (u128)(s + a + h); }
i128 cv(int n, ...) { va_list ap; va_start(ap, n); int k = va_arg(ap, int); i128 x = va_arg(ap, i128); va_end(ap); return x + k + n; }
i128 cw(int n, ...) { va_list ap; va_start(ap, n); i128 x = va_arg(ap, i128); va_end(ap); return x + n; }
int back(i128 x) { return (s5(1, 2, 3, 4, 5, x) == x * 2 + 15) | (s9(1, 2, 3, 4, 5, 6, 7, 8, 9, (u128)x) == (u128)x - 18) << 1; }
typedef u128 (*f9)(i64, i64, i64, i64, i64, i64, i64, i64, int, u128);
u128 via9(f9 f, u128 x) { return f(1, 2, 3, 4, 5, 6, 7, 8, 9, x); }
f9 get_c9(void) { return c9; }
typedef struct { i128 x; } w2;
i64 wa(i64 a, w2 w) { return a + (i64)(unsigned long long)w.x * 3 + (i64)(unsigned long long)((u128)w.x >> 64) * 5; }
i64 wb(i64 a, i64 b, i64 c, i64 d, i64 e, i64 f, i64 g, w2 w) { return a + b + c + d + e + f + g + (i64)(unsigned long long)w.x * 3 + (i64)(unsigned long long)((u128)w.x >> 64) * 5; }
w2 wmk(i64 a) { w2 r = { (i128)((u128)(unsigned long long)a | (u128)(unsigned long long)(a * 2) << 64) }; return r; }
)",
    );
    assert(p.c_lib("h", "h.c"), "the C library builds");
    p.mkfile(
        "main.spc",
        format(
            M"(@link("-L{} -lh")
extern "C" {{
    fn c5(a: i64, b: i64, c: i64, d: i64, e: i64, x: i128) i128;
    fn c9(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64, g: i64, h: i64, s: i32, x: u128) u128;
    fn cv(n: i32, ...) i128;
    fn cw(n: i32, ...) i128;
    fn back(x: i128) i32;
    fn via9(f: fn(i64, i64, i64, i64, i64, i64, i64, i64, i32, u128) u128, x: u128) u128;
    fn get_c9() fn(i64, i64, i64, i64, i64, i64, i64, i64, i32, u128) u128;
    fn wa(a: i64, w: W) i64;
    fn wb(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64, g: i64, w: W) i64;
    fn wmk(a: i64) W;
}}

// A struct of one `i128` passes as C's `struct { __int128 x; }` (16-byte aligned).
struct W {{
    x: i128,
}}

@export("s5")
fn s5(a: i64, b: i64, c: i64, d: i64, e: i64, x: i128) i128 {{
    return x * 2 + (a + b + c + d + e);
}}

@export("s9")
fn s9(a: i64, _b: i64, _c: i64, _d: i64, _e: i64, _f: i64, _g: i64, h: i64, s: i32, x: u128) u128 {{
    return x - (s as u64 + a as u64 + h as u64);
}}

fn n9(a: i64, _b: i64, _c: i64, _d: i64, _e: i64, _f: i64, _g: i64, h: i64, s: i32, x: u128) u128 {{
    return x - (s as u64 + a as u64 + h as u64);
}}

fn main() i32 {{
    let x: i128 = 0x123456789ABCDEFi128 << 64 | 0xFEDCBA9876543210i128;
    let u = x as u128;
    let seven: i32 = 7;
    if unsafe c5(1, 2, 3, 4, 5, x) != x * 3 + 54321 || unsafe c9(1, 2, 3, 4, 5, 6, 7, 8, 9, u) != u - 18 {{
        return 1;
    }}
    if unsafe cv(1, seven, x) != x + 8 || unsafe cw(1, x) != x + 1 {{
        return 2;
    }}
    // Function values: C calls an `@export` function (4) and a function of the program (8) back through a
    // pointer, and the program calls a C function through one (16).
    let f = unsafe get_c9();
    let mut bad = (unsafe via9(s9, u) != u - 18) as i32 * 4 + (unsafe via9(n9, u) != u - 18) as i32 * 8 + (f(1, 2, 3, 4, 5, 6, 7, 8, 9, u) != u - 18) as i32 * 16;
    // A struct of one `i128` after an odd count of words (AAPCS64 even register pair), on the stack
    // (16-byte aligned), and returned (Microsoft x64's memory, not xmm0): 32, 64, 128.
    let w = W {{ x: 7i128 << 64 | 11 }};
    bad += (unsafe wa(1, w) != 1 + 33 + 35) as i32 * 32 + (unsafe wb(1, 2, 3, 4, 5, 6, 7, w) != 28 + 33 + 35) as i32 * 64;
    bad += (unsafe wmk(9).x != (18i128 << 64 | 9)) as i32 * 128;
    if bad != 0 {{
        return bad;
    }}
    return 3 - unsafe back(x);
}}
)",
            p.dir(),
        ).as_str(),
    );
    return p;
}

// A header type whose layout bindgen cannot derive (a `long double` member) cannot be checked against its
// `@layout`: the build fails and names it.
@test
fn a_layout_bindgen_cannot_derive_is_an_error() {
    if !nat::supported(tgt::host_os(), tgt::host_isa()) {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("h.h", "typedef struct { double a; long double b; } pair;\ndouble sum(pair p);\n");
    p.mkfile(
        "main.spc",
        "extern \"C\" \"h.h\" {\n    @layout(16, 8)\n    type pair;\n    fn sum(p: pair) f64;\n}\n\nfn main() i32 {\n    return unsafe sum(unsafe Reflect::zeroed::<pair>()) as i32;\n}\n",
    );
    let r = cli::superc_in(p.dir(), "build main.spc -o bin");
    assert(
        !r.ok() && r.out_has(
            "'pair' must have 16 bytes aligned to 8 in C ('@layout'), but its layout does not follow from \"h.h\"",
        ),
        "the layout is unchecked",
    );
}

// A native object holds the C header constants it reads, so an edit of the header rebuilds it; a rebuild
// that changes only `main` replays the std modules.
@test
fn header_edits_reach_native_objects() {
    if !nat::supported(tgt::host_os(), tgt::host_isa()) {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"main.spc\"\n");
    p.mkfile("val.h", "#define KVAL 40\n");
    p.mkfile(
        "main.spc",
        "extern \"C\" \"val.h\" {\n    const KVAL: i32;\n}\n\nfn main() i32 {\n    return KVAL + 1;\n}\n",
    );
    assert_eq(cli::superc_in(p.dir(), "run").exit, 41);
    p.mkfile("val.h", "#define KVAL 41\n");
    assert_eq(cli::superc_in(p.dir(), "run").exit, 42);
    p.mkfile(
        "main.spc",
        "extern \"C\" \"val.h\" {\n    const KVAL: i32;\n}\n\nfn main() i32 {\n    return KVAL + 2;\n}\n",
    );
    assert_eq(cli::superc_in(p.dir(), "run").exit, 43);
}

// A header's `static` function has no object that defines it: a call of it is an error that names it.
@test
fn a_call_of_a_header_static_function_is_an_error() {
    if !nat::supported(tgt::host_os(), tgt::host_isa()) {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("val.h", "static inline int one(void) { return 1; }\n");
    p.mkfile(
        "main.spc",
        "extern \"C\" \"val.h\" {\n    fn one() i32;\n}\n\nfn main() i32 {\n    return unsafe one();\n}\n",
    );
    let r = cli::superc_in(p.dir(), "build main.spc -o bin");
    assert(
        !r.ok() && r.out_has(
            "calls a function no object defines (a C header's `static` function, or an intrinsic the native backend lacks): `one`",
        ),
        "the call is refused",
    );
}

// The native objects under `dir` (`rel` its path below the tree's root), each as its relative path and
// its bytes, in listing order sorted by path.
fn objects(dir: str, rel: str, names: &mut Vector<String>, bodies: &mut Vector<String>) {
    let mut d = fs::read_dir(dir).unwrap();
    while let Some(Ok(e)) = d.next() {
        let path = format("{}/{}", dir, e.name);
        let r = format("{}/{}", rel, e.name);
        if e.kind == Option::<fs::FileKind>::Some(fs::FileKind::Dir) {
            objects(&path, &r, names, bodies);
        } else if e.name.ends_with(".o") {
            names.push(r);
            bodies.push(cli::read_text(&path));
        }
    }
}

// The objects of the build tree of project `p`, sorted by path.
fn tree_objects(p: &cli::Proj) Vector<String> {
    let mut names = Vector::<String>::new();
    let mut bodies = Vector::<String>::new();
    objects(format("{}/build/debug/raw", p.dir()).as_str(), "", &mut names, &mut bodies);
    let mut key = Vector::<u64>::new();
    for k in 0..names.len() {
        key.push(hash(names.at(k)) << 16 | k as u64);
    }
    key.sort();
    let mut out = Vector::<String>::new();
    for k in 0..key.len() {
        let i = (key[k] & 0xFFFF) as usize;
        out.push(format("{}\n{}", names.at(i).as_str(), bodies.at(i).as_str()));
    }
    return out;
}

// Two builds of a program give identical native objects: a clean build twice, and a build that replays
// the emission cache of the modules an undone edit left as they were.
@test
fn native_objects_are_identical_across_builds() {
    if !nat::supported(tgt::host_os(), tgt::host_isa()) {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"main.spc\"\n");
    p.mkfile("main.spc", MIXED_MAIN);
    p.mkfile("lib.spc", MIXED_LIB);
    assert(cli::superc_in(p.dir(), "build").ok(), "the first build");
    let first = tree_objects(&p);
    assert(first.len() >= 3, "the build writes native objects");
    let _ = fs::remove_all(format("{}/build", p.dir()).as_str());
    assert(cli::superc_in(p.dir(), "build").ok(), "the clean build");
    let clean = tree_objects(&p);
    assert(clean.len() == first.len(), "a clean build writes the same objects");
    for k in 0..first.len() {
        assert(clean.at(k).as_str() == first.at(k).as_str(), "a clean build writes the same bytes");
    }
    p.mkfile("lib.spc", format("{}pub fn extra() i32 {{ return 5; }}\n", MIXED_LIB).as_str());
    assert(cli::superc_in(p.dir(), "build").ok(), "the edited build");
    p.mkfile("lib.spc", MIXED_LIB);
    assert(cli::superc_in(p.dir(), "build").ok(), "the build of the undone edit");
    let again = tree_objects(&p);
    assert(again.len() == first.len(), "the cached build writes the same objects");
    for k in 0..first.len() {
        assert(again.at(k).as_str() == first.at(k).as_str(), "the cached build writes the same bytes");
    }
}

// Inline assembly compiles natively: register, immediate, memory and matching operands, a `+` operand,
// named registers (x86-64), a loop on a local label, `%=`, and a clobbered callee-saved register while
// a loop keeps a value in one.
const INLINE_ASM: str<'static> = M"(@arch(aarch64)
fn work(x: i64, y: i64) i64 {
    let mut a: i64 = 0;
    let mut b: i64 = x;
    let mut m: i64 = 0;
    let mut s: i64 = 0;
    let mut n: i64 = 3;
    let mut acc: i64 = 0;
    let mut w: i32 = 0;
    let mut c: i64 = 0;
    unsafe {
        asm("add %0, %1, %2" : "=r"(a) : "r"(x), "r"(y));
        asm("add %0, %1, %2" : "=r"(c) : "r"(x * 3), "r"(y + 1));
        asm("add %0, %0, #%1" : "+r"(b) : "i"(5));
        asm("ldr %0, %1" : "=r"(m) : "m"(y));
        asm("str %1, %0" : "=m"(s) : "r"(a));
        asm("1:\n add %1, %1, #2\n subs %0, %0, #1\n b.ne 1b" : "+r"(n), "+r"(acc) :  : "cc");
        asm("add %w0, %w0, #1 // %=" : "=r"(w) : "0"(41));
        asm("mov x19, #0\n mov x20, #0" :  :  : "x19", "x20", "d8");
    }
    return a + b + m + s + acc + w as i64 + c;
}

@arch(x86_64)
fn work(x: i64, y: i64) i64 {
    let mut a: i64 = 0;
    let mut b: i64 = x;
    let mut m: i64 = 0;
    let mut s: i64 = 0;
    let mut n: i64 = 3;
    let mut acc: i64 = 0;
    let mut w: i32 = 0;
    let mut hi: i64 = 0;
    let mut c: i64 = 0;
    unsafe {
        asm("leaq (%1,%2), %0" : "=r"(a) : "r"(x), "r"(y));
        asm("leaq (%1,%2), %0" : "=r"(c) : "r"(x * 3), "r"(y + 1));
        asm("addq %1, %0" : "+r"(b) : "i"(5));
        asm("movq %1, %0" : "=r"(m) : "m"(y));
        asm("movq %1, %0" : "=m"(s) : "r"(a));
        asm("1:\n addq $2, %1\n decq %0\n jne 1b" : "+r"(n), "+r"(acc) :  : "cc");
        asm("addl $1, %k0 # %=" : "=r"(w) : "0"(41));
        asm("movq %%rax, %%rdx" : "=d"(hi) : "a"(x));
        asm("xorl %%ebx, %%ebx\n xorl %%r12d, %%r12d" :  :  : "rbx", "r12");
    }
    return a + b + m + s + acc + w as i64 + hi - x + c;
}

@arch(wasm32)
fn work(x: i64, y: i64) i64 {
    return 6 * x + 3 * y + 64;
}

fn main() i32 {
    let mut t: i64 = 0;
    let mut i: i64 = 0;
    // The loop keeps `t` and `i` in callee-saved registers across the clobbers.
    while i < 4 {
        t += work(i, 10);
        i += 1;
    }
    // 6x + 3y + 64 per call: 6 * 6 + 4 * 94.
    return (t - 412) as i32;
}
)";

// An aggregate parameter whose one use is an argument the call takes in registers of the same parts goes
// on in the registers it arrived in: `down` and `step` pass it on to each other in sibling calls (through
// a pointer too), their argument registers swapped, ten million deep in a constant stack (C enters through
// `run`: Microsoft x64 passes C's 16-byte aggregate by reference, Super-C's own convention in registers;
// a call through a pointer takes C's convention there, its aggregate a copy in the caller's frame, so the
// Windows driver goes a thousand deep); `shifty` holds
// its registers over a shift and a division (rcx and rdx on System V), `fswap` its float registers. An
// 8-byte aggregate passed on by its address (`by_addr`) keeps its memory, which the frame holds: no
// sibling call (`peek` writes its own stack before it reads it).
@test
fn aggregate_parameters_pass_on_in_their_registers() {
    let lir = M"(lir ptr 8
sym @fin fn global
sym @step fn global
sym @down fn global
sym @run fn global
sym @eat fn global ext
sym @shifty fn global
sym @fsum fn global ext
sym @fswap fn global
sym @peek fn global ext
sym @by_addr fn global
fn @by_addr
  layout l0 size 8 align 3 [0 i64]
  sig (l0) -> i64
b0(v0: ptr):
  v1 = call.i64 @peek(v0) : (ptr) -> i64
  ret v1
fn @fin
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (i64, l0) -> i64
b0(v0: i64, v1: ptr):
  v2 = load.i64 v1 align 3
  v3 = load.i64 v1+8 align 3
  v4 = sub.i64 v2, v3
  v5 = add.i64 v4, v0
  ret v5
fn @step
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (i64, l0) -> i64
b0(v0: i64, v1: ptr):
  v2 = call.i64 @down(v1, v0) : (l0, i64) -> i64
  ret v2
fn @down
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (l0, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.eq v1, v2
  v4 = symaddr @fin
  v5 = symaddr @step
  v6 = select.ptr v3, v4, v5
  v7 = iconst.i64 1
  v8 = sub.i64 v1, v7
  v9 = call.ind.i64 v6(v8, v0) : (i64, l0) -> i64
  ret v9
fn @run
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (l0, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = call.i64 @down(v0, v1) : (l0, i64) -> i64
  ret v2
fn @shifty
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (i64, i64, l0) -> i64
b0(v0: i64, v1: i64, v2: ptr):
  v3 = shl.i64 v0, v1
  v4 = sdiv.i64 v0, v1
  v5 = add.i64 v3, v4
  v6 = call.i64 @eat(v2, v5) : (l0, i64) -> i64
  ret v6
fn @fswap
  layout l0 size 16 align 3 [0 f64, 8 f64]
  sig (f64, l0) -> f64
b0(v0: f64, v1: ptr):
  v2 = call.f64 @fsum(v1, v0) : (l0, f64) -> f64
  ret v2
)";
    let mut obj = Vector::<u8>::new();
    let x64 = tgt::axis_index("x86_64", true);
    assert(object_of(lir, tgt::axis_index("linux", false), x64, TAIL, &mut obj), "the System V object");
    assert(object_of(lir, tgt::axis_index("windows", false), x64, TAIL, &mut obj), "the Microsoft x64 object");
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
struct P { int64_t a, b; };
struct F { double x, y; };
int64_t run(struct P, int64_t);
int64_t shifty(int64_t, int64_t, struct P);
double fswap(double, struct F);
struct Q { int64_t a; };
int64_t by_addr(struct Q);
int64_t peek(const struct Q *q) {
  volatile int64_t pad[64];
  for (int i = 0; i < 64; i++) pad[i] = -1;
  return q->a + 1 + pad[0] + 1;
}
int64_t eat(struct P p, int64_t v) { return p.a * 3 + p.b * 5 + v; }
double fsum(struct F f, double x) { return f.x * 2 + f.y * 3 + x; }
#ifdef _WIN32
#define DEPTH 1000
#else
#define DEPTH 10000000
#endif
int main(void) {
  struct P p = {7, 100};
  if (run(p, DEPTH) != -94 || run(p, 0) != -94) return 1;
  if (shifty(13, 3, p) != 629) return 2;
  struct F f = {1.5, 2.25};
  if (fswap(0.5, f) != 10.25) return 3;
  struct Q q = {41};
  if (by_addr(q) != 42) return 4;
  return 0;
}
)";
    assert_eq(run_native_with(lir, drv, TAIL), 0);
}

@test
fn inline_assembly_compiles_natively() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("main.spc", INLINE_ASM);
    // The x86-64 forms compile for both of its targets; skip the host target, which runs below.
    for os in ["linux", "windows"] {
        if ARCH == Arch::X86_64 && (os == "linux" && PLATFORM == Platform::Linux || os == "windows" && PLATFORM == Platform::Windows) {
            continue;
        }
        let r = cli::superc_env_in(
            p.dir(),
            "SC_NATIVE_STATS",
            "1",
            format("build --target={} --arch=x86_64 main.spc -o bin", os).as_str(),
        );
        assert(r.out_has("main native"), "main compiles natively for x86-64");
    }
    if !nat::supported(tgt::host_os(), tgt::host_isa()) {
        return;
    }
    let hr = cli::superc_env_in(p.dir(), "SC_NATIVE_STATS", "1", "build main.spc -o bin");
    assert(hr.ok() && hr.out_has("main native"), "the program builds natively");
    assert_eq(p.run_bin(), 0);
}

// Whether the LIR optimizer runs is part of what a project's emission and a module's object are a
// function of: a build that turns it on compiles again rather than taking the last build's tree and
// objects, and one that turns it off again gives the first build's bytes.
@test
fn a_build_that_switches_the_optimizer_compiles_again() {
    if !nat::supported(tgt::host_os(), tgt::host_isa()) {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"bin\"\nroot = \"main.spc\"\n");
    p.mkfile(
        "main.spc",
        "fn main(args: Vector<str>) i32 {\n    let mut s: usize = 0;\n    for i in 0..args.len() {\n        s += i * 3;\n    }\n    return s as i32;\n}\n",
    );
    let mut bins = Vector::<String>::new();
    for opt in ["0", "1", "0"] {
        let r = cli::superc_env_in(p.dir(), "SC_LIR_OPT", opt, "build");
        if !r.ok() {
            r.show();
        }
        assert(r.ok(), "the program builds");
        assert_eq(p.run_bin(), 0);
        bins.push(
            loader::read_file(format("{}/bin{}", p.dir(), unsafe str::from_cstr(cli::binext())).as_str()).unwrap(),
        );
    }
    assert(bins[0].as_str() != bins[1].as_str(), "the optimized build compiles again");
    assert(bins[0].as_str() == bins[2].as_str(), "the unoptimized build gives its bytes again");
}

// Microsoft x64 passes an aggregate of 40 bytes by reference: the address the LIR passes goes as it is (the
// LIR copies a by-value argument the callee may write). A read-only referent's (`@copyref`) is the caller's,
// so the call is a sibling jump, the whole body (sibling calls on, no frame pointer); a slot of the frame
// (`@local`) keeps the frame and a call. One of 6 bytes (`@smallref`), within the 8 the backend copies
// (`Package.arg_copy`), passes as the address of a copy in the frame: a call.
@test
fn microsoft_x64_passes_an_aggregates_address_as_it_is() {
    let src = M"(lir ptr 8
sym @copyref fn global
sym @smallref fn global
sym @local fn global
sym @take fn global noinline
sym @take6 fn global used noinline
fn @copyref
  layout l0 size 40 align 3 [0 i64, 8 i64, 16 i64, 24 i64, 32 i64]
  sig (ptr) -> i64
  ref p0 40 readonly
b0(v0: ptr):
  v1 = call.i64 @take(v0) : (l0) -> i64
  ret v1
fn @smallref
  layout l0 size 6 align 1 [0 i16, 2 i16, 4 i16]
  sig (ptr) -> i64
  ref p0 6 readonly
b0(v0: ptr):
  v1 = call.i64 @take6(v0) : (l0) -> i64
  ret v1
fn @local
  layout l0 size 40 align 3 [0 i64, 8 i64, 16 i64, 24 i64, 32 i64]
  sig (i64) -> i64
  slot s0 size 40 align 3
b0(v0: i64):
  v1 = slotaddr s0
  store v0, v1 align 3
  store v0, v1+8 align 3
  store v0, v1+16 align 3
  store v0, v1+24 align 3
  store v0, v1+32 align 3
  v2 = call.i64 @take(v1) : (l0) -> i64
  ret v2
fn @take
  layout l0 size 40 align 3 [0 i64, 8 i64, 16 i64, 24 i64, 32 i64]
  sig (l0) -> i64
b0(v0: ptr):
  v1 = load.i64 v0 align 3
  v2 = load.i64 v0+32 align 3
  v3 = add.i64 v1, v2
  ret v3
fn @take6
  layout l0 size 6 align 1 [0 i16, 2 i16, 4 i16]
  sig (l0) -> i64
b0(v0: ptr):
  v1 = load.i16 v0 align 1
  v2 = zext.i64 v1
  ret v2
)";
    let mut win = Vector::<u8>::new();
    assert(
        object_of(src, tgt::axis_index("windows", false), tgt::axis_index("x86_64", true), OMIT_FP | TAIL, &mut win),
        "the Microsoft x64 object",
    );
    let t = coff_section(&win, ".text");
    let (n, at) = ((t >> 32) as u32, t as u32);
    // `@copyref` first: `jmp rel32` (E9) at its start; `@smallref`'s and `@local`'s calls (E8 rel32) after.
    assert(n > 5 && win[at as usize] == 0xE9, "a sibling jump is the whole of copyref");
    let mut calls: u32 = 0;
    for x in at..at + n - 5 {
        calls += (win[x as usize] == 0xE8 && word_at(&win, x + 1, 4) == 0) as u32;
    }
    assert(calls == 2, "smallref and local call");
}

// Shrink-wrapped under Microsoft x64: the warm code, which keeps no frame, has no function table entry
// (an entry's absence is a leaf's rule); the framed code after it has one from the prologue the edge into
// it runs before it, which its unwind information holds, as a whole function's. The rare path leaves
// through its own epilogue: no edge goes back to the warm code.
@test
fn shrink_wrapped_windows_code_has_its_unwind_entries() {
    let src = M"(lir ptr 8
sym @g fn global
sym @f fn global
fn @f
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 100
  v2 = icmp.ugt v0, v1
  br v2, b2, b1
b1:
  v3 = add.i64 v0, v0
  ret v3
b2: unlikely
  v4 = call.i64 @g(v0) : (i64) -> i64
  v5 = add.i64 v4, v0
  ret v5
)";
    let mut obj = Vector::<u8>::new();
    assert(object_of(src, tgt::axis_index("windows", false), tgt::axis_index("x86_64", true), 0, &mut obj), "object");
    let pd = coff_section(&obj, ".pdata");
    let xd = coff_section(&obj, ".xdata");
    assert_eq(pd >> 32, 12);
    let p = pd as u32;
    let x = xd as u32;
    // (start, end, unwind information): the framed code past the warm code, its prologue first.
    assert(word_at(&obj, p, 4) > 0, "an entry past the warm code");
    assert(word_at(&obj, x + word_at(&obj, p + 8, 4) + 1, 1) > 0, "the prologue");
}

// Stack parameters of a body that keeps no frame are read through sp (`a64gen` `sp_args`): a leaf's ten
// integers, a leaf's aggregate past the argument registers; a body that calls, and one whose values
// outlive a call, set up a frame and read them through x29 (`fp_args`).
@test
fn stack_parameters_of_frameless_bodies_run() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @sum10 fn global
sym @agg9 fn global
sym @call10 fn global
sym @keep10 fn global
sym @bump fn global ext
fn @sum10
  sig (i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64, v6: i64, v7: i64, v8: i64, v9: i64):
  v10 = iconst.i64 3
  v11 = mul.i64 v8, v10
  v12 = add.i64 v0, v1
  v13 = add.i64 v12, v7
  v14 = add.i64 v13, v11
  v15 = sub.i64 v14, v9
  ret v15
fn @agg9
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (i64, i64, i64, i64, i64, i64, i64, i64, l0) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64, v6: i64, v7: i64, v8: ptr):
  v9 = load.i64 v8 align 3
  v10 = load.i64 v8+8 align 3
  v11 = sub.i64 v9, v10
  v12 = add.i64 v11, v7
  ret v12
fn @call10
  sig (i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64, v6: i64, v7: i64, v8: i64, v9: i64):
  v10 = call.i64 @bump(v9) : (i64) -> i64
  v11 = add.i64 v10, v8
  ret v11
fn @keep10
  sig (i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64, v6: i64, v7: i64, v8: i64, v9: i64):
  v10 = call.i64 @bump(v0) : (i64) -> i64
  v11 = add.i64 v10, v8
  v12 = sub.i64 v11, v9
  ret v12
)";
    let drv = M"(#include <stdint.h>
struct P { int64_t a, b; };
int64_t sum10(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t);
int64_t agg9(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, struct P);
int64_t call10(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t);
int64_t keep10(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t);
int64_t bump(int64_t x) { volatile int64_t pad[32]; for (int i = 0; i < 32; i++) pad[i] = x; return pad[5] + 1; }
int main(void) {
  if (sum10(1, 2, 3, 4, 5, 6, 7, 8, 1000, 20000) != 1 + 2 + 8 + 3000 - 20000) return 1;
  struct P p = {700, 50};
  if (agg9(1, 2, 3, 4, 5, 6, 7, 8, p) != 658) return 2;
  if (call10(1, 2, 3, 4, 5, 6, 7, 8, 300, 4000) != 4301) return 3;
  if (keep10(1, 2, 3, 4, 5, 6, 7, 8, 300, 4000) != 2 + 300 - 4000) return 4;
  return 0;
}
)";
    assert_eq(run_native_with(lir, drv, OMIT_FP), 0);
    assert_eq(run_native(lir, drv), 0);
}

// A thread-local variable's address in an executable on x86-64 Linux is the thread pointer plus an offset
// the link sets (local-exec: `mov fs:[0]` and a `lea`), with no call of `__tls_get_addr`. On arm64 the
// getter keeps x1..x15, so the values a loop carries in a body that calls nothing else stay in them: no
// callee-saved register is saved.
@test
fn thread_local_addresses_take_no_call_in_an_executable() {
    let lir = M"(lir ptr 8
sym @t tls global
sym @spread fn global
fn @spread
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = symaddr @t
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3, v3, v3, v3, v3, v3)
b1(v5: i64, v6: i64, v7: i64, v8: i64, v9: i64, v10: i64):
  v11 = icmp.ult v5, v1
  br v11, b2, b3
b2:
  v12 = load.i64 v0+0 align 3
  v13 = load.i64 v0+8 align 3
  v14 = load.i64 v0+16 align 3
  v15 = load.i64 v0+24 align 3
  v16 = load.i64 v0+32 align 3
  v17 = add.i64 v6, v12
  v18 = add.i64 v7, v13
  v19 = add.i64 v8, v14
  v20 = add.i64 v9, v15
  v21 = add.i64 v10, v16
  v22 = add.i64 v5, v4
  jmp b1(v22, v17, v18, v19, v20, v21)
b3:
  v23 = load.i64 v2 align 3
  v24 = add.i64 v23, v6
  v25 = add.i64 v24, v7
  v26 = add.i64 v25, v8
  v27 = add.i64 v26, v9
  v28 = add.i64 v27, v10
  store v28, v2 align 3
  ret v28
data @t size 8 align 3
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the x86-64 object",
    );
    // Direct `fs:[t@tpoff]` load (`0x8B`) and store (`0x89`): segment prefix, REX.W, opcode, ModRM of
    // disp32, SIB of none. Rematerialized at each use with no `fs:[0]`/`lea` and no register held across the loop.
    let mut fs0: u32 = 0;
    for i in 0..obj.len() - 4 {
        fs0 += (obj[i] == 0x64 && (obj[i + 1] & 0xFB) == 0x48 && (obj[i + 2] == 0x8B || obj[i + 2] == 0x89) && (obj[i + 3] & 0xC7) == 0x04 && obj[i + 4] == 0x25) as u32;
    }
    assert(
        fs0 == 2 && !unsafe str::from_raw(obj.as_ptr(), obj.len()).contains("__tls_get_addr"),
        "local-exec addresses",
    );
    let oses: [str; 2] = ["macos", "linux"];
    for os in oses {
        assert(
            object_of(lir, tgt::axis_index(os, false), tgt::axis_index("aarch64", true), 0, &mut obj),
            "the arm64 object",
        );
        // No store of a pair from x19..x28 (stp, signed offset or pre-index).
        for i in 0..obj.len() / 4 {
            let w = obj[4 * i] as u32 | obj[4 * i + 1] as u32 << 8 | obj[4 * i + 2] as u32 << 16 | obj[4 * i + 3] as u32 << 24;
            let stp = (w & 0xFFC00000) == 0xA9000000 || (w & 0xFFC00000) == 0xA9800000;
            assert(!(stp && (w & 31) >= 19 && (w & 31) <= 28), os);
        }
    }
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int64_t spread(const int64_t *, int64_t);
int main(void) {
  int64_t a[5] = {1, 2, 3, 4, 5};
  if (spread(a, 2) != 30) return 1;
  if (spread(a, 1) != 45) return 2;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// An aggregate parameter a call takes on in the registers it arrives in keeps its parts when a
// thread-local address before the call runs a getter that writes x0 (arm64) or calls `__tls_get_addr`.
@test
fn aggregates_passed_on_survive_a_thread_local_address() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @t tls global
sym @g fn global
sym @f fn global
fn @f
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0) -> i64
b0(v0: ptr):
  v1 = symaddr @t
  v2 = load.i64 v1 align 3
  v3 = iconst.i64 1
  v4 = add.i64 v2, v3
  store v4, v1 align 3
  v5 = call.i64 @g(v0) : (l0) -> i64
  ret v5
data @t size 8 align 3
)";
    let drv = M"(#include <stdint.h>
struct S { const int64_t *p; int64_t n; };
int64_t f(struct S);
int64_t g(struct S s) { return s.p[0] + s.n; }
int main(void) {
  int64_t a[1] = {40};
  struct S s = {a, 2};
  if (f(s) != 42) return 1;
  if (f(s) != 42) return 2;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}

// Under Microsoft x64 a frame aligned past 16 bytes keeps its bottom in a callee-saved register the body
// leaves alone (the unwind information's frame register): a body with such a slot and more values across
// a call than callee-saved registers still compiles.
@test
fn an_over_aligned_windows_frame_keeps_a_register_for_itself() {
    let lir = M"(lir ptr 8
sym @ext fn global
sym @busy fn global
fn @busy
  sig (i64, i64, i64, i64) -> i64
  slot s0 size 32 align 5
b0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = add.i64 v0, v1
  v5 = add.i64 v1, v2
  v6 = add.i64 v2, v3
  v7 = add.i64 v3, v0
  v8 = slotaddr s0
  store v4, v8 align 3
  v9 = call.i64 @ext(v8) : (ptr) -> i64
  v10 = add.i64 v9, v0
  v11 = add.i64 v10, v1
  v12 = add.i64 v11, v2
  v13 = add.i64 v12, v3
  v14 = add.i64 v13, v4
  v15 = add.i64 v14, v5
  v16 = add.i64 v15, v6
  v17 = add.i64 v16, v7
  ret v17
)";
    let mut obj = Vector::<u8>::new();
    assert(
        object_of(lir, tgt::axis_index("windows", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the Microsoft x64 object",
    );
    assert(
        object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj),
        "the System V object",
    );
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let drv = M"(#include <stdint.h>
int64_t busy(int64_t, int64_t, int64_t, int64_t);
int64_t ext(int64_t *p) { return ((uintptr_t)p % 32 != 0) * 1000 + *p; }
int main(void) {
  return busy(1, 2, 3, 4) != (1 + 2) + (1 + 2 + 3 + 4) + ((1 + 2) + (2 + 3) + (3 + 4) + (4 + 1));
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// A call may name one address for two aggregate parameters that travel in registers (`dot(v, v)`): each
// parameter's parts load from it. `@sq` passes a slot of three floats twice, `@sq2` an address it was
// given, `@sq3` a copy and its source; the C callee sums the products. `@sq4`'s slot has as many other
// uses as the call's two arguments count its three stores twice (`place::arg_relays`): the stores still
// write the slot, which the calls after it read through its address.
@test
fn one_address_for_two_register_aggregates_runs() {
    if !cli::has_cc() {
        return; // a C driver links it
    }
    let lir = M"(lir ptr 8
sym @dot fn global ext
sym @sum fn global ext
sym @sq4 fn global
sym @sq fn global
sym @sq2 fn global
sym @sq3 fn global
fn @sq
  layout l0 size 12 align 2 [0 f32, 4 f32, 8 f32]
  sig (f32, f32, f32) -> f32
  slot s0 size 12 align 2
b0(v0: f32, v1: f32, v2: f32):
  v3 = slotaddr s0
  store v0, v3 align 2
  store v1, v3+4 align 2
  store v2, v3+8 align 2
  v4 = call.f32 @dot(v3, v3) : (l0, l0) -> f32
  v5 = call.f32 @dot(v3, v3) : (l0, l0) -> f32
  v6 = fadd.f32 v4, v5
  ret v6
fn @sq2
  layout l0 size 12 align 2 [0 f32, 4 f32, 8 f32]
  sig (ptr) -> f32
b0(v0: ptr):
  v1 = call.f32 @dot(v0, v0) : (l0, l0) -> f32
  ret v1
fn @sq4
  layout l0 size 12 align 2 [0 f32, 4 f32, 8 f32]
  sig (f32, f32, f32) -> f32
  slot s0 size 12 align 2
b0(v0: f32, v1: f32, v2: f32):
  v3 = slotaddr s0
  store v0, v3 align 2
  store v1, v3+4 align 2
  store v2, v3+8 align 2
  v4 = call.f32 @dot(v3, v3) : (l0, l0) -> f32
  v5 = call.f32 @sum(v3) : (ptr) -> f32
  v6 = call.f32 @sum(v3) : (ptr) -> f32
  v7 = call.f32 @sum(v3) : (ptr) -> f32
  v8 = fadd.f32 v4, v5
  v9 = fadd.f32 v8, v6
  v10 = fadd.f32 v9, v7
  ret v10
fn @sq3
  layout l0 size 12 align 2 [0 f32, 4 f32, 8 f32]
  sig (f32, f32, f32) -> f32
  slot s0 size 12 align 2
  slot s1 size 12 align 2
b0(v0: f32, v1: f32, v2: f32):
  v3 = slotaddr s0
  v4 = slotaddr s1
  v5 = iconst.i64 12
  store v0, v3 align 2
  store v1, v3+4 align 2
  store v2, v3+8 align 2
  memcpy.overlap v4, v3, v5
  v6 = call.f32 @dot(v4, v3) : (l0, l0) -> f32
  store v2, v3 align 2
  memcpy.overlap v4, v3, v5
  v7 = call.f32 @dot(v4, v3) : (l0, l0) -> f32
  v8 = fadd.f32 v6, v7
  ret v8
)";
    let drv = M"(struct V { float x, y, z; };
float dot(struct V a, struct V b) { return a.x * b.x + a.y * b.y + a.z * b.z; }
float sq(float, float, float);
float sq2(const struct V *);
float sq4(float, float, float);
float sum(const struct V *p) { return p->x + p->y + p->z; }
float sq3(float, float, float);
int main(void) {
  struct V v = {1.0f, 2.0f, 3.0f};
  if (sq(1.0f, 2.0f, 3.0f) != 28.0f) return 1;
  if (sq2(&v) != 14.0f) return 2;
  if (sq4(1.0f, 2.0f, 3.0f) != 32.0f) return 4;
  if (sq3(1.0f, 2.0f, 3.0f) != 36.0f) return 3;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
}

// Super-C's internal calling convention (`place::sc_wide_ret`) returns 17..32-byte aggregates in up to 4
// registers (AAPCS64: `x0..x3`; SysV x86-64: `rax/rdx/rcx/r8` + `xmm0..xmm3`; Win64: `rax/rdx/rcx/r8`),
// excluding `preserve_most` (`@cold`), with local C-ABI thunks (`w64::thunks`) when address-taken.
@test
fn sc_wide_ret_24_32_regs_and_c_thunks() {
    let lir = M"(lir ptr 8
sym @mk24 fn global
sym @mk32m fn global
sym @mk32f fn global
sym @mk20 fn global
sym @mk24_cold fn global cold
sym @take_ptrs fn global
sym @run_all fn global
fn @mk24
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i64]
  sig (i64) -> l0
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 10
  v3 = add.i64 v0, v2
  v4 = iconst.i64 20
  v5 = add.i64 v0, v4
  v6 = iconst.i64 30
  v7 = add.i64 v0, v6
  store v3, v1+0 align 3
  store v5, v1+8 align 3
  store v7, v1+16 align 3
  ret
fn @mk32m
  layout l0 size 32 align 3 [0 i64, 8 f64, 16 i64, 24 f64]
  sig (i64, f64) -> l0
b0(v0: i64, v1: f64, v2: ptr):
  v3 = iconst.i64 100
  v4 = add.i64 v0, v3
  v5 = fconst.f64 0x3ff8000000000000
  v6 = fadd.f64 v1, v5
  v7 = iconst.i64 200
  v8 = add.i64 v0, v7
  v9 = fconst.f64 0x4004000000000000
  v10 = fadd.f64 v1, v9
  store v4, v2+0 align 3
  store v6, v2+8 align 3
  store v8, v2+16 align 3
  store v10, v2+24 align 3
  ret
fn @mk32f
  layout l0 size 32 align 3 [0 f64, 8 f64, 16 f64, 24 f64]
  sig (f64) -> l0
b0(v0: f64, v1: ptr):
  v2 = fconst.f64 0x3ff0000000000000
  v3 = fadd.f64 v0, v2
  v4 = fconst.f64 0x4000000000000000
  v5 = fadd.f64 v0, v4
  v6 = fconst.f64 0x4008000000000000
  v7 = fadd.f64 v0, v6
  v8 = fconst.f64 0x4010000000000000
  v9 = fadd.f64 v0, v8
  store v3, v1+0 align 3
  store v5, v1+8 align 3
  store v7, v1+16 align 3
  store v9, v1+24 align 3
  ret
fn @mk20
  layout l0 size 20 align 3 [0 i64, 8 i64, 16 i32]
  sig (i64) -> l0
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 7
  v3 = add.i64 v0, v2
  v4 = iconst.i64 11
  v5 = add.i64 v0, v4
  v6 = trunc.i32 v0
  v7 = iconst.i32 3
  v8 = add.i32 v6, v7
  store v3, v1+0 align 3
  store v5, v1+8 align 3
  store v8, v1+16 align 2
  ret
fn @mk24_cold
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i64]
  sig (i64) -> l0
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 100
  v3 = add.i64 v0, v2
  v4 = iconst.i64 200
  v5 = add.i64 v0, v4
  v6 = iconst.i64 300
  v7 = add.i64 v0, v6
  store v3, v1+0 align 3
  store v5, v1+8 align 3
  store v7, v1+16 align 3
  ret
fn @take_ptrs
  sig (ptr, ptr, ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr, v3: ptr, v4: ptr):
  v5 = symaddr @mk24
  v6 = symaddr @mk32m
  v7 = symaddr @mk32f
  v8 = symaddr @mk20
  v9 = symaddr @mk24_cold
  store v5, v0 align 2
  store v6, v1 align 2
  store v7, v2 align 2
  store v8, v3 align 2
  store v9, v4 align 2
  ret
fn @run_all
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i64]
  layout l1 size 32 align 3 [0 i64, 8 f64, 16 i64, 24 f64]
  layout l2 size 32 align 3 [0 f64, 8 f64, 16 f64, 24 f64]
  layout l3 size 20 align 3 [0 i64, 8 i64, 16 i32]
  slot s0 size 24 align 3
  slot s1 size 32 align 3
  slot s2 size 32 align 3
  slot s3 size 20 align 3
  slot s4 size 24 align 3
  slot s5 size 24 align 3
  sig (i64, f64) -> i64
b0(v0: i64, v1: f64):
  v2 = slotaddr s0
  call @mk24(v0, v2) : (i64) -> l0
  v3 = load.i64 v2+0 align 3
  v4 = load.i64 v2+8 align 3
  v5 = load.i64 v2+16 align 3
  v6 = add.i64 v3, v4
  v7 = add.i64 v6, v5
  v8 = slotaddr s1
  call @mk32m(v0, v1, v8) : (i64, f64) -> l1
  v9 = load.i64 v8+0 align 3
  v10 = load.f64 v8+8 align 3
  v11 = load.i64 v8+16 align 3
  v12 = load.f64 v8+24 align 3
  v13 = fptosi.i64 v10
  v14 = fptosi.i64 v12
  v15 = add.i64 v9, v11
  v16 = add.i64 v13, v14
  v17 = add.i64 v15, v16
  v18 = add.i64 v7, v17
  v19 = slotaddr s2
  call @mk32f(v1, v19) : (f64) -> l2
  v20 = load.f64 v19+0 align 3
  v21 = load.f64 v19+8 align 3
  v22 = load.f64 v19+16 align 3
  v23 = load.f64 v19+24 align 3
  v24 = fadd.f64 v20, v21
  v25 = fadd.f64 v22, v23
  v26 = fadd.f64 v24, v25
  v27 = fptosi.i64 v26
  v28 = add.i64 v18, v27
  v29 = slotaddr s3
  call @mk20(v0, v29) : (i64) -> l3
  v30 = load.i64 v29+0 align 3
  v31 = load.i64 v29+8 align 3
  v32 = load.i32 v29+16 align 2
  v33 = sext.i64 v32
  v34 = add.i64 v30, v31
  v35 = add.i64 v34, v33
  v36 = add.i64 v28, v35
  v37 = slotaddr s4
  call @mk24_cold(v0, v37) : (i64) -> l0
  v38 = load.i64 v37+0 align 3
  v39 = load.i64 v37+8 align 3
  v40 = load.i64 v37+16 align 3
  v41 = add.i64 v38, v39
  v42 = add.i64 v41, v40
  v43 = add.i64 v36, v42
  v44 = symaddr @mk24
  v45 = slotaddr s5
  call.ind v44(v0, v45) : (i64) -> l0
  v46 = load.i64 v45+0 align 3
  v47 = load.i64 v45+8 align 3
  v48 = load.i64 v45+16 align 3
  v49 = add.i64 v46, v47
  v50 = add.i64 v49, v48
  v51 = add.i64 v43, v50
  ret v51
)";
    let mut err = String::new();
    let p = lparse::parse(lir, &mut err).unwrap();
    let b24 = &p.bodies[p.syms[p.find_symbol("mk24") as usize].def as usize];
    let b32m = &p.bodies[p.syms[p.find_symbol("mk32m") as usize].def as usize];
    let b32f = &p.bodies[p.syms[p.find_symbol("mk32f") as usize].def as usize];
    let b20 = &p.bodies[p.syms[p.find_symbol("mk20") as usize].def as usize];
    let mut lay = ab::CallLayout::new();
    aa::classify(b24, b24.sig, 8, true, 16, true, &mut lay);
    assert(lay.ret.kind == ab::L_REG && lay.ret.n == 3, "aapcs64 sc 24B in 3 GP regs");
    assert(lay.parts[lay.ret.p0 as usize + 2].reg == 2 && !lay.parts[lay.ret.p0 as usize + 2].v, "x2");
    aa::classify(b24, b24.sig, 8, true, 16, false, &mut lay);
    assert(lay.ret.kind == ab::L_SRET, "aapcs64 C ABI 24B is sret");
    aa::classify(b32m, b32m.sig, 8, false, 16, true, &mut lay);
    assert(lay.ret.kind == ab::L_REG && lay.ret.n == 4 && lay.parts[lay.ret.p0 as usize + 3].reg == 3, "x0..x3");
    assert(!aa::sc_ret_differs(b32f, b32f.sig, 8), "4x f64 HFA matches C ABI on arm64");
    aa::classify(b20, b20.sig, 8, false, 16, true, &mut lay);
    assert(
        lay.ret.kind == ab::L_REG && lay.ret.n == 3 && lay.parts[lay.ret.p0 as usize + 2].size == 4,
        "20B last part 4B",
    );
    sv::classify(b24, b24.sig, 8, 16, true, &mut lay);
    assert(lay.ret.kind == ab::L_REG && lay.ret.n == 3, "sysv sc 24B in 3 GP regs");
    assert_eq(lay.parts[lay.ret.p0 as usize].reg, 0u8);
    assert_eq(lay.parts[lay.ret.p0 as usize + 1].reg, 2u8);
    assert_eq(lay.parts[lay.ret.p0 as usize + 2].reg, 1u8);
    sv::classify(b24, b24.sig, 8, 16, false, &mut lay);
    assert(lay.ret.kind == ab::L_SRET, "sysv C ABI 24B is sret");
    sv::classify(b32m, b32m.sig, 8, 16, true, &mut lay);
    assert(lay.ret.kind == ab::L_REG && lay.ret.n == 4, "sysv sc 32B mixed in 4 regs");
    assert(!lay.parts[lay.ret.p0 as usize].v && lay.parts[lay.ret.p0 as usize + 1].v, "rax, xmm0");
    assert(!lay.parts[lay.ret.p0 as usize + 2].v && lay.parts[lay.ret.p0 as usize + 3].v, "rdx, xmm1");
    sv::classify(b32f, b32f.sig, 8, 16, true, &mut lay);
    assert(
        lay.ret.kind == ab::L_REG && lay.ret.n == 4 && lay.parts[lay.ret.p0 as usize + 3].v && lay.parts[lay.ret.p0 as usize + 3].reg == 3,
        "xmm0..xmm3",
    );
    w64::classify(b32m, b32m.sig, 8, true, true, &mut lay);
    assert(
        lay.ret.kind == ab::L_REG && lay.ret.n == 4 && lay.parts[lay.ret.p0 as usize + 3].reg == 8,
        "win64 sc 32B in rax/rdx/rcx/r8",
    );
    w64::classify(b32m, b32m.sig, 8, true, false, &mut lay);
    assert(lay.ret.kind == ab::L_SRET, "win64 preserve_most 32B stays sret");
    let mut pa = lparse::parse(lir, &mut err).unwrap();
    assert(
        nat::prepare(&mut pa, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), &mut err),
        err.as_str(),
    );
    assert(
        pa.find_symbol("mk24.cabi") != NONE && pa.find_symbol("mk32m.cabi") != NONE && pa.find_symbol("mk20.cabi") != NONE,
        "arm64 .cabi thunks",
    );
    assert(pa.find_symbol("mk32f.cabi") == NONE, "arm64 HFA needs no thunk");
    assert(pa.find_symbol("mk24_cold.cabi") == NONE, "preserve_most needs no thunk");
    let mut ps = lparse::parse(lir, &mut err).unwrap();
    assert(
        nat::prepare(&mut ps, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), &mut err),
        err.as_str(),
    );
    assert(ps.find_symbol("mk24.cabi") != NONE && ps.find_symbol("mk32f.cabi") != NONE, "sysv .cabi thunks");
    assert(ps.find_symbol("mk24_cold.cabi") == NONE, "sysv preserve_most needs no thunk");
    let mut pw = lparse::parse(lir, &mut err).unwrap();
    assert(
        nat::prepare(&mut pw, tgt::axis_index("windows", false), tgt::axis_index("x86_64", true), &mut err),
        err.as_str(),
    );
    assert(pw.find_symbol("mk24.msabi") != NONE && pw.find_symbol("mk32f.msabi") != NONE, "win64 .msabi thunks");
    assert(pw.find_symbol("mk24_cold.msabi") == NONE, "win64 preserve_most needs no thunk");
    let mut obj = Vector::<u8>::new();
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), 0, &mut obj), "linux x64");
    assert(object_of(lir, tgt::axis_index("windows", false), tgt::axis_index("x86_64", true), 0, &mut obj), "win x64");
    assert(object_of(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), 0, &mut obj), "linux a64");
    assert(object_of(lir, tgt::axis_index("macos", false), tgt::axis_index("aarch64", true), 0, &mut obj), "macos a64");
    let drv = M"(#include <stdint.h>
typedef struct { int64_t a, b, c; } S24;
typedef struct { int64_t a; double b; int64_t c; double d; } S32m;
typedef struct { double a, b, c, d; } S32f;
typedef struct { int64_t a, b; int32_t c; } S20;
void take_ptrs(void **p0, void **p1, void **p2, void **p3, void **p4);
int64_t run_all(int64_t x, double y);
int main(void) {
  int64_t r = run_all(5, 10.0);
  if (r != 75 + 333 + 50 + 36 + 615 + 75) return 1;
  void *ptrs[5];
  take_ptrs(&ptrs[0], &ptrs[1], &ptrs[2], &ptrs[3], &ptrs[4]);
  S24 a = ((S24 (*)(int64_t))ptrs[0])(7);
  if (a.a != 17 || a.b != 27 || a.c != 37) return 2;
  S32m b = ((S32m (*)(int64_t, double))ptrs[1])(3, 4.0);
  if (b.a != 103 || b.b != 5.5 || b.c != 203 || b.d != 6.5) return 3;
  S32f c = ((S32f (*)(double))ptrs[2])(2.0);
  if (c.a != 3.0 || c.b != 4.0 || c.c != 5.0 || c.d != 6.0) return 4;
  S20 d = ((S20 (*)(int64_t))ptrs[3])(9);
  if (d.a != 16 || d.b != 20 || d.c != 12) return 5;
  S24 e = ((S24 (*)(int64_t))ptrs[4])(4);
  if (e.a != 104 || e.b != 204 || e.c != 304) return 6;
  return 0;
}
)";
    if cli::has_cc() {
        assert_eq(run_native(lir, drv), 0);
        assert_eq(run_wasm(lir, drv), 0);
    }
}

// `lir::lower::Lower::layout_of` and `pack` must keep every distinct leaf of a <= 64-byte aggregate
// without truncating at 16 leaves: a 32-byte struct whose union has > 16 overlapping leaves plus a
// trailing field at offset 28 (like `ast::Node`), a 32-byte `[u8; 32]`, and a 32-byte multi-return pack
// must retain their upper eightbyte leaves so System V `sc_wide` does not drop the fourth eightbyte.
@test
fn wide_aggregate_leaves_keep_upper_eightbytes() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(struct Pair { a: u32, b: u32, c: u32, d: u32 }
struct Bytes16 { b: [u8; 16] }
struct Halves { h: [u16; 8] }
union Payload {
    p: Pair,
    b: Bytes16,
    h: Halves,
    q: [u64; 2],
}
struct WideUnion {
    loc: u32,
    end: u32,
    data: Payload,
    extra: u32,
    tag: u8,
}
struct Byte32 {
    b: [u8; 32],
}
struct SmallUnion {
    a: u32,
    b: u32,
    data: Payload,
}

@noinline
fn wide_leaf_union(sink: &mut u32, n: WideUnion) WideUnion {
    *sink = *sink + n.loc + n.end + n.extra + n.tag as u32;
    let mut out = n;
    out.tag = out.tag + 1;
    return out;
}

@noinline
fn wide_leaf_bytes(x: Byte32) Byte32 {
    let mut out = x;
    out.b[31] = out.b[31] + out.b[0];
    return out;
}

@noinline
fn wide_leaf_pack(u: SmallUnion, tag: u8) (SmallUnion, u8) {
    return (u, tag + 5);
}

fn main() i32 {
    let mut sink: u32 = 0;
    let n = WideUnion {
        loc: 10,
        end: 20,
        data: Payload { p: Pair { a: 1, b: 2, c: 3, d: 4 } },
        extra: 30,
        tag: 77,
    };
    let n2 = wide_leaf_union(&mut sink, n);
    if sink != 137 || n2.tag != 78 || n2.extra != 30 {
        return 1;
    }
    let mut bs = Byte32 { b: [0u8; 32] };
    for i in 0..32usize {
        bs.b[i] = (i + 1) as u8;
    }
    let bs2 = wide_leaf_bytes(bs);
    if bs2.b[0] != 1 || bs2.b[24] != 25 || bs2.b[31] != 33 {
        return 2;
    }
    let su = SmallUnion { a: 3, b: 4, data: Payload { q: [11, 22] } };
    let (su2, t2) = wide_leaf_pack(su, 40);
    if su2.a != 3 || su2.b != 4 || t2 != 45 {
        return 3;
    }
    return 0;
}
)",
    );
    let r = cli::superc_env_in(p.dir(), "SC_LIR_PRINT", "wide_leaf_", "build -O2 main.spc -o bin");
    let ok = r.ok() && r.out_has("28 i8") && r.out_has("31 i8") && r.out_has("24 i8");
    if !ok {
        r.show();
    }
    assert(ok, "wide 32-byte aggregates keep leaves past 16");
    assert_eq(p.run_bin(), 0);

    // Verify SysV `sc_wide` classifies all 4 eightbytes of a 32-leaf `[u8; 32]` layout.
    let mut b = Body::new();
    let mut lv = Vector::<(u32, u8)>::new();
    for k in 0..32u32 {
        lv.push((k, T_I8));
    }
    let l32 = b.layout(32, 0, lv[0..lv.len()]);
    let ps: []u32 = [T_PTR as u32, AGG | l32];
    let sig = b.signature(ps, 2, false, AGG | l32);
    let mut lay = ab::CallLayout::new();
    sv::classify(&b, sig, 8, 16, true, &mut lay);
    assert(!lay.unknown, "32-leaf layout is known");
    assert(lay.ret.kind == ab::L_REG && lay.ret.n == 4, "32-leaf return uses all 4 eightbytes");
    assert(lay.locs[1].kind == ab::L_REG && lay.locs[1].n == 4, "32-leaf arg uses all 4 eightbytes");
    assert_eq(lay.parts[lay.locs[1].p0 as usize + 3].off, 24);
}

// A narrow field loaded from an aggregate return register (`result_load`) or register-passed aggregate
// parameter (`reg_param`) keeps the full 64-bit register without zero-extending above the field width.
// `Live::zero_above` must return false so neither `zext` folding (`Live::fold_views`) nor block-param
// boolean tests (`a64gen` `cbnz` vs `tst #0xff`) observe garbage in the upper bits.
@test
fn narrow_aggregate_return_and_param_clear_upper_bits() {
    if !cli::has_cc() {
        return;
    }
    let lir = M"(lir ptr 8
sym @dirty_pair fn global
sym @ret_branch fn global
sym @ret_zext fn global
sym @param_branch fn global
sym @param_zext fn global
fn @ret_branch
  layout l0 size 16 align 3 [0 i64, 8 i8]
  sig (i32) -> i32
  slot s0 size 16 align 3
b0(v0: i32):
  v1 = slotaddr s0
  v2 = iconst.i8 0
  v3 = iconst.i32 0
  v4 = icmp.ne v0, v3
  br v4, b1, b2(v2)
b1:
  call @dirty_pair(v0, v1) : (i32) -> l0
  v5 = load.i8 v1+8 align 0
  jmp b2(v5)
b2(v6: i8):
  br v6, b3, b4
b3:
  v7 = iconst.i32 1
  ret v7
b4:
  v8 = iconst.i32 0
  ret v8
fn @ret_zext
  layout l0 size 16 align 3 [0 i64, 8 i8]
  sig (i32) -> i64
  slot s0 size 16 align 3
b0(v0: i32):
  v1 = slotaddr s0
  call @dirty_pair(v0, v1) : (i32) -> l0
  v2 = load.i8 v1+8 align 0
  v3 = zext.i64 v2
  ret v3
fn @param_branch
  layout l0 size 16 align 3 [0 i64, 8 i8]
  sig (l0, i32) -> i32
b0(v0: ptr, v1: i32):
  v2 = iconst.i8 0
  v3 = iconst.i32 0
  v4 = icmp.ne v1, v3
  br v4, b1, b2(v2)
b1:
  v5 = load.i8 v0+8 align 0
  jmp b2(v5)
b2(v6: i8):
  br v6, b3, b4
b3:
  v7 = iconst.i32 1
  ret v7
b4:
  v8 = iconst.i32 0
  ret v8
fn @param_zext
  layout l0 size 16 align 3 [0 i64, 8 i8]
  sig (l0) -> i64
b0(v0: ptr):
  v1 = load.i8 v0+8 align 0
  v2 = zext.i64 v1
  ret v2
)";
    let drv = M"(#include <stdint.h>
struct Pair { uint64_t a; uint64_t b; };
struct Pair dirty_pair(int32_t k) {
  struct Pair p;
  p.a = 42;
  p.b = (k == 1) ? 0xdeadbeef00ULL : 0xdeadbeef01ULL;
  return p;
}
int32_t ret_branch(int32_t);
uint64_t ret_zext(int32_t);
int32_t param_branch(struct Pair, int32_t);
uint64_t param_zext(struct Pair);
int main(void) {
  if (ret_branch(1) != 0) return 1;
  if (ret_branch(2) != 1) return 2;
  if (ret_branch(0) != 0) return 3;
  if (ret_zext(1) != 0) return 4;
  if (ret_zext(2) != 1) return 5;
  struct Pair p0 = { 7, 0x1234567800ULL };
  struct Pair p1 = { 7, 0x1234567801ULL };
  if (param_branch(p0, 1) != 0) return 6;
  if (param_branch(p1, 1) != 1) return 7;
  if (param_zext(p0) != 0) return 8;
  if (param_zext(p1) != 1) return 9;
  return 0;
}
)";
    assert_eq(run_native(lir, drv), 0);
    assert_eq(run_wasm(lir, drv), 0);
}
