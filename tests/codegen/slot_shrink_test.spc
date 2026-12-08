// Stack-slot coloring (multi-block offset sharing and escape soundness) and multi-block early-return
// shrink-wrapping tests.
import lir::ir as *;
import lir::parse as lparse;
import lir::verify as verify;
import target::native as nat;
import target::table as tgt;
import tests::cli_harness as cli;
import std::platform::fs;
import std::platform::process;
import stdio;

const fn le_at(o: &Vector<u8>, at: usize, n: usize) u64 {
    let mut v: u64 = 0;
    for k in 0..n {
        v |= o[at + k] as u64 << (8 * k) as u64;
    }
    return v;
}

const fn elf_text(o: &Vector<u8>) (usize, usize) {
    let shoff = le_at(o, 0x28, 8) as usize;
    let shsize = le_at(o, 0x3A, 2) as usize;
    let strs = le_at(o, shoff + le_at(o, 0x3E, 2) as usize * shsize + 0x18, 8) as usize;
    for k in 0..le_at(o, 0x3C, 2) as usize {
        let sh = shoff + k * shsize;
        let name = strs + le_at(o, sh, 4) as usize;
        if o[name] == b'.' && o[name + 1] == b't' && o[name + 2] == b'e' && o[name + 3] == b'x' && o[name + 4] == b't' && o[name + 5] == 0 {
            return (le_at(o, sh + 0x18, 8) as usize, le_at(o, sh + 0x20, 8) as usize);
        }
    }
    return (0, 0);
}

// Parse, verify, and emit an object for LIR `text` targeting `(os, isa)`.
fn compile_lir_obj(text: str, os: i32, isa: i32, tail: bool, obj: &mut Vector<u8>) bool {
    let mut err = String::new();
    let q = lparse::parse(text, &mut err);
    if q.is_none() {
        eprint("parse: {}\n", err.as_str());
        return false;
    }
    let mut p = q.unwrap();
    p.tail = tail;
    p.cpu.vec_bits = tgt::isa(isa).vector_bits;
    p.bitrev = isa == tgt::axis_index("aarch64", true);
    p.arg_copy = if tgt::callconv_of(os, isa).arg_copy != 0 {
        tgt::callconv_of(os, isa).arg_copy
    } else {
        tgt::isa(isa).arg_copy
    };
    let mut v = verify::Verifier::new();
    for i in 0..p.syms.len() {
        let s = p.syms[i];
        if s.def != NONE && s.kind == SK_FUNC && !v.check(&p, p.spell(s.name), &p.bodies[s.def as usize]) {
            eprint("verify: {}\n", v.err.as_str());
            return false;
        }
    }
    if !nat::prepare(&mut p, os, isa, &mut err) {
        eprint("native: {}\n", err.as_str());
        return false;
    }
    let mut fs_ = Vector::<u32>::new();
    let mut ds = Vector::<u32>::new();
    for i in 0..p.syms.len() {
        let s = p.syms[i];
        if s.def != NONE {
            if s.kind == SK_FUNC {
                fs_.push(i as u32);
            } else {
                ds.push(i as u32);
            }
        }
    }
    if !nat::object(&p, os, isa, fs_[0..fs_.len()], ds[0..ds.len()], "", obj, &mut err) {
        eprint("native: {}\n", err.as_str());
        return false;
    }
    return true;
}

// Compile LIR `text` for the host, link with C `driver`, and run.
fn run_lir_native(text: str, driver: str, tail: bool) i32 {
    if !cli::has_cc() || !nat::supported(tgt::host_os(), tgt::host_isa()) {
        return 0;
    }
    let os = tgt::host_os();
    let isa = tgt::host_isa();
    let mut obj = Vector::<u8>::new();
    if !compile_lir_obj(text, os, isa, tail, &mut obj) {
        return -1;
    }
    let dir = format("{}/slot_shrink_{}", cli::tmp_dir().as_str(), process::pid().unwrap_or(1));
    let _ = fs::mkdir_all(&dir);
    let op = format("{}/lir.o", dir.as_str());
    let cp = format("{}/main.c", dir.as_str());
    let bp = format("{}/prog", dir.as_str());
    let f = stdio::fopen(&op, "wb");
    unsafe stdio::fwrite(obj.as_ptr(), 1, obj.len(), f);
    unsafe stdio::fclose(f);
    let g = stdio::fopen(&cp, "wb");
    unsafe stdio::fwrite(driver.ptr(), 1, driver.len(), g);
    unsafe stdio::fclose(g);
    let cc = unsafe str::from_cstr(cli::cc_name());
    let mut cmd = format("{} -o \"{}\" \"{}\" \"{}\" {}", cc, bp.as_str(), cp.as_str(), op.as_str(), tgt::os(os).libm);
    if cli::run_with(cmd.cstr(), null, null, null, "") != 0 {
        let _ = fs::remove_all(&dir);
        return -1;
    }
    let mut run = format("\"{}\"", bp.as_str());
    let rc = cli::run_with(run.cstr(), null, null, null, "");
    let _ = fs::remove_all(&dir);
    return rc;
}

// Maximum `sub sp, sp, #imm` immediate in an ARM64 ELF `.text` section.
const fn max_a64_sub_sp(o: &Vector<u8>) u32 {
    let (off, sz) = elf_text(o);
    let mut mx: u32 = 0;
    for w in 0..sz / 4 {
        let ins = le_at(o, off + w * 4, 4) as u32;
        if (ins & 0xFF8003FF) == 0xD10003FF {
            let imm12 = ins >> 10 & 0xFFF;
            let sh = ins >> 22 & 1;
            let val = imm12 << sh * 12;
            if val > mx {
                mx = val;
            }
        }
    }
    return mx;
}

// Four disjoint multi-block branches each owning a 64-byte slot (s0..s3, each written in one block
// and read in a successor block) must share a single 64-byte region instead of allocating 256 bytes.
@test
fn slot_coloring_disjoint_multiblock_branches_shares_frame() {
    let lir = M"(lir ptr 8
sym @disjoint_slots fn global used
fn @disjoint_slots
  sig (i64, i64) -> i64
  slot s0 size 64 align 4
  slot s1 size 64 align 4
  slot s2 size 64 align 4
  slot s3 size 64 align 4
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.eq v0, v2
  br v3, b1, b3
b1:
  v4 = slotaddr s0
  store v1, v4 align 3
  v5 = iconst.i64 10
  v6 = add.i64 v1, v5
  store v6, v4+56 align 3
  jmp b2
b2:
  v7 = slotaddr s0
  v8 = load.i64 v7 align 3
  v9 = load.i64 v7+56 align 3
  v10 = add.i64 v8, v9
  ret v10
b3:
  v11 = iconst.i64 1
  v12 = icmp.eq v0, v11
  br v12, b4, b6
b4:
  v13 = slotaddr s1
  store v1, v13 align 3
  v14 = iconst.i64 20
  v15 = add.i64 v1, v14
  store v15, v13+56 align 3
  jmp b5
b5:
  v16 = slotaddr s1
  v17 = load.i64 v16 align 3
  v18 = load.i64 v16+56 align 3
  v19 = add.i64 v17, v18
  ret v19
b6:
  v20 = iconst.i64 2
  v21 = icmp.eq v0, v20
  br v21, b7, b9
b7:
  v22 = slotaddr s2
  store v1, v22 align 3
  v23 = iconst.i64 30
  v24 = add.i64 v1, v23
  store v24, v22+56 align 3
  jmp b8
b8:
  v25 = slotaddr s2
  v26 = load.i64 v25 align 3
  v27 = load.i64 v25+56 align 3
  v28 = add.i64 v26, v27
  ret v28
b9:
  v29 = slotaddr s3
  store v1, v29 align 3
  v30 = iconst.i64 40
  v31 = add.i64 v1, v30
  store v31, v29+56 align 3
  jmp b10
b10:
  v32 = slotaddr s3
  v33 = load.i64 v32 align 3
  v34 = load.i64 v32+56 align 3
  v35 = add.i64 v33, v34
  ret v35
)";
    let mut a64 = Vector::<u8>::new();
    assert(
        compile_lir_obj(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), false, &mut a64),
        "arm64",
    );
    let mut x64 = Vector::<u8>::new();
    assert(
        compile_lir_obj(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), false, &mut x64),
        "x86_64",
    );
    let mut win = Vector::<u8>::new();
    assert(
        compile_lir_obj(lir, tgt::axis_index("windows", false), tgt::axis_index("x86_64", true), false, &mut win),
        "win64",
    );
    let frame = max_a64_sub_sp(&a64);
    assert(frame > 0 && frame <= 80, "expected shared 64B frame, not 256B");

    let drv = M"(#include <stdint.h>
int64_t disjoint_slots(int64_t, int64_t);
int main(void) {
  if (disjoint_slots(0, 5) != 20) return 1;
  if (disjoint_slots(1, 5) != 30) return 2;
  if (disjoint_slots(2, 5) != 40) return 3;
  if (disjoint_slots(3, 5) != 50) return 4;
  return 0;
}
)";
    assert_eq(run_lir_native(lir, drv, false), 0);
}

// Sequential multi-block slots inside a loop where each slot is fully overwritten (`memset`) before
// reuse must kill backward liveness and share the 80-byte frame instead of allocating 144 bytes.
@test
fn slot_coloring_sequential_multiblock_kills_shares_frame() {
    let lir = M"(lir ptr 8
sym @seq_loop_slots fn global used
fn @seq_loop_slots
  sig (i64) -> i64
  slot s0 size 64 align 4
  slot s1 size 80 align 4
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 0
  jmp b1(v1, v2)
b1(v3: i64, v4: i64):
  v5 = icmp.slt v3, v0
  br v5, b2, b6
b2:
  v6 = slotaddr s0
  v7 = iconst.i8 0
  v8 = iconst.i64 64
  memset v6, v7, v8
  store v3, v6 align 3
  v9 = iconst.i64 1
  v10 = add.i64 v3, v9
  store v10, v6+56 align 3
  jmp b3
b3:
  v11 = slotaddr s0
  v12 = load.i64 v11 align 3
  v13 = load.i64 v11+56 align 3
  v14 = add.i64 v12, v13
  v15 = add.i64 v4, v14
  jmp b4
b4:
  v16 = slotaddr s1
  v17 = iconst.i8 0
  v18 = iconst.i64 80
  memset v16, v17, v18
  store v15, v16 align 3
  v19 = iconst.i64 2
  v20 = add.i64 v3, v19
  store v20, v16+72 align 3
  jmp b5
b5:
  v21 = slotaddr s1
  v22 = load.i64 v21 align 3
  v23 = load.i64 v21+72 align 3
  v24 = add.i64 v22, v23
  v25 = iconst.i64 1
  v26 = add.i64 v3, v25
  jmp b1(v26, v24)
b6:
  ret v4
)";
    let mut a64 = Vector::<u8>::new();
    assert(
        compile_lir_obj(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), false, &mut a64),
        "arm64",
    );
    let frame = max_a64_sub_sp(&a64);
    assert(frame > 0 && frame <= 96, "expected shared 80B frame, not 144B");

    let drv = M"(#include <stdint.h>
int64_t seq_loop_slots(int64_t);
int main(void) {
  int64_t acc = 0;
  for (int64_t i = 0; i < 7; i++) {
    acc += i + (i + 1);
    acc = acc + (i + 2);
  }
  if (seq_loop_slots(7) != acc) return 1;
  if (seq_loop_slots(0) != 0) return 2;
  return 0;
}
)";
    assert_eq(run_lir_native(lir, drv, false), 0);
}

// Soundness: overlapping live slots, loop-carried slots, and escaping `slotaddr` slots (stored into
// memory or passed to an opaque external callee that saves the pointer) must NEVER alias.
@test
fn slot_coloring_overlapping_and_escaping_slots_never_alias() {
    let lir = M"(lir ptr 8
sym @overlap_and_escape fn global used
sym @save_ptr fn global ext
sym @read_saved fn global ext
fn @overlap_and_escape
  sig (i64, ptr) -> i64
  slot s0 size 64 align 4
  slot s1 size 64 align 4
  slot s2 size 64 align 4
  slot s3 size 64 align 4
b0(v0: i64, v1: ptr):
  v2 = slotaddr s0
  store v0, v2 align 3
  store v0, v2+56 align 3
  store v2, v1 align 3
  v3 = slotaddr s1
  v4 = iconst.i64 100
  v5 = add.i64 v0, v4
  store v5, v3 align 3
  call @save_ptr(v3) : (ptr) -> void
  v6 = slotaddr s2
  v7 = iconst.i64 777
  store v7, v6 align 3
  store v7, v6+56 align 3
  v8 = iconst.i64 0
  v9 = iconst.i64 0
  jmp b1(v8, v9)
b1(v10: i64, v11: i64):
  v12 = iconst.i64 4
  v13 = icmp.slt v10, v12
  br v13, b2, b3
b2:
  v14 = slotaddr s3
  v15 = iconst.i64 999
  v16 = add.i64 v15, v10
  store v16, v14 align 3
  store v16, v14+56 align 3
  v17 = load.i64 v14 align 3
  v18 = slotaddr s2
  v19 = load.i64 v18 align 3
  v20 = add.i64 v11, v17
  v21 = add.i64 v20, v19
  v22 = iconst.i64 1
  v23 = add.i64 v10, v22
  jmp b1(v23, v21)
b3:
  v24 = call.i64 @read_saved() : () -> i64
  v25 = load.ptr v1 align 3
  v26 = load.i64 v25 align 3
  v27 = load.i64 v25+56 align 3
  v28 = add.i64 v11, v24
  v29 = add.i64 v28, v26
  v30 = add.i64 v29, v27
  ret v30
)";
    let mut a64 = Vector::<u8>::new();
    assert(
        compile_lir_obj(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), false, &mut a64),
        "arm64",
    );
    let frame = max_a64_sub_sp(&a64);
    assert(frame >= 256, "all 4 simultaneously live/escaping 64B slots must occupy >= 256B");

    let drv = M"(#include <stdint.h>
static int64_t *g_saved = 0;
__attribute__((noinline)) void save_ptr(int64_t *p) { g_saved = p; }
__attribute__((noinline)) int64_t read_saved(void) { return *g_saved; }
int64_t overlap_and_escape(int64_t, void **);
int main(void) {
  void *out_ptr = 0;
  int64_t got = overlap_and_escape(42, &out_ptr);
  if (got != 7336) return 1;
  return 0;
}
)";
    assert_eq(run_lir_native(lir, drv, false), 0);
}

// Multi-block early-return chain (5 checks -> 5 early returns) followed by a high-pressure warm
// loop (>8 live values, no calls inside the loop) and then 5 slow-path calls: shrink-wrapping must
// expand `after` to absorb the loop so all 5 early-return `ret` instructions precede the CSR prologue.
@test
fn shrink_wrap_multiblock_early_return_chain_with_warm_loop() {
    let lir = M"(lir ptr 8
sym @multi_early_loop fn global used
sym @slow_fn fn global ext
fn @multi_early_loop
  sig (i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = iconst.i64 0
  v5 = icmp.eq v0, v4
  br v5, b1, b2
b1:
  ret v1
b2:
  v6 = icmp.eq v1, v4
  br v6, b3, b4
b3:
  ret v0
b4:
  v7 = iconst.i64 1
  v8 = icmp.eq v0, v7
  br v8, b5, b6
b5:
  v9 = xor.i64 v1, v7
  ret v9
b6:
  v10 = icmp.eq v1, v7
  br v10, b7, b8
b7:
  v11 = xor.i64 v0, v7
  ret v11
b8:
  v12 = icmp.eq v0, v1
  br v12, b9, b10
b9:
  ret v4
b10:
  v13 = add.i64 v0, v2
  v14 = add.i64 v1, v3
  v15 = xor.i64 v0, v3
  v16 = xor.i64 v1, v2
  v17 = sub.i64 v2, v3
  v18 = add.i64 v13, v14
  v19 = iconst.i64 0
  jmp b11(v19, v13, v14, v15, v16, v17, v18)
b11(v20: i64, v21: i64, v22: i64, v23: i64, v24: i64, v25: i64, v26: i64):
  v27 = iconst.i64 6
  v28 = icmp.slt v20, v27
  br v28, b12, b15
b12:
  v29 = add.i64 v21, v0
  v30 = add.i64 v22, v1
  v31 = xor.i64 v23, v29
  v32 = add.i64 v24, v2
  v33 = add.i64 v25, v3
  v34 = add.i64 v26, v31
  v35 = iconst.i64 999999
  v36 = icmp.eq v34, v35
  br v36, b14, b13
b13:
  v37 = add.i64 v20, v7
  jmp b11(v37, v29, v30, v31, v32, v33, v34)
b14:
  ret v34
b15:
  v38 = add.i64 v21, v22
  v39 = add.i64 v23, v24
  v40 = add.i64 v25, v26
  v41 = call.i64 @slow_fn(v38, v0) : (i64, i64) -> i64
  v42 = call.i64 @slow_fn(v41, v39) : (i64, i64) -> i64
  v43 = call.i64 @slow_fn(v42, v40) : (i64, i64) -> i64
  v44 = call.i64 @slow_fn(v43, v1) : (i64, i64) -> i64
  v45 = call.i64 @slow_fn(v44, v2) : (i64, i64) -> i64
  v46 = add.i64 v45, v3
  ret v46
)";
    let mut a64 = Vector::<u8>::new();
    assert(
        compile_lir_obj(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), true, &mut a64),
        "arm64 linux",
    );
    let mut a64_mac = Vector::<u8>::new();
    assert(
        compile_lir_obj(lir, tgt::axis_index("macos", false), tgt::axis_index("aarch64", true), true, &mut a64_mac),
        "arm64 macos",
    );
    let mut x64 = Vector::<u8>::new();
    assert(
        compile_lir_obj(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), true, &mut x64),
        "x86_64",
    );
    let mut win = Vector::<u8>::new();
    assert(
        compile_lir_obj(lir, tgt::axis_index("windows", false), tgt::axis_index("x86_64", true), true, &mut win),
        "win64",
    );

    let (off, sz) = elf_text(&a64);
    let mut first_stp: usize = sz;
    let mut early_rets: u32 = 0;
    for w in 0..sz / 4 {
        let ins = le_at(&a64, off + w * 4, 4) as u32;
        if (ins & 0xFFC003E0) == 0xA98003E0 && first_stp == sz {
            first_stp = w;
        }
        if ins == 0xD65F03C0 && w < first_stp {
            early_rets += 1;
        }
    }
    assert(first_stp > 0 && first_stp < sz, "found deferred CSR-save prologue");
    assert(early_rets >= 5, "all 5 early returns must precede the prologue");

    let drv = M"(#include <stdint.h>
int64_t multi_early_loop(int64_t, int64_t, int64_t, int64_t);
__attribute__((noinline)) int64_t slow_fn(int64_t a, int64_t b) { return a * 3 + b * 5 + 1; }
static int64_t ref_fn(int64_t a, int64_t b, int64_t c, int64_t d) {
  if (a == 0) return b;
  if (b == 0) return a;
  if (a == 1) return b ^ 1;
  if (b == 1) return a ^ 1;
  if (a == b) return 0;
  int64_t v21 = a + c, v22 = b + d, v23 = a ^ d, v24 = b ^ c, v25 = c - d, v26 = v21 + v22;
  for (int64_t i = 0; i < 6; i++) {
    v21 += a; v22 += b; v23 ^= v21; v24 += c; v25 += d; v26 += v23;
    if (v26 == 999999) return v26;
  }
  int64_t r = slow_fn(v21 + v22, a);
  r = slow_fn(r, v23 + v24);
  r = slow_fn(r, v25 + v26);
  r = slow_fn(r, b);
  r = slow_fn(r, c);
  return r + d;
}
int main(void) {
  if (multi_early_loop(0, 17, 3, 4) != 17) return 1;
  if (multi_early_loop(19, 0, 3, 4) != 19) return 2;
  if (multi_early_loop(1, 20, 3, 4) != 21) return 3;
  if (multi_early_loop(22, 1, 3, 4) != 23) return 4;
  if (multi_early_loop(9, 9, 3, 4) != 0) return 5;
  if (multi_early_loop(2, 3, 5, 7) != ref_fn(2, 3, 5, 7)) return 6;
  if (multi_early_loop(11, 13, 17, 19) != ref_fn(11, 13, 17, 19)) return 7;
  return 0;
}
)";
    assert_eq(run_lir_native(lir, drv, true), 0);
}

// A non-calling setup block that initializes a stack slot after an early-return chain and
// unconditionally leads to a call must be pulled into `after` by `shrink_close_after` so early
// returns emit zero `sub sp` and zero `stp` at function entry.
@test
fn shrink_wrap_setup_block_with_slot_closed_into_after() {
    let lir = M"(lir ptr 8
sym @early_then_slot fn global used
sym @use_buf fn global ext
fn @early_then_slot
  sig (i64, i64, i64) -> i64
  slot s0 size 64 align 4
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = icmp.eq v0, v3
  br v4, b1, b2
b1:
  ret v1
b2:
  v5 = icmp.eq v1, v3
  br v5, b3, b4
b3:
  ret v2
b4:
  v6 = icmp.eq v2, v3
  br v6, b5, b6
b5:
  ret v0
b6:
  v7 = slotaddr s0
  store v0, v7 align 3
  store v1, v7+8 align 3
  store v2, v7+16 align 3
  jmp b7
b7:
  v8 = slotaddr s0
  v9 = call.i64 @use_buf(v8) : (ptr) -> i64
  v10 = call.i64 @use_buf(v8) : (ptr) -> i64
  v11 = add.i64 v9, v10
  ret v11
)";
    let mut a64 = Vector::<u8>::new();
    assert(
        compile_lir_obj(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), true, &mut a64),
        "arm64",
    );
    let (off, sz) = elf_text(&a64);
    let mut first_sp_or_stp: usize = sz;
    let mut early_rets: u32 = 0;
    for w in 0..sz / 4 {
        let ins = le_at(&a64, off + w * 4, 4) as u32;
        let is_stp = (ins & 0xFFC003E0) == 0xA98003E0;
        let is_sub_sp = (ins & 0xFF8003FF) == 0xD10003FF;
        if (is_stp || is_sub_sp) && first_sp_or_stp == sz {
            first_sp_or_stp = w;
        }
        if ins == 0xD65F03C0 && w < first_sp_or_stp {
            early_rets += 1;
        }
    }
    assert(first_sp_or_stp > 0 && first_sp_or_stp < sz, "found deferred frame setup");
    assert(early_rets >= 3, "all 3 early returns must precede both sub sp and stp");

    let drv = M"(#include <stdint.h>
int64_t early_then_slot(int64_t, int64_t, int64_t);
__attribute__((noinline)) int64_t use_buf(int64_t *p) { return p[0] + p[1] * 2 + p[2] * 3; }
int main(void) {
  if (early_then_slot(0, 11, 22) != 11) return 1;
  if (early_then_slot(11, 0, 22) != 22) return 2;
  if (early_then_slot(11, 22, 0) != 11) return 3;
  if (early_then_slot(2, 3, 4) != 2 * (2 + 6 + 12)) return 4;
  return 0;
}
)";
    assert_eq(run_lir_native(lir, drv, true), 0);
}

// Mixed alignments (align 16, align 32) across disjoint and overlapping slots must keep
// every slot aligned to its required power-of-two boundary.
@test
fn slot_coloring_respects_alignment_and_disjoint_escape_branches() {
    let lir = M"(lir ptr 8
sym @align_and_esc fn global used
sym @check_align fn global ext
fn @align_and_esc
  sig (i64, i64) -> i64
  slot s0 size 32 align 5
  slot s1 size 16 align 4
  slot s2 size 32 align 5
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.eq v0, v2
  br v3, b1, b2
b1:
  v4 = slotaddr s0
  store v1, v4 align 5
  v5 = iconst.i64 32
  v6 = call.i64 @check_align(v4, v5) : (ptr, i64) -> i64
  v7 = slotaddr s1
  store v6, v7 align 4
  v8 = iconst.i64 16
  v9 = call.i64 @check_align(v7, v8) : (ptr, i64) -> i64
  ret v9
b2:
  v10 = slotaddr s2
  v11 = iconst.i64 100
  v12 = add.i64 v1, v11
  store v12, v10 align 5
  v13 = iconst.i64 32
  v14 = call.i64 @check_align(v10, v13) : (ptr, i64) -> i64
  ret v14
)";
    let mut a64 = Vector::<u8>::new();
    assert(
        compile_lir_obj(lir, tgt::axis_index("linux", false), tgt::axis_index("aarch64", true), false, &mut a64),
        "arm64",
    );
    let mut x64 = Vector::<u8>::new();
    assert(
        compile_lir_obj(lir, tgt::axis_index("linux", false), tgt::axis_index("x86_64", true), false, &mut x64),
        "x86_64",
    );

    let drv = M"(#include <stdint.h>
int64_t align_and_esc(int64_t, int64_t);
__attribute__((noinline)) int64_t check_align(int64_t *p, int64_t al) {
  if (((uintptr_t)p & (uintptr_t)(al - 1)) != 0) return -999;
  return *p + 1;
}
int main(void) {
  if (align_and_esc(0, 10) != 12) return 1;
  if (align_and_esc(1, 10) != 111) return 2;
  return 0;
}
)";
    assert_eq(run_lir_native(lir, drv, false), 0);
}

// End-to-end Super-C test exercising the exact `Blaster::xor2` early-return + inlined Map probe
// loop shape and multi-block struct slot reuse.
struct MiniBlaster {
    gates: Map<u64, u32>,
    n: u32,
}

extend MiniBlaster {
    @noinline
    const fn fresh(self: &mut Self) u32 {
        self.n += 2;
        return self.n;
    }

    @noinline
    const fn clause(self: &mut Self, a: u32, b: u32, c: u32) {
        self.n ^= a + b + c & 0xFF;
    }

    @noinline
    fn xor2(self: &mut Self, a0: u32, b0: u32) u32 {
        if a0 == 0 {
            return b0;
        }
        if b0 == 0 {
            return a0;
        }
        if a0 == 1 {
            return b0 ^ 1;
        }
        if b0 == 1 {
            return a0 ^ 1;
        }
        if a0 == b0 {
            return 0;
        }
        if a0 == (b0 ^ 1) {
            return 1;
        }
        let neg = (a0 ^ b0) & 1;
        let a = a0 & ~1u32;
        let b = b0 & ~1u32;
        let key = 2u64 << 62 | a.min(b) as u64 << 31 | a.max(b) as u64;
        if let Some(v) = self.gates.get(&key) {
            return *v ^ neg;
        }
        let v = self.fresh();
        self.clause(v ^ 1, a, b);
        self.clause(v ^ 1, a ^ 1, b ^ 1);
        self.clause(v, a ^ 1, b);
        self.clause(v, a, b ^ 1);
        self.gates.insert(key, v);
        return v ^ neg;
    }
}

struct BigPackA {
    xs: [i64; 8],
}

struct BigPackB {
    xs: [i64; 10],
}

@noinline
const fn build_pack_a(v: i64) BigPackA {
    return BigPackA { xs: [v, v + 1, v + 2, v + 3, v + 4, v + 5, v + 6, v + 7] };
}

@noinline
const fn build_pack_b(v: i64) BigPackB {
    return BigPackB { xs: [v, v + 1, v + 2, v + 3, v + 4, v + 5, v + 6, v + 7, v + 8, v + 9] };
}

@noinline
const fn fold_pack_a(p: &mut BigPackA, k: i64) i64 {
    p.xs[0] += k;
    return p.xs[0] + p.xs[7];
}

@noinline
const fn fold_pack_b(p: &mut BigPackB, k: i64) i64 {
    p.xs[0] += k;
    return p.xs[0] + p.xs[9];
}

@noinline
const fn run_pack_phases(sel: i64, v: i64) i64 {
    let mut tot: i64 = 0;
    if sel == 0 {
        let mut a0 = build_pack_a(v);
        if v > 3 {
            a0.xs[7] += 10;
        }
        return fold_pack_a(&mut a0, 1);
    }
    for i in 0..4i64 {
        let mut pa = build_pack_a(v + i);
        if i > 1 {
            pa.xs[7] += 5;
        }
        tot += fold_pack_a(&mut pa, i);
        let mut pb = build_pack_b(tot);
        if i > 2 {
            pb.xs[9] += 7;
        }
        tot += fold_pack_b(&mut pb, i + 1);
    }
    return tot;
}

@test
fn shrink_wrap_superc_end_to_end_multiblock_early_return_and_slots() {
    let mut mb = MiniBlaster { gates: Map::<u64, u32>::new(), n: 2 };
    assert_eq(mb.xor2(0, 12), 12);
    assert_eq(mb.xor2(14, 0), 14);
    assert_eq(mb.xor2(1, 12), 13);
    assert_eq(mb.xor2(14, 1), 15);
    assert_eq(mb.xor2(6, 6), 0);
    assert_eq(mb.xor2(6, 7), 1);
    let r1 = mb.xor2(4, 6);
    let r2 = mb.xor2(4, 6);
    assert_eq(r1, r2);
    let r3 = mb.xor2(5, 6);
    assert_eq(r3, r1 ^ 1);
    assert_eq(run_pack_phases(0, 5), 5 + 1 + (12 + 10));
    let mut exp: i64 = 0;
    for i in 0..4i64 {
        let a = 5 + i;
        let a7 = a + 7 + if i > 1 {
            5
        } else {
            0
        };
        exp += a + i + a7;
        let b = exp;
        let b9 = b + 9 + if i > 2 {
            7
        } else {
            0
        };
        exp += b + i + 1 + b9;
    }
    assert_eq(run_pack_phases(1, 5), exp);
}
