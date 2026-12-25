// Regression tests for frontend typechecker, LIR lower/opt/ct, CTFE, i128 alignment, and driver flags.
import lir::ir as *;
import lir::parse as lparse;
import lir::verify as lverify;
import lir::ct as lct;
import lir::config as lcfg;
import lir::inline as il;
import lir::loops as lu;
import lir::opt as lopt;
import lir::run as lrun;
import build_system::manifest as bman;
import ir::cpu_features as cf;
import target::table as tgt;
import std::simd as *;

fn parse_lir(text: str) Package {
    let mut err = String::new();
    let q = lparse::parse(text, &mut err);
    assert(q.is_some(), err.as_str());
    return q.unwrap();
}

fn opt_pkg(p: &mut Package) {
    let none = Vector::<bool>::new();
    let bu = lu::Budgets { version_checks: 0 };
    lrun::optimize(p, &none, lopt::Config { inline: il::SPEED, loops: bu });
}

// #12: Signed narrow pointer indices sign-extend instead of zero-extending.
@noinline
const fn idx_neg_lit(p: *const i32) i32 {
    return unsafe p[-1];
}

@noinline
const fn idx_signed_narrow(p: *const i32, a: i8, b: i16, c: i32) i32 {
    return unsafe {
        p[a] + p[b] + p[c]
    };
}

@test
fn signed_narrow_pointer_indices_sign_extend() {
    let arr: [i32; 4] = [11, 22, 33, 44];
    let p: *const i32 = &arr[2];
    assert_eq(idx_neg_lit(p), 22);
    assert_eq(idx_signed_narrow(p, -1i8, -2i16, -1i32), 22 + 11 + 22);
}

// #26: Negative wide-suffixed integer literals with contextual type are not corrupted.
@test
fn negative_wide_suffixed_literals_with_context() {
    let a: i128 = -1000000000000000i128;
    let b: i128 = -9223372036854775808i128;
    assert_eq(a + 1000000000000000i128, 0i128);
    assert_eq(b + 9223372036854775807i128, -1i128);
}

// #27: alignof(i128) and alignof(u128) match C's 16-byte natural alignment.
struct Wrap128 {
    x: i128,
}

struct PadWrap128 {
    tag: u8,
    w: Wrap128,
}

@test
fn int128_alignment_is_sixteen() {
    assert_eq(alignof(i128), 16usize);
    assert_eq(alignof(u128), 16usize);
    assert_eq(alignof(Wrap128), 16usize);
    assert_eq(sizeof(PadWrap128), 32usize);
    let p = PadWrap128 { tag: 7u8, w: Wrap128 { x: 42i128 } };
    assert_eq(p.tag, 7u8);
    assert_eq(p.w.x, 42i128);
}

// #29: va_arg(ap, T) supports i128, u128, and aggregate structs.
struct Pair64 {
    a: i64,
    b: i64,
}

struct Big24 {
    x: i64,
    y: i64,
    z: i64,
}

@noinline
fn sum_va_128_and_agg(n: i32, ...) i64 {
    let ap: va_list;
    va_start(ap, n);
    let v1 = unsafe va_arg(ap, i128);
    let v2 = unsafe va_arg(ap, u128);
    let p = unsafe va_arg(ap, Pair64);
    let big = unsafe va_arg(ap, Big24);
    va_end(ap);
    return v1 as i64 + v2 as i64 + p.a + p.b + big.x + big.y + big.z;
}

@test
fn va_arg_supports_int128_and_aggregates() {
    let r = sum_va_128_and_agg(4, 10i128, 20u128, Pair64 { a: 30, b: 40 }, Big24 { x: 50, y: 60, z: 70 });
    assert_eq(r, 280i64);
}

// #13: Opt::invariant checks O_VOP pool operands so loop-variant SIMD ops are not hoisted ahead of defs.
const VOP_LOOP: str = M"(lir ptr 8
sym @f fn global
fn @f
  sig (ptr, i64) -> v4f32
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = fconst.f32 0x0
  v4 = splat.v4f32 v3
  jmp b1(v2, v4)
b1(v5: i64, v6: v4f32):
  v7 = ptradd v0, v5 * 16
  v8 = load.v4f32 v7 align 4
  v9 = vop.fma.v4f32 (v8, v8, v6)
  v10 = iconst.i64 1
  v11 = add.i64 v5, v10
  v12 = icmp.ult v11, v1
  br v12, b1(v11, v9), b2(v9)
b2(v13: v4f32):
  ret v13
)";

@test
fn licm_does_not_hoist_loop_variant_vop() {
    let mut p = parse_lir(VOP_LOOP);
    p.vops = 1;
    p.vfloat = true;
    p.vec_max = 16;
    opt_pkg(&mut p);
    let mut v = lverify::Verifier::new();
    let k = p.syms[p.find_symbol("f") as usize].def as usize;
    assert(v.check(&p, "f", &p.bodies[k]), v.err.as_str());
}

// #14: O_ASM clobbers CL_NOALIAS so loads across inline assembly are not forwarded or eliminated.
const ASM_NOALIAS: str = M"(lir ptr 8
sym @f fn global
fn @f
  sig (ptr) -> i64
  ref p0 8 noalias
b0(v0: ptr):
  v1 = iconst.i64 11
  store v1, v0 align 3
  asm "" out[] in["r"] clobber["memory"] (v0)
  v2 = load.i64 v0 align 3
  ret v2
)";

@test
fn asm_clobbers_noalias_for_stlf_and_rle() {
    let mut p = parse_lir(ASM_NOALIAS);
    opt_pkg(&mut p);
    let k = p.syms[p.find_symbol("f") as usize].def as usize;
    let b = &p.bodies[k];
    let mut has_load = false;
    for i in 0..b.insts.len() {
        if b.insts[i].op == O_LOAD {
            has_load = true;
        }
    }
    assert(has_load, "load after O_ASM must not be forwarded past inline asm");
}

// #32: Constant-time check tracks stack-slot memory taint and rejects O_CLZ/O_CTZ on x86_64.
const CT_MEM_AND_BIT: str = M"(lir ptr 8
sym @mem_bypass fn global
sym @clz_sec fn global
sym @ctz_sec fn global
fn @mem_bypass
  sig (i64) -> i64
  ct
  slot s0 size 8 align 3
b0(v0: i64):
  v1 = secret.i64 v0
  v2 = slotaddr s0
  store v1, v2 align 3
  v3 = load.i64 v2 align 3
  v4 = iconst.i64 0
  v5 = icmp.ne v3, v4
  br v5, b1, b2
b1:
  v6 = iconst.i64 1
  ret v6
b2:
  ret v4
fn @clz_sec
  sig (i64) -> i64
  ct
b0(v0: i64):
  v1 = secret.i64 v0
  v2 = clz.i64 v1
  v3 = public.i64 v2
  ret v3
fn @ctz_sec
  sig (i64) -> i64
  ct
b0(v0: i64):
  v1 = secret.i64 v0
  v2 = ctz.i64 v1
  v3 = public.i64 v2
  ret v3
)";

@test
fn ct_tracks_slot_taint_and_rejects_x86_clz_ctz() {
    let mut p = parse_lir(CT_MEM_AND_BIT);
    p.isa = "x86_64";
    let mut c = lct::Check::new();
    let mut found = Vector::<u64>::new();
    c.violations(&p, p.syms[p.find_symbol("mem_bypass") as usize].def, &mut found);
    assert(found.len() == 1 && (found[0] & 0xFF) as u8 == lct::R_BRANCH, "slot round-trip branch rejected");
    found.truncate(0);
    c.violations(&p, p.syms[p.find_symbol("clz_sec") as usize].def, &mut found);
    assert(found.len() == 1 && (found[0] & 0xFF) as u8 == lct::R_BIT, "x86_64 clz on secret rejected");
    found.truncate(0);
    c.violations(&p, p.syms[p.find_symbol("ctz_sec") as usize].def, &mut found);
    assert(found.len() == 1 && (found[0] & 0xFF) as u8 == lct::R_BIT, "x86_64 ctz on secret rejected");
    // On aarch64, clz/ctz are branchless FEAT_DIT instructions and remain allowed.
    p.isa = "aarch64";
    found.truncate(0);
    c.violations(&p, p.syms[p.find_symbol("clz_sec") as usize].def, &mut found);
    assert_eq(found.len(), 0);
    c.violations(&p, p.syms[p.find_symbol("ctz_sec") as usize].def, &mut found);
    assert_eq(found.len(), 0);
}

// #40 (settle_rare): Rejoining unlikely diamond arms must not poison warm entry block b0.
const DIAMOND_RARE: str = M"(lir ptr 8
sym @cold_a fn global cold ext
sym @cold_b fn global cold ext
sym @warm_tail fn global ext
sym @f fn global
fn @f
  sig (i8) -> i64
b0(v0: i8):
  br v0, b1, b2
b1: unlikely
  call @cold_a() : () -> void
  jmp b3
b2: unlikely
  call @cold_b() : () -> void
  jmp b3
b3:
  v1 = call.i64 @warm_tail() : () -> i64
  ret v1
)";

@test
fn settle_rare_does_not_poison_warm_entry_across_rejoining_diamond() {
    let mut p = parse_lir(DIAMOND_RARE);
    opt_pkg(&mut p);
    let k = p.syms[p.find_symbol("f") as usize].def as usize;
    let b = &p.bodies[k];
    assert((b.blocks[0].flags & BLOCK_RARE) == 0, "entry block stays warm");
}

// #40 (CTFE): Simd::minimum/maximum quiets sNaN in CTFE; non-const scalar SIMD int div does not emit UB.
const CT_MIN_SNAN_F32: u32 = Simd::<f32, 4>::splat(f32::from_bits(0x7F80_0001u32)).minimum(
    Simd::<f32, 4>::splat(1.0f32),
).extract::<0>().to_bits();
const CT_MAX_SNAN_F64: u64 = Simd::<f64, 2>::splat(f64::from_bits(0x7FF0_0000_0000_0001u64)).maximum(
    Simd::<f64, 2>::splat(1.0),
).extract::<0>().to_bits();

@noinline
const fn simd_div_non_const_scalar(a: i32, b: i32) i32 {
    let va = Simd::<i32, 4>::from_array([a, 20, 30, 40]);
    let vb = Simd::<i32, 4>::from_array([b, 2, 3, 4]);
    return (va / vb).extract::<0>();
}

@test
fn ctfe_snan_quieted_and_non_const_simd_div_ok() {
    assert((CT_MIN_SNAN_F32 & 0x0040_0000u32) != 0, "f32 minimum quiets sNaN");
    assert((CT_MAX_SNAN_F64 & 0x0008_0000_0000_0000u64) != 0, "f64 maximum quiets sNaN");
    assert_eq(simd_div_non_const_scalar(42, 6), 7);
}

// #40 (Driver flags): -Oz reaches il::SIZE budget and -fsample-profile forces !omit_fp.
@test
fn oz_inline_budget_and_sample_profile_fp_preservation() {
    let oz_cg = bman::cg_effective(bman::OPT_Z, 0, 0);
    assert_eq(lcfg::inline_budget(0, bman::OPT_Z, oz_cg).all, il::SIZE.all);
    let oz_noinl = bman::cg_effective(bman::OPT_Z, 0, bman::CG_INLINE_FUNCTIONS);
    assert_eq(lcfg::inline_budget(0, bman::OPT_Z, oz_noinl).all, il::SHRINK.all);
    let sp_cg = bman::cg_effective(2, bman::CG_SAMPLE_PROFILE | bman::CG_OMIT_FRAME_POINTER, 0);
    assert((sp_cg & bman::CG_OMIT_FRAME_POINTER) == 0, "-fsample-profile forces frame pointers");
    let mut pkg = Package::new(8);
    let os = tgt::axis_index("linux", false);
    let arch = tgt::axis_index("x86_64", true);
    lcfg::configure_target(
        &mut pkg,
        os,
        arch,
        cf::close(tgt::baseline(os, arch)),
        2,
        bman::CG_SAMPLE_PROFILE | bman::CG_OMIT_FRAME_POINTER,
        true,
    );
    assert(!pkg.omit_fp, "configure_target forces omit_fp = false under CG_SAMPLE_PROFILE");
}
