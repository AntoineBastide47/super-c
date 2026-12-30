// LIR SLP packing, strided/interleaved memory groups, gathers/scatters,
// and struct/field vectorization tests.
import tests::codegen::lir_loops_test::helpers as *;
import lir::ir as *;
import lir::verify as verify;
import lir::parse as lparse;
import lir::opt as lopt;
import lir::run as lrun;
import lir::inline as il;
import lir::loops as lu;

// Loads of every 2nd element vectorize: the vectors from the first field on, their even lanes (`vunzip`) and
// odd lanes (`vunzip.odd`), the two fields' loads one pair per copy, and the loop runs the last iteration,
// so no vector reads past the element it reads; the 2 interleaved copies (4 loads, 2 `vunzip` of each
// parity), whose 8 lanes leave too few for one vector at a time (`EPI_LANES`). A sum through
// indices a load gives (a gather) interleaves scalar copies.
@test
fn strided_and_gathered_loads_vectorize() {
    let src = M"(lir ptr 8
sym @mag fn global noinline
sym @gsum fn global noinline
sym @fill fn global noinline
sym @drive fn global
sym @drive2 fn global
fn @mag
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3)
b1(v5: i64):
  v6 = icmp.ult v5, v2
  br v6, b2, b3
b2:
  v7 = ptradd v1, v5 * 8
  v8 = load.i32 v7 align 2
  v9 = load.i32 v7+4 align 2
  v10 = mul.i32 v8, v8
  v11 = mul.i32 v9, v9
  v12 = add.i32 v10, v11
  v13 = ptradd v0, v5 * 4
  store v12, v13 align 2
  v14 = add.i64 v5, v4
  jmp b1(v14)
b3:
  ret
fn @gsum
  sig (ptr, ptr, i64) -> i64
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3, v3)
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v2
  br v7, b2, b3
b2:
  v8 = ptradd v1, v5 * 4
  v9 = load.i32 v8 align 2
  v10 = sext.i64 v9
  v11 = ptradd v0, v10 * 8
  v12 = load.i64 v11 align 3
  v13 = add.i64 v6, v12
  v14 = add.i64 v5, v4
  jmp b1(v14, v13)
b3:
  ret v6
fn @fill
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 63
  v6 = iconst.i32 3
  jmp b1(v3)
b1(v7: i64):
  v8 = icmp.ult v7, v2
  br v8, b2, b3
b2:
  v9 = mul.i64 v7, v7
  v10 = ptradd v0, v7 * 8
  store v9, v10 align 3
  v11 = sub.i64 v5, v7
  v12 = trunc.i32 v11
  v13 = ptradd v1, v7 * 4
  store v12, v13 align 2
  v14 = add.i64 v7, v4
  jmp b1(v14)
b3:
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 512 align 3
  slot s1 size 256 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 64
  call @fill(v1, v2, v3) : (ptr, ptr, i64) -> void
  call @mag(v2, v1, v0) : (ptr, ptr, i64) -> void
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  jmp b1(v4, v4)
b1(v6: i64, v7: i64):
  v8 = icmp.ult v6, v0
  br v8, b2, b3
b2:
  v9 = ptradd v2, v6 * 4
  v10 = load.i32 v9 align 2
  v11 = sext.i64 v10
  v12 = mul.i64 v11, v6
  v13 = add.i64 v7, v12
  v14 = add.i64 v6, v5
  jmp b1(v14, v13)
b3:
  ret v7
fn @drive2
  sig (i64) -> i64
  slot s0 size 512 align 3
  slot s1 size 256 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 64
  call @fill(v1, v2, v3) : (ptr, ptr, i64) -> void
  v4 = call.i64 @gsum(v1, v2, v0) : (ptr, ptr, i64) -> i64
  ret v4
)";
    let (b, a) = optimized(src, VECTOR);
    let m = text_of(&a, "mag");
    assert(
        count(&m, "vunzip.v4i32") == 2 && count(&m, "vunzip.odd.v4i32") == 2 && count(&m, "load.v4i32") == 4 && m.contains(
            "mul.v4i32",
        ),
        m.as_str(),
    );
    let g = text_of(&a, "gsum");
    assert_eq(count(&g, "load.i64"), 3);
    // `mag` reads 64 words as 32 pairs.
    let lens: [u64; 6] = [0, 1, 3, 8, 9, 32];
    for k in 0..6usize {
        let args: []u64 = [unsafe lens[k]];
        same_as(&b, &a, "drive", args);
        same_as(&b, &a, "drive2", args);
    }
    let all: []u64 = [64];
    same_as(&b, &a, "drive2", all);
}

// The stores of a group through one address at every element of its step (`o[2i]` and `o[2i + 1]`)
// interleave their vectors (`vziplo`, `vziphi`); a select of a lane value and the accumulator on their
// comparison is a max reduction; the counter truncated is a lane value (a splat plus each lane's
// iteration); a square root is one per vector. Each count runs as before.
const SHAPES: str = M"(lir ptr 8
sym @il fn global noinline
sym @mx fn global noinline
sym @iota fn global noinline
sym @rt fn global noinline
sym @fill fn global noinline
sym @drive fn global
fn @il
  sig (ptr, ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: ptr, v3: i64):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  jmp b1(v4)
b1(v6: i64):
  v7 = icmp.ult v6, v3
  br v7, b2, b3
b2:
  v8 = ptradd v1, v6 * 4
  v9 = load.i32 v8 align 2
  v10 = ptradd v2, v6 * 4
  v11 = load.i32 v10 align 2
  v12 = ptradd v0, v6 * 8
  store v9, v12 align 2
  store v11, v12+4 align 2
  v13 = add.i64 v6, v5
  jmp b1(v13)
b3:
  ret
fn @mx
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i32 -2147483648
  jmp b1(v2, v4)
b1(v5: i64, v6: i32):
  v7 = icmp.ult v5, v1
  br v7, b2, b3
b2:
  v8 = ptradd v0, v5 * 4
  v9 = load.i32 v8 align 2
  v10 = icmp.sgt v9, v6
  v11 = select.i32 v10, v9, v6
  v12 = add.i64 v5, v3
  jmp b1(v12, v11)
b3:
  ret v6
fn @iota
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i32 3
  jmp b1(v2)
b1(v5: i64):
  v6 = icmp.ult v5, v1
  br v6, b2, b3
b2:
  v7 = trunc.i32 v5
  v8 = mul.i32 v7, v4
  v9 = ptradd v0, v5 * 4
  store v8, v9 align 2
  v10 = add.i64 v5, v3
  jmp b1(v10)
b3:
  ret
fn @rt
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jmp b1(v2)
b1(v4: i64):
  v5 = icmp.ult v4, v1
  br v5, b2, b3
b2:
  v6 = ptradd v0, v4 * 8
  v7 = load.f64 v6 align 3
  v8 = fsqrt.f64 v7
  store v8, v6 align 3
  v9 = add.i64 v4, v3
  jmp b1(v9)
b3:
  ret
fn @fill
  sig (ptr, i64, i32) -> void
b0(v0: ptr, v1: i64, v2: i32):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 -7
  jmp b1(v3)
b1(v6: i64):
  v7 = icmp.ult v6, v1
  br v7, b2, b3
b2:
  v8 = trunc.i32 v6
  v9 = mul.i32 v8, v2
  v10 = xor.i32 v9, v5
  v11 = ptradd v0, v6 * 4
  store v10, v11 align 2
  v12 = add.i64 v6, v4
  jmp b1(v12)
b3:
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 256 align 3
  slot s1 size 256 align 3
  slot s2 size 512 align 3
  slot s3 size 512 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = slotaddr s3
  v5 = iconst.i64 64
  v6 = iconst.i32 13
  v7 = iconst.i32 29
  call @fill(v1, v5, v6) : (ptr, i64, i32) -> void
  call @fill(v2, v5, v7) : (ptr, i64, i32) -> void
  call @il(v3, v1, v2, v0) : (ptr, ptr, ptr, i64) -> void
  v8 = call.i32 @mx(v3, v0) : (ptr, i64) -> i32
  call @iota(v1, v0) : (ptr, i64) -> void
  v9 = iconst.i32 7
  v10 = iconst.i64 128
  call @fill(v4, v10, v9) : (ptr, i64, i32) -> void
  call @rt(v4, v0) : (ptr, i64) -> void
  v11 = load.i64 v4+8 align 3
  v12 = iconst.i64 0
  v13 = iconst.i64 1
  jmp b1(v12, v12)
b1(v14: i64, v15: i64):
  v16 = icmp.ult v14, v10
  br v16, b2, b3
b2:
  v17 = ptradd v3, v14 * 4
  v18 = load.i32 v17 align 2
  v19 = sext.i64 v18
  v20 = mul.i64 v19, v14
  v21 = add.i64 v15, v20
  v22 = ptradd v1, v14 * 1
  v23 = load.i8 v22 align 0
  v24 = sext.i64 v23
  v25 = add.i64 v21, v24
  v26 = add.i64 v14, v13
  jmp b1(v26, v25)
b3:
  v27 = sext.i64 v8
  v28 = add.i64 v15, v27
  v29 = add.i64 v28, v11
  ret v29
)";

@test
fn groups_extremes_counters_and_roots_vectorize() {
    let (b, a) = optimized(SHAPES, VECTOR);
    let l = text_of(&a, "il");
    assert(l.contains("vziplo.v4i32") && l.contains("vziphi.v4i32"), l.as_str());
    let m = text_of(&a, "mx");
    assert(m.contains("vcmp.sgt.v4i32") && m.contains("vsel.v4i32") && m.contains("reduce_max"), m.as_str());
    let i = text_of(&a, "iota");
    assert(i.contains("wconst.v4i32") && i.contains("mul.v4i32"), i.as_str());
    let r = text_of(&a, "rt");
    assert(r.contains("fsqrt.v2f64"), r.as_str());
    let lens: [u64; 6] = [0, 1, 3, 8, 33, 64];
    for k in 0..6usize {
        let args: []u64 = [unsafe lens[k]];
        same_as(&b, &a, "drive", args);
    }
}

// An unchecked gather of constant lanes loads each active lane's element itself (`opt` `gather_lanes`), a
// chunk of 16 bytes at a time: inserted lane by lane where the target inserts lanes in registers, else
// each loaded into lane 0 of zeros (no splat of a loaded lane) and interleaved, 3 interleaves a chunk of 4
// lanes (`gather_zips`, x86-64); an inactive lane keeps the fallback's. A body of 32-byte registers
// (x86-64 with AVX2, whose one instruction gathers every lane) loads each lane too. Each target form gives
// the evaluator's values.
@test
fn unchecked_gathers_of_constant_lanes_load_each_lane() {
    let src = M"(lir ptr 8
sym @g fn global noinline
sym @w data global
sym @ix data global
fn @g
  sig (i64) -> i64
  slot s0 size 16 align 3
  slot s1 size 64 align 4
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = symaddr @w
  v4 = iconst.i64 8
  store v3, v1 align 3
  store v4, v1+8 align 3
  v5 = symaddr @ix
  v6 = load.v4i32 v5 align 2
  v7 = load.v8i32 v5+16 align 2
  v8 = iconst.i8 11
  v9 = iconst.i32 -1
  v10 = splat.v4i32 v9
  v11 = vop.gather_unchecked.v4i32 (v1, v6, v8, v10)
  store v11, v2 align 4
  v12 = iconst.i8 -1
  v13 = splat.v8i32 v9
  v14 = vop.gather_unchecked.v8i32 (v1, v7, v12, v13)
  store v14, v2+16 align 4
  v15 = load.i64 v2 align 3
  v16 = load.i64 v2+8 align 3
  v17 = load.i64 v2+16 align 3
  v18 = load.i64 v2+40 align 3
  v19 = xor.i64 v15, v16
  v20 = add.i64 v19, v17
  v21 = xor.i64 v20, v18
  v22 = add.i64 v21, v0
  ret v22
data @w size 32 align 3 bytes 03000000200701003d0e02005a150300771c040094230500b12a0600ce310700
data @ix size 48 align 3 bytes 030000000000000007000000050000000100000006000000020000000400000007000000070000000000000003000000
)";
    let mut err = String::new();
    let before = lparse::parse(src, &mut err).unwrap();
    for ins in [true, false] {
        let mut after = lparse::parse(src, &mut err).unwrap();
        after.cpu.vector = 16;
        after.vops = VOPS_ALL;
        after.lane_insert = ins;
        let none = Vector::<bool>::new();
        lrun::optimize(&mut after, &none, lopt::Config { inline: il::SPEED, loops: NO_LOOPS });
        let mut v = verify::Verifier::new();
        let gb = after.syms[after.find_symbol("g") as usize].def;
        assert(v.check(&after, "g", &after.bodies[gb as usize]), v.err.as_str());
        let t = text_of(&after, "g");
        assert(
            !t.contains("gather_unchecked") && t.contains(
                if ins {
                    "vinsert"
                } else {
                    "vziplo"
                },
            ),
            t.as_str(),
        );
        if !ins {
            // 11 active lanes in 3 chunks; the one inactive lane is the fallback's constant.
            assert(
                count(&t, "vinsert.0.v4i32") == 11 && count(&t, "vziplo") == 9 && count(&t, "= splat.") <= 1,
                t.as_str(),
            );
        }
        for n in [0u64, 5, 1000] {
            let args: []u64 = [n];
            same_as(&before, &after, "g", args);
        }
    }
    let mut whole = lparse::parse(src, &mut err).unwrap();
    whole.cpu.vector = 32;
    whole.vops = VOPS_ALL;
    whole.lane_insert = false;
    let none = Vector::<bool>::new();
    lrun::optimize(&mut whole, &none, lopt::Config { inline: il::SPEED, loops: NO_LOOPS });
    let t = text_of(&whole, "g");
    assert(!t.contains("gather_unchecked"), t.as_str());
    for n in [0u64, 5, 1000] {
        let args: []u64 = [n];
        same_as(&before, &whole, "g", args);
    }
}

// A gather's bounds check is an early exit whose lanes past it load their index too: from a slice that a
// branch before the loop keeps at least as long as the bound (`counted_slice`, `guard_le`), so the loop
// vectorizes. Each count fails at the guard, at the gather or not at all as before.
@test
fn a_gather_loads_its_index_past_its_check_under_a_guard() {
    let src = M"(lir ptr 8
sym @vag fn global noinline
sym @drive fn global
fn @vag
  sig (ptr, ptr, ptr) -> void
  ref p0 4 inner noalias
  ref p1 4 inner readonly
  ref p2 4 inner readonly
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.ptr v0 align 3
  v4 = load.i64 v0+8 align 3
  v5 = load.ptr v1 align 3
  v6 = load.i64 v1+8 align 3
  v7 = load.ptr v2 align 3
  v8 = load.i64 v2+8 align 3
  v9 = iconst.i64 0
  v10 = iconst.i64 1
  v11 = icmp.ule v4, v8
  br v11, b1, b6
b1:
  jmp b2(v9)
b2(v12: i64):
  v13 = icmp.ult v12, v4
  br v13, b3, b7
b3:
  v14 = ptradd v7, v12 * 4
  v15 = load.i32 v14 align 2
  v16 = zext.i64 v15
  v17 = icmp.uge v16, v6
  br v17, b5, b4
b4:
  v18 = ptradd v5, v16 * 4
  v19 = load.i32 v18 align 2
  v20 = ptradd v3, v12 * 4
  store v19, v20 align 2
  v21 = add.i64 v12, v10
  jmp b2(v21)
b5: cold
  panic "index out of bounds"
b6: cold
  panic "assertion failed"
b7:
  ret
fn @drive
  sig (i64, i64, i64) -> i64
  slot s0 size 512 align 3
  slot s1 size 256 align 3
  slot s2 size 512 align 3
  slot s3 size 16 align 3
  slot s4 size 16 align 3
  slot s5 size 16 align 3
b0(v0: i64, v1: i64, v2: i64):
  v3 = slotaddr s0
  v4 = slotaddr s1
  v5 = slotaddr s2
  v6 = slotaddr s3
  v7 = slotaddr s4
  v8 = slotaddr s5
  v9 = iconst.i64 0
  v10 = iconst.i64 1
  v11 = iconst.i64 128
  v12 = iconst.i64 64
  v13 = iconst.i64 7
  v14 = iconst.i64 63
  jmp b1(v9)
b1(v15: i64):
  v16 = icmp.ult v15, v11
  br v16, b2, b3
b2:
  v17 = mul.i64 v15, v13
  v18 = and.i64 v17, v14
  v19 = trunc.i32 v18
  v20 = ptradd v5, v15 * 4
  store v19, v20 align 2
  v21 = and.i64 v15, v14
  v22 = mul.i64 v21, v21
  v23 = trunc.i32 v22
  v24 = ptradd v4, v21 * 4
  store v23, v24 align 2
  v25 = ptradd v3, v15 * 4
  store v19, v25 align 2
  v26 = add.i64 v15, v10
  jmp b1(v26)
b3:
  store v3, v6 align 3
  store v0, v6+8 align 3
  store v4, v7 align 3
  store v1, v7+8 align 3
  store v5, v8 align 3
  store v2, v8+8 align 3
  call @vag(v6, v7, v8) : (ptr, ptr, ptr) -> void
  jmp b4(v9, v9)
b4(v27: i64, v28: i64):
  v29 = icmp.ult v27, v11
  br v29, b5, b6
b5:
  v30 = ptradd v3, v27 * 4
  v31 = load.i32 v30 align 2
  v32 = sext.i64 v31
  v33 = mul.i64 v28, v11
  v34 = add.i64 v33, v32
  v35 = add.i64 v27, v10
  jmp b4(v35, v34)
b6:
  ret v28
)";
    let (b, a) = optimized_for(src, VECTOR, 16, VOPS_ALL);
    let g = text_of(&a, "vag");
    assert(g.contains("vcmp.uge.v2i64") && g.contains("vextract"), g.as_str());
    let ns: [u64; 6] = [0, 4, 5, 40, 100, 128];
    let slens: [u64; 3] = [30, 50, 64];
    let ilens: [u64; 2] = [90, 128];
    for k in 0..6usize {
        for j in 0..3usize {
            for q in 0..2usize {
                let n = unsafe ns[k];
                let args: []u64 = [n, unsafe slens[j], unsafe ilens[q]];
                let mut fails = n > unsafe ilens[q];
                for i in 0..n {
                    fails = fails || (i * 7 & 63) >= unsafe slens[j];
                }
                if fails {
                    same_outcome(&b, &a, "drive", args, 0, true);
                } else {
                    same_as(&b, &a, "drive", args);
                }
            }
        }
    }
}

// Straight-line packing takes the target's register width: eight 4-byte stores of sums pack into one
// 32-byte vector on a target of 32-byte registers, into two 16-byte vectors on one of 16-byte registers.
@test
fn straight_line_packs_take_the_register_width() {
    let src = M"(lir ptr 8
sym @add8 fn global noinline
sym @drive fn global
fn @add8
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = load.i32 v1 align 2
  v4 = load.i32 v1+4 align 2
  v5 = load.i32 v1+8 align 2
  v6 = load.i32 v1+12 align 2
  v7 = load.i32 v1+16 align 2
  v8 = load.i32 v1+20 align 2
  v9 = load.i32 v1+24 align 2
  v10 = load.i32 v1+28 align 2
  v11 = trunc.i32 v2
  v12 = add.i32 v3, v11
  v13 = add.i32 v4, v11
  v14 = add.i32 v5, v11
  v15 = add.i32 v6, v11
  v16 = add.i32 v7, v11
  v17 = add.i32 v8, v11
  v18 = add.i32 v9, v11
  v19 = add.i32 v10, v11
  store v12, v0 align 2
  store v13, v0+4 align 2
  store v14, v0+8 align 2
  store v15, v0+12 align 2
  store v16, v0+16 align 2
  store v17, v0+20 align 2
  store v18, v0+24 align 2
  store v19, v0+28 align 2
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 32 align 3
  slot s1 size 32 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 8
  jmp b1(v3)
b1(v6: i64):
  v7 = icmp.ult v6, v5
  br v7, b2, b3
b2:
  v8 = mul.i64 v6, v6
  v9 = trunc.i32 v8
  v10 = ptradd v2, v6 * 4
  store v9, v10 align 2
  v11 = add.i64 v6, v4
  jmp b1(v11)
b3:
  call @add8(v1, v2, v0) : (ptr, ptr, i64) -> void
  v12 = load.i64 v1 align 3
  v13 = load.i64 v1+24 align 3
  v14 = xor.i64 v12, v13
  ret v14
)";
    let (b, a) = optimized_for(src, VECTOR, 32, 0);
    let t = text_of(&a, "add8");
    assert(t.contains("add.v8i32") && count(&t, "store") == 1, t.as_str());
    let (_, a16) = optimized_for(src, VECTOR, 16, 0);
    let t16 = text_of(&a16, "add8");
    assert(count(&t16, "add.v4i32") == 2, t16.as_str());
    let args: []u64 = [5];
    same_as(&b, &a, "drive", args);
}

// The four terms of a sum (products of consecutive loads) pack into one vector multiply and one reduction.
@test
fn a_sum_of_four_terms_packs_into_one_reduction() {
    let src = M"(lir ptr 8
sym @dot4 fn global noinline
sym @drive fn global
fn @dot4
  sig (ptr, ptr) -> i32
b0(v0: ptr, v1: ptr):
  v2 = load.i32 v0 align 2
  v3 = load.i32 v0+4 align 2
  v4 = load.i32 v0+8 align 2
  v5 = load.i32 v0+12 align 2
  v6 = load.i32 v1 align 2
  v7 = load.i32 v1+4 align 2
  v8 = load.i32 v1+8 align 2
  v9 = load.i32 v1+12 align 2
  v10 = mul.i32 v2, v6
  v11 = mul.i32 v3, v7
  v12 = mul.i32 v4, v8
  v13 = mul.i32 v5, v9
  v14 = add.i32 v10, v11
  v15 = add.i32 v14, v12
  v16 = add.i32 v15, v13
  ret v16
fn @drive
  sig (i64) -> i64
  slot s0 size 16 align 3
  slot s1 size 16 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = trunc.i32 v0
  v4 = iconst.i32 3
  v5 = mul.i32 v3, v4
  store v3, v1 align 2
  store v5, v1+4 align 2
  store v4, v1+8 align 2
  store v3, v1+12 align 2
  store v5, v2 align 2
  store v5, v2+4 align 2
  store v3, v2+8 align 2
  store v4, v2+12 align 2
  v6 = call.i32 @dot4(v1, v2) : (ptr, ptr) -> i32
  v7 = sext.i64 v6
  ret v7
)";
    let (b, a) = optimized(src, VECTOR);
    let t = text_of(&a, "dot4");
    assert(t.contains("mul.v4i32") && t.contains("reduce_add"), t.as_str());
    let vals: [u64; 3] = [0, 7, 100000];
    for k in 0..3usize {
        let args: []u64 = [unsafe vals[k]];
        same_as(&b, &a, "drive", args);
    }
}

// Gathers and scatters in vectors: a load through `base + idx[i] * size` takes each lane's element (an
// extract of the index, a scalar load, an insert), and a store through it writes each lane's element in
// lane order, so of two lanes with one index the later one's value stays. A scattered store's place is
// apart from every other access (an exclusive parameter's). Each count runs as before.
@test
fn gathers_and_scatters_vectorize() {
    let src = M"(lir ptr 8
sym @gather fn global noinline
sym @scatter fn global noinline
sym @drive fn global
fn @gather
  sig (ptr, ptr, ptr, i64) -> void
  ref p0 256 noalias
b0(v0: ptr, v1: ptr, v2: ptr, v3: i64):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i32 1
  jmp b1(v4)
b1(v7: i64):
  v8 = icmp.ult v7, v3
  br v8, b2, b3
b2:
  v9 = ptradd v2, v7 * 4
  v10 = load.i32 v9 align 2
  v11 = sext.i64 v10
  v12 = ptradd v1, v11 * 4
  v13 = load.i32 v12 align 2
  v14 = add.i32 v13, v6
  v15 = ptradd v0, v7 * 4
  store v14, v15 align 2
  v16 = add.i64 v7, v5
  jmp b1(v16)
b3:
  ret
fn @scatter
  sig (ptr, ptr, ptr, i64) -> void
  ref p0 256 noalias
b0(v0: ptr, v1: ptr, v2: ptr, v3: i64):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i32 5
  jmp b1(v4)
b1(v7: i64):
  v8 = icmp.ult v7, v3
  br v8, b2, b3
b2:
  v9 = ptradd v2, v7 * 4
  v10 = load.i32 v9 align 2
  v11 = ptradd v1, v7 * 4
  v12 = load.i32 v11 align 2
  v13 = mul.i32 v12, v6
  v14 = zext.i64 v10
  v15 = ptradd v0, v14 * 4
  store v13, v15 align 2
  v16 = add.i64 v7, v5
  jmp b1(v16)
b3:
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 256 align 3
  slot s1 size 256 align 3
  slot s2 size 256 align 3
  slot s3 size 256 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = slotaddr s3
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  v7 = iconst.i64 64
  v8 = iconst.i32 37
  v9 = iconst.i32 64
  jmp b1(v5)
b1(v10: i64):
  v11 = icmp.ult v10, v7
  br v11, b2, b3
b2:
  v12 = trunc.i32 v10
  v13 = mul.i32 v12, v8
  v14 = urem.i32 v13, v9
  v15 = ptradd v1, v10 * 4
  store v14, v15 align 2
  v16 = ptradd v2, v10 * 4
  store v13, v16 align 2
  v17 = ptradd v3, v10 * 4
  store v12, v17 align 2
  v18 = ptradd v4, v10 * 4
  store v12, v18 align 2
  v19 = add.i64 v10, v6
  jmp b1(v19)
b3:
  call @gather(v3, v2, v1, v0) : (ptr, ptr, ptr, i64) -> void
  call @scatter(v4, v2, v1, v0) : (ptr, ptr, ptr, i64) -> void
  jmp b4(v5, v5)
b4(v20: i64, v21: i64):
  v22 = icmp.ult v20, v7
  br v22, b5, b6
b5:
  v23 = ptradd v3, v20 * 4
  v24 = load.i32 v23 align 2
  v25 = ptradd v4, v20 * 4
  v26 = load.i32 v25 align 2
  v27 = sext.i64 v24
  v28 = sext.i64 v26
  v29 = mul.i64 v21, v7
  v30 = add.i64 v29, v27
  v31 = xor.i64 v30, v28
  v32 = add.i64 v20, v6
  jmp b4(v32, v31)
b6:
  ret v21
)";
    let (b, a) = optimized_for(src, VECTOR, 16, VOPS_ALL);
    let g = text_of(&a, "gather");
    assert(g.contains("vinsert.1.v2i32") && g.contains("add.v2i32"), g.as_str());
    let s = text_of(&a, "scatter");
    assert(s.contains("mul.v2i32") && s.contains("vextract.1.i32"), s.as_str());
    let lens: [u64; 6] = [0, 1, 7, 8, 33, 64];
    for k in 0..6usize {
        let args: []u64 = [unsafe lens[k]];
        same_as(&b, &a, "drive", args);
    }
}

// Rows scaled from one pointer into another, each element loaded after the last one's store (`y[i * 8 +
// j] = x[i * 4 + j] * 3`): a copy with the stores after the loads, entered when the bytes the loads reach
// over the loop end before those the stores reach or start after them (`apart_plan`), whose loads and
// stores SLP packs. Each count and each placing of the rows, apart or overlapping, writes as before.
@test
fn rows_through_two_pointers_sink_their_stores_under_a_check() {
    let src = M"(lir ptr 8
sym @rows fn global noinline
sym @drive fn global
fn @rows
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 3
  jmp b1(v3)
b1(v6: i64):
  v7 = icmp.ult v6, v2
  br v7, b2, b3
b2:
  v8 = ptradd v0, v6 * 16
  v9 = ptradd v1, v6 * 32
  v10 = load.i32 v8 align 2
  v11 = mul.i32 v10, v5
  store v11, v9 align 2
  v12 = load.i32 v8+4 align 2
  v13 = mul.i32 v12, v5
  store v13, v9+4 align 2
  v14 = load.i32 v8+8 align 2
  v15 = mul.i32 v14, v5
  store v15, v9+8 align 2
  v16 = load.i32 v8+12 align 2
  v17 = mul.i32 v16, v5
  store v17, v9+12 align 2
  v18 = add.i64 v6, v4
  jmp b1(v18)
b3:
  ret
fn @drive
  sig (i64, i64, i64) -> i64
  slot s0 size 1024 align 4
b0(v0: i64, v1: i64, v2: i64):
  v3 = slotaddr s0
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i64 256
  v7 = iconst.i64 7
  v8 = iconst.i64 131
  jmp b1(v4)
b1(v9: i64):
  v10 = icmp.ult v9, v6
  br v10, b2, b3
b2:
  v11 = mul.i64 v9, v7
  v12 = trunc.i32 v11
  v13 = ptradd v3, v9 * 4
  store v12, v13 align 2
  v14 = add.i64 v9, v5
  jmp b1(v14)
b3:
  v15 = ptradd v3, v1 * 4
  v16 = ptradd v3, v2 * 4
  call @rows(v15, v16, v0) : (ptr, ptr, i64) -> void
  jmp b4(v4, v4)
b4(v17: i64, v18: i64):
  v19 = icmp.ult v17, v6
  br v19, b5, b6
b5:
  v20 = ptradd v3, v17 * 4
  v21 = load.i32 v20 align 2
  v22 = zext.i64 v21
  v23 = mul.i64 v18, v8
  v24 = add.i64 v23, v22
  v25 = add.i64 v17, v5
  jmp b4(v25, v24)
b6:
  ret v18
)";
    let bu = lu::Budgets {
        peel: 0,
        partial: 0,
        version: 64,
        version_checks: u32::MAX,
        unswitch: 0,
        rotate: 0,
        vector: 2,
        interleave: 2,
        fin: 0,
    };
    let (b, a) = optimized_for(src, bu, 16, VOPS_ALL);
    let f = text_of(&a, "rows");
    assert(f.contains("mul.v4i32") && f.contains("load.v4i32") && f.contains("store"), f.as_str());
    for n in [0u64, 1, 2, 5, 10] {
        for xo in [0u64, 3, 8, 64, 130] {
            for yo in [0u64, 4, 9, 64, 128] {
                let args: []u64 = [n, xo, yo];
                same_as(&b, &a, "drive", args);
            }
        }
    }
}

// A sum of three vectors' worth of terms (loads from consecutive addresses) packs into three vector loads,
// two vector adds and one reduction. With paired accesses (`Package.apairs`) the loads stay together, which
// pairs them; without, each load comes right before its add (`Slp::term`), so one term is live at a time.
@test
fn a_sum_of_several_vectors_of_terms_packs() {
    let src = M"(lir ptr 8
sym @sum12 fn global noinline
sym @drive fn global
fn @sum12
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.i32 v0 align 2
  v2 = load.i32 v0+4 align 2
  v3 = load.i32 v0+8 align 2
  v4 = load.i32 v0+12 align 2
  v5 = load.i32 v0+16 align 2
  v6 = load.i32 v0+20 align 2
  v7 = load.i32 v0+24 align 2
  v8 = load.i32 v0+28 align 2
  v9 = load.i32 v0+32 align 2
  v10 = load.i32 v0+36 align 2
  v11 = load.i32 v0+40 align 2
  v12 = load.i32 v0+44 align 2
  v13 = add.i32 v1, v2
  v14 = add.i32 v13, v3
  v15 = add.i32 v14, v4
  v16 = add.i32 v15, v5
  v17 = add.i32 v16, v6
  v18 = add.i32 v17, v7
  v19 = add.i32 v18, v8
  v20 = add.i32 v19, v9
  v21 = add.i32 v20, v10
  v22 = add.i32 v21, v11
  v23 = add.i32 v22, v12
  ret v23
fn @drive
  sig (i64) -> i64
  slot s0 size 48 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = trunc.i32 v0
  v3 = iconst.i32 7
  v4 = mul.i32 v2, v3
  store v4, v1 align 2
  v5 = mul.i32 v4, v3
  store v5, v1+4 align 2
  v6 = mul.i32 v5, v3
  store v6, v1+8 align 2
  v7 = mul.i32 v6, v3
  store v7, v1+12 align 2
  v8 = mul.i32 v7, v3
  store v8, v1+16 align 2
  v9 = mul.i32 v8, v3
  store v9, v1+20 align 2
  v10 = mul.i32 v9, v3
  store v10, v1+24 align 2
  v11 = mul.i32 v10, v3
  store v11, v1+28 align 2
  v12 = mul.i32 v11, v3
  store v12, v1+32 align 2
  v13 = mul.i32 v12, v3
  store v13, v1+36 align 2
  v14 = mul.i32 v13, v3
  store v14, v1+40 align 2
  v15 = mul.i32 v14, v3
  store v15, v1+44 align 2
  v16 = call.i32 @sum12(v1) : (ptr) -> i32
  v17 = sext.i64 v16
  ret v17
)";
    let (b, a) = optimized(src, VECTOR);
    let t = text_of(&a, "sum12");
    assert(count(&t, "load.v4i32") == 3 && count(&t, "add.v4i32") == 2 && t.contains("reduce_add"), t.as_str());
    assert(loads_in_a_row(&t) == 3, t.as_str());
    let mut err = String::new();
    let mut np = lparse::parse(src, &mut err).unwrap();
    np.apairs = false;
    let none = Vector::<bool>::new();
    lrun::optimize(&mut np, &none, lopt::Config { inline: il::SPEED, loops: VECTOR });
    let u = text_of(&np, "sum12");
    assert(count(&u, "load.v4i32") == 3 && loads_in_a_row(&u) == 2, u.as_str());
    let vals: [u64; 3] = [0, 3, 0x7FFFFFFF];
    for k in 0..3usize {
        let args: []u64 = [unsafe vals[k]];
        let want = run_value(&b, "drive", args);
        same_outcome(&b, &a, "drive", args, want, false);
        assert_eq(run_value(&np, "drive", args), want);
    }
}

// The most `load.v4i32` lines of `text` in a row.
const fn loads_in_a_row(text: &String) u32 {
    let mut most: u32 = 0;
    let mut run: u32 = 0;
    for line in text.as_str().split("\n") {
        run = if line.contains("load.v4i32") {
            run + 1
        } else {
            0
        };
        most = most.max(run);
    }
    return most;
}

// A group of fields a loop loads and stores in place (`p[i] = (3 * p[i].y, p[i].x ^ 85)`) vectorizes: its
// loads unzip before the group's interleaved store, and an access at another field of each step touches no
// byte the other field's store writes (`distance_ok`). A load of the previous group's field (`p[i - 1].y`)
// reads what the last iteration stored: that loop stays scalar.
const GROUPS: str = M"(lir ptr 8
sym @swap fn global noinline
sym @prevy fn global noinline
sym @drive fn global
fn @swap
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i32 3
  v5 = iconst.i32 85
  jmp b1(v2)
b1(v6: i64):
  v7 = icmp.ult v6, v1
  br v7, b2, b3
b2:
  v8 = ptradd v0, v6 * 8
  v9 = load.i32 v8 align 2
  v10 = load.i32 v8+4 align 2
  v11 = mul.i32 v10, v4
  store v11, v8 align 2
  v12 = xor.i32 v9, v5
  store v12, v8+4 align 2
  v13 = add.i64 v6, v3
  jmp b1(v13)
b3:
  ret
fn @prevy
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 1
  jmp b1(v2)
b1(v3: i64):
  v4 = icmp.ult v3, v1
  br v4, b2, b3
b2:
  v5 = ptradd v0, v3 * 8
  v6 = load.i32 v5-4 align 2
  v7 = load.i32 v5 align 2
  v8 = add.i32 v7, v6
  store v8, v5+4 align 2
  store v6, v5 align 2
  v9 = add.i64 v3, v2
  jmp b1(v9)
b3:
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 512 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 128
  v5 = iconst.i32 -1640531535
  jmp b1(v2)
b1(v6: i64):
  v7 = icmp.ult v6, v4
  br v7, b2, b6
b2:
  v8 = trunc.i32 v6
  v9 = mul.i32 v8, v5
  v10 = ptradd v1, v6 * 4
  store v9, v10 align 2
  v11 = add.i64 v6, v3
  jmp b1(v11)
b3(v12: i64, v13: i64):
  v14 = icmp.ult v12, v4
  br v14, b4, b5
b4:
  v15 = ptradd v1, v12 * 4
  v16 = load.i32 v15 align 2
  v17 = zext.i64 v16
  v18 = iconst.i64 1000003
  v19 = mul.i64 v13, v18
  v20 = xor.i64 v19, v17
  v21 = add.i64 v12, v3
  jmp b3(v21, v20)
b5:
  ret v13
b6:
  call @swap(v1, v0) : (ptr, i64) -> void
  call @prevy(v1, v0) : (ptr, i64) -> void
  jmp b3(v2, v2)
)";

@test
fn a_group_loaded_and_stored_in_place_vectorizes() {
    let (b, a) = optimized(GROUPS, VECTOR);
    let s = text_of(&a, "swap");
    assert(s.contains("vunzip.v4i32") && s.contains("vziplo.v4i32") && s.contains("mul.v4i32"), s.as_str());
    let p = text_of(&a, "prevy");
    assert(!p.contains("v4i32"), p.as_str());
    let lens: [u64; 8] = [0, 1, 2, 7, 8, 9, 17, 64];
    for k in 0..8usize {
        let args: []u64 = [unsafe lens[k]];
        same_as(&b, &a, "drive", args);
    }
}

// A loop counting down over pairs, `while i != 0 { i -= 1; (p[i].x, p[i].y) = (p[i].y + 1, p[i].x) }`:
// each vector holds its pairs in order, the group loaded from each pair's first field (`group_start`)
// and stored back, the copies' groups from the highest down. Each count gives the elements it gave.
@test
fn a_group_of_fields_counting_down_vectorizes() {
    let src = M"(lir ptr 8
sym @swap fn global noinline
sym @drive fn global
fn @swap
  sig (ptr, i64) -> void
  ref p0 512 noalias
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i32 1
  jmp b1(v1)
b1(v5: i64):
  v6 = icmp.ne v5, v2
  br v6, b2, b3
b2:
  v7 = sub.i64 v5, v3
  v8 = ptradd v0, v7 * 8
  v9 = load.i32 v8 align 2
  v10 = load.i32 v8+4 align 2
  v11 = add.i32 v10, v4
  store v11, v8 align 2
  store v9, v8+4 align 2
  jmp b1(v7)
b3:
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 512 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 131
  v5 = iconst.i32 7
  v6 = add.i64 v0, v0
  jmp b1(v2)
b1(v7: i64):
  v8 = icmp.ult v7, v6
  br v8, b2, b3
b2:
  v9 = ptradd v1, v7 * 4
  v10 = trunc.i32 v7
  v11 = mul.i32 v10, v5
  store v11, v9 align 2
  v12 = add.i64 v7, v3
  jmp b1(v12)
b3:
  call @swap(v1, v0) : (ptr, i64) -> void
  jmp b4(v2, v2)
b4(v13: i64, v14: i64):
  v15 = icmp.ult v13, v6
  br v15, b5, b6
b5:
  v16 = ptradd v1, v13 * 4
  v17 = load.i32 v16 align 2
  v18 = sext.i64 v17
  v19 = mul.i64 v14, v4
  v20 = add.i64 v19, v18
  v21 = add.i64 v13, v3
  jmp b4(v21, v20)
b6:
  ret v14
)";
    let (b, a) = optimized_for(
        src,
        lu::Budgets {
            peel: 0,
            partial: 0,
            version: 0,
            version_checks: u32::MAX,
            unswitch: 0,
            rotate: 0,
            vector: 2,
            interleave: 2,
            fin: 0,
        },
        16,
        VOPS_ALL,
    );
    let t = text_of(&a, "swap");
    assert(t.contains("add.v4i32") && t.contains("vziplo"), t.as_str());
    let ns: [u64; 8] = [0, 1, 3, 4, 7, 8, 9, 37];
    for k in 0..8usize {
        let args: []u64 = [unsafe ns[k]];
        same_as(&b, &a, "drive", args);
    }
}

// Loads of every 8th element vectorize (three `vunzip` levels of 8 vectors): the loop runs the last
// iteration, so no vector reads past the last element read, which ends the slot here. Each count runs as
// before.
@test
fn loads_of_every_eighth_element_vectorize() {
    let src = M"(lir ptr 8
sym @s8 fn global noinline
sym @drive fn global
fn @s8
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 1
  jmp b1(v3)
b1(v6: i64):
  v7 = icmp.ult v6, v2
  br v7, b2, b3
b2:
  v8 = ptradd v1, v6 * 32
  v9 = load.i32 v8 align 2
  v10 = add.i32 v9, v5
  v11 = ptradd v0, v6 * 4
  store v10, v11 align 2
  v12 = add.i64 v6, v4
  jmp b1(v12)
b3:
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 4068 align 3
  slot s1 size 512 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 1017
  v6 = iconst.i32 -1640531535
  jmp b1(v3)
b1(v7: i64):
  v8 = icmp.ult v7, v5
  br v8, b2, b3
b2:
  v9 = trunc.i32 v7
  v10 = mul.i32 v9, v6
  v11 = ptradd v1, v7 * 4
  store v10, v11 align 2
  v12 = add.i64 v7, v4
  jmp b1(v12)
b3:
  call @s8(v2, v1, v0) : (ptr, ptr, i64) -> void
  v13 = iconst.i64 1000003
  jmp b4(v3, v3)
b4(v14: i64, v15: i64):
  v16 = icmp.ult v14, v0
  br v16, b5, b6
b5:
  v17 = ptradd v2, v14 * 4
  v18 = load.i32 v17 align 2
  v19 = sext.i64 v18
  v20 = mul.i64 v15, v13
  v21 = xor.i64 v20, v19
  v22 = add.i64 v14, v4
  jmp b4(v22, v21)
b6:
  ret v15
)";
    let (b, a) = optimized_for(src, VECTOR, 16, VOPS_ALL);
    let s = text_of(&a, "s8");
    assert(count(&s, "vunzip.v4i32") >= 7, s.as_str());
    let lens: [u64; 7] = [0, 1, 5, 9, 33, 100, 128];
    for k in 0..7usize {
        let args: []u64 = [unsafe lens[k]];
        same_as(&b, &a, "drive", args);
    }
}

// The cost model counts a strided group's vectors once for the loads through its address (`cheaper`): two
// fields of every 4th i64 and four lane operations cost 17 per vector iteration against 18 for its two
// scalar ones, so the loop vectorizes; each count runs as before.
@test
fn a_strided_groups_vectors_count_once() {
    let src = M"(lir ptr 8
sym @g4 fn global noinline
sym @drive fn global
fn @g4
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 7
  jmp b1(v3)
b1(v6: i64):
  v7 = icmp.ult v6, v2
  br v7, b2, b3
b2:
  v8 = ptradd v1, v6 * 32
  v9 = load.i64 v8 align 3
  v10 = load.i64 v8+8 align 3
  v11 = xor.i64 v9, v10
  v12 = add.i64 v11, v5
  v13 = shl.i64 v9, v4
  v14 = xor.i64 v12, v13
  v15 = ptradd v0, v6 * 8
  store v14, v15 align 3
  v16 = add.i64 v6, v4
  jmp b1(v16)
b3:
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 4096 align 3
  slot s1 size 1024 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 512
  v6 = iconst.i64 -7046029254386353131
  jmp b1(v3)
b1(v7: i64):
  v8 = icmp.ult v7, v5
  br v8, b2, b3
b2:
  v9 = mul.i64 v7, v6
  v10 = ptradd v1, v7 * 8
  store v9, v10 align 3
  v11 = add.i64 v7, v4
  jmp b1(v11)
b3:
  call @g4(v2, v1, v0) : (ptr, ptr, i64) -> void
  v12 = iconst.i64 1000003
  jmp b4(v3, v3)
b4(v13: i64, v14: i64):
  v15 = icmp.ult v13, v0
  br v15, b5, b6
b5:
  v16 = ptradd v2, v13 * 8
  v17 = load.i64 v16 align 3
  v18 = mul.i64 v14, v12
  v19 = xor.i64 v18, v17
  v20 = add.i64 v13, v4
  jmp b4(v20, v19)
b6:
  ret v14
)";
    let (b, a) = optimized_for(src, VECTOR, 16, VOPS_ALL);
    let g = text_of(&a, "g4");
    assert(g.contains("vunzip.v2i64") && g.contains("xor.v2i64"), g.as_str());
    let lens: [u64; 6] = [0, 1, 2, 5, 33, 128];
    for k in 0..6usize {
        let args: []u64 = [unsafe lens[k]];
        same_as(&b, &a, "drive", args);
    }
}

// An array of structs of two `i32` copied element by element through a slot that changes a field
// (`let mut t = a[i]; t.y += t.x; b[i] = t`): the copies move the fields, so the loop loads every second
// element and stores the pairs back interleaved, in vectors.
@test
fn a_struct_copied_through_a_slot_vectorizes_by_its_fields() {
    let src = M"(lir ptr 8
sym @upd fn global noinline
sym @drive fn global
fn @upd
  sig (ptr, ptr, i64) -> void
  slot s0 size 8 align 2
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = slotaddr s0
  v4 = iconst.i64 8
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  jmp b1(v5)
b1(v7: i64):
  v8 = icmp.ult v7, v2
  br v8, b2, b3
b2:
  v9 = ptradd v1, v7 * 8
  memcpy v3, v9, v4
  v10 = load.i32 v3 align 2
  v11 = load.i32 v3+4 align 2
  v12 = add.i32 v10, v11
  store v12, v3+4 align 2
  v13 = ptradd v0, v7 * 8
  memcpy v13, v3, v4
  v14 = add.i64 v7, v6
  jmp b1(v14)
b3:
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 1024 align 3
  slot s1 size 1024 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 256
  v6 = iconst.i64 7
  v7 = iconst.i64 31
  jmp b1(v3)
b1(v8: i64):
  v9 = icmp.ult v8, v5
  br v9, b2, b3
b2:
  v10 = mul.i64 v8, v6
  v11 = trunc.i32 v10
  v12 = ptradd v1, v8 * 4
  store v11, v12 align 2
  v13 = ptradd v2, v8 * 4
  store v11, v13 align 2
  v14 = add.i64 v8, v4
  jmp b1(v14)
b3:
  call @upd(v2, v1, v0) : (ptr, ptr, i64) -> void
  jmp b4(v3, v3)
b4(v15: i64, v16: i64):
  v17 = icmp.ult v15, v5
  br v17, b5, b6
b5:
  v18 = ptradd v2, v15 * 4
  v19 = load.i32 v18 align 2
  v20 = zext.i64 v19
  v21 = mul.i64 v16, v7
  v22 = add.i64 v21, v20
  v23 = add.i64 v15, v4
  jmp b4(v23, v22)
b6:
  ret v16
)";
    let (b, a) = optimized_for(src, VECTOR, 16, VOPS_ALL);
    let u = text_of(&a, "upd");
    assert(u.contains("vunzip.v4i32") && u.contains("vziplo.v4i32") && !u.contains("lshr"), u.as_str());
    let lens: [u64; 7] = [0, 1, 3, 4, 9, 64, 127];
    for k in 0..7usize {
        let args: []u64 = [unsafe lens[k]];
        same_as(&b, &a, "drive", args);
    }
}

// Triples of floats: a field of a group of three costs a permutation of three vectors after the loads
// (arm64's TBL chains), more than the scalar loop, unless the target loads the group per field
// (`Package.vec_ld3`: arm64's LD3, the address and the field's move): then the loop vectorizes.
@test
fn groups_of_three_vectorize_where_the_target_loads_them_by_field() {
    let src = M"(lir ptr 8
sym @pair fn global noinline
sym @drive fn global
fn @pair
  sig (ptr, ptr, i64) -> void
  ref p0 0 noalias
  ref p1 0 readonly
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3)
b1(v5: i64):
  v6 = icmp.ult v5, v2
  br v6, b2, b3
b2:
  v7 = ptradd v1, v5 * 12
  v8 = load.f32 v7 align 0
  v9 = load.f32 v7+4 align 0
  v10 = fadd.f32 v8, v9
  v11 = ptradd v0, v5 * 4
  store v10, v11 align 0
  v12 = add.i64 v5, v4
  jmp b1(v12)
b3:
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 1200 align 3
  slot s1 size 400 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 300
  jmp b1(v3)
b1(v6: i64):
  v7 = icmp.ult v6, v5
  br v7, b2, b3
b2:
  v8 = sitofp.f32 v6
  v9 = ptradd v1, v6 * 4
  store v8, v9 align 0
  v10 = add.i64 v6, v4
  jmp b1(v10)
b3:
  call @pair(v2, v1, v0) : (ptr, ptr, i64) -> void
  v11 = load.i64 v2 align 0
  v12 = load.i64 v2+8 align 0
  v13 = xor.i64 v11, v12
  ret v13
)";
    let mut err = String::new();
    let before = lparse::parse(src, &mut err).unwrap();
    let mut texts = Vector::<String>::new();
    for k in 0..2u8 {
        let mut a = lparse::parse(src, &mut err).unwrap();
        a.cpu.vector = 16;
        a.cpu.vec_perm3 = 9;
        a.vops = VOPS_ALL;
        a.vec_ld3 = 3 * k;
        let none = Vector::<bool>::new();
        lrun::optimize(&mut a, &none, lopt::Config { inline: il::SPEED, loops: VECTOR });
        texts.push(text_of(&a, "pair"));
        let lens: [u64; 5] = [0, 1, 7, 33, 100];
        for q in 0..5usize {
            let args: []u64 = [unsafe lens[q]];
            same_as(&before, &a, "drive", args);
        }
    }
    assert(!texts[0].contains("vop.shuffle"), texts[0].as_str());
    assert(texts[1].contains("vop.shuffle.v4f32 (") && texts[1].contains("lanes [0, 3, 6, 9]"), texts[1].as_str());
}

// Triples of bytes (RGB pixels): the loads of each third byte take every third lane of three vectors and
// the stores of a whole triple interleave three vectors, both as shuffles of three vectors (`vperm3`): a
// gray value of each pixel and the pixels with two channels swapped and one changed.
@test
fn groups_of_every_third_element_vectorize() {
    let src = M"(lir ptr 8
sym @gray fn global noinline
sym @swap fn global noinline
sym @drive fn global
fn @gray
  sig (ptr, ptr, i64) -> void
  ref p0 0 noalias
  ref p1 0 readonly
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i8 1
  jmp b1(v3)
b1(v6: i64):
  v7 = icmp.ult v6, v2
  br v7, b2, b3
b2:
  v8 = ptradd v1, v6 * 3
  v9 = load.i8 v8 align 0
  v10 = load.i8 v8+1 align 0
  v11 = load.i8 v8+2 align 0
  v12 = lshr.i8 v9, v5
  v13 = lshr.i8 v10, v5
  v14 = add.i8 v12, v13
  v15 = xor.i8 v14, v11
  v16 = ptradd v0, v6 * 1
  store v15, v16 align 0
  v17 = add.i64 v6, v4
  jmp b1(v17)
b3:
  ret
fn @swap
  sig (ptr, ptr, i64) -> void
  ref p0 0 noalias
  ref p1 0 readonly
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i8 7
  jmp b1(v3)
b1(v6: i64):
  v7 = icmp.ult v6, v2
  br v7, b2, b3
b2:
  v8 = ptradd v1, v6 * 3
  v9 = load.i8 v8 align 0
  v10 = load.i8 v8+1 align 0
  v11 = load.i8 v8+2 align 0
  v12 = add.i8 v10, v5
  v13 = ptradd v0, v6 * 3
  store v11, v13 align 0
  store v12, v13+1 align 0
  store v9, v13+2 align 0
  v14 = add.i64 v6, v4
  jmp b1(v14)
b3:
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 1024 align 3
  slot s1 size 1024 align 3
  slot s2 size 512 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i64 1024
  v7 = iconst.i64 37
  v8 = iconst.i64 31
  v9 = iconst.i64 3
  jmp b1(v4)
b1(v10: i64):
  v11 = icmp.ult v10, v6
  br v11, b2, b3
b2:
  v12 = mul.i64 v10, v7
  v13 = xor.i64 v12, v10
  v14 = trunc.i8 v13
  v15 = ptradd v1, v10 * 1
  store v14, v15 align 0
  v16 = add.i64 v10, v5
  jmp b1(v16)
b3:
  call @gray(v3, v1, v0) : (ptr, ptr, i64) -> void
  call @swap(v2, v1, v0) : (ptr, ptr, i64) -> void
  jmp b4(v4, v4)
b4(v17: i64, v18: i64):
  v19 = icmp.ult v17, v0
  br v19, b5, b6
b5:
  v20 = ptradd v3, v17 * 1
  v21 = load.i8 v20 align 0
  v22 = zext.i64 v21
  v23 = ptradd v2, v17 * 3
  v24 = load.i8 v23 align 0
  v25 = load.i8 v23+1 align 0
  v26 = load.i8 v23+2 align 0
  v27 = zext.i64 v24
  v28 = zext.i64 v25
  v29 = zext.i64 v26
  v30 = mul.i64 v18, v8
  v31 = add.i64 v30, v22
  v32 = mul.i64 v31, v8
  v33 = add.i64 v32, v27
  v34 = mul.i64 v33, v8
  v35 = add.i64 v34, v28
  v36 = mul.i64 v35, v8
  v37 = add.i64 v36, v29
  v38 = add.i64 v17, v5
  jmp b4(v38, v37)
b6:
  ret v18
)";
    let (b, a) = optimized_for(src, VECTOR, 16, VOPS_ALL);
    let g = text_of(&a, "gray");
    assert(g.contains("vop.shuffle.v16i8 (") && g.contains("lanes [0, 3, 6, 9"), g.as_str());
    let s = text_of(&a, "swap");
    assert(s.contains("vop.shuffle.v16i8 (") && s.contains("lanes [0, 16, 32, 1, 17"), s.as_str());
    let lens: [u64; 9] = [0, 1, 15, 16, 17, 32, 63, 100, 170];
    for k in 0..9usize {
        let args: []u64 = [unsafe lens[k]];
        same_as(&b, &a, "drive", args);
    }
}

// On a 32-bit target, an unchecked gather by 64-bit index lanes loads each lane through an index cut to
// the pointer's 32 bits (`gather_lanes`): the body verifies.
@test
fn unchecked_gathers_by_wide_indexes_cut_them_to_a_pointer() {
    let src = M"(lir ptr 4
sym @g fn global noinline
sym @w data global
sym @ix data global
fn @g
  sig (i64) -> i64
  slot s0 size 8 align 2
b0(v0: i64):
  v1 = slotaddr s0
  v2 = symaddr @w
  v3 = iconst.i32 4
  store v2, v1 align 2
  store v3, v1+4 align 2
  v4 = symaddr @ix
  v5 = load.v2i64 v4 align 3
  v6 = iconst.i8 -1
  v7 = iconst.i64 -1
  v8 = splat.v2i64 v7
  v9 = vop.gather_unchecked.v2i64 (v1, v5, v6, v8)
  v10 = vextract.0.i64 v9
  v11 = vextract.1.i64 v9
  v12 = xor.i64 v10, v11
  v13 = add.i64 v12, v0
  ret v13
data @w size 32 align 3 bytes 03000000200701003d0e02005a150300771c040094230500b12a0600ce310700
data @ix size 16 align 3 bytes 03000000000000000100000000000000
)";
    let mut err = String::new();
    for ins in [true, false] {
        let mut after = lparse::parse(src, &mut err).unwrap();
        after.cpu.vector = 16;
        after.vops = VOPS_ALL;
        after.lane_insert = ins;
        let none = Vector::<bool>::new();
        lrun::optimize(&mut after, &none, lopt::Config { inline: il::SPEED, loops: NO_LOOPS });
        let mut v = verify::Verifier::new();
        let gb = after.syms[after.find_symbol("g") as usize].def;
        assert(v.check(&after, "g", &after.bodies[gb as usize]), v.err.as_str());
        let t = text_of(&after, "g");
        assert(!t.contains("gather_unchecked") && t.contains("trunc.i32"), t.as_str());
    }
}

// SLP upgrades: commutative operand alignment, uniform-constant vector shifts, shared-condition select,
// `sub` copyable identity lanes, and multi-op reductions (`xor`, `or`, `and`, `mul`), while strict IEEE
// float reductions stay scalar without `FM_ASSOC`.
@test
fn slp_comm_shifts_select_sub_id_and_multi_op_reductions() {
    let src = M"(lir ptr 8
sym @comm_add fn global
sym @shl_vec fn global
sym @sel_vec fn global
sym @sub_id fn global
sym @red_ops fn global
sym @strict_fadd fn global
sym @drive fn global
fn @comm_add
  sig (ptr, ptr, i32) -> void
  ref p0 0 noalias
  ref p1 0 noalias
b0(v0: ptr, v1: ptr, v2: i32):
  v3 = load.i32 v1 align 2
  v4 = load.i32 v1+4 align 2
  v5 = load.i32 v1+8 align 2
  v6 = load.i32 v1+12 align 2
  v7 = add.i32 v3, v2
  v8 = add.i32 v2, v4
  v9 = add.i32 v5, v2
  v10 = add.i32 v2, v6
  store v7, v0 align 2
  store v8, v0+4 align 2
  store v9, v0+8 align 2
  store v10, v0+12 align 2
  ret
fn @shl_vec
  sig (ptr, ptr) -> void
  ref p0 0 noalias
  ref p1 0 noalias
b0(v0: ptr, v1: ptr):
  v2 = iconst.i32 3
  v3 = load.i32 v1 align 2
  v4 = load.i32 v1+4 align 2
  v5 = load.i32 v1+8 align 2
  v6 = load.i32 v1+12 align 2
  v7 = shl.i32 v3, v2
  v8 = shl.i32 v4, v2
  v9 = shl.i32 v5, v2
  v10 = shl.i32 v6, v2
  store v7, v0 align 2
  store v8, v0+4 align 2
  store v9, v0+8 align 2
  store v10, v0+12 align 2
  ret
fn @sel_vec
  sig (ptr, ptr, ptr, i8) -> void
  ref p0 0 noalias
  ref p1 0 noalias
  ref p2 0 noalias
b0(v0: ptr, v1: ptr, v2: ptr, v3: i8):
  v4 = iconst.i32 1
  v5 = load.i32 v1 align 2
  v6 = load.i32 v1+4 align 2
  v7 = load.i32 v1+8 align 2
  v8 = load.i32 v1+12 align 2
  v9 = add.i32 v5, v4
  v10 = add.i32 v6, v4
  v11 = add.i32 v7, v4
  v12 = add.i32 v8, v4
  v13 = load.i32 v2 align 2
  v14 = load.i32 v2+4 align 2
  v15 = load.i32 v2+8 align 2
  v16 = load.i32 v2+12 align 2
  v17 = select.i32 v3, v9, v13
  v18 = select.i32 v3, v10, v14
  v19 = select.i32 v3, v11, v15
  v20 = select.i32 v3, v12, v16
  store v17, v0 align 2
  store v18, v0+4 align 2
  store v19, v0+8 align 2
  store v20, v0+12 align 2
  ret
fn @sub_id
  sig (ptr, ptr, ptr) -> void
  ref p0 0 noalias
  ref p1 0 noalias
  ref p2 0 noalias
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.i32 v1 align 2
  v4 = load.i32 v1+4 align 2
  v5 = load.i32 v1+8 align 2
  v6 = load.i32 v1+12 align 2
  v7 = iconst.i32 5
  v8 = iconst.i32 9
  v9 = sub.i32 v3, v7
  v10 = sub.i32 v5, v8
  store v9, v0 align 2
  store v4, v0+4 align 2
  store v10, v0+8 align 2
  store v6, v0+12 align 2
  ret
fn @red_ops
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.i32 v0 align 2
  v2 = load.i32 v0+4 align 2
  v3 = load.i32 v0+8 align 2
  v4 = load.i32 v0+12 align 2
  v5 = xor.i32 v1, v2
  v6 = xor.i32 v5, v3
  v7 = xor.i32 v6, v4
  v8 = load.i32 v0+16 align 2
  v9 = load.i32 v0+20 align 2
  v10 = load.i32 v0+24 align 2
  v11 = load.i32 v0+28 align 2
  v12 = mul.i32 v8, v9
  v13 = mul.i32 v12, v10
  v14 = mul.i32 v13, v11
  v15 = add.i32 v7, v14
  ret v15
fn @strict_fadd
  sig (ptr) -> f32
b0(v0: ptr):
  v1 = load.f32 v0 align 2
  v2 = load.f32 v0+4 align 2
  v3 = load.f32 v0+8 align 2
  v4 = load.f32 v0+12 align 2
  v5 = fadd.f32 v1, v2
  v6 = fadd.f32 v5, v3
  v7 = fadd.f32 v6, v4
  ret v7
fn @drive
  sig (i8, i32) -> i64
  slot s0 size 32 align 4
  slot s1 size 32 align 4
  slot s2 size 32 align 4
b0(v0: i8, v1: i32):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = slotaddr s2
  v5 = iconst.i32 10
  v6 = iconst.i32 21
  v7 = iconst.i32 33
  v8 = iconst.i32 45
  v9 = iconst.i32 3
  v10 = iconst.i32 5
  v11 = iconst.i32 7
  v12 = iconst.i32 11
  store v5, v2 align 2
  store v6, v2+4 align 2
  store v7, v2+8 align 2
  store v8, v2+12 align 2
  store v9, v2+16 align 2
  store v10, v2+20 align 2
  store v11, v2+24 align 2
  store v12, v2+28 align 2
  store v9, v3 align 2
  store v10, v3+4 align 2
  store v11, v3+8 align 2
  store v12, v3+12 align 2
  call @comm_add(v4, v2, v1) : (ptr, ptr, i32) -> void
  v13 = load.i32 v4 align 2
  v14 = load.i32 v4+4 align 2
  v15 = load.i32 v4+8 align 2
  v16 = load.i32 v4+12 align 2
  call @shl_vec(v4, v2) : (ptr, ptr) -> void
  v17 = load.i32 v4 align 2
  v18 = load.i32 v4+4 align 2
  v19 = load.i32 v4+8 align 2
  v20 = load.i32 v4+12 align 2
  call @sel_vec(v4, v2, v3, v0) : (ptr, ptr, ptr, i8) -> void
  v21 = load.i32 v4 align 2
  v22 = load.i32 v4+4 align 2
  v23 = load.i32 v4+8 align 2
  v24 = load.i32 v4+12 align 2
  call @sub_id(v4, v2, v3) : (ptr, ptr, ptr) -> void
  v25 = load.i32 v4 align 2
  v26 = load.i32 v4+4 align 2
  v27 = load.i32 v4+8 align 2
  v28 = load.i32 v4+12 align 2
  v29 = call.i32 @red_ops(v2) : (ptr) -> i32
  v30 = add.i32 v13, v14
  v31 = add.i32 v30, v15
  v32 = add.i32 v31, v16
  v33 = add.i32 v32, v17
  v34 = add.i32 v33, v18
  v35 = add.i32 v34, v19
  v36 = add.i32 v35, v20
  v37 = add.i32 v36, v21
  v38 = add.i32 v37, v22
  v39 = add.i32 v38, v23
  v40 = add.i32 v39, v24
  v41 = add.i32 v40, v25
  v42 = add.i32 v41, v26
  v43 = add.i32 v42, v27
  v44 = add.i32 v43, v28
  v45 = add.i32 v44, v29
  v46 = sext.i64 v45
  ret v46
)";
    let mut err = String::new();
    let before = lparse::parse(src, &mut err).unwrap();
    let mut after = lparse::parse(src, &mut err).unwrap();
    after.cpu.vector = 16;
    after.vops = VOPS_ALL;
    let none = Vector::<bool>::new();
    lrun::optimize(&mut after, &none, lopt::Config { inline: il::SPEED, loops: VECTOR });
    let mut v = verify::Verifier::new();
    for i in 0..after.syms.len() {
        let s = after.syms[i];
        if s.def != NONE && s.kind == SK_FUNC {
            assert(v.check(&after, after.spell(s.name), &after.bodies[s.def as usize]), v.err.as_str());
        }
    }
    let tc = text_of(&after, "comm_add");
    assert(tc.contains("load.v4i32") && tc.contains("splat.v4i32") && tc.contains("add.v4i32"), tc.as_str());
    let tsh = text_of(&after, "shl_vec");
    assert(tsh.contains("load.v4i32") && tsh.contains("shl.v4i32"), tsh.as_str());
    let tsel = text_of(&after, "sel_vec");
    assert(tsel.contains("load.v4i32") && tsel.contains("select.v4i32"), tsel.as_str());
    let tsub = text_of(&after, "sub_id");
    assert(tsub.contains("load.v4i32") && tsub.contains("sub.v4i32"), tsub.as_str());
    let tred = text_of(&after, "red_ops");
    assert(tred.contains("reduce_xor") && tred.contains("reduce_mul"), tred.as_str());
    let tf = text_of(&after, "strict_fadd");
    assert(!tf.contains("reduce_add"), tf.as_str());
    for flag in [0u64, 1] {
        for k in [0u64, 17, 1000] {
            let args: []u64 = [flag, k];
            same_as(&before, &after, "drive", args);
        }
    }
}

// SLP upgrades: alternating `fadd`/`fsub` (`PK_ALTOP`) in strict IEEE mode (complex f64 mul and f32
// butterfly), alternating integer `add`/`sub`, mixed-sign straight-line reductions (`a - b + c - d`),
// `O_FMA` (`fma.v4f32`), and `O_BITCAST` (`bitcast.v4i32`).
@test
fn slp_alt_addsub_mixed_sign_fma_and_bitcast() {
    let src = M"(lir ptr 8
sym @complex_mul_f64 fn global noinline
sym @alt_addsub_i32 fn global noinline
sym @mixed_red_i32 fn global noinline
sym @fma_pack fn global noinline
sym @bitcast_pack fn global noinline
sym @drive fn global
fn @complex_mul_f64
  sig (ptr, ptr, ptr) -> void
  ref p0 0 noalias
  ref p1 0 noalias
  ref p2 0 noalias
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.f32 v1 align 2
  v4 = load.f32 v1+4 align 2
  v5 = load.f32 v1+8 align 2
  v6 = load.f32 v1+12 align 2
  v7 = load.f32 v2 align 2
  v8 = load.f32 v2+4 align 2
  v9 = load.f32 v2+8 align 2
  v10 = load.f32 v2+12 align 2
  v11 = fsub.f32 v3, v7
  v12 = fadd.f32 v4, v8
  v13 = fsub.f32 v5, v9
  v14 = fadd.f32 v6, v10
  store v11, v0 align 2
  store v12, v0+4 align 2
  store v13, v0+8 align 2
  store v14, v0+12 align 2
  ret
fn @alt_addsub_i32
  sig (ptr, ptr, ptr) -> void
  ref p0 0 noalias
  ref p1 0 noalias
  ref p2 0 noalias
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.i32 v1 align 2
  v4 = load.i32 v1+4 align 2
  v5 = load.i32 v1+8 align 2
  v6 = load.i32 v1+12 align 2
  v7 = load.i32 v2 align 2
  v8 = load.i32 v2+4 align 2
  v9 = load.i32 v2+8 align 2
  v10 = load.i32 v2+12 align 2
  v11 = add.i32 v3, v7
  v12 = sub.i32 v4, v8
  v13 = add.i32 v5, v9
  v14 = sub.i32 v6, v10
  store v11, v0 align 2
  store v12, v0+4 align 2
  store v13, v0+8 align 2
  store v14, v0+12 align 2
  ret
fn @mixed_red_i32
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.i32 v0 align 2
  v2 = load.i32 v0+4 align 2
  v3 = load.i32 v0+8 align 2
  v4 = load.i32 v0+12 align 2
  v5 = sub.i32 v1, v2
  v6 = add.i32 v5, v3
  v7 = sub.i32 v6, v4
  ret v7
fn @fma_pack
  sig (ptr, ptr, ptr, ptr) -> void
  ref p0 0 noalias
  ref p1 0 noalias
  ref p2 0 noalias
  ref p3 0 noalias
b0(v0: ptr, v1: ptr, v2: ptr, v3: ptr):
  v4 = load.f32 v1 align 2
  v5 = load.f32 v1+4 align 2
  v6 = load.f32 v1+8 align 2
  v7 = load.f32 v1+12 align 2
  v8 = load.f32 v2 align 2
  v9 = load.f32 v2+4 align 2
  v10 = load.f32 v2+8 align 2
  v11 = load.f32 v2+12 align 2
  v12 = load.f32 v3 align 2
  v13 = load.f32 v3+4 align 2
  v14 = load.f32 v3+8 align 2
  v15 = load.f32 v3+12 align 2
  v16 = fma.f32 v4, v8, v12
  v17 = fma.f32 v5, v9, v13
  v18 = fma.f32 v6, v10, v14
  v19 = fma.f32 v7, v11, v15
  store v16, v0 align 2
  store v17, v0+4 align 2
  store v18, v0+8 align 2
  store v19, v0+12 align 2
  ret
fn @bitcast_pack
  sig (ptr, ptr) -> void
  ref p0 0 noalias
  ref p1 0 noalias
b0(v0: ptr, v1: ptr):
  v2 = load.f32 v1 align 2
  v3 = load.f32 v1+4 align 2
  v4 = load.f32 v1+8 align 2
  v5 = load.f32 v1+12 align 2
  v6 = bitcast.i32 v2
  v7 = bitcast.i32 v3
  v8 = bitcast.i32 v4
  v9 = bitcast.i32 v5
  v10 = iconst.i32 2147483647
  v11 = and.i32 v6, v10
  v12 = and.i32 v7, v10
  v13 = and.i32 v8, v10
  v14 = and.i32 v9, v10
  store v11, v0 align 2
  store v12, v0+4 align 2
  store v13, v0+8 align 2
  store v14, v0+12 align 2
  ret
fn @drive
  sig (i32) -> i64
  slot s0 size 32 align 8
  slot s1 size 32 align 8
  slot s2 size 32 align 8
  slot s3 size 32 align 8
b0(v0: i32):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = slotaddr s3
  v5 = fconst.f64 0x4008000000000000
  v6 = fconst.f64 0x8000000000000000
  v7 = fconst.f64 0x4014000000000000
  v8 = fconst.f64 0xc000000000000000
  store v5, v1 align 3
  store v6, v1+8 align 3
  store v7, v2 align 3
  store v8, v2+8 align 3
  call @complex_mul_f64(v3, v1, v2) : (ptr, ptr, ptr) -> void
  v9 = load.i64 v3 align 3
  v10 = load.i64 v3+8 align 3
  v11 = iconst.i32 10
  v12 = iconst.i32 20
  v13 = iconst.i32 30
  v14 = iconst.i32 40
  v15 = add.i32 v11, v0
  v16 = add.i32 v12, v0
  v17 = add.i32 v13, v0
  v18 = add.i32 v14, v0
  store v15, v1 align 2
  store v16, v1+4 align 2
  store v17, v1+8 align 2
  store v18, v1+12 align 2
  store v11, v2 align 2
  store v12, v2+4 align 2
  store v13, v2+8 align 2
  store v14, v2+12 align 2
  call @alt_addsub_i32(v3, v1, v2) : (ptr, ptr, ptr) -> void
  v19 = call.i32 @mixed_red_i32(v1) : (ptr) -> i32
  v20 = load.i32 v3 align 2
  v21 = load.i32 v3+4 align 2
  v22 = load.i32 v3+8 align 2
  v23 = load.i32 v3+12 align 2
  v24 = sitofp.f32 v15
  v25 = sitofp.f32 v16
  v26 = sitofp.f32 v17
  v27 = sitofp.f32 v18
  store v24, v1 align 2
  store v25, v1+4 align 2
  store v26, v1+8 align 2
  store v27, v1+12 align 2
  store v24, v2 align 2
  store v25, v2+4 align 2
  store v26, v2+8 align 2
  store v27, v2+12 align 2
  store v24, v3 align 2
  store v25, v3+4 align 2
  store v26, v3+8 align 2
  store v27, v3+12 align 2
  call @fma_pack(v4, v1, v2, v3) : (ptr, ptr, ptr, ptr) -> void
  call @bitcast_pack(v3, v4) : (ptr, ptr) -> void
  v28 = load.i32 v3 align 2
  v29 = load.i32 v3+12 align 2
  v30 = add.i32 v19, v20
  v31 = add.i32 v30, v21
  v32 = add.i32 v31, v22
  v33 = add.i32 v32, v23
  v34 = add.i32 v33, v28
  v35 = add.i32 v34, v29
  v36 = sext.i64 v35
  v37 = xor.i64 v9, v10
  v38 = xor.i64 v37, v36
  ret v38
)";
    let (b, a) = optimized_with(src, VECTOR, 16, VOPS_ALL, 4, false);
    let tcm = text_of(&a, "complex_mul_f64");
    assert(tcm.contains("load.v4f32") && tcm.contains("fadd.v4f32") && tcm.contains("xor.v4i32"), tcm.as_str());
    let tas = text_of(&a, "alt_addsub_i32");
    assert(tas.contains("load.v4i32") && tas.contains("xor.v4i32") && tas.contains("add.v4i32"), tas.as_str());
    let tmr = text_of(&a, "mixed_red_i32");
    assert(tmr.contains("load.v4i32") && tmr.contains("reduce_add"), tmr.as_str());
    let tfm = text_of(&a, "fma_pack");
    assert(tfm.contains("vop.fma.v4f32"), tfm.as_str());
    let tbc = text_of(&a, "bitcast_pack");
    assert(tbc.contains("bitcast.v4i32") && tbc.contains("and.v4i32"), tbc.as_str());
    for k in [0u64, 7, 1000] {
        let args: []u64 = [k];
        same_as(&b, &a, "drive", args);
    }
}

// `schedule_fp_chains` hoists independent `fdiv`/`fsqrt` chains ahead of scalar consumers so SLP
// `fdiv_seeds` packs them into `v2f64` with register `vinsert` gathers (no stack slot) and
// `extract_lanes` scalar extracts; coupled store groups sharing computed `(vx, vy)` intermediates
// also batch-pack together cleanly.
@test
fn slp_packs_independent_fdiv_fsqrt_and_coupled_stores() {
    let src = M"(lir ptr 8
sym @div_pair fn global
sym @coupled_stores fn global
sym @run_coupled fn global
fn @div_pair
  sig (f64, f64, f64, f64, f64) -> f64
b0(v0: f64, v1: f64, v2: f64, v3: f64, v4: f64):
  v5 = fmul.f64 v1, v1
  v6 = fmul.f64 v2, v2
  v7 = fadd.f64 v5, v6
  v8 = fsqrt.f64 v7
  v9 = fmul.f64 v7, v8
  v10 = fdiv.f64 v0, v9
  v11 = fmul.f64 v1, v10
  v12 = fmul.f64 v2, v10
  v13 = fadd.f64 v11, v12
  v14 = fmul.f64 v3, v3
  v15 = fmul.f64 v4, v4
  v16 = fadd.f64 v14, v15
  v17 = fsqrt.f64 v16
  v18 = fmul.f64 v16, v17
  v19 = fdiv.f64 v0, v18
  v20 = fmul.f64 v3, v19
  v21 = fmul.f64 v4, v19
  v22 = fadd.f64 v20, v21
  v23 = fadd.f64 v13, v22
  ret v23
fn @coupled_stores
  sig (ptr, f64, f64, f64) -> void
b0(v0: ptr, v1: f64, v2: f64, v3: f64):
  v4 = load.f64 v0 align 3
  v5 = load.f64 v0+8 align 3
  v6 = load.f64 v0+16 align 3
  v7 = load.f64 v0+24 align 3
  v8 = fmul.f64 v4, v2
  v9 = fmul.f64 v5, v2
  v10 = fsub.f64 v6, v8
  v11 = fsub.f64 v7, v9
  v12 = fmul.f64 v4, v3
  v13 = fmul.f64 v5, v3
  v14 = fadd.f64 v10, v12
  v15 = fadd.f64 v11, v13
  store v14, v0+16 align 3
  store v15, v0+24 align 3
  v16 = fmul.f64 v1, v14
  v17 = fmul.f64 v1, v15
  v18 = fadd.f64 v4, v16
  v19 = fadd.f64 v5, v17
  store v18, v0 align 3
  store v19, v0+8 align 3
  ret
fn @run_coupled
  sig (f64, f64, f64, f64, f64, f64) -> f64
  slot s0 size 32 align 3
b0(v0: f64, v1: f64, v2: f64, v3: f64, v4: f64, v5: f64):
  v6 = slotaddr s0
  store v0, v6 align 3
  store v1, v6+8 align 3
  store v2, v6+16 align 3
  store v3, v6+24 align 3
  call @coupled_stores(v6, v4, v5, v4) : (ptr, f64, f64, f64) -> void
  v7 = load.f64 v6 align 3
  v8 = load.f64 v6+8 align 3
  v9 = load.f64 v6+16 align 3
  v10 = load.f64 v6+24 align 3
  v11 = fadd.f64 v7, v8
  v12 = fadd.f64 v9, v10
  v13 = fadd.f64 v11, v12
  ret v13
)";
    let (b, a) = optimized(src, VECTOR);
    let td = text_of(&a, "div_pair");
    assert(td.contains("fsqrt.v2f64") && td.contains("fdiv.v2f64"), td.as_str());
    assert(!td.contains("fsqrt.f64") && !td.contains("fdiv.f64"), td.as_str());
    assert(!td.contains("slot s"), td.as_str());
    let d_args: []u64 = [0.01f64.to_bits(), 3.0f64.to_bits(), 4.0f64.to_bits(), 5.0f64.to_bits(), 12.0f64.to_bits()];
    same_as(&b, &a, "div_pair", d_args);
    let tc = text_of(&a, "coupled_stores");
    assert(count(&tc, "load.v2f64") == 2 && !tc.contains("load.f64"), tc.as_str());
    assert(count(&tc, "store ") == 2, tc.as_str());
    let c_args: []u64 = [
        1.5f64.to_bits(),
        (-2.25f64).to_bits(),
        0.5f64.to_bits(),
        1.25f64.to_bits(),
        0.01f64.to_bits(),
        0.25f64.to_bits(),
    ];
    same_as(&b, &a, "run_coupled", c_args);
}

// loads (`SIMD_LOAD_MASKED_PTR`), stride-3 on `vmax > 16`, mixed lane widths (`hi > 2*lo`) on `vmax = 64`,
// and exact `i64 -> f32` conversion on `vmax = 64`.
@test
fn loop_vectorizer_gather_scatter_predicated_load_stride3_mixed_and_i64_f32() {
    let src = M"(lir ptr 8
sym @gath fn global noinline
sym @scat fn global noinline
sym @cond_ld fn global noinline
sym @rgb3 fn global noinline
sym @mixed fn global noinline
sym @i64f32 fn global noinline
sym @drive fn global
fn @gath
  sig (ptr, ptr, ptr, i64) -> void
  ref p0 0 noalias
  ref p1 0 noalias
  ref p2 0 noalias
b0(v0: ptr, v1: ptr, v2: ptr, v3: i64):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  jmp b1(v4)
b1(v6: i64):
  v7 = icmp.ult v6, v3
  br v7, b2, b3
b2:
  v8 = ptradd v1, v6 * 4
  v9 = load.i32 v8 align 2
  v10 = zext.i64 v9
  v11 = ptradd v0, v10 * 4
  v12 = load.i32 v11 align 2
  v13 = ptradd v2, v6 * 4
  store v12, v13 align 2
  v14 = add.i64 v6, v5
  jmp b1(v14)
b3:
  ret
fn @scat
  sig (ptr, ptr, ptr, i64) -> void
  ref p0 0 noalias
  ref p1 0 noalias
  ref p2 0 noalias
b0(v0: ptr, v1: ptr, v2: ptr, v3: i64):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  jmp b1(v4)
b1(v6: i64):
  v7 = icmp.ult v6, v3
  br v7, b2, b3
b2:
  v8 = ptradd v1, v6 * 4
  v9 = load.i32 v8 align 2
  v10 = zext.i64 v9
  v11 = ptradd v0, v6 * 4
  v12 = load.i32 v11 align 2
  v13 = ptradd v2, v10 * 4
  store v12, v13 align 2
  v14 = add.i64 v6, v5
  jmp b1(v14)
b3:
  ret
fn @cond_ld
  sig (ptr, ptr, i64) -> i32
  ref p0 0 noalias
  ref p1 0 noalias
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 0
  jmp b1(v3, v5)
b1(v6: i64, v7: i32):
  v8 = icmp.ult v6, v2
  br v8, b2, b5
b2:
  v9 = ptradd v0, v6 * 4
  v10 = load.i32 v9 align 2
  v11 = icmp.ne v10, v5
  br v11, b3, b4(v7)
b3:
  v12 = ptradd v1, v6 * 4
  v13 = load.i32 v12 align 2
  v14 = add.i32 v7, v13
  jmp b4(v14)
b4(v15: i32):
  v16 = add.i64 v6, v4
  jmp b1(v16, v15)
b5:
  ret v7
fn @rgb3
  sig (ptr, ptr, i64) -> void
  ref p0 0 noalias
  ref p1 0 noalias
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 3
  v6 = iconst.i32 5
  v7 = iconst.i32 7
  jmp b1(v3)
b1(v8: i64):
  v9 = icmp.ult v8, v2
  br v9, b2, b3
b2:
  v10 = ptradd v0, v8 * 12
  v11 = load.i32 v10 align 2
  v12 = load.i32 v10+4 align 2
  v13 = load.i32 v10+8 align 2
  v14 = mul.i32 v11, v5
  v15 = mul.i32 v12, v6
  v16 = mul.i32 v13, v7
  v17 = add.i32 v14, v15
  v18 = add.i32 v17, v16
  v19 = xor.i32 v18, v11
  v20 = mul.i32 v12, v7
  v21 = add.i32 v20, v14
  v22 = xor.i32 v21, v13
  v23 = mul.i32 v13, v5
  v24 = add.i32 v23, v15
  v25 = xor.i32 v24, v12
  v26 = add.i32 v19, v22
  v27 = add.i32 v22, v25
  v28 = add.i32 v25, v19
  v29 = ptradd v1, v8 * 12
  store v26, v29 align 2
  store v27, v29+4 align 2
  store v28, v29+8 align 2
  v30 = add.i64 v8, v4
  jmp b1(v30)
b3:
  ret
fn @mixed
  sig (ptr, ptr, i64) -> void
  ref p0 0 noalias
  ref p1 0 noalias
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 11
  jmp b1(v3)
b1(v6: i64):
  v7 = icmp.ult v6, v2
  br v7, b2, b3
b2:
  v8 = ptradd v0, v6 * 1
  v9 = load.i8 v8 align 0
  v10 = zext.i32 v9
  v11 = add.i32 v10, v5
  v12 = ptradd v1, v6 * 4
  store v11, v12 align 2
  v13 = add.i64 v6, v4
  jmp b1(v13)
b3:
  ret
fn @i64f32
  sig (ptr, ptr, i64) -> void
  ref p0 0 noalias
  ref p1 0 noalias
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3)
b1(v5: i64):
  v6 = icmp.ult v5, v2
  br v6, b2, b3
b2:
  v7 = ptradd v0, v5 * 8
  v8 = load.i64 v7 align 3
  v9 = sitofp.f32 v8
  v10 = ptradd v1, v5 * 4
  store v9, v10 align 2
  v11 = add.i64 v5, v4
  jmp b1(v11)
b3:
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 256 align 3
  slot s1 size 256 align 3
  slot s2 size 256 align 3
  slot s3 size 384 align 3
  slot s4 size 384 align 3
  slot s5 size 256 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = slotaddr s3
  v5 = slotaddr s4
  v6 = slotaddr s5
  v7 = iconst.i64 0
  v8 = iconst.i64 1
  v9 = iconst.i64 32
  v10 = iconst.i32 31
  v11 = iconst.i32 7
  v12 = iconst.i32 1
  jmp b1(v7)
b1(v13: i64):
  v14 = icmp.ult v13, v9
  br v14, b2, b3
b2:
  v15 = trunc.i32 v13
  v16 = mul.i32 v15, v11
  v17 = and.i32 v16, v10
  v18 = ptradd v1, v13 * 4
  store v17, v18 align 2
  v19 = and.i32 v15, v12
  v20 = ptradd v2, v13 * 4
  store v19, v20 align 2
  v21 = ptradd v3, v13 * 4
  store v15, v21 align 2
  v22 = ptradd v4, v13 * 12
  store v15, v22 align 2
  store v16, v22+4 align 2
  store v17, v22+8 align 2
  v23 = ptradd v5, v13 * 8
  store v13, v23 align 3
  v24 = ptradd v6, v13 * 4
  store v15, v24 align 2
  v25 = add.i64 v13, v8
  jmp b1(v25)
b3:
  call @gath(v3, v1, v6, v0) : (ptr, ptr, ptr, i64) -> void
  call @scat(v6, v1, v3, v0) : (ptr, ptr, ptr, i64) -> void
  v26 = call.i32 @cond_ld(v2, v3, v0) : (ptr, ptr, i64) -> i32
  call @rgb3(v4, v5, v0) : (ptr, ptr, i64) -> void
  call @mixed(v1, v6, v0) : (ptr, ptr, i64) -> void
  call @i64f32(v5, v3, v0) : (ptr, ptr, i64) -> void
  v27 = sext.i64 v26
  jmp b4(v7, v27)
b4(v28: i64, v29: i64):
  v30 = icmp.ult v28, v0
  br v30, b5, b6
b5:
  v31 = ptradd v6, v28 * 4
  v32 = load.i32 v31 align 2
  v33 = sext.i64 v32
  v34 = ptradd v3, v28 * 4
  v35 = load.i32 v34 align 2
  v36 = sext.i64 v35
  v37 = ptradd v5, v28 * 8
  v38 = load.i64 v37 align 3
  v39 = xor.i64 v29, v33
  v40 = xor.i64 v39, v36
  v41 = xor.i64 v40, v38
  v42 = add.i64 v28, v8
  jmp b4(v42, v41)
b6:
  ret v29
)";
    let (b, a32) = optimized_for(src, VECTOR, 32, VOPS_ALL);
    let (_, a64) = optimized_for(src, VECTOR, 64, VOPS_ALL);
    let tg64 = text_of(&a64, "gath");
    assert(tg64.contains("vop.gather_unchecked"), tg64.as_str());
    let tc32 = text_of(&a32, "cond_ld");
    assert(tc32.contains("vop.load_masked_ptr"), tc32.as_str());
    let tr32 = text_of(&a32, "rgb3");
    assert(tr32.contains("add.v4i32"), tr32.as_str());
    let ts64 = text_of(&a64, "scat");
    assert(ts64.contains("vop.scatter.unchecked"), ts64.as_str());
    let tm64 = text_of(&a64, "mixed");
    assert(tm64.contains("zext.v16i32"), tm64.as_str());
    let tf64 = text_of(&a64, "i64f32");
    assert(tf64.contains("sitofp.v8f32") || tf64.contains("sitofp.v16f32"), tf64.as_str());
    for n in [0u64, 1, 3, 4, 7, 8, 15, 16, 23, 32] {
        let args: []u64 = [n];
        same_as(&b, &a32, "drive", args);
        same_as(&b, &a64, "drive", args);
    }
}

// conversion op packing (`sitofp`), integer `min`/`max` reduction seeds, and 32B `perm_ok`.
@test
fn slp_narrow_ints_reg_gather_conversions_minmax_red_and_wide_perm() {
    let src = M"(lir ptr 8
sym @pack_i16 fn global noinline
sym @reg_gath fn global noinline
sym @conv_pack fn global noinline
sym @smin_red fn global noinline
sym @perm32 fn global noinline
sym @drive fn global
fn @pack_i16
  sig (ptr, ptr, ptr) -> void
  ref p0 0 noalias
  ref p1 0 noalias
  ref p2 0 noalias
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = iconst.i16 2
  v4 = load.i16 v1 align 1
  v5 = load.i16 v1+2 align 1
  v6 = load.i16 v1+4 align 1
  v7 = load.i16 v1+6 align 1
  v8 = load.i16 v1+8 align 1
  v9 = load.i16 v1+10 align 1
  v10 = load.i16 v1+12 align 1
  v11 = load.i16 v1+14 align 1
  v12 = load.i16 v2 align 1
  v13 = load.i16 v2+2 align 1
  v14 = load.i16 v2+4 align 1
  v15 = load.i16 v2+6 align 1
  v16 = load.i16 v2+8 align 1
  v17 = load.i16 v2+10 align 1
  v18 = load.i16 v2+12 align 1
  v19 = load.i16 v2+14 align 1
  v20 = mul.i16 v4, v12
  v21 = mul.i16 v5, v13
  v22 = mul.i16 v6, v14
  v23 = mul.i16 v7, v15
  v24 = mul.i16 v8, v16
  v25 = mul.i16 v9, v17
  v26 = mul.i16 v10, v18
  v27 = mul.i16 v11, v19
  v28 = shl.i16 v20, v3
  v29 = shl.i16 v21, v3
  v30 = shl.i16 v22, v3
  v31 = shl.i16 v23, v3
  v32 = shl.i16 v24, v3
  v33 = shl.i16 v25, v3
  v34 = shl.i16 v26, v3
  v35 = shl.i16 v27, v3
  store v28, v0 align 1
  store v29, v0+2 align 1
  store v30, v0+4 align 1
  store v31, v0+6 align 1
  store v32, v0+8 align 1
  store v33, v0+10 align 1
  store v34, v0+12 align 1
  store v35, v0+14 align 1
  ret
fn @reg_gath
  sig (ptr, ptr, f32, f32, f32, f32) -> void
  ref p0 0 noalias
  ref p1 0 noalias
b0(v0: ptr, v1: ptr, v2: f32, v3: f32, v4: f32, v5: f32):
  v6 = load.f32 v1 align 2
  v7 = load.f32 v1+4 align 2
  v8 = load.f32 v1+8 align 2
  v9 = load.f32 v1+12 align 2
  v10 = fmul.f32 v6, v2
  v11 = fmul.f32 v7, v3
  v12 = fmul.f32 v8, v4
  v13 = fmul.f32 v9, v5
  v14 = fadd.f32 v10, v6
  v15 = fadd.f32 v11, v7
  v16 = fadd.f32 v12, v8
  v17 = fadd.f32 v13, v9
  store v14, v0 align 2
  store v15, v0+4 align 2
  store v16, v0+8 align 2
  store v17, v0+12 align 2
  ret
fn @conv_pack
  sig (ptr, ptr) -> void
  ref p0 0 noalias
  ref p1 0 noalias
b0(v0: ptr, v1: ptr):
  v2 = load.i32 v1 align 2
  v3 = load.i32 v1+4 align 2
  v4 = load.i32 v1+8 align 2
  v5 = load.i32 v1+12 align 2
  v6 = sitofp.f32 v2
  v7 = sitofp.f32 v3
  v8 = sitofp.f32 v4
  v9 = sitofp.f32 v5
  v10 = fadd.f32 v6, v6
  v11 = fadd.f32 v7, v7
  v12 = fadd.f32 v8, v8
  v13 = fadd.f32 v9, v9
  store v10, v0 align 2
  store v11, v0+4 align 2
  store v12, v0+8 align 2
  store v13, v0+12 align 2
  ret
fn @smin_red
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.i32 v0 align 2
  v2 = load.i32 v0+4 align 2
  v3 = load.i32 v0+8 align 2
  v4 = load.i32 v0+12 align 2
  v5 = icmp.slt v1, v2
  v6 = select.i32 v5, v1, v2
  v7 = icmp.slt v6, v3
  v8 = select.i32 v7, v6, v3
  v9 = icmp.slt v8, v4
  v10 = select.i32 v9, v8, v4
  ret v10
fn @perm32
  sig (ptr, ptr, ptr) -> void
  ref p0 0 noalias
  ref p1 0 noalias
  ref p2 0 noalias
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.i32 v1 align 2
  v4 = load.i32 v1+4 align 2
  v5 = load.i32 v1+8 align 2
  v6 = load.i32 v1+12 align 2
  v7 = load.i32 v1+16 align 2
  v8 = load.i32 v1+20 align 2
  v9 = load.i32 v1+24 align 2
  v10 = load.i32 v1+28 align 2
  v11 = load.i32 v2 align 2
  v12 = load.i32 v2+4 align 2
  v13 = load.i32 v2+8 align 2
  v14 = load.i32 v2+12 align 2
  v15 = load.i32 v2+16 align 2
  v16 = load.i32 v2+20 align 2
  v17 = load.i32 v2+24 align 2
  v18 = load.i32 v2+28 align 2
  v19 = add.i32 v3, v18
  v20 = add.i32 v4, v17
  v21 = add.i32 v5, v16
  v22 = add.i32 v6, v15
  v23 = add.i32 v7, v14
  v24 = add.i32 v8, v13
  v25 = add.i32 v9, v12
  v26 = add.i32 v10, v11
  store v19, v0 align 2
  store v20, v0+4 align 2
  store v21, v0+8 align 2
  store v22, v0+12 align 2
  store v23, v0+16 align 2
  store v24, v0+20 align 2
  store v25, v0+24 align 2
  store v26, v0+28 align 2
  ret
fn @drive
  sig (i32) -> i64
  slot s0 size 32 align 4
  slot s1 size 32 align 4
  slot s2 size 32 align 4
b0(v0: i32):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = iconst.i32 7
  v5 = add.i32 v0, v4
  v6 = sub.i32 v0, v4
  v7 = mul.i32 v0, v4
  store v0, v1 align 2
  store v5, v1+4 align 2
  store v6, v1+8 align 2
  store v7, v1+12 align 2
  store v5, v1+16 align 2
  store v6, v1+20 align 2
  store v7, v1+24 align 2
  store v0, v1+28 align 2
  store v7, v2 align 2
  store v6, v2+4 align 2
  store v5, v2+8 align 2
  store v0, v2+12 align 2
  store v0, v2+16 align 2
  store v5, v2+20 align 2
  store v6, v2+24 align 2
  store v7, v2+28 align 2
  call @pack_i16(v3, v1, v2) : (ptr, ptr, ptr) -> void
  v8 = load.i32 v3 align 2
  call @conv_pack(v3, v1) : (ptr, ptr) -> void
  v9 = fconst.f32 0x3f800000
  v10 = fconst.f32 0x40000000
  v11 = fconst.f32 0x40400000
  v12 = fconst.f32 0x40800000
  call @reg_gath(v2, v3, v9, v10, v11, v12) : (ptr, ptr, f32, f32, f32, f32) -> void
  v13 = load.i32 v2+8 align 2
  v14 = call.i32 @smin_red(v1) : (ptr) -> i32
  call @perm32(v3, v1, v2) : (ptr, ptr, ptr) -> void
  v15 = load.i32 v3+4 align 2
  v16 = xor.i32 v8, v13
  v17 = xor.i32 v16, v14
  v18 = xor.i32 v17, v15
  v19 = sext.i64 v18
  ret v19
)";
    let (b, a16) = optimized_for(src, VECTOR, 16, VOPS_ALL);
    let (_, a32) = optimized_for(src, VECTOR, 32, VOPS_ALL);
    let t16 = text_of(&a16, "pack_i16");
    assert(t16.contains("mul.v8i16") && t16.contains("shl.v8i16"), t16.as_str());
    let tg = text_of(&a16, "reg_gath");
    assert(tg.contains("splat.v4f32") && tg.contains("vinsert") && !tg.contains("slot "), tg.as_str());
    let tc = text_of(&a16, "conv_pack");
    assert(tc.contains("sitofp.v4f32"), tc.as_str());
    let tm = text_of(&a16, "smin_red");
    assert(tm.contains("vop.reduce_min.s.i32"), tm.as_str());
    let tp = text_of(&a32, "perm32");
    assert(tp.contains("add.v8i32") && tp.contains("vop.swizzle.v8i32"), tp.as_str());
    for x in [0u64, 1, 5, 42, 0xFFFFFFF0u64] {
        let args: []u64 = [x];
        same_as(&b, &a16, "drive", args);
        same_as(&b, &a32, "drive", args);
    }
}
