// LIR early-exit loop vectorization, scans/recurrences/carry-forward,
// cross-loop fusion, store-forwarding, and soundness guard tests.
import tests::codegen::lir_loops_test::helpers as *;
import lir::ir as *;
import lir::eval as leval;
import lir::loops as lu;

// A filter (a store at a running index `k`, checked against the output's length, when a lane comparison
// holds) runs 16 bytes of lanes a step (`loops` `compress_loop`): the comparison's bits pick a table row
// whose byte shuffle packs the active lanes (`swizzle_or_zero`), stored over the old lanes. Each case gives
// the evaluator's values: an output long enough, exactly long enough and too short (the loop's own check
// panics), in place, ahead of the input by one element (the vector loop does not run), behind it, the store
// on the failing side, and lanes of 8 bytes.
@test
fn a_filter_packs_its_lanes_a_vector_at_a_time() {
    let src = M"(lir ptr 8
sym @filt fn global noinline
sym @filt_le fn global noinline
sym @filt64 fn global noinline
sym @drive fn global
sym @x data global
fn @filt
  sig (ptr, i64, f32, ptr, i64) -> i64
b0(v0: ptr, v1: i64, v2: f32, v3: ptr, v4: i64):
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  jmp b1(v5, v5)
b1(v7: i64, v8: i64):
  v9 = icmp.ult v7, v1
  br v9, b3, b2
b2:
  ret v8
b3:
  v10 = ptradd v0, v7 * 4 inbounds
  v11 = load.f32 v10 align 2
  v12 = fcmp.ogt v11, v2
  br v12, b4, b7(v8)
b4:
  v13 = icmp.uge v8, v4
  br v13, b6, b5
b5:
  v14 = ptradd v3, v8 * 4 inbounds
  store v11, v14 align 2
  v15 = add.i64 v8, v6
  jmp b7(v15)
b6: cold
  panic "index out of bounds"
b7(v16: i64):
  v17 = add.i64 v7, v6
  jmp b1(v17, v16)
fn @filt_le
  sig (ptr, i64, f32, ptr, i64) -> i64
b0(v0: ptr, v1: i64, v2: f32, v3: ptr, v4: i64):
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  jmp b1(v5, v5)
b1(v7: i64, v8: i64):
  v9 = icmp.ult v7, v1
  br v9, b3, b2
b2:
  ret v8
b3:
  v10 = ptradd v0, v7 * 4 inbounds
  v11 = load.f32 v10 align 2
  v12 = fmul.f32 v11, v2
  v13 = fcmp.ogt v11, v2
  br v13, b7(v8), b4
b4:
  v14 = icmp.uge v8, v4
  br v14, b6, b5
b5:
  v15 = ptradd v3, v8 * 4 inbounds
  store v12, v15 align 2
  v16 = add.i64 v8, v6
  jmp b7(v16)
b6: cold
  panic "index out of bounds"
b7(v17: i64):
  v18 = add.i64 v7, v6
  jmp b1(v18, v17)
fn @filt64
  sig (ptr, i64, i64, ptr, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64, v3: ptr, v4: i64):
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  jmp b1(v5, v5)
b1(v7: i64, v8: i64):
  v9 = icmp.ult v7, v1
  br v9, b3, b2
b2:
  ret v8
b3:
  v10 = ptradd v0, v7 * 8 inbounds
  v11 = load.i64 v10 align 3
  v12 = icmp.slt v11, v2
  br v12, b4, b7(v8)
b4:
  v13 = icmp.uge v8, v4
  br v13, b6, b5
b5:
  v14 = ptradd v3, v8 * 8 inbounds
  store v11, v14 align 3
  v15 = add.i64 v8, v6
  jmp b7(v15)
b6: cold
  panic "index out of bounds"
b7(v16: i64):
  v17 = add.i64 v7, v6
  jmp b1(v17, v16)
fn @drive
  sig (i64, i64, i64) -> i64
  slot s0 size 256 align 4
  slot s1 size 256 align 4
b0(v0: i64, v1: i64, v2: i64):
  v3 = slotaddr s0
  v4 = slotaddr s1
  v5 = symaddr @x
  v6 = iconst.i64 0
  v7 = iconst.i64 1
  v8 = iconst.i64 64
  v9 = iconst.i32 -1082130432
  jmp b1(v6)
b1(v10: i64):
  v11 = ptradd v5, v10 * 4
  v12 = load.i32 v11 align 2
  v13 = ptradd v3, v10 * 4
  store v12, v13 align 2
  v14 = ptradd v4, v10 * 4
  store v9, v14 align 2
  v15 = add.i64 v10, v7
  v16 = icmp.ult v15, v8
  br v16, b1(v15), b2
b2:
  v17 = fconst.f32 0x42480000
  v18 = ptradd v3, v7 * 4
  v19 = iconst.i64 2
  v20 = iconst.i64 3
  v21 = iconst.i64 4
  v22 = iconst.i64 5
  switch v2 [0 -> b3, 1 -> b4, 2 -> b5, 3 -> b6, 4 -> b7, 5 -> b8] else b8
b3:
  v23 = call.i64 @filt(v3, v0, v17, v4, v1) : (ptr, i64, f32, ptr, i64) -> i64
  jmp b9(v23)
b4:
  v24 = call.i64 @filt(v3, v0, v17, v3, v1) : (ptr, i64, f32, ptr, i64) -> i64
  jmp b9(v24)
b5:
  v25 = call.i64 @filt(v3, v0, v17, v18, v1) : (ptr, i64, f32, ptr, i64) -> i64
  jmp b9(v25)
b6:
  v26 = call.i64 @filt_le(v3, v0, v17, v4, v1) : (ptr, i64, f32, ptr, i64) -> i64
  jmp b9(v26)
b7:
  v27 = iconst.i64 4755801206503243776
  v28 = call.i64 @filt64(v3, v0, v27, v4, v1) : (ptr, i64, i64, ptr, i64) -> i64
  jmp b9(v28)
b8:
  v29 = call.i64 @filt(v18, v0, v17, v3, v1) : (ptr, i64, f32, ptr, i64) -> i64
  jmp b9(v29)
b9(v30: i64):
  v31 = iconst.i64 31
  jmp b10(v6, v30)
b10(v32: i64, v33: i64):
  v34 = ptradd v3, v32 * 4
  v35 = load.i32 v34 align 2
  v36 = ptradd v4, v32 * 4
  v37 = load.i32 v36 align 2
  v38 = zext.i64 v35
  v39 = zext.i64 v37
  v40 = mul.i64 v33, v31
  v41 = add.i64 v40, v38
  v42 = mul.i64 v41, v31
  v43 = add.i64 v42, v39
  v44 = add.i64 v32, v7
  v45 = icmp.ult v44, v8
  br v45, b10(v44, v43), b11
b11:
  ret v43
data @x size 256 align 4 bytes 0000000000001442000094420000204100003c420000a8420000a041000064420000bc420000c07f00008642000040400000204200009a4200005041000048420000ae420000b841000070420000c2420000008000008c420000c04000002c420000a04200008041000054420000b4420000d04100007c420000c842000010420000924200001041000038420000a64200009841000060420000ba420000e841000084420000004000001c420000984200004041000044420000ac420000b04100006c420000c0420000004200008a420000a0400000284200009e4200007041000050420000b2420000c841000078420000c64200000c420000904200000041
)";
    let (b, a) = optimized_with(src, VECTOR, 16, VOPS_ALL, 4, false);
    for f in ["filt", "filt_le", "filt64"] {
        let t = text_of(&a, f);
        assert(t.contains("swizzle_or_zero.v16i8"), t.as_str());
    }
    // (n, len, mode): every mode at full lengths, outputs of the exact count and one short, short inputs.
    let cases: [(u64, u64, u64); 16] = [
        (64, 64, 0),
        (64, 64, 1),
        (64, 63, 2),
        (64, 64, 3),
        (32, 32, 4),
        (63, 64, 5),
        (64, 31, 0),
        (64, 30, 0),
        (61, 64, 0),
        (7, 64, 0),
        (0, 64, 0),
        (64, 33, 3),
        (64, 32, 3),
        (32, 14, 4),
        (32, 13, 4),
        (5, 64, 3),
    ];
    for q in 0..16usize {
        let (n, len, mode) = unsafe cases[q];
        let args: []u64 = [n, len, mode];
        let mut e = leval::Eval::new(&b);
        let o = e.run(b.find_symbol("drive"), args);
        same_outcome(&b, &a, "drive", args, o.value, o.kind != leval::EV_OK);
    }
}

// A loop that may leave early over the elements of a slice it counts to (`i < len` of the same slice)
// vectorizes: a vector iteration tests every lane, and when one would leave hands its iterations to the
// loop, which leaves at the first. A sum taken until then hands over the sum before that iteration. Each
// place of the element sought (first, in a later vector, in the rest, none) runs as before.
@test
fn an_early_exit_vectorizes() {
    let src = M"(lir ptr 8
sym @find fn global noinline
sym @upto fn global noinline
sym @drive fn global
fn @find
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0, i8) -> i64
b0(v0: ptr, v1: i8):
  v2 = load.ptr v0 align 3
  v3 = load.i64 v0+8 align 3
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  jmp b1(v4)
b1(v6: i64):
  v7 = icmp.ult v6, v3
  br v7, b2, b4
b2:
  v8 = ptradd v2, v6 * 1
  v9 = load.i8 v8 align 0
  v10 = icmp.eq v9, v1
  br v10, b5, b3
b3:
  v11 = add.i64 v6, v5
  jmp b1(v11)
b4:
  ret v3
b5:
  ret v6
fn @upto
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0) -> i64
b0(v0: ptr):
  v1 = load.ptr v0 align 3
  v2 = load.i64 v0+8 align 3
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 0
  jmp b1(v3, v3)
b1(v6: i64, v7: i64):
  v8 = icmp.ult v6, v2
  br v8, b2, b4(v7)
b2:
  v9 = ptradd v1, v6 * 4
  v10 = load.i32 v9 align 2
  v11 = icmp.slt v10, v5
  br v11, b4(v7), b3
b3:
  v12 = sext.i64 v10
  v13 = add.i64 v7, v12
  v14 = add.i64 v6, v4
  jmp b1(v14, v13)
b4(v15: i64):
  ret v15
fn @drive
  sig (i64, i64) -> i64
  slot s0 size 64 align 3
  slot s1 size 256 align 3
  slot s2 size 16 align 3
  slot s3 size 16 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = slotaddr s2
  v5 = slotaddr s3
  v6 = iconst.i64 0
  v7 = iconst.i64 1
  jmp b1(v6)
b1(v8: i64):
  v9 = iconst.i64 64
  v10 = icmp.ult v8, v9
  br v10, b2, b3
b2:
  v11 = trunc.i8 v8
  v12 = ptradd v2, v8 * 1
  store v11, v12 align 0
  v13 = trunc.i32 v8
  v14 = ptradd v3, v8 * 4
  store v13, v14 align 2
  v15 = add.i64 v8, v7
  jmp b1(v15)
b3:
  v16 = ptradd v3, v1 * 4
  v17 = iconst.i32 -1
  store v17, v16 align 2
  store v2, v4 align 3
  store v0, v4+8 align 3
  store v3, v5 align 3
  store v0, v5+8 align 3
  v18 = trunc.i8 v1
  v19 = call.i64 @find(v4, v18) : (ptr, i8) -> i64
  v20 = call.i64 @upto(v5) : (ptr) -> i64
  v21 = iconst.i64 20
  v22 = shl.i64 v19, v21
  v23 = add.i64 v22, v20
  ret v23
)";
    let (b, a) = optimized_for(src, VECTOR, 16, VOPS_ALL);
    let f = text_of(&a, "find");
    assert(f.contains("vcmp.eq.v16i8") && f.contains("reduce_or"), f.as_str());
    let u = text_of(&a, "upto");
    assert(u.contains("vcmp.slt.v4i32") && u.contains("vsumw.v2i64"), u.as_str());
    let lens: [u64; 5] = [0, 5, 16, 40, 64];
    let at: [u64; 6] = [0, 3, 17, 33, 50, 63];
    for k in 0..5usize {
        for j in 0..6usize {
            let args: []u64 = [unsafe lens[k], unsafe at[j]];
            same_as(&b, &a, "drive", args);
        }
    }
}

// A choice between two pointers' elements, `out[i] = if x[i] > t { p[i] } else { q[i] }`, through pointers
// and a count, no slices: the loop may never read one pointer's elements, so each vector copy reads the
// aligned block of a side's elements when a lane picks that side, else a slot of its own (`lcl`); the guard
// checks both blocks' alignment, and a misaligned start runs the scalar loop. Each start, count and bound
// writes as before.
@test
fn a_choice_of_two_pointers_elements_reads_aligned_blocks() {
    let src = M"(lir ptr 8
sym @mix fn global noinline
sym @drive fn global
fn @mix
  sig (ptr, i32, ptr, ptr, ptr, i64) -> void
b0(v0: ptr, v1: i32, v2: ptr, v3: ptr, v4: ptr, v5: i64):
  v6 = iconst.i64 0
  v7 = iconst.i64 1
  jmp b1(v6)
b1(v8: i64):
  v9 = icmp.ult v8, v5
  br v9, b3, b2
b2:
  ret
b3:
  v10 = ptradd v0, v8 * 4
  v11 = load.i32 v10 align 2
  v12 = icmp.sgt v11, v1
  v13 = select.ptr v12, v2, v3
  v14 = ptradd v13, v8 * 1
  v15 = load.i8 v14 align 0
  v16 = ptradd v4, v8 * 1
  store v15, v16 align 0
  v17 = add.i64 v8, v7
  jmp b1(v17)
fn @drive
  sig (i64, i64, i64) -> i64
  slot s0 size 512 align 4
  slot s1 size 128 align 4
  slot s2 size 128 align 4
  slot s3 size 128 align 4
b0(v0: i64, v1: i64, v2: i64):
  v3 = slotaddr s0
  v4 = slotaddr s1
  v5 = slotaddr s2
  v6 = slotaddr s3
  v7 = iconst.i64 0
  v8 = iconst.i64 1
  v9 = iconst.i64 128
  v10 = iconst.i64 37
  v11 = iconst.i64 127
  v12 = iconst.i64 7
  v13 = iconst.i64 3
  v14 = iconst.i8 0
  v15 = iconst.i64 131
  jmp b1(v7)
b1(v16: i64):
  v17 = icmp.ult v16, v9
  br v17, b2, b3
b2:
  v18 = mul.i64 v16, v10
  v19 = and.i64 v18, v11
  v20 = trunc.i32 v19
  v21 = ptradd v3, v16 * 4
  store v20, v21 align 2
  v22 = mul.i64 v16, v12
  v23 = trunc.i8 v22
  v24 = ptradd v4, v16 * 1
  store v23, v24 align 0
  v25 = mul.i64 v16, v13
  v26 = trunc.i8 v25
  v27 = ptradd v5, v16 * 1
  store v26, v27 align 0
  v28 = ptradd v6, v16 * 1
  store v14, v28 align 0
  v29 = add.i64 v16, v8
  jmp b1(v29)
b3:
  v30 = ptradd v3, v1 * 4
  v31 = ptradd v4, v1 * 1
  v32 = ptradd v5, v1 * 1
  v33 = ptradd v6, v1 * 1
  v34 = trunc.i32 v2
  call @mix(v30, v34, v31, v32, v33, v0) : (ptr, i32, ptr, ptr, ptr, i64) -> void
  jmp b4(v7, v7)
b4(v35: i64, v36: i64):
  v37 = icmp.ult v35, v9
  br v37, b5, b6
b5:
  v38 = ptradd v6, v35 * 1
  v39 = load.i8 v38 align 0
  v40 = zext.i64 v39
  v41 = mul.i64 v36, v15
  v42 = add.i64 v41, v40
  v43 = add.i64 v35, v8
  jmp b4(v43, v42)
b6:
  ret v36
)";
    let (b, a) = optimized_for(src, VECTOR, 16, VOPS_ALL);
    let f = text_of(&a, "mix");
    assert(f.contains("vcmp.sgt") && f.contains(" block") && f.contains("select.ptr"), f.as_str());
    for off in [0u64, 1, 7, 8] {
        for n in [0u64, 1, 7, 8, 9, 31, 64, 100, 118] {
            for t in [0u64, 64, 200] {
                let args: []u64 = [n, off, t];
                same_as(&b, &a, "drive", args);
            }
        }
    }
}

// A search through a pointer and a count, no slice: its loads past the exit may reach no byte the loop
// reads, so the vector loop reads aligned blocks (`vblk`, MEM_BLOCK), each holding an element the loop
// reads, and its guard checks the first block's alignment; a misaligned start runs the scalar loop. Each
// start, count and key returns as before.
@test
fn a_search_through_a_pointer_reads_aligned_blocks() {
    let src = M"(lir ptr 8
sym @find fn global noinline
sym @drive fn global
fn @find
  sig (ptr, i64, i32) -> i64
b0(v0: ptr, v1: i64, v2: i32):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3)
b1(v5: i64):
  v6 = icmp.ult v5, v1
  br v6, b2, b4(v1)
b2:
  v7 = ptradd v0, v5 * 4
  v8 = load.i32 v7 align 2
  v9 = icmp.eq v8, v2
  br v9, b4(v5), b3
b3:
  v10 = add.i64 v5, v4
  jmp b1(v10)
b4(v11: i64):
  ret v11
fn @drive
  sig (i64, i64, i64) -> i64
  slot s0 size 512 align 4
b0(v0: i64, v1: i64, v2: i64):
  v3 = slotaddr s0
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i64 128
  v7 = iconst.i64 3
  jmp b1(v4)
b1(v8: i64):
  v9 = icmp.ult v8, v6
  br v9, b2, b3
b2:
  v10 = mul.i64 v8, v7
  v11 = trunc.i32 v10
  v12 = ptradd v3, v8 * 4
  store v11, v12 align 2
  v13 = add.i64 v8, v5
  jmp b1(v13)
b3:
  v14 = ptradd v3, v1 * 4
  v15 = trunc.i32 v2
  v16 = call.i64 @find(v14, v0, v15) : (ptr, i64, i32) -> i64
  ret v16
)";
    let (b, a) = optimized_for(src, VECTOR, 16, VOPS_ALL);
    let f = text_of(&a, "find");
    assert(f.contains("vcmp.eq.v4i32") && f.contains(" block"), f.as_str());
    for off in 0..6u64 {
        for n in [0u64, 3, 4, 5, 16, 17, 63, 100, 122] {
            for key in [0u64, 3, 30, 31, 33, 300, 366, 1000] {
                let args: []u64 = [n, off, key];
                same_as(&b, &a, "drive", args);
            }
        }
    }
}

// An early exit tested before the rest of its iteration: the vector loop tests every lane's index before
// it gathers through it and stores, and runs that rest only when no lane leaves; else the scalar loop,
// with its own branch, runs the iterations from the vector iteration's first, stores up to the leaving
// one and leaves there. Each count and bound runs as before.
@test
fn an_early_exit_guards_the_rest_of_its_iteration() {
    let src = M"(lir ptr 8
sym @take fn global noinline
sym @drive fn global
fn @take
  sig (ptr, ptr, ptr, i64) -> i64
  ref p0 256 noalias
b0(v0: ptr, v1: ptr, v2: ptr, v3: i64):
  v4 = load.ptr v2 align 3
  v5 = load.i64 v2+8 align 3
  v6 = iconst.i64 0
  v7 = iconst.i64 1
  v8 = iconst.i32 1
  jmp b1(v6)
b1(v9: i64):
  v10 = icmp.ult v9, v5
  br v10, b2, b4(v5)
b2:
  v11 = ptradd v4, v9 * 4
  v12 = load.i32 v11 align 2
  v13 = zext.i64 v12
  v14 = icmp.uge v13, v3
  br v14, b4(v9), b3
b3:
  v15 = ptradd v1, v13 * 4
  v16 = load.i32 v15 align 2
  v17 = add.i32 v16, v8
  v18 = ptradd v0, v9 * 4
  store v17, v18 align 2
  v19 = add.i64 v9, v7
  jmp b1(v19)
b4(v20: i64):
  ret v20
fn @drive
  sig (i64, i64) -> i64
  slot s0 size 256 align 3
  slot s1 size 256 align 3
  slot s2 size 256 align 3
  slot s3 size 16 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = slotaddr s2
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  v7 = iconst.i64 64
  v8 = iconst.i32 37
  v9 = iconst.i32 64
  v10 = iconst.i32 3
  v11 = iconst.i32 -1
  jmp b1(v5)
b1(v12: i64):
  v13 = icmp.ult v12, v7
  br v13, b2, b3
b2:
  v14 = trunc.i32 v12
  v15 = mul.i32 v14, v8
  v16 = urem.i32 v15, v9
  v17 = ptradd v4, v12 * 4
  store v16, v17 align 2
  v18 = mul.i32 v14, v10
  v19 = ptradd v3, v12 * 4
  store v18, v19 align 2
  v20 = ptradd v2, v12 * 4
  store v11, v20 align 2
  v21 = add.i64 v12, v6
  jmp b1(v21)
b3:
  v22 = slotaddr s3
  store v4, v22 align 3
  store v0, v22+8 align 3
  v23 = call.i64 @take(v2, v3, v22, v1) : (ptr, ptr, ptr, i64) -> i64
  jmp b4(v5, v23)
b4(v24: i64, v25: i64):
  v26 = icmp.ult v24, v7
  br v26, b5, b6
b5:
  v27 = ptradd v2, v24 * 4
  v28 = load.i32 v27 align 2
  v29 = sext.i64 v28
  v30 = mul.i64 v25, v7
  v31 = add.i64 v30, v29
  v32 = add.i64 v24, v6
  jmp b4(v32, v31)
b6:
  ret v25
)";
    let (b, a) = optimized_for(src, VECTOR, 16, VOPS_ALL);
    let t = text_of(&a, "take");
    assert(t.contains("reduce_or") && t.contains("vinsert.1.v2i32") && t.contains("store v"), t.as_str());
    let lens: [u64; 6] = [0, 1, 7, 8, 33, 64];
    let bounds: [u64; 4] = [64, 40, 1, 0];
    for k in 0..6usize {
        for j in 0..4usize {
            let args: []u64 = [unsafe lens[k], unsafe bounds[j]];
            same_as(&b, &a, "drive", args);
        }
    }
}

// An early exit from a loop whose header passes its test's value to the exit block (`while j < n &&
// s[j] == b' '`, then `j < n && s[j] == b'['`): the vector loop leaves to the scalar loop, which leaves
// the loop with its own values. Each start and length runs as before.
@test
fn an_early_exit_beside_a_header_exit_with_arguments() {
    let src = M"(lir ptr 8
sym @skip fn global noinline
sym @drive fn global
fn @skip
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0, i64) -> i8
  ref p0 0 inner readonly
b0(v0: ptr, v1: i64):
  v2 = load.ptr v0 align 3
  v3 = load.i64 v0+8 align 3
  v4 = iconst.i8 32
  v5 = iconst.i8 91
  v6 = iconst.i64 1
  jmp b1(v1)
b1(v7: i64):
  v8 = icmp.ult v7, v3
  br v8, b2, b5(v8)
b2:
  v9 = ptradd v2, v7 * 1
  v10 = load.i8 v9 align 0
  v11 = icmp.eq v10, v4
  br v11, b3, b4
b3:
  v12 = add.i64 v7, v6
  jmp b1(v12)
b4:
  v13 = icmp.eq v10, v5
  jmp b5(v13)
b5(v14: i8):
  ret v14
fn @drive
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (i64, i64) -> i64
  slot s0 size 128 align 3
  slot s1 size 16 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i64 100
  v7 = iconst.i8 32
  v8 = iconst.i8 91
  jmp b1(v4)
b1(v9: i64):
  v10 = icmp.ult v9, v6
  br v10, b2, b3
b2:
  v11 = ptradd v2, v9 * 1
  store v7, v11 align 0
  v12 = add.i64 v9, v5
  jmp b1(v12)
b3:
  v13 = ptradd v2, v1 * 1
  store v8, v13 align 0
  store v2, v3 align 3
  store v0, v3+8 align 3
  v14 = iconst.i64 3
  v15 = call.i8 @skip(v3, v14) : (l0, i64) -> i8
  v16 = zext.i64 v15
  ret v16
)";
    let (b, a) = optimized(src, VECTOR);
    let t = text_of(&a, "skip");
    assert(t.contains("reduce_and"), t.as_str());
    let lens: [u64; 5] = [0, 3, 17, 70, 99];
    let at: [u64; 4] = [3, 20, 69, 98];
    for k in 0..5usize {
        for j in 0..4usize {
            let args: []u64 = [unsafe lens[k], unsafe at[j]];
            same_as(&b, &a, "drive", args);
        }
    }
}

// Scans: a last-index search counting down from a slice's length with an early exit reads every element
// below the counter (`counted_down`), not one from another slice's length; a scan with no bound (a NUL-terminated string through an index, a
// 32-bit one through a stepping pointer) enters a vector loop of aligned block loads (`aligned_scan`,
// MEM_BLOCK) once its address is aligned. The strings end at every position, and at the last byte of a
// 100-byte slot, whose last aligned block reaches past it. Each runs as before.
const SCANS: str = M"(lir ptr 8
sym @slen fn global noinline
sym @slen32 fn global noinline
sym @rfind fn global noinline
sym @rfrom fn global noinline
sym @drive fn global
fn @slen
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = iconst.i64 0
  v2 = iconst.i8 0
  v3 = iconst.i64 1
  jmp b1(v1)
b1(v4: i64):
  v5 = ptradd v0, v4 * 1
  v6 = load.i8 v5 align 0
  v7 = icmp.ne v6, v2
  br v7, b2, b3
b2:
  v8 = add.i64 v4, v3
  jmp b1(v8)
b3:
  ret v4
fn @slen32
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = iconst.i32 0
  jmp b1(v0)
b1(v2: ptr):
  v3 = load.i32 v2 align 2
  v4 = icmp.ne v3, v1
  br v4, b2, b3
b2:
  v5 = ptradd v2+4
  jmp b1(v5)
b3:
  v6 = ptrtoint.i64 v2
  v7 = ptrtoint.i64 v0
  v8 = sub.i64 v6, v7
  ret v8
fn @rfind
  sig (ptr, i8) -> i64
b0(v0: ptr, v1: i8):
  v2 = load.ptr v0 align 3
  v3 = load.i64 v0+8 align 3
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i64 -1
  jmp b1(v3)
b1(v7: i64):
  v8 = icmp.ne v7, v4
  br v8, b2, b3
b2:
  v9 = sub.i64 v7, v5
  v10 = ptradd v2, v7 * 1
  v11 = load.i8 v10-1 align 0
  v12 = icmp.eq v11, v1
  br v12, b4, b1(v9)
b3:
  ret v6
b4:
  ret v9
fn @rfrom
  sig (ptr, ptr, i8) -> i64
b0(v0: ptr, v1: ptr, v2: i8):
  v3 = load.ptr v0 align 3
  v4 = load.i64 v1+8 align 3
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  v7 = iconst.i64 -1
  jmp b1(v4)
b1(v8: i64):
  v9 = icmp.ne v8, v5
  br v9, b2, b3
b2:
  v10 = sub.i64 v8, v6
  v11 = ptradd v3, v8 * 1
  v12 = load.i8 v11-1 align 0
  v13 = icmp.eq v12, v2
  br v13, b4, b1(v10)
b3:
  ret v7
b4:
  ret v10
fn @drive
  sig (i64) -> i64
  slot s0 size 100 align 4
  slot s1 size 100 align 4
  slot s2 size 16 align 3
  slot s3 size 16 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i64 100
  v7 = iconst.i64 -7046029254386353131
  v8 = iconst.i64 29
  v9 = iconst.i8 1
  jmp b1(v4, v0)
b1(v10: i64, v11: i64):
  v12 = icmp.ult v10, v6
  br v12, b2, b3
b2:
  v13 = mul.i64 v11, v7
  v14 = add.i64 v13, v5
  v15 = lshr.i64 v14, v8
  v16 = trunc.i8 v15
  v17 = or.i8 v16, v9
  v18 = ptradd v1, v10 * 1
  store v17, v18 align 0
  v19 = ptradd v2, v10 * 1
  store v17, v19 align 0
  v20 = add.i64 v10, v5
  jmp b1(v20, v14)
b3:
  v21 = iconst.i8 0
  v22 = ptradd v1, v0 * 1
  store v21, v22 align 0
  store v21, v1+99 align 0
  v23 = iconst.i64 25
  v24 = urem.i64 v0, v23
  v25 = iconst.i32 0
  v26 = ptradd v2, v24 * 4
  store v25, v26 align 2
  store v25, v2+96 align 2
  store v1, v3 align 3
  store v6, v3+8 align 3
  v27 = call.i64 @slen(v1) : (ptr) -> i64
  v28 = call.i64 @slen32(v2) : (ptr) -> i64
  v29 = iconst.i64 37
  v30 = mul.i64 v0, v29
  v31 = iconst.i64 97
  v32 = urem.i64 v30, v31
  v33 = ptradd v1, v32 * 1
  v34 = load.i8 v33 align 0
  v35 = call.i64 @rfind(v3, v34) : (ptr, i8) -> i64
  v36 = iconst.i64 1000
  v37 = mul.i64 v28, v36
  v38 = mul.i64 v35, v36
  v39 = mul.i64 v38, v36
  v40 = add.i64 v27, v37
  v41 = add.i64 v40, v39
  v42 = slotaddr s3
  store v1, v42 align 3
  store v6, v42+8 align 3
  v43 = call.i64 @rfrom(v42, v3, v34) : (ptr, ptr, i8) -> i64
  v44 = xor.i64 v41, v43
  ret v44
)";

@test
fn scans_vectorize_counting_down_and_without_a_bound() {
    let (b, a) = optimized_for(
        SCANS,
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
    let ts = text_of(&a, "slen");
    assert(ts.contains("load.v16i8") && ts.contains(" block"), ts.as_str());
    let tw = text_of(&a, "slen32");
    assert(tw.contains("load.v4i32") && tw.contains(" block"), tw.as_str());
    let tr = text_of(&a, "rfind");
    assert(tr.contains("vcmp.eq.v16i8") && !tr.contains(" block"), tr.as_str());
    // From another slice's length: the lanes below the exit may lie before the slice.
    let tf = text_of(&a, "rfrom");
    assert(!tf.contains("vcmp"), tf.as_str());
    for k in 0..100u64 {
        let args: []u64 = [k];
        let want = run_value(&b, "drive", args);
        same_outcome(&b, &a, "drive", args, want, false);
    }
}

// An early exit that returns the running sum, `for i in 0..a.len() { if a[i] == 0 { return s } s += b[i] }`
// with `b[i]` checked: in the copy without the check (`clip`) the exit passes the sum, which the vector loop
// hands, as the iteration a lane leaves in found it, to the loop, which takes the exit itself
// (`exit_reads`). Each count, zero position and length of `b` gives the sum or the failure it gave.
@test
fn an_early_exit_that_returns_the_running_sum_vectorizes() {
    let src = M"(lir ptr 8
sym @upto fn global noinline
sym @fail fn global noinline cold
sym @drive fn global
fn @fail
  sig (i64) -> void
b0(v0: i64):
  panic "index out of bounds"
fn @upto
  sig (ptr, ptr) -> i32
  ref p0 16 readonly
  ref p1 16 readonly
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i32 0
  v5 = load.i64 v0+8 align 3
  v6 = load.ptr v0 align 3
  v7 = load.i64 v1+8 align 3
  v8 = load.ptr v1 align 3
  jmp b1(v2, v4)
b1(v9: i64, v10: i32):
  v11 = icmp.ult v9, v5
  br v11, b2, b6
b2:
  v12 = ptradd v6, v9 * 4
  v13 = load.i32 v12 align 2
  v14 = icmp.eq v13, v4
  br v14, b5, b3
b3:
  v15 = icmp.uge v9, v7
  br v15, b7, b4
b4:
  v16 = ptradd v8, v9 * 4
  v17 = load.i32 v16 align 2
  v18 = add.i32 v10, v17
  v19 = add.i64 v9, v3
  jmp b1(v19, v18)
b5:
  ret v10
b6:
  v20 = sub.i32 v4, v10
  ret v20
b7:
  call @fail(v9) : (i64) -> void
  unreachable
fn @drive
  sig (i64, i64, i64) -> i64
  slot s0 size 256 align 3
  slot s1 size 32 align 3
b0(v0: i64, v1: i64, v2: i64):
  v3 = slotaddr s0
  v4 = slotaddr s1
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  v7 = iconst.i64 7
  v8 = iconst.i32 0
  store v3, v4 align 3
  store v0, v4+8 align 3
  store v3, v4+16 align 3
  store v2, v4+24 align 3
  jmp b1(v5)
b1(v9: i64):
  v10 = icmp.ult v9, v0
  br v10, b2, b3
b2:
  v11 = mul.i64 v9, v7
  v12 = add.i64 v11, v6
  v13 = trunc.i32 v12
  v14 = icmp.eq v9, v1
  v15 = select.i32 v14, v8, v13
  v16 = ptradd v3, v9 * 4
  store v15, v16 align 2
  v17 = add.i64 v9, v6
  jmp b1(v17)
b3:
  v18 = ptradd v4+16
  v19 = call.i32 @upto(v4, v18) : (ptr, ptr) -> i32
  v20 = sext.i64 v19
  ret v20
)";
    let (b, a) = optimized_for(
        src,
        lu::Budgets {
            peel: 0,
            partial: 0,
            version: 200,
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
    let t = text_of(&a, "upto");
    assert(t.contains("add.v4i32"), t.as_str());
    let ns: [u64; 6] = [0, 1, 4, 8, 13, 37];
    for k in 0..6usize {
        for at in 0u64..9 {
            // `b` as long as `a`, or shorter: the check fails before or after the zero.
            for cut in 0u64..2 {
                let n = unsafe ns[k];
                let z = at * 4 + at % 3;
                let bl = n - n / 3 * cut;
                let args: []u64 = [n, z, bl];
                let fails = bl < n && z > bl;
                if fails {
                    same_outcome(&b, &a, "drive", args, 0, true);
                } else {
                    same_as(&b, &a, "drive", args);
                }
            }
        }
    }
}

// A first-order recurrence (`prev = x` for the next iteration, `c[i] = x - prev`) vectorizes
// (`first_order`): each copy's lanes of the value one iteration back are the lanes in a row from the last
// of the copy before (the loop's carried vector for the first), a `shuffle` the backends make in
// registers (`lv::lane_slide`); the loop after takes the last lane. Of an i32 load, and of a byte load
// widened to i32 (vectors two registers wide, which `lir::wide` slides by parts, no slot). Each count and
// start runs as before.
const RECURRENCES: str = M"(lir ptr 8
sym @diff fn global noinline
sym @wdiff fn global noinline
sym @drive fn global
fn @diff
  sig (ptr, ptr, i64, i32) -> i32
b0(v0: ptr, v1: ptr, v2: i64, v3: i32):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  jmp b1(v4, v3)
b1(v6: i64, v7: i32):
  v8 = icmp.ult v6, v2
  br v8, b2, b3
b2:
  v9 = ptradd v1, v6 * 4
  v10 = load.i32 v9 align 2
  v11 = sub.i32 v10, v7
  v12 = ptradd v0, v6 * 4
  store v11, v12 align 2
  v13 = add.i64 v6, v5
  jmp b1(v13, v10)
b3:
  ret v7
fn @wdiff
  sig (ptr, ptr, i64, i32) -> i32
b0(v0: ptr, v1: ptr, v2: i64, v3: i32):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  jmp b1(v4, v3)
b1(v6: i64, v7: i32):
  v8 = icmp.ult v6, v2
  br v8, b2, b3
b2:
  v9 = ptradd v1, v6 * 1
  v10 = load.i8 v9 align 0
  v11 = zext.i32 v10
  v12 = mul.i32 v11, v7
  v13 = sub.i32 v12, v7
  v14 = ptradd v0, v6 * 4
  store v13, v14 align 2
  v15 = add.i64 v6, v5
  jmp b1(v15, v11)
b3:
  ret v7
fn @drive
  sig (i64, i32) -> i64
  slot s0 size 512 align 3
  slot s1 size 512 align 3
b0(v0: i64, v1: i32):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i64 128
  v7 = iconst.i32 -1640531535
  jmp b1(v4)
b1(v8: i64):
  v9 = icmp.ult v8, v6
  br v9, b2, b3
b2:
  v10 = trunc.i32 v8
  v11 = mul.i32 v10, v7
  v12 = ptradd v2, v8 * 4
  store v11, v12 align 2
  v13 = add.i64 v8, v5
  jmp b1(v13)
b3:
  v14 = call.i32 @diff(v3, v2, v0, v1) : (ptr, ptr, i64, i32) -> i32
  v15 = iconst.i64 1000003
  v16 = sext.i64 v14
  jmp b4(v4, v16)
b4(v17: i64, v18: i64):
  v19 = icmp.ult v17, v0
  br v19, b5, b6
b5:
  v20 = ptradd v3, v17 * 4
  v21 = load.i32 v20 align 2
  v22 = sext.i64 v21
  v23 = mul.i64 v18, v15
  v24 = xor.i64 v23, v22
  v25 = add.i64 v17, v5
  jmp b4(v25, v24)
b6:
  v26 = call.i32 @wdiff(v3, v2, v0, v1) : (ptr, ptr, i64, i32) -> i32
  v27 = sext.i64 v26
  v28 = mul.i64 v18, v15
  v29 = xor.i64 v28, v27
  jmp b7(v4, v29)
b7(v30: i64, v31: i64):
  v32 = icmp.ult v30, v0
  br v32, b8, b9
b8:
  v33 = ptradd v3, v30 * 4
  v34 = load.i32 v33 align 2
  v35 = sext.i64 v34
  v36 = mul.i64 v31, v15
  v37 = xor.i64 v36, v35
  v38 = add.i64 v30, v5
  jmp b7(v38, v37)
b9:
  ret v31
)";

@test
fn first_order_recurrences_vectorize() {
    let (b, a) = optimized_for(RECURRENCES, VECTOR, 16, VOPS_ALL);
    let d = text_of(&a, "diff");
    assert(d.contains("vop.shuffle.v4i32") && d.contains("sub.v4i32") && d.contains("vextract"), d.as_str());
    let w = text_of(&a, "wdiff");
    assert(w.contains("vop.shuffle.v4i32") && w.contains("mul.v4i32") && !w.contains("slotaddr"), w.as_str());
    let lens: [u64; 9] = [0, 1, 3, 4, 7, 16, 17, 33, 128];
    let starts: [u64; 3] = [0, 5, 0xFFFFFFF0];
    for k in 0..9usize {
        for q in 0..3usize {
            let args: []u64 = [unsafe lens[k], unsafe starts[q]];
            same_as(&b, &a, "drive", args);
        }
    }
}

// A load ahead of a store through its base that the body runs after the store (TSVC s212, `a[i] *= c[i];
// b[i] += a[i + 1]`): iteration `i` reads `a[i + 1]` before iteration `i + 1` writes it, so the vector loop
// loads before it stores (`ahead_load`, `vlord`). Each count gives the elements it gave.
@test
fn a_load_ahead_of_an_earlier_store_moves_before_it() {
    let src = M"(lir ptr 8
sym @fwd fn global noinline
sym @drive fn global
fn @fwd
  sig (ptr, ptr, i64) -> void
  ref p0 512 noalias
  ref p1 512 noalias
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 3
  jmp b1(v3)
b1(v6: i64):
  v7 = icmp.ult v6, v2
  br v7, b2, b3
b2:
  v8 = ptradd v0, v6 * 4
  v9 = load.i32 v8 align 2
  v10 = mul.i32 v9, v5
  store v10, v8 align 2
  v11 = load.i32 v8+4 align 2
  v12 = ptradd v1, v6 * 4
  v13 = load.i32 v12 align 2
  v14 = add.i32 v13, v11
  store v14, v12 align 2
  v15 = add.i64 v6, v4
  jmp b1(v15)
b3:
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 512 align 3
  slot s1 size 512 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 131
  v6 = iconst.i32 7
  v7 = add.i64 v0, v4
  jmp b1(v3)
b1(v8: i64):
  v9 = icmp.ult v8, v7
  br v9, b2, b3
b2:
  v10 = trunc.i32 v8
  v11 = mul.i32 v10, v6
  v12 = ptradd v1, v8 * 4
  store v11, v12 align 2
  v13 = ptradd v2, v8 * 4
  store v10, v13 align 2
  v14 = add.i64 v8, v4
  jmp b1(v14)
b3:
  call @fwd(v1, v2, v0) : (ptr, ptr, i64) -> void
  jmp b4(v3, v3)
b4(v15: i64, v16: i64):
  v17 = icmp.ult v15, v7
  br v17, b5, b6
b5:
  v18 = ptradd v1, v15 * 4
  v19 = load.i32 v18 align 2
  v20 = ptradd v2, v15 * 4
  v21 = load.i32 v20 align 2
  v22 = add.i32 v19, v21
  v23 = sext.i64 v22
  v24 = mul.i64 v16, v5
  v25 = add.i64 v24, v23
  v26 = add.i64 v15, v4
  jmp b4(v26, v25)
b6:
  ret v16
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
    let t = text_of(&a, "fwd");
    assert(t.contains("mul.v4i32"), t.as_str());
    let ns: [u64; 7] = [0, 1, 3, 4, 8, 9, 37];
    for k in 0..7usize {
        let args: []u64 = [unsafe ns[k]];
        same_as(&b, &a, "drive", args);
    }
}

// TSVC s124: `j += 1; a[j] = ..` on both sides of a branch, `j` from -1 beside the counter from 0. The
// sum both sides compute moves before the branch (`opt::hoist_common`), so `j` steps by 1 on every edge
// and is the counter minus 1 (`opt::offset_params`); the sides' stores of one address are one store of a
// select (`linearize`), and the loop vectorizes. Each count gives the elements it gave.
@test
fn an_index_stepped_on_both_sides_vectorizes_as_one_store() {
    let src = M"(lir ptr 8
sym @s124 fn global noinline
sym @drive fn global
fn @s124
  sig (ptr, ptr, ptr, i64) -> void
  ref p0 512 noalias
  ref p1 512 readonly
  ref p2 512 readonly
b0(v0: ptr, v1: ptr, v2: ptr, v3: i64):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i64 -1
  v7 = iconst.i32 0
  jmp b1(v4, v6)
b1(v8: i64, v9: i64):
  v10 = icmp.ult v8, v3
  br v10, b2, b6
b2:
  v11 = ptradd v1, v8 * 4
  v12 = load.i32 v11 align 2
  v13 = icmp.sgt v12, v7
  v14 = ptradd v2, v8 * 4
  v15 = load.i32 v14 align 2
  br v13, b3, b4
b3:
  v16 = add.i64 v9, v5
  v17 = ptradd v0, v16 * 4
  store v12, v17 align 2
  jmp b5(v16)
b4:
  v18 = add.i64 v9, v5
  v19 = ptradd v0, v18 * 4
  v20 = mul.i32 v15, v15
  store v20, v19 align 2
  jmp b5(v18)
b5(v21: i64):
  v22 = add.i64 v8, v5
  jmp b1(v22, v21)
b6:
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 512 align 3
  slot s1 size 512 align 3
  slot s2 size 512 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i64 131
  v7 = iconst.i32 7
  v8 = iconst.i32 3
  v9 = iconst.i64 64
  jmp b1(v4)
b1(v10: i64):
  v11 = icmp.ult v10, v9
  br v11, b2, b3
b2:
  v12 = trunc.i32 v10
  v13 = mul.i32 v12, v7
  v14 = and.i32 v13, v8
  v15 = sub.i32 v14, v8
  v16 = ptradd v2, v10 * 4
  store v15, v16 align 2
  v17 = mul.i32 v12, v8
  v18 = ptradd v3, v10 * 4
  store v17, v18 align 2
  v19 = ptradd v1, v10 * 4
  store v12, v19 align 2
  v20 = add.i64 v10, v5
  jmp b1(v20)
b3:
  call @s124(v1, v2, v3, v0) : (ptr, ptr, ptr, i64) -> void
  jmp b4(v4, v4)
b4(v21: i64, v22: i64):
  v23 = icmp.ult v21, v9
  br v23, b5, b6
b5:
  v24 = ptradd v1, v21 * 4
  v25 = load.i32 v24 align 2
  v26 = sext.i64 v25
  v27 = mul.i64 v22, v6
  v28 = add.i64 v27, v26
  v29 = add.i64 v21, v5
  jmp b4(v29, v28)
b6:
  ret v22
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
    let t = text_of(&a, "s124");
    assert(t.contains("vsel.v4i32") && !t.contains("store_masked"), t.as_str());
    let ns: [u64; 7] = [0, 1, 3, 4, 8, 9, 37];
    for k in 0..7usize {
        let args: []u64 = [unsafe ns[k]];
        same_as(&b, &a, "drive", args);
    }
}

// A search that carries nothing but its counter and has no effect leaves its vector loop at the first
// lane that matches, the least lane index over the copies, and the loop runs that iteration alone: a byte
// search (64 lanes a vector iteration) and the end of a run (it leaves where a lane stops holding).
@test
fn an_early_exit_goes_on_at_the_first_lane_that_leaves() {
    let src = M"(lir ptr 8
sym @find fn global noinline
sym @span fn global noinline
sym @drive fn global
fn @find
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0, i8) -> i64
b0(v0: ptr, v1: i8):
  v2 = load.ptr v0 align 3
  v3 = load.i64 v0+8 align 3
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  jmp b1(v4)
b1(v6: i64):
  v7 = icmp.ult v6, v3
  br v7, b2, b4
b2:
  v8 = ptradd v2, v6 * 1
  v9 = load.i8 v8 align 0
  v10 = icmp.eq v9, v1
  br v10, b5, b3
b3:
  v11 = add.i64 v6, v5
  jmp b1(v11)
b4:
  ret v3
b5:
  ret v6
fn @span
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0, i32) -> i64
b0(v0: ptr, v1: i32):
  v2 = load.ptr v0 align 3
  v3 = load.i64 v0+8 align 3
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  jmp b1(v4)
b1(v6: i64):
  v7 = icmp.ult v6, v3
  br v7, b2, b4
b2:
  v8 = ptradd v2, v6 * 4
  v9 = load.i32 v8 align 2
  v10 = icmp.eq v9, v1
  br v10, b3, b4
b3:
  v11 = add.i64 v6, v5
  jmp b1(v11)
b4:
  ret v6
fn @drive
  sig (i64, i64) -> i64
  slot s0 size 256 align 3
  slot s1 size 1024 align 3
  slot s2 size 16 align 3
  slot s3 size 16 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = slotaddr s2
  v5 = slotaddr s3
  v6 = iconst.i64 0
  v7 = iconst.i64 1
  v8 = iconst.i64 127
  v9 = iconst.i32 5
  jmp b1(v6)
b1(v10: i64):
  v11 = iconst.i64 256
  v12 = icmp.ult v10, v11
  br v12, b2, b3
b2:
  v13 = and.i64 v10, v8
  v14 = trunc.i8 v13
  v15 = ptradd v2, v10 * 1
  store v14, v15 align 0
  v16 = ptradd v3, v10 * 4
  store v9, v16 align 2
  v17 = add.i64 v10, v7
  jmp b1(v17)
b3:
  v18 = iconst.i8 -1
  v19 = ptradd v2, v1 * 1
  store v18, v19 align 0
  v20 = iconst.i32 6
  v21 = ptradd v3, v1 * 4
  store v20, v21 align 2
  store v2, v4 align 3
  store v0, v4+8 align 3
  store v3, v5 align 3
  store v0, v5+8 align 3
  v22 = call.i64 @find(v4, v18) : (ptr, i8) -> i64
  v23 = call.i64 @span(v5, v9) : (ptr, i32) -> i64
  v24 = iconst.i64 20
  v25 = shl.i64 v22, v24
  v26 = add.i64 v25, v23
  ret v26
)";
    let (b, a) = optimized_for(src, VECTOR, 16, VOPS_ALL);
    let f = text_of(&a, "find");
    assert(f.contains("vcmp.eq.v16i8") && f.contains("ctz.nz") && !f.contains("reduce_min"), f.as_str());
    let s = text_of(&a, "span");
    assert(s.contains("vcmp.eq.v4i32") && s.contains("ctz.nz") && !s.contains("reduce_min"), s.as_str());
    let lens: [u64; 6] = [0, 15, 64, 100, 200, 256];
    let at: [u64; 9] = [0, 15, 16, 47, 63, 64, 100, 199, 255];
    for k in 0..6usize {
        for j in 0..9usize {
            let args: []u64 = [unsafe lens[k], unsafe at[j]];
            same_as(&b, &a, "drive", args);
        }
    }
}

// A bounded early-exit loop (`for i in 0..32` with `if p == 0 { break; }`) containing a 2048-tick
// countdown check (`tk - 1 == 0`, or Super-C's `0 - TICK_STEP` encoding) can never reach 0: the tick
// check and its `@__sc_preempt_check` call are eliminated. A bound of 2048 or a non-constant initial
// countdown keeps the check.
@test
fn bounded_early_exit_loop_elides_countdown_tick_check() {
    let src = M"(lir ptr 8
sym @__sc_preempt_check fn global
sym @bounded32 fn global noinline
sym @bounded32_tick_step fn global noinline
sym @bound2048 fn global noinline
sym @nonconst_tick fn global noinline
fn @bounded32
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 32
  v3 = iconst.i32 1
  v4 = iconst.i32 2048
  jmp b1(v1, v4, v0)
b1(v5: i32, v6: i32, v7: i32):
  v8 = icmp.slt v5, v2
  br v8, b2, b6(v7)
b2:
  v9 = icmp.eq v7, v1
  br v9, b6(v7), b3
b3:
  v10 = sub.i32 v6, v3
  v11 = icmp.eq v10, v1
  br v11, b4, b5(v10)
b4: unlikely
  v12 = call.i32 @__sc_preempt_check() : () -> i32
  jmp b5(v12)
b5(v13: i32):
  v14 = sub.i32 v7, v3
  v15 = add.i32 v5, v3
  jmp b1(v15, v13, v14)
b6(v16: i32):
  ret v16
fn @bounded32_tick_step
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 32
  v3 = iconst.i32 1
  v4 = iconst.i32 2097152
  jmp b1(v1, v1, v0)
b1(v5: i32, v6: i32, v7: i32):
  v8 = icmp.slt v5, v2
  br v8, b2, b6(v7)
b2:
  v9 = icmp.eq v7, v1
  br v9, b6(v7), b3
b3:
  v10 = sub.i32 v6, v4
  v11 = icmp.eq v10, v1
  br v11, b4, b5
b4: unlikely
  v12 = call.i32 @__sc_preempt_check() : () -> i32
  jmp b5
b5:
  v13 = sub.i32 v7, v3
  v14 = add.i32 v5, v3
  jmp b1(v14, v10, v13)
b6(v15: i32):
  ret v15
fn @bound2048
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 2048
  v3 = iconst.i32 1
  jmp b1(v1, v2, v0)
b1(v4: i32, v5: i32, v6: i32):
  v7 = icmp.slt v4, v2
  br v7, b2, b6(v6)
b2:
  v8 = icmp.eq v6, v1
  br v8, b6(v6), b3
b3:
  v9 = sub.i32 v5, v3
  v10 = icmp.eq v9, v1
  br v10, b4, b5(v9)
b4: unlikely
  v11 = call.i32 @__sc_preempt_check() : () -> i32
  jmp b5(v11)
b5(v12: i32):
  v13 = sub.i32 v6, v3
  v14 = add.i32 v4, v3
  jmp b1(v14, v12, v13)
b6(v15: i32):
  ret v15
fn @nonconst_tick
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = iconst.i32 32
  v4 = iconst.i32 1
  jmp b1(v2, v1, v0)
b1(v5: i32, v6: i32, v7: i32):
  v8 = icmp.slt v5, v3
  br v8, b2, b6(v7)
b2:
  v9 = icmp.eq v7, v2
  br v9, b6(v7), b3
b3:
  v10 = sub.i32 v6, v4
  v11 = icmp.eq v10, v2
  br v11, b4, b5(v10)
b4: unlikely
  v12 = call.i32 @__sc_preempt_check() : () -> i32
  jmp b5(v12)
b5(v13: i32):
  v14 = sub.i32 v7, v4
  v15 = add.i32 v5, v4
  jmp b1(v15, v13, v14)
b6(v16: i32):
  ret v16
)";
    let fin_only = lu::Budgets {
        peel: 0,
        partial: 0,
        version: 0,
        version_checks: u32::MAX,
        unswitch: 0,
        rotate: 0,
        vector: 0,
        interleave: 0,
        fin: 512,
    };
    let (b, a) = optimized(src, fin_only);
    let t32 = text_of(&a, "bounded32");
    assert(!t32.contains("__sc_preempt_check"), t32.as_str());
    let tts = text_of(&a, "bounded32_tick_step");
    assert(!tts.contains("__sc_preempt_check"), tts.as_str());
    let t2048 = text_of(&a, "bound2048");
    assert(t2048.contains("__sc_preempt_check"), t2048.as_str());
    let tnc = text_of(&a, "nonconst_tick");
    assert(tnc.contains("__sc_preempt_check"), tnc.as_str());
    for p in [0u64, 1, 5, 31, 32, 50] {
        let args: []u64 = [p];
        same_as(&b, &a, "bounded32", args);
        same_as(&b, &a, "bounded32_tick_step", args);
    }
    for p in [0u64, 5, 2048, 2050] {
        let args: []u64 = [p];
        same_as(&b, &a, "bound2048", args);
    }
    for tk in [1u64, 10, 2048] {
        let args: []u64 = [15, tk];
        same_as(&b, &a, "nonconst_tick", args);
    }
}

// Check-first multi-exit vectorization (`linearize_dag` + `vexit_test`): two sequential early exits
// with distinct return formulas, 4-way short-circuit `trim_end` countdown chain on a stack slot, and
// early exit with post-check store.
@test
fn multi_exit_and_short_circuit_search_vectorize() {
    let src = M"(lir ptr 8
sym @two_exits fn global noinline
sym @trim_end_slot fn global noinline
sym @exit_then_store fn global noinline
sym @drive fn global
fn @two_exits
  sig (ptr, i64, i32, i32) -> i64
b0(v0: ptr, v1: i64, v2: i32, v3: i32):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i64 100
  v7 = iconst.i64 -1
  jmp b1(v4)
b1(v8: i64):
  v9 = icmp.ult v8, v1
  br v9, b3, b2
b2:
  ret v7
b3:
  v10 = ptradd v0, v8 * 4 inbounds
  v11 = load.i32 v10 align 2
  v12 = icmp.eq v11, v2
  br v12, b4, b5
b4:
  ret v8
b5:
  v13 = icmp.eq v11, v3
  br v13, b6, b7
b6:
  v14 = add.i64 v8, v6
  ret v14
b7:
  v15 = add.i64 v8, v5
  jmp b1(v15)
fn @trim_end_slot
  sig (i64) -> i64
  slot s0 size 64 align 4
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 64
  v5 = iconst.i8 32
  v6 = iconst.i8 9
  v7 = iconst.i8 10
  v8 = iconst.i8 127
  v9 = iconst.i8 65
  jmp b1(v2)
b1(v10: i64):
  v11 = icmp.ult v10, v4
  br v11, b2, b3
b2:
  v12 = icmp.ult v10, v0
  v13 = select.i8 v12, v9, v5
  v14 = ptradd v1, v10 * 1
  store v13, v14 align 0
  v15 = add.i64 v10, v3
  jmp b1(v15)
b3:
  jmp b4(v4)
b4(v16: i64):
  v17 = icmp.ne v16, v2
  br v17, b6, b5
b5:
  ret v16
b6:
  v18 = sub.i64 v16, v3
  v19 = ptradd v1, v18 * 1 inbounds
  v20 = load.i8 v19 align 0
  v21 = icmp.eq v20, v5
  br v21, b10, b7
b7:
  v22 = icmp.eq v20, v6
  br v22, b10, b8
b8:
  v23 = icmp.eq v20, v7
  br v23, b10, b9
b9:
  v24 = icmp.eq v20, v8
  br v24, b10, b5
b10:
  jmp b4(v18)
fn @exit_then_store
  sig (ptr, ptr, i64) -> i64
  ref p0 0 noalias
  ref p1 0 noalias
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 0
  v6 = iconst.i32 5
  jmp b1(v3)
b1(v7: i64):
  v8 = icmp.ult v7, v2
  br v8, b3, b2
b2:
  ret v7
b3:
  v9 = ptradd v0, v7 * 4 inbounds
  v10 = load.i32 v9 align 2
  v11 = icmp.eq v10, v5
  br v11, b2, b4
b4:
  v12 = icmp.eq v10, v6
  br v12, b2, b5
b5:
  v13 = add.i32 v10, v6
  v14 = ptradd v1, v7 * 4 inbounds
  store v13, v14 align 2
  v15 = add.i64 v7, v4
  jmp b1(v15)
fn @drive
  sig (i64, i32, i32) -> i64
  slot s0 size 128 align 4
  slot s1 size 128 align 4
b0(v0: i64, v1: i32, v2: i32):
  v3 = slotaddr s0
  v4 = slotaddr s1
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  v7 = iconst.i64 32
  v8 = iconst.i32 1
  jmp b1(v5)
b1(v9: i64):
  v10 = icmp.ult v9, v7
  br v10, b2, b3
b2:
  v11 = trunc.i32 v9
  v12 = add.i32 v11, v8
  v13 = ptradd v3, v9 * 4
  store v12, v13 align 2
  v14 = ptradd v4, v9 * 4
  store v8, v14 align 2
  v15 = add.i64 v9, v6
  jmp b1(v15)
b3:
  v16 = call.i64 @two_exits(v3, v0, v1, v2) : (ptr, i64, i32, i32) -> i64
  v17 = call.i64 @trim_end_slot(v0) : (i64) -> i64
  v18 = call.i64 @exit_then_store(v3, v4, v0) : (ptr, ptr, i64) -> i64
  v19 = add.i64 v16, v17
  v20 = add.i64 v19, v18
  jmp b4(v5, v20)
b4(v21: i64, v22: i64):
  v23 = icmp.ult v21, v7
  br v23, b5, b6
b5:
  v24 = ptradd v4, v21 * 4
  v25 = load.i32 v24 align 2
  v26 = sext.i64 v25
  v27 = iconst.i64 31
  v28 = mul.i64 v22, v27
  v29 = add.i64 v28, v26
  v30 = add.i64 v21, v6
  jmp b4(v30, v29)
b6:
  ret v22
)";
    let (b, a) = optimized_with(src, VECTOR, 16, VOPS_ALL, 4, false);
    let t2 = text_of(&a, "two_exits");
    assert(t2.contains("load.v4i32") && t2.contains("vop.reduce_or"), t2.as_str());
    let tt = text_of(&a, "trim_end_slot");
    assert(tt.contains("load.v16i8") && (tt.contains("vop.reduce_and") || tt.contains("vop.reduce_or")), tt.as_str());
    let te = text_of(&a, "exit_then_store");
    assert(te.contains("load.v4i32") && te.contains("vop.reduce_or"), te.as_str());
    let cases: [(u64, u64, u64); 10] = [
        (0, 1, 2),
        (1, 1, 99),
        (4, 2, 4),
        (7, 5, 3),
        (16, 15, 16),
        (17, 99, 17),
        (32, 1, 2),
        (32, 20, 10),
        (32, 99, 98),
        (32, 32, 32),
    ];
    for q in 0..10usize {
        let (n, k1, k2) = unsafe cases[q];
        let args: []u64 = [n, k1, k2];
        same_as(&b, &a, "drive", args);
    }
}

// Adversarial non-vectorizable patterns: true loop-carried RAW dependence (`a[i] = a[i - 1] + b[i]`),
// overlapping alias (`a[i + 1] = a[i] + 1` via two pointers), and strict IEEE float sum without
// `FM_ASSOC` (`1e20 + -1e20 + 1.0`).
@test
fn adversarial_non_vectorizable_patterns_stay_sound() {
    let src = M"(lir ptr 8
sym @prefix_sum fn global noinline
sym @alias_copy fn global noinline
sym @strict_ieee_sum fn global noinline
sym @drive fn global
fn @prefix_sum
  sig (ptr, ptr, i64) -> void
  ref p0 0 noalias
  ref p1 0 noalias
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 1
  jmp b1(v3)
b1(v4: i64):
  v5 = icmp.ult v4, v2
  br v5, b3, b2
b2:
  ret
b3:
  v6 = sub.i64 v4, v3
  v7 = ptradd v0, v6 * 4 inbounds
  v8 = load.i32 v7 align 2
  v9 = ptradd v1, v4 * 4 inbounds
  v10 = load.i32 v9 align 2
  v11 = add.i32 v8, v10
  v12 = ptradd v0, v4 * 4 inbounds
  store v11, v12 align 2
  v13 = add.i64 v4, v3
  jmp b1(v13)
fn @alias_copy
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 1
  jmp b1(v3)
b1(v6: i64):
  v7 = icmp.ult v6, v2
  br v7, b3, b2
b2:
  ret
b3:
  v8 = ptradd v1, v6 * 4 inbounds
  v9 = load.i32 v8 align 2
  v10 = add.i32 v9, v5
  v11 = ptradd v0, v6 * 4 inbounds
  store v10, v11 align 2
  v12 = add.i64 v6, v4
  jmp b1(v12)
fn @strict_ieee_sum
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = fconst.f32 0x0
  jmp b1(v2, v4)
b1(v5: i64, v6: f32):
  v7 = icmp.ult v5, v1
  br v7, b3, b2
b2:
  v8 = bitcast.i32 v6
  v9 = zext.i64 v8
  ret v9
b3:
  v10 = ptradd v0, v5 * 4 inbounds
  v11 = load.f32 v10 align 2
  v12 = fadd.f32 v6, v11
  v13 = add.i64 v5, v3
  jmp b1(v13, v12)
fn @drive
  sig (i64) -> i64
  slot s0 size 128 align 4
  slot s1 size 128 align 4
  slot s2 size 64 align 4
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i64 32
  jmp b1(v4)
b1(v7: i64):
  v8 = icmp.ult v7, v6
  br v8, b2, b3
b2:
  v9 = trunc.i32 v7
  v10 = ptradd v1, v7 * 4
  store v9, v10 align 2
  v11 = ptradd v2, v7 * 4
  store v9, v11 align 2
  v12 = add.i64 v7, v5
  jmp b1(v12)
b3:
  call @prefix_sum(v1, v2, v0) : (ptr, ptr, i64) -> void
  v13 = ptradd v2, v5 * 4
  call @alias_copy(v13, v2, v0) : (ptr, ptr, i64) -> void
  v14 = fconst.f32 0x60ad78ec
  v15 = fconst.f32 0xe0ad78ec
  v16 = fconst.f32 0x3f800000
  v17 = fconst.f32 0x0
  store v14, v3 align 2
  store v15, v3+4 align 2
  store v16, v3+8 align 2
  store v17, v3+12 align 2
  store v14, v3+16 align 2
  store v15, v3+20 align 2
  store v16, v3+24 align 2
  store v17, v3+28 align 2
  v18 = iconst.i64 8
  v19 = call.i64 @strict_ieee_sum(v3, v18) : (ptr, i64) -> i64
  v20 = load.i32 v1+60 align 2
  v21 = load.i32 v2+60 align 2
  v22 = add.i32 v20, v21
  v23 = sext.i64 v22
  v24 = xor.i64 v19, v23
  ret v24
)";
    let (b, a) = optimized_with(src, VECTOR, 16, VOPS_ALL, 4, false);
    assert(!text_of(&a, "prefix_sum").contains("v4i32"), text_of(&a, "prefix_sum").as_str());
    for n in [1u64, 4, 8, 16, 20, 31] {
        let args: []u64 = [n];
        same_as(&b, &a, "drive", args);
    }
}

// Conditional strided stores (a 16-byte struct cleared by two 8-byte stores inside a branch) must not
// drop their guard into an unconditional interleaved store group, and a conditional store of a
// comparison mask must store 0 or 1 bytes instead of raw mask lanes.
@test
fn conditional_strided_and_mask_stores_stay_sound() {
    let src = M"(lir ptr 8
sym @strip_strided fn global noinline
sym @cond_bool fn global noinline
sym @drive fn global
fn @strip_strided
  sig (ptr, i64) -> void
  ref p0 0 noalias
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i8 1
  v5 = iconst.i8 2
  v6 = iconst.i64 0
  jmp b1(v2)
b1(v7: i64):
  v8 = icmp.ult v7, v1
  br v8, b3, b2
b2:
  ret
b3:
  v9 = ptradd v0, v7 * 16 inbounds
  v10 = load.i8 v9 align 0
  v11 = icmp.eq v10, v4
  v12 = icmp.eq v10, v5
  v13 = or.i8 v11, v12
  br v13, b4, b5
b4:
  store v6, v9 align 3
  store v6, v9+8 align 3
  jmp b5
b5:
  v14 = add.i64 v7, v3
  jmp b1(v14)
fn @cond_bool
  sig (ptr, ptr, ptr, i64) -> void
  ref p0 0 noalias
  ref p1 0 noalias
  ref p2 0 noalias
b0(v0: ptr, v1: ptr, v2: ptr, v3: i64):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i8 0
  v7 = iconst.i8 5
  jmp b1(v4)
b1(v8: i64):
  v9 = icmp.ult v8, v3
  br v9, b3, b2
b2:
  ret
b3:
  v10 = ptradd v0, v8 * 1 inbounds
  v11 = load.i8 v10 align 0
  v12 = icmp.sgt v11, v6
  br v12, b4, b5
b4:
  v13 = ptradd v1, v8 * 1 inbounds
  v14 = load.i8 v13 align 0
  v15 = icmp.eq v14, v7
  v16 = ptradd v2, v8 * 1 inbounds
  store v15, v16 align 0
  jmp b5
b5:
  v17 = add.i64 v8, v5
  jmp b1(v17)
fn @drive
  sig (i64) -> i64
  slot s0 size 1024 align 3
  slot s1 size 64 align 0
  slot s2 size 64 align 0
  slot s3 size 64 align 0
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = slotaddr s3
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  v7 = iconst.i64 64
  v8 = iconst.i64 7
  v9 = iconst.i64 3
  v10 = iconst.i8 9
  v11 = iconst.i64 100
  jmp b1(v5)
b1(v12: i64):
  v13 = icmp.ult v12, v7
  br v13, b2, b3
b2:
  v14 = urem.i64 v12, v8
  v15 = add.i64 v14, v11
  v16 = shl.i64 v15, v9
  v17 = or.i64 v16, v14
  v18 = ptradd v1, v12 * 16
  store v17, v18 align 3
  store v15, v18+8 align 3
  v19 = trunc.i8 v14
  v20 = sub.i8 v19, v10
  v21 = xor.i8 v19, v10
  v22 = ptradd v2, v12 * 1
  store v20, v22 align 0
  v23 = ptradd v3, v12 * 1
  store v19, v23 align 0
  v24 = ptradd v4, v12 * 1
  store v21, v24 align 0
  v25 = add.i64 v12, v6
  jmp b1(v25)
b3:
  call @strip_strided(v1, v0) : (ptr, i64) -> void
  call @cond_bool(v2, v3, v4, v0) : (ptr, ptr, ptr, i64) -> void
  jmp b4(v5, v5)
b4(v26: i64, v27: i64):
  v28 = icmp.ult v26, v7
  br v28, b5, b6
b5:
  v29 = ptradd v1, v26 * 16
  v30 = load.i64 v29 align 3
  v31 = load.i64 v29+8 align 3
  v32 = ptradd v4, v26 * 1
  v33 = load.i8 v32 align 0
  v34 = zext.i64 v33
  v35 = xor.i64 v30, v31
  v36 = add.i64 v27, v35
  v37 = shl.i64 v36, v6
  v38 = xor.i64 v37, v34
  v39 = add.i64 v26, v6
  jmp b4(v39, v38)
b6:
  ret v27
)";
    let (b, a) = optimized_with(src, VECTOR, 16, VOPS_ALL, 4, false);
    for n in [0u64, 1, 7, 16, 20, 32, 48, 52] {
        let args: []u64 = [n];
        same_as(&b, &a, "drive", args);
    }
}

// Gap 8: `carry_forward` forwards loop-carried `cs[j]` -> `cs[j - 1]` (store-to-load) and
// `ps[j]` -> `ps[j - 1]` (load-to-load) across disjoint swapped buffers, leaving only one load in the loop.
@test
fn carry_forward_swapped_rows_eliminates_lagged_loads() {
    let src = M"(lir ptr 8
sym @row_step fn global
sym @drive fn global
fn @row_step
  sig (ptr, ptr, i64) -> i32
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 1
  v4 = iconst.i32 1
  v5 = icmp.ult v3, v2
  br v5, b1(v3), b2
b1(v6: i64):
  v7 = sub.i64 v6, v3
  v8 = ptradd v0, v6 * 4
  v9 = load.i32 v8 align 2
  v10 = ptradd v0, v7 * 4
  v11 = load.i32 v10 align 2
  v12 = ptradd v1, v7 * 4
  v13 = load.i32 v12 align 2
  v14 = add.i32 v9, v11
  v15 = add.i32 v14, v13
  v16 = add.i32 v15, v4
  v17 = ptradd v1, v6 * 4
  store v16, v17 align 2
  v18 = add.i64 v6, v3
  v19 = icmp.ult v18, v2
  br v19, b1(v18), b2
b2:
  v20 = sub.i64 v2, v3
  v21 = ptradd v1, v20 * 4
  v22 = load.i32 v21 align 2
  ret v22
fn @drive
  sig (i64) -> i32
  slot s0 size 128 align 2
  slot s1 size 128 align 2
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 32
  jmp b1(v3)
b1(v6: i64):
  v7 = icmp.ult v6, v5
  br v7, b2, b3
b2:
  v8 = trunc.i32 v6
  v9 = ptradd v1, v6 * 4
  store v8, v9 align 2
  v10 = ptradd v2, v6 * 4
  store v8, v10 align 2
  v11 = add.i64 v6, v4
  jmp b1(v11)
b3:
  v12 = call.i32 @row_step(v1, v2, v0) : (ptr, ptr, i64) -> i32
  ret v12
)";
    let (b, a) = optimized_with(src, VECTOR, 16, 0, 1, false);
    // In `drive` (where `row_step` is inlined or called on disjoint slots `s0`/`s1`), test `carry_forward`
    // directly on a function with two `noalias` / disjoint slots: verify semantic equivalence first.
    for n in [1u64, 2, 5, 10, 32] {
        let args: []u64 = [n];
        same_as(&b, &a, "drive", args);
    }
    // Directly verify on two fresh slots inside one function that `carry_forward` removes both lagged loads
    // from the loop body (1 load left instead of 3).
    let single = M"(lir ptr 8
sym @dp_slots fn global
fn @dp_slots
  sig (i64) -> i32
  slot s0 size 128 align 2
  slot s1 size 128 align 2
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 7
  v6 = iconst.i32 3
  store v5, v1 align 2
  store v6, v2 align 2
  v7 = icmp.ult v4, v0
  br v7, b1(v4), b2
b1(v8: i64):
  v9 = sub.i64 v8, v4
  v10 = ptradd v1, v8 * 4
  v11 = load.i32 v10 align 2
  v12 = ptradd v1, v9 * 4
  v13 = load.i32 v12 align 2
  v14 = ptradd v2, v9 * 4
  v15 = load.i32 v14 align 2
  v16 = add.i32 v11, v13
  v17 = add.i32 v16, v15
  v18 = ptradd v2, v8 * 4
  store v17, v18 align 2
  v19 = add.i64 v8, v4
  v20 = icmp.ult v19, v0
  br v20, b1(v19), b2
b2:
  v21 = sub.i64 v0, v4
  v22 = ptradd v2, v21 * 4
  v23 = load.i32 v22 align 2
  ret v23
)";
    let (sb, sa) = optimized_with(single, VECTOR, 16, 0, 1, false);
    let mut loop_loads: u32 = 0;
    for s in 0..sa.syms.len() {
        if sa.spell(sa.syms[s].name) == "dp_slots" {
            let bd = &sa.bodies[sa.syms[s].def as usize];
            for k in 0..bd.blocks.len() {
                let bk = bd.blocks[k];
                let mut has_self_edge = false;
                let term = bd.insts[(bk.start + bk.len - 1) as usize];
                for e in 0..edge_count(term) {
                    if bd.edge_target(edge_of(bd, term, e)) == k as u32 {
                        has_self_edge = true;
                    }
                }
                if has_self_edge {
                    for i in bk.start..bk.start + bk.len {
                        if bd.insts[i as usize].op == O_LOAD {
                            loop_loads += 1;
                        }
                    }
                }
            }
        }
    }
    assert_eq(loop_loads, 1);
    for n in [1u64, 2, 4, 8, 16] {
        let args: []u64 = [n];
        same_as(&sb, &sa, "dp_slots", args);
    }
}

// Hillis-Steele pure associative prefix scans (`+`, `^`, unsigned `min`): vectorizes inclusive prefix scans
// stored back to memory and matches scalar execution across every tail length.
@test
fn prefix_scan_pure_associative_ops() {
    let src = M"(lir ptr 8
sym @ps_add fn global
sym @ps_xor fn global
sym @ps_min fn global
sym @drive fn global
fn @ps_add
  sig (ptr, ptr, i64, i32) -> i32
b0(v0: ptr, v1: ptr, v2: i64, v3: i32):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  jmp b1(v4, v3)
b1(v6: i64, v7: i32):
  v8 = icmp.ult v6, v2
  br v8, b2, b3(v7)
b2:
  v9 = ptradd v0, v6 * 4
  v10 = load.i32 v9 align 2
  v11 = add.i32 v7, v10
  v12 = ptradd v1, v6 * 4
  store v11, v12 align 2
  v13 = add.i64 v6, v5
  jmp b1(v13, v11)
b3(v14: i32):
  ret v14
fn @ps_xor
  sig (ptr, ptr, i64, i32) -> i32
b0(v0: ptr, v1: ptr, v2: i64, v3: i32):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  jmp b1(v4, v3)
b1(v6: i64, v7: i32):
  v8 = icmp.ult v6, v2
  br v8, b2, b3(v7)
b2:
  v9 = ptradd v0, v6 * 4
  v10 = load.i32 v9 align 2
  v11 = xor.i32 v7, v10
  v12 = ptradd v1, v6 * 4
  store v11, v12 align 2
  v13 = add.i64 v6, v5
  jmp b1(v13, v11)
b3(v14: i32):
  ret v14
fn @ps_min
  sig (ptr, ptr, i64, i32) -> i32
b0(v0: ptr, v1: ptr, v2: i64, v3: i32):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  jmp b1(v4, v3)
b1(v6: i64, v7: i32):
  v8 = icmp.ult v6, v2
  br v8, b2, b3(v7)
b2:
  v9 = ptradd v0, v6 * 4
  v10 = load.i32 v9 align 2
  v11 = icmp.ult v10, v7
  v12 = select.i32 v11, v10, v7
  v13 = ptradd v1, v6 * 4
  store v12, v13 align 2
  v14 = add.i64 v6, v5
  jmp b1(v14, v12)
b3(v15: i32):
  ret v15
fn @drive
  sig (i64) -> i32
  slot s0 size 256 align 2
  slot s1 size 256 align 2
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 64
  v6 = iconst.i32 100
  v7 = iconst.i32 7
  v8 = iconst.i32 37
  jmp b1(v3)
b1(v9: i64):
  v10 = icmp.ult v9, v5
  br v10, b2, b3
b2:
  v11 = trunc.i32 v9
  v12 = mul.i32 v11, v7
  v13 = xor.i32 v12, v8
  v14 = ptradd v1, v9 * 4
  store v13, v14 align 2
  v15 = add.i64 v9, v4
  jmp b1(v15)
b3:
  v16 = call.i32 @ps_add(v1, v2, v0, v7) : (ptr, ptr, i64, i32) -> i32
  v17 = call.i32 @ps_xor(v2, v1, v0, v8) : (ptr, ptr, i64, i32) -> i32
  v18 = call.i32 @ps_min(v1, v2, v0, v6) : (ptr, ptr, i64, i32) -> i32
  v19 = xor.i32 v16, v17
  v20 = add.i32 v19, v18
  ret v20
)";
    let (b, a) = optimized_with(src, VECTOR, 16, VOPS_ALL, 1, false);
    for fname in ["ps_add", "ps_xor", "ps_min"] {
        let tf = text_of(&a, fname);
        assert(count(&tf, "vop.shuffle") > 0, tf.as_str());
    }
    for n in [0u64, 1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 33, 64] {
        let args: []u64 = [n];
        same_as(&b, &a, "drive", args);
    }
}

// Hillis-Steele constant-step affine prefix `min`: vectorizes `add.nuw` (handling near-UMAX lanes via
// saturating shifts) and refuses wrapping `add` without `nuw`.
@test
fn prefix_scan_affine_minmax_and_wrapping_refusal() {
    let src = M"(lir ptr 8
sym @affine_nuw fn global
sym @affine_wrap fn global
sym @drive fn global
fn @affine_nuw
  sig (ptr, ptr, i64, i32) -> i32
b0(v0: ptr, v1: ptr, v2: i64, v3: i32):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i32 3
  jmp b1(v4, v3)
b1(v7: i64, v8: i32):
  v9 = icmp.ult v7, v2
  br v9, b2, b3(v8)
b2:
  v10 = ptradd v0, v7 * 4
  v11 = load.i32 v10 align 2
  v12 = add.nuw.i32 v8, v6
  v13 = icmp.ult v11, v12
  v14 = select.i32 v13, v11, v12
  v15 = ptradd v1, v7 * 4
  store v14, v15 align 2
  v16 = add.i64 v7, v5
  jmp b1(v16, v14)
b3(v17: i32):
  ret v17
fn @affine_wrap
  sig (ptr, ptr, i64, i32) -> i32
b0(v0: ptr, v1: ptr, v2: i64, v3: i32):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i32 1
  jmp b1(v4, v3)
b1(v7: i64, v8: i32):
  v9 = icmp.ult v7, v2
  br v9, b2, b3(v8)
b2:
  v10 = ptradd v0, v7 * 4
  v11 = load.i32 v10 align 2
  v12 = add.i32 v8, v6
  v13 = icmp.ult v11, v12
  v14 = select.i32 v13, v11, v12
  v15 = ptradd v1, v7 * 4
  store v14, v15 align 2
  v16 = add.i64 v7, v5
  jmp b1(v16, v14)
b3(v17: i32):
  ret v17
fn @drive
  sig (i64) -> i32
  slot s0 size 256 align 2
  slot s1 size 256 align 2
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 64
  v6 = iconst.i32 4294967295
  v7 = iconst.i32 10
  v8 = iconst.i64 5
  jmp b1(v3)
b1(v9: i64):
  v10 = icmp.ult v9, v5
  br v10, b2, b3
b2:
  v11 = urem.i64 v9, v8
  v12 = icmp.eq v11, v3
  v13 = select.i32 v12, v6, v7
  v14 = ptradd v1, v9 * 4
  store v13, v14 align 2
  v15 = add.i64 v9, v4
  jmp b1(v15)
b3:
  v16 = call.i32 @affine_nuw(v1, v2, v0, v7) : (ptr, ptr, i64, i32) -> i32
  v17 = call.i32 @affine_wrap(v1, v2, v0, v6) : (ptr, ptr, i64, i32) -> i32
  v18 = add.i32 v16, v17
  ret v18
)";
    let (b, a) = optimized_with(src, VECTOR, 16, VOPS_ALL, 1, false);
    let tnuw = text_of(&a, "affine_nuw");
    let twrap = text_of(&a, "affine_wrap");
    assert(count(&tnuw, "v4i32") > 0, tnuw.as_str());
    assert(count(&twrap, "v4i32") == 0, twrap.as_str());
    for n in [0u64, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 33, 64] {
        let args: []u64 = [n];
        same_as(&b, &a, "drive", args);
    }
}

// Scalar Levenshtein inner loop (`diag = up` first-order recurrence + `left = min(min(up + 1, diag + cost), left + 1)`
// with `nuw` + `curr[j + 1] = left`) auto-vectorizes via Hillis-Steele affine prefix scan.
const LEV_SCAN_LIR: str = M"(lir ptr 8
sym @lev_row fn global
sym @drive fn global
fn @lev_row
  sig (ptr, ptr, ptr, i64, i8, i32, i32) -> i32
b0(v0: ptr, v1: ptr, v2: ptr, v3: i64, v4: i8, v5: i32, v6: i32):
  v7 = iconst.i64 0
  v8 = iconst.i64 1
  v9 = iconst.i32 0
  v10 = iconst.i32 1
  jmp b1(v7, v5, v6)
b1(v11: i64, v12: i32, v13: i32):
  v14 = icmp.ult v11, v3
  br v14, b2, b3(v12)
b2:
  v15 = add.i64 v11, v8
  v16 = ptradd v0, v15 * 4
  v17 = load.i32 v16 align 2
  v18 = ptradd v2, v11 * 1
  v19 = load.i8 v18 align 0
  v20 = icmp.ne v19, v4
  v21 = select.i32 v20, v10, v9
  v22 = add.nuw.i32 v17, v10
  v23 = add.nuw.i32 v12, v10
  v24 = add.nuw.i32 v13, v21
  v25 = icmp.ult v22, v23
  v26 = select.i32 v25, v22, v23
  v27 = icmp.ult v26, v24
  v28 = select.i32 v27, v26, v24
  v29 = ptradd v1, v15 * 4
  store v28, v29 align 2
  jmp b1(v15, v28, v17)
b3(v30: i32):
  ret v30
fn @drive
  sig (i64) -> i32
  slot s0 size 260 align 2
  slot s1 size 260 align 2
  slot s2 size 64 align 0
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i64 65
  v7 = iconst.i64 64
  v8 = iconst.i8 97
  v9 = iconst.i8 3
  v10 = iconst.i32 5
  jmp b1(v4)
b1(v11: i64):
  v12 = icmp.ult v11, v6
  br v12, b2, b3(v4)
b2:
  v13 = trunc.i32 v11
  v14 = ptradd v1, v11 * 4
  store v13, v14 align 2
  v15 = add.i64 v11, v5
  jmp b1(v15)
b3(v16: i64):
  v17 = icmp.ult v16, v7
  br v17, b4, b5
b4:
  v18 = trunc.i8 v16
  v19 = and.i8 v18, v9
  v20 = add.i8 v19, v8
  v21 = ptradd v3, v16 * 1
  store v20, v21 align 0
  v22 = add.i64 v16, v5
  jmp b3(v22)
b5:
  v23 = iconst.i32 0
  v24 = call.i32 @lev_row(v1, v2, v3, v0, v8, v10, v23) : (ptr, ptr, ptr, i64, i8, i32, i32) -> i32
  ret v24
)";

@test
fn prefix_scan_levenshtein_row_shape() {
    let src = LEV_SCAN_LIR;
    let (b, a) = optimized_with(src, VECTOR, 16, VOPS_ALL, 1, false);
    let tf = text_of(&a, "lev_row");
    assert(count(&tf, "v4i32") > 0, tf.as_str());
    for n in [0u64, 1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 32, 33, 64] {
        let args: []u64 = [n];
        same_as(&b, &a, "drive", args);
    }
}

// Hillis-Steele prefix-scan vectorization caps interleaved copies (<= 2) to prevent vector register spills
// even when the loop interleave budget allows 4 copies.
@test
fn gap9_prefix_scan_copies_capped() {
    let src = LEV_SCAN_LIR;
    let bu = lu::Budgets {
        peel: 0,
        partial: 0,
        version: 0,
        version_checks: u32::MAX,
        unswitch: 0,
        rotate: 0,
        vector: 200,
        interleave: 4,
        fin: 0,
    };
    let (b, a) = optimized_with(src, bu, 16, VOPS_ALL, 4, false);
    let tf = text_of(&a, "lev_row");
    assert(count(&tf, "v4i32") > 0, tf.as_str());
    // Capped at <= 2 copies: at most 2 vector loads of the input row in the vector loop (never 4x).
    assert(count(&tf, "load.v4i32") <= 2, tf.as_str());
    for n in [0u64, 1, 4, 8, 15, 16, 33, 64] {
        let args: []u64 = [n];
        same_as(&b, &a, "drive", args);
    }
}

// Dead `memset` immediately overwritten by a full `0..n` store loop is eliminated, while a `memset`
// whose zeroed elements are read before overwrite is preserved.
@test
fn gap11b_dead_memset_before_full_overwrite() {
    let src = M"(lir ptr 8
sym @overwrite_all fn global
sym @read_first fn global
fn @overwrite_all
  sig (i64) -> i32
  slot s0 size 128 align 2
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i8 0
  v3 = iconst.i64 4
  v4 = mul.i64 v0, v3
  memset v1, v2, v4
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  jmp b1(v5)
b1(v7: i64):
  v8 = icmp.ult v7, v0
  br v8, b2, b3
b2:
  v9 = trunc.i32 v7
  v10 = ptradd v1, v7 * 4
  store v9, v10 align 2
  v11 = add.i64 v7, v6
  jmp b1(v11)
b3:
  v12 = load.i32 v1 align 2
  ret v12
fn @read_first
  sig (i64) -> i32
  slot s0 size 128 align 2
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i8 0
  v3 = iconst.i64 4
  v4 = mul.i64 v0, v3
  memset v1, v2, v4
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  v7 = iconst.i32 1
  jmp b1(v5)
b1(v8: i64):
  v9 = icmp.ult v8, v0
  br v9, b2, b3
b2:
  v10 = ptradd v1, v8 * 4
  v11 = load.i32 v10 align 2
  v12 = add.i32 v11, v7
  store v12, v10 align 2
  v13 = add.i64 v8, v6
  jmp b1(v13)
b3:
  v14 = load.i32 v1 align 2
  ret v14
)";
    let (b, a) = optimized(src, FIN_ONLY);
    let t_over = text_of(&a, "overwrite_all");
    let t_read = text_of(&a, "read_first");
    assert(count(&t_over, "memset") == 0, t_over.as_str());
    assert(count(&t_read, "memset") == 1, t_read.as_str());
    for n in [1u64, 4, 16, 32] {
        let args: []u64 = [n];
        same_as(&b, &a, "overwrite_all", args);
        same_as(&b, &a, "read_first", args);
    }
}

// Prefix-scan S1+S2: 2x interleaved `v4i32` affine min-prefix scan reassociates the carry across
// copies (`splat(vextract(v, 3))` off the carried critical path) and emits a 4-wide vector epilogue.
@test
fn pscan_carry_reassoc_and_epilogue() {
    let src = M"(lir ptr 8
sym @scan_min fn global
fn @scan_min
  sig (i64, i32) -> i32
  slot s0 size 128 align 4
b0(v0: i64, v1: i32):
  v2 = slotaddr s0
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 1
  v6 = iconst.i32 7
  jmp b1(v3)
b1(v7: i64):
  v8 = icmp.ult v7, v0
  br v8, b2, b3
b2:
  v9 = trunc.i32 v7
  v10 = xor.i32 v9, v6
  v11 = ptradd v2, v7 * 4
  store v10, v11 align 2
  v12 = add.i64 v7, v4
  jmp b1(v12)
b3:
  jmp b4(v3, v1)
b4(v13: i64, v14: i32):
  v15 = icmp.ult v13, v0
  br v15, b5, b6
b5:
  v16 = ptradd v2, v13 * 4
  v17 = load.i32 v16 align 2
  v18 = add.nuw.i32 v14, v5
  v19 = icmp.ult v17, v18
  v20 = select.i32 v19, v17, v18
  store v20, v16 align 2
  v21 = add.i64 v13, v4
  jmp b4(v21, v20)
b6:
  ret v14
)";
    let (b, a) = optimized(src, VECTOR);
    let tf = text_of(&a, "scan_min");
    // Main 8-wide (2x v4i32) loop + 4-wide (1x v4i32) epilogue both emit `vextract.3.i32` + `splat.v4i32`.
    assert(count(&tf, "vextract.3.i32") >= 3, tf.as_str());
    assert(count(&tf, "splat.v4i32") >= 3, tf.as_str());
    for n in [0u64, 1, 3, 4, 5, 7, 8, 9, 12, 15, 16, 17, 23, 32] {
        for init in [0u64, 10, 4294967293] {
            let args: []u64 = [n, init];
            same_as(&b, &a, "scan_min", args);
        }
    }
}

@test
fn converging_two_pointer_reverse_and_palindrome() {
    let src = M"(lir ptr 8
sym @reverse_i32_zero fn global
fn @reverse_i32_zero
  sig (ptr, i64) -> void
  ref p0 4 noalias
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = icmp.ule v1, v3
  br v4, b4, b1
b1:
  v5 = sub.i64 v1, v3
  jmp b2(v2, v5)
b2(v6: i64, v7: i64):
  v8 = icmp.ult v6, v7
  br v8, b3, b4
b3:
  v9 = ptradd v0, v6 * 4
  v10 = load.i32 v9 align 2
  v11 = ptradd v0, v7 * 4
  v12 = load.i32 v11 align 2
  store v12, v9 align 2
  store v10, v11 align 2
  v13 = add.i64 v6, v3
  v14 = sub.i64 v7, v3
  jmp b2(v13, v14)
b4:
  ret

sym @reverse_i32_subrange fn global
fn @reverse_i32_subrange
  sig (ptr, i64, i64) -> void
  ref p0 4 noalias
b0(v0: ptr, v1: i64, v2: i64):
  v3 = iconst.i64 1
  v4 = icmp.ule v2, v1
  br v4, b4, b1
b1:
  v5 = sub.i64 v2, v3
  jmp b2(v1, v5)
b2(v6: i64, v7: i64):
  v8 = icmp.ult v6, v7
  br v8, b3, b4
b3:
  v9 = ptradd v0, v6 * 4
  v10 = load.i32 v9 align 2
  v11 = ptradd v0, v7 * 4
  v12 = load.i32 v11 align 2
  store v12, v9 align 2
  store v10, v11 align 2
  v13 = add.i64 v6, v3
  v14 = sub.i64 v7, v3
  jmp b2(v13, v14)
b4:
  ret

sym @is_palindrome_u8 fn global
fn @is_palindrome_u8
  sig (ptr, i64) -> i64
  ref p0 1 readonly
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = icmp.ule v1, v3
  br v4, b5, b1
b1:
  v5 = sub.i64 v1, v3
  jmp b2(v2, v5)
b2(v6: i64, v7: i64):
  v8 = icmp.ult v6, v7
  br v8, b3, b5
b3:
  v9 = ptradd v0, v6 * 1
  v10 = load.i8 v9 align 0
  v11 = ptradd v0, v7 * 1
  v12 = load.i8 v11 align 0
  v13 = icmp.eq v10, v12
  v14 = add.i64 v6, v3
  v15 = sub.i64 v7, v3
  br v13, b2(v14, v15), b4
b4:
  ret v2
b5:
  ret v3

sym @check_rev_zero fn global
fn @check_rev_zero
  sig (i64) -> i64
  slot s0 size 400 align 2
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jmp b1(v2)
b1(v4: i64):
  v5 = icmp.ult v4, v0
  br v5, b2, b3
b2:
  v6 = trunc.i32 v4
  v7 = ptradd v1, v4 * 4
  store v6, v7 align 2
  v8 = add.i64 v4, v3
  jmp b1(v8)
b3:
  call @reverse_i32_zero(v1, v0) : (ptr, i64) -> void
  jmp b4(v2, v2)
b4(v9: i64, v10: i64):
  v11 = icmp.ult v9, v0
  br v11, b5, b6
b5:
  v12 = ptradd v1, v9 * 4
  v13 = load.i32 v12 align 2
  v14 = zext.i64 v13
  v15 = iconst.i64 131
  v16 = mul.i64 v10, v15
  v17 = add.i64 v16, v14
  v18 = add.i64 v9, v3
  jmp b4(v18, v17)
b6:
  ret v10

sym @check_rev_sub fn global
fn @check_rev_sub
  sig (i64, i64, i64) -> i64
  slot s0 size 400 align 2
b0(v0: i64, v1: i64, v2: i64):
  v3 = slotaddr s0
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  jmp b1(v4)
b1(v6: i64):
  v7 = icmp.ult v6, v0
  br v7, b2, b3
b2:
  v8 = trunc.i32 v6
  v9 = ptradd v3, v6 * 4
  store v8, v9 align 2
  v10 = add.i64 v6, v5
  jmp b1(v10)
b3:
  call @reverse_i32_subrange(v3, v1, v2) : (ptr, i64, i64) -> void
  jmp b4(v4, v4)
b4(v11: i64, v12: i64):
  v13 = icmp.ult v11, v0
  br v13, b5, b6
b5:
  v14 = ptradd v3, v11 * 4
  v15 = load.i32 v14 align 2
  v16 = zext.i64 v15
  v17 = iconst.i64 131
  v18 = mul.i64 v12, v17
  v19 = add.i64 v18, v16
  v20 = add.i64 v11, v5
  jmp b4(v20, v19)
b6:
  ret v12

sym @non_converging_step2 fn global
fn @non_converging_step2
  sig (ptr, i64) -> i64
  ref p0 1 readonly
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 2
  v5 = icmp.ule v1, v3
  br v5, b4(v2), b1
b1:
  v6 = sub.i64 v1, v3
  jmp b2(v2, v6, v2)
b2(v7: i64, v8: i64, v9: i64):
  v10 = icmp.ult v7, v8
  br v10, b3, b4(v9)
b3:
  v11 = ptradd v0, v7 * 1
  v12 = load.i8 v11 align 0
  v13 = zext.i64 v12
  v14 = ptradd v0, v8 * 1
  v15 = load.i8 v14 align 0
  v16 = zext.i64 v15
  v17 = add.i64 v13, v16
  v18 = add.i64 v9, v17
  v19 = add.i64 v7, v4
  v20 = sub.i64 v8, v3
  jmp b2(v19, v20, v18)
b4(v21: i64):
  ret v21

sym @check_pal fn global
fn @check_pal
  sig (i64, i64) -> i64
  slot s0 size 128 align 5
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i8 97
  v6 = iconst.i8 122
  jmp b1(v3)
b1(v7: i64):
  v8 = icmp.ult v7, v0
  br v8, b2, b3
b2:
  v9 = ptradd v2, v7 * 1
  store v5, v9 align 0
  v10 = add.i64 v7, v4
  jmp b1(v10)
b3:
  v11 = icmp.ult v1, v0
  br v11, b4, b5
b4:
  v12 = ptradd v2, v1 * 1
  store v6, v12 align 0
  jmp b5
b5:
  v13 = call.i64 @is_palindrome_u8(v2, v0) : (ptr, i64) -> i64
  v14 = call.i64 @non_converging_step2(v2, v0) : (ptr, i64) -> i64
  v15 = iconst.i64 8
  v16 = shl.i64 v14, v15
  v17 = or.i64 v13, v16
  ret v17
)";
    let (before, after) = optimized_for(src, VECTOR, 16, VOPS_ALL);
    let tz = text_of(&after, "reverse_i32_zero");
    assert(tz.contains("vop.swizzle") && tz.contains("load.v4i32") && !tz.contains("or.i8"), tz.as_str());
    let ts = text_of(&after, "reverse_i32_subrange");
    assert(ts.contains("vop.swizzle") && ts.contains("load.v4i32") && !ts.contains("or.i8"), ts.as_str());
    let tp = text_of(&after, "is_palindrome_u8");
    assert(tp.contains("vop.swizzle") && tp.contains("load.v16i8"), tp.as_str());
    let tn = text_of(&after, "non_converging_step2");
    assert(!tn.contains("lshr.i64") && !tn.contains("vop.swizzle"), tn.as_str());
    let lens: []u64 = [0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 31, 32, 33, 64, 65];
    for li in 0..lens.len() {
        let a1: []u64 = [lens[li]];
        same_as(&before, &after, "check_rev_zero", a1);
        let a_ok: []u64 = [lens[li], 999];
        same_as(&before, &after, "check_pal", a_ok);
        if lens[li] > 0 {
            let a_first: []u64 = [lens[li], 0];
            same_as(&before, &after, "check_pal", a_first);
            let a_mid: []u64 = [lens[li], lens[li] / 2];
            same_as(&before, &after, "check_pal", a_mid);
            let a_last: []u64 = [lens[li], lens[li] - 1];
            same_as(&before, &after, "check_pal", a_last);
        }
        if lens[li] >= 32 {
            let a_15: []u64 = [lens[li], 15];
            same_as(&before, &after, "check_pal", a_15);
            let a_16: []u64 = [lens[li], 16];
            same_as(&before, &after, "check_pal", a_16);
            let a_hi: []u64 = [lens[li], lens[li] - 17];
            same_as(&before, &after, "check_pal", a_hi);
        }
    }
    let sub1: []u64 = [65, 3, 62];
    same_as(&before, &after, "check_rev_sub", sub1);
    let sub2: []u64 = [65, 5, 5];
    same_as(&before, &after, "check_rev_sub", sub2);
    let sub3: []u64 = [65, 10, 6];
    same_as(&before, &after, "check_rev_sub", sub3);
    let sub4: []u64 = [65, 1, 34];
    same_as(&before, &after, "check_rev_sub", sub4);
}

@test
fn cross_loop_producer_consumer_fusion() {
    let src = M"(lir ptr 8
sym @map_sum_fused fn global noinline
sym @map_filter_sum_fused fn global noinline
sym @no_fuse_live_after fn global noinline
sym @no_fuse_reverse_idx fn global noinline
sym @no_fuse_mismatch_bound fn global noinline
sym @drive fn global

fn @map_sum_fused
  sig (ptr, i64) -> i64
  slot s0 size 512 align 8
b0(v0: ptr, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3)
b1(v5: i64):
  v6 = icmp.ult v5, v1
  br v6, b2, b3
b2:
  v7 = ptradd v0, v5 * 8
  v8 = load.i64 v7 align 3
  v9 = add.i64 v8, v8
  v10 = add.i64 v9, v4
  v11 = ptradd v2, v5 * 8
  store v10, v11 align 3
  v12 = add.i64 v5, v4
  jmp b1(v12)
b3:
  jmp b4(v3, v3)
b4(v13: i64, v14: i64):
  v15 = icmp.ult v13, v1
  br v15, b5, b6
b5:
  v16 = ptradd v2, v13 * 8
  v17 = load.i64 v16 align 3
  v18 = add.i64 v14, v17
  v19 = add.i64 v13, v4
  jmp b4(v19, v18)
b6:
  ret v14

fn @map_filter_sum_fused
  sig (ptr, i64, i64) -> i64
  slot s0 size 512 align 8
b0(v0: ptr, v1: i64, v2: i64):
  v3 = slotaddr s0
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i64 3
  jmp b1(v4)
b1(v7: i64):
  v8 = icmp.ult v7, v1
  br v8, b2, b3
b2:
  v9 = ptradd v0, v7 * 8
  v10 = load.i64 v9 align 3
  v11 = add.i64 v10, v6
  v12 = ptradd v3, v7 * 8
  store v11, v12 align 3
  v13 = add.i64 v7, v5
  jmp b1(v13)
b3:
  jmp b4(v4, v4)
b4(v14: i64, v15: i64):
  v16 = icmp.ult v14, v1
  br v16, b5, b6
b5:
  v17 = ptradd v3, v14 * 8
  v18 = load.i64 v17 align 3
  v19 = icmp.sgt v18, v2
  v20 = add.i64 v15, v18
  v21 = select.i64 v19, v20, v15
  v22 = add.i64 v14, v5
  jmp b4(v22, v21)
b6:
  ret v15

fn @no_fuse_live_after
  sig (ptr, i64) -> i64
  slot s0 size 512 align 8
b0(v0: ptr, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3)
b1(v5: i64):
  v6 = icmp.ult v5, v1
  br v6, b2, b3
b2:
  v7 = ptradd v0, v5 * 8
  v8 = load.i64 v7 align 3
  v9 = add.i64 v8, v4
  v10 = ptradd v2, v5 * 8
  store v9, v10 align 3
  v11 = add.i64 v5, v4
  jmp b1(v11)
b3:
  jmp b4(v3, v3)
b4(v12: i64, v13: i64):
  v14 = icmp.ult v12, v1
  br v14, b5, b6
b5:
  v15 = ptradd v2, v12 * 8
  v16 = load.i64 v15 align 3
  v17 = add.i64 v13, v16
  v18 = add.i64 v12, v4
  jmp b4(v18, v17)
b6:
  v19 = load.i64 v2 align 3
  v20 = add.i64 v13, v19
  ret v20

fn @no_fuse_reverse_idx
  sig (ptr, i64) -> i64
  slot s0 size 512 align 8
b0(v0: ptr, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3)
b1(v5: i64):
  v6 = icmp.ult v5, v1
  br v6, b2, b3
b2:
  v7 = ptradd v0, v5 * 8
  v8 = load.i64 v7 align 3
  v9 = add.i64 v8, v4
  v10 = ptradd v2, v5 * 8
  store v9, v10 align 3
  v11 = add.i64 v5, v4
  jmp b1(v11)
b3:
  jmp b4(v3, v3)
b4(v12: i64, v13: i64):
  v14 = icmp.ult v12, v1
  br v14, b5, b6
b5:
  v15 = sub.i64 v1, v4
  v16 = sub.i64 v15, v12
  v17 = ptradd v2, v16 * 8
  v18 = load.i64 v17 align 3
  v19 = add.i64 v13, v18
  v20 = add.i64 v12, v4
  jmp b4(v20, v19)
b6:
  ret v13

fn @no_fuse_mismatch_bound
  sig (ptr, i64, i64) -> i64
  slot s0 size 512 align 8
b0(v0: ptr, v1: i64, v2: i64):
  v3 = slotaddr s0
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  jmp b1(v4)
b1(v6: i64):
  v7 = icmp.ult v6, v1
  br v7, b2, b3
b2:
  v8 = ptradd v0, v6 * 8
  v9 = load.i64 v8 align 3
  v10 = add.i64 v9, v5
  v11 = ptradd v3, v6 * 8
  store v10, v11 align 3
  v12 = add.i64 v6, v5
  jmp b1(v12)
b3:
  jmp b4(v4, v4)
b4(v13: i64, v14: i64):
  v15 = icmp.ult v13, v2
  br v15, b5, b6
b5:
  v16 = ptradd v3, v13 * 8
  v17 = load.i64 v16 align 3
  v18 = add.i64 v14, v17
  v19 = add.i64 v13, v5
  jmp b4(v19, v18)
b6:
  ret v14

fn @drive
  sig (i64, i64) -> i64
  slot s0 size 512 align 8
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 7
  jmp b1(v3)
b1(v6: i64):
  v7 = icmp.ult v6, v0
  br v7, b2, b3
b2:
  v8 = mul.i64 v6, v5
  v9 = add.i64 v8, v1
  v10 = ptradd v2, v6 * 8
  store v9, v10 align 3
  v11 = add.i64 v6, v4
  jmp b1(v11)
b3:
  v12 = call.i64 @map_sum_fused(v2, v0) : (ptr, i64) -> i64
  v13 = call.i64 @map_filter_sum_fused(v2, v0, v1) : (ptr, i64, i64) -> i64
  v14 = call.i64 @no_fuse_live_after(v2, v0) : (ptr, i64) -> i64
  v15 = call.i64 @no_fuse_reverse_idx(v2, v0) : (ptr, i64) -> i64
  v16 = call.i64 @no_fuse_mismatch_bound(v2, v0, v0) : (ptr, i64, i64) -> i64
  v17 = add.i64 v12, v13
  v18 = xor.i64 v17, v14
  v19 = add.i64 v18, v15
  v20 = xor.i64 v19, v16
  ret v20
)";
    let (before, after) = optimized_with(src, VECTOR, 16, VOPS_ALL, 0, false);
    // Positive cases: intermediate stack slot is completely eliminated and the fused loop vectorizes!
    let t_ms = text_of(&after, "map_sum_fused");
    assert(!t_ms.contains("slotaddr") && !t_ms.contains("store ") && t_ms.contains("load.v2i64"), t_ms.as_str());
    let t_mfs = text_of(&after, "map_filter_sum_fused");
    assert(!t_mfs.contains("slotaddr") && !t_mfs.contains("store ") && t_mfs.contains("load.v2i64"), t_mfs.as_str());
    // Negative cases: must NOT drop the intermediate stack slot.
    let t_live = text_of(&after, "no_fuse_live_after");
    assert(t_live.contains("slotaddr"), t_live.as_str());
    let t_rev = text_of(&after, "no_fuse_reverse_idx");
    assert(t_rev.contains("slotaddr"), t_rev.as_str());
    let t_bnd = text_of(&after, "no_fuse_mismatch_bound");
    assert(t_bnd.contains("slotaddr"), t_bnd.as_str());
    // Exact semantic equivalence across edge lengths (note `no_fuse_live_after` reads `s0[0]` so test n >= 1).
    for n in [1u64, 2, 3, 4, 7, 16, 33, 64] {
        let args: []u64 = [n, 15];
        same_as(&before, &after, "drive", args);
    }
}
