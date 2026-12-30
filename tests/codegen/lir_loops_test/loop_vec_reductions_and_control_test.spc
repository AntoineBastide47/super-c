// LIR core loop vectorization: selects, switches/branches, ordered/conditional/argmin
// reductions, splat fills, triangular/invariant loads, cost model, and `nofull` push.
import tests::codegen::lir_loops_test::helpers as *;
import lir::ir as *;
import lir::verify as verify;
import lir::parse as lparse;
import lir::opt as lopt;
import lir::run as lrun;
import lir::inline as il;
import lir::loops as lu;

// A loop whose lanes pick by a comparison vectorizes: a float `max(x, 0)` map (`vcmp` of floats, `vsel`),
// and an integer sum of the values inside a range else the bound (two masks `and`ed, a select into a
// reduction).
@test
fn a_loop_of_selects_vectorizes() {
    let src = M"(lir ptr 8
sym @relu fn global noinline
sym @clamp fn global noinline
sym @fill fn global noinline
sym @drive fn global
sym @drive2 fn global
fn @relu
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = fconst.f32 0x0
  jmp b1(v3)
b1(v6: i64):
  v7 = icmp.ult v6, v2
  br v7, b2, b3
b2:
  v8 = ptradd v1, v6 * 4
  v9 = load.f32 v8 align 2
  v10 = fcmp.ogt v9, v5
  v11 = select.f32 v10, v9, v5
  v12 = ptradd v0, v6 * 4
  store v11, v12 align 2
  v13 = add.i64 v6, v4
  jmp b1(v13)
b3:
  ret
fn @clamp
  sig (ptr, i64, i32) -> i32
b0(v0: ptr, v1: i64, v2: i32):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 0
  jmp b1(v3, v5)
b1(v6: i64, v7: i32):
  v8 = icmp.ult v6, v1
  br v8, b2, b3
b2:
  v9 = ptradd v0, v6 * 4
  v10 = load.i32 v9 align 2
  v11 = icmp.slt v10, v2
  v12 = icmp.sgt v10, v5
  v13 = and.i8 v11, v12
  v14 = select.i32 v13, v10, v2
  v15 = add.i32 v7, v14
  v16 = add.i64 v6, v4
  jmp b1(v16, v15)
b3:
  ret v7
fn @fill
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 5
  v6 = iconst.i32 100
  jmp b1(v3)
b1(v7: i64):
  v8 = icmp.ult v7, v2
  br v8, b2, b3
b2:
  v9 = trunc.i32 v7
  v10 = mul.i32 v9, v5
  v11 = sub.i32 v10, v6
  v12 = ptradd v0, v7 * 4
  store v11, v12 align 2
  v13 = sitofp.f32 v11
  v14 = ptradd v1, v7 * 4
  store v13, v14 align 2
  v15 = add.i64 v7, v4
  jmp b1(v15)
b3:
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 256 align 3
  slot s1 size 256 align 3
  slot s2 size 256 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = iconst.i64 64
  call @fill(v1, v2, v4) : (ptr, ptr, i64) -> void
  call @relu(v3, v2, v0) : (ptr, ptr, i64) -> void
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  jmp b1(v5, v5)
b1(v7: i64, v8: i64):
  v9 = icmp.ult v7, v0
  br v9, b2, b3
b2:
  v10 = ptradd v3, v7 * 4
  v11 = load.i32 v10 align 2
  v12 = sext.i64 v11
  v13 = mul.i64 v12, v7
  v14 = add.i64 v8, v13
  v15 = add.i64 v7, v6
  jmp b1(v15, v14)
b3:
  ret v8
fn @drive2
  sig (i64, i32) -> i32
  slot s0 size 256 align 3
  slot s1 size 256 align 3
b0(v0: i64, v1: i32):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = iconst.i64 64
  call @fill(v2, v3, v4) : (ptr, ptr, i64) -> void
  v5 = call.i32 @clamp(v2, v0, v1) : (ptr, i64, i32) -> i32
  ret v5
)";
    let (b, a) = optimized(src, VECTOR);
    let r = text_of(&a, "relu");
    assert(r.contains("vcmp.ogt.v4i32") && r.contains("vsel.v4f32"), r.as_str());
    let c = text_of(&a, "clamp");
    assert(c.contains("and.v4i32") && c.contains("vsel.v4i32"), c.as_str());
    // `drive` sums the bits of the first `n` results, each times its index.
    let lens: [u64; 5] = [0, 3, 8, 13, 64];
    for k in 0..5usize {
        let n = unsafe lens[k];
        let args: []u64 = [n];
        same_as(&b, &a, "drive", args);
        let bounds: [u64; 3] = [50, 0, 0xFFFFFF9C];
        for q in 0..3usize {
            let args2: []u64 = [n, unsafe bounds[q]];
            same_as(&b, &a, "drive2", args2);
        }
    }
}

// A loop over secret bytes as the lowering gives it, each read of a `Secret` marked: the mark of the wide
// `xor`, whose operands are marked, goes (`opt::marked`), so the operation narrows to the bytes, and the
// vectorizer widens the marks with the lanes, which stay marked for the constant-time check (`lir::ct`).
@test
fn a_loop_over_secrets_narrows_and_vectorizes() {
    let (_, a) = optimized(
        M"(lir ptr 8
sym @x fn global
fn @x
  sig (ptr, ptr, i64) -> void
  ct
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3)
b1(v5: i64):
  v6 = icmp.ult v5, v2
  br v6, b2, b3
b2:
  v7 = ptradd v0, v5 * 1
  v8 = load.i8 v7 align 0
  v9 = secret.i8 v8
  v10 = zext.i64 v9
  v11 = ptradd v1, v5 * 1
  v12 = load.i8 v11 align 0
  v13 = secret.i8 v12
  v14 = zext.i64 v13
  v15 = xor.i64 v10, v14
  v16 = secret.i64 v15
  v17 = trunc.i8 v16
  store v17, v7 align 0
  v18 = add.i64 v5, v4
  jmp b1(v18)
b3:
  ret
)",
        VECTOR,
    );
    let x = text_of(&a, "x");
    let t = x.as_str();
    assert(
        t.contains("xor.v16i8") && t.contains("secret.v16i8") && !t.contains("secret.i64") && !t.contains("xor.i64"),
        t,
    );
}

// A loop whose body branches vectorizes as one block of selects: each side's float arithmetic runs for
// every lane, the side's value picked by the condition's mask. A side that loads an element no iteration
// reads otherwise keeps the branch, and the loop stays scalar.
@test
fn a_loop_with_a_branch_vectorizes_as_selects() {
    let src = M"(lir ptr 8
sym @f fn global noinline
sym @g fn global noinline
sym @fill fn global noinline
sym @drive fn global
sym @drive2 fn global
fn @f
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = fconst.f32 0x0
  v6 = fconst.f32 0x40000000
  jmp b1(v3)
b1(v7: i64):
  v8 = icmp.ult v7, v2
  br v8, b2, b6
b2:
  v9 = ptradd v1, v7 * 4
  v10 = load.f32 v9 align 2
  v11 = fcmp.ogt v10, v5
  br v11, b3, b4
b3:
  v12 = fmul.f32 v10, v6
  jmp b5(v12)
b4:
  v13 = fsub.f32 v5, v10
  jmp b5(v13)
b5(v14: f32):
  v15 = ptradd v0, v7 * 4
  store v14, v15 align 2
  v16 = add.i64 v7, v4
  jmp b1(v16)
b6:
  ret
fn @g
  sig (ptr, ptr, i64) -> i32
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 0
  jmp b1(v3, v5)
b1(v6: i64, v7: i32):
  v8 = icmp.ult v6, v2
  br v8, b2, b5
b2:
  v9 = ptradd v1, v6 * 4
  v10 = load.i32 v9 align 2
  v11 = icmp.ne v10, v5
  br v11, b3, b4(v7)
b3:
  v12 = ptradd v0, v6 * 4
  v13 = load.i32 v12 align 2
  v14 = add.i32 v7, v13
  jmp b4(v14)
b4(v15: i32):
  v16 = add.i64 v6, v4
  jmp b1(v16, v15)
b5:
  ret v7
fn @fill
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i32 7
  v5 = iconst.i32 30
  jmp b1(v2)
b1(v6: i64):
  v7 = icmp.ult v6, v1
  br v7, b2, b3
b2:
  v8 = trunc.i32 v6
  v9 = mul.i32 v8, v4
  v10 = sub.i32 v9, v5
  v11 = sitofp.f32 v10
  v12 = ptradd v0, v6 * 4
  store v11, v12 align 2
  v13 = add.i64 v6, v3
  jmp b1(v13)
b3:
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 256 align 3
  slot s1 size 256 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 64
  call @fill(v1, v3) : (ptr, i64) -> void
  call @f(v2, v1, v0) : (ptr, ptr, i64) -> void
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
  sig (i64) -> i32
  slot s0 size 256 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 64
  call @fill(v1, v2) : (ptr, i64) -> void
  v3 = call.i32 @g(v1, v1, v0) : (ptr, ptr, i64) -> i32
  ret v3
)";
    let (b, a) = optimized(src, VECTOR);
    let f = text_of(&a, "f");
    assert(f.contains("vsel.v4f32") && f.contains("fmul.v4f32") && f.contains("fsub.v4f32"), f.as_str());
    let g = text_of(&a, "g");
    assert(!g.contains("v4i32"), g.as_str());
    let lens: [u64; 5] = [0, 3, 8, 13, 64];
    for k in 0..5usize {
        let args: []u64 = [unsafe lens[k]];
        same_as(&b, &a, "drive", args);
        same_as(&b, &a, "drive2", args);
    }
}

// A counted loop over slices vectorizes: a sum (a reduction), and a map with a value from before the loop
// (a splat) that updates in place; the loop runs the iterations past the last whole group of vectors,
// and a guard keeps the vectors off a store range that overlaps a range the loop reads through another
// base. A float sum vectorizes only when reassociation is allowed; a loop that reads its counter as a
// value stays.
@test
fn a_counted_loop_over_slices_vectorizes() {
    let src = M"(lir ptr 8
sym @sum fn global noinline
sym @axpy fn global noinline
sym @fsum fn global noinline
sym @iota fn global noinline
sym @drive fn global
sym @drive2 fn global
fn @sum
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jmp b1(v2, v2)
b1(v4: i64, v5: i64):
  v6 = icmp.ult v4, v1
  br v6, b2, b3
b2:
  v7 = ptradd v0, v4 * 8
  v8 = load.i64 v7 align 3
  v9 = add.i64 v5, v8
  v10 = add.i64 v4, v3
  jmp b1(v10, v9)
b3:
  ret v5
fn @axpy
  sig (i32, ptr, ptr, i64) -> void
b0(v0: i32, v1: ptr, v2: ptr, v3: i64):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  jmp b1(v4)
b1(v6: i64):
  v7 = icmp.ult v6, v3
  br v7, b2, b3
b2:
  v8 = ptradd v1, v6 * 4
  v9 = load.i32 v8 align 2
  v10 = mul.i32 v0, v9
  v11 = ptradd v2, v6 * 4
  v12 = load.i32 v11 align 2
  v13 = add.i32 v10, v12
  store v13, v11 align 2
  v14 = add.i64 v6, v5
  jmp b1(v14)
b3:
  ret
fn @fsum
  sig (ptr, i64) -> f64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = fconst.f64 0x0
  jmp b1(v2, v4)
b1(v5: i64, v6: f64):
  v7 = icmp.ult v5, v1
  br v7, b2, b3
b2:
  v8 = ptradd v0, v5 * 8
  v9 = load.f64 v8 align 3
  v10 = fadd.f64 v6, v9
  v11 = add.i64 v5, v3
  jmp b1(v11, v10)
b3:
  ret v6
fn @iota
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
  store v4, v6 align 3
  v7 = add.i64 v4, v3
  jmp b1(v7)
b3:
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 512 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 64
  call @iota(v1, v2) : (ptr, i64) -> void
  v3 = call.i64 @sum(v1, v0) : (ptr, i64) -> i64
  ret v3
fn @drive2
  sig (i64, i64) -> i64
  slot s0 size 512 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 64
  call @iota(v2, v3) : (ptr, i64) -> void
  v4 = iconst.i32 3
  v5 = ptradd v2, v1 * 4
  call @axpy(v4, v2, v5, v0) : (i32, ptr, ptr, i64) -> void
  v6 = call.i64 @sum(v2, v3) : (ptr, i64) -> i64
  ret v6
)";
    let (b, a) = optimized(src, VECTOR);
    let s = text_of(&a, "sum");
    assert(s.contains("load.v2i64") && s.contains("vop") && s.contains("add.v2i64"), s.as_str());
    let g = text_of(&a, "axpy");
    assert(g.contains("mul.v4i32") && g.contains("icmp.ule"), g.as_str());
    let f = text_of(&a, "fsum");
    assert(!f.contains("v2f64"), f.as_str());
    let t = text_of(&a, "iota");
    assert(!t.contains("v2i64"), t.as_str());
    // The sums of the first 0, 3, 4, 13 and 64 of 0, 1, 2, ...
    let lens: [u64; 5] = [0, 3, 4, 13, 64];
    for k in 0..5usize {
        let n = unsafe lens[k];
        let args: []u64 = [n];
        same_outcome(&b, &a, "drive", args, n * (n - (n != 0) as u64) / 2, false);
    }
    // `axpy` over the words as 128 i32 halves: apart (offset 64 halves), overlapping (offset 2), in
    // place (offset 0).
    let apart: []u64 = [40, 64];
    same_as(&b, &a, "drive2", apart);
    let close: []u64 = [40, 2];
    same_as(&b, &a, "drive2", close);
    let same: []u64 = [37, 0];
    same_as(&b, &a, "drive2", same);
    let (b2, a2) = optimized(src, NO_LOOPS);
    let _ = b2;
    assert(!text_of(&a2, "sum").contains("v2i64"), "no vectors without the budget");
}

// A body whose wide vectors split into parts past the inliner's budget (a gather of 64 bytes under a mask
// parameter: its four parts' lanes) gives its callers of the same registers its form before the split:
// the caller inlines it, knows the mask, and loads the lanes itself (no call, no gather left).
@test
fn a_body_whose_split_form_is_too_large_inlines_before_the_split() {
    let src = M"(lir ptr 8
sym @gat fn global
sym @use fn global noinline
fn @gat
  sig (ptr, v16i32, i16, v16f32) -> v16f32
b0(v0: ptr, v1: v16i32, v2: i16, v3: v16f32):
  v4 = vop.gather_unchecked.v16f32 (v0, v1, v2, v3)
  ret v4
fn @use
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v16i32 v1 align 2
  v4 = iconst.i16 -1
  v5 = fconst.f32 0x0
  v6 = splat.v16f32 v5
  v7 = call.v16f32 @gat(v0, v3, v4, v6) : (ptr, v16i32, i16, v16f32) -> v16f32
  store v7, v2 align 2
  ret
)";
    let mut err = String::new();
    let mut after = lparse::parse(src, &mut err).unwrap();
    after.cpu.vector = 16;
    after.vops = VOPS_ALL;
    let none = Vector::<bool>::new();
    lrun::optimize(&mut after, &none, lopt::Config { inline: il::SPEED, loops: NO_LOOPS });
    let mut v = verify::Verifier::new();
    let ub = after.syms[after.find_symbol("use") as usize].def;
    assert(v.check(&after, "use", &after.bodies[ub as usize]), v.err.as_str());
    let t = text_of(&after, "use");
    assert(!t.contains("call") && !t.contains("gather") && count(&t, "load.f32") == 16, t.as_str());
    // The body itself is in parts.
    let g = text_of(&after, "gat");
    assert(count(&g, "gather_unchecked.v4f32") == 4, g.as_str());
}

// A wide parameter two operations read splits into its parts once: one store to its slot and one load of
// each part (`lir::wide` `parts_of`), where each use stored and loaded it again.
@test
fn a_wide_parameter_splits_once_for_its_uses() {
    let src = M"(lir ptr 8
sym @k fn global
fn @k
  sig (v16f32, v16f32, ptr) -> void
b0(v0: v16f32, v1: v16f32, v2: ptr):
  v3 = fmul.v16f32 v0, v1
  v4 = fadd.v16f32 v3, v0
  store v4, v2 align 2
  ret
)";
    let mut err = String::new();
    let mut after = lparse::parse(src, &mut err).unwrap();
    after.cpu.vector = 16;
    let none = Vector::<bool>::new();
    lrun::optimize(&mut after, &none, lopt::Config { inline: il::SPEED, loops: NO_LOOPS });
    let mut v = verify::Verifier::new();
    let kb = after.syms[after.find_symbol("k") as usize].def;
    assert(v.check(&after, "k", &after.bodies[kb as usize]), v.err.as_str());
    let t = text_of(&after, "k");
    assert(count(&t, "load.v4f32") == 8 && count(&t, "store v0,") == 1, t.as_str());
}

// `[x; N]` of bytes as a vector: the fill of a private slot through its address plus an index of 0, then
// loads of its 16-byte parts. The index of 0 folds on a slot's address too, each load is the splat of the
// fill's byte, and the fill and the slot go.
@test
fn a_byte_fill_read_as_a_vector_is_a_splat() {
    let src = M"(lir ptr 8
sym @f fn global
fn @f
  sig (ptr, i8) -> void
  slot s0 size 32 align 0
b0(v0: ptr, v1: i8):
  v2 = iconst.i64 0
  v3 = iconst.i64 32
  v4 = slotaddr s0
  v5 = ptradd v4, v2 * 1
  memset v5, v1, v3
  v6 = load.v16i8 v4 align 0
  v7 = load.v16i8 v4+16 align 0
  store v6, v0 align 0
  store v7, v0+16 align 0
  ret
)";
    let mut err = String::new();
    let mut after = lparse::parse(src, &mut err).unwrap();
    after.cpu.vector = 16;
    after.vops = VOPS_ALL;
    let none = Vector::<bool>::new();
    lrun::optimize(&mut after, &none, lopt::Config { inline: il::SPEED, loops: NO_LOOPS });
    let mut v = verify::Verifier::new();
    let fb = after.syms[after.find_symbol("f") as usize].def;
    assert(v.check(&after, "f", &after.bodies[fb as usize]), v.err.as_str());
    let t = text_of(&after, "f");
    assert(t.contains("splat.v16i8") && !t.contains("memset") && !t.contains("slotaddr"), t.as_str());
}

// Sums into an array by the counter modulo its length (`l[i & 15] += w[i]`): from a start of 0 each vector
// of 4 lanes reads and writes 4 consecutive elements, which no vector wraps (`VK_MADDR`); 4 copies cover
// the 16 elements, which the vector loop then carries in its parameters (`carry`), stored back at its exit;
// 12 elements (`l[i % 12]`) take 3 copies, the vector iterations' count the trips less their remainder by
// 12 (`acc12`); from a start of 3 a vector would wrap, so the loop stays scalar; a slot whose address a
// call takes stays in memory. Each length runs as before.
@test
fn sums_into_an_array_by_the_counter_modulo_its_length_vectorize() {
    let src = M"(lir ptr 8
sym @acc fn global noinline
sym @acc12 fn global noinline
sym @from3 fn global noinline
sym @esc fn global noinline
sym @sink fn global noinline
sym @w data global
fn @acc12
  sig (i64) -> i64
  slot s0 size 48 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 12
  v5 = symaddr @w
  v6 = iconst.i64 0
  store v6, v1 align 3
  store v6, v1+8 align 3
  store v6, v1+16 align 3
  store v6, v1+24 align 3
  store v6, v1+32 align 3
  store v6, v1+40 align 3
  jmp b1(v2)
b1(v7: i64):
  v8 = icmp.ult v7, v0
  br v8, b2, b3
b2:
  v9 = ptradd v5, v7 * 4
  v10 = load.i32 v9 align 2
  v11 = urem.i64 v7, v4
  v12 = ptradd v1, v11 * 4
  v13 = load.i32 v12 align 2
  v14 = add.i32 v13, v10
  store v14, v12 align 2
  v15 = add.i64 v7, v3
  jmp b1(v15)
b3:
  v16 = load.i32 v1 align 2
  v17 = load.i32 v1+28 align 2
  v18 = load.i32 v1+44 align 2
  v19 = sext.i64 v16
  v20 = sext.i64 v17
  v21 = sext.i64 v18
  v22 = iconst.i64 1000003
  v23 = mul.i64 v19, v22
  v24 = add.i64 v23, v20
  v25 = mul.i64 v24, v22
  v26 = add.i64 v25, v21
  ret v26
fn @acc
  sig (i64) -> i64
  slot s0 size 64 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 15
  v5 = symaddr @w
  v6 = iconst.i64 0
  store v6, v1 align 3
  store v6, v1+8 align 3
  store v6, v1+16 align 3
  store v6, v1+24 align 3
  store v6, v1+32 align 3
  store v6, v1+40 align 3
  store v6, v1+48 align 3
  store v6, v1+56 align 3
  jmp b1(v2)
b1(v7: i64):
  v8 = icmp.ult v7, v0
  br v8, b2, b3
b2:
  v9 = ptradd v5, v7 * 4
  v10 = load.i32 v9 align 2
  v11 = and.i64 v7, v4
  v12 = ptradd v1, v11 * 4
  v13 = load.i32 v12 align 2
  v14 = add.i32 v13, v10
  store v14, v12 align 2
  v15 = add.i64 v7, v3
  jmp b1(v15)
b3:
  v16 = load.i32 v1 align 2
  v17 = load.i32 v1+28 align 2
  v18 = load.i32 v1+60 align 2
  v19 = sext.i64 v16
  v20 = sext.i64 v17
  v21 = sext.i64 v18
  v22 = iconst.i64 1000003
  v23 = mul.i64 v19, v22
  v24 = add.i64 v23, v20
  v25 = mul.i64 v24, v22
  v26 = add.i64 v25, v21
  ret v26
fn @from3
  sig (i64) -> i64
  slot s0 size 64 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 15
  v5 = symaddr @w
  v6 = iconst.i64 0
  v7 = iconst.i64 3
  store v6, v1 align 3
  store v6, v1+8 align 3
  store v6, v1+16 align 3
  store v6, v1+24 align 3
  store v6, v1+32 align 3
  store v6, v1+40 align 3
  store v6, v1+48 align 3
  store v6, v1+56 align 3
  jmp b1(v7)
b1(v8: i64):
  v9 = icmp.ult v8, v0
  br v9, b2, b3
b2:
  v10 = ptradd v5, v8 * 4
  v11 = load.i32 v10 align 2
  v12 = and.i64 v8, v4
  v13 = ptradd v1, v12 * 4
  v14 = load.i32 v13 align 2
  v15 = add.i32 v14, v11
  store v15, v13 align 2
  v16 = add.i64 v8, v3
  jmp b1(v16)
b3:
  v17 = load.i32 v1+12 align 2
  v18 = load.i32 v1+16 align 2
  v19 = sext.i64 v17
  v20 = sext.i64 v18
  v21 = iconst.i64 1000003
  v22 = mul.i64 v19, v21
  v23 = add.i64 v22, v20
  ret v23
fn @sink
  sig (ptr) -> void
b0(v0: ptr):
  v1 = iconst.i32 7
  store v1, v0+4 align 2
  ret
fn @esc
  sig (i64) -> i64
  slot s0 size 64 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 15
  v5 = symaddr @w
  v6 = iconst.i64 0
  store v6, v1 align 3
  store v6, v1+8 align 3
  store v6, v1+16 align 3
  store v6, v1+24 align 3
  store v6, v1+32 align 3
  store v6, v1+40 align 3
  store v6, v1+48 align 3
  store v6, v1+56 align 3
  jmp b1(v2)
b1(v7: i64):
  v8 = icmp.ult v7, v0
  br v8, b2, b3
b2:
  v9 = ptradd v5, v7 * 4
  v10 = load.i32 v9 align 2
  v11 = and.i64 v7, v4
  v12 = ptradd v1, v11 * 4
  v13 = load.i32 v12 align 2
  v14 = add.i32 v13, v10
  store v14, v12 align 2
  v15 = add.i64 v7, v3
  jmp b1(v15)
b3:
  call @sink(v1) : (ptr) -> void
  v16 = load.i32 v1+4 align 2
  v17 = load.i32 v1+60 align 2
  v18 = sext.i64 v16
  v19 = sext.i64 v17
  v20 = iconst.i64 1000003
  v21 = mul.i64 v19, v20
  v22 = add.i64 v21, v18
  ret v22
data @w size 400 align 3 bytes 1dc46b12b96007ae55fca34af1983fe68d34db8229d0771ec56c13ba6108af56fda44bf29940e78e35dc832ad1781fc66d14bb6209b057fea54cf39a41e88f36dd842bd27920c76e15bc630ab158ffa64df49b42e99037de852cd37a21c86f16bd640bb25900a74ef59c43ea9138df862dd47b22c97017be650cb35a01a84ff69d44eb9239e0872ed57c23ca7118bf660db45b02a950f79e45ec933ae1882fd67d24cb7219c0670eb55c03aa51f89f46ed943be28930d77e25cc731ac1680fb65d04ab52f9a047ee953ce38a31d87f26cd741bc26910b75e05ac53faa148ef963de48b32d98027ce751cc36a11b85f06ad54fba249f0973ee58c33da8128cf761dc46b12b96007ae55fca34af1983fe68d34db8229d0771ec56c13ba6108af56fda44bf29940e78e35dc832ad1781fc66d14bb6209b057fea54cf39a41e88f36dd842bd27920c76e15bc630ab158ffa64df49b42e99037de852cd37a21c86f16bd640bb25900a74ef59c43ea9138df862dd47b22c97017be650cb35a01a84ff69d44eb9239e0872ed57c23ca7118bf66
)";
    let (b, a) = optimized_for(src, VECTOR, 16, VOPS_ALL);
    for name in ["acc", "acc12"] {
        let c = text_of(&a, name);
        assert(c.contains("add.v4i32") && c.contains("load.v4i32"), c.as_str());
        // The vector loop (the block of the vector sums) stores nothing: the slot's lanes ride in its
        // parameters.
        let mut rest = c.as_str();
        let mut found = false;
        // Each step takes one block.
        while rest.len() != 0 {
            let e = rest.slice(1, rest.len()).find("\nb");
            let blk = if e >= 0 {
                rest.slice(0, e as usize + 1)
            } else {
                rest
            };
            if blk.contains("add.v4i32") {
                assert(!blk.contains("store"), c.as_str());
                found = true;
            }
            rest = if e >= 0 {
                rest.slice(e as usize + 1, rest.len())
            } else {
                ""
            };
        }
        assert(found, c.as_str());
    }
    let f = text_of(&a, "from3");
    assert(!f.contains("add.v4i32"), f.as_str());
    for n in 0..100u64 {
        let args: []u64 = [n];
        same_as(&b, &a, "acc", args);
        same_as(&b, &a, "acc12", args);
        same_as(&b, &a, "from3", args);
        same_as(&b, &a, "esc", args);
    }
}

// Reductions the build may not reorder keep their order: a float sum takes each lane of the products in
// turn (`vextract`), a float minimum with signed zeros keeps each lane's and runs the loop again from its
// start when the result is zero, whose sign the order of equal values decides; an integer product
// multiplies lanes. A counter tested by `!=` and one counting down to 0 vectorize, and a load a fixed
// distance ahead of a store through the same base, or a vector loop's iterations behind it. Each count
// and each place of a zero (none, -0.0 before 0.0, 0.0 before -0.0) runs as before.
const KEPT: str = M"(lir ptr 8
sym @dot fn global noinline
sym @prod fn global noinline
sym @fmin fn global noinline
sym @nef fn global noinline
sym @rev fn global noinline
sym @ahead fn global noinline
sym @behind fn global noinline
sym @fill fn global noinline
sym @ffill fn global noinline
sym @drive fn global
fn @ffill
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jmp b1(v2)
b1(v4: i64):
  v5 = icmp.ult v4, v1
  br v5, b2, b3
b2:
  v6 = add.i64 v4, v3
  v7 = sitofp.f32 v6
  v8 = ptradd v0, v4 * 4
  store v7, v8 align 2
  jmp b1(v6)
b3:
  ret
fn @dot
  sig (ptr, ptr, i64) -> f32
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = fconst.f32 0x80000000
  jmp b1(v3, v5)
b1(v6: i64, v7: f32):
  v8 = icmp.ult v6, v2
  br v8, b2, b3
b2:
  v9 = ptradd v0, v6 * 4
  v10 = load.f32 v9 align 2
  v11 = ptradd v1, v6 * 4
  v12 = load.f32 v11 align 2
  v13 = fmul.f32 v10, v12
  v14 = fadd.f32 v7, v13
  v15 = add.i64 v6, v4
  jmp b1(v15, v14)
b3:
  ret v7
fn @prod
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i32 1
  v5 = iconst.i32 3
  jmp b1(v2, v4)
b1(v6: i64, v7: i32):
  v8 = icmp.ult v6, v1
  br v8, b2, b3
b2:
  v9 = ptradd v0, v6 * 4
  v10 = load.i32 v9 align 2
  v11 = or.i32 v10, v5
  v12 = mul.i32 v7, v11
  v13 = add.i64 v6, v3
  jmp b1(v13, v12)
b3:
  ret v7
fn @fmin
  sig (ptr, i64) -> f32
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = fconst.f32 0x7f800000
  jmp b1(v2, v4)
b1(v5: i64, v6: f32):
  v7 = icmp.ult v5, v1
  br v7, b2, b3
b2:
  v8 = ptradd v0, v5 * 4
  v9 = load.f32 v8 align 2
  v10 = fcmp.olt v9, v6
  v11 = select.f32 v10, v9, v6
  v12 = add.i64 v5, v3
  jmp b1(v12, v11)
b3:
  ret v6
fn @nef
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i32 3
  jmp b1(v2)
b1(v5: i64):
  v6 = icmp.ne v5, v1
  br v6, b2, b3
b2:
  v7 = ptradd v0, v5 * 4
  v8 = load.i32 v7 align 2
  v9 = mul.i32 v8, v4
  store v9, v7 align 2
  v10 = add.i64 v5, v3
  jmp b1(v10)
b3:
  ret
fn @rev
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v2)
b1(v5: i64):
  v6 = icmp.ne v5, v3
  br v6, b2, b3
b2:
  v7 = sub.i64 v5, v4
  v8 = ptradd v0, v5 * 4
  v9 = load.i32 v8-4 align 2
  v10 = ptradd v1, v5 * 4
  v11 = load.i32 v10-4 align 2
  v12 = sub.i32 v9, v11
  store v12, v8-4 align 2
  jmp b1(v7)
b3:
  ret
fn @ahead
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i32 5
  jmp b1(v2)
b1(v5: i64):
  v6 = icmp.ult v5, v1
  br v6, b2, b3
b2:
  v7 = ptradd v0, v5 * 4
  v8 = load.i32 v7+4 align 2
  v9 = add.i32 v8, v4
  store v9, v7 align 2
  v10 = add.i64 v5, v3
  jmp b1(v10)
b3:
  ret
fn @behind
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 8
  v3 = iconst.i64 1
  v4 = iconst.i32 7
  jmp b1(v2)
b1(v5: i64):
  v6 = icmp.ult v5, v1
  br v6, b2, b3
b2:
  v7 = ptradd v0, v5 * 4
  v8 = load.i32 v7-32 align 2
  v9 = xor.i32 v8, v4
  store v9, v7 align 2
  v10 = add.i64 v5, v3
  jmp b1(v10)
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
  sig (i64, i64) -> i64
  slot s0 size 256 align 3
  slot s1 size 256 align 3
  slot s2 size 256 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = slotaddr s2
  v5 = iconst.i64 64
  v6 = iconst.i32 13
  v7 = iconst.i32 29
  call @fill(v2, v5, v6) : (ptr, i64, i32) -> void
  call @fill(v3, v5, v7) : (ptr, i64, i32) -> void
  call @ffill(v4, v5) : (ptr, i64) -> void
  v8 = iconst.i64 0
  v9 = iconst.i32 0
  v10 = iconst.i32 -2147483648
  v11 = iconst.i64 1
  v12 = icmp.eq v1, v11
  v13 = select.i32 v12, v10, v9
  v14 = select.i32 v12, v9, v10
  v15 = iconst.i64 2
  v16 = icmp.ult v1, v15
  br v16, b1, b2
b1:
  v17 = ptradd v4, v8 * 4
  store v13, v17+4 align 2
  store v14, v17+12 align 2
  v18 = ptradd v4, v8 * 4
  store v14, v18+36 align 2
  jmp b2
b2:
  v19 = call.f32 @fmin(v4, v0) : (ptr, i64) -> f32
  v20 = bitcast.i32 v19
  v21 = zext.i64 v20
  v22 = call.f32 @dot(v2, v3, v0) : (ptr, ptr, i64) -> f32
  v23 = bitcast.i32 v22
  v24 = zext.i64 v23
  v25 = call.i32 @prod(v2, v0) : (ptr, i64) -> i32
  v26 = zext.i64 v25
  call @nef(v2, v0) : (ptr, i64) -> void
  call @rev(v3, v2, v0) : (ptr, ptr, i64) -> void
  call @ahead(v2, v0) : (ptr, i64) -> void
  call @behind(v3, v0) : (ptr, i64) -> void
  v27 = xor.i64 v21, v24
  v28 = iconst.i64 32
  v29 = shl.i64 v26, v28
  v30 = xor.i64 v27, v29
  jmp b3(v8, v30)
b3(v31: i64, v32: i64):
  v33 = icmp.ult v31, v5
  br v33, b4, b5
b4:
  v34 = ptradd v2, v31 * 4
  v35 = load.i32 v34 align 2
  v36 = ptradd v3, v31 * 4
  v37 = load.i32 v36 align 2
  v38 = sext.i64 v35
  v39 = sext.i64 v37
  v40 = mul.i64 v38, v31
  v41 = add.i64 v32, v40
  v42 = xor.i64 v41, v39
  v43 = add.i64 v31, v11
  jmp b3(v43, v42)
b5:
  ret v32
)";

@test
fn ordered_reductions_counters_and_distances_vectorize() {
    let (b, a) = optimized(KEPT, VECTOR);
    let d = text_of(&a, "dot");
    assert(!d.contains("vextract") && !d.contains("reduce_add") && count(&d, "fmul.f32") >= 2, d.as_str());
    let p = text_of(&a, "prod");
    assert(p.contains("mul.v4i32") && p.contains("reduce_mul"), p.as_str());
    let m = text_of(&a, "fmin");
    assert(m.contains("vcmp.olt.v4i32") && m.contains("fcmp.oeq"), m.as_str());
    let n = text_of(&a, "nef");
    assert(n.contains("mul.v4i32"), n.as_str());
    let r = text_of(&a, "rev");
    assert(r.contains("sub.v4i32"), r.as_str());
    let h = text_of(&a, "ahead");
    assert(h.contains("add.v4i32"), h.as_str());
    let w = text_of(&a, "behind");
    assert(w.contains("xor.v4i32"), w.as_str());
    // Counts below, at and past a vector loop's iterations (`ahead` reads one element past the count); a
    // zero at index 1 or 3 first, or none.
    let lens: [u64; 7] = [0, 1, 7, 8, 9, 33, 63];
    for k in 0..7usize {
        for z in 0..3u64 {
            let args: []u64 = [unsafe lens[k], z];
            same_as(&b, &a, "drive", args);
        }
    }
}

// A side of a branch may load an element of the slice whose length the header's test counts to
// (`side_counted`): every iteration may read it, so the body runs as selects. Each count runs as before.
@test
fn a_side_loads_an_element_of_the_counted_slice() {
    let src = M"(lir ptr 8
sym @pick fn global noinline
sym @drive fn global
fn @pick
  sig (ptr, ptr, ptr) -> void
  ref p2 4 inner readonly
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.ptr v2 align 3
  v4 = load.i64 v2+8 align 3
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  v7 = iconst.i32 0
  v8 = iconst.i32 3
  jmp b1(v5)
b1(v9: i64):
  v10 = icmp.ult v9, v4
  br v10, b2, b5
b2:
  v11 = ptradd v1, v9 * 4
  v12 = load.i32 v11 align 2
  v13 = icmp.sgt v12, v7
  br v13, b3, b4(v7)
b3:
  v14 = ptradd v3, v9 * 4
  v15 = load.i32 v14 align 2
  v16 = mul.i32 v15, v8
  jmp b4(v16)
b4(v17: i32):
  v18 = ptradd v0, v9 * 4
  store v17, v18 align 2
  v19 = add.i64 v9, v6
  jmp b1(v19)
b5:
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 512 align 3
  slot s1 size 512 align 3
  slot s2 size 512 align 3
  slot s3 size 16 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = slotaddr s3
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  v7 = iconst.i64 128
  v8 = iconst.i64 7
  v9 = iconst.i64 3
  jmp b1(v5)
b1(v10: i64):
  v11 = icmp.ult v10, v7
  br v11, b2, b3
b2:
  v12 = mul.i64 v10, v9
  v13 = urem.i64 v12, v8
  v14 = sub.i64 v13, v9
  v15 = trunc.i32 v14
  v16 = ptradd v2, v10 * 4
  store v15, v16 align 2
  v17 = trunc.i32 v10
  v18 = ptradd v3, v10 * 4
  store v17, v18 align 2
  v19 = ptradd v1, v10 * 4
  store v17, v19 align 2
  v20 = add.i64 v10, v6
  jmp b1(v20)
b3:
  store v3, v4 align 3
  store v0, v4+8 align 3
  call @pick(v1, v2, v4) : (ptr, ptr, ptr) -> void
  jmp b4(v5, v5)
b4(v21: i64, v22: i64):
  v23 = icmp.ult v21, v7
  br v23, b5, b6
b5:
  v24 = ptradd v1, v21 * 4
  v25 = load.i32 v24 align 2
  v26 = sext.i64 v25
  v27 = mul.i64 v22, v7
  v28 = add.i64 v27, v26
  v29 = add.i64 v21, v6
  jmp b4(v29, v28)
b6:
  ret v22
)";
    let (b, a) = optimized_for(src, VECTOR, 16, VOPS_ALL);
    let p = text_of(&a, "pick");
    assert(p.contains("mul.v4i32") && p.contains("and.v4i32"), p.as_str());
    let ns: [u64; 6] = [0, 3, 4, 37, 100, 128];
    for k in 0..6usize {
        let args: []u64 = [unsafe ns[k]];
        same_as(&b, &a, "drive", args);
    }
}

// A load of `a[0]` before stores of `a[i]` from `i = 1` (TSVC s113) reads no byte they write
// (`inv_below`): it is loaded once and the loop vectorizes, also when a product of it is the lane value's
// operand (`lane_operands`: on its splat). From `i = 0` the first store writes it, and that loop
// vectorizes only under an overlap check. Each count runs as before.
@test
fn an_invariant_load_below_the_stores_vectorizes() {
    let src = M"(lir ptr 8
sym @from1 fn global noinline
sym @from0 fn global noinline
sym @times fn global noinline
sym @drive fn global
fn @times
  sig (ptr, ptr) -> void
  ref p0 4 inner noalias
  ref p1 4 inner readonly
b0(v0: ptr, v1: ptr):
  v2 = load.ptr v0 align 3
  v3 = load.i64 v0+8 align 3
  v4 = load.ptr v1 align 3
  v5 = iconst.i64 1
  v6 = iconst.i32 3
  jmp b1(v5)
b1(v7: i64):
  v8 = icmp.ult v7, v3
  br v8, b2, b3
b2:
  v9 = load.i32 v2 align 2
  v10 = mul.i32 v9, v6
  v11 = ptradd v4, v7 * 4
  v12 = load.i32 v11 align 2
  v13 = add.i32 v10, v12
  v14 = ptradd v2, v7 * 4
  store v13, v14 align 2
  v15 = add.i64 v7, v5
  jmp b1(v15)
b3:
  ret
fn @from1
  sig (ptr, ptr) -> void
  ref p0 4 inner noalias
  ref p1 4 inner readonly
b0(v0: ptr, v1: ptr):
  v2 = load.ptr v0 align 3
  v3 = load.i64 v0+8 align 3
  v4 = load.ptr v1 align 3
  v5 = iconst.i64 1
  jmp b1(v5)
b1(v6: i64):
  v7 = icmp.ult v6, v3
  br v7, b2, b3
b2:
  v8 = load.i32 v2 align 2
  v9 = ptradd v4, v6 * 4
  v10 = load.i32 v9 align 2
  v11 = add.i32 v8, v10
  v12 = ptradd v2, v6 * 4
  store v11, v12 align 2
  v13 = add.i64 v6, v5
  jmp b1(v13)
b3:
  ret
fn @from0
  sig (ptr, ptr) -> void
  ref p0 4 inner noalias
  ref p1 4 inner readonly
b0(v0: ptr, v1: ptr):
  v2 = load.ptr v0 align 3
  v3 = load.i64 v0+8 align 3
  v4 = load.ptr v1 align 3
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  jmp b1(v5)
b1(v7: i64):
  v8 = icmp.ult v7, v3
  br v8, b2, b3
b2:
  v9 = load.i32 v2 align 2
  v10 = ptradd v4, v7 * 4
  v11 = load.i32 v10 align 2
  v12 = add.i32 v9, v11
  v13 = ptradd v2, v7 * 4
  store v12, v13 align 2
  v14 = add.i64 v7, v6
  jmp b1(v14)
b3:
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 512 align 3
  slot s1 size 512 align 3
  slot s2 size 16 align 3
  slot s3 size 16 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = slotaddr s3
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  v7 = iconst.i64 128
  v8 = iconst.i64 3
  jmp b1(v5)
b1(v9: i64):
  v10 = icmp.ult v9, v7
  br v10, b2, b3
b2:
  v11 = add.i64 v9, v6
  v12 = trunc.i32 v11
  v13 = ptradd v1, v9 * 4
  store v12, v13 align 2
  v14 = mul.i64 v9, v8
  v15 = trunc.i32 v14
  v16 = ptradd v2, v9 * 4
  store v15, v16 align 2
  jmp b1(v11)
b3:
  store v1, v3 align 3
  store v0, v3+8 align 3
  store v2, v4 align 3
  store v7, v4+8 align 3
  call @from1(v3, v4) : (ptr, ptr) -> void
  call @times(v3, v4) : (ptr, ptr) -> void
  call @from0(v3, v4) : (ptr, ptr) -> void
  jmp b4(v5, v5)
b4(v17: i64, v18: i64):
  v19 = icmp.ult v17, v7
  br v19, b5, b6
b5:
  v20 = ptradd v1, v17 * 4
  v21 = load.i32 v20 align 2
  v22 = sext.i64 v21
  v23 = mul.i64 v18, v7
  v24 = add.i64 v23, v22
  v25 = add.i64 v17, v6
  jmp b4(v25, v24)
b6:
  ret v18
)";
    let (b, a) = optimized_for(src, VECTOR, 16, VOPS_ALL);
    let f1 = text_of(&a, "from1");
    let f0 = text_of(&a, "from0");
    let tm = text_of(&a, "times");
    assert(f1.contains("add.v4i32"), f1.as_str());
    assert(tm.contains("mul.v4i32"), tm.as_str());
    // From 0, only under a check before the loop that the first store misses the load's place (an `or`
    // of two address comparisons); from 1 none.
    assert(f0.contains("v4i32") && f0.contains(" = or.i8") && !f1.contains(" = or.i8"), f0.as_str());
    let ns: [u64; 7] = [0, 1, 2, 5, 37, 100, 128];
    for k in 0..7usize {
        let args: []u64 = [unsafe ns[k]];
        same_as(&b, &a, "drive", args);
    }
}

// A sum into `x[i]` over a row, `x[i] += a[i * m + j]` (a matrix-vector product), whose first pass checks
// the row's index before `x[i]`'s: the guard before the loop makes that check on the entry values
// (`Opt::entry_cmp`), so `x[i]` stays in a register; the checks version away (`cold` reads the block
// storing it back on the way to a failure call) and the sum vectorizes. Each count fails or ends as before.
@test
fn a_row_sum_into_memory_stays_in_a_register_and_vectorizes() {
    let src = M"(lir ptr 8
sym @row fn global noinline
sym @fail fn global noinline cold
sym @drive fn global
fn @fail
  sig (i64) -> void
b0(v0: i64):
  panic "index out of bounds"
fn @row
  sig (ptr, ptr, i64, i64) -> void
  ref p0 8 inner noalias
  ref p1 8 inner readonly
b0(v0: ptr, v1: ptr, v2: i64, v3: i64):
  v4 = load.ptr v0 align 3
  v5 = load.i64 v0+8 align 3
  v6 = load.ptr v1 align 3
  v7 = load.i64 v1+8 align 3
  v8 = iconst.i64 0
  v9 = iconst.i64 1
  v10 = mul.i64 v2, v3
  v11 = icmp.uge v2, v5
  v12 = ptradd v4, v2 * 8
  jmp b1(v8)
b1(v13: i64):
  v14 = icmp.ult v13, v3
  br v14, b2, b5
b2:
  v15 = add.i64 v10, v13
  v16 = icmp.uge v15, v7
  br v16, b6, b3
b3:
  br v11, b7, b4
b4:
  v17 = ptradd v6, v15 * 8
  v18 = load.i64 v17 align 3
  v19 = load.i64 v12 align 3
  v20 = add.i64 v19, v18
  store v20, v12 align 3
  v21 = add.i64 v13, v9
  jmp b1(v21)
b5:
  ret
b6:
  call @fail(v3) : (i64) -> void
  unreachable
b7:
  call @fail(v2) : (i64) -> void
  unreachable
fn @drive
  sig (i64, i64, i64) -> i64
  slot s0 size 64 align 3
  slot s1 size 1024 align 3
  slot s2 size 16 align 3
  slot s3 size 16 align 3
b0(v0: i64, v1: i64, v2: i64):
  v3 = slotaddr s0
  v4 = slotaddr s1
  v5 = slotaddr s2
  v6 = slotaddr s3
  v7 = iconst.i64 0
  v8 = iconst.i64 1
  v9 = iconst.i64 128
  v10 = iconst.i64 8
  jmp b1(v7)
b1(v11: i64):
  v12 = icmp.ult v11, v9
  br v12, b2, b3
b2:
  v13 = mul.i64 v11, v11
  v14 = ptradd v4, v11 * 8
  store v13, v14 align 3
  v15 = add.i64 v11, v8
  jmp b1(v15)
b3:
  store v7, v3 align 3
  store v8, v3+8 align 3
  store v10, v3+16 align 3
  store v3, v5 align 3
  store v10, v5+8 align 3
  store v4, v6 align 3
  store v2, v6+8 align 3
  call @row(v5, v6, v0, v1) : (ptr, ptr, i64, i64) -> void
  v16 = ptradd v3, v0 * 8
  v17 = load.i64 v16 align 3
  ret v17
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
    let r = text_of(&a, "row");
    assert(r.contains("add.v2i64"), r.as_str());
    // Row `i`, `m` columns, `alen` elements of `a`: the access past `a` or row 8 fails.
    let cases: [u64; 21] = [0, 7, 128, 1, 7, 128, 2, 9, 128, 3, 30, 128, 7, 16, 128, 2, 40, 100, 8, 3, 128];
    for k in 0..7usize {
        let i = unsafe cases[3 * k];
        let m = unsafe cases[3 * k + 1];
        let alen = unsafe cases[3 * k + 2];
        let args: []u64 = [i, m, alen];
        let fails = m != 0 && (i * m + m > alen || i >= 8);
        if fails {
            same_outcome(&b, &a, "drive", args, 0, true);
        } else {
            same_as(&b, &a, "drive", args);
        }
    }
}

// A map (no reduction, no store through a base it loads through) runs its last vector iteration at
// `n - k`, over elements an earlier iteration wrote with the same values, and leaves the loop nothing:
// the vector loop runs while below `n - k`, then a block past it runs the loop once more at `n - k`
// when elements are left, so the counter's chain in the loop stays an add (no `select`). Each count runs
// as before.
@test
fn a_map_ends_with_an_overlapping_vector_iteration() {
    let src = M"(lir ptr 8
sym @triple fn global noinline
sym @drive fn global
fn @triple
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
  v8 = ptradd v1, v6 * 4
  v9 = load.i32 v8 align 2
  v10 = mul.i32 v9, v5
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
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 64
  jmp b1(v3)
b1(v6: i64):
  v7 = icmp.ult v6, v5
  br v7, b2, b3
b2:
  v8 = trunc.i32 v6
  v9 = ptradd v2, v6 * 4
  store v8, v9 align 2
  v10 = ptradd v1, v6 * 4
  store v8, v10 align 2
  v11 = add.i64 v6, v4
  jmp b1(v11)
b3:
  call @triple(v1, v2, v0) : (ptr, ptr, i64) -> void
  jmp b4(v3, v3)
b4(v12: i64, v13: i64):
  v14 = icmp.ult v12, v5
  br v14, b5, b6
b5:
  v15 = ptradd v1, v12 * 4
  v16 = load.i32 v15 align 2
  v17 = sext.i64 v16
  v18 = mul.i64 v17, v12
  v19 = add.i64 v13, v18
  v20 = add.i64 v12, v4
  jmp b4(v20, v19)
b6:
  ret v13
)";
    let (b, a) = optimized(src, VECTOR);
    let t = text_of(&a, "triple");
    assert(t.contains("mul.v4i32") && !t.contains("select.i64"), t.as_str());
    let lens: [u64; 7] = [0, 1, 7, 8, 9, 33, 64];
    for k in 0..7usize {
        let args: []u64 = [unsafe lens[k]];
        same_as(&b, &a, "drive", args);
    }
}

// The cost model: a load of every 4th element costs four loads and three unzips. Over the four 4-byte
// lanes of a vector that saves instructions; over the two 8-byte lanes it does not, and the loop stays
// scalar.
@test
fn the_cost_model_keeps_a_costly_loop_scalar() {
    let src = M"(lir ptr 8
sym @every4_i32 fn global noinline
sym @every4_i64 fn global noinline
fn @every4_i32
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
  v8 = ptradd v1, v6 * 16
  v9 = load.i32 v8 align 2
  v10 = add.i32 v9, v5
  v11 = ptradd v0, v6 * 4
  store v10, v11 align 2
  v12 = add.i64 v6, v4
  jmp b1(v12)
b3:
  ret
fn @every4_i64
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 3
  jmp b1(v3)
b1(v6: i64):
  v7 = icmp.ult v6, v2
  br v7, b2, b3
b2:
  v8 = ptradd v1, v6 * 32
  v9 = load.i64 v8 align 3
  v10 = add.i64 v9, v5
  v11 = ptradd v0, v6 * 8
  store v10, v11 align 3
  v12 = add.i64 v6, v4
  jmp b1(v12)
b3:
  ret
)";
    let (_, a) = optimized(src, VECTOR);
    let w = text_of(&a, "every4_i32");
    assert(w.contains("add.v4i32"), w.as_str());
    let d = text_of(&a, "every4_i64");
    assert(!d.contains("v2i64"), d.as_str());
}

// A vectorized maximum (a select of the lane or the accumulator by their comparison) is the lanes'
// maximum (`vop.max.s`) where the backend computes it in registers: every vector (arm64), up to 32 bytes
// (x86-64); past them the select stays.
@test
fn a_vectorized_maximum_takes_the_lanes_maximum() {
    let src = M"(lir ptr 8
sym @top fn global noinline
sym @drive fn global
fn @top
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
fn @drive
  sig (i64) -> i64
  slot s0 size 512 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 128
  v5 = iconst.i32 -7919
  jmp b1(v2)
b1(v6: i64):
  v7 = icmp.ult v6, v4
  br v7, b2, b3
b2:
  v8 = trunc.i32 v6
  v9 = mul.i32 v8, v5
  v10 = ptradd v1, v6 * 4
  store v9, v10 align 2
  v11 = add.i64 v6, v3
  jmp b1(v11)
b3:
  v12 = call.i32 @top(v1, v0) : (ptr, i64) -> i32
  v13 = sext.i64 v12
  ret v13
)";
    let (b, a) = optimized_for(src, VECTOR, 16, VOPS_ALL);
    let t = text_of(&a, "top");
    assert(t.contains("vop.max.s.v4i32") && !t.contains("vsel"), t.as_str());
    let (_, n) = optimized_for(src, VECTOR, 16, VOPS_SOME);
    let u = text_of(&n, "top");
    assert(u.contains("vop.max.s.v4i32") && !u.contains("vsel"), u.as_str());
    let (_, w) = optimized_for(src, VECTOR, 64, VOPS_SOME);
    let z = text_of(&w, "top");
    assert(z.contains("vop.max.s.v16i32") && !z.contains("vsel"), z.as_str());
    let lens: [u64; 4] = [0, 5, 37, 128];
    for k in 0..4usize {
        let args: []u64 = [unsafe lens[k]];
        same_as(&b, &a, "drive", args);
    }
}

// What an interleaved vector loop of 16 lanes or more leaves vectorizes once more, one vector at a time (an
// epilogue), before the scalar loop: 4 interleaved loads and 1 per iteration; no loop is left to vectorize.
// 2 interleaved vectors of 4 lanes leave at most 7 elements: the scalar loop alone runs them.
@test
fn remainders_of_interleaved_vectors_vectorize() {
    let src = M"(lir ptr 8
sym @w data global
sym @sum fn global
fn @sum
  sig (i64) -> i32
b0(v0: i64):
  v1 = symaddr @w
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i32 0
  jmp b1(v2, v4)
b1(v5: i64, v6: i32):
  v7 = icmp.ult v5, v0
  br v7, b2, b3
b2:
  v8 = ptradd v1, v5 * 4
  v9 = load.i32 v8 align 2
  v10 = add.i32 v6, v9
  v11 = add.i64 v5, v3
  jmp b1(v11, v10)
b3:
  ret v6
data @w size 100 align 2 bytes 0100000002000000030000000400000005000000060000000700000008000000090000000a0000000b0000000c0000000d0000000e0000000f00000010000000110000001200000013000000140000001500000016000000170000001800000019000000
)";
    let four = lu::Budgets {
        peel: 0,
        partial: 0,
        version: 0,
        version_checks: u32::MAX,
        unswitch: 0,
        rotate: 0,
        vector: 4,
        interleave: 4,
        fin: 0,
    };
    let (b, a) = optimized(src, four);
    let s = text_of(&a, "sum");
    assert(count(&s, "load.v4i32") == 5 && !s.contains(" epi"), s.as_str());
    let (_, a2) = optimized(src, VECTOR);
    let s2 = text_of(&a2, "sum");
    assert(count(&s2, "load.v4i32") == 2 && !s2.contains(" epi"), s2.as_str());
    for n in 0..26u64 {
        let x: []u64 = [n];
        same_outcome(&b, &a, "sum", x, n * (n + 1) / 2, false);
        same_outcome(&b, &a2, "sum", x, n * (n + 1) / 2, false);
    }
}

// A sum a branch of the loop adds to (`if s[i] > 0 { t += s[i] }`), if-converted, is the step
// `t + select(c, s[i], 0)` (`cond_step`): a reduction the vectorizer widens.
@test
fn conditional_sums_vectorize() {
    let src = M"(lir ptr 8
sym @cs fn global
fn @cs
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = iconst.i32 0
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = load.i64 v0 align 3
  jmp b1(v3, v2)
b1(v6: i64, v7: i32):
  v8 = icmp.ult v6, v1
  br v8, b3, b2
b2:
  ret v7
b3:
  v9 = ptradd v0, v6 * 4
  v10 = load.i32 v9 align 2
  v11 = icmp.sgt v10, v2
  br v11, b4, b5(v7)
b4:
  v12 = add.i32 v7, v10
  jmp b5(v12)
b5(v13: i32):
  v14 = add.i64 v6, v4
  jmp b1(v14, v13)
)";
    let (_, a) = optimized(src, VECTOR);
    let f = text_of(&a, "cs");
    assert(f.contains("and.v4i32") && f.contains("add.v4i32"), f.as_str());
}

// Reductions of a select or a C call: a `fmaxf` call's lanes start at the start value (each lane may take
// it again), not at 0, which would be the maximum of negative elements; a float min whose select keeps the
// accumulator when the comparison holds (`s < x ? s : x`) widens where the build has no NaN (`FM_FINITE`,
// with `FM_NSZ`), and stays scalar with NaNs; an update a select takes or skips (`s = c ? s op x : s`)
// takes the operand where the condition holds and the operation's identity elsewhere (`cond_red`): an
// integer sum, an `and` on the other side, a product, and a float sum where the build reassociates.
const SELECTED: str = M"(lir ptr 8
sym @fmaxf fn global
sym @mx fn global noinline
sym @smin fn global noinline
sym @csum fn global noinline
sym @cand fn global noinline
sym @cmul fn global noinline
sym @cfadd fn global noinline
sym @drive fn global
fn @mx
  sig (ptr, i64) -> f32
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = fconst.f32 0xff800000
  jmp b1(v2, v4)
b1(v5: i64, v6: f32):
  v7 = icmp.ult v5, v1
  br v7, b2, b3
b2:
  v8 = ptradd v0, v5 * 4
  v9 = load.f32 v8 align 2
  v10 = call.f32 @fmaxf(v6, v9) : (f32, f32) -> f32
  v11 = add.i64 v5, v3
  jmp b1(v11, v10)
b3:
  ret v6
fn @smin
  sig (ptr, i64) -> f32
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = fconst.f32 0x7f800000
  jmp b1(v2, v4)
b1(v5: i64, v6: f32):
  v7 = icmp.ult v5, v1
  br v7, b2, b3
b2:
  v8 = ptradd v0, v5 * 4
  v9 = load.f32 v8 align 2
  v10 = fcmp.olt v6, v9
  v11 = select.f32 v10, v6, v9
  v12 = add.i64 v5, v3
  jmp b1(v12, v11)
b3:
  ret v6
fn @csum
  sig (ptr, i64, i32) -> i32
b0(v0: ptr, v1: i64, v2: i32):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 0
  jmp b1(v3, v5)
b1(v6: i64, v7: i32):
  v8 = icmp.ult v6, v1
  br v8, b2, b3
b2:
  v9 = ptradd v0, v6 * 4
  v10 = load.i32 v9 align 2
  v11 = icmp.sgt v10, v2
  v12 = add.i32 v7, v10
  v13 = select.i32 v11, v12, v7
  v14 = add.i64 v6, v4
  jmp b1(v14, v13)
b3:
  ret v7
fn @cand
  sig (ptr, i64) -> i8
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i8 -1
  v5 = iconst.i8 16
  jmp b1(v2, v4)
b1(v6: i64, v7: i8):
  v8 = icmp.ult v6, v1
  br v8, b2, b3
b2:
  v9 = ptradd v0, v6 * 1
  v10 = load.i8 v9 align 0
  v11 = icmp.slt v10, v5
  v12 = and.i8 v10, v7
  v13 = select.i8 v11, v7, v12
  v14 = add.i64 v6, v3
  jmp b1(v14, v13)
b3:
  ret v7
fn @cmul
  sig (ptr, i64) -> i16
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i16 1
  v5 = iconst.i16 3
  jmp b1(v2, v4)
b1(v6: i64, v7: i16):
  v8 = icmp.ult v6, v1
  br v8, b2, b3
b2:
  v9 = ptradd v0, v6 * 2
  v10 = load.i16 v9 align 1
  v11 = and.i16 v10, v5
  v12 = icmp.eq v11, v4
  v13 = mul.i16 v7, v10
  v14 = select.i16 v12, v13, v7
  v15 = add.i64 v6, v3
  jmp b1(v15, v14)
b3:
  ret v7
fn @cfadd
  sig (ptr, i64) -> f32
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = fconst.f32 0x0
  jmp b1(v2, v4)
b1(v5: i64, v6: f32):
  v7 = icmp.ult v5, v1
  br v7, b2, b3
b2:
  v8 = ptradd v0, v5 * 4
  v9 = load.f32 v8 align 2
  v10 = fcmp.ogt v9, v4
  v11 = fadd.f32 v6, v9
  v12 = select.f32 v10, v11, v6
  v13 = add.i64 v5, v3
  jmp b1(v13, v12)
b3:
  ret v6
fn @drive
  sig (i64, i32) -> i64
  slot s0 size 256 align 3
  slot s1 size 256 align 3
b0(v0: i64, v1: i32):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i64 64
  v7 = iconst.i32 37
  v8 = iconst.i32 85
  v9 = iconst.i32 101
  v10 = iconst.i32 50
  jmp b1(v4)
b1(v11: i64):
  v12 = icmp.ult v11, v6
  br v12, b2, b3
b2:
  v13 = trunc.i32 v11
  v14 = mul.i32 v13, v7
  v15 = xor.i32 v14, v8
  v16 = srem.i32 v15, v9
  v17 = sub.i32 v16, v10
  v18 = ptradd v2, v11 * 4
  store v17, v18 align 2
  v19 = sitofp.f32 v17
  v20 = ptradd v3, v11 * 4
  store v19, v20 align 2
  v21 = add.i64 v11, v5
  jmp b1(v21)
b3:
  v22 = call.i32 @csum(v2, v0, v1) : (ptr, i64, i32) -> i32
  v23 = call.i8 @cand(v2, v0) : (ptr, i64) -> i8
  v24 = call.i16 @cmul(v2, v0) : (ptr, i64) -> i16
  v25 = call.f32 @smin(v3, v0) : (ptr, i64) -> f32
  v26 = call.f32 @cfadd(v3, v0) : (ptr, i64) -> f32
  v27 = sext.i64 v22
  v28 = zext.i64 v23
  v29 = iconst.i64 32
  v30 = shl.i64 v28, v29
  v31 = xor.i64 v27, v30
  v32 = zext.i64 v24
  v33 = iconst.i64 40
  v34 = shl.i64 v32, v33
  v35 = xor.i64 v31, v34
  v36 = bitcast.i32 v25
  v37 = zext.i64 v36
  v38 = iconst.i64 7
  v39 = shl.i64 v37, v38
  v40 = xor.i64 v35, v39
  v41 = bitcast.i32 v26
  v42 = zext.i64 v41
  v43 = iconst.i64 13
  v44 = shl.i64 v42, v43
  v45 = xor.i64 v40, v44
  ret v45
)";

@test
fn selected_and_called_reductions_vectorize() {
    let (b, a) = optimized_fm(SELECTED, VECTOR, false, FM_FINITE | FM_NSZ | FM_ASSOC);
    let m = text_of(&a, "mx");
    assert(m.contains("max.num.number.v4f32") && !m.contains("wconst.v4f32 0x0, 0x0"), m.as_str());
    let s = text_of(&a, "smin");
    assert(s.contains("vsel.v4f32") && s.contains("reduce_min"), s.as_str());
    let c = text_of(&a, "csum");
    assert(c.contains("and.v4i32") && c.contains("add.v4i32") && c.contains("reduce_add"), c.as_str());
    let d = text_of(&a, "cand");
    assert(d.contains("or.v16i8") && d.contains("and.v16i8") && d.contains("reduce_and"), d.as_str());
    let p = text_of(&a, "cmul");
    assert(p.contains("vsel.v8i16") && p.contains("mul.v8i16") && p.contains("reduce_mul"), p.as_str());
    let f = text_of(&a, "cfadd");
    assert(f.contains("vsel.v4f32") && f.contains("fadd.v4f32") && f.contains("reduce_add"), f.as_str());
    // Counts below, at and past the vector loops' iterations; bounds below, inside and above the data.
    let lens: [u64; 9] = [0, 1, 3, 4, 15, 16, 17, 33, 64];
    let bounds: [u64; 3] = [0xFFFFFF9C, 7, 60];
    for k in 0..9usize {
        for q in 0..3usize {
            let args: []u64 = [unsafe lens[k], unsafe bounds[q]];
            same_as(&b, &a, "drive", args);
        }
    }
    // With NaNs the select's negation keeps them: the float min stays scalar.
    let (_, e) = optimized_fm(SELECTED, VECTOR, false, FM_NSZ);
    let s2 = text_of(&e, "smin");
    assert(!s2.contains("v4f32"), s2.as_str());
}

// A reduction by std's `f32::maximum`, its selects (NaN when either is NaN, of equal values the `and` of
// the bits): lanes of `maximum` (`ieee_red`), from the start value in every lane. Each count and NaN
// position gives the bits it gave.
@test
fn a_maximum_reduction_keeps_maximum_lanes() {
    let src = M"(lir ptr 8
sym @maxr fn global noinline
sym @drive fn global
fn @maxr
  sig (ptr, i64, f32) -> f32
  ref p0 256 readonly
b0(v0: ptr, v1: i64, v2: f32):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3, v2)
b1(v5: i64, v6: f32):
  v7 = icmp.ult v5, v1
  br v7, b2, b3
b2:
  v8 = ptradd v0, v5 * 4
  v9 = load.f32 v8 align 2
  v10 = bitcast.i32 v6
  v11 = bitcast.i32 v9
  v12 = and.i32 v10, v11
  v13 = bitcast.f32 v12
  v14 = fcmp.ogt v6, v9
  v15 = select.f32 v14, v6, v9
  v16 = fcmp.oeq v6, v9
  v17 = select.f32 v16, v13, v15
  v18 = fadd.f32 v6, v9
  v19 = fcmp.une v6, v6
  v20 = select.f32 v19, v18, v17
  v21 = fcmp.une v9, v9
  v22 = select.f32 v21, v18, v20
  v23 = add.i64 v5, v4
  jmp b1(v23, v22)
b3:
  ret v6
fn @drive
  sig (i64, i64) -> i64
  slot s0 size 256 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 13
  v6 = iconst.i64 6
  v7 = fconst.f32 0x7fc00000
  v8 = fconst.f32 0x80000000
  jmp b1(v3)
b1(v9: i64):
  v10 = icmp.ult v9, v0
  br v10, b2, b3
b2:
  v11 = urem.i64 v9, v5
  v12 = sub.i64 v11, v6
  v13 = sitofp.f32 v12
  v14 = ptradd v2, v9 * 4
  v15 = icmp.eq v9, v1
  v16 = select.f32 v15, v7, v13
  store v16, v14 align 2
  v17 = add.i64 v9, v4
  jmp b1(v17)
b3:
  v18 = call.f32 @maxr(v2, v0, v8) : (ptr, i64, f32) -> f32
  v19 = bitcast.i32 v18
  v20 = zext.i64 v19
  ret v20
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
    let t = text_of(&a, "maxr");
    assert(t.contains("vop.maximum.v4f32"), t.as_str());
    let ns: [u64; 5] = [0, 1, 7, 8, 37];
    for k in 0..5usize {
        for at in 0u64..9 {
            let args: []u64 = [unsafe ns[k], at * 5];
            same_as(&b, &a, "drive", args);
        }
    }
}

// An else-if chain (TSVC s441) whose inner sides the optimizer merged into a load through a select of two
// slices' pointers: if-conversion loads from both slices, each at least as long as the loop's bound, and
// selects (`split_all`), so the loop vectorizes. Each count gives the elements it gave.
@test
fn a_load_through_a_select_of_two_slices_vectorizes() {
    let src = M"(lir ptr 8
sym @f fn global noinline
sym @drive fn global
fn @f
  sig (ptr, ptr, ptr) -> void
  ref p0 16 noalias
  ref p1 16 readonly
  ref p2 16 readonly
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = fconst.f32 0x0
  v6 = fconst.f32 0x3f800000
  v7 = load.i64 v0+8 align 3
  v8 = load.ptr v0 align 3
  v9 = load.i64 v1+8 align 3
  v10 = load.ptr v1 align 3
  v11 = load.i64 v2+8 align 3
  v12 = load.ptr v2 align 3
  v13 = icmp.ule v7, v9
  v14 = icmp.ule v7, v11
  v15 = and.i8 v13, v14
  br v15, b1(v3), b6
b1(v16: i64):
  v17 = icmp.ult v16, v7
  br v17, b2, b6
b2:
  v18 = ptradd v8, v16 * 4
  v19 = load.f32 v18 align 2
  v20 = fcmp.olt v19, v5
  br v20, b3, b4
b3:
  v21 = ptradd v10, v16 * 4
  v22 = load.f32 v21 align 2
  store v22, v18 align 2
  jmp b5
b4:
  v23 = fcmp.ogt v19, v6
  v24 = select.ptr v23, v10, v12
  v25 = ptradd v24, v16 * 4
  v26 = load.f32 v25 align 2
  v27 = fadd.f32 v26, v19
  store v27, v18 align 2
  jmp b5
b5:
  v28 = add.i64 v16, v4
  jmp b1(v28)
b6:
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 256 align 3
  slot s1 size 256 align 3
  slot s2 size 256 align 3
  slot s3 size 48 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = slotaddr s3
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  v7 = iconst.i64 5
  v8 = iconst.i64 2
  v9 = iconst.i64 64
  v10 = iconst.i64 3
  v11 = iconst.i64 131
  store v1, v4 align 3
  store v0, v4+8 align 3
  store v2, v4+16 align 3
  store v9, v4+24 align 3
  store v3, v4+32 align 3
  store v9, v4+40 align 3
  jmp b1(v5)
b1(v12: i64):
  v13 = icmp.ult v12, v9
  br v13, b2, b3
b2:
  v14 = urem.i64 v12, v7
  v15 = sub.i64 v14, v8
  v16 = sitofp.f32 v15
  v17 = ptradd v1, v12 * 4
  store v16, v17 align 2
  v18 = mul.i64 v12, v10
  v19 = sitofp.f32 v18
  v20 = ptradd v2, v12 * 4
  store v19, v20 align 2
  v21 = sub.i64 v5, v12
  v22 = sitofp.f32 v21
  v23 = ptradd v3, v12 * 4
  store v22, v23 align 2
  v24 = add.i64 v12, v6
  jmp b1(v24)
b3:
  v25 = ptradd v4+16
  v26 = ptradd v4+32
  call @f(v4, v25, v26) : (ptr, ptr, ptr) -> void
  jmp b4(v5, v5)
b4(v27: i64, v28: i64):
  v29 = icmp.ult v27, v9
  br v29, b5, b6
b5:
  v30 = ptradd v1, v27 * 4
  v31 = load.f32 v30 align 2
  v32 = fptosi.i64 v31
  v33 = mul.i64 v28, v11
  v34 = add.i64 v33, v32
  v35 = add.i64 v27, v6
  jmp b4(v35, v34)
b6:
  ret v28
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
    let t = text_of(&a, "f");
    assert(t.contains("fadd.v4f32"), t.as_str());
    let ns: [u64; 6] = [0, 1, 3, 4, 9, 37];
    for k in 0..6usize {
        let args: []u64 = [unsafe ns[k]];
        same_as(&b, &a, "drive", args);
    }
}

// An integer difference from the accumulator (`s = s - a[i]`) is a reduction: its lanes take away from 0,
// their sums add to the start value (`red_op`). Each count and start runs as before.
@test
fn a_difference_from_the_accumulator_is_a_reduction() {
    let src = M"(lir ptr 8
sym @subs fn global noinline
sym @drive fn global
fn @subs
  sig (ptr, i64, i32) -> i32
b0(v0: ptr, v1: i64, v2: i32):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3, v2)
b1(v5: i64, v6: i32):
  v7 = icmp.ult v5, v1
  br v7, b2, b3
b2:
  v8 = ptradd v0, v5 * 4
  v9 = load.i32 v8 align 2
  v10 = sub.i32 v6, v9
  v11 = add.i64 v5, v4
  jmp b1(v11, v10)
b3:
  ret v6
fn @drive
  sig (i64, i32) -> i32
  slot s0 size 512 align 3
b0(v0: i64, v1: i32):
  v2 = slotaddr s0
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 128
  v6 = iconst.i32 -1640531535
  jmp b1(v3)
b1(v7: i64):
  v8 = icmp.ult v7, v5
  br v8, b2, b3
b2:
  v9 = trunc.i32 v7
  v10 = mul.i32 v9, v6
  v11 = ptradd v2, v7 * 4
  store v10, v11 align 2
  v12 = add.i64 v7, v4
  jmp b1(v12)
b3:
  v13 = call.i32 @subs(v2, v0, v1) : (ptr, i64, i32) -> i32
  ret v13
)";
    let (b, a) = optimized_for(src, VECTOR, 16, VOPS_ALL);
    let s = text_of(&a, "subs");
    assert(s.contains("sub.v4i32") && s.contains("reduce_add"), s.as_str());
    let lens: [u64; 7] = [0, 1, 3, 4, 9, 33, 128];
    let starts: [u64; 3] = [0, 7, 0x80000000];
    for k in 0..7usize {
        for q in 0..3usize {
            let args: []u64 = [unsafe lens[k], unsafe starts[q]];
            same_as(&b, &a, "drive", args);
        }
    }
}

// An inner loop of a convolution (TSVC s176), `a[i] += b[i + m - j - 1] * c[j]`: the index's invariant
// part regroups (`opt::invariant_sum`: `i + (m - j - 1)`), and the check of the outer index `j`, which the
// loop does not compute, joins the guard (`checks`, `ginv`), so the copy has no check and vectorizes.
// Each count, offset and length gives the sum or the failure it gave.
@test
fn an_inner_loop_with_an_invariant_offset_and_an_outer_check_vectorizes() {
    let src = M"(lir ptr 8
sym @conv fn global noinline
sym @fail fn global noinline cold
sym @drive fn global
fn @fail
  sig (i64) -> void
b0(v0: i64):
  panic "index out of bounds"
fn @conv
  sig (ptr, ptr, ptr, i64, i64, i64) -> void
  ref p0 512 noalias
  ref p1 16 readonly
  ref p2 16 readonly
b0(v0: ptr, v1: ptr, v2: ptr, v3: i64, v4: i64, v5: i64):
  v6 = iconst.i64 0
  v7 = iconst.i64 1
  v8 = load.i64 v1+8 align 3
  v9 = load.ptr v1 align 3
  v10 = load.i64 v2+8 align 3
  v11 = load.ptr v2 align 3
  v12 = icmp.uge v5, v10
  jmp b1(v6)
b1(v13: i64):
  v14 = icmp.ult v13, v3
  br v14, b2, b5
b2:
  v15 = add.i64 v13, v4
  v16 = sub.i64 v15, v5
  v17 = icmp.uge v16, v8
  br v17, b6, b3
b3:
  br v12, b7, b4
b4:
  v18 = ptradd v9, v16 * 4
  v19 = load.i32 v18 align 2
  v20 = ptradd v11, v5 * 4
  v21 = load.i32 v20 align 2
  v22 = mul.i32 v19, v21
  v23 = ptradd v0, v13 * 4
  v24 = load.i32 v23 align 2
  v25 = add.i32 v24, v22
  store v25, v23 align 2
  v26 = add.i64 v13, v7
  jmp b1(v26)
b5:
  ret
b6:
  call @fail(v16) : (i64) -> void
  unreachable
b7:
  call @fail(v5) : (i64) -> void
  unreachable
fn @drive
  sig (i64, i64, i64, i64) -> i64
  slot s0 size 512 align 3
  slot s1 size 512 align 3
  slot s2 size 32 align 3
b0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = slotaddr s0
  v5 = slotaddr s1
  v6 = slotaddr s2
  v7 = iconst.i64 0
  v8 = iconst.i64 1
  v9 = iconst.i64 131
  v10 = iconst.i32 7
  v11 = iconst.i64 100
  v12 = iconst.i64 8
  store v5, v6 align 3
  store v11, v6+8 align 3
  store v5, v6+16 align 3
  store v12, v6+24 align 3
  jmp b1(v7)
b1(v13: i64):
  v14 = icmp.ult v13, v11
  br v14, b2, b3
b2:
  v15 = trunc.i32 v13
  v16 = mul.i32 v15, v10
  v17 = ptradd v5, v13 * 4
  store v16, v17 align 2
  v18 = ptradd v4, v13 * 4
  store v15, v18 align 2
  v19 = add.i64 v13, v8
  jmp b1(v19)
b3:
  v20 = ptradd v6+16
  call @conv(v4, v6, v20, v0, v1, v2) : (ptr, ptr, ptr, i64, i64, i64) -> void
  jmp b4(v7, v7)
b4(v21: i64, v22: i64):
  v23 = icmp.ult v21, v0
  br v23, b5, b6
b5:
  v24 = ptradd v4, v21 * 4
  v25 = load.i32 v24 align 2
  v26 = sext.i64 v25
  v27 = mul.i64 v22, v9
  v28 = add.i64 v27, v26
  v29 = add.i64 v21, v8
  jmp b4(v29, v28)
b6:
  ret v22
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
    let t = text_of(&a, "conv");
    assert(t.contains("mul.v4i32"), t.as_str());
    // (count, m, j): within both slices; past `b` (100 elements) at an iteration; `j` past `c` (8).
    let cases: [[u64; 3]; 8] = [
        [0, 5, 1],
        [1, 5, 1],
        [7, 20, 3],
        [37, 40, 7],
        [64, 30, 0],
        [90, 20, 5],
        [37, 40, 8],
        [5, 0, 1],
    ];
    for k in 0..8usize {
        let cs = unsafe cases[k];
        let (n, m, j) = (cs[0], cs[1], cs[2]);
        let mut fails = false;
        for i in 0..n {
            let x = (i + m).wrapping_sub(j);
            fails = fails || x >= 100 || j >= 8;
        }
        let args4: []u64 = [n, m, j, 0];
        if fails {
            same_outcome(&b, &a, "drive", args4, 0, true);
        } else {
            same_as(&b, &a, "drive", args4);
        }
    }
}

// A triangular solve's row, `for j in 0..i { x[i] -= l[j] * x[j] }`: the loads `x[j]` share the place's
// base, and the header keeps `j` below `i`, so they read other elements (`opt::below_place`); `x[i]` stays
// in a register and the loop vectorizes; with `j` up to `i` (`row2`) the last load reads the place, which
// stays in memory. Each row and length gives the elements it gave.
@test
fn a_row_of_a_triangular_solve_keeps_its_element_in_a_register() {
    let src = M"(lir ptr 8
sym @row fn global noinline
sym @row2 fn global noinline
sym @drive fn global
fn @row
  sig (ptr, ptr, i64) -> void
  ref p0 512 noalias
  ref p1 512 readonly
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = ptradd v0, v2 * 4 inbounds
  jmp b1(v3)
b1(v6: i64):
  v7 = icmp.ult v6, v2
  br v7, b2, b3
b2:
  v8 = ptradd v1, v6 * 4 inbounds
  v9 = load.i32 v8 align 2
  v10 = ptradd v0, v6 * 4 inbounds
  v11 = load.i32 v10 align 2
  v12 = mul.i32 v9, v11
  v13 = load.i32 v5 align 2
  v14 = sub.i32 v13, v12
  store v14, v5 align 2
  v15 = add.i64 v6, v4
  jmp b1(v15)
b3:
  ret
fn @row2
  sig (ptr, ptr, i64) -> void
  ref p0 512 noalias
  ref p1 512 readonly
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = ptradd v0, v2 * 4 inbounds
  v6 = add.i64 v2, v4
  jmp b1(v3)
b1(v7: i64):
  v8 = icmp.ult v7, v6
  br v8, b2, b3
b2:
  v9 = ptradd v1, v7 * 4 inbounds
  v10 = load.i32 v9 align 2
  v11 = ptradd v0, v7 * 4 inbounds
  v12 = load.i32 v11 align 2
  v13 = mul.i32 v10, v12
  v14 = load.i32 v5 align 2
  v15 = sub.i32 v14, v13
  store v15, v5 align 2
  v16 = add.i64 v7, v4
  jmp b1(v16)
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
  v7 = iconst.i64 64
  v8 = iconst.i32 3
  v9 = iconst.i64 128
  v10 = ptradd v1+256
  jmp b1(v3)
b1(v11: i64):
  v12 = icmp.ult v11, v9
  br v12, b2, b3
b2:
  v13 = trunc.i32 v11
  v14 = mul.i32 v13, v6
  v15 = ptradd v1, v11 * 4
  store v14, v15 align 2
  v16 = sub.i32 v13, v8
  v17 = ptradd v2, v11 * 4
  store v16, v17 align 2
  v18 = add.i64 v11, v4
  jmp b1(v18)
b3:
  call @row(v1, v2, v0) : (ptr, ptr, i64) -> void
  call @row2(v10, v2, v0) : (ptr, ptr, i64) -> void
  jmp b4(v3, v3)
b4(v19: i64, v20: i64):
  v21 = icmp.ult v19, v9
  br v21, b5, b6
b5:
  v22 = ptradd v1, v19 * 4
  v23 = load.i32 v22 align 2
  v24 = sext.i64 v23
  v25 = mul.i64 v20, v5
  v26 = add.i64 v25, v24
  v27 = add.i64 v19, v4
  jmp b4(v27, v26)
b6:
  ret v20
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
    let t = text_of(&a, "row");
    assert(t.contains("mul.v4i32"), t.as_str());
    let ns: [u64; 7] = [0, 1, 3, 4, 8, 9, 37];
    for k in 0..7usize {
        let args: []u64 = [unsafe ns[k]];
        same_as(&b, &a, "drive", args);
    }
}

// A switch on a lane value whose every case stores one place (TSVC s442): one block whose stored value
// and latch argument are chains of selects on the cases' comparisons, the first case outermost
// (`linearize_switch`), so the loop vectorizes. Each count gives the elements it gave, and a value two
// cases name takes the first's.
@test
fn a_switch_whose_cases_store_one_place_vectorizes_as_selects() {
    let src = M"(lir ptr 8
sym @sw fn global noinline
sym @drive fn global
fn @sw
  sig (ptr, ptr, ptr, i64) -> void
  ref p0 512 noalias
  ref p1 512 noalias
  ref p2 512 readonly
b0(v0: ptr, v1: ptr, v2: ptr, v3: i64):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i32 3
  v7 = iconst.i32 5
  v8 = iconst.i32 7
  jmp b1(v4)
b1(v9: i64):
  v10 = icmp.ult v9, v3
  br v10, b2, b7
b2:
  v11 = ptradd v2, v9 * 4
  v12 = load.i32 v11 align 2
  v13 = and.i32 v12, v6
  v14 = ptradd v0, v9 * 4
  switch v13 [1 -> b3, 2 -> b4, 1 -> b5] else b6
b3:
  v15 = mul.i32 v12, v6
  store v15, v14 align 2
  jmp b8(v12)
b4:
  v16 = sub.i32 v12, v7
  store v16, v14 align 2
  jmp b8(v16)
b5:
  store v7, v14 align 2
  jmp b8(v8)
b6:
  v17 = xor.i32 v12, v8
  store v17, v14 align 2
  jmp b8(v6)
b7:
  ret
b8(v18: i32):
  v19 = ptradd v1, v9 * 4
  store v18, v19 align 2
  v20 = add.i64 v9, v5
  jmp b1(v20)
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
  v8 = iconst.i64 128
  v9 = iconst.i32 11
  jmp b1(v4)
b1(v10: i64):
  v11 = icmp.ult v10, v8
  br v11, b2, b3
b2:
  v12 = trunc.i32 v10
  v13 = mul.i32 v12, v7
  v14 = xor.i32 v13, v9
  v15 = ptradd v3, v10 * 4
  store v14, v15 align 2
  v16 = ptradd v1, v10 * 4
  store v12, v16 align 2
  v17 = ptradd v2, v10 * 4
  store v13, v17 align 2
  v18 = add.i64 v10, v5
  jmp b1(v18)
b3:
  call @sw(v1, v2, v3, v0) : (ptr, ptr, ptr, i64) -> void
  jmp b4(v4, v4)
b4(v19: i64, v20: i64):
  v21 = icmp.ult v19, v8
  br v21, b5, b6
b5:
  v22 = ptradd v1, v19 * 4
  v23 = load.i32 v22 align 2
  v24 = ptradd v2, v19 * 4
  v25 = load.i32 v24 align 2
  v26 = mul.i32 v25, v7
  v27 = xor.i32 v26, v23
  v28 = sext.i64 v27
  v29 = mul.i64 v20, v6
  v30 = add.i64 v29, v28
  v31 = add.i64 v19, v5
  jmp b4(v31, v30)
b6:
  ret v20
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
    let t = text_of(&a, "sw");
    assert(t.contains("vsel.v4i32"), t.as_str());
    let ns: [u64; 7] = [0, 1, 3, 4, 8, 9, 37];
    for k in 0..7usize {
        let args: []u64 = [unsafe ns[k]];
        same_as(&b, &a, "drive", args);
    }
}

// An extreme with its first index vectorizes (`arg_pair`): each lane keeps its value and the counter where
// `x REL value` holds, the exit takes of all lanes the preferred value, of equal ones the lowest index
// (`arg_exit`). Integers with ties (the least value first at 5, in a lane the exit reads after the lane of
// the next one, at 32), floats with NaNs (never taken) and both zeros, from a start value and from a NaN
// (nothing taken); each count runs as before.
@test
fn an_extreme_and_its_first_index_vectorize() {
    let src = M"(lir ptr 8
sym @am fn global noinline
sym @fm fn global noinline
sym @drive fn global
fn @am
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i32 3
  v5 = iconst.i64 77
  jmp b1(v2, v4, v5)
b1(v6: i64, v7: i32, v8: i64):
  v9 = icmp.ult v6, v1
  br v9, b2, b3
b2:
  v10 = ptradd v0, v6 * 4
  v11 = load.i32 v10 align 2
  v12 = icmp.slt v11, v7
  v13 = select.i32 v12, v11, v7
  v14 = select.i64 v12, v6, v8
  v15 = add.i64 v6, v3
  jmp b1(v15, v13, v14)
b3:
  v16 = sext.i64 v7
  v17 = iconst.i64 1000003
  v18 = mul.i64 v16, v17
  v19 = add.i64 v18, v8
  ret v19
fn @fm
  sig (ptr, i64, f32) -> i64
b0(v0: ptr, v1: i64, v2: f32):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 5
  jmp b1(v3, v2, v5)
b1(v6: i64, v7: f32, v8: i64):
  v9 = icmp.ult v6, v1
  br v9, b2, b3
b2:
  v10 = ptradd v0, v6 * 4
  v11 = load.f32 v10 align 2
  v12 = fcmp.ogt v7, v11
  v13 = select.f32 v12, v11, v7
  v14 = select.i64 v12, v6, v8
  v15 = add.i64 v6, v4
  jmp b1(v15, v13, v14)
b3:
  v16 = bitcast.i32 v7
  v17 = zext.i64 v16
  v18 = iconst.i64 1000003
  v19 = mul.i64 v17, v18
  v20 = add.i64 v19, v8
  ret v20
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
  v6 = iconst.i64 9
  v7 = iconst.i64 4
  v8 = iconst.i64 11
  v9 = iconst.i64 13
  v10 = iconst.i32 2143289344
  v11 = iconst.i32 -2147483648
  v12 = iconst.i64 7
  jmp b1(v3)
b1(v13: i64):
  v14 = icmp.ult v13, v5
  br v14, b2, b3
b2:
  v15 = add.i64 v13, v7
  v16 = mul.i64 v15, v12
  v17 = urem.i64 v16, v6
  v18 = sub.i64 v17, v7
  v19 = trunc.i32 v18
  v20 = ptradd v1, v13 * 4
  store v19, v20 align 2
  v21 = sitofp.f32 v19
  v22 = bitcast.i32 v21
  v23 = urem.i64 v13, v8
  v24 = icmp.eq v23, v7
  v25 = select.i32 v24, v10, v22
  v26 = urem.i64 v13, v9
  v27 = icmp.eq v26, v7
  v28 = select.i32 v27, v11, v25
  v29 = ptradd v2, v13 * 4
  store v28, v29 align 2
  v30 = add.i64 v13, v4
  jmp b1(v30)
b3:
  v31 = call.i64 @am(v1, v0) : (ptr, i64) -> i64
  v32 = fconst.f32 0x40400000
  v33 = call.i64 @fm(v2, v0, v32) : (ptr, i64, f32) -> i64
  v34 = fconst.f32 0x7fc00000
  v35 = call.i64 @fm(v2, v0, v34) : (ptr, i64, f32) -> i64
  v36 = xor.i64 v31, v33
  v37 = mul.i64 v36, v12
  v38 = xor.i64 v37, v35
  ret v38
)";
    let (b, a) = optimized_for(src, VECTOR, 16, VOPS_ALL);
    let m = text_of(&a, "am");
    assert(m.contains("vcmp.slt.v2i32") && m.contains("vsel.v2i64"), m.as_str());
    let f = text_of(&a, "fm");
    assert(f.contains("vcmp.olt.v2i32") && f.contains("vsel.v2i64"), f.as_str());
    for n in 0..90u64 {
        let args: []u64 = [n];
        same_as(&b, &a, "drive", args);
    }
}

// Scalar splat-store fill loops (`i16`, `i32`, `i64`) vectorize into `splat` + wide vector stores:
// both with a direct pointer parameter, with a struct-reloaded pointer (`VK_INVP` + runtime non-overlap
// guard when `noalias`/`tbaa` are absent), and for constant counts below `vector * lanes` (`vcopies` cap).
@test
fn splat_store_fill_loops_vectorize_for_u16_u32_and_u64() {
    let src = M"(lir ptr 8
sym @fill_u16 fn global noinline
sym @fill_u32 fn global noinline
sym @fill_u64 fn global noinline
sym @fill_u32_reload fn global noinline
sym @fill_u64_reload fn global noinline
sym @fill_u32_const8 fn global noinline
sym @drive_reload fn global
sym @drive_alias fn global
sym @drive_const8 fn global
fn @fill_u16
  sig (ptr, i64, i16) -> void
b0(v0: ptr, v1: i64, v2: i16):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3)
b1(v5: i64):
  v6 = icmp.ult v5, v1
  br v6, b2, b3
b2:
  v7 = ptradd v0, v5 * 2
  store v2, v7 align 1
  v8 = add.i64 v5, v4
  jmp b1(v8)
b3:
  ret
fn @fill_u32
  sig (ptr, i64, i32) -> void
b0(v0: ptr, v1: i64, v2: i32):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3)
b1(v5: i64):
  v6 = icmp.ult v5, v1
  br v6, b2, b3
b2:
  v7 = ptradd v0, v5 * 4
  store v2, v7 align 2
  v8 = add.i64 v5, v4
  jmp b1(v8)
b3:
  ret
fn @fill_u64
  sig (ptr, i64, i64) -> void
b0(v0: ptr, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3)
b1(v5: i64):
  v6 = icmp.ult v5, v1
  br v6, b2, b3
b2:
  v7 = ptradd v0, v5 * 8
  store v2, v7 align 3
  v8 = add.i64 v5, v4
  jmp b1(v8)
b3:
  ret
fn @fill_u32_reload
  sig (ptr, i64, i32) -> void
b0(v0: ptr, v1: i64, v2: i32):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3)
b1(v5: i64):
  v6 = icmp.ult v5, v1
  br v6, b2, b3
b2:
  v7 = load.ptr v0 align 3
  v8 = ptradd v7, v5 * 4
  store v2, v8 align 2
  v9 = add.i64 v5, v4
  jmp b1(v9)
b3:
  ret
fn @fill_u64_reload
  sig (ptr, i64, i64) -> void
b0(v0: ptr, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3)
b1(v5: i64):
  v6 = icmp.ult v5, v1
  br v6, b2, b3
b2:
  v7 = load.ptr v0 align 3
  v8 = ptradd v7, v5 * 8
  store v2, v8 align 3
  v9 = add.i64 v5, v4
  jmp b1(v9)
b3:
  ret
fn @fill_u32_const8
  sig (ptr, i32) -> void
b0(v0: ptr, v1: i32):
  v2 = iconst.i64 0
  v3 = iconst.i64 8
  v4 = iconst.i64 1
  jmp b1(v2)
b1(v5: i64):
  v6 = icmp.ult v5, v3
  br v6, b2, b3
b2:
  v7 = ptradd v0, v5 * 4
  store v1, v7 align 2
  v8 = add.i64 v5, v4
  jmp b1(v8)
b3:
  ret
fn @drive_reload
  sig (i64, i32) -> i64
  slot s0 size 8 align 3
  slot s1 size 256 align 3
b0(v0: i64, v1: i32):
  v2 = slotaddr s0
  v3 = slotaddr s1
  store v3, v2 align 3
  call @fill_u32_reload(v2, v0, v1) : (ptr, i64, i32) -> void
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  jmp b1(v4, v4)
b1(v6: i64, v7: i64):
  v8 = icmp.ult v6, v0
  br v8, b2, b3
b2:
  v9 = ptradd v3, v6 * 4
  v10 = load.i32 v9 align 2
  v11 = zext.i64 v10
  v12 = add.i64 v7, v11
  v13 = add.i64 v6, v5
  jmp b1(v13, v12)
b3:
  ret v7
fn @drive_alias
  sig (i64) -> i64
  slot s0 size 128 align 3
  slot s1 size 128 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 16
  jmp b1(v3)
b1(v6: i64):
  v7 = icmp.ult v6, v5
  br v7, b2, b3
b2:
  v8 = ptradd v1, v6 * 8
  store v3, v8 align 3
  v9 = ptradd v2, v6 * 8
  store v3, v9 align 3
  v10 = add.i64 v6, v4
  jmp b1(v10)
b3:
  v11 = ptradd v1+8
  store v1, v11 align 3
  v12 = ptrtoint.i64 v2
  call @fill_u64_reload(v11, v0, v12) : (ptr, i64, i64) -> void
  v13 = load.i64 v1+24 align 3
  v14 = load.i64 v2+24 align 3
  v15 = icmp.eq v13, v3
  v16 = icmp.eq v14, v12
  v17 = and.i8 v15, v16
  v18 = zext.i64 v17
  ret v18
fn @drive_const8
  sig (i32) -> i64
  slot s0 size 32 align 3
b0(v0: i32):
  v1 = slotaddr s0
  call @fill_u32_const8(v1, v0) : (ptr, i32) -> void
  v2 = iconst.i64 0
  v3 = iconst.i64 8
  v4 = iconst.i64 1
  jmp b1(v2, v2)
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v3
  br v7, b2, b3
b2:
  v8 = ptradd v1, v5 * 4
  v9 = load.i32 v8 align 2
  v10 = zext.i64 v9
  v11 = add.i64 v6, v10
  v12 = add.i64 v5, v4
  jmp b1(v12, v11)
b3:
  ret v6
)";
    let bu = lu::Budgets {
        peel: 200,
        partial: 32,
        version: 0,
        version_checks: u32::MAX,
        unswitch: 0,
        rotate: 0,
        vector: 4,
        interleave: 4,
        fin: 512,
    };
    let (b, a) = optimized(src, bu);
    let t16 = text_of(&a, "fill_u16");
    assert(t16.contains("splat.v8i16") && count(&t16, "store ") >= 4, t16.as_str());
    let t32 = text_of(&a, "fill_u32");
    assert(t32.contains("splat.v4i32") && count(&t32, "store ") >= 4, t32.as_str());
    let t64 = text_of(&a, "fill_u64");
    assert(t64.contains("splat.v2i64") && count(&t64, "store ") >= 4, t64.as_str());
    let tr32 = text_of(&a, "fill_u32_reload");
    assert(tr32.contains("splat.v4i32") && tr32.contains("icmp.ule") && count(&tr32, "store ") >= 4, tr32.as_str());
    let tr64 = text_of(&a, "fill_u64_reload");
    assert(tr64.contains("splat.v2i64") && tr64.contains("icmp.ule") && count(&tr64, "store ") >= 4, tr64.as_str());
    let tc8 = text_of(&a, "fill_u32_const8");
    assert(tc8.contains("splat.v4i32") && count(&tc8, "store ") == 2, tc8.as_str());
    for n in [0u64, 1, 3, 4, 15, 16, 17, 33, 64] {
        let args: []u64 = [n, 0x12345678];
        same_as(&b, &a, "drive_reload", args);
    }
    let cargs: []u64 = [0x9ABCDEF0];
    same_as(&b, &a, "drive_const8", cargs);
    let aargs: []u64 = [16];
    same_outcome(&b, &a, "drive_alias", aargs, 1, false);
}

// General Karrenberg & Hack DAG if-conversion (`linearize_dag`): 3-way if / else-if / else with
// full-coverage store coalescing, sequential diamonds with cut-vertex unconditional merge,
// value-producing 4-way switch, and short-circuit `&&` conditional masked store (`int_mask` on
// compound `VK_MASK`).
@test
fn dag_multi_branch_switch_and_short_circuit_vectorize() {
    let src = M"(lir ptr 8
sym @sign3 fn global noinline
sym @seq_diamonds fn global noinline
sym @val_switch fn global noinline
sym @and_store fn global noinline
sym @drive fn global
fn @sign3
  sig (ptr, ptr, i64) -> void
  ref p0 0 noalias
  ref p1 0 noalias
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 0
  v6 = iconst.i32 -1
  v7 = iconst.i32 1
  jmp b1(v3)
b1(v8: i64):
  v9 = icmp.ult v8, v2
  br v9, b3, b2
b2:
  ret
b3:
  v10 = ptradd v0, v8 * 4 inbounds
  v11 = load.i32 v10 align 2
  v12 = ptradd v1, v8 * 4 inbounds
  v13 = icmp.slt v11, v5
  br v13, b4, b5
b4:
  store v6, v12 align 2
  jmp b8
b5:
  v14 = icmp.eq v11, v5
  br v14, b6, b7
b6:
  store v5, v12 align 2
  jmp b8
b7:
  store v7, v12 align 2
  jmp b8
b8:
  v15 = add.i64 v8, v4
  jmp b1(v15)
fn @seq_diamonds
  sig (ptr, ptr, i64) -> void
  ref p0 0 noalias
  ref p1 0 noalias
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 0
  v6 = iconst.i32 10
  jmp b1(v3)
b1(v7: i64):
  v8 = icmp.ult v7, v2
  br v8, b3, b2
b2:
  ret
b3:
  v9 = ptradd v0, v7 * 4 inbounds
  v10 = load.i32 v9 align 2
  v11 = icmp.slt v10, v5
  br v11, b4, b5(v10)
b4:
  v12 = neg.i32 v10
  jmp b5(v12)
b5(v13: i32):
  v14 = icmp.sgt v13, v6
  br v14, b6(v6), b6(v13)
b6(v15: i32):
  v16 = ptradd v1, v7 * 4 inbounds
  store v15, v16 align 2
  v17 = add.i64 v7, v4
  jmp b1(v17)
fn @val_switch
  sig (ptr, ptr, i64) -> void
  ref p0 0 noalias
  ref p1 0 noalias
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 3
  v6 = iconst.i32 11
  v7 = iconst.i32 22
  v8 = iconst.i32 33
  v9 = iconst.i32 44
  jmp b1(v3)
b1(v10: i64):
  v11 = icmp.ult v10, v2
  br v11, b3, b2
b2:
  ret
b3:
  v12 = ptradd v0, v10 * 4 inbounds
  v13 = load.i32 v12 align 2
  v14 = and.i32 v13, v5
  switch v14 [0 -> b4, 1 -> b5, 2 -> b6] else b7
b4:
  v15 = add.i32 v13, v6
  jmp b8(v15)
b5:
  v16 = add.i32 v13, v7
  jmp b8(v16)
b6:
  v17 = add.i32 v13, v8
  jmp b8(v17)
b7:
  v18 = add.i32 v13, v9
  jmp b8(v18)
b8(v19: i32):
  v20 = ptradd v1, v10 * 4 inbounds
  store v19, v20 align 2
  v21 = add.i64 v10, v4
  jmp b1(v21)
fn @and_store
  sig (ptr, ptr, i64) -> void
  ref p0 0 noalias
  ref p1 0 noalias
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 0
  v6 = iconst.i32 10
  v7 = iconst.i32 77
  jmp b1(v3)
b1(v8: i64):
  v9 = icmp.ult v8, v2
  br v9, b3, b2
b2:
  ret
b3:
  v10 = ptradd v0, v8 * 4 inbounds
  v11 = load.i32 v10 align 2
  v12 = icmp.sgt v11, v5
  br v12, b4, b6
b4:
  v13 = icmp.slt v11, v6
  br v13, b5, b6
b5:
  v14 = ptradd v1, v8 * 4 inbounds
  store v7, v14 align 2
  jmp b6
b6:
  v15 = add.i64 v8, v4
  jmp b1(v15)
fn @drive
  sig (i64) -> i64
  slot s0 size 128 align 4
  slot s1 size 128 align 4
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 32
  v6 = iconst.i32 7
  v7 = iconst.i32 15
  jmp b1(v3)
b1(v8: i64):
  v9 = icmp.ult v8, v5
  br v9, b2, b3
b2:
  v10 = trunc.i32 v8
  v11 = mul.i32 v10, v6
  v12 = and.i32 v11, v7
  v13 = sub.i32 v12, v6
  v14 = ptradd v1, v8 * 4
  store v13, v14 align 2
  v15 = ptradd v2, v8 * 4
  store v10, v15 align 2
  v16 = add.i64 v8, v4
  jmp b1(v16)
b3:
  call @sign3(v1, v2, v0) : (ptr, ptr, i64) -> void
  v17 = iconst.i64 0
  jmp b4(v3, v17)
b4(v18: i64, v19: i64):
  v20 = icmp.ult v18, v5
  br v20, b5, b6
b5:
  v21 = ptradd v2, v18 * 4
  v22 = load.i32 v21 align 2
  v23 = sext.i64 v22
  v24 = iconst.i64 31
  v25 = mul.i64 v19, v24
  v26 = add.i64 v25, v23
  v27 = add.i64 v18, v4
  jmp b4(v27, v26)
b6:
  call @seq_diamonds(v1, v2, v0) : (ptr, ptr, i64) -> void
  jmp b7(v3, v19)
b7(v28: i64, v29: i64):
  v30 = icmp.ult v28, v5
  br v30, b8, b9
b8:
  v31 = ptradd v2, v28 * 4
  v32 = load.i32 v31 align 2
  v33 = sext.i64 v32
  v34 = iconst.i64 31
  v35 = mul.i64 v29, v34
  v36 = add.i64 v35, v33
  v37 = add.i64 v28, v4
  jmp b7(v37, v36)
b9:
  call @val_switch(v1, v2, v0) : (ptr, ptr, i64) -> void
  call @and_store(v1, v2, v0) : (ptr, ptr, i64) -> void
  jmp b10(v3, v29)
b10(v38: i64, v39: i64):
  v40 = icmp.ult v38, v5
  br v40, b11, b12
b11:
  v41 = ptradd v2, v38 * 4
  v42 = load.i32 v41 align 2
  v43 = sext.i64 v42
  v44 = iconst.i64 31
  v45 = mul.i64 v39, v44
  v46 = add.i64 v45, v43
  v47 = add.i64 v38, v4
  jmp b10(v47, v46)
b12:
  ret v39
)";
    let (b, a) = optimized_pred(src, VECTOR, 16, VOPS_ALL, 4);
    let ts3 = text_of(&a, "sign3");
    assert(ts3.contains("or.v4i32") && ts3.contains("store") && !ts3.contains("store_masked"), ts3.as_str());
    let tsd = text_of(&a, "seq_diamonds");
    assert(tsd.contains("vsel.v4i32") && tsd.contains("load.v4i32"), tsd.as_str());
    let tsw = text_of(&a, "val_switch");
    assert(tsw.contains("vsel.v4i32") && tsw.contains("load.v4i32"), tsw.as_str());
    let tas = text_of(&a, "and_store");
    assert(tas.contains("load.v4i32") && tas.contains("store_masked"), tas.as_str());
    for n in [0u64, 1, 3, 4, 5, 7, 8, 13, 16, 17, 31, 32] {
        let args: []u64 = [n];
        same_as(&b, &a, "drive", args);
    }
}

// Expanded carried reductions: first-wins (`<`) vs last-wins (`<=`) `argmin` on duplicates,
// inverted-polarity `argmax`, last-match `O_SELECT` (`VK_LM`) for value and index, and compound
// `bool_red` (`any |= (a[i] > 0 && a[i] < 10)`).
@test
fn argmin_last_wins_last_match_and_compound_bool_red_vectorize() {
    let src = M"(lir ptr 8
sym @argmin_first fn global noinline
sym @argmin_last fn global noinline
sym @argmax_inv fn global noinline
sym @last_match_both fn global noinline
sym @bool_and_red fn global noinline
sym @drive fn global
fn @argmin_first
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i32 2147483647
  jmp b1(v2, v4, v2)
b1(v5: i64, v6: i32, v7: i64):
  v8 = icmp.ult v5, v1
  br v8, b3, b2
b2:
  v9 = sext.i64 v6
  v10 = iconst.i64 1000
  v11 = mul.i64 v9, v10
  v12 = add.i64 v11, v7
  ret v12
b3:
  v13 = ptradd v0, v5 * 4 inbounds
  v14 = load.i32 v13 align 2
  v15 = icmp.slt v14, v6
  v16 = select.i32 v15, v14, v6
  v17 = select.i64 v15, v5, v7
  v18 = add.i64 v5, v3
  jmp b1(v18, v16, v17)
fn @argmin_last
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i32 2147483647
  jmp b1(v2, v4, v2)
b1(v5: i64, v6: i32, v7: i64):
  v8 = icmp.ult v5, v1
  br v8, b3, b2
b2:
  v9 = sext.i64 v6
  v10 = iconst.i64 1000
  v11 = mul.i64 v9, v10
  v12 = add.i64 v11, v7
  ret v12
b3:
  v13 = ptradd v0, v5 * 4 inbounds
  v14 = load.i32 v13 align 2
  v15 = icmp.sle v14, v6
  v16 = select.i32 v15, v14, v6
  v17 = select.i64 v15, v5, v7
  v18 = add.i64 v5, v3
  jmp b1(v18, v16, v17)
fn @argmax_inv
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i32 -2147483648
  jmp b1(v2, v4, v2)
b1(v5: i64, v6: i32, v7: i64):
  v8 = icmp.ult v5, v1
  br v8, b3, b2
b2:
  v9 = sext.i64 v6
  v10 = iconst.i64 1000
  v11 = mul.i64 v9, v10
  v12 = add.i64 v11, v7
  ret v12
b3:
  v13 = ptradd v0, v5 * 4 inbounds
  v14 = load.i32 v13 align 2
  v15 = icmp.sge v6, v14
  v16 = select.i32 v15, v6, v14
  v17 = select.i64 v15, v7, v5
  v18 = add.i64 v5, v3
  jmp b1(v18, v16, v17)
fn @last_match_both
  sig (ptr, i64, i32) -> i64
b0(v0: ptr, v1: i64, v2: i32):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 -99
  v6 = iconst.i64 999
  jmp b1(v3, v5, v6)
b1(v7: i64, v8: i32, v9: i64):
  v10 = icmp.ult v7, v1
  br v10, b3, b2
b2:
  v11 = sext.i64 v8
  v12 = iconst.i64 1000
  v13 = mul.i64 v11, v12
  v14 = add.i64 v13, v9
  ret v14
b3:
  v15 = ptradd v0, v7 * 4 inbounds
  v16 = load.i32 v15 align 2
  v17 = icmp.sgt v16, v2
  v18 = select.i32 v17, v16, v8
  v19 = select.i64 v17, v7, v9
  v20 = add.i64 v7, v4
  jmp b1(v20, v18, v19)
fn @bool_and_red
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i8 0
  v5 = iconst.i32 2
  v6 = iconst.i32 6
  jmp b1(v2, v4)
b1(v7: i64, v8: i8):
  v9 = icmp.ult v7, v1
  br v9, b3, b2
b2:
  v10 = zext.i64 v8
  ret v10
b3:
  v11 = ptradd v0, v7 * 4 inbounds
  v12 = load.i32 v11 align 2
  v13 = icmp.sgt v12, v5
  v14 = icmp.slt v12, v6
  v15 = and.i8 v13, v14
  v16 = select.i8 v8, v8, v15
  v17 = add.i64 v7, v3
  jmp b1(v17, v16)
fn @drive
  sig (i64, i32) -> i64
  slot s0 size 128 align 4
b0(v0: i64, v1: i32):
  v2 = slotaddr s0
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 32
  v6 = iconst.i32 3
  v7 = iconst.i32 7
  jmp b1(v3)
b1(v8: i64):
  v9 = icmp.ult v8, v5
  br v9, b2, b3
b2:
  v10 = trunc.i32 v8
  v11 = and.i32 v10, v7
  v12 = sub.i32 v11, v6
  v13 = ptradd v2, v8 * 4
  store v12, v13 align 2
  v14 = add.i64 v8, v4
  jmp b1(v14)
b3:
  v15 = call.i64 @argmin_first(v2, v0) : (ptr, i64) -> i64
  v16 = call.i64 @argmin_last(v2, v0) : (ptr, i64) -> i64
  v17 = call.i64 @argmax_inv(v2, v0) : (ptr, i64) -> i64
  v18 = call.i64 @last_match_both(v2, v0, v1) : (ptr, i64, i32) -> i64
  v19 = call.i64 @bool_and_red(v2, v0) : (ptr, i64) -> i64
  v20 = iconst.i64 31
  v21 = mul.i64 v15, v20
  v22 = add.i64 v21, v16
  v23 = mul.i64 v22, v20
  v24 = add.i64 v23, v17
  v25 = mul.i64 v24, v20
  v26 = add.i64 v25, v18
  v27 = mul.i64 v26, v20
  v28 = add.i64 v27, v19
  ret v28
)";
    let (b, a) = optimized_with(src, VECTOR, 16, VOPS_ALL, 4, false);
    for name in ["argmin_first", "argmin_last", "argmax_inv", "bool_and_red"] {
        let t = text_of(&a, name);
        assert(t.contains("vcmp.") && (t.contains("load.v4i32") || t.contains("load.v2i32")), t.as_str());
    }
    // `last_match_both` carries an i64 index (only 2 lanes at 16B); profitable at 4 lanes (32B).
    let (b32, a32) = optimized_with(src, VECTOR, 32, VOPS_ALL, 4, false);
    let tlm = text_of(&a32, "last_match_both");
    assert(tlm.contains("vcmp.") && tlm.contains("load.v4i32"), tlm.as_str());
    for n in [0u64, 1, 2, 4, 7, 8, 9, 15, 16, 17, 32] {
        for thresh in [0u64, 3, 100] {
            let args: []u64 = [n, thresh];
            same_as(&b, &a, "drive", args);
            same_as(&b32, &a32, "drive", args);
        }
    }
}

// Non-power-of-2 constant counter step (`i += 3` with secondary induction), dead-flag `addo`/`subo`,
// safe speculative load from a stack slot, and adversarial negative test for a conditional load
// guarded by `ptr != null` (must NOT speculate/fault when `ptr == null`).
@test
fn non_pow2_step_dead_addo_and_spec_loads_vectorize() {
    let src = M"(lir ptr 8
sym @step3_ind fn global noinline
sym @dead_addo_subo fn global noinline
sym @slot_spec_load fn global noinline
sym @nullable_guard fn global noinline
sym @drive fn global
fn @step3_ind
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 3
  v4 = iconst.i32 2
  v5 = iconst.i32 0
  jmp b1(v2, v5, v5)
b1(v6: i64, v7: i32, v8: i32):
  v9 = icmp.ult v6, v1
  br v9, b3, b2
b2:
  v10 = add.i32 v7, v8
  v11 = sext.i64 v10
  ret v11
b3:
  v12 = ptradd v0, v6 * 4 inbounds
  v13 = load.i32 v12 align 2
  v14 = add.i32 v13, v8
  v15 = add.i32 v7, v14
  v16 = add.i32 v8, v4
  v17 = add.i64 v6, v3
  jmp b1(v17, v15, v16)
fn @dead_addo_subo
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
  br v7, b3, b2
b2:
  ret
b3:
  v8 = ptradd v0, v6 * 4 inbounds
  v9 = load.i32 v8 align 2
  v10 = ptradd v1, v6 * 4 inbounds
  v11 = load.i32 v10 align 2
  v12, v13 = addo.u.i32 v9, v11
  v14, v15 = subo.u.i32 v12, v11
  v16 = ptradd v2, v6 * 4 inbounds
  store v14, v16 align 2
  v17, v18 = addo.u.i64 v6, v5
  jmp b1(v17)
fn @slot_spec_load
  sig (ptr, i64) -> i64
  slot s0 size 128 align 4
b0(v0: ptr, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 32
  v6 = iconst.i32 0
  jmp b1(v3)
b1(v7: i64):
  v8 = icmp.ult v7, v5
  br v8, b2, b3
b2:
  v9 = trunc.i32 v7
  v10 = ptradd v2, v7 * 4
  store v9, v10 align 2
  v11 = add.i64 v7, v4
  jmp b1(v11)
b3:
  jmp b4(v3, v6)
b4(v12: i64, v13: i32):
  v14 = icmp.ult v12, v5
  br v14, b6, b5
b5:
  v15 = sext.i64 v13
  ret v15
b6:
  v16 = ptradd v0, v12 * 4 inbounds
  v17 = load.i32 v16 align 2
  v18 = icmp.sgt v17, v6
  br v18, b7, b8(v13)
b7:
  v19 = ptradd v2, v12 * 4 inbounds
  v20 = load.i32 v19 align 2
  v21 = add.i32 v13, v20
  jmp b8(v21)
b8(v22: i32):
  v23 = add.i64 v12, v4
  jmp b4(v23, v22)
fn @nullable_guard
  sig (ptr, ptr, i64) -> i64
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 0
  v6 = inttoptr.ptr v3
  jmp b1(v3, v5)
b1(v7: i64, v8: i32):
  v9 = icmp.ult v7, v2
  br v9, b3, b2
b2:
  v10 = sext.i64 v8
  ret v10
b3:
  v11 = ptradd v0, v7 * 4 inbounds
  v12 = load.i32 v11 align 2
  v13 = icmp.sgt v12, v5
  br v13, b4, b5(v8)
b4:
  v14 = ptradd v1, v7 * 4
  v15 = load.i32 v14 align 2
  v16 = add.i32 v8, v15
  jmp b5(v16)
b5(v17: i32):
  v18 = add.i64 v7, v4
  jmp b1(v18, v17)
fn @drive
  sig (i64) -> i64
  slot s0 size 160 align 4
  slot s1 size 160 align 4
  slot s2 size 160 align 4
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i64 40
  v7 = iconst.i32 -1
  v8 = iconst.i32 3
  jmp b1(v4)
b1(v9: i64):
  v10 = icmp.ult v9, v6
  br v10, b2, b3
b2:
  v11 = trunc.i32 v9
  v12 = mul.i32 v11, v8
  v13 = ptradd v1, v9 * 4
  store v12, v13 align 2
  v14 = ptradd v2, v9 * 4
  store v7, v14 align 2
  v15 = add.i64 v9, v5
  jmp b1(v15)
b3:
  v16 = call.i64 @step3_ind(v1, v0) : (ptr, i64) -> i64
  call @dead_addo_subo(v1, v2, v3, v0) : (ptr, ptr, ptr, i64) -> void
  v17 = call.i64 @slot_spec_load(v1, v0) : (ptr, i64) -> i64
  v18 = inttoptr.ptr v4
  v19 = call.i64 @nullable_guard(v2, v18, v0) : (ptr, ptr, i64) -> i64
  v20 = load.i32 v3 align 2
  v21 = sext.i64 v20
  v22 = add.i64 v16, v17
  v23 = add.i64 v22, v19
  v24 = add.i64 v23, v21
  ret v24
)";
    let mut err = String::new();
    let qb = lparse::parse(src, &mut err);
    assert(qb.is_some(), err.as_str());
    let b = qb.unwrap();
    let mut a = lparse::parse(src, &mut err).unwrap();
    a.cpu.vector = 16;
    a.vops = VOPS_ALL;
    a.cpu.vec_perm3 = 1;
    let none = Vector::<bool>::new();
    lrun::optimize(&mut a, &none, lopt::Config { inline: il::SPEED, loops: VECTOR });
    let mut v = verify::Verifier::new();
    for i in 0..a.syms.len() {
        let s = a.syms[i];
        if s.def != NONE && s.kind == SK_FUNC {
            assert(v.check(&a, a.spell(s.name), &a.bodies[s.def as usize]), v.err.as_str());
        }
    }
    let ts3 = text_of(&a, "step3_ind");
    assert(ts3.contains("v4i32"), ts3.as_str());
    let tao = text_of(&a, "dead_addo_subo");
    assert(tao.contains("add.v4i32") && tao.contains("sub.v4i32"), tao.as_str());
    let tsl = text_of(&a, "slot_spec_load");
    assert(tsl.contains("load.v4i32"), tsl.as_str());
    // Must NOT speculate the unguarded load through `v1` (which is null when `v2` is all -1).
    let tng = text_of(&a, "nullable_guard");
    assert(!tng.contains("load.v4i32"), tng.as_str());
    for n in [0u64, 1, 2, 3, 4, 7, 12, 13, 25, 37, 40] {
        let args: []u64 = [n];
        same_as(&b, &a, "drive", args);
    }
}

// An interleaved vector reduction (`nv > 1`) fuses its 1-vector tail loop so the combined vector
// accumulator flows into the 1-vector loop and only one horizontal reduction runs after both loops.
@test
fn interleaved_reduction_fuses_vector_tail_to_one_horizontal_reduce() {
    let src = M"(lir ptr 8
sym @sum fn global noinline
sym @drive fn global
fn @sum
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i32 0
  jmp b1(v2, v4)
b1(v5: i64, v6: i32):
  v7 = icmp.ult v5, v1
  br v7, b2, b3
b2:
  v8 = ptradd v0, v5 * 4
  v9 = load.i32 v8 align 2
  v10 = add.i32 v6, v9
  v11 = add.i64 v5, v3
  jmp b1(v11, v10)
b3:
  ret v6
fn @drive
  sig (i64) -> i32
  slot s0 size 256 align 2
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 64
  v5 = iconst.i32 7
  jmp b1(v2)
b1(v6: i64):
  v7 = icmp.ult v6, v4
  br v7, b2, b3
b2:
  v8 = trunc.i32 v6
  v9 = mul.i32 v8, v5
  v10 = add.i32 v9, v5
  v11 = ptradd v1, v6 * 4
  store v10, v11 align 2
  v12 = add.i64 v6, v3
  jmp b1(v12)
b3:
  v13 = call.i32 @sum(v1, v0) : (ptr, i64) -> i32
  ret v13
)";
    let (b, a) = optimized_for(src, VECTOR, 16, VOPS_ALL);
    let t = text_of(&a, "sum");
    assert(t.contains("add.v4i32"), t.as_str());
    assert_eq(count(&t, "vop.reduce_add"), 1);
    let trips: [u64; 22] = [0, 1, 2, 3, 4, 5, 7, 8, 12, 15, 16, 17, 19, 20, 23, 24, 31, 32, 35, 36, 48, 63];
    for n in trips {
        let args: []u64 = [n];
        same_as(&b, &a, "drive", args);
    }
}

// `prove_nofull`: counted `Vector::push` loops after `with_capacity(n)` or `reserve(n)` delete the
// in-loop `len == cap` grow branch (unblocking vectorization); insufficient capacity keeps the check.
@test
fn nofull_vector_push_eliminates_grow_branch() {
    let src = M"(lir ptr 8
sym @Vector__u64__grow_for fn global
sym @push_with_cap fn global
fn @push_with_cap
  sig (ptr, ptr, i64) -> i64
  ref p0 24 noalias
  ref p1 8 noalias readonly
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = icmp.ne v2, v3
  br v5, b1, b6(v3)
b1:
  v6 = load.ptr v0 align 3 tbaa 8
  jmp b2(v3, v3, v2, v6)
b2(v7: i64, v8: i64, v9: i64, v10: ptr):
  v11 = icmp.eq v8, v9
  br v11, b4, b3(v9, v10)
b3(v12: i64, v13: ptr):
  v14 = ptradd v1, v7 * 8 inbounds
  v15 = load.i64 v14 align 3 tbaa 4
  v16 = ptradd v13, v8 * 8 inbounds
  store v15, v16 align 3 tbaa 4
  v17 = add.nuw.i64 v8, v4
  v18 = add.i64 v7, v4
  v19 = icmp.ult v18, v2
  br v19, b2(v18, v17, v12, v13), b5
b4: cold unlikely
  store v8, v0+8 align 3 tbaa 4
  call @Vector__u64__grow_for(v0, v4) : (ptr, i64) -> void
  v20 = load.i64 v0+16 align 3 tbaa 4
  v21 = load.ptr v0 align 3 tbaa 8
  jmp b3(v20, v21)
b5:
  store v17, v0+8 align 3 tbaa 4
  jmp b6(v17)
b6(v22: i64):
  ret v22

sym @push_after_reserve fn global
fn @push_after_reserve
  sig (ptr, ptr, i64) -> i64
  ref p0 24 noalias
  ref p1 8 noalias readonly
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = load.i64 v0+16 align 3 tbaa 4
  v6 = load.i64 v0+8 align 3 tbaa 4
  v7 = sub.i64 v5, v6
  v8 = icmp.ugt v2, v7
  br v8, b1, b2
b1: unlikely
  call @Vector__u64__grow_for(v0, v2) : (ptr, i64) -> void
  jmp b2
b2:
  v9 = icmp.ne v2, v3
  br v9, b3, b8(v3)
b3:
  v10 = load.i64 v0+8 align 3 tbaa 4
  v11 = load.i64 v0+16 align 3 tbaa 4
  v12 = load.ptr v0 align 3 tbaa 8
  jmp b4(v3, v10, v11, v12)
b4(v13: i64, v14: i64, v15: i64, v16: ptr):
  v17 = icmp.eq v14, v15
  br v17, b6, b5(v15, v16)
b5(v18: i64, v19: ptr):
  v20 = ptradd v1, v13 * 8 inbounds
  v21 = load.i64 v20 align 3 tbaa 4
  v22 = ptradd v19, v14 * 8 inbounds
  store v21, v22 align 3 tbaa 4
  v23 = add.nuw.i64 v14, v4
  v24 = add.i64 v13, v4
  v25 = icmp.ult v24, v2
  br v25, b4(v24, v23, v18, v19), b7
b6: cold unlikely
  store v14, v0+8 align 3 tbaa 4
  call @Vector__u64__grow_for(v0, v4) : (ptr, i64) -> void
  v26 = load.i64 v0+16 align 3 tbaa 4
  v27 = load.ptr v0 align 3 tbaa 8
  jmp b5(v26, v27)
b7:
  store v23, v0+8 align 3 tbaa 4
  jmp b8(v23)
b8(v28: i64):
  ret v28

sym @push_insufficient_cap fn global
fn @push_insufficient_cap
  sig (ptr, ptr, i64) -> i64
  ref p0 24 noalias
  ref p1 8 noalias readonly
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = icmp.ne v2, v3
  br v5, b1, b6(v3)
b1:
  v6 = load.i64 v0+8 align 3 tbaa 4
  v7 = load.i64 v0+16 align 3 tbaa 4
  v8 = load.ptr v0 align 3 tbaa 8
  jmp b2(v3, v6, v7, v8)
b2(v9: i64, v10: i64, v11: i64, v12: ptr):
  v13 = icmp.eq v10, v11
  br v13, b4, b3(v11, v12)
b3(v14: i64, v15: ptr):
  v16 = ptradd v1, v9 * 8 inbounds
  v17 = load.i64 v16 align 3 tbaa 4
  v18 = ptradd v15, v10 * 8 inbounds
  store v17, v18 align 3 tbaa 4
  v19 = add.nuw.i64 v10, v4
  v20 = add.i64 v9, v4
  v21 = icmp.ult v20, v2
  br v21, b2(v20, v19, v14, v15), b5
b4: cold unlikely
  store v10, v0+8 align 3 tbaa 4
  call @Vector__u64__grow_for(v0, v4) : (ptr, i64) -> void
  v22 = load.i64 v0+16 align 3 tbaa 4
  v23 = load.ptr v0 align 3 tbaa 8
  jmp b3(v22, v23)
b5:
  store v19, v0+8 align 3 tbaa 4
  jmp b6(v19)
b6(v24: i64):
  ret v24
)";
    let (_, after) = optimized_for(src, VECTOR, 16, VOPS_ALL);
    let tw = text_of(&after, "push_with_cap");
    assert(!tw.contains("grow_for"), tw.as_str());
    let tr = text_of(&after, "push_after_reserve");
    // Only the preheader `reserve` grow_for remains; the in-loop `grow_for` is gone.
    let first = tr.as_str().find("grow_for");
    assert(first >= 0, tr.as_str());
    let rest = tr.as_str().slice((first + 8) as usize, tr.len());
    assert(!rest.contains("grow_for"), tr.as_str());
    // Negative case: no preheader capacity proof -> in-loop `grow_for` must stay!
    let tn = text_of(&after, "push_insufficient_cap");
    assert(tn.contains("grow_for"), tn.as_str());
}

// Regression: an earlier loop transform in the same `LoopOpt::run` pass appends blocks to `b.blocks`
// beyond the initial `dpre`/`dpost` length; `prove_nofull` on a later 32-bit `Vector::push` loop must
// bound dominance queries to `dpre.len()` instead of indexing out of bounds.
@test
fn nofull_after_prior_loop_grows_blocks() {
    let src = M"(lir ptr 4
sym @Vector__u32__grow_for fn global
sym @two_loops_push fn global
fn @two_loops_push
  sig (ptr, ptr, i32) -> i32
  ref p0 12 noalias
  ref p1 4 noalias readonly
b0(v0: ptr, v1: ptr, v2: i32):
  v3 = iconst.i32 0
  v4 = iconst.i32 1
  v5 = iconst.i32 8
  jmp b1(v3, v3)
b1(v6: i32, v7: i32):
  v8 = add.i32 v7, v6
  v9 = add.i32 v6, v4
  v10 = icmp.ult v9, v5
  br v10, b1(v9, v8), b2
b2:
  v11 = load.i32 v0+8 align 2 tbaa 3
  v12 = load.i32 v0+4 align 2 tbaa 3
  v13 = sub.i32 v11, v12
  v14 = icmp.ugt v2, v13
  br v14, b3, b4
b3: unlikely
  call @Vector__u32__grow_for(v0, v2) : (ptr, i32) -> void
  jmp b4
b4:
  v15 = icmp.ne v2, v3
  br v15, b5, b10(v8)
b5:
  v16 = load.i32 v0+4 align 2 tbaa 3
  v17 = load.i32 v0+8 align 2 tbaa 3
  v18 = load.ptr v0 align 2 tbaa 8
  jmp b6(v3, v16, v17, v18)
b6(v19: i32, v20: i32, v21: i32, v22: ptr):
  v23 = icmp.eq v20, v21
  br v23, b8, b7(v21, v22)
b7(v24: i32, v25: ptr):
  v26 = ptradd v1, v19 * 4 inbounds
  v27 = load.i32 v26 align 2 tbaa 3
  v28 = ptradd v25, v20 * 4 inbounds
  store v27, v28 align 2 tbaa 3
  v29 = add.nuw.i32 v20, v4
  v30 = add.i32 v19, v4
  v31 = icmp.ult v30, v2
  br v31, b6(v30, v29, v24, v25), b9
b8: cold unlikely
  store v20, v0+4 align 2 tbaa 3
  call @Vector__u32__grow_for(v0, v4) : (ptr, i32) -> void
  v32 = load.i32 v0+8 align 2 tbaa 3
  v33 = load.ptr v0 align 2 tbaa 8
  jmp b7(v32, v33)
b9:
  store v29, v0+4 align 2 tbaa 3
  v34 = add.i32 v29, v8
  jmp b10(v34)
b10(v35: i32):
  ret v35
)";
    let (_, after) = optimized_for(src, VECTOR, 16, VOPS_ALL);
    let tr = text_of(&after, "two_loops_push");
    let first = tr.as_str().find("grow_for");
    assert(first >= 0, tr.as_str());
    let rest = tr.as_str().slice((first + 8) as usize, tr.len());
    assert(!rest.contains("grow_for"), tr.as_str());
}

// An `if/else` writing four pairwise-disjoint `f32` fields per iteration linearizes via multi-store
// coalescing into `select` + unconditional stores so the enclosing loop vectorizes to `v4f32`.
@test
fn linearize_four_disjoint_stores_vectorizes() {
    let src = M"(lir ptr 8
sym @norm_like fn global noinline
sym @drive fn global
fn @norm_like
  sig (ptr, ptr, i64) -> void
  ref p0 16 noalias
  ref p1 16 readonly
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = fconst.f32 0x0
  v6 = fconst.f32 0x3f800000
  jmp b1(v3)
b1(v7: i64):
  v8 = icmp.ult v7, v2
  br v8, b2, b6
b2:
  v9 = ptradd v1, v7 * 16
  v10 = load.f32 v9 align 2
  v11 = load.f32 v9+4 align 2
  v12 = load.f32 v9+8 align 2
  v13 = load.f32 v9+12 align 2
  v14 = fmul.f32 v10, v10
  v15 = fmul.f32 v11, v11
  v16 = fmul.f32 v12, v12
  v17 = fmul.f32 v13, v13
  v18 = fadd.f32 v14, v15
  v19 = fadd.f32 v16, v17
  v20 = fadd.f32 v18, v19
  v21 = fsqrt.f32 v20
  v22 = fcmp.ole v21, v5
  v23 = ptradd v0, v7 * 16
  br v22, b3, b4
b3:
  store v5, v23 align 2
  store v5, v23+4 align 2
  store v5, v23+8 align 2
  store v6, v23+12 align 2
  jmp b5
b4:
  v24 = fdiv.f32 v6, v21
  v25 = fmul.f32 v10, v24
  v26 = fadd.f32 v11, v24
  v27 = fsub.f32 v12, v24
  v28 = fmul.f32 v13, v24
  store v25, v23 align 2
  store v26, v23+4 align 2
  store v27, v23+8 align 2
  store v28, v23+12 align 2
  jmp b5
b5:
  v29 = add.i64 v7, v4
  jmp b1(v29)
b6:
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 512 align 4
  slot s1 size 512 align 4
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 3
  v6 = fconst.f32 0x0
  v7 = fconst.f32 0x40400000
  v8 = fconst.f32 0x40800000
  jmp b1(v3)
b1(v9: i64):
  v10 = icmp.ult v9, v0
  br v10, b2, b3
b2:
  v11 = ptradd v2, v9 * 16
  v12 = and.i64 v9, v5
  v13 = icmp.eq v12, v3
  v14 = select.f32 v13, v6, v7
  v15 = select.f32 v13, v6, v8
  store v14, v11 align 2
  store v15, v11+4 align 2
  store v6, v11+8 align 2
  store v6, v11+12 align 2
  v16 = add.i64 v9, v4
  jmp b1(v16)
b3:
  call @norm_like(v1, v2, v0) : (ptr, ptr, i64) -> void
  v17 = fconst.f32 0x0
  jmp b4(v3, v17)
b4(v18: i64, v19: f32):
  v20 = icmp.ult v18, v0
  br v20, b5, b6
b5:
  v21 = ptradd v1, v18 * 16
  v22 = load.f32 v21 align 2
  v23 = load.f32 v21+12 align 2
  v24 = fadd.f32 v22, v23
  v25 = fadd.f32 v19, v24
  v26 = add.i64 v18, v4
  jmp b4(v26, v25)
b6:
  v27 = fconst.f32 0x42c80000
  v28 = fmul.f32 v19, v27
  v29 = fptosi.i64 v28
  ret v29
)";
    let bu = lu::Budgets {
        peel: 0,
        partial: 0,
        version: 200,
        version_checks: u32::MAX,
        unswitch: 0,
        rotate: 0,
        vector: 4,
        interleave: 4,
        fin: 0,
    };
    let (before, after) = optimized_with(src, bu, 16, VOPS_ALL, 4, false);
    let t = text_of(&after, "norm_like");
    assert(t.contains("v4f32") && t.contains("vsel"), t.as_str());
    for n in [0u64, 1, 3, 4, 7, 16, 19] {
        let args: []u64 = [n];
        same_as(&before, &after, "drive", args);
    }
}
