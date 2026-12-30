// LIR optimizer tests for SROA, slot promotion, and aggregates.
import tests::codegen::lir_opt_test::helpers as *;
import lir::ir as *;
import lir::parse as lparse;
import lir::eval as leval;
import lir::opt as lopt;
import lir::run as lrun;
import lir::inline as il;
import lir::loops as lu;
import target::table as tgt;
import target::native as nat;

// `optimized` for a target that passes aggregates of up to `copy` bytes by value (`Package.arg_copy`; at
// most 16 in registers) and returns those of up to `ret` bytes in registers (`Package.ret_regs`).
fn optimized_copy(text: str, copy: u32, ret: u32) (Package, Package) {
    let mut err = String::new();
    let q = lparse::parse(text, &mut err);
    assert(q.is_some(), err.as_str());
    let before = q.unwrap();
    let mut after = lparse::parse(text, &mut err).unwrap();
    after.arg_copy = copy;
    after.ret_regs = ret;
    let none = Vector::<bool>::new();
    lrun::optimize(
        &mut after,
        &none,
        lopt::Config {
            inline: il::SPEED,
            loops: lu::Budgets {
                peel: 0,
                partial: 0,
                version: 0,
                version_checks: u32::MAX,
                unswitch: 0,
                rotate: 0,
                vector: 0,
                interleave: 0,
                fin: 0,
            },
        },
    );
    verified(&after);
    return (before, after);
}

// A load of a slot whose address does not escape reads the value of the one store that writes its bytes
// and dominates it, across a call; not when the address escapes, nor when another store writes them.
@test
fn a_load_after_the_only_store_of_a_private_slot_reads_the_stored_value() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @opaque fn global noinline
sym @leak fn global noinline
sym @kept fn global
sym @escaped fn global
sym @twice fn global
fn @opaque
  sig () -> void
b0:
  ret
fn @leak
  sig (ptr) -> void
b0(v0: ptr):
  v1 = iconst.i64 5
  store v1, v0 align 3
  ret
fn @kept
  sig (i64) -> i64
  slot s0 size 8 align 3
b0(v0: i64):
  v1 = slotaddr s0
  store v0, v1 align 3
  call @opaque() : () -> void
  v2 = load.i64 v1 align 3
  ret v2
fn @escaped
  sig (i64) -> i64
  slot s0 size 8 align 3
b0(v0: i64):
  v1 = slotaddr s0
  store v0, v1 align 3
  call @leak(v1) : (ptr) -> void
  v2 = load.i64 v1 align 3
  ret v2
fn @twice
  sig (i64, i8) -> i64
  slot s0 size 8 align 3
b0(v0: i64, v1: i8):
  v2 = slotaddr s0
  v3 = iconst.i64 4
  store v3, v2 align 3
  br v1, b1, b2
b1:
  store v0, v2 align 3
  jmp b2
b2:
  v4 = load.i64 v2 align 3
  ret v4
)",
    );
    assert(!text_of(&a, "kept").contains("load"), "the stored value replaces the load");
    assert(text_of(&a, "escaped").contains("load"), "a call that takes the address may write the slot");
    assert(!text_of(&a, "twice").contains("load"), "two stores reach the load: the merge block takes the value");
    let x: []u64 = [7];
    same_result(&b, &a, "kept", x, 7);
    same_result(&b, &a, "escaped", x, 5);
    let one: []u64 = [9, 1];
    same_result(&b, &a, "twice", one, 9);
    let zero: []u64 = [9, 0];
    same_result(&b, &a, "twice", zero, 4);
}

// A private slot becomes values (`lir::promote`): a loop's counter kept in a slot becomes a parameter of
// the loop header; a structure copied into a slot and read back field by field becomes the source's
// loads; a slot whose address a call takes stays in memory; a slot read on a path no store reaches
// reads the zero of its type there.
@test
fn private_slots_become_values() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @leaked data global
sym @leak fn global noinline
sym @count fn global
sym @copied fn global
sym @escaped fn global
sym @maybe fn global
fn @leak
  sig (ptr) -> void
b0(v0: ptr):
  v1 = symaddr @leaked
  store v0, v1 align 3
  ret
fn @count
  sig (i64) -> i64
  slot s0 size 8 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 0
  store v2, v1 align 3
  jmp b1
b1:
  v3 = load.i64 v1 align 3
  v4 = icmp.ult v3, v0
  br v4, b2, b3
b2:
  v5 = iconst.i64 1
  v6 = add.i64 v3, v5
  store v6, v1 align 3
  jmp b1
b3:
  v7 = load.i64 v1 align 3
  ret v7
fn @copied
  sig (ptr) -> i64
  slot s0 size 16 align 3
b0(v0: ptr):
  v1 = slotaddr s0
  v2 = iconst.i64 16
  memcpy v1, v0, v2
  v3 = load.i64 v1 align 3
  v4 = load.i64 v1+8 align 3
  v5 = add.i64 v3, v4
  ret v5
fn @escaped
  sig (i64) -> i64
  slot s0 size 8 align 3
b0(v0: i64):
  v1 = slotaddr s0
  store v0, v1 align 3
  call @leak(v1) : (ptr) -> void
  v2 = load.i64 v1 align 3
  ret v2
fn @maybe
  sig (i8, i64) -> i64
  slot s0 size 8 align 3
b0(v0: i8, v1: i64):
  v2 = slotaddr s0
  br v0, b1, b2
b1:
  store v1, v2 align 3
  jmp b2
b2:
  v3 = load.i64 v2 align 3
  ret v3
data @leaked size 8 align 3
)",
    );
    assert(!text_of(&a, "count").contains("load"), "the counter is a parameter of the loop header");
    assert(!text_of(&a, "count").contains("store"), "the counter has no store left");
    let c = text_of(&a, "copied");
    assert(!c.contains("memcpy") && !c.contains("v1+8"), "the copy becomes the source's loads");
    assert(text_of(&a, "escaped").contains("store"), "a call takes the address: the slot stays");
    assert(!text_of(&a, "maybe").contains("load"), "a path no store reaches reads zero");
    let x: []u64 = [5];
    same_result(&b, &a, "count", x, 5);
    let y: []u64 = [7];
    same_result(&b, &a, "escaped", y, 7);
    let one: []u64 = [1, 9];
    same_result(&b, &a, "maybe", one, 9);
}

// A copy between two slots of its size merges them (`lir::promote`): the source's last use is the copy
// and the destination's first, the copy in no cycle. Not when the source is read after the copy and the
// call writes its copy (`take` stores into its argument).
@test
fn a_copy_between_slots_merges_them() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @take fn global noinline
sym @merged fn global
sym @read_after fn global
fn @take
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (l0) -> i64
b0(v0: ptr):
  v1 = load.i64 v0 align 3
  v2 = load.i64 v0+8 align 3
  v3 = add.i64 v1, v2
  store v3, v0 align 3 volatile
  ret v3
fn @merged
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (i64) -> i64
  slot s0 size 16 align 3
  slot s1 size 16 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 16
  store v0, v1 align 3
  store v0, v1+8 align 3
  memcpy v2, v1, v3
  v4 = call.i64 @take(v2) : (l0) -> i64
  ret v4
fn @read_after
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (i64) -> i64
  slot s0 size 16 align 3
  slot s1 size 16 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 16
  store v0, v1 align 3
  store v0, v1+8 align 3
  memcpy v2, v1, v3
  v4 = call.i64 @take(v2) : (l0) -> i64
  v5 = call.i64 @take(v1) : (l0) -> i64
  v6 = add.i64 v4, v5
  ret v6
)",
    );
    let m = text_of(&a, "merged");
    assert(!m.contains("memcpy") && !m.contains("slot s1"), "the two slots are one");
    assert(text_of(&a, "read_after").contains("memcpy"), "the source is read after the copy");
    let x: []u64 = [3];
    same_result(&b, &a, "merged", x, 6);
    same_result(&b, &a, "read_after", x, 12);
}

// Accesses of one offset whose types have one size and convert share a field (`lir::promote`): a
// pointer read as the integer of its size, 4 bytes under a 4-byte data model, and an integer read as a
// float.
@test
fn fields_of_convertible_types_promote() {
    let (b, a) = optimized(
        M"(lir ptr 4
sym @narrow fn global
sym @bits fn global
fn @narrow
  sig (i32) -> i32
  slot s0 size 4 align 2
b0(v0: i32):
  v1 = slotaddr s0
  v2 = inttoptr.ptr v0
  store v2, v1 align 2
  v3 = load.i32 v1 align 2
  ret v3
fn @bits
  sig (i64) -> i64
  slot s0 size 8 align 3
b0(v0: i64):
  v1 = slotaddr s0
  store v0, v1 align 3
  v2 = load.f64 v1 align 3
  v3 = bitcast.i64 v2
  ret v3
)",
    );
    let n = text_of(&a, "narrow");
    assert(!n.contains("load") && !n.contains("store"), "the pointer field is a value");
    assert(!text_of(&a, "bits").contains("load"), "the integer field is read as a float");
    let x: []u64 = [77];
    same_result(&b, &a, "narrow", x, 77);
    same_result(&b, &a, "bits", x, 77);
}

// A call's aggregate result in a slot only loads read, on a target that returns it in registers (16 bytes):
// each load of part of an 8-byte chunk with an integer field reads that chunk's one load right after the call
// (`res_chunk`), which the code generators take from the result's register. Before a return, a run of result stores and constant fills (a fill
// of 3 bytes too), past a load of the body's own slot, joins into one store per chunk (`ret_chunks`). A
// chunk's load after a call that ends its block goes at the block's end, and a parameter chunk's load in
// an entry block of a jump alone at the entry's start: the bodies verify.
@test
fn call_results_load_whole_chunks_and_fills_join() {
    let (b, a) = optimized_copy(
        M"(lir ptr 8
sym @dig fn global noinline
sym @both fn global
sym @last fn global
sym @jumps fn global
fn @last
  layout l0 size 8 align 2 [0 i8, 4 i32, 4 i8]
  sig (i8) -> i32
  slot s0 size 8 align 2
b0(v0: i8):
  v1 = slotaddr s0
  call @dig(v0, v1) : (i8) -> l0
  jmp b1
b1:
  v2 = load.i32 v1+4 align 2
  v3 = load.i8 v1 align 0
  v4 = zext.i32 v3
  v5 = add.i32 v2, v4
  ret v5
fn @jumps
  layout l0 size 8 align 2 [0 i32, 4 i32]
  sig (l0) -> i32
b0(v0: ptr):
  jmp b1
b1:
  v1 = load.i32 v0 align 2
  v2 = load.i32 v0+4 align 2
  v3 = sub.i32 v1, v2
  ret v3
fn @dig
  layout l0 size 8 align 2 [0 i8, 4 i32, 4 i8]
  sig (i8) -> l0
b0(v0: i8, v1: ptr):
  v2 = iconst.i8 9
  v3 = iconst.i8 48
  v4 = iconst.i8 1
  v5 = iconst.i8 0
  v6 = iconst.i64 3
  v7 = sub.i8 v0, v3
  v8 = icmp.ule v7, v2
  br v8, b2, b1
b1:
  store v4, v1 align 0
  store v0, v1+4 align 0
  v9 = ptradd v1+5
  memset v9, v5, v6
  ret
b2:
  v10 = zext.i32 v7
  store v5, v1 align 0
  store v10, v1+4 align 2
  ret
fn @both
  layout l0 size 8 align 2 [0 i8, 4 i32, 4 i8]
  sig (i8, i8) -> l0
  slot s0 size 8 align 2
  slot s1 size 8 align 2
b0(v0: i8, v1: i8, v2: ptr):
  v3 = slotaddr s0
  v4 = slotaddr s1
  v5 = iconst.i8 1
  v6 = iconst.i8 0
  v7 = iconst.i64 3
  v8 = iconst.i32 10
  call @dig(v0, v3) : (i8) -> l0
  v9 = load.i8 v3 align 0
  v10 = icmp.eq v9, v6
  br v10, b2, b1
b1:
  store v5, v2 align 0
  v11 = load.i8 v3+4 align 0
  store v11, v2+4 align 0
  v12 = ptradd v2+5
  memset v12, v6, v7
  ret
b2:
  v13 = load.i32 v3+4 align 2
  call @dig(v1, v4) : (i8) -> l0
  v14 = load.i8 v4 align 0
  v15 = icmp.eq v14, v6
  br v15, b4, b3
b3:
  store v5, v2 align 0
  v16 = load.i8 v4+4 align 0
  store v16, v2+4 align 0
  v17 = ptradd v2+5
  memset v17, v6, v7
  ret
b4:
  v18 = load.i32 v4+4 align 2
  v19 = mul.i32 v13, v8
  v20 = add.i32 v19, v18
  store v6, v2 align 0
  store v20, v2+4 align 2
  ret
)",
        16,
        16,
    );
    let d = text_of(&a, "dig");
    assert(!d.contains("memset") && !d.contains("load"), d.as_str());
    let s = text_of(&a, "both");
    assert(
        !s.contains("memset") && !s.contains("load.i8") && !s.contains("load.i32") && s.contains("load.i64"),
        s.as_str(),
    );
    // One store per return.
    assert_eq(count_of(&s, "store "), 3);
    let l = text_of(&a, "last");
    assert(l.contains("load.i64") && !l.contains("load.i32"), l.as_str());
    let x: []u64 = [0x35];
    same_result(&b, &a, "last", x, 5);
    let y: []u64 = [0x7A];
    same_result(&b, &a, "last", y, 123);
}

// Small aggregates by value whose fields share an 8-byte chunk, which a target that passes and returns them
// in registers (16 bytes) takes in one integer register: each field of a parameter comes from one load of its
// chunk, the result's stores before a return join into one store per chunk (a float's bits among them), and a
// 4-byte fill of zero is a store. A target that passes and returns them through memory (wasm32) keeps the
// fields' loads and stores; one that returns them through memory alone, the result's stores.
@test
fn aggregate_fields_in_one_chunk_load_and_store_whole() {
    let src = M"(lir ptr 8
sym @padd fn global noinline
sym @opt fn global noinline
sym @fi fn global noinline
sym @use fn global
fn @padd
  layout l0 size 8 align 2 [0 i32, 4 i32]
  sig (l0, l0) -> l0
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.i32 v0 align 2
  v4 = load.i32 v1 align 2
  v5 = add.i32 v3, v4
  v6 = load.i32 v0+4 align 2
  v7 = load.i32 v1+4 align 2
  v8 = sub.i32 v6, v7
  store v5, v2 align 2
  store v8, v2+4 align 2
  ret
fn @opt
  layout l0 size 8 align 2 [0 i8, 4 i32]
  sig (i32) -> l0
b0(v0: i32, v1: ptr):
  v2 = iconst.i32 5
  v3 = iconst.i8 1
  v4 = iconst.i8 0
  v5 = iconst.i64 4
  v6 = icmp.ugt v0, v2
  br v6, b2, b1
b1:
  store v4, v1 align 0
  v7 = ptradd v1+4
  memset v7, v4, v5
  ret
b2:
  store v3, v1 align 0
  store v0, v1+4 align 2
  ret
fn @fi
  layout l0 size 8 align 2 [0 f32, 4 i32]
  sig (l0) -> l0
b0(v0: ptr, v1: ptr):
  v2 = load.f32 v0 align 2
  v3 = load.i32 v0+4 align 2
  v4 = fadd.f32 v2, v2
  v5 = add.i32 v3, v3
  store v4, v1 align 2
  store v5, v1+4 align 2
  ret
fn @use
  layout l0 size 8 align 2 [0 i32, 4 i32]
  layout l1 size 8 align 2 [0 i8, 4 i32]
  sig (i64) -> i64
  slot s0 size 8 align 2
  slot s1 size 8 align 2
  slot s2 size 8 align 2
  slot s3 size 8 align 2
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = slotaddr s3
  v5 = trunc.i32 v0
  v6 = iconst.i32 3
  v7 = add.i32 v5, v6
  store v5, v1 align 2
  store v7, v1+4 align 2
  store v7, v2 align 2
  store v5, v2+4 align 2
  call @padd(v1, v2, v3) : (l0, l0) -> l0
  call @opt(v5, v4) : (i32) -> l1
  v8 = load.i32 v3 align 2
  v9 = load.i32 v3+4 align 2
  v10 = load.i8 v4 align 0
  v11 = load.i32 v4+4 align 2
  v12 = iconst.i32 16
  v13 = mul.i32 v8, v12
  v14 = add.i32 v13, v9
  v15 = zext.i32 v10
  v16 = iconst.i32 1000
  v17 = mul.i32 v15, v16
  v18 = add.i32 v14, v17
  v19 = add.i32 v18, v11
  v20 = zext.i64 v19
  ret v20
)";
    let (b, a) = optimized_copy(src, 16, 16);
    let p = text_of(&a, "padd");
    assert(!p.contains("load.i32") && p.contains("load.i64") && p.contains("lshr.i64"), "each parameter is one load");
    assert(p.contains("or.i64") && p.find("store") == p.rfind("store"), "the result is one store");
    let o = text_of(&a, "opt");
    assert(
        !o.contains("memset") && !o.contains("+4") && o.contains("store ") && o.contains("shl.i64"),
        "each path stores the result whole",
    );
    let f = text_of(&a, "fi");
    assert(f.contains("bitcast.i32") && f.contains("bitcast.f32"), "the float's bits join the chunk");
    let x: []u64 = [9];
    same_result(&b, &a, "use", x, 21 * 16 + 3 + 1000 + 9);
    let y: []u64 = [2];
    same_result(&b, &a, "use", y, 7 * 16 + 3);
    let (_, w) = optimized_copy(src, 0, 0);
    let wp = text_of(&w, "padd");
    assert(!wp.contains("load.i64") && !wp.contains("lshr") && !wp.contains("or.i64"), wp.as_str());
    same_result(&b, &w, "use", x, 21 * 16 + 3 + 1000 + 9);
    // Passed in registers but returned through memory: the parameters' chunks, the result's two stores.
    let (_, m) = optimized_copy(src, 16, 0);
    let mp = text_of(&m, "padd");
    assert(mp.contains("lshr") && !mp.contains("or.i64") && mp.find("store") != mp.rfind("store"), mp.as_str());
    same_result(&b, &m, "use", x, 21 * 16 + 3 + 1000 + 9);
}

// A copy out of the memory a call writes its aggregate result into merges that memory with the copy's
// destination, which another call reads: the result goes straight to the second call.
@test
fn an_aggregate_result_copied_into_an_argument_merges() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @mk fn global noinline
sym @take fn global noinline
sym @fwd fn global
fn @mk
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (i64) -> l0
b0(v0: i64, v1: ptr):
  store v0, v1 align 3
  store v0, v1+8 align 3
  ret
fn @take
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (l0) -> i64
b0(v0: ptr):
  v1 = load.i64 v0 align 3
  v2 = load.i64 v0+8 align 3
  v3 = add.i64 v1, v2
  ret v3
fn @fwd
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (i64) -> i64
  slot s0 size 16 align 3
  slot s1 size 16 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 16
  call @mk(v0, v1) : (i64) -> l0
  memcpy v2, v1, v3
  v4 = call.i64 @take(v2) : (l0) -> i64
  ret v4
)",
    );
    let f = text_of(&a, "fwd");
    assert(!f.contains("memcpy") && !f.contains("slot s1"), "one slot holds the result and the argument");
    let x: []u64 = [4];
    same_result(&b, &a, "fwd", x, 8);
}

// A copy of a call's aggregate result into an exclusive parameter's referent at an address made after the
// call keeps the call's slot: the call cannot take an address that does not exist yet, so the body still
// verifies (each use after its definition) and gives the same result.
@test
fn a_result_copied_to_an_address_made_after_the_call_keeps_its_slot() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @mk fn global noinline
sym @put fn global noinline
sym @drive fn global
fn @mk
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (i64) -> l0
b0(v0: i64, v1: ptr):
  store v0, v1 align 3
  store v0, v1+8 align 3
  ret
fn @put
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (ptr, i64) -> void
  ref p0 24 noalias
  slot s0 size 16 align 3
b0(v0: ptr, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 16
  call @mk(v1, v2) : (i64) -> l0
  v4 = ptradd v0+8
  memcpy v4, v2, v3
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 24 align 3
b0(v0: i64):
  v1 = slotaddr s0
  call @put(v1, v0) : (ptr, i64) -> void
  v2 = load.i64 v1+16 align 3
  ret v2
)",
    );
    let x: []u64 = [7];
    same_result(&b, &a, "drive", x, 7);
}

// A body whose result pointer only a whole copy from one slot right before its return reads builds the
// result in place (`@build`: no copy and no slot, the loop's stores through the result pointer); not when
// it may unwind (`@may_panic`), nor when the result pointer has another use (`@peek`). Each slot is written
// in a loop, which the walk does not forward into the copy.
@test
fn a_result_built_in_a_slot_is_built_in_place() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @build fn global noinline
sym @may_panic fn global noinline
sym @peek fn global noinline
sym @drive fn global
fn @build
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (i64) -> l0
  slot s0 size 16 align 3
b0(v0: i64, v1: ptr):
  v2 = slotaddr s0
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 2
  v6 = iconst.i64 16
  jmp b1(v3)
b1(v7: i64):
  v8 = icmp.ult v7, v5
  br v8, b2, b3
b2:
  v9 = ptradd v2, v7 * 8
  v10 = add.i64 v0, v7
  store v10, v9 align 3
  v11 = add.i64 v7, v4
  jmp b1(v11)
b3:
  memcpy v1, v2, v6
  ret
fn @may_panic
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (i64) -> l0
  slot s0 size 16 align 3
b0(v0: i64, v1: ptr):
  v2 = slotaddr s0
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 2
  v6 = iconst.i64 16
  jmp b1(v3)
b1(v7: i64):
  v8 = icmp.ult v7, v5
  br v8, b2, b3
b2:
  v9 = ptradd v2, v7 * 8
  v10 = add.i64 v0, v7
  store v10, v9 align 3
  v11 = add.i64 v7, v4
  v12 = icmp.eq v10, v6
  br v12, b4, b1(v11)
b3:
  memcpy v1, v2, v6
  ret
b4:
  panic "sixteen"
fn @peek
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (i64) -> l0
  slot s0 size 16 align 3
b0(v0: i64, v1: ptr):
  v2 = slotaddr s0
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 2
  v6 = iconst.i64 16
  v7 = load.i64 v1+8 align 3
  jmp b1(v3)
b1(v8: i64):
  v9 = icmp.ult v8, v5
  br v9, b2, b3
b2:
  v10 = ptradd v2, v8 * 8
  v11 = add.i64 v7, v8
  store v11, v10 align 3
  v12 = add.i64 v8, v4
  jmp b1(v12)
b3:
  memcpy v1, v2, v6
  ret
fn @drive
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (i64) -> i64
  slot s0 size 16 align 3
b0(v0: i64):
  v1 = slotaddr s0
  call @build(v0, v1) : (i64) -> l0
  v2 = load.i64 v1 align 3
  v3 = load.i64 v1+8 align 3
  call @may_panic(v0, v1) : (i64) -> l0
  v4 = load.i64 v1+8 align 3
  call @peek(v0, v1) : (i64) -> l0
  v5 = load.i64 v1+8 align 3
  v6 = add.i64 v2, v3
  v7 = add.i64 v6, v4
  v8 = add.i64 v7, v5
  ret v8
)",
    );
    let bt = text_of(&a, "build");
    assert(!bt.contains("memcpy") && !bt.contains("slotaddr"), bt.as_str());
    let mp = text_of(&a, "may_panic");
    assert(mp.contains("memcpy"), mp.as_str());
    let pk = text_of(&a, "peek");
    assert(pk.contains("memcpy"), pk.as_str());
    // build: 5, 6; may_panic: 5, 6; peek: the result's second word (6) plus 0, plus 1.
    let args: []u64 = [5];
    same_result(&b, &a, "drive", args, 5 + 6 + 6 + 7);
}

// A slot's address at a constant index is a field's (`lir::promote`): the loop carries the field as a
// value, and the slot goes.
@test
fn a_slot_at_a_constant_index_becomes_a_value() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (i32) -> i32
  slot s0 size 16 align 2
b0(v0: i32):
  v1 = slotaddr s0
  v2 = iconst.i64 3
  v3 = ptradd v1, v2 * 4
  v4 = iconst.i32 0
  v5 = iconst.i32 1
  store v4, v3 align 2
  jmp b1(v4)
b1(v6: i32):
  v7 = load.i32 v3 align 2
  v8 = add.i32 v7, v0
  store v8, v3 align 2
  v9 = add.i32 v6, v5
  v10 = icmp.slt v9, v0
  br v10, b1(v9), b2
b2:
  v11 = load.i32 v3 align 2
  ret v11
)",
    );
    let t = text_of(&a, "f");
    assert(!t.contains("slot") && !t.contains("load"), t.as_str());
    let x: []u64 = [5];
    same_result(&b, &a, "f", x, 25);
}

// A slot only constants of disjoint bytes are stored into, which only loads read, is read-only data of its
// own; not one two stores overlap in (`twice`), nor one whose address a call takes (`out`).
@test
fn constant_slots_become_read_only_data() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @keep fn global noinline
sym @lut fn global
sym @twice fn global
sym @out fn global
fn @keep
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.i32 v0 align 2
  ret v1
fn @lut
  sig (i64) -> i32
  slot s0 size 16 align 2
b0(v0: i64):
  v1 = iconst.i64 4294967299
  v2 = iconst.i64 25769803778
  v3 = slotaddr s0
  v4 = iconst.i64 3
  v5 = and.i64 v0, v4
  store v1, v3 align 2
  store v2, v3+8 align 2
  v6 = ptradd v3, v5 * 4
  v7 = load.i32 v6 align 2
  ret v7
fn @twice
  sig (i64) -> i32
  slot s0 size 8 align 2
b0(v0: i64):
  v1 = iconst.i64 4294967299
  v2 = iconst.i32 7
  v3 = slotaddr s0
  v4 = iconst.i64 1
  v5 = and.i64 v0, v4
  store v1, v3 align 2
  store v2, v3+4 align 2
  v6 = ptradd v3, v5 * 4
  v7 = load.i32 v6 align 2
  ret v7
fn @out
  sig () -> i32
  slot s0 size 4 align 2
b0:
  v0 = iconst.i32 5
  v1 = slotaddr s0
  store v0, v1 align 2
  v2 = call.i32 @keep(v1) : (ptr) -> i32
  ret v2
)",
    );
    let t = text_of(&a, "lut");
    assert(t.contains("symaddr") && !t.contains("store") && !t.contains("slotaddr"), t.as_str());
    let want: [u64; 4] = [3, 1, 2, 6];
    for i in 0..4 {
        let x: []u64 = [i as u64 + 4];
        same_result(&b, &a, "lut", x, want[i]);
    }
    let w = text_of(&a, "twice");
    assert(w.contains("slotaddr") || !w.contains("symaddr"), w.as_str());
    let one: []u64 = [1];
    same_result(&b, &a, "twice", one, 7);
    let o = text_of(&a, "out");
    assert(!o.contains("symaddr @out"), o.as_str());
    let none: []u64 = [];
    same_result(&b, &a, "out", none, 5);
}

// A by-value aggregate parameter a loop writes (a tail recursion's) becomes a slot the entry copies it
// into, then values the loop carries: no load or store stays in the loop. One passed to a call stays.
@test
fn a_written_aggregate_parameter_becomes_values() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @fib fn global
sym @keep fn global noinline
sym @kept fn global
fn @fib
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (i32, l0) -> i64
b0(v0: i32, v1: ptr):
  v2 = iconst.i32 0
  v3 = iconst.i32 1
  v4 = icmp.eq v0, v2
  br v4, b2, b1(v0)
b1(v5: i32):
  v6 = sub.i32 v5, v3
  v7 = load.i64 v1 align 3
  v8 = load.i64 v1+8 align 3
  v9 = add.i64 v7, v8
  store v8, v1 align 3
  store v9, v1+8 align 3
  v10 = icmp.eq v6, v2
  br v10, b2, b1(v6)
b2:
  v11 = load.i64 v1 align 3
  ret v11
fn @keep
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i64 v0 align 3
  ret v1
fn @kept
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (l0) -> i64
b0(v0: ptr):
  v1 = iconst.i64 7
  store v1, v0 align 3
  v2 = call.i64 @keep(v0) : (ptr) -> i64
  ret v2
)",
    );
    let t = text_of(&a, "fib");
    assert(count_of(&t, "load.") == 2 && !t.contains("store") && !t.contains("slot"), t.as_str());
    assert(text_of(&a, "kept").contains("store"), text_of(&a, "kept").as_str());
}

// A wide integer load over fields combines their bits (an integer and a float's), and the pieces of one
// value joined in place are that value; the walk forwards a wide store's bytes to narrower loads. A wide
// store over two fields keeps its slot, as does a field across a wide load's edge.
@test
fn wide_slot_accesses_promote() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @parts fn global
sym @mixed fn global
sym @across fn global
sym @inside fn global
sym @round fn global
fn @parts
  sig (i64) -> i32
  slot s0 size 8 align 3
b0(v0: i64):
  v1 = slotaddr s0
  store v0, v1 align 3
  v2 = load.i8 v1+1 align 0
  v3 = load.i32 v1+4 align 2
  v4 = zext.i32 v2
  v5 = add.i32 v3, v4
  ret v5
fn @mixed
  sig (f32, i32) -> i64
  slot s0 size 8 align 3
b0(v0: f32, v1: i32):
  v2 = slotaddr s0
  store v0, v2 align 2
  store v1, v2+4 align 2
  v3 = load.i64 v2 align 3
  ret v3
fn @across
  sig (i32, i64) -> i64
  slot s0 size 16 align 3
b0(v0: i32, v1: i64):
  v2 = slotaddr s0
  store v1, v2+4 align 0
  store v0, v2 align 2
  v3 = load.i64 v2 align 3
  ret v3
fn @inside
  sig (i32, i32) -> i64
  slot s0 size 16 align 3
b0(v0: i32, v1: i32):
  v2 = slotaddr s0
  store v0, v2 align 2
  store v1, v2+4 align 2
  v3 = load.i64 v2+2 align 0
  ret v3
fn @round
  sig (i64) -> i64
  slot s0 size 8 align 3
b0(v0: i64):
  v1 = slotaddr s0
  store v0, v1 align 3
  v2 = load.i8 v1+1 align 0
  v3 = load.i64 v1 align 3
  v4 = zext.i64 v2
  v5 = add.i64 v3, v4
  ret v5
)",
    );
    let p = text_of(&a, "parts");
    assert(!p.contains("slot") && !p.contains("load") && !p.contains("store"), p.as_str());
    let m = text_of(&a, "mixed");
    assert(!m.contains("slot") && m.contains("bitcast"), m.as_str());
    let c = text_of(&a, "across");
    assert(!c.contains("slot"), c.as_str());
    let r = text_of(&a, "round");
    assert(!r.contains("slot") && !r.contains("or.") && !r.contains("shl"), r.as_str());
    let d = text_of(&a, "inside");
    assert(!d.contains("slot"), d.as_str());
    let x: []u64 = [0x1122334455667788];
    same_result(&b, &a, "parts", x, 0x11223344 + 0x77);
    same_result(&b, &a, "round", x, 0x1122334455667788 + 0x77);
    let y: []u64 = [0x3F800000, 7];
    same_result(&b, &a, "mixed", y, 0x000000073F800000);
    let z: []u64 = [5, 0x0102030405060708];
    same_result(&b, &a, "across", z, 0x0506070800000005);
    let w: []u64 = [0x11223344, 0x55667788];
    same_result(&b, &a, "inside", w, run_of(&b, "inside", w));
}

// A by-value aggregate argument that a copy into a slot wrote, with no write since, passes the copy's
// source in its place when the target copies such an argument itself (`Package.arg_copy`): `pick`'s copy
// goes. `wrote`'s source changes between the copy and the call: its call takes the slot, which holds the
// bytes from before the write (the copy is the loads of its two words, stored into the slot before the
// call). `big`'s aggregate is larger than the target copies, and with no `arg_copy` `pick`'s copy stays.
// The results are the same.
@test
fn copies_into_aggregate_arguments_pass_their_source() {
    let src = M"(lir ptr 8
sym @take fn global noinline
sym @take3 fn global noinline
sym @pick fn global noinline
sym @wrote fn global noinline
sym @big fn global noinline
sym @drive fn global
fn @take
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (l0) -> i64
b0(v0: ptr):
  v1 = load.i64 v0 align 3
  v2 = load.i64 v0+8 align 3
  v3 = sub.i64 v1, v2
  ret v3
fn @take3
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i64]
  sig (l0) -> i64
b0(v0: ptr):
  v1 = load.i64 v0 align 3
  v2 = load.i64 v0+16 align 3
  v3 = sub.i64 v1, v2
  ret v3
fn @pick
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (ptr, i64) -> i64
  slot s0 size 16 align 3
b0(v0: ptr, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 16
  v4 = ptradd v0, v1 * 16
  memcpy.overlap v2, v4, v3
  v5 = call.i64 @take(v2) : (l0) -> i64
  ret v5
fn @wrote
  layout l0 size 16 align 3 [0 i64, 8 i64]
  sig (ptr, i64) -> i64
  slot s0 size 16 align 3
b0(v0: ptr, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 16
  v4 = ptradd v0, v1 * 16
  memcpy.overlap v2, v4, v3
  store v1, v4 align 3
  v5 = call.i64 @take(v2) : (l0) -> i64
  ret v5
fn @big
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i64]
  sig (ptr, i64) -> i64
  slot s0 size 24 align 3
b0(v0: ptr, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 24
  v4 = ptradd v0, v1 * 24
  memcpy.overlap v2, v4, v3
  v5 = call.i64 @take3(v2) : (l0) -> i64
  ret v5
fn @drive
  sig (i64) -> i64
  slot s0 size 48 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 100
  v3 = iconst.i64 7
  v4 = iconst.i64 1
  store v2, v1 align 3
  store v3, v1+8 align 3
  store v0, v1+16 align 3
  store v4, v1+24 align 3
  store v3, v1+32 align 3
  store v2, v1+40 align 3
  v5 = call.i64 @pick(v1, v4) : (ptr, i64) -> i64
  v6 = call.i64 @wrote(v1, v4) : (ptr, i64) -> i64
  v7 = call.i64 @big(v1, v4) : (ptr, i64) -> i64
  v8 = iconst.i64 1000
  v9 = mul.i64 v6, v8
  v10 = add.i64 v5, v9
  v11 = mul.i64 v7, v8
  v12 = mul.i64 v11, v8
  v13 = add.i64 v10, v12
  ret v13
)";
    let (b, a) = optimized_copying(src, 16);
    let pick = text_of(&a, "pick");
    assert(pick.as_str().find("memcpy") < 0 && pick.as_str().find("slotaddr") < 0, pick.as_str());
    let wrote = text_of(&a, "wrote");
    assert(
        wrote.as_str().find("slotaddr") >= 0 && wrote.as_str().find("load.i64") < wrote.as_str().find("store v1"),
        "a write to the source keeps the copy",
    );
    assert(text_of(&a, "big").as_str().find("slotaddr") >= 0, "a larger aggregate keeps its copy");
    // pick: 5 - 1; wrote: 5 - 1, the copy's bytes from before the store, which then writes 1 over the 5;
    // big: 1 - 100.
    let args: [u64; 1] = [5];
    same_result(&b, &a, "drive", args[0..1], (4 + 4 * 1000 - 99 * 1000000i64) as u64);
    let (_, n) = optimized_copying(src, 0);
    assert(text_of(&n, "pick").as_str().find("memcpy") >= 0, "with no arg_copy the copy stays");
}

// A by-value aggregate argument larger than the target copies passes the source of the copy into it when
// the callee neither writes nor keeps its parameter nor compares its address, and nothing writes the source
// during the call: a read-only reference's referent (`ronly`) or an exclusive one no other argument
// reaches (`excl`). The copy stays when the callee compares its parameter's address (`cmpd`), writes its
// parameter (`wrt`), or the source is a shared reference's (`shr`). The results are the same.
@test
fn copies_into_large_aggregate_arguments_pass_a_kept_source() {
    let src = M"(lir ptr 8
sym @take fn global noinline
sym @same fn global noinline
sym @bump fn global noinline
sym @ronly fn global noinline
sym @excl fn global noinline
sym @cmpd fn global noinline
sym @wrt fn global noinline
sym @shr fn global noinline
sym @drive fn global
fn @take
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i64]
  sig (l0) -> i64
b0(v0: ptr):
  v1 = load.i64 v0 align 3
  v2 = load.i64 v0+16 align 3
  v3 = sub.i64 v1, v2
  ret v3
fn @same
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i64]
  sig (l0, ptr) -> i64
b0(v0: ptr, v1: ptr):
  v2 = icmp.eq v0, v1
  v3 = zext.i64 v2
  ret v3
fn @bump
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i64]
  sig (l0) -> i64
b0(v0: ptr):
  v1 = load.i64 v0 align 3
  v2 = iconst.i64 1
  v3 = add.i64 v1, v2
  store v3, v0 align 3 volatile
  v4 = load.i64 v0+16 align 3
  v5 = sub.i64 v3, v4
  ret v5
fn @ronly
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i64]
  sig (ptr) -> i64
  ref p0 24 readonly
  slot s0 size 24 align 3
b0(v0: ptr):
  v1 = slotaddr s0
  v2 = iconst.i64 24
  memcpy.overlap v1, v0, v2
  v3 = call.i64 @take(v1) : (l0) -> i64
  ret v3
fn @excl
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i64]
  sig (ptr) -> i64
  ref p0 24 noalias
  slot s0 size 24 align 3
b0(v0: ptr):
  v1 = slotaddr s0
  v2 = iconst.i64 24
  memcpy.overlap v1, v0, v2
  v3 = call.i64 @take(v1) : (l0) -> i64
  ret v3
fn @cmpd
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i64]
  sig (ptr) -> i64
  ref p0 24 readonly
  slot s0 size 24 align 3
b0(v0: ptr):
  v1 = slotaddr s0
  v2 = iconst.i64 24
  memcpy.overlap v1, v0, v2
  v3 = call.i64 @same(v1, v0) : (l0, ptr) -> i64
  ret v3
fn @wrt
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i64]
  sig (ptr) -> i64
  ref p0 24 readonly
  slot s0 size 24 align 3
b0(v0: ptr):
  v1 = slotaddr s0
  v2 = iconst.i64 24
  memcpy.overlap v1, v0, v2
  v3 = call.i64 @bump(v1) : (l0) -> i64
  ret v3
fn @shr
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i64]
  sig (ptr) -> i64
  slot s0 size 24 align 3
b0(v0: ptr):
  v1 = slotaddr s0
  v2 = iconst.i64 24
  memcpy.overlap v1, v0, v2
  v3 = call.i64 @take(v1) : (l0) -> i64
  ret v3
fn @drive
  sig (i64) -> i64
  slot s0 size 24 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 2
  store v0, v1 align 3
  store v0, v1+8 align 3
  store v2, v1+16 align 3
  v3 = call.i64 @ronly(v1) : (ptr) -> i64
  v4 = call.i64 @excl(v1) : (ptr) -> i64
  v5 = call.i64 @cmpd(v1) : (ptr) -> i64
  v6 = call.i64 @wrt(v1) : (ptr) -> i64
  v7 = call.i64 @shr(v1) : (ptr) -> i64
  v8 = load.i64 v1 align 3
  v9 = add.i64 v3, v4
  v10 = add.i64 v9, v5
  v11 = add.i64 v10, v6
  v12 = add.i64 v11, v7
  v13 = add.i64 v12, v8
  ret v13
)";
    let (b, a) = optimized_copying(src, 16);
    for name in ["ronly", "excl"] {
        let t = text_of(&a, name);
        assert(t.as_str().find("memcpy") < 0 && t.as_str().find("slotaddr") < 0, t.as_str());
    }
    for name in ["cmpd", "wrt", "shr"] {
        let t = text_of(&a, name);
        assert(t.as_str().find("slotaddr") >= 0, t.as_str());
    }
    // ronly, excl, shr: 9 - 2 each; cmpd: 0 (a copy); wrt: 10 - 2 (its copy written); the source's 9.
    let args: [u64; 1] = [9];
    same_result(&b, &a, "drive", args[0..1], 7 + 7 + 0 + 8 + 7 + 9);
}

// A call's aggregate result that a copy moves from its slot into an exclusive reference's referent, right
// after the call, through another slot too (`hop`), goes there at once: the call writes that referent and
// the copies go (`into`, `hop`). They stay when the referent is a shared reference's (`shr`), when another
// argument reaches it (`lent`), when the callee keeps its result's address (`kept`), and when it may panic
// (`risky`): a panic may unwind to code that reads the referent the callee left half written.
@test
fn a_call_result_copied_into_an_exclusive_referent_goes_there_at_once() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @mk fn global noinline
sym @mk2 fn global noinline
sym @mkk fn global noinline
sym @into fn global noinline
sym @hop fn global noinline
sym @shr fn global noinline
sym @lent fn global noinline
sym @kept fn global noinline
sym @mkp fn global noinline
sym @risky fn global noinline
sym @drive fn global
sym @at data global
data @at size 8 align 3
fn @mk
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i64]
  sig (i64) -> l0
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 1
  v3 = add.i64 v0, v2
  store v0, v1 align 3
  store v3, v1+8 align 3
  store v0, v1+16 align 3
  ret
fn @mk2
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i64]
  sig (i64, ptr) -> l0
b0(v0: i64, v1: ptr, v2: ptr):
  v3 = load.i64 v1 align 3
  v4 = add.i64 v0, v3
  store v4, v2 align 3
  store v4, v2+8 align 3
  store v4, v2+16 align 3
  ret
fn @mkk
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i64]
  sig (i64) -> l0
b0(v0: i64, v1: ptr):
  v2 = symaddr @at
  store v1, v2 align 3
  store v0, v1 align 3
  store v0, v1+8 align 3
  store v0, v1+16 align 3
  ret
fn @into
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i64]
  sig (ptr, i64) -> void
  ref p0 24 noalias
  slot s0 size 24 align 3
b0(v0: ptr, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 24
  call @mk(v1, v2) : (i64) -> l0
  memcpy.overlap v0, v2, v3
  ret
fn @hop
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i64]
  sig (ptr, i64) -> void
  ref p0 24 noalias
  slot s0 size 24 align 3
  slot s1 size 24 align 3
b0(v0: ptr, v1: i64):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = iconst.i64 24
  call @mk(v1, v2) : (i64) -> l0
  memcpy v3, v2, v4
  memcpy.overlap v0, v3, v4
  ret
fn @shr
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i64]
  sig (ptr, i64) -> void
  slot s0 size 24 align 3
b0(v0: ptr, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 24
  call @mk(v1, v2) : (i64) -> l0
  memcpy.overlap v0, v2, v3
  ret
fn @lent
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i64]
  sig (ptr, i64) -> void
  ref p0 24 noalias
  slot s0 size 24 align 3
b0(v0: ptr, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 24
  call @mk2(v1, v0, v2) : (i64, ptr) -> l0
  memcpy.overlap v0, v2, v3
  ret
fn @kept
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i64]
  sig (ptr, i64) -> void
  ref p0 24 noalias
  slot s0 size 24 align 3
b0(v0: ptr, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 24
  call @mkk(v1, v2) : (i64) -> l0
  memcpy.overlap v0, v2, v3
  ret
fn @mkp
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i64]
  sig (i64) -> l0
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 0
  v3 = icmp.eq v0, v2
  br v3, b1, b2
b1: cold
  panic "attempt to divide by zero"
b2:
  store v0, v1 align 3
  store v0, v1+8 align 3
  store v0, v1+16 align 3
  ret
fn @risky
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i64]
  sig (ptr, i64) -> void
  ref p0 24 noalias
  slot s0 size 24 align 3
b0(v0: ptr, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 24
  call @mkp(v1, v2) : (i64) -> l0
  memcpy.overlap v0, v2, v3
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 24 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 3
  store v2, v1 align 3
  call @risky(v1, v0) : (ptr, i64) -> void
  call @into(v1, v0) : (ptr, i64) -> void
  v3 = load.i64 v1+8 align 3
  call @hop(v1, v3) : (ptr, i64) -> void
  v4 = load.i64 v1+8 align 3
  call @shr(v1, v4) : (ptr, i64) -> void
  call @lent(v1, v0) : (ptr, i64) -> void
  v5 = load.i64 v1+16 align 3
  call @kept(v1, v5) : (ptr, i64) -> void
  v6 = load.i64 v1 align 3
  v7 = load.i64 v1+8 align 3
  v8 = add.i64 v6, v7
  ret v8
)",
    );
    for name in ["into", "hop"] {
        let t = text_of(&a, name);
        assert(t.as_str().find("memcpy") < 0 && t.as_str().find("slotaddr") < 0, t.as_str());
    }
    for name in ["shr", "lent", "kept", "risky"] {
        let t = text_of(&a, name);
        assert(t.as_str().find("memcpy") >= 0, t.as_str());
    }
    // into(5): 5, 6, 5; hop(6): 6, 7, 6; shr(7): 7, 8, 7; lent(5): 12 each; kept(12): 12 each.
    let args: [u64; 1] = [5];
    same_result(&b, &a, "drive", args[0..1], 24);
}

// A slot of two fields promotes however many accesses repeat them: the limit counts distinct accesses (an
// offset, a type and a kind), whose sort is quadratic. 200 stores and 200 loads of two words.
@test
fn a_slot_accessed_often_promotes() {
    let mut t = String::from_str(
        "lir ptr 8\nsym @often fn global\nfn @often\n  sig (i32) -> i32\n  slot s0 size 8 align 2\nb0(v0: i32):\n  v1 = slotaddr s0\n  store v0, v1 align 2\n  store v0, v1+4 align 2\n",
    );
    let mut v: u32 = 2;
    for _ in 0..100 {
        t.format_into("  v{} = load.i32 v1 align 2\n  v{} = load.i32 v1+4 align 2\n", v, v + 1);
        t.format_into("  v{} = add.i32 v{}, v{}\n  v{} = xor.i32 v{}, v{}\n", v + 2, v, v + 1, v + 3, v, v + 1);
        t.format_into("  store v{}, v1 align 2\n  store v{}, v1+4 align 2\n", v + 2, v + 3);
        v += 4;
    }
    t.format_into("  v{} = load.i32 v1 align 2\n  ret v{}\n", v, v);
    let (b, a) = optimized(&t);
    let o = text_of(&a, "often");
    assert(!o.contains("slot"), o.as_str());
    let x: [u64; 1] = [3];
    let mut e = leval::Eval::new(&b);
    let r = e.run(b.find_symbol("often"), x[0..1]);
    same_result(&b, &a, "often", x[0..1], r.value);
}

// A slot only copies touch (copied twice: no merge), between one written as 8-byte words and two read
// as 4-byte words: the fields each copy shares span the other side's narrower ones, so every slot ends
// with the 4-byte fields and promotes.
@test
fn a_copy_between_word_sizes_promotes() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @chain fn global
fn @chain
  sig (i64) -> i64
  slot s0 size 16 align 3
  slot s1 size 16 align 3
  slot s2 size 16 align 3
  slot s3 size 16 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = slotaddr s3
  v5 = iconst.i64 16
  v6 = mul.i64 v0, v0
  v7 = add.i64 v0, v6
  store v6, v1 align 3
  store v7, v1+8 align 3
  memcpy v2, v1, v5
  memcpy v3, v2, v5
  memcpy v4, v2, v5
  v8 = load.i32 v3 align 2
  v9 = load.i32 v3+4 align 2
  v10 = load.i32 v4+8 align 2
  v11 = load.i32 v4+12 align 2
  v12 = add.i32 v8, v9
  v13 = xor.i32 v10, v11
  v14 = sub.i32 v12, v13
  v15 = zext.i64 v14
  ret v15
)",
    );
    let c = text_of(&a, "chain");
    assert(!c.contains("slot"), c.as_str());
    let x: [u64; 1] = [0x123456789];
    let mut e = leval::Eval::new(&b);
    let r = e.run(b.find_symbol("chain"), x[0..1]);
    same_result(&b, &a, "chain", x[0..1], r.value);
}

// A slot of constant stores that a direct call takes as an aggregate its callee only loads from goes to
// read-only data, the address in it a relocation, the stores and the values only they read gone: `@site`'s
// two string-like pairs (one stored whole as `or` of the address's zero extension and the length above
// it, one field by field) become data. `@poke` writes its parameter, so `@other`'s pair stays a slot.
// Both give the results they gave.
@test
fn constant_aggregate_arguments_a_callee_only_reads_go_to_data() {
    let text = M"(lir ptr 4
sym @msg data global
sym @take fn global noinline
sym @poke fn global noinline
sym @site fn global
sym @other fn global
data @msg size 4 align 0 ro bytes 68692100
fn @take
  layout l0 size 8 align 2 [0 ptr, 4 i32]
  sig (l0, l0) -> i32
b0(v0: ptr, v1: ptr):
  v2 = load.i32 v0+4 align 2
  v3 = load.ptr v1 align 2
  v4 = load.i8 v3+1 align 0
  v5 = zext.i32 v4
  v6 = add.i32 v2, v5
  v7 = load.i32 v1+4 align 2
  v8 = add.i32 v6, v7
  ret v8
fn @poke
  layout l0 size 8 align 2 [0 ptr, 4 i32]
  sig (l0) -> i32
b0(v0: ptr):
  v1 = iconst.i32 9
  store v1, v0+4 align 2 volatile
  v2 = load.i32 v0+4 align 2
  ret v2
fn @site
  layout l0 size 8 align 2 [0 ptr, 4 i32]
  sig () -> i32
  slot s0 size 8 align 2
  slot s1 size 8 align 2
b0:
  v0 = slotaddr s0
  v1 = symaddr @msg
  v2 = ptrtoint.i32 v1
  v3 = zext.i64 v2
  v4 = iconst.i64 12884901888
  v5 = or.i64 v3, v4
  store v5, v0 align 2
  v6 = slotaddr s1
  store v1, v6 align 2
  v7 = iconst.i32 5
  store v7, v6+4 align 2
  v8 = call.i32 @take(v0, v6) : (l0, l0) -> i32
  ret v8
fn @other
  layout l0 size 8 align 2 [0 ptr, 4 i32]
  sig () -> i32
  slot s0 size 8 align 2
b0:
  v0 = slotaddr s0
  v1 = symaddr @msg
  store v1, v0 align 2
  v2 = iconst.i32 3
  store v2, v0+4 align 2
  v3 = call.i32 @poke(v0) : (l0) -> i32
  ret v3
)";
    let (b, a) = optimized(text);
    let s = text_of(&a, "site");
    assert(
        !s.contains("slotaddr") && !s.contains("or.i64") && !s.contains("ptrtoint") && s.contains("@site.const0") && s.contains(
            "@site.const1",
        ),
        s.as_str(),
    );
    let o = text_of(&a, "other");
    assert(o.contains("slotaddr"), o.as_str());
    let none: []u64 = [];
    same_result(&b, &a, "other", none, 9);
    // With 8-byte pointers (which the evaluator keeps whole) `@site` gives the sum it gave.
    let wide = M"(lir ptr 8
sym @msg data global
sym @take fn global noinline
sym @site fn global
data @msg size 4 align 0 ro bytes 68692100
fn @take
  layout l0 size 16 align 3 [0 ptr, 8 i32]
  sig (l0, l0) -> i32
b0(v0: ptr, v1: ptr):
  v2 = load.i32 v0+8 align 3
  v3 = load.ptr v1 align 3
  v4 = load.i8 v3+1 align 0
  v5 = zext.i32 v4
  v6 = add.i32 v2, v5
  v7 = load.i32 v1+8 align 3
  v8 = add.i32 v6, v7
  ret v8
fn @site
  layout l0 size 16 align 3 [0 ptr, 8 i32]
  sig () -> i32
  slot s0 size 16 align 3
  slot s1 size 16 align 3
b0:
  v0 = slotaddr s0
  v1 = symaddr @msg
  store v1, v0 align 3
  v2 = iconst.i32 3
  store v2, v0+8 align 3
  v3 = slotaddr s1
  store v1, v3 align 3
  v4 = iconst.i32 5
  store v4, v3+8 align 3
  v5 = call.i32 @take(v0, v3) : (l0, l0) -> i32
  ret v5
)";
    let (wb, wa) = optimized(wide);
    let ws = text_of(&wa, "site");
    assert(!ws.contains("slotaddr"), ws.as_str());
    same_result(&wb, &wa, "site", none, 3 + 0x69 + 5);
}

// Two sides of a branch that copy one aggregate or another into one place and return: one copy of the
// select of the two sources. Same instructions with three differences keep the branch.
@test
fn a_choice_of_two_aggregates_copies_once() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @pick fn global
fn @pick
  sig (i8, ptr, ptr, ptr) -> i64
b0(v0: i8, v1: ptr, v2: ptr, v3: ptr):
  v4 = iconst.i64 16
  br v0, b1, b2
b1:
  memcpy v1, v2, v4
  v5 = load.i64 v1 align 3
  ret v5
b2:
  memcpy v1, v3, v4
  v6 = load.i64 v1 align 3
  ret v6
)",
    );
    let p = text_of(&a, "pick");
    assert(count_of(&p, "memcpy") == 1 && p.contains("select.ptr") && !p.contains("br "), p.as_str());
    let _ = b;
}

// A call's aggregate result copied into the body's own aggregate result: the call writes the body's
// result (the caller passes memory no other pointer of the call reaches, an `sret`), the copy goes.
@test
fn a_result_passed_on_is_written_in_place() {
    let (_b, a) = optimized(
        M"(lir ptr 8
sym @make fn global noinline
sym @fwd fn global
fn @make
  layout l0 size 32 align 3 [0 i64, 8 i64, 16 i64, 24 i64]
  sig (i64) -> l0
b0(v0: i64, v1: ptr):
  store v0, v1 align 3
  store v0, v1+24 align 3
  ret
fn @fwd
  layout l0 size 32 align 3 [0 i64, 8 i64, 16 i64, 24 i64]
  sig (i64) -> l0
  slot s0 size 32 align 3
b0(v0: i64, v1: ptr):
  v2 = slotaddr s0
  v3 = iconst.i64 32
  call @make(v0, v2) : (i64) -> l0
  memcpy.overlap v1, v2, v3
  ret
)",
    );
    let f = text_of(&a, "fwd");
    assert(!f.contains("memcpy") && f.contains("call @make(v0, v1)"), f.as_str());
}

// A by-value aggregate argument that the call reads from its copy's source (the callee writes and keeps
// no parameter; x86-64 passes it in memory, which the backend copies): the copy into a slot nothing else
// reads goes, also when the walk that passed the source changed nothing else in the body.
@test
fn a_copy_an_argument_no_longer_reads_goes() {
    let (_b, a) = optimized_copy(
        M"(lir ptr 8
sym @mkb fn global used noinline
sym @bump fn global used noinline
sym @relay fn global used noinline
fn @mkb
  layout l0 size 64 align 3 [0 i64, 8 i64, 16 i64, 24 i64, 32 i64, 40 i64, 48 i64, 56 i64]
  sig (i64) -> l0
b0(v0: i64, v1: ptr):
  store v0, v1 align 3
  store v0, v1+56 align 3
  ret
fn @bump
  layout l0 size 64 align 3 [0 i64, 8 i64, 16 i64, 24 i64, 32 i64, 40 i64, 48 i64, 56 i64]
  sig (l0) -> l0
b0(v0: ptr, v1: ptr):
  v2 = load.v2i64 v0 align 0
  v3 = load.v2i64 v0+16 align 0
  v4 = load.v2i64 v0+32 align 0
  v5 = load.v2i64 v0+48 align 0
  v6 = wconst.v2i64 0x1, 0x0
  v7 = add.v2i64 v2, v6
  store v7, v1 align 0
  store v3, v1+16 align 0
  store v4, v1+32 align 0
  store v5, v1+48 align 0
  ret
fn @relay
  layout l0 size 64 align 3 [0 i64, 8 i64, 16 i64, 24 i64, 32 i64, 40 i64, 48 i64, 56 i64]
  sig (i64) -> i64
  slot s0 size 64 align 3
  slot s1 size 64 align 3
  slot s2 size 64 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = iconst.i64 64
  call @mkb(v0, v1) : (i64) -> l0
  memcpy.overlap v3, v1, v4
  call @bump(v3, v2) : (l0) -> l0
  v5 = load.i64 v2 align 3
  v6 = load.i64 v2+56 align 3
  v7 = add.i64 v5, v6
  ret v7
)",
        0xFFFFFFFF,
        16,
    );
    let r = text_of(&a, "relay");
    assert(!r.contains("memcpy") && !r.contains("slot s2"), r.as_str());
}

// A slot that only a copy of a by-value aggregate argument writes reads that argument: its loads read the
// argument's bytes, across stores to other memory; a call takes the argument in its place when the target
// copies the aggregate, and the copy and the slot go. Passed by address, the copy stays for the call.
const PRIVATE_COPY: str = M"(lir ptr 8
sym @g fn global noinline
sym @f fn global
fn @g
  layout l0 size 16 align 2 [0 i32, 4 i32, 8 i32, 12 i16, 14 i8, 15 i8]
  sig (l0) -> i32
b0(v0: ptr):
  v1 = load.i32 v0 align 2
  ret v1
fn @f
  layout l0 size 16 align 2 [0 i32, 4 i32, 8 i32, 12 i16, 14 i8, 15 i8]
  sig (ptr, l0) -> i32
  slot s0 size 16 align 2
b0(v0: ptr, v1: ptr):
  v2 = slotaddr s0
  v3 = iconst.i64 16
  memcpy.overlap v2, v1, v3
  v4 = load.i32 v2+4 align 2
  store v4, v0 align 2
  v5 = load.i32 v2+8 align 2
  store v5, v0+4 align 2
  v6 = call.i32 @g(v2) : (l0) -> i32
  v7 = add.i32 v4, v6
  ret v7
)";

@test
fn a_private_copy_of_an_argument_reads_and_passes_the_argument() {
    let (_, a) = optimized_copy(PRIVATE_COPY, 16, 16);
    let r = text_of(&a, "f");
    assert(!r.contains("memcpy") && !r.contains("slot") && r.contains("@g(v1)"), r.as_str());
    let (_, m) = optimized_copy(PRIVATE_COPY, 0, 16);
    let q = text_of(&m, "f");
    assert(q.contains("memcpy") && q.contains("load.i32 v1+4") && q.contains("load.i32 v1+8"), q.as_str());
}

// A copy of 8 bytes into a slot whose fields are two `i32`, and out of it, waits for the promotion, which
// makes it loads and stores of the fields in their type: no `i64` that packs both, no shift that unpacks
// them.
@test
fn a_copy_through_a_slot_moves_its_fields() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @update fn global noinline
sym @drive fn global
fn @update
  sig (ptr, ptr) -> void
  slot s0 size 8 align 2
b0(v0: ptr, v1: ptr):
  v2 = slotaddr s0
  v3 = iconst.i64 8
  memcpy v2, v1, v3
  v4 = load.i32 v2 align 2
  v5 = load.i32 v2+4 align 2
  v6 = add.i32 v4, v5
  store v6, v2+4 align 2
  memcpy v0, v2, v3
  ret
fn @drive
  sig (i64) -> i64
  slot s0 size 8 align 3
  slot s1 size 8 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  store v0, v1 align 3
  call @update(v2, v1) : (ptr, ptr) -> void
  v3 = load.i64 v2 align 3
  ret v3
)",
    );
    let u = text_of(&a, "update");
    assert(!u.contains("i64") && !u.contains("lshr") && !u.contains("slot") && u.contains("load.i32 v1+4"), u.as_str());
    let xs: [u64; 3] = [0x0000000500000007, 0xFFFFFFFF00000001, 0x7FFFFFFF7FFFFFFF];
    for k in 0..3usize {
        let x = unsafe xs[k];
        let lo = x as u32;
        let hi = lo.wrapping_add((x >> 32) as u32);
        let args: []u64 = [x];
        same_result(&b, &a, "drive", args, lo as u64 | hi as u64 << 32);
    }
}

// A local copy of a record in memory (`let t = table[i]`) that field loads read, and that one path
// copies again (an inlined callee's by-value parameter) to read its words: each load reads the record,
// right before the first copy, and both copies and their slots go (`Opt::copy_fed`). `pick` writes the
// record after the copy: the fields it reads are the copy's.
@test
fn a_copied_records_fields_load_from_the_record() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @pick fn global noinline
sym @drive fn global
fn @pick
  sig (ptr, i64) -> i64
  slot s0 size 16 align 2
  slot s1 size 16 align 2
b0(v0: ptr, v1: i64):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = iconst.i64 16
  v5 = ptradd v0, v1 * 16
  memcpy.overlap v2, v5, v4
  v6 = iconst.i32 0
  store v6, v5 align 2
  store v6, v5+4 align 2
  v7 = load.i8 v2+14 align 0
  v8 = iconst.i8 7
  v9 = icmp.eq v7, v8
  br v9, b1, b2
b1:
  memcpy.overlap v3, v2, v4
  v10 = load.i64 v3 align 2
  v11 = load.i64 v3+8 align 2
  v12 = iconst.i64 48
  v13 = lshr.i64 v11, v12
  v14 = iconst.i64 255
  v15 = and.i64 v13, v14
  v16 = trunc.i32 v10
  v17 = zext.i64 v16
  v18 = add.i64 v17, v15
  ret v18
b2:
  v19 = load.i32 v2+4 align 2
  v20 = zext.i64 v19
  ret v20
fn @drive
  sig () -> i64
  slot s0 size 32 align 3
b0:
  v0 = slotaddr s0
  v1 = iconst.i64 0
  store v1, v0 align 3
  store v1, v0+8 align 3
  store v1, v0+16 align 3
  store v1, v0+24 align 3
  v2 = iconst.i32 11
  v3 = iconst.i32 22
  v4 = iconst.i32 33
  v5 = iconst.i8 7
  store v2, v0 align 2
  store v3, v0+4 align 2
  store v4, v0+8 align 2
  store v5, v0+14 align 0
  v6 = iconst.i32 44
  v7 = iconst.i32 55
  v8 = iconst.i32 66
  v9 = iconst.i8 9
  store v6, v0+16 align 2
  store v7, v0+20 align 2
  store v8, v0+24 align 2
  store v9, v0+30 align 0
  v10 = iconst.i64 1
  v11 = call.i64 @pick(v0, v1) : (ptr, i64) -> i64
  v12 = call.i64 @pick(v0, v10) : (ptr, i64) -> i64
  v13 = add.i64 v11, v12
  ret v13
)",
    );
    let p = text_of(&a, "pick");
    assert(!p.contains("memcpy") && !p.contains("slotaddr"), p.as_str());
    let none: []u64 = [];
    same_result(&b, &a, "drive", none, 73);
}

// A store at a constant index of a slot is a store at that offset when its bytes stay inside the slot:
// it leaves the other elements as they are, so the load of element 0 after it takes the value stored
// there (the slot's address goes to a call: no promotion). `past` stores at index 4 of a slot of 4
// elements on a path its test guards: that index stays an index, which the verifier does not hold
// against the slot.
@test
fn an_access_at_a_constant_index_of_a_slot_takes_the_offset() {
    let (_, a) = optimized(
        M"(lir ptr 8
sym @sink fn global ext
sym @f fn global
sym @past fn global
fn @f
  sig (i64, i64) -> i64
  slot s0 size 32 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 2
  store v0, v2 align 3
  v4 = ptradd v2, v3 * 8
  store v1, v4 align 3
  v5 = load.i64 v2 align 3
  call @sink(v2) : (ptr) -> void
  ret v5
fn @past
  sig (i64, ptr) -> i64
  slot s0 size 32 align 3
b0(v0: i64, v1: ptr):
  v2 = slotaddr s0
  v3 = iconst.i64 4
  v4 = iconst.i64 0
  store v0, v2 align 3
  v5 = icmp.eq v0, v4
  br v5, b1, b2
b1:
  v6 = ptradd v2, v3 * 8
  store v0, v6 align 3
  call @sink(v2) : (ptr) -> void
  ret v4
b2:
  call @sink(v2) : (ptr) -> void
  ret v0
)",
    );
    verified(&a);
    let f = text_of(&a, "f");
    assert(!f.contains("load"), f.as_str());
    assert(f.contains("store v1, v2+16"), f.as_str());
    let p = text_of(&a, "past");
    assert(p.contains("* 8"), p.as_str());
}

// A slot a call takes by value, as an aggregate the target passes in registers, is values all the same:
// the call reads its two 8-byte chunks. `read` copies an element into the slot, writes a field, reads
// another and passes the slot on: the copy is the loads of the element's first chunk and of the bytes
// the write leaves, the field read a part of that chunk, and the chunks are stored into the slot right
// before the call (the code generator passes such stores' values in the argument's registers). `made`
// writes six fields and passes the slot: each chunk is its fields' bits combined. With no `arg_copy` the
// slot keeps its memory. The results are the same.
@test
fn a_slot_passed_by_value_is_values() {
    let src = M"(lir ptr 8
sym @take fn global noinline
sym @read fn global noinline
sym @made fn global noinline
sym @drive fn global
fn @take
  layout l0 size 16 align 2 [0 i32, 4 i32, 8 i32, 12 i16, 14 i8, 15 i8]
  sig (l0) -> i64
b0(v0: ptr):
  v1 = load.i32 v0+4 align 2
  v2 = load.i8 v0+14 align 0
  v3 = zext.i64 v1
  v4 = zext.i64 v2
  v5 = add.i64 v3, v4
  v6 = load.i16 v0+12 align 1
  v7 = zext.i64 v6
  v8 = add.i64 v5, v7
  ret v8
fn @read
  layout l0 size 16 align 2 [0 i32, 4 i32, 8 i32, 12 i16, 14 i8, 15 i8]
  sig (ptr) -> i64
  slot s0 size 16 align 2
b0(v0: ptr):
  v1 = slotaddr s0
  v2 = iconst.i64 16
  memcpy v1, v0, v2
  v3 = iconst.i32 40
  store v3, v1+8 align 2
  v4 = load.i32 v1 align 2
  v5 = zext.i64 v4
  v6 = call.i64 @take(v1) : (l0) -> i64
  v7 = add.i64 v5, v6
  ret v7
fn @made
  layout l0 size 16 align 2 [0 i32, 4 i32, 8 i32, 12 i16, 14 i8, 15 i8]
  sig (i32, i32, i8) -> i64
  slot s0 size 16 align 2
b0(v0: i32, v1: i32, v2: i8):
  v3 = slotaddr s0
  v4 = iconst.i32 9
  v5 = iconst.i16 300
  v6 = iconst.i8 1
  store v0, v3 align 2
  store v1, v3+4 align 2
  store v4, v3+8 align 2
  store v5, v3+12 align 1
  store v2, v3+14 align 0
  store v6, v3+15 align 0
  v7 = call.i64 @take(v3) : (l0) -> i64
  ret v7
fn @drive
  sig (i64) -> i64
  slot s0 size 16 align 2
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i32 5
  v3 = trunc.i32 v0
  v4 = iconst.i32 7
  v5 = iconst.i16 2
  v6 = iconst.i8 3
  v7 = iconst.i8 4
  store v2, v1 align 2
  store v3, v1+4 align 2
  store v4, v1+8 align 2
  store v5, v1+12 align 1
  store v6, v1+14 align 0
  store v7, v1+15 align 0
  v8 = call.i64 @read(v1) : (ptr) -> i64
  v9 = iconst.i32 11
  v10 = iconst.i8 6
  v11 = call.i64 @made(v3, v9, v10) : (i32, i32, i8) -> i64
  v12 = iconst.i64 1000
  v13 = mul.i64 v8, v12
  v14 = add.i64 v13, v11
  ret v14
)";
    let (b, a) = optimized_copying(src, 16);
    let read = text_of(&a, "read");
    // No copy, and every load reads the element (`v0`), none the slot.
    assert(read.as_str().find("memcpy") < 0, read.as_str());
    assert_eq(count_of(&read, "= load."), count_of(&read, " v0 align") + count_of(&read, " v0+"));
    assert(read.as_str().find("load.i64 v0 ") >= 0 && read.as_str().find("or.i64") >= 0, read.as_str());
    assert_eq(count_of(&read, "store "), 2);
    let made = text_of(&a, "made");
    assert(made.as_str().find("or.i64") >= 0, made.as_str());
    assert_eq(count_of(&made, "store "), 2);
    // read: 5 + (5 + 3 + 2); made: 11 + 6 + 300.
    let args: [u64; 1] = [5];
    same_result(&b, &a, "drive", args[0..1], 15 * 1000 + 317);
    let (_, n) = optimized_copying(src, 0);
    assert(text_of(&n, "read").as_str().find("memcpy") >= 0, "with no arg_copy the slot keeps its memory");
}

// A word of an aggregate parameter the body takes by value, read in the entry block as a pointer and as
// an integer as wide (a niche enum's payload and its test), is one load: the second read is the first
// one's bits, whichever comes first (`deref`, `fered`), so a parameter that arrives in a register needs
// no memory. `apart` reads two words: both stay loads. The results are the same.
@test
fn a_by_value_word_read_twice_is_one_load() {
    let src = M"(lir ptr 8
sym @deref fn global noinline
sym @fered fn global noinline
sym @apart fn global noinline
sym @drive fn global
fn @deref
  layout l0 size 8 align 3 [0 ptr]
  sig (l0) -> i32
b0(v0: ptr):
  v1 = load.ptr v0 align 3
  v2 = iconst.i64 0
  v3 = iconst.i32 0
  v4 = load.i64 v0 align 3
  v5 = icmp.ne v4, v2
  br v5, b1, b2
b1:
  v6 = load.i32 v1 align 2
  ret v6
b2:
  ret v3
fn @fered
  layout l0 size 8 align 3 [0 ptr]
  sig (l0) -> i32
b0(v0: ptr):
  v1 = load.i64 v0 align 3
  v2 = iconst.i64 0
  v3 = iconst.i32 0
  v4 = load.ptr v0 align 3
  v5 = icmp.ne v1, v2
  br v5, b1, b2
b1:
  v6 = load.i32 v4 align 2
  ret v6
b2:
  ret v3
fn @apart
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0) -> i32
b0(v0: ptr):
  v1 = load.ptr v0 align 3
  v2 = iconst.i64 0
  v3 = iconst.i32 0
  v4 = load.i64 v0+8 align 3
  v5 = icmp.ne v4, v2
  br v5, b1, b2
b1:
  v6 = load.i32 v1 align 2
  ret v6
b2:
  ret v3
fn @drive
  layout l0 size 8 align 3 [0 ptr]
  layout l1 size 16 align 3 [0 ptr, 8 i64]
  sig (i64) -> i64
  slot s0 size 8 align 3
  slot s1 size 4 align 2
  slot s2 size 16 align 3
b0(v0: i64):
  v1 = slotaddr s1
  v2 = trunc.i32 v0
  store v2, v1 align 2
  v3 = slotaddr s0
  store v1, v3 align 3
  v4 = call.i32 @deref(v3) : (l0) -> i32
  v5 = call.i32 @fered(v3) : (l0) -> i32
  v6 = slotaddr s2
  v7 = iconst.i64 1
  store v1, v6 align 3
  store v7, v6+8 align 3
  v8 = call.i32 @apart(v6) : (l1) -> i32
  v9 = iconst.i64 0
  store v9, v3 align 3
  v10 = call.i32 @deref(v3) : (l0) -> i32
  v11 = add.i32 v4, v5
  v12 = add.i32 v11, v8
  v13 = add.i32 v12, v10
  v14 = zext.i64 v13
  ret v14
)";
    let (b, a) = optimized(src);
    let deref = text_of(&a, "deref");
    assert_eq(count_of(&deref, "= load."), 2);
    assert(deref.as_str().find("load.ptr v0 ") >= 0 && deref.as_str().find("ptrtoint.i64") >= 0, deref.as_str());
    let fered = text_of(&a, "fered");
    assert_eq(count_of(&fered, "= load."), 2);
    assert(fered.as_str().find("load.i64 v0 ") >= 0 && fered.as_str().find("inttoptr") >= 0, fered.as_str());
    let apart = text_of(&a, "apart");
    assert(apart.as_str().find("load.ptr v0 ") >= 0 && apart.as_str().find("load.i64 v0+8 ") >= 0, apart.as_str());
    // Three reads of 7 through the reference, and 0 for the null word.
    let args: [u64; 1] = [7];
    same_result(&b, &a, "drive", args[0..1], 21);
}

// An inlined copy takes a small by-value aggregate parameter as its entry's block parameter: its loads
// still move to the entry's start, after the walk forwards the parameter, so the code generator takes the
// parts' registers (`place::parts_taken`) and the aggregate needs no frame memory.
@test
fn a_copy_reading_an_aggregate_parameter_loads_it_at_the_entry() {
    let src = M"(lir ptr 8
sym @get fn global
fn @get
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0, i64) -> i64
b0(v0: ptr, v1: i64):
  jmp b1(v0, v1)
b1(v2: ptr, v3: i64):
  v4 = load.i64 v2+8 align 3
  v5 = icmp.uge v3, v4
  br v5, b3, b2
b2:
  v6 = load.ptr v2 align 3
  v7 = ptradd v6, v3 * 8
  v8 = load.i64 v7 align 3
  ret v8
b3: unlikely
  unreachable
)";
    let (_, a) = optimized(src);
    let tt = text_of(&a, "get");
    let t = tt.as_str();
    let first = t.find("\nb1");
    assert(first > 0, tt.as_str());
    assert(t.find("load.ptr v0 ") >= 0 && t.find("load.ptr v0 ") < first, tt.as_str());
}

const IN_PLACE: str = M"(lir ptr 8
sym @make fn global noinline
sym @sink fn global noinline
sym @built fn global
sym @chain fn global
sym @chain0 fn global
sym @looped fn global
sym @peeked fn global
sym @leaves fn global
sym @stops fn global noinline
sym @assigns fn global
fn @make
  layout l0 size 16 align 3 []
  sig () -> l0
b0(v0: ptr):
  v1 = iconst.i64 7
  store v1, v0 align 3
  store v1, v0+8 align 3
  ret
fn @sink
  sig (i64) -> void
b0(v0: i64):
  ret
fn @built
  layout l0 size 32 align 3 []
  layout l1 size 16 align 3 []
  sig (i64) -> l0
  slot s0 size 32 align 3
b0(v0: i64, v1: ptr):
  v2 = slotaddr s0
  call @make(v2) : () -> l1
  store v0, v2+16 align 3
  call @sink(v0) : (i64) -> void
  store v0, v2+24 align 3
  v3 = iconst.i64 32
  memcpy v1, v2, v3
  ret
fn @chain
  layout l0 size 32 align 3 []
  layout l1 size 16 align 3 []
  sig () -> l0
  slot s0 size 16 align 3
  slot s1 size 32 align 3
b0(v0: ptr):
  v1 = slotaddr s0
  v2 = slotaddr s1
  call @make(v1) : () -> l1
  call @make(v2) : () -> l1
  v3 = ptradd v2+16
  v4 = iconst.i64 16
  memcpy v3, v1, v4
  v5 = iconst.i64 32
  memcpy v0, v2, v5
  ret
fn @chain0
  layout l0 size 32 align 3 []
  layout l1 size 16 align 3 []
  sig () -> l0
  slot s0 size 16 align 3
  slot s1 size 32 align 3
b0(v0: ptr):
  v1 = slotaddr s0
  v2 = slotaddr s1
  call @make(v1) : () -> l1
  v3 = ptradd v2+16
  call @make(v3) : () -> l1
  v4 = iconst.i64 16
  memcpy v2, v1, v4
  v5 = iconst.i64 32
  memcpy v0, v2, v5
  ret
fn @looped
  layout l0 size 16 align 3 []
  sig (i64) -> l0
  slot s0 size 16 align 3
b0(v0: i64, v1: ptr):
  v2 = slotaddr s0
  v3 = iconst.i64 16
  jmp b1
b1:
  v4 = load.i64 v2 align 3
  call @sink(v4) : (i64) -> void
  call @make(v2) : () -> l0
  memcpy v1, v2, v3
  v5 = load.i64 v1 align 3
  v6 = icmp.eq v5, v0
  br v6, b2, b1
b2:
  ret
fn @peeked
  layout l0 size 16 align 3 []
  sig (ptr) -> l0
  slot s0 size 16 align 3
b0(v0: ptr, v1: ptr):
  v2 = slotaddr s0
  call @make(v2) : () -> l0
  v3 = load.i64 v1+8 align 3
  store v3, v0 align 3
  v4 = iconst.i64 16
  memcpy v1, v2, v4
  ret
fn @leaves
  layout l0 size 16 align 3 []
  sig (i8) -> l0
  slot s0 size 16 align 3
b0(v0: i8, v1: ptr):
  v2 = slotaddr s0
  call @make(v2) : () -> l0
  br v0, b1, b2
b1:
  v3 = iconst.i64 16
  memcpy v1, v2, v3
  ret
b2:
  ret
fn @stops
  layout l0 size 16 align 3 []
  sig (i64) -> l0
  slot s0 size 16 align 3
b0(v0: i64, v1: ptr):
  v2 = slotaddr s0
  call @make(v2) : () -> l0
  v3 = iconst.i64 0
  v4 = icmp.eq v0, v3
  br v4, b1, b2
b1:
  panic "mid-build"
b2:
  v5 = iconst.i64 16
  memcpy v1, v2, v5
  ret
fn @assigns
  layout l0 size 16 align 3 []
  sig (ptr, i64) -> void
  ref p0 16 noalias
  slot s0 size 16 align 3
b0(v0: ptr, v1: i64):
  v2 = slotaddr s0
  call @stops(v1, v2) : (i64) -> l0
  v3 = iconst.i64 16
  memcpy v0, v2, v3
  ret
)";

// A slot that one copy of all of it reads last is built in the copy's destination: the call writes its
// result there and the stores go there (`Opt::results_in_place`); a slot copied into another slot that the
// body's result takes goes there too, at offset 0 in the same round, past it in the second round when the
// destination's address comes after its own.
@test
fn a_slot_copied_last_is_built_in_its_destination() {
    let (_, a) = optimized(IN_PLACE);
    let s = text_of(&a, "built");
    // No slot is left to write: the call and the stores write the result.
    assert(count_of(&s, "memcpy") == 0 && count_of(&s, "slotaddr") == 0 && count_of(&s, "store ") == 2, s.as_str());
    for name in ["chain", "chain0"] {
        let c = text_of(&a, name);
        assert(count_of(&c, "memcpy") == 0 && count_of(&c, "slotaddr") == 0 && count_of(&c, "call ") == 2, c.as_str());
    }
}

// A body that may stop (a panic) builds its result in place before the panic's test: its result is never
// a real object, as a caller gives its own object (a parameter's referent) as the result only of a callee
// that comes back (`Opt::result_into`); `@assigns` keeps its slot and copies after `@stops` comes back,
// so a panic leaves its object as it was.
@test
fn a_result_built_before_a_panic_is_no_callers_object() {
    let (_, a) = optimized(IN_PLACE);
    let s = text_of(&a, "stops");
    assert(count_of(&s, "memcpy") == 0 && count_of(&s, "slotaddr") == 0 && s.contains("panic"), s.as_str());
    let c = text_of(&a, "assigns");
    assert(count_of(&c, "slotaddr") == 1 && !c.contains("@stops(v1, v0)"), c.as_str());
}

// A slot stays when a loop takes its bytes from one pass to the next, when the destination's bytes are read
// before the copy, and when a path from its first write returns without the copy.
@test
fn a_slot_whose_destination_another_path_sees_stays() {
    let (_, a) = optimized(IN_PLACE);
    for name in ["looped", "peeked", "leaves"] {
        let s = text_of(&a, name);
        assert(count_of(&s, "memcpy") == 1 && count_of(&s, "slotaddr") == 1, s.as_str());
    }
}

// A 16-byte aggregate parameter with sub-chunk loads (`agg_chunk` + `recall_part`) loads each 8-byte chunk
// once with no stale narrow load left behind; `ret_chunks` keeps both combined result stores consecutive
// right before `ret`; `wide_trunc` keeps `and.i32` narrow so bit-test folds keep firing; and
// `lshr(trunc(lshr(x, 32)), 16)` collapses to `lshr.i64 x, 48`.
@test
fn agg_param_subloads_ret_chunks_and_bit_tests_fold_cleanly() {
    let src = M"(lir ptr 8
sym @remap fn global
sym @run fn global
fn @remap
  layout l0 size 16 align 2 [0 i32, 4 i32, 8 i32, 12 i16, 14 i8, 15 i8]
  sig (l0) -> l0
  slot s0 size 16 align 2
b0(v0: ptr, v1: ptr):
  v2 = slotaddr s0
  v3 = iconst.i64 16
  memcpy.overlap v2, v0, v3
  v4 = load.i32 v2 align 2
  v5 = load.i32 v2+4 align 2
  v6 = load.i32 v2+8 align 2
  v7 = load.i8 v2+14 align 0
  v8 = iconst.i32 -2147483648
  v9 = iconst.i32 0
  v10 = and.i32 v4, v8
  v11 = icmp.ne v10, v9
  v12 = zext.i32 v7
  v13 = add.i32 v6, v12
  v14 = select.i32 v11, v13, v6
  v15 = iconst.i32 1
  v16 = add.i32 v5, v15
  store v16, v2+4 align 2
  store v14, v2+8 align 2
  memcpy.overlap v1, v2, v3
  ret
fn @run
  layout l0 size 16 align 2 [0 i32, 4 i32, 8 i32, 12 i16, 14 i8, 15 i8]
  sig (i64, i64) -> i64
  slot s0 size 16 align 3
  slot s1 size 16 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = slotaddr s1
  store v0, v2 align 3
  store v1, v2+8 align 3
  call @remap(v2, v3) : (l0) -> l0
  v4 = load.i64 v3 align 3
  v5 = load.i64 v3+8 align 3
  v6 = xor.i64 v4, v5
  ret v6
)";
    let (before, after) = optimized_copy(src, 16, 16);
    let tt = text_of(&after, "remap");
    let t = tt.as_str();
    // Only the two 64-bit chunk loads of `v0` remain (no stale `load.i32 v0+12` or `load.i8 v0+14`).
    assert_eq(count_of(&tt, "load."), 2);
    assert(t.find("load.i64 v0 ") >= 0 && t.find("load.i64 v0+8 ") >= 0, t);
    // `and.i32` stays narrow (not widened by `wide_trunc` to `and.i64`).
    assert(t.find("and.i32 ") >= 0 && t.find("and.i64 ") < 0, t);
    // Both combined return stores sit consecutively right before `ret`.
    let s1 = t.find("store ");
    assert(s1 >= 0, t);
    let rest = t.slice(s1 as usize + 6, t.len());
    let nl = rest.find("\n");
    assert(nl >= 0, t);
    let after_s1 = rest.slice(nl as usize + 1, rest.len());
    assert(after_s1.starts_with("  store "), t);
    let nl2 = after_s1.find("\n");
    assert(nl2 >= 0, t);
    let after_s2 = after_s1.slice(nl2 as usize + 1, after_s1.len());
    assert(after_s2.starts_with("  ret"), t);
    // Equivalence against unoptimized LIR.
    let cases: [(u64, u64); 3] = [
        (0x00000005_00000001u64, 0x0605_0004_00000003u64),
        (0x00000005_80000001u64, 0x065d_0004_00000003u64),
        (0xFFFFFFFF_80000000u64, 0xAA7F_BEEF_12345678u64),
    ];
    for c in cases {
        let mut e = leval::Eval::new(&before);
        let args: [u64; 2] = [c.0, c.1];
        let want = e.run(before.find_symbol("run"), args[0..2]).value;
        same_result(&before, &after, "run", args[0..2], want);
    }
}

// A non-escaping slot copied whole into the aggregate result right before every return goes even with
// multiple return blocks (`Opt::return_slot`), whereas returns copying different slots or a body that may
// panic keep their slots.
@test
fn multi_return_slot_elides_when_every_return_copies_one_slot() {
    let (_, after) = optimized(
        M"(lir ptr 8
sym @same_slot fn global
sym @two_slots fn global
sym @may_panic fn global
fn @same_slot
  layout l0 size 32 align 3 [0 i64, 8 i64, 16 i64, 24 i64]
  sig (i64) -> l0
  slot s0 size 32 align 3
b0(v0: i64, v1: ptr):
  v2 = slotaddr s0
  v3 = iconst.i8 0
  v4 = iconst.i64 32
  memset v2, v3, v4
  v5 = iconst.i64 256
  v6 = icmp.uge v0, v5
  br v6, b1, b2
b1:
  memcpy v1, v2, v4
  ret
b2:
  store v0, v2 align 3
  memcpy v1, v2, v4
  ret
fn @two_slots
  layout l0 size 32 align 3 [0 i64, 8 i64, 16 i64, 24 i64]
  sig (i64) -> l0
  slot s0 size 32 align 3
  slot s1 size 32 align 3
b0(v0: i64, v1: ptr):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = iconst.i8 0
  v5 = iconst.i8 1
  v6 = iconst.i64 32
  v7 = iconst.i64 3
  v8 = and.i64 v0, v7
  memset v2, v4, v6
  memset v3, v5, v6
  v9 = ptradd v2, v8 * 8
  store v0, v9 align 3
  v10 = ptradd v3, v8 * 8
  store v0, v10 align 3
  v11 = iconst.i64 0
  v12 = icmp.eq v0, v11
  br v12, b1, b2
b1:
  memcpy v1, v2, v6
  ret
b2:
  memcpy v1, v3, v6
  ret
fn @may_panic
  layout l0 size 32 align 3 [0 i64, 8 i64, 16 i64, 24 i64]
  sig (i64) -> l0
  slot s0 size 32 align 3
b0(v0: i64, v1: ptr):
  v2 = slotaddr s0
  v3 = iconst.i8 0
  v4 = iconst.i64 32
  v5 = iconst.i64 3
  v6 = and.i64 v0, v5
  memset v2, v3, v4
  v7 = ptradd v2, v6 * 8
  store v0, v7 align 3
  v8 = iconst.i64 0
  v9 = icmp.eq v0, v8
  br v9, b1, b2
b1:
  panic "stop"
b2:
  v10 = iconst.i64 1
  v11 = icmp.eq v0, v10
  br v11, b3, b4
b3:
  memcpy v1, v2, v4
  ret
b4:
  store v0, v2 align 3
  memcpy v1, v2, v4
  ret
)",
    );
    let same = text_of(&after, "same_slot");
    assert(count_of(&same, "memcpy") == 0 && count_of(&same, "slotaddr") == 0, same.as_str());
    let two = text_of(&after, "two_slots");
    assert(count_of(&two, "memcpy") >= 1 && count_of(&two, "slotaddr") == 2, two.as_str());
    let pan = text_of(&after, "may_panic");
    assert(pan.contains("panic") && count_of(&pan, "slotaddr") == 1, pan.as_str());
}

// Non-leaking stack slots passed as two consecutive by-value aggregate arguments drop both copies
// (even when the second copy's store bumps the memory state), while a call that also receives a
// writable pointer to the same slot keeps its copy.
@test
fn private_slot_multi_arg_by_value_copies_drop_both_copies() {
    let lir = M"(lir ptr 8
sym @fill fn global noinline
sym @sum2 fn global noinline
sym @mut_and_read fn global noinline
sym @both_drop fn global
sym @alias_keeps fn global
fn @fill
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  store v1, v0 align 3
  v2 = iconst.i64 1
  v3 = add.i64 v1, v2
  store v3, v0+64 align 3
  ret
fn @sum2
  layout l0 size 72 align 3 [0 i64, 64 i64]
  sig (l0, l0) -> i64
b0(v0: ptr, v1: ptr):
  v2 = load.i64 v0 align 3
  v3 = load.i64 v0+64 align 3
  v4 = load.i64 v1 align 3
  v5 = load.i64 v1+64 align 3
  v6 = add.i64 v2, v3
  v7 = add.i64 v4, v5
  v8 = add.i64 v6, v7
  ret v8
fn @mut_and_read
  layout l0 size 72 align 3 [0 i64, 64 i64]
  sig (ptr, l0) -> i64
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 999
  store v2, v0 align 3
  v3 = load.i64 v1 align 3
  ret v3
fn @both_drop
  layout l0 size 72 align 3 [0 i64, 64 i64]
  sig (i64, i64) -> i64
  slot s0 size 72 align 3
  slot s1 size 72 align 3
  slot s2 size 72 align 3
  slot s3 size 72 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = slotaddr s2
  v5 = slotaddr s3
  call @fill(v2, v0) : (ptr, i64) -> void
  call @fill(v3, v1) : (ptr, i64) -> void
  v6 = iconst.i64 72
  memcpy v4, v2, v6
  memcpy v5, v3, v6
  v7 = call.i64 @sum2(v4, v5) : (l0, l0) -> i64
  ret v7
fn @alias_keeps
  layout l0 size 72 align 3 [0 i64, 64 i64]
  sig (i64) -> i64
  slot s0 size 72 align 3
  slot s1 size 72 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  call @fill(v1, v0) : (ptr, i64) -> void
  v3 = iconst.i64 72
  memcpy v2, v1, v3
  v4 = call.i64 @mut_and_read(v1, v2) : (ptr, l0) -> i64
  ret v4
)";
    let (before, after) = optimized_copy(lir, 16, 16);
    let bd = text_of(&after, "both_drop");
    assert(!bd.contains("memcpy"), bd.as_str());
    let ak = text_of(&after, "alias_keeps");
    assert(ak.contains("memcpy"), ak.as_str());
    let a2: []u64 = [10, 30];
    same_result(&before, &after, "both_drop", a2, 82);
    let a1: []u64 = [42];
    same_result(&before, &after, "alias_keeps", a1, 42);
}

// A single-write 32-byte `memcpy` into a private non-escaping slot whose only remaining use is
// inside a dominated branch sinks out of the entry block into the guarded block (`sink_copies`).
@test
fn r3_2_sink_copies_sinks_aggregate_copy_past_early_exit_guard() {
    let lir = M"(lir ptr 8
sym @consume fn global noinline
sym @f fn global noinline
sym @drive fn global
fn @consume
  layout l0 size 32 align 3 [0 i64, 8 i64, 16 i64, 24 i64]
  sig (l0) -> i64
b0(v0: ptr):
  v1 = load.i64 v0 align 3
  v2 = load.i64 v0+24 align 3
  v3 = add.i64 v1, v2
  ret v3
fn @f
  layout l0 size 32 align 3 [0 i64, 8 i64, 16 i64, 24 i64]
  sig (ptr, i64) -> i64
  slot s0 size 32 align 3
  slot s1 size 8 align 3
b0(v0: ptr, v1: i64):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = iconst.i64 32
  memcpy v2, v0, v4
  v5 = iconst.i64 0
  v6 = icmp.eq v1, v5
  br v6, b1, b2
b1:
  store v5, v3 align 3
  jmp b3
b2:
  v7 = call.i64 @consume(v2) : (l0) -> i64
  store v7, v3 align 3
  jmp b3
b3:
  v8 = load.i64 v3 align 3
  ret v8
fn @drive
  sig (i64) -> i64
  slot s0 size 32 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 11
  v3 = iconst.i64 22
  v4 = iconst.i64 33
  v5 = iconst.i64 44
  store v2, v1 align 3
  store v3, v1+8 align 3
  store v4, v1+16 align 3
  store v5, v1+24 align 3
  v6 = call.i64 @f(v1, v0) : (ptr, i64) -> i64
  ret v6
)";
    let (before, after) = optimized(lir);
    let tf = text_of(&after, "f");
    let b1_pos = tf.as_str().find("\nb1:");
    let mc_pos = tf.as_str().find("memcpy");
    assert(b1_pos >= 0 && mc_pos > b1_pos, tf.as_str());
    let a0: []u64 = [0];
    same_result(&before, &after, "drive", a0, 0);
    let a1: []u64 = [1];
    same_result(&before, &after, "drive", a1, 55);
}

// When `sink_copies` discovers a dominated use in a lower-numbered block (`b1`) before a use in
// its dominating block (`b2`), the new LCA (`b2`) must keep `first_in` at `b2`'s first use so the
// sunk `memcpy` is placed before that use rather than at the end of `b2`.
@test
fn r3_2_sink_copies_preserves_first_use_when_dominator_visited_after_child() {
    let lir = M"(lir ptr 8
sym @consume fn global noinline
sym @f fn global noinline
sym @drive fn global
fn @consume
  layout l0 size 32 align 3 [0 i64, 8 i64, 16 i64, 24 i64]
  sig (l0) -> i64
b0(v0: ptr):
  v1 = load.i64 v0 align 3
  v2 = load.i64 v0+24 align 3
  v3 = add.i64 v1, v2
  ret v3
fn @f
  layout l0 size 32 align 3 [0 i64, 8 i64, 16 i64, 24 i64]
  sig (ptr, i64) -> i64
  slot s0 size 32 align 3
  slot s1 size 8 align 3
b0(v0: ptr, v1: i64):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = iconst.i64 32
  memcpy v2, v0, v4
  v5 = iconst.i64 0
  v6 = icmp.eq v1, v5
  br v6, b3, b2
b1:
  v7 = call.i64 @consume(v2) : (l0) -> i64
  store v7, v3 align 3
  jmp b4
b2:
  v8 = call.i64 @consume(v2) : (l0) -> i64
  v9 = iconst.i64 1
  v10 = icmp.eq v1, v9
  br v10, b1, b3
b3:
  store v5, v3 align 3
  jmp b4
b4:
  v11 = load.i64 v3 align 3
  ret v11
fn @drive
  sig (i64) -> i64
  slot s0 size 32 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 11
  v3 = iconst.i64 22
  v4 = iconst.i64 33
  v5 = iconst.i64 44
  store v2, v1 align 3
  store v3, v1+8 align 3
  store v4, v1+16 align 3
  store v5, v1+24 align 3
  v6 = call.i64 @f(v1, v0) : (ptr, i64) -> i64
  ret v6
)";
    let (before, after) = optimized(lir);
    let a0: []u64 = [0];
    same_result(&before, &after, "drive", a0, 0);
    let a1: []u64 = [1];
    same_result(&before, &after, "drive", a1, 55);
    let a2: []u64 = [2];
    same_result(&before, &after, "drive", a2, 0);
}

// `sink_copies` sinks a 32-byte struct copy past an early-exit branch into two downstream cold use
// blocks so the early-exit fast path skips the copy.
@test
fn sink_copies_splits_into_two_cold_use_blocks() {
    let lir = M"(lir ptr 8
sym @consume fn global noinline
sym @f fn global noinline
sym @drive fn global
fn @consume
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i64 v0 align 3
  v2 = load.i64 v0+24 align 3
  v3 = add.i64 v1, v2
  ret v3
fn @f
  sig (ptr, i64) -> i64
  slot s0 size 32 align 3
b0(v0: ptr, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 32
  memcpy v2, v0, v3
  v4 = iconst.i64 0
  v5 = icmp.eq v1, v4
  br v5, b1, b2
b1:
  v6 = iconst.i64 99
  ret v6
b2:
  v7 = iconst.i64 1
  v8 = icmp.eq v1, v7
  br v8, b3, b4
b3:
  v9 = call.i64 @consume(v2) : (ptr) -> i64
  ret v9
b4:
  v10 = call.i64 @consume(v2) : (ptr) -> i64
  v11 = iconst.i64 10
  v12 = add.i64 v10, v11
  ret v12
fn @drive
  sig (i64) -> i64
  slot s0 size 32 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 11
  v3 = iconst.i64 22
  v4 = iconst.i64 33
  v5 = iconst.i64 44
  store v2, v1 align 3
  store v3, v1+8 align 3
  store v4, v1+16 align 3
  store v5, v1+24 align 3
  v6 = call.i64 @f(v1, v0) : (ptr, i64) -> i64
  ret v6
)";
    let (before, after) = optimized(lir);
    let tf = text_of(&after, "f");
    // Entry block `b0` must not contain `memcpy` (both copies were sunk into `b3` and `b4`).
    let b1_pos = tf.as_str().find("\nb1:");
    assert(b1_pos >= 0, "b1 present");
    let b0_text = String::from_str(tf.as_str().slice(0, b1_pos as usize));
    assert_eq(count_of(&b0_text, "memcpy"), 0);
    let a0: []u64 = [0];
    same_result(&before, &after, "drive", a0, 99);
    let a1: []u64 = [1];
    same_result(&before, &after, "drive", a1, 55);
    let a2: []u64 = [2];
    same_result(&before, &after, "drive", a2, 65);
}

// `param_slots` promotes non-looped by-value aggregate parameters mutated conditionally through
// constant-offset `O_PTRADD` (including sub-struct `O_MEMCPY` into `ptradd`) into SSA values.
@test
fn param_slots_promotes_non_looped_agg_with_ptradd() {
    let lir = M"(lir ptr 8
sym @f fn global noinline
sym @f_subcopy fn global noinline
sym @drive fn global
sym @drive_subcopy fn global
fn @f
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i64]
  sig (l0, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.ne v1, v2
  br v3, b1, b2
b1:
  v4 = ptradd v0+8
  store v1, v4 align 3
  v5 = ptradd v4+8
  v6 = add.i64 v1, v1
  store v6, v5 align 3
  jmp b2
b2:
  v7 = load.i64 v0 align 3
  v8 = ptradd v0+8
  v9 = load.i64 v8 align 3
  v10 = load.i64 v0+16 align 3
  v11 = add.i64 v7, v9
  v12 = add.i64 v11, v10
  ret v12
fn @f_subcopy
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i64]
  sig (l0, ptr, i64) -> i64
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = icmp.ne v2, v3
  br v4, b1, b2
b1:
  v5 = ptradd v0+8
  v6 = iconst.i64 16
  memcpy v5, v1, v6
  jmp b2
b2:
  v7 = load.i64 v0 align 3
  v8 = load.i64 v0+8 align 3
  v9 = load.i64 v0+16 align 3
  v10 = add.i64 v7, v8
  v11 = add.i64 v10, v9
  ret v11
fn @drive
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i64]
  sig (i64) -> i64
  slot s0 size 24 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 10
  v3 = iconst.i64 20
  v4 = iconst.i64 30
  store v2, v1 align 3
  store v3, v1+8 align 3
  store v4, v1+16 align 3
  v5 = call.i64 @f(v1, v0) : (l0, i64) -> i64
  ret v5
fn @drive_subcopy
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i64]
  sig (i64) -> i64
  slot s0 size 24 align 3
  slot s1 size 16 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 10
  v3 = iconst.i64 20
  v4 = iconst.i64 30
  store v2, v1 align 3
  store v3, v1+8 align 3
  store v4, v1+16 align 3
  v5 = slotaddr s1
  v6 = iconst.i64 100
  v7 = iconst.i64 200
  store v6, v5 align 3
  store v7, v5+8 align 3
  v8 = call.i64 @f_subcopy(v1, v5, v0) : (l0, ptr, i64) -> i64
  ret v8
)";
    let (before, after) = optimized(lir);
    let tf = text_of(&after, "f");
    assert_eq(count_of(&tf, "slotaddr"), 0);
    assert_eq(count_of(&tf, "store"), 0);
    let ts = text_of(&after, "f_subcopy");
    assert_eq(count_of(&ts, "slotaddr"), 0);
    assert_eq(count_of(&ts, "memcpy"), 0);
    assert_eq(count_of(&ts, "store"), 0);
    let a0: []u64 = [0];
    let a1: []u64 = [7];
    same_result(&before, &after, "drive", a0, 60);
    same_result(&before, &after, "drive", a1, 31);
    same_result(&before, &after, "drive_subcopy", a0, 60);
    same_result(&before, &after, "drive_subcopy", a1, 310);
}

// `sink_copies` sinks a copy past both an outer skip branch and an inner skip branch into 2 disjoint
// multi-block subtrees, and refuses 2-sink duplication when one sink block can reach the other.
@test
fn sink_copies_splits_two_subtrees_and_rejects_reaching_pair() {
    let lir = M"(lir ptr 8
sym @consume fn global noinline
sym @f_subtrees fn global noinline
sym @f_reach fn global noinline
sym @drive_sub fn global
sym @drive_reach fn global
fn @consume
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i64 v0 align 3
  v2 = load.i64 v0+24 align 3
  v3 = add.i64 v1, v2
  ret v3
fn @f_subtrees
  sig (ptr, i64, i64) -> i64
  slot s0 size 32 align 3
b0(v0: ptr, v1: i64, v2: i64):
  v3 = slotaddr s0
  v4 = iconst.i64 32
  memcpy v3, v0, v4
  v5 = iconst.i64 0
  v6 = icmp.eq v1, v5
  br v6, b1, b2
b1:
  v7 = iconst.i64 99
  ret v7
b2:
  v8 = iconst.i64 1
  v9 = icmp.eq v1, v8
  br v9, b3, b6
b3:
  v10 = call.i64 @consume(v3) : (ptr) -> i64
  v11 = icmp.ne v2, v5
  br v11, b4, b5
b4:
  v12 = call.i64 @consume(v3) : (ptr) -> i64
  v13 = add.i64 v10, v12
  ret v13
b5:
  ret v10
b6:
  v14 = icmp.eq v2, v5
  br v14, b7, b8
b7:
  v15 = iconst.i64 88
  ret v15
b8:
  v16 = call.i64 @consume(v3) : (ptr) -> i64
  v17 = iconst.i64 5
  v18 = add.i64 v16, v17
  ret v18
fn @f_reach
  sig (ptr, i64) -> i64
  slot s0 size 32 align 3
b0(v0: ptr, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 32
  memcpy v2, v0, v3
  v4 = iconst.i64 0
  v5 = icmp.eq v1, v4
  br v5, b1, b2
b1:
  v6 = call.i64 @consume(v2) : (ptr) -> i64
  jmp b4(v6)
b2:
  v7 = iconst.i64 1
  v8 = icmp.eq v1, v7
  br v8, b3, b4(v4)
b3:
  v9 = iconst.i64 7
  ret v9
b4(v10: i64):
  v11 = call.i64 @consume(v2) : (ptr) -> i64
  v12 = add.i64 v10, v11
  ret v12
fn @drive_sub
  sig (i64, i64) -> i64
  slot s0 size 32 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 11
  v4 = iconst.i64 22
  v5 = iconst.i64 33
  v6 = iconst.i64 44
  store v3, v2 align 3
  store v4, v2+8 align 3
  store v5, v2+16 align 3
  store v6, v2+24 align 3
  v7 = call.i64 @f_subtrees(v2, v0, v1) : (ptr, i64, i64) -> i64
  ret v7
fn @drive_reach
  sig (i64) -> i64
  slot s0 size 32 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 11
  v3 = iconst.i64 22
  v4 = iconst.i64 33
  v5 = iconst.i64 44
  store v2, v1 align 3
  store v3, v1+8 align 3
  store v4, v1+16 align 3
  store v5, v1+24 align 3
  v6 = call.i64 @f_reach(v1, v0) : (ptr, i64) -> i64
  ret v6
)";
    let (before, after) = optimized(lir);
    let ts = text_of(&after, "f_subtrees");
    let b3_pos = ts.as_str().find("\nb3:");
    assert(b3_pos >= 0, ts.as_str());
    let head_text = String::from_str(ts.as_str().slice(0, b3_pos as usize));
    assert_eq(count_of(&head_text, "memcpy"), 0);
    assert_eq(count_of(&ts, "memcpy"), 2);
    let tr = text_of(&after, "f_reach");
    assert_eq(count_of(&tr, "memcpy"), 1);
    let s0: []u64 = [0, 0];
    let s1: []u64 = [1, 0];
    let s2: []u64 = [1, 1];
    let s3: []u64 = [2, 0];
    let s4: []u64 = [2, 1];
    same_result(&before, &after, "drive_sub", s0, 99);
    same_result(&before, &after, "drive_sub", s1, 55);
    same_result(&before, &after, "drive_sub", s2, 110);
    same_result(&before, &after, "drive_sub", s3, 88);
    same_result(&before, &after, "drive_sub", s4, 60);
    let r0: []u64 = [0];
    let r1: []u64 = [1];
    let r2: []u64 = [2];
    same_result(&before, &after, "drive_reach", r0, 110);
    same_result(&before, &after, "drive_reach", r1, 7);
    same_result(&before, &after, "drive_reach", r2, 55);
}

// `Opt::agg_chunk` and the `aggp` entry hoist must skip loads already moved by `sink_load` (or `hoist`),
// otherwise the same load is emitted in both `extra` (entry) and `pre` (a later block), leaving earlier
// sibling blocks referencing a value whose final definition lives in a non-dominating block.
@test
fn agg_chunk_ignores_sunk_aggregate_load() {
    let lir = M"(lir ptr 8
sym @make_tmp fn local noinline
sym @use_span fn global ext
sym @f fn global
fn @make_tmp
  sig (ptr) -> void
b0(v0: ptr):
  v1 = iconst.i64 42
  store v1, v0 align 3
  ret
fn @f
  layout l0 size 8 align 2 [0 i32, 4 i32]
  sig (i64, l0) -> i64
  ref p1 8 noalias
  slot s0 size 8 align 3
b0(v0: i64, v1: ptr):
  v2 = slotaddr s0
  v3 = iconst.i64 0
  v4 = icmp.ne v0, v3
  br v4, b2, b1
b1:
  v5 = load.i32 v1 align 2
  v6 = load.i32 v1+4 align 2
  v7 = add.i32 v5, v6
  v8 = zext.i64 v7
  jmp b3(v8)
b2:
  jmp b3(v0)
b3(v9: i64):
  v10 = load.i64 v1 align 2
  call @make_tmp(v2) : (ptr) -> void
  call @use_span(v10) : (i64) -> void
  ret v9
)";
    let (_, after) = optimized_copying(lir, 8);
    let mut fs = Vector::<u32>::new();
    fs.push(after.find_symbol("f"));
    fs.push(after.find_symbol("make_tmp"));
    let ds = Vector::<u32>::new();
    let targets: [(str, str); 2] = [("windows", "x86_64"), ("linux", "aarch64")];
    for t in targets {
        let mut obj = Vector::<u8>::new();
        let mut why = String::new();
        assert(
            nat::object(
                &after,
                tgt::axis_index(t.0, false),
                tgt::axis_index(t.1, true),
                &fs,
                &ds,
                "",
                &mut obj,
                &mut why,
            ),
            why.as_str(),
        );
    }
}

// Partial SROA promotes disjoint clean byte ranges of a non-escaping slot even when another disjoint
// range of the same slot has a volatile access that must remain in memory.
@test
fn partial_sroa_promotes_clean_disjoint_field_around_volatile() {
    let lir = M"(lir ptr 8
sym @f fn global
fn @f
  sig (i64, i64) -> i64
  slot s0 size 16 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  store v0, v2 align 3
  store v1, v2+8 align 3 volatile
  v3 = load.i64 v2 align 3
  v4 = load.i64 v2+8 align 3 volatile
  v5 = add.i64 v3, v4
  ret v5
)";
    let (_before, after) = optimized(lir);
    let b = &after.bodies[0];
    let mut non_vol_loads: u32 = 0;
    let mut vol_loads: u32 = 0;
    for i in 0..b.insts.len() {
        let t = b.insts[i];
        if t.op == O_LOAD {
            if (t.aux & MEM_VOLATILE) != 0 {
                vol_loads += 1;
            } else {
                non_vol_loads += 1;
            }
        }
    }
    assert_eq(non_vol_loads, 0);
    assert_eq(vol_loads, 1);
}

// `Promoter::fill_gaps` must cover uncovered bytes of `rret` aggregate-return slots (including when a body
// has no `memcpy`), otherwise overlapping loads of different widths (e.g. an `i8` tag load and an `i64`
// chunk copy on a 16-byte `Option<String>` on `ptr 4`) are both marked `W_SPANS` and silently evaluate to 0.
@test
fn rret_overlapping_loads_preserve_all_chunk_bytes() {
    let lir = M"(lir ptr 4
sym @make_opt fn local noinline
sym @caller fn global
fn @make_opt
  layout l0 size 16 align 2 [0 i8, 4 i32, 8 i32, 12 i32]
  sig (i8) -> l0
b0(v0: i8, v1: ptr):
  v2 = iconst.i8 0
  v3 = iconst.i32 287454020
  v4 = iconst.i32 1432778632
  v5 = iconst.i32 -1716864052
  store v0, v1 align 0
  store v3, v1+4 align 2
  store v4, v1+8 align 2
  store v5, v1+12 align 2
  ret
fn @caller
  layout l0 size 16 align 2 [0 i8, 4 i32, 8 i32, 12 i32]
  sig (i8) -> i64
  slot s0 size 16 align 2
  slot s1 size 16 align 2
b0(v0: i8):
  v1 = slotaddr s0
  v2 = slotaddr s1
  call @make_opt(v0, v1) : (i8) -> l0
  v3 = iconst.i8 0
  v4 = load.i8 v1 align 0
  v5 = icmp.eq v4, v3
  br v5, b1, b2
b1:
  v6 = load.i64 v1 align 0
  v7 = load.i64 v1+8 align 0
  store v6, v2 align 0
  store v7, v2+8 align 0
  v8 = load.i32 v2+4 align 2
  v9 = load.i32 v2+8 align 2
  v10 = zext.i64 v8
  v11 = zext.i64 v9
  v12 = iconst.i64 32
  v13 = shl.i64 v11, v12
  v14 = or.i64 v10, v13
  ret v14
b2:
  v15 = iconst.i64 0
  ret v15
)";
    let (before, after) = optimized(lir);
    let mut e0 = leval::Eval::new(&before);
    let mut e1 = leval::Eval::new(&after);
    let args0: [u64; 1] = [0];
    let args1: [u64; 1] = [1];
    let r0 = e0.run(before.find_symbol("caller"), args0[0..1]);
    let r1 = e1.run(after.find_symbol("caller"), args0[0..1]);
    assert_eq(r0.kind, leval::EV_OK);
    assert_eq(r1.kind, leval::EV_OK);
    assert_eq(r1.value, 0x5566778811223344u64);
    assert_eq(r0.value, r1.value);
    let n0 = e0.run(before.find_symbol("caller"), args1[0..1]);
    let n1 = e1.run(after.find_symbol("caller"), args1[0..1]);
    assert_eq(n0.kind, leval::EV_OK);
    assert_eq(n1.kind, leval::EV_OK);
    assert_eq(n1.value, 0u64);
}

// `const_int` in `lir::promote` must sign-extend narrow `O_ICONST` values (`i32` on `ptr 4`), otherwise a
// negative `i32` `ptradd` index (`-1` = `0xFFFFFFFF`) is treated as `+4294967295`.
@test
fn promote_negative_i32_ptradd_index_preserves_slot_store() {
    let lir = M"(lir ptr 4
sym @f fn global
fn @f
  sig (i32) -> i32
  slot s0 size 16 align 2
b0(v0: i32):
  v1 = slotaddr s0
  v2 = iconst.i32 7
  store v2, v1+4 align 2
  v3 = ptradd v1+8 inbounds
  v4 = iconst.i32 -1
  v5 = ptradd v3, v4 * 4 inbounds
  store v0, v5 align 2
  v6 = load.i32 v1+4 align 2
  ret v6
)";
    let (before, after) = optimized(lir);
    let mut e0 = leval::Eval::new(&before);
    let mut e1 = leval::Eval::new(&after);
    let args: [u64; 1] = [42];
    let r0 = e0.run(before.find_symbol("f"), args[0..1]);
    let r1 = e1.run(after.find_symbol("f"), args[0..1]);
    assert_eq(r0.kind, leval::EV_OK);
    assert_eq(r1.kind, leval::EV_OK);
    assert_eq(r0.value, 42u64);
    assert_eq(r1.value, 42u64);
}

@test
fn select_slot_store_and_load_promote_to_ssa() {
    // A `store`/`load` through `select(cond, &s0, &s1)` on non-escaping local slots (as emitted for
    // binary-search `if cond { lo = mid } else { hi = mid }`) must split and promote both slots to
    // SSA registers with zero remaining `load`/`store` instructions.
    let src = M"(lir ptr 8
sym @bsearch_step fn global
fn @bsearch_step
  sig (i64, i64, i64, i8) -> i64
  slot s0 size 8 align 3
  slot s1 size 8 align 3
b0(v0: i64, v1: i64, v2: i64, v3: i8):
  v4 = slotaddr s0
  v5 = slotaddr s1
  store v0, v4 align 3
  store v1, v5 align 3
  v6 = select.ptr v3, v4, v5
  store v2, v6 align 3
  v7 = select.ptr v3, v5, v4
  v8 = load.i64 v7 align 3
  v9 = load.i64 v4 align 3
  v10 = load.i64 v5 align 3
  v11 = add.i64 v9, v10
  v12 = add.i64 v11, v8
  ret v12
)";
    let (before, after) = optimized(src);
    for c in 0u64..2 {
        let a: [u64; 4] = [10, 20, 7, c];
        let want: u64 = if c != 0 {
            7 + 20 + 20
        } else {
            10 + 7 + 10
        };
        same_result(&before, &after, "bsearch_step", a[0..4], want);
    }
    let txt = text_of(&after, "bsearch_step");
    assert(!txt.as_str().contains("store"), txt.as_str());
    assert(!txt.as_str().contains("load."), txt.as_str());
}

@test
fn forward_tail_enum_result_option_and_guards() {
    let src = M"(lir ptr 8
sym @leaf_res fn global
sym @leaf_opt fn global
sym @leaf_big fn global
sym @leaf_ptr fn global
sym @drop_hook fn global
sym @fwd_res_try fn global
sym @fwd_opt_try fn global
sym @fwd_big_try fn global
sym @fwd_scalar_opt fn global
sym @neg_swap_tags fn global
sym @neg_mod_err fn global
sym @neg_drop_before_ret fn global

fn @fwd_res_try
  layout l0 size 16 align 3 [0 i8, 8 i64]
  sig (i64) -> l0
  slot s0 size 16 align 3
b0(v0: i64, v1: ptr):
  v2 = slotaddr s0
  v3 = iconst.i8 0
  v4 = iconst.i8 1
  call @leaf_res(v0, v2) : (i64) -> l0
  v5 = load.i8 v2 align 0 range 1
  v6 = icmp.eq v5, v3
  br v6, b1, b2
b1:
  v7 = load.i64 v2+8 align 3
  store v3, v1 align 0
  store v7, v1+8 align 3
  ret
b2:
  v8 = load.i64 v2+8 align 3
  store v4, v1 align 0
  store v8, v1+8 align 3
  ret

fn @fwd_opt_try
  layout l0 size 16 align 3 [0 i8, 8 i64]
  sig (i64) -> l0
  slot s0 size 16 align 3
b0(v0: i64, v1: ptr):
  v2 = slotaddr s0
  v3 = iconst.i8 0
  v4 = iconst.i8 1
  call @leaf_opt(v0, v2) : (i64) -> l0
  v5 = load.i8 v2 align 0 range 1
  v6 = icmp.eq v5, v3
  br v6, b1, b2
b1:
  v7 = load.i64 v2+8 align 3
  store v3, v1 align 0
  store v7, v1+8 align 3
  ret
b2:
  store v4, v1 align 0
  ret

fn @fwd_big_try
  layout l0 size 40 align 3 [0 i8, 8 i64, 16 i64, 24 i64, 32 i64]
  sig (i64) -> l0
  slot s0 size 32 align 3
  slot s1 size 40 align 3
b0(v0: i64, v1: ptr):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = iconst.i8 0
  v5 = iconst.i8 1
  v6 = iconst.i64 32
  call @leaf_big(v0, v3) : (i64) -> l0
  v7 = load.i8 v3 align 0 range 1
  v8 = icmp.eq v7, v4
  br v8, b1, b2
b1:
  v9 = ptradd v3+8 inbounds
  memcpy v2, v9, v6
  store v4, v1 align 0
  v10 = ptradd v1+8 inbounds
  memcpy v10, v2, v6
  ret
b2:
  store v5, v1 align 0
  v11 = load.i64 v3+8 align 3
  store v11, v1+8 align 3
  ret

fn @fwd_scalar_opt
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = call.i64 @leaf_ptr(v0) : (i64) -> i64
  v3 = icmp.eq v2, v1
  br v3, b1, b2
b1:
  ret v1
b2:
  ret v2

fn @neg_swap_tags
  layout l0 size 16 align 3 [0 i8, 8 i64]
  sig (i64) -> l0
  slot s0 size 16 align 3
b0(v0: i64, v1: ptr):
  v2 = slotaddr s0
  v3 = iconst.i8 0
  v4 = iconst.i8 1
  call @leaf_res(v0, v2) : (i64) -> l0
  v5 = load.i8 v2 align 0 range 1
  v6 = icmp.eq v5, v3
  br v6, b1, b2
b1:
  v7 = load.i64 v2+8 align 3
  store v4, v1 align 0
  store v7, v1+8 align 3
  ret
b2:
  v8 = load.i64 v2+8 align 3
  store v3, v1 align 0
  store v8, v1+8 align 3
  ret

fn @neg_mod_err
  layout l0 size 16 align 3 [0 i8, 8 i64]
  sig (i64) -> l0
  slot s0 size 16 align 3
b0(v0: i64, v1: ptr):
  v2 = slotaddr s0
  v3 = iconst.i8 0
  v4 = iconst.i8 1
  v5 = iconst.i64 1
  call @leaf_res(v0, v2) : (i64) -> l0
  v6 = load.i8 v2 align 0 range 1
  v7 = icmp.eq v6, v3
  br v7, b1, b2
b1:
  v8 = load.i64 v2+8 align 3
  store v3, v1 align 0
  store v8, v1+8 align 3
  ret
b2:
  v9 = load.i64 v2+8 align 3
  v10 = add.i64 v9, v5
  store v4, v1 align 0
  store v10, v1+8 align 3
  ret

fn @neg_drop_before_ret
  layout l0 size 16 align 3 [0 i8, 8 i64]
  sig (i64) -> l0
  slot s0 size 16 align 3
b0(v0: i64, v1: ptr):
  v2 = slotaddr s0
  v3 = iconst.i8 0
  v4 = iconst.i8 1
  call @leaf_res(v0, v2) : (i64) -> l0
  v5 = load.i8 v2 align 0 range 1
  v6 = icmp.eq v5, v3
  br v6, b1, b2
b1:
  v7 = load.i64 v2+8 align 3
  store v3, v1 align 0
  store v7, v1+8 align 3
  ret
b2:
  call @drop_hook() : () -> void
  v8 = load.i64 v2+8 align 3
  store v4, v1 align 0
  store v8, v1+8 align 3
  ret
)";
    let mut err = String::new();
    let p_opt = lparse::parse(src, &mut err);
    assert(p_opt.is_some(), err.as_str());
    let mut pa = p_opt.unwrap();
    let none = Vector::<bool>::new();
    let bu = lu::Budgets {
        peel: 0,
        partial: 0,
        version: 0,
        version_checks: u32::MAX,
        unswitch: 0,
        rotate: 0,
        vector: 0,
        interleave: 0,
        fin: 0,
    };
    lrun::optimize(&mut pa, &none, lopt::Config { inline: il::SPEED, loops: bu });
    verified(&pa);
    for nm in ["fwd_res_try", "fwd_opt_try", "fwd_big_try", "fwd_scalar_opt"] {
        let t = text_of(&pa, nm);
        assert(!t.contains("slot s0") && !t.contains("br ") && !t.contains("memcpy"), t.as_str());
        assert(t.contains("@leaf_"), t.as_str());
        let s = pa.syms[pa.find_symbol(nm) as usize];
        let b = &pa.bodies[s.def as usize];
        assert(b.blocks.len() == 1 && b.blocks[0].len == 2, t.as_str());
    }
    for nm in ["neg_swap_tags", "neg_mod_err", "neg_drop_before_ret"] {
        let t = text_of(&pa, nm);
        assert(t.contains("slot s0"), t.as_str());
    }
}

@test
fn emplace_large_aggregate_dest_field_and_buf() {
    let src = M"(lir ptr 8
sym @make_64 fn global
sym @make_48 fn global
sym @set_big_field fn global
sym @push_big_buf fn global
sym @neg_small_48 fn global
sym @neg_alias_read fn global
sym @neg_panic_mid fn global
sym @neg_no_noalias fn global

fn @make_64
  layout l0 size 64 align 3 [0 i64, 8 i64, 16 i64, 24 i64, 32 i64, 40 i64, 48 i64, 56 i64]
  sig (i64) -> l0
b0(v0: i64, v1: ptr):
  store v0, v1 align 3
  store v0, v1+8 align 3
  store v0, v1+16 align 3
  store v0, v1+24 align 3
  store v0, v1+32 align 3
  store v0, v1+40 align 3
  store v0, v1+48 align 3
  store v0, v1+56 align 3
  ret

fn @make_48
  layout l0 size 48 align 3 [0 i64, 8 i64, 16 i64, 24 i64, 32 i64, 40 i64]
  sig (i64) -> l0
b0(v0: i64, v1: ptr):
  store v0, v1 align 3
  store v0, v1+8 align 3
  store v0, v1+16 align 3
  store v0, v1+24 align 3
  store v0, v1+32 align 3
  store v0, v1+40 align 3
  ret

fn @set_big_field
  layout l0 size 64 align 3 [0 i64, 8 i64, 16 i64, 24 i64, 32 i64, 40 i64, 48 i64, 56 i64]
  sig (ptr, i64) -> void
  ref p0 128 noalias
  slot s0 size 64 align 3
b0(v0: ptr, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 64
  call @make_64(v1, v2) : (i64) -> l0
  v4 = ptradd v0+16
  memcpy v4, v2, v3
  ret

fn @push_big_buf
  layout l0 size 64 align 3 [0 i64, 8 i64, 16 i64, 24 i64, 32 i64, 40 i64, 48 i64, 56 i64]
  sig (ptr, i64, i64) -> void
  ref p0 24 noalias
  owned p0 0
  slot s0 size 64 align 3
b0(v0: ptr, v1: i64, v2: i64):
  v3 = slotaddr s0
  v4 = iconst.i64 64
  v5 = load.ptr v0 align 3
  v6 = ptradd v5, v1 * 64
  call @make_64(v2, v3) : (i64) -> l0
  memcpy v6, v3, v4
  ret

fn @neg_small_48
  layout l0 size 48 align 3 [0 i64, 8 i64, 16 i64, 24 i64, 32 i64, 40 i64]
  sig (ptr, i64) -> void
  ref p0 128 noalias
  slot s0 size 48 align 3
b0(v0: ptr, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 48
  call @make_48(v1, v2) : (i64) -> l0
  v4 = ptradd v0+16
  memcpy v4, v2, v3
  ret

fn @neg_alias_read
  layout l0 size 64 align 3 [0 i64, 8 i64, 16 i64, 24 i64, 32 i64, 40 i64, 48 i64, 56 i64]
  sig (ptr, i64) -> i64
  ref p0 128 noalias
  slot s0 size 64 align 3
b0(v0: ptr, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 64
  call @make_64(v1, v2) : (i64) -> l0
  v4 = load.i64 v0+16 align 3
  store v4, v2+8 align 3
  v5 = ptradd v0+16
  memcpy v5, v2, v3
  ret v4

fn @neg_panic_mid
  layout l0 size 64 align 3 [0 i64, 8 i64, 16 i64, 24 i64, 32 i64, 40 i64, 48 i64, 56 i64]
  sig (ptr, i64) -> void
  ref p0 128 noalias
  slot s0 size 64 align 3
b0(v0: ptr, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 64
  v4 = iconst.i64 0
  call @make_64(v1, v2) : (i64) -> l0
  v5 = icmp.eq v1, v4
  br v5, b1, b2
b1: cold
  panic "boom"
b2:
  v6 = ptradd v0+16
  memcpy v6, v2, v3
  ret

fn @neg_no_noalias
  layout l0 size 64 align 3 [0 i64, 8 i64, 16 i64, 24 i64, 32 i64, 40 i64, 48 i64, 56 i64]
  sig (ptr, i64) -> void
  slot s0 size 64 align 3
b0(v0: ptr, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 64
  call @make_64(v1, v2) : (i64) -> l0
  v4 = ptradd v0+16
  memcpy v4, v2, v3
  ret
)";
    let mut err = String::new();
    let p_opt = lparse::parse(src, &mut err);
    assert(p_opt.is_some(), err.as_str());
    let mut pa = p_opt.unwrap();
    let none = Vector::<bool>::new();
    let bu = lu::Budgets {
        peel: 0,
        partial: 0,
        version: 0,
        version_checks: u32::MAX,
        unswitch: 0,
        rotate: 0,
        vector: 0,
        interleave: 0,
        fin: 0,
    };
    lrun::optimize(&mut pa, &none, lopt::Config { inline: il::NONE_INLINES, loops: bu });
    verified(&pa);
    for nm in ["set_big_field", "push_big_buf"] {
        let t = text_of(&pa, nm);
        assert(!t.contains("slot s0") && !t.contains("memcpy"), t.as_str());
    }
    for nm in ["neg_small_48", "neg_alias_read", "neg_panic_mid", "neg_no_noalias"] {
        let t = text_of(&pa, nm);
        assert(t.contains("slot s0") && t.contains("memcpy"), t.as_str());
    }
}

@test
fn agg_slot_copy_coalescing_and_select_nonescape() {
    // A generic 24-byte struct copied word-by-word to a temporary slot around a non-escaping
    // `&mut` call whose body passes a `select`-chosen pointer to an extern `esc == 0` callee
    // (`snprintf`) must keep the parameter non-escaping and coalesce the temp-slot round-trip.
    let src = M"(lir ptr 8
sym @snprintf fn global
sym @bump fn global
sym @use_struct fn global
fn @bump
  sig (ptr, i64, ptr) -> void
b0(v0: ptr, v1: i64, v2: ptr):
  v3 = load.i64 v0 align 3
  v4 = add.i64 v3, v1
  store v4, v0 align 3
  v5 = iconst.i64 0
  v6 = icmp.sgt v1, v5
  v7 = select.ptr v6, v0, v2
  v8 = iconst.i64 8
  v9 = call.i32 @snprintf(v7, v8, v2) : (ptr, i64, ptr) -> i32
  ret
fn @use_struct
  sig (i64, ptr) -> i64
  slot s0 size 24 align 3
  slot s1 size 24 align 3
b0(v0: i64, v1: ptr):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = iconst.i64 10
  v5 = iconst.i64 20
  v6 = iconst.i64 30
  store v4, v2 align 3
  store v5, v2+8 align 3
  store v6, v2+16 align 3
  v7 = load.i64 v2 align 3
  v8 = load.i64 v2+8 align 3
  v9 = load.i64 v2+16 align 3
  store v7, v3 align 3
  store v8, v3+8 align 3
  store v9, v3+16 align 3
  call @bump(v3, v0, v1) : (ptr, i64, ptr) -> void
  v10 = load.i64 v3 align 3
  v11 = load.i64 v3+8 align 3
  v12 = load.i64 v3+16 align 3
  store v10, v2 align 3
  store v11, v2+8 align 3
  store v12, v2+16 align 3
  v13 = load.i64 v2 align 3
  v14 = load.i64 v2+8 align 3
  v15 = add.i64 v13, v14
  ret v15
)";
    let bu = lu::Budgets {
        peel: 0,
        partial: 0,
        version: 0,
        version_checks: u32::MAX,
        unswitch: 0,
        rotate: 0,
        vector: 0,
        interleave: 0,
        fin: 0,
    };
    let (_, after) = optimized_cfg(src, 0, false, il::NONE_INLINES, bu);
    let bs = after.find_symbol("bump");
    assert_eq(after.syms[bs as usize].esc & 1u64, 0u64);
    let tu = text_of(&after, "use_struct");
    assert(!tu.contains("slot s1"), tu.as_str());
}

@test
fn result_into_respects_gvn_replaced_slotaddr_uses() {
    // When a duplicate `slotaddr s0` is GVN-replaced during `Opt::walk`, `Opt::result_into`
    // must resolve `self.val(use)` so a later call using the duplicate `slotaddr` still blocks
    // redirecting `@make`'s `sret` away from `s0`.
    let src = M"(lir ptr 8
sym @make fn global noinline
sym @read_sum fn global noinline
sym @caller fn global
fn @make
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i64]
  sig (i64) -> l0
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 1
  v3 = add.i64 v0, v2
  v4 = iconst.i64 2
  v5 = add.i64 v0, v4
  store v0, v1 align 3
  store v3, v1+8 align 3
  store v5, v1+16 align 3
  ret
fn @read_sum
  sig (ptr, ptr) -> i64
b0(v0: ptr, v1: ptr):
  v2 = load.i64 v0 align 3
  v3 = load.i64 v1 align 3
  v4 = load.i64 v1+8 align 3
  v5 = add.i64 v2, v3
  v6 = add.i64 v5, v4
  ret v6
fn @caller
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i64]
  sig (i64) -> i64
  slot s0 size 24 align 3
  slot s1 size 24 align 3
b0(v0: i64):
  v1 = slotaddr s0
  call @make(v0, v1) : (i64) -> l0
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = iconst.i64 24
  memcpy v3, v1, v4
  v5 = iconst.i64 100
  store v5, v3 align 3
  v6 = call.i64 @read_sum(v3, v2) : (ptr, ptr) -> i64
  ret v6
)";
    let bu = lu::Budgets {
        peel: 0,
        partial: 0,
        version: 0,
        version_checks: u32::MAX,
        unswitch: 0,
        rotate: 0,
        vector: 0,
        interleave: 0,
        fin: 0,
    };
    let (before, after) = optimized_cfg(src, 0, false, il::NONE_INLINES, bu);
    let x: []u64 = [7];
    same_result(&before, &after, "caller", x, 115);
}

@test
fn test_ptr32_packed_store_and_const_slot_fold() {
    // On 32-bit targets (WASM), an 8-byte `{ ptr, len }` struct stored as a packed `i64` must
    // forward `load.ptr` directly to `symaddr` without leaving `.constN` globals or `load.ptr`.
    let src = M"(lir ptr 4
sym @msg data global
data @msg size 6 align 0 ro bytes 68656c6c6f00
sym @sink fn global
sym @caller fn global
fn @caller
  sig () -> void
  slot s0 size 8 align 2
b0:
  v0 = slotaddr s0
  v1 = symaddr @msg
  v2 = ptrtoint.i32 v1
  v3 = zext.i64 v2
  v4 = iconst.i64 21474836480
  v5 = or.i64 v3, v4
  store v5, v0 align 2
  v6 = load.ptr v0 align 2
  v7 = load.i32 v0+4 align 2
  call @sink(v6, v7) : (ptr, i32) -> void
  ret
)";
    let bu = lu::Budgets {
        peel: 0,
        partial: 0,
        version: 0,
        version_checks: u32::MAX,
        unswitch: 0,
        rotate: 0,
        vector: 0,
        interleave: 0,
        fin: 0,
    };
    let (_, after) = optimized_cfg(src, 0, false, il::NONE_INLINES, bu);
    let b = &after.bodies[after.syms[after.find_symbol("caller") as usize].def as usize];
    for i in 0..b.insts.len() {
        assert(b.insts[i].op != O_LOAD, "32-bit packed ptr load must fold away");
    }
    for s in 0..after.syms.len() {
        let nm = after.spell(after.syms[s].name);
        assert(!nm.contains(".const"), "must not emit dead .constN global");
    }
}
