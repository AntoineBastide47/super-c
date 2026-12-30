// LIR optimizer tests for alias analysis, escape analysis, and heap opts.
import tests::codegen::lir_opt_test::helpers as *;
import lir::ir as *;
import lir::eval as leval;
import tests::harness as h;

// A C library allocation writes no memory the program reads but `errno`: a load of a place stored before
// it reads the stored value, and the fresh block's stores touch no other place. A place moves to a new
// memory state only along its own type's tag (and the untagged accesses'): a pointer field read before
// two allocations, stored between them, then a store of another pointer field, reads the new pointer. A
// `_aligned_free` the package defines is any other call.
@test
fn an_allocation_writes_no_place_the_program_reads() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @malloc fn global
sym @abort fn global
sym @_aligned_free fn global noinline
sym @past fn global noinline
sym @pdrive fn global
sym @swap fn global noinline
sym @drive fn global
sym @wipe fn global
fn @_aligned_free
  sig (ptr) -> void
b0(v0: ptr):
  v1 = iconst.i64 0
  store v1, v0 align 3 tbaa 4
  ret
fn @past
  sig (ptr, i64) -> i64
  ref p0 8 noalias
b0(v0: ptr, v1: i64):
  store v1, v0 align 3 tbaa 4
  v2 = iconst.i64 16
  v3 = call.ptr @malloc(v2) : (i64) -> ptr
  v4 = iconst.i64 9
  store v4, v3 align 3 tbaa 4
  v5 = load.i64 v0 align 3 tbaa 4
  v6 = load.i64 v3 align 3 tbaa 4
  v7 = add.i64 v5, v6
  ret v7
fn @pdrive
  sig (i64) -> i64
  slot s0 size 8 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = call.i64 @past(v1, v0) : (ptr, i64) -> i64
  ret v2
fn @swap
  sig (ptr) -> i64
  ref p0 32 noalias
b0(v0: ptr):
  v1 = iconst.i64 16
  v2 = load.ptr v0 align 3 tbaa 8
  v3 = load.ptr v0+8 align 3 tbaa 8
  v4 = load.ptr v0+16 align 3 tbaa 8
  v5 = load.i32 v0+28 align 2 tbaa 3
  v6 = call.ptr @malloc(v1) : (i64) -> ptr
  v7 = iconst.ptr 0
  v8 = icmp.eq v6, v7
  br v8, b1, b2
b1:
  call @abort() : () -> void
  unreachable
b2:
  store v6, v0 align 3 tbaa 8
  v9 = call.ptr @malloc(v1) : (i64) -> ptr
  v10 = icmp.eq v9, v7
  br v10, b3, b4
b3:
  call @abort() : () -> void
  unreachable
b4:
  store v9, v0+8 align 3 tbaa 8
  v11 = call.ptr @malloc(v1) : (i64) -> ptr
  v12 = icmp.eq v11, v7
  br v12, b5, b6
b5:
  call @abort() : () -> void
  unreachable
b6:
  store v11, v0+16 align 3 tbaa 8
  v13 = iconst.i8 0
  memset v11, v13, v1
  v14 = iconst.i32 16
  store v14, v0+28 align 2 tbaa 3
  v15 = iconst.i32 0
  store v15, v0+24 align 2 tbaa 3
  v16 = load.ptr v0 align 3 tbaa 8
  v17 = load.ptr v0+16 align 3 tbaa 8
  v18 = icmp.eq v16, v6
  v19 = icmp.eq v17, v11
  v20 = and.i8 v18, v19
  v21 = icmp.ne v16, v2
  v22 = and.i8 v20, v21
  v23 = zext.i64 v22
  ret v23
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
  v2 = call.i64 @swap(v0) : (ptr) -> i64
  ret v2
fn @wipe
  sig (i64) -> i64
  slot s0 size 8 align 3
b0(v0: i64):
  v1 = slotaddr s0
  store v0, v1 align 3 tbaa 4
  call @_aligned_free(v1) : (ptr) -> void
  v2 = load.i64 v1 align 3 tbaa 4
  ret v2
)",
    );
    let p = text_of(&a, "past");
    assert(!p.contains("load"), p.as_str());
    let x: []u64 = [7];
    same_result(&b, &a, "pdrive", x, 16);
    let none: []u64 = [];
    same_result(&b, &a, "drive", none, 1);
    same_result(&b, &a, "wipe", x, 0);
}

// A place moves to a new memory state only along its own type's tag and the untagged accesses': a map's
// rehash (as the wasm compiler's walk receives it) reads its key array's pointer after storing the new one
// between allocations and loads of an `i32` (tag 3, as `errno`'s and the map's sizes are), and the new
// entries go to the new arrays.
@test
fn a_rehash_reads_the_arrays_it_stored() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @sc_lk_malloc fn global
sym @sc_lk_aligned_alloc fn global
sym @sc_lk_free fn global
sym @sc_lk_aligned_free fn global
sym @abort fn global
sym @MALLOC_ALIGN data global
sym @rehash fn global noinline
sym @drive fn global
fn @rehash
  sig (ptr, i32) -> void
  ref p0 32 noalias
  slot s0 size 8 align 3
  slot s1 size 8 align 3
b0(v0: ptr, v1: i32):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = iconst.i32 8
  v5 = symaddr @MALLOC_ALIGN
  v6 = iconst.i32 0
  v7 = iconst.i32 1
  v8 = iconst.i8 0
  v9 = iconst.i8 1
  v10 = iconst.i64 0
  v11 = iconst.i64 32
  v12 = load.ptr v0 align 3 tbaa 8
  store v12, v2 align 3 tbaa 8
  v13 = load.ptr v0+8 align 3 tbaa 8
  v14 = load.ptr v0+16 align 3 tbaa 8
  v15 = load.i32 v0+28 align 2 tbaa 3
  v16 = mul.i32 v1, v4
  v17 = load.i32 v5 align 2 tbaa 3
  v18 = icmp.ugt v4, v17
  br v18, b2, b1
b1:
  v19 = call.ptr @sc_lk_malloc(v16) : (i32) -> ptr
  jmp b3(v19)
b2:
  v20 = call.ptr @sc_lk_aligned_alloc(v16, v4) : (i32, i32) -> ptr
  jmp b3(v20)
b3(v21: ptr):
  v22 = sext.i64 v6
  v23 = inttoptr.ptr v22
  v24 = icmp.eq v21, v23
  br v24, b4, b5
b4:
  call @abort() : () -> void
  unreachable
b5:
  store v21, v0 align 3 tbaa 8
  v25 = mul.i32 v1, v4
  v26 = load.i32 v5 align 2 tbaa 3
  v27 = icmp.ugt v4, v26
  br v27, b7, b6
b6:
  v28 = call.ptr @sc_lk_malloc(v25) : (i32) -> ptr
  jmp b8(v28)
b7:
  v29 = call.ptr @sc_lk_aligned_alloc(v25, v4) : (i32, i32) -> ptr
  jmp b8(v29)
b8(v30: ptr):
  v31 = sext.i64 v6
  v32 = inttoptr.ptr v31
  v33 = icmp.eq v30, v32
  br v33, b9, b10
b9:
  call @abort() : () -> void
  unreachable
b10:
  store v30, v0+8 align 3 tbaa 8
  v34 = load.i32 v5 align 2 tbaa 3
  v35 = icmp.ugt v7, v34
  br v35, b12, b11
b11:
  v36 = call.ptr @sc_lk_malloc(v1) : (i32) -> ptr
  jmp b13(v36)
b12:
  v37 = call.ptr @sc_lk_aligned_alloc(v1, v7) : (i32, i32) -> ptr
  jmp b13(v37)
b13(v38: ptr):
  v39 = sext.i64 v6
  v40 = inttoptr.ptr v39
  v41 = icmp.eq v38, v40
  br v41, b14, b15
b14:
  call @abort() : () -> void
  unreachable
b15:
  store v38, v0+16 align 3 tbaa 8
  v42 = load.ptr v0+16 align 3 tbaa 8
  memset v42, v8, v1
  store v1, v0+28 align 2 tbaa 3
  store v6, v0+24 align 2 tbaa 3
  jmp b16(v6)
b16(v43: i32):
  v44 = icmp.ult v43, v15
  br v44, b28, b17
b17:
  v45 = icmp.ugt v15, v6
  br v45, b18, b27
b18:
  v46 = load.ptr v2 align 3 tbaa 8
  v47 = load.i32 v5 align 2 tbaa 3
  v48 = icmp.ugt v4, v47
  br v48, b20, b19
b19:
  call @sc_lk_free(v46) : (ptr) -> void
  jmp b21
b20:
  call @sc_lk_aligned_free(v46) : (ptr) -> void
  jmp b21
b21:
  v49 = load.i32 v5 align 2 tbaa 3
  v50 = icmp.ugt v4, v49
  br v50, b23, b22
b22:
  call @sc_lk_free(v13) : (ptr) -> void
  jmp b24
b23:
  call @sc_lk_aligned_free(v13) : (ptr) -> void
  jmp b24
b24:
  v51 = load.i32 v5 align 2 tbaa 3
  v52 = icmp.ugt v7, v51
  br v52, b26, b25
b25:
  call @sc_lk_free(v14) : (ptr) -> void
  jmp b27
b26:
  call @sc_lk_aligned_free(v14) : (ptr) -> void
  jmp b27
b27:
  ret
b28:
  v53 = sext.i64 v43
  v54 = ptradd v14, v53 * 1
  v55 = load.i8 v54 align 0
  v56 = icmp.eq v55, v9
  br v56, b29, b36
b29:
  v57 = load.ptr v2 align 3 tbaa 8
  v58 = sext.i64 v43
  v59 = ptradd v57, v58 * 8
  store v10, v3 align 3
  jmp b30(v59, v3)
b30(v60: ptr, v61: ptr):
  v62 = iconst.i64 32
  v63 = iconst.i64 -7046029254386353131
  v64 = load.i64 v60 align 3 tbaa 4
  v65 = load.i64 v61 align 3 tbaa 4
  v66 = xor.i64 v65, v64
  v67 = lshr.i64 v66, v62
  v68 = xor.i64 v66, v67
  v69 = mul.i64 v68, v63
  store v69, v61 align 3 tbaa 4
  jmp b31
b31:
  v70 = load.i64 v3 align 3 tbaa 4
  v71 = lshr.i64 v70, v11
  v72 = load.i64 v3 align 3 tbaa 4
  v73 = xor.i64 v72, v71
  v74 = trunc.i32 v73
  v75 = load.i32 v0+28 align 2 tbaa 3
  v76 = sub.i32 v75, v7
  v77 = and.i32 v74, v76
  jmp b32(v77)
b32(v78: i32):
  v79 = load.ptr v0+16 align 3 tbaa 8
  v80 = sext.i64 v78
  v81 = ptradd v79, v80 * 1
  v82 = load.i8 v81 align 0
  v83 = icmp.ne v82, v8
  br v83, b33, b35
b33:
  v84 = load.ptr v0 align 3 tbaa 8
  v85 = sext.i64 v78
  v86 = ptradd v84, v85 * 8
  v87 = load.i64 v86 align 3 tbaa 4
  v88 = load.i64 v59 align 3 tbaa 4
  v89 = icmp.eq v87, v88
  br v89, b35, b34
b34:
  v90 = add.i32 v78, v7
  v91 = load.i32 v0+28 align 2 tbaa 3
  v92 = icmp.uge v90, v91
  br v92, b32(v6), b32(v90)
b35:
  v93 = load.ptr v2 align 3 tbaa 8
  v94 = sext.i64 v43
  v95 = ptradd v93, v94 * 8
  v96 = load.i64 v95 align 3 tbaa 4
  v97 = load.ptr v0 align 3 tbaa 8
  v98 = sext.i64 v78
  v99 = ptradd v97, v98 * 8
  store v96, v99 align 3 tbaa 4
  v100 = sext.i64 v43
  v101 = ptradd v13, v100 * 8
  v102 = load.i64 v101 align 3 tbaa 4
  v103 = load.ptr v0+8 align 3 tbaa 8
  v104 = sext.i64 v78
  v105 = ptradd v103, v104 * 8
  store v102, v105 align 3 tbaa 4
  v106 = load.ptr v0+16 align 3 tbaa 8
  v107 = sext.i64 v78
  v108 = ptradd v106, v107 * 1
  store v9, v108 align 0
  v109 = load.i32 v0+24 align 2 tbaa 3
  v110 = add.i32 v109, v7
  store v110, v0+24 align 2 tbaa 3
  jmp b36
b36:
  v111 = add.i32 v43, v7
  jmp b16(v111)
fn @drive
  sig () -> i64
  slot s0 size 32 align 3
b0:
  v0 = slotaddr s0
  v1 = iconst.i64 16
  v2 = iconst.i64 2
  v3 = call.ptr @sc_lk_malloc(v1) : (i64) -> ptr
  v4 = call.ptr @sc_lk_malloc(v1) : (i64) -> ptr
  v5 = call.ptr @sc_lk_malloc(v2) : (i64) -> ptr
  v6 = iconst.i64 5
  v7 = iconst.i64 9
  v8 = iconst.i64 50
  v9 = iconst.i64 90
  v10 = iconst.i8 1
  store v6, v3 align 3
  store v7, v3+8 align 3
  store v8, v4 align 3
  store v9, v4+8 align 3
  store v10, v5 align 0
  store v10, v5+1 align 0
  store v3, v0 align 3
  store v4, v0+8 align 3
  store v5, v0+16 align 3
  v11 = iconst.i32 2
  store v11, v0+24 align 2
  store v11, v0+28 align 2
  v12 = iconst.i32 8
  call @rehash(v0, v12) : (ptr, i32) -> void
  v13 = load.ptr v0 align 3
  v14 = load.ptr v0+8 align 3
  v15 = load.ptr v0+16 align 3
  v16 = iconst.i64 0
  v17 = iconst.i64 1
  v18 = iconst.i64 8
  jmp b1(v16, v16)
b1(v19: i64, v20: i64):
  v21 = icmp.ult v19, v18
  br v21, b2, b5
b2:
  v22 = ptradd v15, v19 * 1
  v23 = load.i8 v22 align 0
  v24 = icmp.ne v23, v10
  br v24, b4(v20), b3
b3:
  v25 = ptradd v13, v19 * 8
  v26 = load.i64 v25 align 3
  v27 = ptradd v14, v19 * 8
  v28 = load.i64 v27 align 3
  v29 = mul.i64 v26, v28
  v30 = add.i64 v20, v29
  jmp b4(v30)
b4(v31: i64):
  v32 = add.i64 v19, v17
  jmp b1(v32, v31)
b5:
  call @sc_lk_free(v13) : (ptr) -> void
  call @sc_lk_free(v14) : (ptr) -> void
  call @sc_lk_free(v15) : (ptr) -> void
  ret v20
data @MALLOC_ALIGN size 4 align 2 ro bytes 10000000
)",
    );
    let none: []u64 = [];
    same_result(&b, &a, "drive", none, 1060);
}

// The address of a thread-local variable is one value until a call that writes memory: the thread may
// change there (a coroutine parks on one thread and resumes on another). Two reads with no such call
// between share it, and a loop without one takes it once, before the loop.
@test
fn a_thread_local_address_is_taken_again_after_a_call() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @park fn global noinline
sym @parks data global
sym @t tls global
sym @both fn global
sym @twice fn global
sym @sum fn global
sym @sump fn global
fn @park
  sig () -> void
b0:
  v0 = symaddr @parks
  v1 = load.i64 v0 align 3
  v2 = iconst.i64 1
  v3 = add.i64 v1, v2
  store v3, v0 align 3
  ret
fn @both
  sig () -> i64
b0:
  v0 = symaddr @t
  v1 = load.i64 v0 align 3
  call @park() : () -> void
  v2 = symaddr @t
  v3 = load.i64 v2 align 3
  v4 = add.i64 v1, v3
  ret v4
fn @twice
  sig () -> i64
b0:
  v0 = symaddr @t
  v1 = load.i64 v0 align 3
  v2 = symaddr @t
  v3 = load.i64 v2 align 3
  v4 = add.i64 v1, v3
  ret v4
fn @sum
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
  v7 = load.i64 v6 align 3
  v8 = symaddr @t
  v9 = load.i64 v8 align 3
  v10 = add.i64 v9, v7
  store v10, v8 align 3
  v11 = add.i64 v4, v3
  jmp b1(v11)
b3:
  ret
fn @sump
  sig (i64) -> void
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  jmp b1(v1)
b1(v3: i64):
  v4 = icmp.ult v3, v0
  br v4, b2, b3
b2:
  v5 = symaddr @t
  v6 = load.i64 v5 align 3
  v7 = add.i64 v6, v2
  store v7, v5 align 3
  call @park() : () -> void
  v8 = add.i64 v3, v2
  jmp b1(v8)
b3:
  ret
data @parks size 8 align 3
data @t size 8 align 3
)",
    );
    let t = text_of(&a, "both");
    assert(count_of(&t, "symaddr @t") == 2, t.as_str());
    let w = text_of(&a, "twice");
    assert(count_of(&w, "symaddr @t") == 1, w.as_str());
    // Before the loop: in the entry block, ahead of its first jump or branch.
    let s = text_of(&a, "sum");
    let head = s.find("\nb1");
    assert(count_of(&s, "symaddr @t") == 1 && s.find("symaddr @t") < head, s.as_str());
    // A loop that calls a function that writes memory takes the address in each iteration.
    let p = text_of(&a, "sump");
    let phead = p.find("\nb1");
    assert(p.find("symaddr @t") > phead, p.as_str());
    let none: []u64 = [];
    same_result(&b, &a, "twice", none, 0);
}

// A slot whose address goes to a call that neither writes through it nor keeps it (`@look`) holds the
// value of its one store after the call and after any other call: the load after them reads that value
// (`@lent`); not when the callee writes through it (`@poke`; `@deep`, through more address arithmetic than
// the effect inference follows) or keeps it (`@keep`).
@test
fn a_slot_a_call_only_reads_keeps_its_value() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @look fn global noinline
sym @poke fn global noinline
sym @deep fn global noinline
sym @keep fn global noinline
sym @lent fn global noinline
sym @poked fn global noinline
sym @deeply fn global noinline
sym @kept fn global noinline
sym @drive fn global
sym @at data global
data @at size 8 align 3
fn @deep
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = ptradd v0+0
  v2 = ptradd v1+0
  v3 = ptradd v2+0
  v4 = ptradd v3+0
  v5 = ptradd v4+0
  v6 = ptradd v5+0
  v7 = ptradd v6+0
  v8 = ptradd v7+0
  v9 = ptradd v8+0
  v10 = iconst.i64 50
  store v10, v9 align 3
  ret v10
fn @deeply
  sig (i64) -> i64
  slot s0 size 8 align 3
b0(v0: i64):
  v1 = slotaddr s0
  store v0, v1 align 3
  v2 = call.i64 @deep(v1) : (ptr) -> i64
  v3 = load.i64 v1 align 3
  v4 = add.i64 v3, v2
  ret v4
fn @look
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i64 v0 align 3
  v2 = iconst.i64 1
  v3 = add.i64 v1, v2
  ret v3
fn @poke
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = iconst.i64 40
  store v1, v0 align 3
  ret v1
fn @keep
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = symaddr @at
  store v0, v1 align 3
  v2 = iconst.i64 1
  ret v2
fn @lent
  sig (i64) -> i64
  slot s0 size 8 align 3
b0(v0: i64):
  v1 = slotaddr s0
  store v0, v1 align 3
  v2 = call.i64 @look(v1) : (ptr) -> i64
  v3 = symaddr @at
  v4 = call.i64 @keep(v3) : (ptr) -> i64
  v5 = load.i64 v1 align 3
  v6 = add.i64 v5, v2
  ret v6
fn @poked
  sig (i64) -> i64
  slot s0 size 8 align 3
b0(v0: i64):
  v1 = slotaddr s0
  store v0, v1 align 3
  v2 = call.i64 @poke(v1) : (ptr) -> i64
  v3 = load.i64 v1 align 3
  v4 = add.i64 v3, v2
  ret v4
fn @kept
  sig (i64) -> i64
  slot s0 size 8 align 3
b0(v0: i64):
  v1 = slotaddr s0
  store v0, v1 align 3
  v2 = call.i64 @keep(v1) : (ptr) -> i64
  v3 = load.i64 v1 align 3
  v4 = add.i64 v3, v2
  ret v4
fn @drive
  sig (i64) -> i64
b0(v0: i64):
  v1 = call.i64 @lent(v0) : (i64) -> i64
  v2 = call.i64 @poked(v0) : (i64) -> i64
  v3 = call.i64 @kept(v0) : (i64) -> i64
  v4 = call.i64 @deeply(v0) : (i64) -> i64
  v5 = add.i64 v1, v2
  v6 = add.i64 v5, v3
  v7 = add.i64 v6, v4
  ret v7
)",
    );
    let l = text_of(&a, "lent");
    assert(count_of(&l, "load") == 0, l.as_str());
    let p = text_of(&a, "poked");
    assert(count_of(&p, "load") == 1, p.as_str());
    let d = text_of(&a, "deeply");
    assert(count_of(&d, "load") == 1, d.as_str());
    let k = text_of(&a, "kept");
    assert(count_of(&k, "load") == 1, k.as_str());
    let x: []u64 = [6];
    same_result(&b, &a, "drive", x, 200);
}

// Type tags (`-fstrict-aliasing`): a tagged load leaves a loop whose only writes have another tag, and
// reads the value a store with its tag wrote across a store of another tag; an untagged store keeps both
// loads where they are.
@test
fn a_tagged_load_passes_stores_of_another_type() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @fill fn global noinline
sym @fwd fn global noinline
sym @fwd_any fn global noinline
sym @drive fn global
fn @fill
  sig (ptr) -> i64
  ref p0 16
b0(v0: ptr):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = fconst.f64 0x4000000000000000
  jmp b1(v1)
b1(v4: i64):
  v5 = load.i64 v0+8 align 3 tbaa 4
  v6 = icmp.ult v4, v5
  br v6, b2, b3
b2:
  v7 = load.ptr v0 align 3 tbaa 8
  v8 = ptradd v7, v4 * 8
  store v3, v8 align 3 tbaa 7
  v9 = add.i64 v4, v2
  jmp b1(v9)
b3:
  ret v4
fn @fwd
  sig (ptr, ptr, i64) -> i64
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = fconst.f64 0x3ff0000000000000
  store v2, v0 align 3 tbaa 4
  store v3, v1 align 3 tbaa 7
  v4 = load.i64 v0 align 3 tbaa 4
  ret v4
fn @fwd_any
  sig (ptr, ptr, i64) -> i64
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = fconst.f64 0x3ff0000000000000
  store v2, v0 align 3 tbaa 4
  store v3, v1 align 3
  v4 = load.i64 v0 align 3 tbaa 4
  ret v4
fn @drive
  sig () -> i64
  slot s0 size 16 align 3
  slot s1 size 32 align 3
  slot s2 size 8 align 3
b0:
  v0 = slotaddr s0
  v1 = slotaddr s1
  v2 = slotaddr s2
  v3 = iconst.i64 4
  store v1, v0 align 3
  store v3, v0+8 align 3
  v4 = call.i64 @fill(v0) : (ptr) -> i64
  v5 = iconst.i64 7
  v6 = call.i64 @fwd(v2, v1, v5) : (ptr, ptr, i64) -> i64
  v7 = call.i64 @fwd_any(v2, v1, v5) : (ptr, ptr, i64) -> i64
  v8 = load.i64 v1+24 align 3
  v9 = add.i64 v4, v6
  v10 = add.i64 v9, v7
  v11 = add.i64 v10, v8
  ret v11
)",
    );
    let f = text_of(&a, "fill");
    let at = f.as_str().find("load.i64 v0+8");
    assert(at >= 0 && at < f.as_str().find("b1("), f.as_str());
    assert(f.as_str().find("load.ptr") < f.as_str().find("b1("), f.as_str());
    assert(!text_of(&a, "fwd").contains("load"), text_of(&a, "fwd").as_str());
    assert(text_of(&a, "fwd_any").contains("load"), text_of(&a, "fwd_any").as_str());
    // 4 iterations, 7 twice, and the bits of 2.0 in the last element.
    let none: []u64 = [];
    same_result(&b, &a, "drive", none, 4 + 14 + 0x4000000000000000);
}

// A slot's address that a branch picks against null becomes a select (`diamond`) passed to a call: the
// call reads the slot, so the store into it stays.
@test
fn a_slot_a_select_passes_to_a_call_keeps_its_stores() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @read fn global noinline
sym @pick fn global
fn @read
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = iconst.ptr 0
  v2 = icmp.eq v0, v1
  br v2, b1, b2
b1:
  v3 = iconst.i64 0
  ret v3
b2:
  v4 = load.i64 v0 align 3
  ret v4
fn @pick
  sig (i64, i64) -> i64
  slot s0 size 8 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.ptr 0
  v4 = iconst.i64 0
  store v1, v2 align 3
  v5 = icmp.sge v0, v4
  br v5, b1, b2
b1:
  jmp b3(v2)
b2:
  jmp b3(v3)
b3(v6: ptr):
  v7 = call.i64 @read(v6) : (ptr) -> i64
  ret v7
)",
    );
    let p = text_of(&a, "pick");
    assert(p.contains("select.ptr") && p.contains("store"), p.as_str());
    let yes: []u64 = [1, 42];
    same_result(&b, &a, "pick", yes, 42);
    let no: []u64 = [0xFFFFFFFFFFFFFFFF, 42];
    same_result(&b, &a, "pick", no, 0);
}

// A store of an inlined call's copy (`Body.scopes`) through its exclusive parameter writes no byte another
// pointer of the copy reaches, but a pointer of the caller outside the copy may reach any: a row's length
// loaded before the copy of `rows[k].clear()` is loaded again after it (`carry`), as row `i` may be row `k`.
@test
fn a_store_through_a_scope_root_kills_what_the_caller_loaded() {
    let (b, a) = optimized(
        M"(lir ptr 8
file f0 "rows.spc"
sym @row fn global noinline
sym @top fn global
fn @row
  file f0
  sig (ptr, i64, i64) -> i64
  ref p0 24 noalias
  owned p0 0
  scope @7:5 g0 v8
b0(v0: ptr, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = load.ptr v0 align 3 tbaa 8
  v5 = ptradd v4, v1 * 24 inbounds nonnull
  v6 = load.i64 v5+8 align 3 tbaa 4
  v7 = icmp.ult v3, v6
  br v7, b1, b2
b1:
  v8 = ptradd v4, v2 * 24 inbounds nonnull
  store v3, v8+8 align 3 tbaa 4 !7:5@7:5
  v9 = load.i64 v5+8 align 3 tbaa 4
  ret v9
b2:
  ret v3
fn @top
  sig (i64, i64) -> i64
  slot s0 size 24 align 3
  slot s1 size 48 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = iconst.i64 5
  store v3, v2 align 3
  store v4, v3+8 align 3
  store v4, v3+32 align 3
  v5 = call.i64 @row(v2, v0, v1) : (ptr, i64, i64) -> i64
  ret v5
)",
    );
    let t = text_of(&a, "row");
    assert(count_of(&t, "load.i64") == 2, t.as_str());
    let same: []u64 = [1, 1];
    same_result(&b, &a, "top", same, 0);
    let other: []u64 = [0, 1];
    same_result(&b, &a, "top", other, 5);
}

// Past its copy, an inlined call's root is a pointer of the class it comes from: `&mut self.c` passed to
// a call after a copy of a call on it lets `self` escape, so a load of `self.c`'s field after the call
// reads what the call wrote, not the value loaded before it.
@test
fn a_root_past_its_copy_is_a_pointer_of_its_base() {
    let (b, a) = optimized(
        M"(lir ptr 8
file f0 "root.spc"
sym @bump fn global
sym @grow fn global noinline
sym @top fn global noinline
sym @drive fn global
fn @bump
  sig (ptr) -> void
  ref p0 8 noalias
b0(v0: ptr):
  v1 = load.i32 v0+4 align 2
  v2 = iconst.i32 1
  v3 = add.i32 v1, v2
  store v3, v0+4 align 2
  ret
fn @grow
  sig (ptr) -> void
b0(v0: ptr):
  v1 = iconst.i32 9
  store v1, v0+4 align 2
  ret
fn @top
  file f0
  sig (ptr) -> i32
  ref p0 16 noalias
b0(v0: ptr):
  v1 = ptradd v0+8
  call @bump(v1) : (ptr) -> void !3:5
  v2 = load.i32 v0+12 align 2
  call @grow(v1) : (ptr) -> void !4:5
  v3 = load.i32 v0+12 align 2
  v4 = add.i32 v2, v3
  ret v4
fn @drive
  sig () -> i32
  slot s0 size 16 align 3
b0:
  v0 = slotaddr s0
  v1 = iconst.i64 0
  store v1, v0 align 3
  store v1, v0+8 align 3
  v2 = call.i32 @top(v0) : (ptr) -> i32
  ret v2
)",
    );
    let s = text_of(&a, "top");
    let g = s.as_str().find("call @grow");
    assert(
        s.contains("scope") && g >= 0 && s.as_str().slice(g as usize, s.len()).contains("load.i32 v0+12"),
        s.as_str(),
    );
    let none: []u64 = [];
    same_result(&b, &a, "drive", none, 1 + 9);
}

// A function's memory effects come from its body (`Sym.fx`, a fixed point over the calls; a block that
// ends the program counts for nothing): a load passes a call of one that writes no memory, two calls of
// one that touches none with the same arguments are one, and two of one that reads memory are one only
// when nothing was written between them.
@test
fn calls_take_the_memory_effects_of_their_bodies() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @sq fn global noinline
sym @peek fn global noinline
sym @poke fn global noinline
sym @checked fn global noinline
sym @fwd fn global
sym @cse fn global
sym @reread fn global
fn @sq
  sig (i64) -> i64
b0(v0: i64):
  v1 = mul.i64 v0, v0
  ret v1
fn @peek
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i64 v0 align 3
  ret v1
fn @poke
  sig (ptr) -> void
b0(v0: ptr):
  v1 = iconst.i64 9
  store v1, v0 align 3
  ret
fn @checked
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 100
  v2 = icmp.ult v0, v1
  br v2, b1, b2
b1:
  v3 = call.i64 @sq(v0) : (i64) -> i64
  ret v3
b2: cold
  panic "too big"
fn @fwd
  sig (ptr) -> i64
  ref p0 8
b0(v0: ptr):
  v1 = load.i64 v0 align 3
  v2 = call.i64 @peek(v0) : (ptr) -> i64
  v3 = call.i64 @checked(v1) : (i64) -> i64
  v4 = load.i64 v0 align 3
  v5 = add.i64 v2, v3
  v6 = add.i64 v5, v4
  ret v6
fn @cse
  sig (i64) -> i64
b0(v0: i64):
  v1 = call.i64 @sq(v0) : (i64) -> i64
  v2 = call.i64 @sq(v0) : (i64) -> i64
  v3 = add.i64 v1, v2
  ret v3
fn @reread
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = call.i64 @peek(v0) : (ptr) -> i64
  v2 = call.i64 @peek(v0) : (ptr) -> i64
  call @poke(v0) : (ptr) -> void
  v3 = call.i64 @peek(v0) : (ptr) -> i64
  v4 = add.i64 v1, v2
  v5 = add.i64 v4, v3
  ret v5
)",
    );
    let f = text_of(&a, "fwd");
    assert(count_of(&f, "load.i64") == 1, f.as_str());
    let c = text_of(&a, "cse");
    assert(count_of(&c, "call") == 1, c.as_str());
    let r = text_of(&a, "reread");
    assert(count_of(&r, "@peek") == 2 && r.contains("@poke"), r.as_str());
    let _ = b;
}

// A slot whose address only addresses loads, stores, copies and fills (an index included) is private:
// no other pointer reaches it, so a store into it leaves the loads of other memory as they were.
@test
fn a_store_to_a_private_slot_keeps_other_loads() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f fn global noinline
sym @top fn global
fn @f
  sig (ptr, i64) -> i64
  slot s0 size 64 align 3
b0(v0: ptr, v1: i64):
  v2 = slotaddr s0
  v3 = load.i64 v0 align 3
  v4 = ptradd v2, v1 * 8
  store v3, v4 align 3
  v5 = load.i64 v0 align 3
  v6 = load.i64 v4 align 3
  v7 = add.i64 v5, v6
  ret v7
fn @top
  sig (i64) -> i64
  slot s0 size 8 align 3
b0(v0: i64):
  v1 = slotaddr s0
  store v0, v1 align 3
  v2 = iconst.i64 3
  v3 = call.i64 @f(v1, v2) : (ptr, i64) -> i64
  ret v3
)",
    );
    let t = text_of(&a, "f");
    assert(count_of(&t, "load.i64 v0") == 1, t.as_str());
    let x: []u64 = [21];
    same_result(&b, &a, "top", x, 42);
}

// A call that writes only through its arguments (`FX_ARG`) writes nothing of its caller's when the
// caller passes its own slot: the caller reads only, so its two calls with one argument give one value. A
// caller that passes its parameter writes through it: its two calls stay.
@test
fn writes_through_arguments_stay_in_the_callers_frame() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @set fn global noinline
sym @get fn global noinline
sym @bump fn global noinline
sym @f fn global
sym @g fn global
fn @set
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  store v1, v0 align 3
  ret
fn @get
  sig (ptr) -> i64
  slot s0 size 8 align 3
b0(v0: ptr):
  v1 = slotaddr s0
  v2 = load.i64 v0 align 3
  call @set(v1, v2) : (ptr, i64) -> void
  v3 = load.i64 v1 align 3
  ret v3
fn @bump
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i64 v0 align 3
  v2 = iconst.i64 1
  v3 = add.i64 v1, v2
  call @set(v0, v3) : (ptr, i64) -> void
  ret v3
fn @f
  sig (i64) -> i64
  slot s0 size 8 align 3
b0(v0: i64):
  v1 = slotaddr s0
  store v0, v1 align 3
  v2 = call.i64 @get(v1) : (ptr) -> i64
  v3 = call.i64 @get(v1) : (ptr) -> i64
  v4 = add.i64 v2, v3
  ret v4
fn @g
  sig (i64) -> i64
  slot s0 size 8 align 3
b0(v0: i64):
  v1 = slotaddr s0
  store v0, v1 align 3
  v2 = call.i64 @bump(v1) : (ptr) -> i64
  v3 = call.i64 @bump(v1) : (ptr) -> i64
  v4 = add.i64 v2, v3
  ret v4
)",
    );
    let tf = text_of(&a, "f");
    let tg = text_of(&a, "g");
    assert(count_of(&tf, "call.i64 @get") == 1, tf.as_str());
    assert(count_of(&tg, "call.i64 @bump") == 2, tg.as_str());
    let x: []u64 = [20];
    same_result(&b, &a, "f", x, 40);
    same_result(&b, &a, "g", x, 43);
}

// A call whose callee keeps no pointer it is passed (`Sym.esc`: no store of it, no return, no pass to a
// call that keeps it) leaves an exclusive parameter's class in place: a load of the referent still leaves
// a later loop that writes elsewhere. The call writes the class: a load after it reads the referent
// again. A callee that passes the pointer on to one that keeps it lets it escape.
@test
fn a_call_that_keeps_no_pointer_leaves_the_exclusive_class() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @bump fn global noinline
sym @look fn global noinline
sym @stash fn global noinline
sym @keep fn global noinline
sym @after fn global noinline
sym @hoist fn global noinline
sym @leaky fn global noinline
sym @drive fn global
sym @kept data global
data @kept size 8 align 3
fn @bump
  sig (ptr) -> void
b0(v0: ptr):
  v1 = load.i64 v0 align 3
  v2 = iconst.i64 1
  v3 = add.i64 v1, v2
  store v3, v0 align 3
  ret
fn @look
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i64 v0+8 align 3
  ret v1
fn @stash
  sig (ptr) -> void
b0(v0: ptr):
  v1 = symaddr @kept
  store v0, v1 align 3
  ret
fn @keep
  sig (ptr) -> void
b0(v0: ptr):
  call @stash(v0) : (ptr) -> void
  ret
fn @after
  sig (ptr) -> i64
  ref p0 16 noalias
b0(v0: ptr):
  v1 = iconst.i64 5
  store v1, v0 align 3
  call @bump(v0) : (ptr) -> void
  v2 = load.i64 v0 align 3
  ret v2
fn @hoist
  sig (ptr) -> i64
  ref p0 16 noalias
b0(v0: ptr):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = call.i64 @look(v0) : (ptr) -> i64
  jmp b1(v1, v3)
b1(v4: i64, v5: i64):
  v6 = load.i64 v0+8 align 3
  v7 = icmp.ult v4, v6
  br v7, b2, b3
b2:
  v8 = load.ptr v0 align 3
  v9 = ptradd v8, v4 * 8
  store v6, v9 align 3
  v10 = add.i64 v5, v6
  v11 = add.i64 v4, v2
  jmp b1(v11, v10)
b3:
  ret v5
fn @leaky
  sig (ptr) -> i64
  ref p0 16 noalias
b0(v0: ptr):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  call @keep(v0) : (ptr) -> void
  jmp b1(v1, v1)
b1(v3: i64, v4: i64):
  v5 = load.i64 v0+8 align 3
  v6 = icmp.ult v3, v5
  br v6, b2, b3
b2:
  v7 = load.ptr v0 align 3
  v8 = ptradd v7, v3 * 8
  store v5, v8 align 3
  v9 = add.i64 v4, v5
  v10 = add.i64 v3, v2
  jmp b1(v10, v9)
b3:
  ret v4
fn @drive
  sig () -> i64
  slot s0 size 16 align 3
  slot s1 size 32 align 3
b0:
  v0 = slotaddr s0
  v1 = slotaddr s1
  v2 = iconst.i64 4
  v3 = iconst.i64 7
  store v3, v0 align 3
  v4 = call.i64 @after(v0) : (ptr) -> i64
  store v1, v0 align 3
  store v2, v0+8 align 3
  v5 = call.i64 @hoist(v0) : (ptr) -> i64
  v6 = call.i64 @leaky(v0) : (ptr) -> i64
  v7 = add.i64 v4, v5
  v8 = add.i64 v7, v6
  ret v8
)",
    );
    let h = text_of(&a, "hoist");
    let at = h.as_str().find("load.i64 v0+8");
    assert(at >= 0 && at < h.as_str().find("b1("), h.as_str());
    let l = text_of(&a, "leaky");
    assert(l.as_str().find("load.i64 v0+8") > l.as_str().find("b1("), l.as_str());
    let f = text_of(&a, "after");
    assert(f.as_str().find("load.i64 v0") > f.as_str().find("call @bump"), f.as_str());
    let mut e = leval::Eval::new(&b);
    let o = e.run(b.find_symbol("drive"), []);
    let mut e2 = leval::Eval::new(&a);
    let o2 = e2.run(a.find_symbol("drive"), []);
    assert(o.kind == leval::EV_OK && o2.kind == leval::EV_OK && o.value == o2.value, o2.msg.as_str());
}

// A pointer passed as a variadic argument escapes (`Sym.esc`): the callee's accesses do not show what it
// does with it, here keep it. The exclusive parameter loses its class, so the load of its referent stays
// in the loop that writes through the kept pointer.
@test
fn a_variadic_argument_escapes() {
    let (_, a) = optimized(
        M"(lir ptr 8
sym @vkeep fn global noinline
sym @leaky fn global noinline
sym @kept data global
data @kept size 8 align 3
fn @vkeep
  sig (i32, ...) -> void
  slot s0 size 32 align 3
b0(v0: i32):
  v1 = slotaddr s0
  vastart v1
  v2 = vaarg.ptr v1
  vaend v1
  v3 = symaddr @kept
  store v2, v3 align 3
  ret
fn @leaky
  sig (ptr) -> i64
  ref p0 16 noalias
b0(v0: ptr):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = iconst.i32 1
  call @vkeep(v3, v0) : (i32, ... ptr) -> void
  jmp b1(v1, v1)
b1(v4: i64, v5: i64):
  v6 = load.i64 v0+8 align 3
  v7 = icmp.ult v4, v6
  br v7, b2, b3
b2:
  v8 = symaddr @kept
  v9 = load.ptr v8 align 3
  store v4, v9+8 align 3
  v10 = add.i64 v5, v6
  v11 = add.i64 v4, v2
  jmp b1(v11, v10)
b3:
  ret v5
)",
    );
    let l = text_of(&a, "leaky");
    assert(l.as_str().find("load.i64 v0+8") > l.as_str().find("b1("), l.as_str());
}

// A call passed an offset into an exclusive referent reaches only the bytes its callee reaches through
// that parameter, moved by the offset (`Sym.span`; through the calls it makes too): a field it does not
// reach keeps its value across the call, which moves past the load (`field`, `relayed`), and the store
// before the call goes when the callee comes back. A callee that reaches back before its pointer
// (`behind`), or recurses at offsets that never settle (`cycle`), makes the field load again; a callee
// that may not come back keeps the store (`kept`), and so does one that reads the field (`peeks`).
@test
fn a_call_keeps_the_fields_its_callee_does_not_reach() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @bump fn global noinline
sym @back fn global noinline
sym @relay fn global noinline
sym @walk fn global noinline
sym @halt fn global noinline
sym @peek fn global noinline
sym @field fn global noinline
sym @behind fn global noinline
sym @relayed fn global noinline
sym @cycle fn global noinline
sym @kept fn global noinline
sym @peeks fn global noinline
sym @drive fn global
fn @bump
  sig (ptr) -> void
b0(v0: ptr):
  v1 = load.i32 v0 align 2
  v2 = iconst.i32 3
  v3 = add.i32 v1, v2
  store v3, v0 align 2
  ret
fn @back
  sig (ptr) -> void
b0(v0: ptr):
  v1 = load.i32 v0-4 align 2
  v2 = iconst.i32 3
  v3 = add.i32 v1, v2
  store v3, v0-4 align 2
  ret
fn @relay
  sig (ptr) -> void
b0(v0: ptr):
  v1 = ptradd v0+4
  call @bump(v1) : (ptr) -> void
  ret
fn @walk
  sig (ptr) -> void
b0(v0: ptr):
  v1 = load.i32 v0 align 2
  v2 = iconst.i32 0
  v3 = icmp.eq v1, v2
  br v3, b1, b2
b1:
  ret
b2:
  store v2, v0 align 2
  v4 = ptradd v0-4
  call @walk(v4) : (ptr) -> void
  ret
fn @halt
  sig (ptr) -> void
b0(v0: ptr):
  v1 = load.i32 v0 align 2
  v2 = iconst.i32 0
  v3 = icmp.eq v1, v2
  br v3, b1, b2
b1:
  unreachable
b2:
  v4 = iconst.i32 3
  v5 = add.i32 v1, v4
  store v5, v0 align 2
  ret
fn @peek
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.i32 v0-4 align 2
  ret v1
fn @field
  sig (ptr) -> i32
  ref p0 8 noalias
b0(v0: ptr):
  v1 = iconst.i32 1
  v2 = load.i32 v0 align 2
  v3 = add.i32 v2, v1
  store v3, v0 align 2
  v4 = ptradd v0+4
  call @bump(v4) : (ptr) -> void
  v5 = load.i32 v0 align 2
  v6 = add.i32 v5, v1
  store v6, v0 align 2
  ret v6
fn @behind
  sig (ptr) -> i32
  ref p0 8 noalias
b0(v0: ptr):
  v1 = iconst.i32 1
  v2 = load.i32 v0 align 2
  v3 = add.i32 v2, v1
  store v3, v0 align 2
  v4 = ptradd v0+4
  call @back(v4) : (ptr) -> void
  v5 = load.i32 v0 align 2
  v6 = add.i32 v5, v1
  store v6, v0 align 2
  ret v6
fn @relayed
  sig (ptr) -> i32
  ref p0 8 noalias
b0(v0: ptr):
  v1 = iconst.i32 1
  v2 = load.i32 v0 align 2
  v3 = add.i32 v2, v1
  store v3, v0 align 2
  call @relay(v0) : (ptr) -> void
  v4 = load.i32 v0 align 2
  v5 = add.i32 v4, v1
  store v5, v0 align 2
  ret v5
fn @cycle
  sig (ptr) -> i32
  ref p0 8 noalias
b0(v0: ptr):
  v1 = iconst.i32 1
  v2 = load.i32 v0 align 2
  v3 = add.i32 v2, v1
  store v3, v0 align 2
  v4 = ptradd v0+4
  call @walk(v4) : (ptr) -> void
  v5 = load.i32 v0 align 2
  v6 = add.i32 v5, v1
  store v6, v0 align 2
  ret v6
fn @kept
  sig (ptr) -> i32
  ref p0 8 noalias
b0(v0: ptr):
  v1 = iconst.i32 1
  store v1, v0 align 2
  v2 = ptradd v0+4
  call @halt(v2) : (ptr) -> void
  v3 = load.i32 v0 align 2
  v4 = add.i32 v3, v1
  store v4, v0 align 2
  ret v4
fn @peeks
  sig (ptr) -> i32
  ref p0 8 noalias
b0(v0: ptr):
  v1 = iconst.i32 1
  store v1, v0 align 2
  v2 = ptradd v0+4
  v3 = call.i32 @peek(v2) : (ptr) -> i32
  v4 = load.i32 v0 align 2
  v5 = add.i32 v4, v3
  store v5, v0 align 2
  ret v5
fn @drive
  sig () -> i32
  slot s0 size 16 align 3
b0:
  v0 = slotaddr s0
  v1 = ptradd v0+8
  v2 = iconst.i32 0
  v3 = iconst.i32 5
  v4 = iconst.i32 7
  store v2, v0+4 align 2
  store v3, v0+8 align 2
  store v4, v0+12 align 2
  v5 = call.i32 @cycle(v1) : (ptr) -> i32
  store v4, v0+12 align 2
  v6 = call.i32 @field(v1) : (ptr) -> i32
  v7 = call.i32 @behind(v1) : (ptr) -> i32
  v8 = call.i32 @relayed(v1) : (ptr) -> i32
  v9 = call.i32 @kept(v1) : (ptr) -> i32
  v10 = call.i32 @peeks(v1) : (ptr) -> i32
  v11 = load.i32 v0+12 align 2
  v12 = add.i32 v5, v6
  v13 = add.i32 v12, v7
  v14 = add.i32 v13, v8
  v15 = add.i32 v14, v9
  v16 = add.i32 v15, v10
  v17 = add.i32 v16, v11
  ret v17
)",
    );
    let keeps: [str; 2] = ["field", "relayed"];
    for name in keeps {
        let t = text_of(&a, name);
        assert(count_of(&t, "load.i32") == 1 && count_of(&t, "store") == 1, t.as_str());
        assert(t.as_str().find("load.i32") > t.as_str().find("call @"), t.as_str());
    }
    let loads: [str; 2] = ["behind", "cycle"];
    for name in loads {
        let t = text_of(&a, name);
        assert(count_of(&t, "load.i32") == 2 && count_of(&t, "store") == 2, t.as_str());
    }
    let stores: [str; 2] = ["kept", "peeks"];
    for name in stores {
        let t = text_of(&a, name);
        assert(count_of(&t, "store") == 2, t.as_str());
    }
    // cycle 1 (walk clears both fields), field 3, behind 8, relayed 10, kept 2, peeks 2, the second field 16.
    let none: []u64 = [];
    same_result(&b, &a, "drive", none, 42);
}

// An allocation only stores write through, a null test reads and one free takes on every path to a return
// goes with them, its test folding as for a block that exists; so does a `realloc` of null. One freed twice,
// or not on every path, or whose pointer a load reads, stays, and so does a `realloc` of a block that may
// exist, which frees that block.
@test
fn an_unread_allocation_goes() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @malloc fn global
sym @free fn global
sym @abort fn global
sym @boxed fn global
sym @twice fn global
sym @leaks fn global
sym @realloc fn global
sym @fresh fn global
sym @grows fn global
fn @boxed
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 1
  v2 = iconst.ptr 0
  v3 = iconst.i64 4
  v4 = call.ptr @malloc(v3) : (i64) -> ptr
  v5 = icmp.eq v4, v2
  br v5, b1, b2
b1: unlikely
  call @abort() : () -> void
  unreachable
b2:
  store v0, v4 align 2
  v6 = add.i32 v0, v1
  call @free(v4) : (ptr) -> void
  ret v6
fn @twice
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i64 4
  v2 = call.ptr @malloc(v1) : (i64) -> ptr
  store v0, v2 align 2
  call @free(v2) : (ptr) -> void
  call @free(v2) : (ptr) -> void
  ret v0
fn @leaks
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i64 4
  v2 = iconst.i32 0
  v3 = call.ptr @malloc(v1) : (i64) -> ptr
  store v0, v3 align 2
  v4 = icmp.eq v0, v2
  br v4, b1, b2
b1:
  ret v0
b2:
  call @free(v3) : (ptr) -> void
  ret v0
fn @fresh
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.ptr 0
  v2 = iconst.i64 4
  v3 = call.ptr @realloc(v1, v2) : (ptr, i64) -> ptr
  store v0, v3 align 2
  call @free(v3) : (ptr) -> void
  ret v0
fn @grows
  sig (ptr, i32) -> i32
b0(v0: ptr, v1: i32):
  v2 = iconst.i64 8
  v3 = call.ptr @realloc(v0, v2) : (ptr, i64) -> ptr
  store v1, v3 align 2
  call @free(v3) : (ptr) -> void
  ret v1
)",
    );
    let t = text_of(&a, "boxed");
    assert(!t.contains("call") && !t.contains("store"), t.as_str());
    assert(text_of(&a, "twice").contains("@malloc"), text_of(&a, "twice").as_str());
    assert(text_of(&a, "leaks").contains("@malloc"), text_of(&a, "leaks").as_str());
    assert(!text_of(&a, "fresh").contains("call"), text_of(&a, "fresh").as_str());
    assert(text_of(&a, "grows").contains("@realloc"), text_of(&a, "grows").as_str());
    let x: []u64 = [41];
    same_result(&b, &a, "boxed", x, 42);
}

// A load of a read-only referent (`ref ... readonly`) after a call reads the value the load before it
// read: no write of the body, a call's included, touches the referent.
@test
fn a_read_only_referent_keeps_its_value_across_a_call() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @opq fn global noinline
sym @f fn global noinline
sym @g fn global
sym @d data global
sym @w data global
fn @opq
  sig () -> void
b0:
  v0 = symaddr @w
  v1 = load.i32 v0 align 2
  v2 = iconst.i32 1
  v3 = add.i32 v1, v2
  store v3, v0 align 2
  ret
fn @f
  sig (ptr) -> i32
  ref p0 4 readonly
b0(v0: ptr):
  v1 = load.i32 v0 align 2
  call @opq() : () -> void
  v2 = load.i32 v0 align 2
  v3 = add.i32 v1, v2
  ret v3
fn @g
  sig () -> i32
b0:
  v0 = symaddr @d
  v1 = call.i32 @f(v0) : (ptr) -> i32
  ret v1
data @d size 4 align 2 bytes 15000000
data @w size 4 align 2
)",
    );
    let t = text_of(&a, "f");
    assert(count_of(&t, "load.") == 1, t.as_str());
    let none: []u64 = [];
    same_result(&b, &a, "g", none, 42);
}

// A call cannot reach a slot whose address has not escaped on any path before it (`Opt::slot_escapes`):
// `@f`'s field load after `@ext` takes the stored value, though `@take` lets the slot escape later; `@g`
// passes the slot to `@take` first, so its load after `@ext` stays, and so does `@h`'s in a loop whose
// earlier iteration passed it.
@test
fn a_call_before_a_slots_escape_keeps_its_fields() {
    let (_b, a) = optimized(
        M"(lir ptr 8
sym @ext fn global
sym @take fn global
sym @f fn global
sym @g fn global
sym @h fn global
fn @f
  sig (i64) -> i64
  slot s0 size 16 align 3
b0(v0: i64):
  v1 = slotaddr s0
  store v0, v1 align 3
  v2 = call.i64 @ext() : () -> i64
  v3 = load.i64 v1 align 3
  v4 = add.i64 v3, v2
  store v4, v1+8 align 3
  call @take(v1) : (ptr) -> void
  v5 = load.i64 v1+8 align 3
  ret v5
fn @g
  sig (i64) -> i64
  slot s0 size 16 align 3
b0(v0: i64):
  v1 = slotaddr s0
  store v0, v1 align 3
  call @take(v1) : (ptr) -> void
  v2 = call.i64 @ext() : () -> i64
  v3 = load.i64 v1 align 3
  v4 = add.i64 v3, v2
  ret v4
fn @h
  sig (i64) -> i64
  slot s0 size 8 align 3
b0(v0: i64):
  v1 = slotaddr s0
  store v0, v1 align 3
  jmp b1(v0)
b1(v2: i64):
  store v2, v1 align 3
  v3 = call.i64 @ext() : () -> i64
  v4 = load.i64 v1 align 3
  call @take(v1) : (ptr) -> void
  v5 = add.i64 v2, v4
  v6 = icmp.ult v5, v3
  br v6, b1(v5), b2
b2:
  ret v5
)",
    );
    let f = text_of(&a, "f");
    let g = text_of(&a, "g");
    let h = text_of(&a, "h");
    assert(h.as_str().find("load.i64") > h.as_str().find("call.i64 @ext"), h.as_str());
    // `@f`: its one load is the one after `@take`; `@g`: a load after `@ext`.
    assert(f.as_str().find("load.i64") > f.as_str().find("call @take"), f.as_str());
    assert(g.as_str().find("load.i64") > g.as_str().find("call.i64 @ext"), g.as_str());
}

// A load of read-only data reads one value in every memory state: an untagged byte store through a
// parameter between two loads of one table entry leaves one load.
@test
fn a_read_only_table_load_holds_across_stores() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @tab data global
sym @f fn global
fn @f
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = symaddr @tab
  v3 = ptradd v2, v1 * 1
  v4 = load.i8 v3 align 0
  v5 = iconst.i8 7
  store v5, v0 align 0
  v6 = load.i8 v3 align 0
  v7 = add.i8 v4, v6
  v8 = zext.i32 v7
  ret v8
data @tab size 8 align 0 ro bytes 0102030405060708
)",
    );
    let before = text_of(&b, "f");
    let after = text_of(&a, "f");
    assert(count_of(&before, "= load") == 2, before.as_str());
    assert(count_of(&after, "= load") == 1, after.as_str());
}

// A constant local array passed as a read-only view (`[]T`: `ref p0 4 inner readonly`) goes to read-only
// data (`const_slots`): the view's slot holds its address, which only stores into that slot and the call
// read. A view the callee may write through (`scale`, no `readonly`), one the caller reads back (`peek`),
// a two-hop holder chain (`chained`, e.g. closure env stored into a `&dyn fn` fat pointer, or an array of
// pointers passed as a `REF_INNER | REF_READONLY` slice `chained_ro`), and a holder passed across a block
// edge (`edge_hold`) all keep the target slot writable on the stack.
const VIEW_TABLES: str = M"(lir ptr 8
sym @sum fn global noinline
sym @scale fn global noinline
sym @call_env fn global noinline
sym @call_ro_ptr fn global noinline
sym @site fn global
sym @written fn global
sym @peek fn global
sym @chained fn global
sym @chained_ro fn global
sym @edge_hold fn global
fn @sum
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0) -> i32
  ref p0 4 inner readonly
b0(v0: ptr):
  v1 = load.ptr v0 align 3
  v2 = load.i32 v1 align 2
  v3 = load.i32 v1+4 align 2
  v4 = load.i32 v1+12 align 2
  v5 = add.i32 v2, v3
  v6 = add.i32 v5, v4
  ret v6
fn @scale
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0) -> i32
  ref p0 4 inner noalias
b0(v0: ptr):
  v1 = load.ptr v0 align 3
  v2 = iconst.i32 7
  store v2, v1+4 align 2
  v3 = load.i32 v1 align 2
  ret v3
fn @call_env
  layout l0 size 16 align 3 [0 ptr, 8 ptr]
  sig (l0) -> void
  ref p0 16 noalias
b0(v0: ptr):
  v1 = load.ptr v0 align 3
  v2 = load.ptr v1 align 3
  v3 = iconst.i64 42
  store v3, v2 align 3
  ret
fn @call_ro_ptr
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0) -> void
  ref p0 8 inner readonly
b0(v0: ptr):
  v1 = load.ptr v0 align 3
  v2 = load.ptr v1 align 3
  v3 = iconst.i64 99
  store v3, v2 align 3
  ret
fn @site
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig () -> i32
  slot s0 size 16 align 2
  slot s1 size 16 align 3
b0:
  v0 = slotaddr s0
  v1 = iconst.i64 223338299403
  store v1, v0 align 2
  v2 = iconst.i64 403726925847
  store v2, v0+8 align 2
  v3 = slotaddr s1
  store v0, v3 align 3
  v4 = iconst.i64 4
  store v4, v3+8 align 3
  v5 = call.i32 @sum(v3) : (l0) -> i32
  ret v5
fn @written
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig () -> i32
  slot s0 size 16 align 2
  slot s1 size 16 align 3
b0:
  v0 = slotaddr s0
  v1 = iconst.i64 223338299403
  store v1, v0 align 2
  v2 = iconst.i64 403726925847
  store v2, v0+8 align 2
  v3 = slotaddr s1
  store v0, v3 align 3
  v4 = iconst.i64 4
  store v4, v3+8 align 3
  v5 = call.i32 @scale(v3) : (l0) -> i32
  v6 = load.i32 v0+4 align 2
  v7 = add.i32 v5, v6
  ret v7
fn @peek
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig () -> i32
  slot s0 size 16 align 2
  slot s1 size 16 align 3
b0:
  v0 = slotaddr s0
  v1 = iconst.i64 223338299403
  store v1, v0 align 2
  v2 = iconst.i64 403726925847
  store v2, v0+8 align 2
  v3 = slotaddr s1
  store v0, v3 align 3
  v4 = iconst.i64 4
  store v4, v3+8 align 3
  v5 = call.i32 @sum(v3) : (l0) -> i32
  v6 = load.ptr v3 align 3
  v7 = iconst.i32 1
  store v7, v6 align 2
  v8 = call.i32 @sum(v3) : (l0) -> i32
  v9 = add.i32 v5, v8
  ret v9
fn @chained
  layout l0 size 16 align 3 [0 ptr, 8 ptr]
  sig () -> i64
  slot s0 size 8 align 3
  slot s1 size 8 align 3
  slot s2 size 16 align 3
b0:
  v0 = slotaddr s0
  v1 = iconst.i64 0
  store v1, v0 align 3
  v2 = slotaddr s1
  store v0, v2 align 3
  v3 = slotaddr s2
  store v2, v3 align 3
  store v1, v3+8 align 3
  call @call_env(v3) : (l0) -> void
  v4 = load.i64 v0 align 3
  ret v4
fn @chained_ro
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig () -> i64
  slot s0 size 8 align 3
  slot s1 size 8 align 3
  slot s2 size 16 align 3
b0:
  v0 = slotaddr s0
  v1 = iconst.i64 0
  store v1, v0 align 3
  v2 = slotaddr s1
  store v0, v2 align 3
  v3 = slotaddr s2
  store v2, v3 align 3
  v4 = iconst.i64 1
  store v4, v3+8 align 3
  call @call_ro_ptr(v3) : (l0) -> void
  v5 = load.i64 v0 align 3
  ret v5
fn @edge_hold
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (i32) -> i32
  slot s0 size 16 align 2
  slot s1 size 16 align 3
b0(v0: i32):
  v1 = slotaddr s0
  v2 = iconst.i64 223338299403
  store v2, v1 align 2
  v3 = iconst.i64 403726925847
  store v3, v1+8 align 2
  v4 = slotaddr s1
  store v1, v4 align 3
  v5 = iconst.i64 4
  store v5, v4+8 align 3
  v6 = iconst.i32 0
  v7 = icmp.ne v0, v6
  br v7, b1(v4), b2
b1(v8: ptr):
  v9 = call.i32 @scale(v8) : (l0) -> i32
  v10 = load.i32 v1+4 align 2
  v11 = add.i32 v9, v10
  ret v11
b2:
  v12 = call.i32 @sum(v4) : (l0) -> i32
  ret v12
)";

@test
fn a_constant_array_a_read_only_view_passes_is_data() {
    let (b, a) = optimized(VIEW_TABLES);
    let s = text_of(&a, "site");
    assert(s.contains("@site.const0") && count_of(&s, "store ") == 2, s.as_str());
    let w = text_of(&a, "written");
    assert(!w.contains("@written.const"), w.as_str());
    let p = text_of(&a, "peek");
    assert(!p.contains("@peek.const"), p.as_str());
    let ch = text_of(&a, "chained");
    assert(!ch.contains("@chained.const"), ch.as_str());
    let cr = text_of(&a, "chained_ro");
    assert(!cr.contains("@chained_ro.const"), cr.as_str());
    let eh = text_of(&a, "edge_hold");
    assert(!eh.contains("@edge_hold.const"), eh.as_str());
    let none: []u64 = [];
    same_result(&b, &a, "site", none, 11 + 52 + 94);
    same_result(&b, &a, "written", none, 11 + 7);
    same_result(&b, &a, "peek", none, 11 + 52 + 94 + 1 + 52 + 94);
    same_result(&b, &a, "chained", none, 42);
    same_result(&b, &a, "chained_ro", none, 99);
    let one: []u64 = [1];
    same_result(&b, &a, "edge_hold", one, 11 + 7);
}

// `Opt::kept_source` and `Opt::result_into` must respect owned-buffer reachability (`Opt::owned_args`):
// a call that takes a struct holding an `@owned` buffer may overwrite or reallocate that buffer, so
// neither a large by-value argument copied from the buffer nor an sret result copied back into it may
// bypass its stack slot.
@test
fn owned_buffer_copy_stays_across_mutating_call() {
    let lir = M"(lir ptr 8
sym @clobber_and_read fn global noinline
sym @write_and_return fn global noinline
sym @push_self fn global
sym @replace_self fn global
sym @driver fn global
fn @clobber_and_read
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i64]
  sig (ptr, l0) -> i64
  ref p0 8 noalias
b0(v0: ptr, v1: ptr):
  v2 = load.ptr v0 align 3 tbaa 8
  v3 = iconst.i64 999
  store v3, v2 align 3 tbaa 4
  store v3, v2+8 align 3 tbaa 4
  store v3, v2+16 align 3 tbaa 4
  v4 = load.i64 v1 align 3 tbaa 4
  v5 = load.i64 v1+8 align 3 tbaa 4
  v6 = load.i64 v1+16 align 3 tbaa 4
  v7 = add.i64 v4, v5
  v8 = add.i64 v7, v6
  ret v8
fn @write_and_return
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i64]
  sig (ptr) -> l0
  ref p0 8 noalias
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 111
  store v2, v1 align 3 tbaa 4
  v3 = load.ptr v0 align 3 tbaa 8
  v4 = load.i64 v3 align 3 tbaa 4
  v5 = load.i64 v3+8 align 3 tbaa 4
  v6 = add.i64 v4, v5
  store v6, v1+8 align 3 tbaa 4
  store v4, v1+16 align 3 tbaa 4
  ret
fn @push_self
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i64]
  sig (ptr) -> i64
  ref p0 8 noalias
  owned p0 0
  slot s0 size 24 align 3
  slot s1 size 24 align 3
b0(v0: ptr):
  v1 = load.ptr v0 align 3 tbaa 8
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = iconst.i64 24
  memcpy.overlap v2, v1, v4
  memcpy.overlap v3, v2, v4
  v5 = call.i64 @clobber_and_read(v0, v3) : (ptr, l0) -> i64
  ret v5
fn @replace_self
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i64]
  sig (ptr) -> i64
  ref p0 8 noalias
  owned p0 0
  slot s0 size 24 align 3
b0(v0: ptr):
  v1 = load.ptr v0 align 3 tbaa 8
  v2 = slotaddr s0
  v3 = iconst.i64 24
  call @write_and_return(v0, v2) : (ptr) -> l0
  memcpy v1, v2, v3
  v4 = load.i64 v1+8 align 3 tbaa 4
  v5 = load.i64 v1+16 align 3 tbaa 4
  v6 = add.i64 v4, v5
  ret v6
fn @driver
  sig () -> i64
  slot s0 size 8 align 3
  slot s1 size 24 align 3
  slot s2 size 8 align 3
  slot s3 size 24 align 3
b0:
  v0 = slotaddr s0
  v1 = slotaddr s1
  v2 = iconst.i64 10
  v3 = iconst.i64 20
  v4 = iconst.i64 30
  store v2, v1 align 3 tbaa 4
  store v3, v1+8 align 3 tbaa 4
  store v4, v1+16 align 3 tbaa 4
  store v1, v0 align 3 tbaa 8
  v5 = call.i64 @push_self(v0) : (ptr) -> i64
  v6 = slotaddr s2
  v7 = slotaddr s3
  store v2, v7 align 3 tbaa 4
  store v3, v7+8 align 3 tbaa 4
  store v4, v7+16 align 3 tbaa 4
  store v7, v6 align 3 tbaa 8
  v8 = call.i64 @replace_self(v6) : (ptr) -> i64
  v9 = iconst.i64 1000
  v10 = mul.i64 v5, v9
  v11 = add.i64 v10, v8
  ret v11
)";
    let (before, after) = optimized_copying(lir, 16);
    let ps = text_of(&after, "push_self");
    assert(ps.as_str().find("slotaddr") >= 0, ps.as_str());
    let rs = text_of(&after, "replace_self");
    assert(rs.as_str().find("slotaddr") >= 0, rs.as_str());
    let mut e0 = leval::Eval::new(&before);
    let mut e1 = leval::Eval::new(&after);
    let r0 = e0.run(before.find_symbol("driver"), []);
    let r1 = e1.run(after.find_symbol("driver"), []);
    assert_eq(r0.kind, leval::EV_OK);
    assert_eq(r1.kind, leval::EV_OK);
    assert_eq(r0.value, 60040u64);
    assert_eq(r1.value, r0.value);
}

// `TBAA_BOOL` (9) and `TBAA_ENUM` (10) keep 1-byte bool and enum loads alive across stores of wider
// scalars (`i64`, `tbaa 4`) and distinct tags, while an untagged store (`tbaa 0`) still kills them.
@test
fn tbaa_bool_and_enum_survive_distinct_stores() {
    let lir = M"(lir ptr 8
sym @f fn global noinline
sym @drive fn global
fn @f
  sig (ptr, ptr, ptr, i64) -> i64
b0(v0: ptr, v1: ptr, v2: ptr, v3: i64):
  v4 = load.i8 v0 align 0 tbaa 9 bool
  v5 = load.i8 v1 align 0 tbaa 10 range 3
  store v3, v2 align 3 tbaa 4
  v6 = load.i8 v0 align 0 tbaa 9 bool
  v7 = load.i8 v1 align 0 tbaa 10 range 3
  v8 = add.i8 v4, v6
  v9 = add.i8 v5, v7
  v10 = add.i8 v8, v9
  v11 = zext.i64 v10
  ret v11
fn @drive
  sig (i64) -> i64
  slot s0 size 24 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i8 1
  v3 = iconst.i8 2
  store v2, v1 align 0 tbaa 9
  store v3, v1+1 align 0 tbaa 10
  v4 = ptradd v1+1
  v5 = ptradd v1+8
  v6 = call.i64 @f(v1, v4, v5, v0) : (ptr, ptr, ptr, i64) -> i64
  ret v6
)";
    let (before, after) = optimized(lir);
    let tf = text_of(&after, "f");
    assert_eq(count_of(&tf, "load.i8"), 2);
    let a: []u64 = [99];
    same_result(&before, &after, "drive", a, 6);
}

// Nested `@owned` loads under `&T` stay frozen across intervening stores, and storing a fresh
// allocation or null into an `@owned` field does not kill `@owned` aliasing for the whole body.
@test
fn owned_nested_frozen_and_fresh_store_keep_classes() {
    let lir = M"(lir ptr 8
sym @malloc fn global ext
sym @nested fn global noinline
sym @grow_keep fn global noinline
sym @drive_nested fn global
fn @nested
  sig (ptr, ptr, i64) -> i64
  ref p0 32 readonly
  owned p0 16
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = ptradd v0+16
  v4 = load.ptr v3 align 3 tbaa 8
  v5 = load.i64 v4 align 3 tbaa 4
  store v2, v1 align 3 tbaa 4
  v6 = load.i64 v4 align 3 tbaa 4
  v7 = add.i64 v5, v6
  ret v7
fn @grow_keep
  sig (ptr, ptr, i64, i8) -> i64
  ref p0 24 noalias
  owned p0 0
b0(v0: ptr, v1: ptr, v2: i64, v3: i8):
  v4 = load.ptr v0 align 3 tbaa 8
  v5 = load.i64 v4 align 3 tbaa 4
  store v2, v1 align 3 tbaa 4
  v6 = load.i64 v4 align 3 tbaa 4
  br v3, b1, b2
b1: unlikely
  v7 = iconst.i64 64
  v8 = call.ptr @malloc(v7) : (i64) -> ptr
  store v8, v0 align 3 tbaa 8
  jmp b2
b2:
  v9 = add.i64 v5, v6
  ret v9
fn @drive_nested
  sig (i64) -> i64
  slot s0 size 32 align 3
  slot s1 size 8 align 3
  slot s2 size 8 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = iconst.i64 7
  store v4, v2 align 3 tbaa 4
  store v2, v1+16 align 3 tbaa 8
  v5 = call.i64 @nested(v1, v3, v0) : (ptr, ptr, i64) -> i64
  ret v5
)";
    let (before, after) = optimized(lir);
    let tn = text_of(&after, "nested");
    assert_eq(count_of(&tn, "load.i64"), 1);
    let tg = text_of(&after, "grow_keep");
    assert_eq(count_of(&tg, "load.i64"), 1);
    let a: []u64 = [99];
    same_result(&before, &after, "drive_nested", a, 14);
}

// `__sc_preempt_check` carries only `FX_PREEMPT`: it is never eliminated or hoisted, still clobbers
// shared (`CL_OTHER`) loads, and preserves exclusive (`noalias`), `@owned`, and local-slot loads across
// a preemption tick.
@test
fn preempt_check_preserves_exclusive_and_owned_loads() {
    let lir = M"(lir ptr 8
sym @__sc_preempt_check fn global ext
sym @f fn global noinline
fn @f
  sig (ptr, ptr) -> i64
  ref p0 24 noalias
  owned p0 0
b0(v0: ptr, v1: ptr):
  v2 = load.ptr v0 align 3 tbaa 8
  v3 = load.i64 v2 align 3 tbaa 4
  v4 = load.i64 v1 align 3 tbaa 4
  v5 = call.i32 @__sc_preempt_check() : () -> i32
  v6 = load.i64 v2 align 3 tbaa 4
  v7 = load.i64 v1 align 3 tbaa 4
  v8 = add.i64 v3, v6
  v9 = add.i64 v4, v7
  v10 = add.i64 v8, v9
  ret v10
)";
    let (_, after) = optimized(lir);
    let tf = text_of(&after, "f");
    // The preemption call itself stays, the shared `v1` load reloads (2 loads from v1), while the
    // `@owned` `v2` load forwards across `__sc_preempt_check` (1 load from v2 -> 3 total i64 loads).
    assert(tf.contains("__sc_preempt_check"), tf.as_str());
    assert_eq(count_of(&tf, "load.i64"), 3);
}

// A direct call whose parameter span overlaps an `@owned` pointer field and returns a pointer (e.g.
// `Vector::index_mut`) lets a `CL_OTHER` alias into the buffer survive the call, so `owned_seeds` must
// drop that field's `@owned` class and `sink_copies` must not sink a copy past a store through the return.
@test
fn owned_buffer_call_returning_alias_prevents_copy_sinking() {
    let lir = M"(lir ptr 8
sym @elem_mut fn global noinline
sym @read_slot fn global noinline
sym @step fn global noinline
sym @driver fn global
fn @elem_mut
  sig (ptr, i64) -> ptr
b0(v0: ptr, v1: i64):
  v2 = load.ptr v0 align 3 tbaa 8
  v3 = ptradd v2, v1 * 32
  ret v3
fn @read_slot
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i64 v0+8 align 3 tbaa 4
  ret v1
fn @step
  sig (ptr, i64) -> i64
  ref p0 16 noalias
  owned p0 0
  slot s0 size 32 align 3
b0(v0: ptr, v1: i64):
  v2 = load.ptr v0 align 3 tbaa 8
  v3 = ptradd v2, v1 * 32
  v4 = slotaddr s0
  v5 = iconst.i64 32
  memcpy.overlap v4, v3, v5
  v6 = load.i64 v4 align 3 tbaa 4
  v7 = iconst.i64 0
  v8 = call.ptr @elem_mut(v0, v1) : (ptr, i64) -> ptr
  v9 = iconst.i64 99
  store v9, v8+8 align 3 tbaa 4
  v10 = icmp.ne v6, v7
  br v10, b1, b2
b1:
  v11 = call.i64 @read_slot(v4) : (ptr) -> i64
  ret v11
b2:
  ret v7
fn @driver
  sig () -> i64
  slot s0 size 16 align 3
  slot s1 size 32 align 3
b0:
  v0 = slotaddr s0
  v1 = slotaddr s1
  v2 = iconst.i64 1
  v3 = iconst.i64 10
  v4 = iconst.i64 0
  store v2, v1 align 3 tbaa 4
  store v3, v1+8 align 3 tbaa 4
  store v1, v0 align 3 tbaa 8
  v5 = call.i64 @step(v0, v4) : (ptr, i64) -> i64
  ret v5
)";
    let (before, after) = optimized(lir);
    verified(&after);
    let none: []u64 = [];
    same_result(&before, &after, "driver", none, 10);
}

// Non-escaping constant-size `malloc`/`calloc` freed once on every non-null path promotes to a private
// stack slot (`heap2stack`) and scalarizes; escaping or out-of-bounds-offset allocations stay on the heap.
@test
fn heap2stack_promotes_read_allocs_and_keeps_escaping() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @malloc fn global
sym @calloc fn global
sym @free fn global
sym @abort fn global
sym @pair_malloc fn global
sym @zero_calloc fn global
sym @escapes fn global
sym @oob_ptradd fn global
fn @pair_malloc
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.ptr 0
  v3 = iconst.i64 16
  v4 = call.ptr @malloc(v3) : (i64) -> ptr
  v5 = icmp.eq v4, v2
  br v5, b1, b2
b1: unlikely
  call @abort() : () -> void
  unreachable
b2:
  store v0, v4 align 3
  v6 = ptradd v4+8
  store v1, v6 align 3
  v7 = load.i64 v4 align 3
  v8 = load.i64 v6 align 3
  v9 = add.i64 v7, v8
  call @free(v4) : (ptr) -> void
  ret v9
fn @zero_calloc
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 2
  v2 = iconst.i64 8
  v3 = call.ptr @calloc(v1, v2) : (i64, i64) -> ptr
  store v0, v3 align 3
  v4 = ptradd v3+8
  v5 = load.i64 v4 align 3
  v6 = load.i64 v3 align 3
  v7 = add.i64 v5, v6
  call @free(v3) : (ptr) -> void
  ret v7
fn @escapes
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 8
  v3 = call.ptr @malloc(v2) : (i64) -> ptr
  store v1, v3 align 3
  store v3, v0 align 3
  v4 = load.i64 v3 align 3
  call @free(v3) : (ptr) -> void
  ret v4
fn @oob_ptradd
  sig (i8, i64) -> i64
b0(v0: i8, v1: i64):
  v2 = iconst.i64 8
  v3 = call.ptr @malloc(v2) : (i64) -> ptr
  store v1, v3 align 3
  br v0, b1, b2
b1:
  v4 = ptradd v3+16
  v5 = load.i64 v4 align 3
  call @free(v3) : (ptr) -> void
  ret v5
b2:
  v6 = load.i64 v3 align 3
  call @free(v3) : (ptr) -> void
  ret v6
)",
    );
    verified(&a);
    let tm = text_of(&a, "pair_malloc");
    assert(!tm.contains("@malloc") && !tm.contains("@free") && !tm.contains("slot "), tm.as_str());
    let tc = text_of(&a, "zero_calloc");
    assert(!tc.contains("@calloc") && !tc.contains("@free") && !tc.contains("slot "), tc.as_str());
    assert(text_of(&a, "escapes").contains("@malloc"), text_of(&a, "escapes").as_str());
    assert(text_of(&a, "oob_ptradd").contains("@malloc"), text_of(&a, "oob_ptradd").as_str());
    let a1: []u64 = [17, 25];
    same_result(&b, &a, "pair_malloc", a1, 42);
    let a2: []u64 = [99];
    same_result(&b, &a, "zero_calloc", a2, 99);
}

// Read-only dynamic-size heap copy forwarding (`heapfwd`): `p = malloc(n); memcpy(p, src, n);
// memcmp(p, other, n); free(p)` reads `src` directly and drops `malloc`/`memcpy`/`free`. When an
// intervening store may overwrite `src`, the copy stays.
@test
fn heap_fwd_forwards_readonly_dynamic_copy_and_drops_alloc() {
    let lir = M"(lir ptr 8
sym @malloc fn global
sym @free fn global
sym @memcmp fn global
sym @cmp_clone fn global
sym @cmp_mutated fn global

fn @cmp_clone
  sig (ptr, ptr, i64) -> i32
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = call.ptr @malloc(v2) : (i64) -> ptr
  memcpy v3, v0, v2
  v4 = call.i32 @memcmp(v3, v1, v2) : (ptr, ptr, i64) -> i32
  call @free(v3) : (ptr) -> void
  ret v4

fn @cmp_mutated
  sig (ptr, ptr, i64) -> i32
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = call.ptr @malloc(v2) : (i64) -> ptr
  memcpy v3, v0, v2
  v4 = iconst.i8 0
  store v4, v0 align 0
  v5 = call.i32 @memcmp(v3, v1, v2) : (ptr, ptr, i64) -> i32
  call @free(v3) : (ptr) -> void
  ret v5
)";
    let a = optimized_only(lir);
    let tc = text_of(&a, "cmp_clone");
    assert(!tc.contains("@malloc") && !tc.contains("memcpy") && !tc.contains("@free"), tc.as_str());
    assert(tc.contains("@memcmp(v0, v1, v2)"), tc.as_str());
    let tm = text_of(&a, "cmp_mutated");
    assert(tm.contains("@malloc") && tm.contains("memcpy") && tm.contains("@free"), tm.as_str());
}

// Post-LIR-inline `dead_allocs` promotes dynamic bounded allocations (`O_ASSUME`, branch guards, `min`
// selects), `phi(alloc, null)` guarded frees, multi-free early-return paths, non-escaping helper callees,
// and bounded `realloc` chains to private stack slots while keeping unbounded, oversized, escaping, and
// double-free allocations on the heap.
@test
fn heap2stack_dynamic_bounds_and_control_flow() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @malloc fn global
sym @realloc fn global
sym @free fn global
sym @sink_ptr data global
data @sink_ptr size 8 align 3 bytes 0000000000000000
sym @helper_read fn local noinline
sym @helper_escape fn local noinline
sym @dyn_assume fn global
sym @dyn_branch fn global
sym @dyn_min fn global
sym @phi_alloc_null fn global
sym @multi_free fn global
sym @call_no_escape fn global
sym @bounded_realloc fn global
sym @unbounded_dyn fn global
sym @too_large_dyn fn global
sym @escaping_callee fn global
sym @double_free_path fn global
sym @diamond_fallthrough fn global

fn @helper_read
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i64 v0 align 3
  v2 = iconst.i64 7
  v3 = add.i64 v1, v2
  ret v3

fn @helper_escape
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = symaddr @sink_ptr
  store v0, v1 align 3
  v2 = load.i64 v0 align 3
  ret v2

fn @dyn_assume
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 16
  v4 = icmp.ule v0, v3
  assume v4
  v5 = iconst.i64 8
  v6 = mul.i64 v0, v5
  v7 = call.ptr @malloc(v6) : (i64) -> ptr
  store v1, v7 align 3
  v8 = ptradd v7+8
  store v2, v8 align 3
  v9 = iconst.i64 1
  v10 = and.i64 v0, v9
  v11 = ptradd v7, v10 * 8
  v12 = load.i64 v11 align 3
  call @free(v7) : (ptr) -> void
  ret v12

fn @dyn_branch
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 8
  v4 = icmp.ule v0, v3
  br v4, b1, b2
b1:
  v5 = iconst.i64 8
  v6 = mul.i64 v0, v5
  v7 = call.ptr @malloc(v6) : (i64) -> ptr
  store v1, v7 align 3
  v8 = ptradd v7+8
  store v2, v8 align 3
  v9 = iconst.i64 1
  v10 = and.i64 v0, v9
  v11 = ptradd v7, v10 * 8
  v12 = load.i64 v11 align 3
  call @free(v7) : (ptr) -> void
  ret v12
b2:
  v13 = iconst.i64 0
  ret v13

fn @dyn_min
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 12
  v4 = icmp.ult v0, v3
  v5 = select.i64 v4, v0, v3
  v6 = iconst.i64 4
  v7 = mul.i64 v5, v6
  v8 = call.ptr @malloc(v7) : (i64) -> ptr
  v9 = trunc.i32 v1
  store v9, v8 align 2
  v10 = ptradd v8+4
  v11 = trunc.i32 v2
  store v11, v10 align 2
  v12 = iconst.i64 1
  v13 = and.i64 v0, v12
  v14 = ptradd v8, v13 * 4
  v15 = load.i32 v14 align 2
  v16 = zext.i64 v15
  call @free(v8) : (ptr) -> void
  ret v16

fn @phi_alloc_null
  sig (i8, i64) -> i64
b0(v0: i8, v1: i64):
  br v0, b1, b2
b1:
  v2 = iconst.i64 16
  v3 = call.ptr @malloc(v2) : (i64) -> ptr
  store v1, v3 align 3
  jmp b3(v3)
b2:
  v4 = iconst.ptr 0
  jmp b3(v4)
b3(v5: ptr):
  v6 = iconst.ptr 0
  v7 = icmp.ne v5, v6
  br v7, b4, b5
b4:
  v8 = load.i64 v5 align 3
  call @free(v5) : (ptr) -> void
  ret v8
b5:
  v9 = iconst.i64 5
  ret v9

fn @multi_free
  sig (i8, i64, i64) -> i64
b0(v0: i8, v1: i64, v2: i64):
  v3 = iconst.i64 16
  v4 = call.ptr @malloc(v3) : (i64) -> ptr
  store v1, v4 align 3
  v5 = ptradd v4+8
  store v2, v5 align 3
  br v0, b1, b2
b1:
  v6 = load.i64 v4 align 3
  call @free(v4) : (ptr) -> void
  ret v6
b2:
  v7 = load.i64 v5 align 3
  call @free(v4) : (ptr) -> void
  ret v7

fn @call_no_escape
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 16
  v2 = call.ptr @malloc(v1) : (i64) -> ptr
  store v0, v2 align 3
  v3 = call.i64 @helper_read(v2) : (ptr) -> i64
  call @free(v2) : (ptr) -> void
  ret v3

fn @bounded_realloc
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 8
  v3 = call.ptr @malloc(v2) : (i64) -> ptr
  store v0, v3 align 3
  v4 = iconst.i64 16
  v5 = call.ptr @realloc(v3, v4) : (ptr, i64) -> ptr
  v6 = ptradd v5+8
  store v1, v6 align 3
  v7 = load.i64 v5 align 3
  v8 = load.i64 v6 align 3
  v9 = add.i64 v7, v8
  call @free(v5) : (ptr) -> void
  ret v9

fn @unbounded_dyn
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 8
  v4 = mul.i64 v0, v3
  v5 = call.ptr @malloc(v4) : (i64) -> ptr
  store v1, v5 align 3
  v6 = ptradd v5+8
  store v2, v6 align 3
  v7 = iconst.i64 1
  v8 = and.i64 v0, v7
  v9 = ptradd v5, v8 * 8
  v10 = load.i64 v9 align 3
  call @free(v5) : (ptr) -> void
  ret v10

fn @too_large_dyn
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 100
  v4 = icmp.ule v0, v3
  assume v4
  v5 = iconst.i64 8
  v6 = mul.i64 v0, v5
  v7 = call.ptr @malloc(v6) : (i64) -> ptr
  store v1, v7 align 3
  v8 = ptradd v7+8
  store v2, v8 align 3
  v9 = iconst.i64 1
  v10 = and.i64 v0, v9
  v11 = ptradd v7, v10 * 8
  v12 = load.i64 v11 align 3
  call @free(v7) : (ptr) -> void
  ret v12

fn @escaping_callee
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 16
  v2 = call.ptr @malloc(v1) : (i64) -> ptr
  store v0, v2 align 3
  v3 = call.i64 @helper_escape(v2) : (ptr) -> i64
  call @free(v2) : (ptr) -> void
  ret v3

fn @double_free_path
  sig (i8, i64) -> i64
b0(v0: i8, v1: i64):
  v2 = iconst.i64 16
  v3 = call.ptr @malloc(v2) : (i64) -> ptr
  store v1, v3 align 3
  v4 = load.i64 v3 align 3
  call @free(v3) : (ptr) -> void
  br v0, b1, b2
b1:
  call @free(v3) : (ptr) -> void
  ret v4
b2:
  ret v4

fn @diamond_fallthrough
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 8
  v4 = icmp.ule v0, v3
  br v4, b2, b1
b1:
  jmp b2
b2:
  v5 = iconst.i64 8
  v6 = mul.i64 v0, v5
  v7 = call.ptr @malloc(v6) : (i64) -> ptr
  store v1, v7 align 3
  v8 = ptradd v7+8
  store v2, v8 align 3
  v9 = iconst.i64 1
  v10 = and.i64 v0, v9
  v11 = ptradd v7, v10 * 8
  v12 = load.i64 v11 align 3
  call @free(v7) : (ptr) -> void
  ret v12
)",
    );
    verified(&a);
    // Promoted functions drop `@malloc`/`@realloc`/`@free`.
    let t_da = text_of(&a, "dyn_assume");
    assert(!t_da.contains("@malloc") && !t_da.contains("@free"), t_da.as_str());
    let t_db = text_of(&a, "dyn_branch");
    assert(!t_db.contains("@malloc") && !t_db.contains("@free"), t_db.as_str());
    let t_dm = text_of(&a, "dyn_min");
    assert(!t_dm.contains("@malloc") && !t_dm.contains("@free"), t_dm.as_str());
    let t_pn = text_of(&a, "phi_alloc_null");
    assert(!t_pn.contains("@malloc") && !t_pn.contains("@free"), t_pn.as_str());
    let t_mf = text_of(&a, "multi_free");
    assert(!t_mf.contains("@malloc") && !t_mf.contains("@free"), t_mf.as_str());
    let t_ne = text_of(&a, "call_no_escape");
    assert(!t_ne.contains("@malloc") && !t_ne.contains("@free"), t_ne.as_str());
    let t_br = text_of(&a, "bounded_realloc");
    assert(!t_br.contains("@malloc") && !t_br.contains("@realloc") && !t_br.contains("@free"), t_br.as_str());
    // Negative cases keep heap allocation.
    assert(text_of(&a, "unbounded_dyn").contains("@malloc"), text_of(&a, "unbounded_dyn").as_str());
    assert(text_of(&a, "too_large_dyn").contains("@malloc"), text_of(&a, "too_large_dyn").as_str());
    assert(text_of(&a, "escaping_callee").contains("@malloc"), text_of(&a, "escaping_callee").as_str());
    assert(text_of(&a, "double_free_path").contains("@malloc"), text_of(&a, "double_free_path").as_str());
    assert(text_of(&a, "diamond_fallthrough").contains("@malloc"), text_of(&a, "diamond_fallthrough").as_str());
    // Exact runtime equivalence across inputs.
    let a_da: []u64 = [4, 77, 99];
    same_result(&b, &a, "dyn_assume", a_da, 77);
    let a_da1: []u64 = [5, 77, 99];
    same_result(&b, &a, "dyn_assume", a_da1, 99);
    let a_db1: []u64 = [3, 88, 44];
    same_result(&b, &a, "dyn_branch", a_db1, 44);
    let a_db0: []u64 = [12, 88, 44];
    same_result(&b, &a, "dyn_branch", a_db0, 0);
    let a_dm: []u64 = [50, 123, 456];
    same_result(&b, &a, "dyn_min", a_dm, 123);
    let a_dm1: []u64 = [51, 123, 456];
    same_result(&b, &a, "dyn_min", a_dm1, 456);
    let a_pn1: []u64 = [1, 61];
    same_result(&b, &a, "phi_alloc_null", a_pn1, 61);
    let a_pn0: []u64 = [0, 61];
    same_result(&b, &a, "phi_alloc_null", a_pn0, 5);
    let a_mf1: []u64 = [1, 11, 22];
    same_result(&b, &a, "multi_free", a_mf1, 11);
    let a_mf0: []u64 = [0, 11, 22];
    same_result(&b, &a, "multi_free", a_mf0, 22);
    let a_ne: []u64 = [35];
    same_result(&b, &a, "call_no_escape", a_ne, 42);
    let a_br: []u64 = [19, 23];
    same_result(&b, &a, "bounded_realloc", a_br, 42);
}
