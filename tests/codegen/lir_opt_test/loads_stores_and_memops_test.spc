// LIR optimizer tests for load/store forwarding, DSE, and memops.
import tests::codegen::lir_opt_test::helpers as *;
import lir::ir as *;
import lir::parse as lparse;
import lir::eval as leval;
import lir::opt as lopt;
import lir::run as lrun;
import lir::inline as il;
import lir::loops as lu;
import tests::harness as h;

// A copy of the bytes another copy wrote, no write since, copies from that copy's source (written later,
// so not one slot with the copy's); the first copy then goes, its slot read by nothing else. Not after a store into the source, nor from a move whose
// source and destination overlap (its source holds other bytes after it).
@test
fn a_copy_of_a_copy_reads_the_first_source() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @sum fn global noinline
sym @chain fn global
sym @stored fn global
sym @shifted fn global
fn @sum
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i64 v0 align 3
  v2 = load.i64 v0+8 align 3
  v3 = iconst.i64 1000
  v4 = mul.i64 v2, v3
  v5 = add.i64 v1, v4
  ret v5
fn @chain
  sig (i64, i64) -> i64
  slot s0 size 16 align 3
  slot s1 size 16 align 3
  slot s2 size 16 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = slotaddr s2
  v5 = iconst.i64 16
  store v0, v2 align 3
  store v1, v2+8 align 3
  memcpy.overlap v3, v2, v5
  memcpy.overlap v4, v3, v5
  v6 = iconst.i64 0
  store v6, v2 align 3
  v7 = call.i64 @sum(v4) : (ptr) -> i64
  v8 = call.i64 @sum(v2) : (ptr) -> i64
  v9 = add.i64 v7, v8
  ret v9
fn @stored
  sig (i64, i64) -> i64
  slot s0 size 16 align 3
  slot s1 size 16 align 3
  slot s2 size 16 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = slotaddr s2
  v5 = iconst.i64 16
  store v0, v2 align 3
  store v1, v2+8 align 3
  memcpy v3, v2, v5
  store v1, v2 align 3
  memcpy v4, v3, v5
  v6 = call.i64 @sum(v4) : (ptr) -> i64
  v7 = call.i64 @sum(v2) : (ptr) -> i64
  v8 = add.i64 v6, v7
  ret v8
fn @shifted
  sig (i64, i64) -> i64
  slot s0 size 24 align 3
  slot s1 size 16 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = iconst.i64 16
  store v0, v2 align 3
  store v1, v2+8 align 3
  store v1, v2+16 align 3
  v5 = ptradd v2+8
  memcpy.overlap v5, v2, v4
  memcpy.overlap v3, v5, v4
  v6 = call.i64 @sum(v3) : (ptr) -> i64
  ret v6
)",
    );
    let c = text_of(&a, "chain");
    let at = c.as_str().find("memcpy");
    assert(at >= 0 && c.as_str().slice(at as usize + 1, c.len()).find("memcpy") < 0, c.as_str());
    let x: []u64 = [7, 9];
    same_result(&b, &a, "chain", x, 9007 + 9000);
    same_result(&b, &a, "stored", x, 9007 + 9009);
    same_result(&b, &a, "shifted", x, 9007);
}

// A store that a later store to the same bytes overwrites, with no read between, goes (`@rng`: one
// store of the state stays); a load between (`@peek`) or a copy that reads the place (`@copy`, which
// becomes a load and a store) keeps it.
@test
fn a_store_a_later_store_overwrites_goes() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @rng fn global noinline
sym @peek fn global noinline
sym @copy fn global noinline
sym @drive fn global
fn @rng
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = iconst.i64 13
  v2 = iconst.i64 7
  v3 = load.i64 v0 align 3
  v4 = shl.i64 v3, v1
  v5 = xor.i64 v3, v4
  store v5, v0 align 3
  v6 = lshr.i64 v5, v2
  v7 = xor.i64 v5, v6
  store v7, v0 align 3
  ret v7
fn @peek
  sig (ptr, ptr) -> i64
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 5
  v3 = iconst.i64 9
  store v2, v0 align 3
  v4 = load.i64 v1 align 3
  store v3, v0 align 3
  ret v4
fn @copy
  sig (ptr, ptr) -> i64
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 5
  v3 = iconst.i64 9
  v4 = iconst.i64 8
  store v2, v0 align 3
  memcpy v1, v0, v4
  store v3, v0 align 3
  v5 = load.i64 v1 align 3
  ret v5
fn @drive
  sig () -> i64
  slot s0 size 8 align 3
  slot s1 size 8 align 3
b0:
  v0 = slotaddr s0
  v1 = slotaddr s1
  v2 = iconst.i64 3
  store v2, v0 align 3
  v3 = call.i64 @rng(v0) : (ptr) -> i64
  v4 = call.i64 @peek(v0, v0) : (ptr, ptr) -> i64
  v5 = call.i64 @copy(v0, v1) : (ptr, ptr) -> i64
  v6 = load.i64 v0 align 3
  v7 = add.i64 v3, v4
  v8 = add.i64 v7, v5
  v9 = add.i64 v8, v6
  ret v9
)",
    );
    let r = text_of(&a, "rng");
    assert(count_of(&r, "store") == 1, r.as_str());
    let p = text_of(&a, "peek");
    assert(count_of(&p, "store") == 2, p.as_str());
    let c = text_of(&a, "copy");
    assert(count_of(&c, "store v2") == 1, c.as_str());
    let none: []u64 = [];
    same_result(&b, &a, "drive", none, 24790);
}

// A fill whose bytes the stores through its address after it all write, with no read between, goes
// (`@cover`, more stores than `overwrite` keeps); a byte no store writes (`@gap`) or a load between
// (`@read`) keeps it.
@test
fn a_fill_later_stores_overwrite_goes() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @cover fn global noinline
sym @gap fn global noinline
sym @read fn global noinline
sym @drive fn global
fn @cover
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = iconst.i8 0
  v3 = iconst.i64 80
  memset v0, v2, v3
  store v1, v0+8 align 3
  store v1, v0+0 align 3
  store v1, v0+16 align 3
  store v1, v0+24 align 3
  store v1, v0+32 align 3
  store v1, v0+40 align 3
  store v1, v0+48 align 3
  store v1, v0+56 align 3
  store v1, v0+64 align 3
  store v1, v0+72 align 3
  ret
fn @gap
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = iconst.i8 0
  v3 = iconst.i64 24
  memset v0, v2, v3
  store v1, v0 align 3
  v4 = trunc.i32 v1
  store v4, v0+8 align 3
  store v1, v0+16 align 3
  ret
fn @read
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i8 0
  v3 = iconst.i64 16
  memset v0, v2, v3
  store v1, v0 align 3
  v4 = load.i64 v0+8 align 3
  store v1, v0+8 align 3
  ret v4
fn @drive
  sig (i64) -> i64
  slot s0 size 80 align 3
b0(v0: i64):
  v1 = slotaddr s0
  call @cover(v1, v0) : (ptr, i64) -> void
  v2 = load.i64 v1+16 align 3
  v3 = iconst.i64 -1
  call @gap(v1, v3) : (ptr, i64) -> void
  v4 = load.i64 v1+8 align 3
  v5 = call.i64 @read(v1, v0) : (ptr, i64) -> i64
  v6 = add.i64 v2, v4
  v7 = add.i64 v6, v5
  ret v7
)",
    );
    assert(!text_of(&a, "cover").contains("memset"), text_of(&a, "cover").as_str());
    assert(text_of(&a, "gap").contains("memset"), text_of(&a, "gap").as_str());
    assert(text_of(&a, "read").contains("memset"), text_of(&a, "read").as_str());
    let args: []u64 = [5];
    same_result(&b, &a, "drive", args, 5 + 0xFFFFFFFF);
}

// A body's stores past the ones `overwrite` keeps go as they do alone after a body whose last fill has
// the index of one of them (`@fill`): the fill of an earlier body is not one of the later's.
@test
fn an_earlier_bodys_fill_keeps_no_store_of_a_later_one() {
    let keep = M"(fn @keep
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = iconst.i8 0
  v3 = iconst.i64 16
  store v1, v0 align 3
  store v3, v0+8 align 3
  store v3, v0+16 align 3
  store v3, v0+24 align 3
  store v3, v0+32 align 3
  store v3, v0+40 align 3
  store v3, v0+48 align 3
  store v3, v0+56 align 3
  store v2, v0+64 align 0
  store v1, v0 align 3
  ret
)";
    let fill = M"(lir ptr 8
sym @fill fn global noinline
sym @keep fn global noinline
fn @fill
  sig (ptr) -> void
b0(v0: ptr):
  v1 = iconst.i8 0
  v2 = iconst.i64 16
  memset v0, v1, v2
  ret
)";
    let (_, a) = optimized(format("{}{}", fill, keep).as_str());
    let (_, one) = optimized(format("lir ptr 8\nsym @keep fn global noinline\n{}", keep).as_str());
    assert(text_of(&a, "keep") == text_of(&one, "keep"), text_of(&a, "keep").as_str());
}

// A store into an exclusive reference's referent that a later store overwrites goes across a call that
// cannot reach that memory (`@over`: one store stays); not when the call takes the reference (`@lent`,
// whose callee reads it), nor when the reference is a shared one, which the callee may reach (`@shared`),
// nor when the call may panic (`@risky`): a panic may unwind to code that reads the first value.
@test
fn a_store_a_later_store_overwrites_goes_across_a_call() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @tick fn global noinline
sym @peek fn global noinline
sym @over fn global noinline
sym @lent fn global noinline
sym @shared fn global noinline
sym @check fn global noinline
sym @risky fn global noinline
sym @drive fn global
sym @n data global
data @n size 8 align 3
fn @tick
  sig () -> void
b0:
  v0 = symaddr @n
  v1 = load.i64 v0 align 3
  v2 = iconst.i64 1
  v3 = add.i64 v1, v2
  store v3, v0 align 3
  ret
fn @peek
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i64 v0 align 3
  ret v1
fn @over
  sig (ptr) -> void
  ref p0 8 noalias
b0(v0: ptr):
  v1 = iconst.i64 5
  v2 = iconst.i64 9
  store v1, v0 align 3
  call @tick() : () -> void
  store v2, v0 align 3
  ret
fn @lent
  sig (ptr) -> i64
  ref p0 8 noalias
b0(v0: ptr):
  v1 = iconst.i64 5
  v2 = iconst.i64 9
  store v1, v0 align 3
  v3 = call.i64 @peek(v0) : (ptr) -> i64
  store v2, v0 align 3
  ret v3
fn @shared
  sig (ptr) -> void
b0(v0: ptr):
  v1 = iconst.i64 5
  v2 = iconst.i64 9
  store v1, v0 align 3
  call @tick() : () -> void
  store v2, v0 align 3
  ret
fn @check
  sig (i64) -> void
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.eq v0, v1
  br v2, b1, b2
b1: cold
  panic "attempt to divide by zero"
b2:
  ret
fn @risky
  sig (ptr) -> void
  ref p0 8 noalias
b0(v0: ptr):
  v1 = iconst.i64 5
  v2 = iconst.i64 9
  v3 = iconst.i64 1
  store v1, v0 align 3
  call @check(v3) : (i64) -> void
  store v2, v0 align 3
  ret
fn @drive
  sig () -> i64
  slot s0 size 8 align 3
b0:
  v0 = slotaddr s0
  call @over(v0) : (ptr) -> void
  v1 = call.i64 @lent(v0) : (ptr) -> i64
  call @shared(v0) : (ptr) -> void
  call @risky(v0) : (ptr) -> void
  v2 = load.i64 v0 align 3
  v3 = symaddr @n
  v4 = load.i64 v3 align 3
  v5 = mul.i64 v1, v2
  v6 = add.i64 v5, v4
  ret v6
)",
    );
    let o = text_of(&a, "over");
    assert(count_of(&o, "store") == 1, o.as_str());
    let l = text_of(&a, "lent");
    assert(count_of(&l, "store") == 2, l.as_str());
    let s = text_of(&a, "shared");
    assert(count_of(&s, "store") == 2, s.as_str());
    let k = text_of(&a, "risky");
    assert(count_of(&k, "store") == 2, k.as_str());
    let none: []u64 = [];
    same_result(&b, &a, "drive", none, 47);
}

// A copy of 8 bytes is a load and a store; the load reads the copy's source slot, so the store that
// fills that slot stays.
@test
fn a_small_copy_is_a_load_and_a_store() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @g fn global noinline
sym @f fn global
fn @g
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i64 v0 align 3
  ret v1
fn @f
  sig (i64) -> i64
  slot s0 size 8 align 3
  slot s1 size 8 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  store v0, v1 align 3
  v3 = iconst.i64 8
  memcpy v2, v1, v3
  v4 = call.i64 @g(v2) : (ptr) -> i64
  ret v4
)",
    );
    let t = text_of(&a, "f");
    assert(!t.contains("memcpy") && t.contains("store v0"), t.as_str());
    let x: []u64 = [42];
    same_result(&b, &a, "f", x, 42);
}

// A loop's carried values pack into a vector whose start values are unrelated: they gather through
// memory at the end of the block that enters the loop, and the gather's stores stay.
@test
fn a_gather_at_a_blocks_end_keeps_its_stores() {
    let (b, a) = optimized_with(
        M"(lir ptr 8
sym @f fn global noinline
sym @top fn global
fn @f
  sig (ptr, i32, i32) -> void
b0(v0: ptr, v1: i32, v2: i32):
  v3 = iconst.i32 1
  v4 = add.i32 v1, v3
  v5 = mul.i32 v1, v1
  v6 = sub.i32 v1, v3
  v7 = iconst.i32 0
  jmp b1(v1, v4, v5, v6, v7)
b1(v8: i32, v9: i32, v10: i32, v11: i32, v12: i32):
  v13 = add.i32 v8, v2
  v14 = add.i32 v9, v2
  v15 = add.i32 v10, v2
  v16 = add.i32 v11, v2
  v17 = add.i32 v12, v3
  v18 = icmp.slt v17, v2
  br v18, b1(v13, v14, v15, v16, v17), b2
b2:
  store v13, v0 align 2
  store v14, v0+4 align 2
  store v15, v0+8 align 2
  store v16, v0+12 align 2
  ret
fn @top
  sig (i32) -> i32
  slot s0 size 16 align 4
b0(v0: i32):
  v1 = slotaddr s0
  v2 = iconst.i32 4
  call @f(v1, v0, v2) : (ptr, i32, i32) -> void
  v3 = load.i32 v1+8 align 2
  v4 = load.i32 v1+12 align 2
  v5 = add.i32 v3, v4
  ret v5
)",
        0,
        false,
        4,
    );
    let t = text_of(&a, "f");
    assert(t.contains("add.v4i32"), t.as_str());
    let x: []u64 = [3];
    same_result(&b, &a, "top", x, 43);
}

// A `memcmp` of a small count whose result only an equality with 0 reads is a compare of loads (a 4-byte
// and a 1-byte one each for 5 bytes, one for 4); a count a branch into the block settles counts too, and a
// load of read-only bytes is their constant. A result an ordering reads is the order of the first pair of
// loads that differs (17 bytes: three pairs); an equality past 64 bytes keeps the call.
@test
fn small_memory_compares_expand() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @memcmp fn global
sym @s data global
sym @r data global
sym @w data global
sym @eq5 fn global
sym @starts fn global
sym @less fn global
sym @long fn global
sym @huge fn global
fn @eq5
  sig (i64) -> i8
b0(v0: i64):
  v1 = symaddr @s
  v2 = symaddr @w
  v3 = iconst.i64 5
  v4 = iconst.i32 0
  v5 = iconst.i8 0
  v6 = ptradd v2, v0 * 1
  v7 = icmp.ne v0, v3
  br v7, b2, b1
b1:
  v8 = call.i32 @memcmp(v6, v1, v0) : (ptr, ptr, i64) -> i32
  v9 = icmp.eq v8, v4
  ret v9
b2:
  ret v5
fn @starts
  sig (i64) -> i8
b0(v0: i64):
  v1 = symaddr @r
  v2 = symaddr @w
  v3 = iconst.i64 4
  v4 = iconst.i32 0
  v5 = ptradd v2, v0 * 1
  v6 = call.i32 @memcmp(v5, v1, v3) : (ptr, ptr, i64) -> i32
  v7 = icmp.ne v4, v6
  ret v7
fn @less
  sig (i64) -> i8
b0(v0: i64):
  v1 = symaddr @s
  v2 = symaddr @w
  v3 = iconst.i64 5
  v4 = iconst.i32 0
  v5 = ptradd v2, v0 * 1
  v6 = call.i32 @memcmp(v5, v1, v3) : (ptr, ptr, i64) -> i32
  v7 = icmp.slt v6, v4
  ret v7
fn @long
  sig (i64) -> i8
b0(v0: i64):
  v1 = symaddr @s
  v2 = symaddr @w
  v3 = iconst.i64 17
  v4 = iconst.i32 0
  v5 = ptradd v2, v0 * 1
  v6 = call.i32 @memcmp(v5, v1, v3) : (ptr, ptr, i64) -> i32
  v7 = icmp.sgt v6, v4
  ret v7
fn @huge
  sig (i64) -> i8
b0(v0: i64):
  v1 = symaddr @s
  v2 = symaddr @w
  v3 = iconst.i64 65
  v4 = iconst.i32 0
  v5 = ptradd v2, v0 * 1
  v6 = call.i32 @memcmp(v5, v1, v3) : (ptr, ptr, i64) -> i32
  v7 = icmp.eq v6, v4
  ret v7
data @s size 40 align 0 ro bytes 68656c6c6f68656c6c6f68656c6c6f68656c6c6f0000000000000000000000000000000000000000
data @r size 4 align 0 ro bytes 68747470
data @w size 64 align 0 bytes 68656c6c6f68656c6c6f68656c6c6f68656c6c6f68747470680000000000000000000000000000000000000000000000000000000000000000000000
)",
    );
    let e = text_of(&a, "eq5");
    assert(!e.contains("call") && count_of(&e, "load.i32") == 1 && count_of(&e, "load.i8") == 1, e.as_str());
    let s = text_of(&a, "starts");
    assert(!s.contains("call") && count_of(&s, "load.i32") == 1 && !s.contains("symaddr @r"), s.as_str());
    assert(!text_of(&a, "less").contains("call"), text_of(&a, "less").as_str());
    let g = text_of(&a, "long");
    assert(!g.contains("call") && count_of(&g, "load.i64") == 3, g.as_str());
    assert(text_of(&a, "huge").contains("call"), text_of(&a, "huge").as_str());
    let x: []u64 = [5];
    same_result(&b, &a, "eq5", x, 1);
    let y: []u64 = [4];
    same_result(&b, &a, "eq5", y, 0);
    let z: []u64 = [20];
    same_result(&b, &a, "starts", z, 0);
    let z2: []u64 = [19];
    same_result(&b, &a, "starts", z2, 1);
    // `w` from each offset against "hellohello...": equal, a lower first byte, a higher one, a higher later
    // byte; the 17-byte compare differs in its first, middle and last pairs.
    let offs: [u64; 8] = [0, 1, 2, 10, 15, 20, 24, 28];
    let less: [u64; 8] = [0, 1, 0, 0, 0, 0, 1, 1];
    let more: [u64; 8] = [0, 0, 1, 1, 1, 1, 0, 0];
    for q in 0..8 {
        let o: []u64 = [offs[q]];
        same_result(&b, &a, "less", o, less[q]);
        same_result(&b, &a, "long", o, more[q]);
    }
}

// A store of part of a constant's bytes keeps the others: one store set two 4-byte fields (a vector's
// length and capacity on a 32-bit target), a store sets one, a load of the other reads the constant's
// part, low or high. A call or a store of another type between the stores may write them: the load
// does not read the constant's part.
@test
fn a_partly_overwritten_constant_keeps_its_other_bytes() {
    let (_b, a) = optimized(
        M"(lir ptr 4
sym @low fn global
sym @high fn global
sym @called fn global
sym @tagged fn global
sym @opaque fn global
fn @low
  sig (ptr, i32) -> i32
b0(v0: ptr, v1: i32):
  v2 = iconst.i64 30064771077
  store v2, v0 align 3
  store v1, v0+4 align 2
  v3 = load.i32 v0 align 2
  ret v3
fn @high
  sig (ptr, i32) -> i32
b0(v0: ptr, v1: i32):
  v2 = iconst.i64 30064771077
  store v2, v0 align 3
  store v1, v0 align 2
  v3 = load.i32 v0+4 align 2
  ret v3
fn @called
  sig (ptr, i32) -> i32
b0(v0: ptr, v1: i32):
  v2 = iconst.i64 30064771077
  store v2, v0 align 3
  call @opaque() : () -> void
  store v1, v0+4 align 2
  v3 = load.i32 v0 align 2
  ret v3
fn @tagged
  sig (ptr, i32) -> i32
b0(v0: ptr, v1: i32):
  v2 = iconst.i64 30064771077
  store v2, v0 align 3
  v3 = iconst.i16 9
  store v3, v0 align 1 tbaa 2
  store v1, v0+4 align 2
  v4 = load.i32 v0 align 2
  ret v4
)",
    );
    let l = text_of(&a, "low");
    assert(!l.contains("load") && l.contains("iconst.i32 5"), l.as_str());
    let h = text_of(&a, "high");
    assert(!h.contains("load") && h.contains("iconst.i32 7"), h.as_str());
    assert(text_of(&a, "called").contains("load"), text_of(&a, "called").as_str());
    assert(!text_of(&a, "tagged").contains("iconst.i32 5"), text_of(&a, "tagged").as_str());
}

// Stores of pieces of one value that cover 2, 4 or 8 of its bytes in order are one store of those bytes:
// bytes, halves in any store order, the high word of a 64-bit value; byte stores in the reverse order store
// the bytes reversed. A load between them keeps them apart, as does a run of 3 bytes.
@test
fn byte_stores_of_one_value_combine() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @le fn global
sym @be fn global
sym @apart fn global
sym @halves fn global
sym @high fn global
sym @be4 fn global
sym @three fn global
fn @le
  sig (ptr, i32) -> void
b0(v0: ptr, v1: i32):
  v2 = iconst.i32 8
  v3 = iconst.i32 16
  v4 = iconst.i32 24
  v5 = trunc.i8 v1
  store v5, v0 align 0
  v6 = lshr.i32 v1, v2
  v7 = trunc.i8 v6
  store v7, v0+1 align 0
  v8 = lshr.i32 v1, v3
  v9 = trunc.i8 v8
  store v9, v0+2 align 0
  v10 = lshr.i32 v1, v4
  v11 = trunc.i8 v10
  store v11, v0+3 align 0
  ret
fn @be
  sig (ptr, i16) -> void
b0(v0: ptr, v1: i16):
  v2 = iconst.i16 8
  v3 = lshr.i16 v1, v2
  v4 = trunc.i8 v3
  store v4, v0+4 align 0
  v5 = trunc.i8 v1
  store v5, v0+5 align 0
  ret
fn @halves
  sig (ptr, i32) -> void
b0(v0: ptr, v1: i32):
  v2 = iconst.i32 16
  v3 = lshr.i32 v1, v2
  v4 = trunc.i16 v3
  store v4, v0+2 align 0
  v5 = trunc.i16 v1
  store v5, v0 align 0
  ret
fn @high
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 32
  v3 = iconst.i64 40
  v4 = iconst.i64 48
  v5 = iconst.i64 56
  v6 = lshr.i64 v1, v2
  v7 = trunc.i8 v6
  store v7, v0+8 align 0
  v8 = lshr.i64 v1, v3
  v9 = trunc.i8 v8
  store v9, v0+9 align 0
  v10 = lshr.i64 v1, v4
  v11 = trunc.i8 v10
  store v11, v0+10 align 0
  v12 = lshr.i64 v1, v5
  v13 = trunc.i8 v12
  store v13, v0+11 align 0
  ret
fn @be4
  sig (ptr, i32) -> void
b0(v0: ptr, v1: i32):
  v2 = iconst.i32 8
  v3 = iconst.i32 16
  v4 = iconst.i32 24
  v5 = lshr.i32 v1, v4
  v6 = trunc.i8 v5
  store v6, v0 align 0
  v7 = lshr.i32 v1, v3
  v8 = trunc.i8 v7
  store v8, v0+1 align 0
  v9 = lshr.i32 v1, v2
  v10 = trunc.i8 v9
  store v10, v0+2 align 0
  v11 = trunc.i8 v1
  store v11, v0+3 align 0
  ret
fn @three
  sig (ptr, i32) -> void
b0(v0: ptr, v1: i32):
  v2 = iconst.i32 8
  v3 = iconst.i32 16
  v4 = trunc.i8 v1
  store v4, v0 align 0
  v5 = lshr.i32 v1, v2
  v6 = trunc.i8 v5
  store v6, v0+1 align 0
  v7 = lshr.i32 v1, v3
  v8 = trunc.i8 v7
  store v8, v0+2 align 0
  ret
fn @apart
  sig (ptr, i16) -> i8
b0(v0: ptr, v1: i16):
  v2 = iconst.i16 8
  v3 = trunc.i8 v1
  store v3, v0 align 0
  v4 = load.i8 v0+1 align 0
  v5 = lshr.i16 v1, v2
  v6 = trunc.i8 v5
  store v6, v0+1 align 0
  ret v4
)",
    );
    let l = text_of(&a, "le");
    assert(count_of(&l, "store ") == 1 && l.contains("store v1, v0 align 0"), l.as_str());
    let e = text_of(&a, "be");
    assert(count_of(&e, "store ") == 1 && e.contains("bswap.i16") && e.contains("v0+4"), e.as_str());
    let g = text_of(&a, "apart");
    assert(count_of(&g, "store ") == 2, g.as_str());
    let h = text_of(&a, "halves");
    assert(count_of(&h, "store ") == 1 && h.contains("store v1, v0 align 0"), h.as_str());
    let hi = text_of(&a, "high");
    assert(count_of(&hi, "store ") == 1 && hi.contains("trunc.i32") && hi.contains("v0+8"), hi.as_str());
    let e4 = text_of(&a, "be4");
    assert(count_of(&e4, "store ") == 1 && e4.contains("bswap.i32"), e4.as_str());
    let th = text_of(&a, "three");
    assert(count_of(&th, "store ") >= 2, th.as_str());
}

// A load of a slot that spans several writes (a tag byte and a payload word, one path filling the payload)
// is a load of each written place combined: the slot then holds values, and the bits each reader takes
// come from their writes.
@test
fn a_load_over_separate_writes_splits() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (i32, i32) -> i32
  slot s0 size 8 align 2
b0(v0: i32, v1: i32):
  v2 = iconst.i64 32
  v3 = slotaddr s0
  v4 = iconst.i8 0
  v5 = iconst.i8 1
  v6 = iconst.i64 4
  v7 = iconst.i32 0
  v8 = add.i32 v0, v1
  v9 = icmp.ult v8, v0
  br v9, b2, b1
b1:
  store v4, v3 align 0
  store v8, v3+4 align 2
  jmp b3
b2:
  store v5, v3 align 0
  v10 = ptradd v3+4
  memset v10, v4, v6
  jmp b3
b3:
  v11 = load.i64 v3 align 0
  v12 = trunc.i8 v11
  v13 = zext.i32 v12
  v14 = icmp.eq v13, v7
  v15 = lshr.i64 v11, v2
  v16 = trunc.i32 v15
  v17 = select.i32 v14, v16, v7
  ret v17
)",
    );
    let f = text_of(&a, "f");
    assert(!f.contains("load") && !f.contains("store") && !f.contains("slot") && !f.contains("shl"), f.as_str());
    let x: []u64 = [3, 4];
    same_result(&b, &a, "f", x, 7);
    let y: []u64 = [0xFFFFFFFF, 2];
    same_result(&b, &a, "f", y, 0);
}

// A select of two loads alike that only it reads, with no write between, is one load of the selected
// address: `@pick` loads once; `@kept` (a store between) and `@both` (a load read again) keep two. The
// results stay.
@test
fn selects_of_loads_load_the_selected_address() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @pick fn global noinline
sym @kept fn global noinline
sym @both fn global noinline
sym @run fn global
sym @x data global
sym @y data global
fn @pick
  sig (i8, ptr, ptr) -> i32
b0(v0: i8, v1: ptr, v2: ptr):
  v3 = load.i32 v1+4 align 2
  v4 = load.i32 v2+4 align 2
  v5 = select.i32 v0, v3, v4
  ret v5
fn @kept
  sig (i8, ptr, ptr) -> i32
b0(v0: i8, v1: ptr, v2: ptr):
  v3 = load.i32 v1+4 align 2
  v4 = iconst.i32 9
  store v4, v1 align 2
  v5 = load.i32 v2+4 align 2
  v6 = select.i32 v0, v3, v5
  ret v6
fn @both
  sig (i8, ptr, ptr) -> i32
b0(v0: i8, v1: ptr, v2: ptr):
  v3 = load.i32 v1+4 align 2
  v4 = load.i32 v2+4 align 2
  v5 = select.i32 v0, v3, v4
  v6 = add.i32 v5, v3
  ret v6
fn @run
  sig () -> i64
b0:
  v0 = symaddr @x
  v1 = symaddr @y
  v2 = iconst.i8 1
  v3 = iconst.i8 0
  v4 = call.i32 @pick(v2, v0, v1) : (i8, ptr, ptr) -> i32
  v5 = call.i32 @pick(v3, v0, v1) : (i8, ptr, ptr) -> i32
  v6 = call.i32 @kept(v3, v0, v1) : (i8, ptr, ptr) -> i32
  v7 = call.i32 @both(v3, v0, v1) : (i8, ptr, ptr) -> i32
  v8 = iconst.i32 1000
  v9 = mul.i32 v4, v8
  v10 = add.i32 v9, v5
  v11 = mul.i32 v10, v8
  v12 = add.i32 v11, v6
  v13 = mul.i32 v12, v8
  v14 = add.i32 v13, v7
  v15 = zext.i64 v14
  ret v15
data @x size 8 align 2 bytes 0000000003000000
data @y size 8 align 2 bytes 0000000005000000
)",
    );
    let p = text_of(&a, "pick");
    let k = text_of(&a, "kept");
    let o = text_of(&a, "both");
    assert(p.find("load") == p.rfind("load"), p.as_str());
    assert(k.find("load") != k.rfind("load"), k.as_str());
    assert(o.find("load") != o.rfind("load"), o.as_str());
    let none: []u64 = [];
    same_result(&b, &a, "run", none, 3005005008);
}

const WIDE_EQ: str = M"(lir ptr 8
sym @memcmp fn global
sym @s data global
sym @w data global
sym @eq40 fn global
sym @chain fn global
sym @eqrt fn global
fn @eq40
  sig (i64) -> i8
b0(v0: i64):
  v1 = symaddr @s
  v2 = symaddr @w
  v3 = iconst.i64 40
  v4 = iconst.i32 0
  v5 = ptradd v2, v0 * 1
  v6 = call.i32 @memcmp(v5, v1, v3) : (ptr, ptr, i64) -> i32
  v7 = icmp.eq v6, v4
  ret v7
fn @chain
  sig (i64, i64, i64) -> i8
b0(v0: i64, v1: i64, v2: i64):
  v3 = symaddr @s
  v4 = symaddr @w
  v5 = iconst.i64 40
  v6 = iconst.i32 0
  v7 = iconst.i8 0
  v8 = icmp.eq v0, v5
  br v8, b1, b4
b1:
  v9 = icmp.eq v1, v5
  br v9, b2, b4
b2:
  v10 = icmp.eq v0, v1
  br v10, b3, b4
b3:
  v11 = ptradd v4, v2 * 1
  v12 = call.i32 @memcmp(v11, v3, v0) : (ptr, ptr, i64) -> i32
  v13 = icmp.eq v12, v6
  ret v13
b4:
  ret v7
fn @eqrt
  sig (ptr, ptr) -> i8
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 40
  v3 = iconst.i32 0
  v4 = call.i32 @memcmp(v0, v1, v2) : (ptr, ptr, i64) -> i32
  v5 = icmp.eq v4, v3
  ret v5
data @s size 64 align 0 ro bytes 68656c6c6f68656c6c6f68656c6c6f68656c6c6f68656c6c6f68656c6c6f68656c6c6f68656c6c6f000000000000000000000000000000000000000000000000
data @w size 80 align 0 bytes 68656c6c6f68656c6c6f68656c6c6f68656c6c6f68656c6c6f68656c6c6f68656c6c6f68656c6c6f00000000000000000000000000000000000000000000000000000000000000000000000000000000
)";

// An equality `memcmp` of up to 64 bytes expands: in 8-byte pairs, or where the target computes 16-byte
// vectors, in 16-byte pairs (the last overlapping), its read-only side constants; with conditional
// comparisons (`Package.ccmp`) only a `memcmp` with a read-only side takes vectors, two loaded sides stay
// in 8-byte pairs. A count the branches up the chain of blocks into the call settle (each length tested
// against 40, then against each other, which folds) counts too. A `memcmp` the package defines (wasm32's C
// library) expands as the C library's does.
@test
fn equalities_of_up_to_64_bytes_expand() {
    let (b, a) = optimized_target(WIDE_EQ, 0, true);
    let e = text_of(&a, "eq40");
    assert(!e.contains("call") && count_of(&e, "load.i64") == 5, e.as_str());
    let c = text_of(&a, "chain");
    assert(!c.contains("call") && !c.contains("icmp.eq v0, v1"), c.as_str());
    let (_vb, va) = optimized_target(WIDE_EQ, 16, false);
    let v = text_of(&va, "eq40");
    assert(
        !v.contains("call") && count_of(&v, "load.v16i8") == 3 && count_of(&v, "wconst.v16i8") == 3 && v.contains(
            "reduce_or",
        ),
        v.as_str(),
    );
    let vr = text_of(&va, "eqrt");
    assert(!vr.contains("call") && count_of(&vr, "load.v16i8") == 6, vr.as_str());
    let (_cb, ca) = optimized_target(WIDE_EQ, 16, true);
    let cv = text_of(&ca, "eq40");
    assert(!cv.contains("call") && count_of(&cv, "load.v16i8") == 3 && count_of(&cv, "wconst.v16i8") == 3, cv.as_str());
    let cr = text_of(&ca, "eqrt");
    assert(!cr.contains("call") && !cr.contains("v16i8") && count_of(&cr, "load.i64") == 10, cr.as_str());
    let (_db, da) = optimized_target(
        M"(lir ptr 8
sym @memcmp fn global
sym @five fn global
fn @memcmp
  sig (ptr, ptr, i64) -> i32
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i32 1
  ret v3
fn @five
  sig (ptr, ptr) -> i8
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 5
  v3 = iconst.i32 0
  v4 = call.i32 @memcmp(v0, v1, v2) : (ptr, ptr, i64) -> i32
  v5 = icmp.eq v4, v3
  ret v5
)",
        0,
        true,
    );
    let f = text_of(&da, "five");
    assert(!f.contains("call"), f.as_str());
    for q in 0..2u64 {
        let o: []u64 = [q];
        same_result(&b, &a, "eq40", o, 1 - q);
        same_result(&b, &va, "eq40", o, 1 - q);
        same_result(&b, &ca, "eq40", o, 1 - q);
        let ch: []u64 = [40, 40, q];
        same_result(&b, &a, "chain", ch, 1 - q);
    }
}

// A load of a slot whose every store of its bytes stores one value, one of them before it on every path,
// reads that value, across calls that read the slot and write other memory: the slot the calls read stays,
// its loads go.
@test
fn stores_of_one_value_give_a_load_that_value() {
    let (_, a) = optimized(
        M"(lir ptr 8
sym @g fn global noinline
sym @f fn global
fn @g
  sig (ptr, ptr) -> i32
b0(v0: ptr, v1: ptr):
  v2 = load.i32 v0 align 2
  store v2, v1 align 2
  ret v2
fn @f
  sig (i32, ptr) -> i32
  slot s0 size 4 align 2
b0(v0: i32, v1: ptr):
  v2 = slotaddr s0
  store v0, v2 align 2
  v3 = call.i32 @g(v2, v1) : (ptr, ptr) -> i32
  v4 = load.i32 v2 align 2
  store v0, v2 align 2
  v5 = call.i32 @g(v2, v1) : (ptr, ptr) -> i32
  v6 = load.i32 v2 align 2
  v7 = add.i32 v4, v6
  v8 = add.i32 v7, v3
  v9 = add.i32 v8, v5
  ret v9
)",
    );
    let r = text_of(&a, "f");
    assert(r.contains("call.i32 @g") && !r.contains("= load"), r.as_str());
}

// A copy into the bytes an inlined call's exclusive parameter points to (a root of the call's scope, an
// offset into the caller's parameter) changes them for a read after the call through the caller's
// parameter, of another call's scope, as for one in the copy that the optimizer folded onto that address:
// the read loads again (`Opt::write_bits`, the roots' base class).
@test
fn a_write_through_an_inlined_calls_parameter_reaches_the_reads_after_it() {
    let (b, a) = optimized(
        M"(lir ptr 8
file f0 "t.spc"
sym @fill fn global noinline
sym @f fn global noinline
sym @top fn global
fn @fill
  sig (ptr) -> void
b0(v0: ptr):
  v1 = iconst.i64 7
  store v1, v0+8 align 3
  ret
fn @f
  file f0
  sig (ptr) -> i64
  ref p0 40 noalias
  owned p0 16
  scope @20:3 g0 v4
  scope @40:3 g0 v0
  slot s0 size 24 align 3
b0(v0: ptr):
  v1 = slotaddr s0
  v2 = iconst.i64 24
  v3 = iconst.i64 0
  store v3, v1 align 3
  store v3, v1+8 align 3
  store v3, v1+16 align 3
  call @fill(v1) : (ptr) -> void
  v4 = ptradd v0+16 inbounds nonnull !20:9
  v5 = load.i64 v0+24 align 0 !10:5@20:3
  memcpy.overlap v4, v1, v2 !11:5@20:3
  v6 = load.i64 v0+24 align 3 tbaa 4 !30:5@40:3
  v7 = icmp.eq v6, v3
  br v7, b1, b2
b1:
  ret v5
b2:
  v8 = add.i64 v6, v5
  ret v8
fn @top
  sig (i64) -> i64
  slot s0 size 40 align 3
b0(v0: i64):
  v1 = slotaddr s0
  store v0, v1+24 align 3
  v2 = call.i64 @f(v1) : (ptr) -> i64
  ret v2
)",
    );
    let t = text_of(&a, "f");
    assert(count_of(&t, "load.i64 v0+24") == 2, t.as_str());
    // x = 3: the copy writes 7 over it; 7 + 3.
    let x: []u64 = [3];
    same_result(&b, &a, "top", x, 10);
}

// In a loop, an inlined call's read of its exclusive parameter's bytes that the optimizer folded onto the
// caller's parameter (root `v0+16`, read `v0+24`) is a read through the root: the copy's store through
// the root changes it, and the loop does not read it once before (`Opt::acc`, `sroot`).
@test
fn a_folded_read_of_an_inlined_calls_parameter_sees_its_stores() {
    let (b, a) = optimized(
        M"(lir ptr 8
file f0 "t.spc"
sym @g fn global noinline
sym @top fn global
fn @g
  file f0
  sig (ptr, i64) -> i64
  ref p0 40 noalias
  scope @20:3 g0 v4
  slot s0 size 8 align 3
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = ptradd v0+16 inbounds nonnull !20:9
  jmp b1(v2)
b1(v5: i64):
  v6 = icmp.ult v5, v1
  br v6, b2, b3
b2:
  v7 = load.i64 v0+24 align 3 tbaa 4 !10:5@20:3
  v8 = add.i64 v7, v3 !10:5@20:3
  store v8, v4+8 align 3 tbaa 4 !11:5@20:3
  v9 = add.i64 v5, v3
  jmp b1(v9)
b3:
  v10 = load.i64 v0+24 align 3 tbaa 4
  ret v10
fn @top
  sig (i64) -> i64
  slot s0 size 40 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 5
  store v2, v1+24 align 3
  v3 = call.i64 @g(v1, v0) : (ptr, i64) -> i64
  ret v3
)",
    );
    // n = 4: 5 + 4.
    let x: []u64 = [4];
    same_result(&b, &a, "top", x, 9);
}

// A copy of 8 bytes into a by-value aggregate parameter's memory, then a load of one of its bytes. The
// write table, made before the walk, lists the copy; the walk makes the copy a load and a store (a
// parameter's copy does not wait) before it reaches the byte's load. `Opt::copy_fed` then finds a store
// where the table names a copy and forwards nothing. Without that check it reads the store's offset
// field, 0, as the copy's size, which names the body's first instruction, and takes the stored value for
// an address. The first instruction is an integer constant in every order of this body: each other
// instruction reads a constant of the body, or follows the copy in memory order. So the case does not
// rest on where the optimizer puts constants. The byte read is the copy's, although `byte` writes the
// source after the copy.
@test
fn a_copy_the_walk_made_a_store_feeds_no_load() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @byte fn global noinline
sym @drive fn global
fn @byte
  layout l0 size 8 align 3 [0 i64]
  sig (ptr, l0) -> i64
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 8
  memcpy.overlap v1, v0, v2
  v3 = iconst.i64 0
  store v3, v0 align 3
  v4 = load.i8 v1+1 align 0
  v5 = zext.i64 v4
  ret v5
fn @drive
  layout l0 size 8 align 3 [0 i64]
  sig () -> i64
  slot s0 size 8 align 3
  slot s1 size 8 align 3
b0:
  v0 = slotaddr s0
  v1 = slotaddr s1
  v2 = iconst.i64 1234605616436508552
  store v2, v0 align 3
  v3 = iconst.i64 0
  store v3, v1 align 3
  v4 = call.i64 @byte(v0, v1) : (ptr, l0) -> i64
  ret v4
)",
    );
    let none: []u64 = [];
    // 0x1122334455667788: the byte at offset 1 is 0x77.
    same_result(&b, &a, "drive", none, 119);
}

// Constant stores of a struct's fields of several types, tags and alignments are one store
// (`walk`'s adjacent constant stores): two bytes are one `u16`, beside the `u16` field one `u32`, beside
// the `u32` field one `u64`, at the lowest field's alignment and untagged.
@test
fn constant_stores_of_adjacent_fields_are_one_store() {
    let src = M"(lir ptr 8
sym @init fn global
sym @run fn global
fn @init
  sig (ptr) -> void
b0(v0: ptr):
  v1 = iconst.i8 1
  v2 = iconst.i8 2
  v3 = iconst.i16 3
  v4 = iconst.i32 4
  store v1, v0+6 align 0
  store v2, v0+7 align 0
  store v3, v0+4 align 1 tbaa 2
  store v4, v0 align 2 tbaa 3
  ret
fn @run
  sig () -> i64
  slot s0 size 8 align 3
b0:
  v0 = slotaddr s0
  call @init(v0) : (ptr) -> void
  v1 = load.i64 v0 align 3
  ret v1
)";
    let (b, a) = optimized(src);
    let t = text_of(&a, "init");
    assert(
        count_of(&t, "store ") == 1 && t.as_str().contains("iconst.i64 144396675937468420") && t.as_str().contains(
            "v0 align 2\n",
        ),
        t.as_str(),
    );
    let none: []u64 = [];
    same_result(&b, &a, "run", none, 0x0201000300000004);
}

// A store into a slot goes when every path from it writes its bytes again, or returns, before one reads
// them (`path_dead`); the slot stays, read by a load across two stores. `@loop` stores both words on each
// pass and reads them only after the loop, which stores them first: the loop keeps no store. `@all`: both
// sides of a branch write the first word again, so the store before the branch goes, as the one after the
// last read; the second word's store, read on both paths, stays. `@some`: one side writes nothing, so the
// path through it reads the first store, which stays.
@test
fn a_store_no_path_reads_goes() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @loop fn global
sym @all fn global
sym @some fn global
fn @loop
  sig (i64, i64) -> i64
  slot s0 size 16 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3, v3)
b1(v5: i64, v6: i64):
  store v5, v2 align 3
  store v6, v2+8 align 3
  v7 = add.i64 v6, v5
  v8 = add.i64 v5, v4
  v9 = icmp.ult v8, v0
  br v9, b1(v8, v7), b2(v7)
b2(v10: i64):
  store v10, v2 align 3
  store v1, v2+8 align 3
  v11 = load.i64 v2+4 align 2 volatile
  ret v11
fn @all
  sig (i64, i64, i64) -> i64
  slot s0 size 16 align 3
b0(v0: i64, v1: i64, v2: i64):
  v3 = slotaddr s0
  v4 = iconst.i64 0
  store v1, v3 align 3
  store v1, v3+8 align 3
  v5 = icmp.ne v0, v4
  br v5, b1, b2
b1:
  store v2, v3 align 3
  jmp b3
b2:
  v6 = add.i64 v2, v2
  store v6, v3 align 3
  jmp b3
b3:
  v7 = load.i64 v3+4 align 2 volatile
  store v0, v3+8 align 3
  ret v7
fn @some
  sig (i64, i64, i64) -> i64
  slot s0 size 16 align 3
b0(v0: i64, v1: i64, v2: i64):
  v3 = slotaddr s0
  v4 = iconst.i64 0
  store v1, v3 align 3
  store v1, v3+8 align 3
  v5 = icmp.ne v0, v4
  br v5, b1, b2
b1:
  store v2, v3 align 3
  jmp b3
b2:
  jmp b3
b3:
  v6 = load.i64 v3+4 align 2 volatile
  ret v6
)",
    );
    let l = text_of(&a, "loop");
    let body = l.as_str().slice(l.as_str().find("b1(") as usize, l.as_str().find("b2:") as usize);
    assert(!body.contains("store") && l.contains("load.i64"), l.as_str());
    let t = text_of(&a, "all");
    let entry = t.as_str().slice(0, t.as_str().find("br ") as usize);
    assert(entry.contains("+8 align 3") && !entry.contains("store v1, v3 align 3"), t.as_str());
    let tail = t.as_str().slice(t.as_str().find("load.i64") as usize, t.len());
    assert(!tail.contains("store"), t.as_str());
    let s = text_of(&a, "some");
    assert(s.as_str().slice(0, s.as_str().find("br ") as usize).contains("store v1, v3 align 3"), s.as_str());
    // The load reads the first word's high half and the second word's low half.
    let five: []u64 = [5, 7];
    same_result(&b, &a, "loop", five, 7u64 << 32);
    let yes: []u64 = [1, 3, 0x500000000];
    same_result(&b, &a, "all", yes, 3u64 << 32 | 5);
    same_result(&b, &a, "some", yes, 3u64 << 32 | 5);
    let no: []u64 = [0, 3, 0x500000000];
    same_result(&b, &a, "all", no, 3u64 << 32 | 10);
    same_result(&b, &a, "some", no, 3u64 << 32);
}

// The writes no path reads go from a slot of any size and through any address of it (`path_dead` follows
// the cells between its accesses' ends and the `ptradd`s of its address). `@big`: a loop's stores into
// the middle of 256 bytes, written again before the one read. `@field`: stores through an offset address
// that both sides of a branch write again. `@index`: a store at an index no path reads goes; `@keep`:
// one a later load at another index may read stays. `@lend`: a call that only reads the slot is a read,
// and the store after it goes. `@still`: a body with nothing else to change loses its last store.
// `@hoist`: the read leaves its loop for the block that writes the slot, after those writes.
@test
fn a_write_no_path_reads_goes_from_any_slot() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @big fn global
sym @field fn global
sym @index fn global
sym @keep fn global
sym @reader fn global noinline
sym @lend fn global
sym @still fn global
sym @hoist fn global
fn @big
  sig (i64, i64) -> i64
  slot s0 size 256 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3)
b1(v5: i64):
  store v5, v2+120 align 3
  store v5, v2+128 align 3
  v6 = add.i64 v5, v4
  v7 = icmp.ult v6, v0
  br v7, b1(v6), b2
b2:
  store v0, v2+120 align 3
  store v1, v2+128 align 3
  v8 = load.i64 v2+124 align 2 volatile
  ret v8
fn @field
  sig (i64, i64) -> i64
  slot s0 size 32 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = ptradd v2+16
  v4 = iconst.i64 0
  store v0, v3 align 3
  v5 = icmp.ne v0, v4
  br v5, b1, b2
b1:
  store v1, v3 align 3
  jmp b3
b2:
  v6 = add.i64 v1, v1
  store v6, v3 align 3
  jmp b3
b3:
  store v0, v3+8 align 3
  v7 = load.i64 v3+4 align 2 volatile
  ret v7
fn @index
  sig (i64, i64) -> i64
  slot s0 size 512 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 63
  v4 = and.i64 v0, v3
  v5 = ptradd v2, v4 * 8
  store v1, v5 align 3
  v6 = add.i64 v0, v1
  ret v6
fn @keep
  sig (i64, i64) -> i64
  slot s0 size 512 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 63
  v4 = and.i64 v0, v3
  v5 = ptradd v2, v4 * 8
  store v1, v5 align 3
  v6 = and.i64 v1, v3
  v7 = ptradd v2, v6 * 8
  v8 = load.i64 v7 align 3
  ret v8
fn @reader
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i64 v0 align 3
  v2 = load.i64 v0+8 align 3
  v3 = add.i64 v1, v2
  ret v3
fn @lend
  sig (i64, i64) -> i64
  slot s0 size 16 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  store v0, v2 align 3
  store v1, v2+8 align 3
  v3 = call.i64 @reader(v2) : (ptr) -> i64
  store v3, v2 align 3
  ret v3
fn @still
  sig (i64, i64) -> i64
  slot s0 size 16 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  store v0, v2 align 3
  store v1, v2+8 align 3
  v3 = load.i64 v2+4 align 2 volatile
  store v0, v2+8 align 3
  ret v3
fn @hoist
  sig (i64, i64) -> i64
  slot s0 size 16 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3)
b1(v5: i64):
  store v5, v2 align 3
  store v5, v2+8 align 3
  v6 = add.i64 v5, v4
  v7 = icmp.ult v6, v0
  br v7, b1(v6), b2
b2:
  store v0, v2 align 3
  store v1, v2+8 align 3
  jmp b3(v3, v3)
b3(v8: i64, v9: i64):
  v10 = load.i64 v2+4 align 2
  v11 = add.i64 v9, v10
  v12 = add.i64 v8, v4
  v13 = icmp.ult v12, v0
  br v13, b3(v12, v11), b4
b4:
  ret v11
)",
    );
    let big = text_of(&a, "big");
    assert(!loop_text(&big).contains("store") && big.contains("load.i64"), big.as_str());
    let f = text_of(&a, "field");
    assert(!f.as_str().slice(0, f.as_str().find("br ") as usize).contains("store"), f.as_str());
    let x = text_of(&a, "index");
    assert(!x.contains("store") && !x.contains("slot s0"), x.as_str());
    let k = text_of(&a, "keep");
    assert(k.contains("store") && k.contains("load.i64"), k.as_str());
    let l = text_of(&a, "lend");
    assert(!l.as_str().slice(l.as_str().find("call") as usize, l.len()).contains("store"), l.as_str());
    assert(l.as_str().slice(0, l.as_str().find("call") as usize).contains("+8 align 3"), l.as_str());
    let s = text_of(&a, "still");
    assert(!s.as_str().slice(s.as_str().find("load.i64") as usize, s.len()).contains("store"), s.as_str());
    let h = text_of(&a, "hoist");
    assert(!loop_text(&h).contains("store"), h.as_str());
    // Each straddling load reads the first word's high half and the second word's low half.
    let five: []u64 = [5, 7];
    same_result(&b, &a, "big", five, 7u64 << 32);
    let yes: []u64 = [1, 0x500000000];
    same_result(&b, &a, "field", yes, 1u64 << 32 | 5);
    let no: []u64 = [0, 0x500000000];
    same_result(&b, &a, "field", no, 10);
    same_result(&b, &a, "index", five, 12);
    let same: []u64 = [3, 323];
    same_result(&b, &a, "keep", same, 323);
    same_result(&b, &a, "lend", five, 12);
    same_result(&b, &a, "still", yes, 0x500000000u64 << 32);
    let three: []u64 = [3, 2];
    same_result(&b, &a, "hoist", three, 6u64 << 32);
}

// The text of the first loop of body text `t`: from its block `b1(` to the block after it.
const fn loop_text(t: &String) str {
    let from = t.as_str().find("b1(") as usize;
    return t.as_str().slice(from, from + t.as_str().slice(from, t.len()).find("\nb2") as usize);
}

const ZERO_RUNS: str = M"(lir ptr 8
sym @sink fn global noinline
sym @mixed fn global
sym @apart fn global
sym @read fn global
sym @crossed fn global
sym @wide fn global
fn @wide
  sig () -> void
  slot s0 size 24 align 3
b0:
  v0 = slotaddr s0
  v1 = iconst.i64 0
  store v1, v0 align 3
  store v1, v0+8 align 3
  store v1, v0+16 align 3
  call @sink(v0) : (ptr) -> void
  ret
fn @mixed
  sig (i64) -> void
  slot s0 size 48 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 0
  v3 = iconst.i32 0
  store v0, v1 align 3
  store v3, v1+8 align 2
  store v2, v1+12 align 2
  store v0, v1+40 align 3
  store v2, v1+20 align 2
  call @sink(v1) : (ptr) -> void
  ret
fn @apart
  sig (ptr) -> void
b0(v0: ptr):
  v1 = iconst.i64 0
  v2 = iconst.i32 0
  store v2, v0+4 align 2
  store v1, v0+8 align 3
  store v1, v0+16 align 3
  ret
fn @read
  sig (ptr) -> i64
  slot s0 size 32 align 3
b0(v0: ptr):
  v1 = slotaddr s0
  v2 = iconst.i64 0
  store v2, v1 align 3
  v3 = load.i64 v0 align 3
  store v2, v1+8 align 3
  call @sink(v1) : (ptr) -> void
  ret v3
fn @crossed
  sig (i32) -> void
  slot s0 size 32 align 3
b0(v0: i32):
  v1 = slotaddr s0
  v2 = iconst.i64 0
  store v2, v1 align 3
  store v0, v1+4 align 2
  store v2, v1+8 align 3
  store v2, v1+16 align 3
  call @sink(v1) : (ptr) -> void
  ret
)";

// Stores of 0 of mixed sizes into one range of a slot, a store of other bytes between them, become one fill
// for the code generators (`Opt::zero_fills`): bytes 8 to 28, the other stores stay.
@test
fn stores_of_zero_over_one_range_become_one_fill() {
    let (_, a) = optimized(ZERO_RUNS);
    let s = text_of(&a, "mixed");
    assert(count_of(&s, "memset ") == 1 && count_of(&s, "store ") == 2 && s.contains("iconst.i64 20"), s.as_str());
}

// Stores of 0 stay stores on two sides of a load (it may read their bytes: neither side alone covers
// RUN_FILL bytes), and when another store writes into their range (its bytes must come after theirs). A walk
// that changes nothing there leaves no constant outside the blocks (`constant_rest`'s for `@crossed`).
@test
fn stores_of_zero_stay_where_a_fill_would_cost_or_reorder() {
    let (_, a) = optimized(ZERO_RUNS);
    let r = text_of(&a, "read");
    assert(count_of(&r, "memset ") == 0 && count_of(&r, "store ") == 2, r.as_str());
    let c = text_of(&a, "crossed");
    assert(count_of(&c, "memset ") == 0 && count_of(&c, "store ") == 4, c.as_str());
}

// `ZERO_RUNS` optimized for a target whose stores pair (`Package.store_pairs`) or whose fills are calls at
// every size (`Package.fill_inline` false).
fn zero_runs_for(pairs: bool, inline: bool) Package {
    let mut err = String::new();
    let mut p = lparse::parse(ZERO_RUNS, &mut err).unwrap();
    p.store_pairs = pairs;
    p.fill_inline = inline;
    let none = Vector::<bool>::new();
    lrun::optimize(
        &mut p,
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
    verified(&p);
    return p;
}

// On a target that stores two registers by one instruction (`Package.store_pairs`), stores of 0 of 8 bytes
// stay stores, which the generator joins by pairs, and so do stores through a base that is no slot past
// offset 0 (the fill's address would take one more instruction); a range of a slot with a narrower store
// still becomes one fill. Where a fill is a call at every size (`Package.fill_inline` false: wasm's
// `memory.fill`), each range under FILL_CALL bytes stays stores. Elsewhere each of those ranges becomes one.
@test
fn stores_of_zero_of_eight_bytes_stay_where_stores_pair() {
    let (_, a) = optimized(ZERO_RUNS);
    let w = text_of(&a, "wide");
    assert(count_of(&w, "memset ") == 1 && count_of(&w, "store ") == 0, w.as_str());
    let ap = text_of(&a, "apart");
    assert(count_of(&ap, "memset ") == 1 && count_of(&ap, "store ") == 0, ap.as_str());
    let p = zero_runs_for(true, true);
    let pw = text_of(&p, "wide");
    assert(count_of(&pw, "memset ") == 0 && count_of(&pw, "store ") == 3, pw.as_str());
    let pa = text_of(&p, "apart");
    assert(count_of(&pa, "memset ") == 0 && count_of(&pa, "store ") == 3, pa.as_str());
    let pm = text_of(&p, "mixed");
    assert(count_of(&pm, "memset ") == 1 && count_of(&pm, "store ") == 2, pm.as_str());
    let c = zero_runs_for(false, false);
    for name in ["wide", "apart", "mixed"] {
        let t = text_of(&c, name);
        assert(count_of(&t, "memset ") == 0, t.as_str());
    }
}

const OVERWRITES: str = M"(lir ptr 8
sym @apart fn global
sym @may_read fn global
fn @apart
  sig (ptr, ptr, i64) -> i64
  ref p0 16 readonly
  ref p1 8 noalias
b0(v0: ptr, v1: ptr, v2: i64):
  store v2, v1 align 3
  v3 = load.i64 v0+8 align 3
  v4 = add.i64 v3, v2
  store v4, v1 align 3
  ret v3
fn @may_read
  sig (ptr, ptr, i64) -> i64
b0(v0: ptr, v1: ptr, v2: i64):
  store v2, v0 align 3
  v3 = load.i64 v1 align 3
  v4 = add.i64 v3, v2
  store v4, v0 align 3
  ret v3
)";

// A store that a later one writes over goes past a load of other bytes: of a read-only parameter's referent
// past an exclusive one's (`Opt::overwrite`); past a load of memory that may hold its bytes, it stays.
@test
fn a_store_written_over_goes_past_a_load_of_other_bytes() {
    let (_, a) = optimized(OVERWRITES);
    let s = text_of(&a, "apart");
    assert(count_of(&s, "store ") == 1, s.as_str());
    let m = text_of(&a, "may_read");
    assert(count_of(&m, "store ") == 2, m.as_str());
}

// A load of a slot through an index whose value nothing uses is the slot's only read: a walk that changes
// nothing still rebuilds (`dead_writes`), which drops the load, the stores into the slot and the slot
// (`dead_slot_loads`).
@test
fn a_store_whose_only_reader_is_a_dead_load_goes() {
    let (_, after) = optimized(
        M"(lir ptr 8
sym @f fn global
sym @g fn global
fn @f
  sig (i64, i64, i64) -> i64
  slot s0 size 32 align 3
b0(v0: i64, v1: i64, v2: i64):
  v3 = slotaddr s0
  store v0, v3 align 3
  store v1, v3+8 align 3
  v4 = iconst.i64 3
  v5 = and.i64 v2, v4
  v6 = ptradd v3, v5 * 8 inbounds nonnull
  v7 = load.i64 v6 align 3
  v8 = add.i64 v7, v0
  call @g(v0) : (i64) -> void
  ret v1
)",
    );
    let t = text_of(&after, "f");
    assert(t.as_str().find("store") < 0 && t.as_str().find("slot") < 0, t.as_str());
}

// `Opt` clears `memcpy.overlap` to `memcpy` when destination and source are proven disjoint (separate
// slots, a non-leaking slot against an incoming pointer, or non-overlapping offsets in one slot), and
// keeps `memcpy.overlap` when they may overlap.
@test
fn disjoint_copies_clear_overlap() {
    let (_, after) = optimized(
        M"(lir ptr 8
sym @two_slots fn global noinline
sym @slot_and_param fn global noinline
sym @same_slot_apart fn global noinline
sym @same_slot_over fn global noinline
sym @unknown_ptrs fn global noinline
sym @sink fn global
fn @two_slots
  sig (i64) -> void
  slot s0 size 256 align 3
  slot s1 size 256 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  call @sink(v1, v2) : (ptr, ptr) -> void
  memcpy.overlap v1, v2, v0
  call @sink(v1, v2) : (ptr, ptr) -> void
  ret
fn @slot_and_param
  sig (ptr, i64) -> void
  slot s0 size 256 align 3
b0(v0: ptr, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i8 7
  v4 = iconst.i64 256
  memset v2, v3, v4
  memcpy.overlap v0, v2, v1
  ret
fn @same_slot_apart
  sig () -> void
  slot s0 size 512 align 3
b0:
  v0 = slotaddr s0
  v1 = ptradd v0+256
  v2 = iconst.i64 200
  call @sink(v0, v1) : (ptr, ptr) -> void
  memcpy.overlap v1, v0, v2
  call @sink(v0, v1) : (ptr, ptr) -> void
  ret
fn @same_slot_over
  sig () -> void
  slot s0 size 512 align 3
b0:
  v0 = slotaddr s0
  v1 = ptradd v0+64
  v2 = iconst.i64 200
  call @sink(v0, v1) : (ptr, ptr) -> void
  memcpy.overlap v1, v0, v2
  call @sink(v0, v1) : (ptr, ptr) -> void
  ret
fn @unknown_ptrs
  sig (ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: i64):
  memcpy.overlap v0, v1, v2
  ret
)",
    );
    let ts = text_of(&after, "two_slots");
    assert(ts.contains("memcpy ") && !ts.contains("memcpy.overlap"), ts.as_str());
    let sp = text_of(&after, "slot_and_param");
    assert(sp.contains("memcpy ") && !sp.contains("memcpy.overlap"), sp.as_str());
    let sa = text_of(&after, "same_slot_apart");
    assert(sa.contains("memcpy ") && !sa.contains("memcpy.overlap"), sa.as_str());
    let so = text_of(&after, "same_slot_over");
    assert(so.contains("memcpy.overlap"), so.as_str());
    let up = text_of(&after, "unknown_ptrs");
    assert(up.contains("memcpy.overlap"), up.as_str());
}

// `Opt::join_carry` carries loads from the dominator across a join block whose intervening paths only write
// disjoint bytes (an untagged byte store at another offset, or a call whose inferred span misses the bytes);
// an overlapping write keeps the reload.
@test
fn join_carry_keeps_disjoint_loads_across_branch() {
    let lir = M"(lir ptr 8
sym @touch_tail fn global noinline
sym @disjoint_branch fn global
sym @overlap_branch fn global
sym @driver fn global
fn @touch_tail
  sig (ptr, i64) -> void
  ref p0 24 noalias
b0(v0: ptr, v1: i64):
  store v1, v0+8 align 3 tbaa 4
  ret
fn @disjoint_branch
  sig (ptr, i32) -> i64
  ref p0 64 noalias
b0(v0: ptr, v1: i32):
  v2 = load.i64 v0+8 align 3 tbaa 4
  v3 = iconst.i32 0
  v4 = icmp.ne v1, v3
  br v4, b1, b2
b1:
  v5 = iconst.i8 0
  store v5, v0+56 align 0
  v6 = ptradd v0+24
  v7 = iconst.i64 99
  call @touch_tail(v6, v7) : (ptr, i64) -> void
  jmp b2
b2:
  v8 = load.i64 v0+8 align 3 tbaa 4
  v9 = add.i64 v2, v8
  ret v9
fn @overlap_branch
  sig (ptr, i32) -> i64
  ref p0 64 noalias
b0(v0: ptr, v1: i32):
  v2 = load.i64 v0+8 align 3 tbaa 4
  v3 = iconst.i32 0
  v4 = icmp.ne v1, v3
  br v4, b1, b2
b1:
  v5 = iconst.i64 77
  call @touch_tail(v0, v5) : (ptr, i64) -> void
  jmp b2
b2:
  v6 = load.i64 v0+8 align 3 tbaa 4
  v7 = add.i64 v2, v6
  ret v7
fn @driver
  sig (i32) -> i64
  slot s0 size 64 align 3
b0(v0: i32):
  v1 = slotaddr s0
  v2 = iconst.i64 11
  store v2, v1+8 align 3 tbaa 4
  v3 = call.i64 @disjoint_branch(v1, v0) : (ptr, i32) -> i64
  v4 = call.i64 @overlap_branch(v1, v0) : (ptr, i32) -> i64
  v5 = add.i64 v3, v4
  ret v5
)";
    let (before, after) = optimized(lir);
    let d = text_of(&after, "disjoint_branch");
    assert(count_of(&d, "load.i64") == 1, d.as_str());
    let o = text_of(&after, "overlap_branch");
    assert(count_of(&o, "load.i64") == 2, o.as_str());
    for flag in [0u64, 1u64] {
        let mut e0 = leval::Eval::new(&before);
        let mut e1 = leval::Eval::new(&after);
        let r0 = e0.run(before.find_symbol("driver"), [flag]);
        let r1 = e1.run(after.find_symbol("driver"), [flag]);
        assert_eq(r0.kind, leval::EV_OK);
        assert_eq(r1.kind, leval::EV_OK);
        assert_eq(r0.value, r1.value);
    }
}

// `Opt::pre_cold_load` threads a pointer loaded before an `unlikely` growth call across the diamond via a
// block parameter and moves the reload into the rare block, keeping both fast and cold paths equivalent.
@test
fn cold_diamond_load_pre_eliminates_hot_reloads() {
    let lir = M"(lir ptr 8
sym @grow fn global noinline
sym @push2 fn global
sym @driver fn global
fn @grow
  sig (ptr, ptr) -> void
  ref p0 24 noalias
b0(v0: ptr, v1: ptr):
  store v1, v0 align 3 tbaa 8
  ret
fn @push2
  sig (ptr, ptr, i32, i32) -> i32
  ref p0 24 noalias
b0(v0: ptr, v1: ptr, v2: i32, v3: i32):
  v4 = load.ptr v0 align 3 tbaa 8
  store v2, v4 align 2 tbaa 3
  v5 = iconst.i64 1
  store v5, v0+8 align 3 tbaa 4
  v6 = iconst.i32 0
  v7 = icmp.ne v3, v6
  br v7, b1, b2
b1: unlikely
  call @grow(v0, v1) : (ptr, ptr) -> void
  jmp b2
b2:
  v8 = load.ptr v0 align 3 tbaa 8
  store v2, v8+4 align 2 tbaa 3
  v9 = load.i32 v8+4 align 2 tbaa 3
  ret v9
fn @driver
  sig (i32) -> i32
  slot s0 size 24 align 3
  slot s1 size 16 align 2
  slot s2 size 16 align 2
b0(v0: i32):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = iconst.i32 0
  store v4, v2+4 align 2 tbaa 3
  store v4, v3+4 align 2 tbaa 3
  store v2, v1 align 3 tbaa 8
  v5 = iconst.i32 42
  v6 = call.i32 @push2(v1, v3, v5, v0) : (ptr, ptr, i32, i32) -> i32
  v7 = load.i32 v2+4 align 2 tbaa 3
  v8 = load.i32 v3+4 align 2 tbaa 3
  v9 = iconst.i32 100
  v10 = mul.i32 v8, v9
  v11 = add.i32 v7, v10
  v12 = add.i32 v11, v6
  ret v12
)";
    let (before, after) = optimized(lir);
    let p = text_of(&after, "push2");
    // The warm join block now takes the pointer as a block parameter instead of reloading `v0` on the hot path.
    assert(p.as_str().find("b2(v") >= 0 || p.as_str().find(": ptr):") >= 0, p.as_str());
    for flag in [0u64, 1u64] {
        let mut e0 = leval::Eval::new(&before);
        let mut e1 = leval::Eval::new(&after);
        let r0 = e0.run(before.find_symbol("driver"), [flag]);
        let r1 = e1.run(after.find_symbol("driver"), [flag]);
        assert_eq(r0.kind, leval::EV_OK);
        assert_eq(r1.kind, leval::EV_OK);
        assert_eq(r0.value, r1.value);
    }
}

// Narrow loads (`load.i8`, `load.i16`) followed in the same block by a covering wider load
// (`load.i32`) from the same base hoist the wider load and extract via shift/trunc, leaving one load.
@test
fn r2_6_forward_wide_load_coalesces_preceding_narrow_loads() {
    let lir = M"(lir ptr 8
sym @read_inst fn global noinline
sym @drive fn global
fn @read_inst
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i8 v0+14 align 0
  v2 = load.i16 v0+12 align 1
  v3 = load.i32 v0 align 2
  v4 = load.i32 v0+12 align 2
  v5 = zext.i64 v1
  v6 = zext.i64 v2
  v7 = zext.i64 v3
  v8 = zext.i64 v4
  v9 = add.i64 v5, v6
  v10 = add.i64 v9, v7
  v11 = add.i64 v10, v8
  ret v11
fn @drive
  sig () -> i64
  slot s0 size 16 align 2
b0:
  v0 = slotaddr s0
  v1 = iconst.i32 7
  v2 = iconst.i32 287454020
  store v1, v0 align 2
  store v2, v0+12 align 2
  v3 = call.i64 @read_inst(v0) : (ptr) -> i64
  ret v3
)";
    let (before, after) = optimized(lir);
    let ri = text_of(&after, "read_inst");
    assert(!ri.contains("load.i8") && !ri.contains("load.i16") && count_of(&ri, "load.i32") == 2, ri.as_str());
    let mut e0 = leval::Eval::new(&before);
    let mut e1 = leval::Eval::new(&after);
    let r0 = e0.run(before.find_symbol("drive"), []);
    let r1 = e1.run(after.find_symbol("drive"), []);
    assert_eq(r0.kind, leval::EV_OK);
    assert_eq(r1.kind, leval::EV_OK);
    assert_eq(r0.value, 0x22u64 + 0x3344u64 + 7u64 + 0x11223344u64);
    assert_eq(r1.value, r0.value);
}

// Cold-side diamond load PRE (`pre_cold_load`) updates incoming edges immediately when adding a
// parameter to the join block so subsequent `icmp` checks in the same block never read stale edge
// pool entries and fold away a required growth check.
@test
fn pre_cold_load_updates_edges_before_subsequent_icmp_checks() {
    let lir = M"(lir ptr 8
sym @grow fn global noinline
sym @push2 fn global noinline
sym @drive fn global
fn @grow
  sig (ptr) -> void
b0(v0: ptr):
  v1 = load.i64 v0+16 align 3
  v2 = iconst.i64 2
  v3 = mul.i64 v1, v2
  store v3, v0+16 align 3
  v4 = load.i64 v0+8 align 3
  v5 = iconst.i64 100
  v6 = add.i64 v4, v5
  store v6, v0+8 align 3
  ret
fn @push2
  sig (ptr, i64) -> i64
  slot s0 size 24 align 3
b0(v0: ptr, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 2
  v6 = iconst.i32 7
  store v0, v2 align 3 tbaa 8
  store v3, v2+8 align 3 tbaa 4
  store v1, v2+16 align 3 tbaa 4
  v7 = load.ptr v2 align 3 tbaa 8
  v8 = load.i64 v2+16 align 3 tbaa 4
  v9 = icmp.eq v8, v4
  br v9, b1, b2
b1: unlikely
  call @grow(v2) : (ptr) -> void
  jmp b2
b2:
  v10 = load.ptr v2 align 3 tbaa 8
  store v6, v10 align 2 tbaa 3
  v11 = load.i64 v2+16 align 3 tbaa 4
  v12 = icmp.eq v11, v5
  br v12, b3, b4
b3: unlikely
  call @grow(v2) : (ptr) -> void
  jmp b4
b4:
  v13 = load.ptr v2 align 3 tbaa 8
  store v6, v13+4 align 2 tbaa 3
  v14 = load.i64 v2+8 align 3 tbaa 4
  v15 = load.i64 v2+16 align 3 tbaa 4
  v16 = add.i64 v14, v15
  ret v16
fn @drive
  sig (i64) -> i64
  slot s0 size 16 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = call.i64 @push2(v1, v0) : (ptr, i64) -> i64
  ret v2
)";
    let (before, after) = optimized(lir);
    let p2 = text_of(&after, "push2");
    assert(count_of(&p2, "call @grow") == 2 && p2.contains(": ptr, ") && p2.contains(": i64)"), p2.as_str());
    // `cap == 1`: first grow doubles cap to 2, second grow doubles cap to 4 (+200).
    let a1: []u64 = [1];
    same_result(&before, &after, "drive", a1, 204);
    // `cap == 2`: first grow skipped, second grow doubles cap to 4 (+100).
    let a2: []u64 = [2];
    same_result(&before, &after, "drive", a2, 104);
    // `cap == 4`: neither grow runs.
    let a4: []u64 = [4];
    same_result(&before, &after, "drive", a4, 4);
}

// A 4-byte partial overwrite of a non-constant 8-byte store keeps the surviving 4-byte half
// (`value_rest`), so a narrow load of the untouched half forwards from registers with no reload.
@test
fn r3_2_value_rest_forwards_surviving_half_after_partial_store() {
    let lir = M"(lir ptr 8
sym @touch fn global noinline
sym @f fn global noinline
sym @drive fn global
fn @touch
  sig (ptr) -> void
b0(v0: ptr):
  ret
fn @f
  sig (i64, i32) -> i64
  slot s0 size 8 align 3
b0(v0: i64, v1: i32):
  v2 = slotaddr s0
  store v0, v2 align 3
  store v1, v2 align 2
  v3 = load.i8 v2+6 align 0
  call @touch(v2) : (ptr) -> void
  v4 = zext.i64 v3
  ret v4
fn @drive
  sig (i64, i32) -> i64
b0(v0: i64, v1: i32):
  v2 = call.i64 @f(v0, v1) : (i64, i32) -> i64
  ret v2
)";
    let (before, after) = optimized(lir);
    let tf = text_of(&after, "f");
    assert(!tf.contains("load.i8"), tf.as_str());
    let args: []u64 = [0x1122334455667788u64, 0xAABBCCDDu64];
    same_result(&before, &after, "drive", args, 0x22u64);
}

// An untagged wide `T_I64` store overwritten by tagged `T_I32` stores leaves `tstate[TBAA_I64]` at the
// old state. A later untagged call must not resurrect the overwritten untagged `T_I64` place via
// `tstate[TBAA_I64]` in `Opt::carry`.
@test
fn untagged_wide_store_not_resurrected_after_tagged_partial_overwrite() {
    let lir = M"(lir ptr 8
sym @touch fn global noinline
sym @side fn global noinline
sym @f fn global noinline
sym @drive fn global
fn @touch
  sig (ptr) -> void
b0(v0: ptr):
  v1 = iconst.i32 7
  store v1, v0 align 2 tbaa 3
  ret
fn @side
  sig (ptr) -> void
b0(v0: ptr):
  v1 = iconst.i32 99
  store v1, v0 align 2
  ret
fn @f
  sig (ptr) -> i64
  slot s0 size 16 align 3
b0(v0: ptr):
  v1 = slotaddr s0
  call @touch(v1) : (ptr) -> void
  v2 = iconst.i64 0
  store v2, v1+4 align 2
  v3 = iconst.i32 8
  store v3, v1+8 align 2 tbaa 3
  v4 = iconst.i32 1
  store v4, v1+4 align 2 tbaa 3
  call @side(v0) : (ptr) -> void
  v5 = load.i32 v1+4 align 2 tbaa 3
  v6 = load.i32 v1+8 align 2 tbaa 3
  v7 = add.i32 v5, v6
  v8 = zext.i64 v7
  ret v8
fn @drive
  sig (i64) -> i64
  slot s0 size 8 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = call.i64 @f(v1) : (ptr) -> i64
  ret v2
)";
    let (before, after) = optimized(lir);
    let a0: []u64 = [0];
    same_result(&before, &after, "drive", a0, 9);
}

// Narrow loads immediately after a non-overlapping `O_MEMCPY` into an escaping stack slot read
// directly from the copy's source to avoid store-to-load forwarding stalls.
@test
fn slot_16_byte_memcpy_forwards_narrow_loads_to_source() {
    let lir = M"(lir ptr 8
sym @use_ptr fn global noinline
sym @f fn global noinline
sym @drive fn global
fn @use_ptr
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i32 v0+12 align 2
  v2 = iconst.i32 1
  v3 = add.i32 v1, v2
  store v3, v0+12 align 2
  v4 = zext.i64 v1
  ret v4
fn @f
  sig (ptr) -> i64
  slot s0 size 16 align 3
b0(v0: ptr):
  v1 = slotaddr s0
  v2 = iconst.i64 16
  memcpy v1, v0, v2
  v3 = load.i16 v1+2 align 1
  v4 = load.i32 v1+4 align 2
  v5 = call.i64 @use_ptr(v1) : (ptr) -> i64
  v6 = zext.i64 v3
  v7 = zext.i64 v4
  v8 = add.i64 v6, v7
  v9 = add.i64 v8, v5
  ret v9
fn @drive
  sig (i64) -> i64
  slot s0 size 16 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 30065098752
  v3 = iconst.i64 38654705664
  store v2, v1 align 3
  store v3, v1+8 align 3
  v4 = call.i64 @f(v1) : (ptr) -> i64
  ret v4
)";
    let (before, after) = optimized(lir);
    let tf = text_of(&after, "f");
    assert(tf.contains("load.i16 v0+2") && tf.contains("load.i32 v0+4"), "narrow loads read copy source directly");
    let a0: []u64 = [0];
    same_result(&before, &after, "drive", a0, 21);
}

// `select_loads` never folds stack-slot loads into `load(select(&a, &b))`, and `load_select_slot`
// splits `load(select(&a, &b))` on in-bounds private slots into `select(load(&a), load(&b))` so
// `lir::promote` eliminates both stack slots. Escaping or non-slot selects stay intact.
@test
fn select_loads_keeps_private_slots_and_splits_select_load() {
    let lir = M"(lir ptr 8
sym @from_two_loads fn global noinline
sym @from_select_ptr fn global noinline
sym @from_diamond_ptr fn global noinline
sym @guard_non_slot fn global noinline
sym @guard_escaping_select fn global noinline
fn @from_two_loads
  sig (i8, i32, i32) -> i32
  slot s0 size 4 align 2
  slot s1 size 4 align 2
b0(v0: i8, v1: i32, v2: i32):
  v3 = slotaddr s0
  v4 = slotaddr s1
  store v1, v3 align 2
  store v2, v4 align 2
  v5 = load.i32 v3 align 2
  v6 = load.i32 v4 align 2
  v7 = select.i32 v0, v5, v6
  ret v7
fn @from_select_ptr
  sig (i8, i32, i32, i32) -> i32
  slot s0 size 4 align 2
  slot s1 size 4 align 2
b0(v0: i8, v1: i32, v2: i32, v3: i32):
  v4 = slotaddr s0
  v5 = slotaddr s1
  store v1, v4 align 2
  store v2, v5 align 2
  v6 = select.ptr v0, v4, v5
  store v3, v4 align 2
  v7 = load.i32 v6 align 2
  ret v7
fn @from_diamond_ptr
  sig (i8, i32, i32) -> i32
  slot s0 size 4 align 2
  slot s1 size 4 align 2
b0(v0: i8, v1: i32, v2: i32):
  v3 = slotaddr s0
  v4 = slotaddr s1
  store v1, v3 align 2
  store v2, v4 align 2
  br v0, b1, b2
b1:
  jmp b3(v3)
b2:
  jmp b3(v4)
b3(v5: ptr):
  v6 = load.i32 v5 align 2
  ret v6
fn @guard_non_slot
  sig (i8, i32, ptr) -> i32
  slot s0 size 4 align 2
b0(v0: i8, v1: i32, v2: ptr):
  v3 = slotaddr s0
  store v1, v3 align 2
  v4 = select.ptr v0, v3, v2
  v5 = load.i32 v4 align 2
  ret v5
fn @guard_escaping_select
  sig (i8, i32, i32) -> i32
  slot s0 size 4 align 2
  slot s1 size 4 align 2
b0(v0: i8, v1: i32, v2: i32):
  v3 = slotaddr s0
  v4 = slotaddr s1
  store v1, v3 align 2
  store v2, v4 align 2
  v5 = select.ptr v0, v3, v4
  v6 = load.i32 v5 align 2
  v7 = iconst.i32 1
  v8 = add.i32 v6, v7
  store v8, v5 align 2
  v9 = load.i32 v3 align 2
  v10 = load.i32 v4 align 2
  v11 = add.i32 v9, v10
  ret v11
)";
    let (before, after) = optimized(lir);
    let p0: [u64; 3] = [0, 11, 22];
    let p1: [u64; 3] = [1, 11, 22];
    same_result(&before, &after, "from_two_loads", p0, 22);
    same_result(&before, &after, "from_two_loads", p1, 11);
    let q0: [u64; 4] = [0, 11, 22, 99];
    let q1: [u64; 4] = [1, 11, 22, 99];
    same_result(&before, &after, "from_select_ptr", q0, 22);
    same_result(&before, &after, "from_select_ptr", q1, 99);
    same_result(&before, &after, "from_diamond_ptr", p0, 22);
    same_result(&before, &after, "from_diamond_ptr", p1, 11);
    // `guard_non_slot` with `c = 1` and null external pointer must not fault by speculatively loading null.
    let g1: [u64; 3] = [1, 42, 0];
    same_result(&before, &after, "guard_non_slot", g1, 42);
    same_result(&before, &after, "guard_escaping_select", p0, 34);
    same_result(&before, &after, "guard_escaping_select", p1, 34);

    for nm in ["from_two_loads", "from_select_ptr", "from_diamond_ptr", "guard_escaping_select"] {
        let tf = text_of(&after, nm);
        assert(!tf.contains("slotaddr"), tf.as_str());
        assert(!tf.contains("load."), tf.as_str());
        assert(!tf.contains("store "), tf.as_str());
        assert(tf.contains("select.i32"), tf.as_str());
    }
    let tg = text_of(&after, "guard_non_slot");
    assert(tg.contains("select.ptr"), tg.as_str());
    assert_eq(count_of(&tg, "load.i32"), 1);
}

@test
fn combine_loads_dynamic_and_add() {
    let src = M"(lir ptr 8

sym @cl_dyn_le4 fn global
fn @cl_dyn_le4
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 1
  v3 = iconst.i64 2
  v4 = iconst.i64 3
  v5 = add.i64 v1, v2
  v6 = add.i64 v1, v3
  v7 = add.i64 v1, v4
  v8 = ptradd v0, v1 * 1
  v9 = ptradd v0, v5 * 1
  v10 = ptradd v0, v6 * 1
  v11 = ptradd v0, v7 * 1
  v12 = load.i8 v8 align 0
  v13 = load.i8 v9 align 0
  v14 = load.i8 v10 align 0
  v15 = load.i8 v11 align 0
  v16 = zext.i32 v12
  v17 = zext.i32 v13
  v18 = zext.i32 v14
  v19 = zext.i32 v15
  v20 = iconst.i32 8
  v21 = iconst.i32 16
  v22 = iconst.i32 24
  v23 = shl.i32 v17, v20
  v24 = shl.i32 v18, v21
  v25 = shl.i32 v19, v22
  v26 = or.i32 v16, v23
  v27 = or.i32 v26, v24
  v28 = or.i32 v27, v25
  ret v28

sym @cl_dyn_be4_add fn global
fn @cl_dyn_be4_add
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 1
  v3 = iconst.i64 2
  v4 = iconst.i64 3
  v5 = add.i64 v1, v2
  v6 = add.i64 v1, v3
  v7 = add.i64 v1, v4
  v8 = ptradd v0, v1 * 1
  v9 = ptradd v0, v5 * 1
  v10 = ptradd v0, v6 * 1
  v11 = ptradd v0, v7 * 1
  v12 = load.i8 v8 align 0
  v13 = load.i8 v9 align 0
  v14 = load.i8 v10 align 0
  v15 = load.i8 v11 align 0
  v16 = zext.i32 v12
  v17 = zext.i32 v13
  v18 = zext.i32 v14
  v19 = zext.i32 v15
  v20 = iconst.i32 24
  v21 = iconst.i32 16
  v22 = iconst.i32 8
  v23 = shl.i32 v16, v20
  v24 = shl.i32 v17, v21
  v25 = shl.i32 v18, v22
  v26 = add.i32 v23, v24
  v27 = add.i32 v26, v25
  v28 = add.i32 v27, v19
  ret v28

sym @cl_half_dyn_add fn global
fn @cl_half_dyn_add
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 2
  v3 = add.i64 v1, v2
  v4 = ptradd v0, v1 * 1
  v5 = ptradd v0, v3 * 1
  v6 = load.i16 v4 align 1
  v7 = load.i16 v5 align 1
  v8 = zext.i32 v6
  v9 = zext.i32 v7
  v10 = iconst.i32 16
  v11 = shl.i32 v9, v10
  v12 = add.i32 v8, v11
  ret v12

sym @cl_neg_zext32 fn global
fn @cl_neg_zext32
  sig (ptr, i32) -> i16
b0(v0: ptr, v1: i32):
  v2 = iconst.i32 1
  v3 = add.i32 v1, v2
  v4 = zext.i64 v1
  v5 = zext.i64 v3
  v6 = ptradd v0, v4 * 1
  v7 = ptradd v0, v5 * 1
  v8 = load.i8 v6 align 0
  v9 = load.i8 v7 align 0
  v10 = zext.i16 v8
  v11 = zext.i16 v9
  v12 = iconst.i16 8
  v13 = shl.i16 v11, v12
  v14 = or.i16 v10, v13
  ret v14

sym @cl_neg_dup_lane fn global
fn @cl_neg_dup_lane
  sig (ptr) -> i16
b0(v0: ptr):
  v1 = load.i8 v0 align 0
  v2 = zext.i16 v1
  v3 = add.i16 v2, v2
  ret v3
)";
    let after = optimized_only(src);
    let t_le = text_of(&after, "cl_dyn_le4");
    assert(t_le.contains("load.i32") && !t_le.contains("load.i8") && !t_le.contains("or.i32"), t_le.as_str());
    let t_be = text_of(&after, "cl_dyn_be4_add");
    assert(t_be.contains("load.i32") && t_be.contains("bswap.i32") && !t_be.contains("load.i8"), t_be.as_str());
    let t_half = text_of(&after, "cl_half_dyn_add");
    assert(t_half.contains("load.i32") && !t_half.contains("load.i16") && !t_half.contains("add.i32"), t_half.as_str());
    // 32-bit index add before zext can wrap across 2^32; must not combine.
    let t_z32 = text_of(&after, "cl_neg_zext32");
    assert(t_z32.contains("load.i8") && !t_z32.contains("load.i16"), t_z32.as_str());
    // Duplicate lane `b0 + b0` overlaps and carries; must not combine.
    let t_dup = text_of(&after, "cl_neg_dup_lane");
    assert(t_dup.contains("load.i8") && !t_dup.contains("load.i16"), t_dup.as_str());
}

// `load_addr_key` must invalidate `dyn_ptr` when peeling an outer constant `ptradd` past a dynamic `ptradd`,
// so `combine_loads` never double-counts the outer constant offset.
@test
fn combine_loads_nested_ptradd_offset() {
    let src = M"(lir ptr 8
sym @tbl data global
data @tbl size 48 align 3 bytes 00000000000000000000000000000000112233445566778899aabbccddeeff0102030405060708090a0b0c0d0e0f1011
sym @half_nested fn global
fn @half_nested
  sig (i64) -> i32
b0(v0: i64):
  v1 = symaddr @tbl
  v2 = ptradd v1+16 inbounds
  v3 = ptradd v2, v0 * 8 inbounds
  v4 = load.i16 v3+2 align 0
  v5 = load.i16 v3+4 align 0
  v6 = zext.i32 v4
  v7 = zext.i32 v5
  v8 = iconst.i32 16
  v9 = shl.i32 v7, v8
  v10 = or.i32 v6, v9
  ret v10

sym @half_nested_split fn global
fn @half_nested_split
  sig (i64) -> i32
b0(v0: i64):
  v1 = symaddr @tbl
  v2 = ptradd v1+16 inbounds
  v3 = ptradd v2, v0 * 8 inbounds
  v4 = ptradd v1, v0 * 8 inbounds
  v5 = load.i16 v3+2 align 0
  v6 = load.i16 v4+20 align 0
  v7 = zext.i32 v5
  v8 = zext.i32 v6
  v9 = iconst.i32 16
  v10 = shl.i32 v8, v9
  v11 = or.i32 v7, v10
  ret v11

sym @bytes_nested fn global
fn @bytes_nested
  sig (i64) -> i32
b0(v0: i64):
  v1 = symaddr @tbl
  v2 = ptradd v1+16 inbounds
  v3 = ptradd v2, v0 * 8 inbounds
  v4 = load.i8 v3 align 0
  v5 = load.i8 v3+1 align 0
  v6 = load.i8 v3+2 align 0
  v7 = load.i8 v3+3 align 0
  v8 = zext.i32 v4
  v9 = zext.i32 v5
  v10 = zext.i32 v6
  v11 = zext.i32 v7
  v12 = iconst.i32 8
  v13 = iconst.i32 16
  v14 = iconst.i32 24
  v15 = shl.i32 v9, v12
  v16 = shl.i32 v10, v13
  v17 = shl.i32 v11, v14
  v18 = or.i32 v8, v15
  v19 = or.i32 v18, v16
  v20 = or.i32 v19, v17
  ret v20
)";
    let (before, after) = optimized(src);
    let t_h = text_of(&after, "half_nested");
    assert(t_h.contains("load.i32") && !t_h.contains("load.i16"), t_h.as_str());
    let t_s = text_of(&after, "half_nested_split");
    assert(t_s.contains("load.i32") && !t_s.contains("load.i16"), t_s.as_str());
    let t_b = text_of(&after, "bytes_nested");
    assert(t_b.contains("load.i32") && !t_b.contains("load.i8"), t_b.as_str());
    // At v0 = 1: offset 16 + 8 = 24 -> bytes 99 aa bb cc dd ee ff 01.
    // half_nested / half_nested_split read bytes [26..30) = bb cc dd ee -> 0xeeddccbb.
    // bytes_nested reads bytes [24..28) = 99 aa bb cc -> 0xccbbaa99.
    let arg1: [u64; 1] = [1];
    same_result(&before, &after, "half_nested", arg1[0..1], 0xeeddccbb);
    same_result(&before, &after, "half_nested_split", arg1[0..1], 0xeeddccbb);
    same_result(&before, &after, "bytes_nested", arg1[0..1], 0xccbbaa99);
}

// `combine_loads` folds sub-word little-endian byte assemblies in wider result types (4 bytes in `i64` ->
// `load.i32` + `zext.i64`, 2 bytes in `i32` -> `load.i16` + `zext.i32`) and combines mixed `load.i16` +
// `load.i8` leaves into a single `load.i32`.
@test
fn combine_loads_subword_i64_and_multibyte_leaf() {
    let src = M"(lir ptr 8
sym @buf data global
data @buf size 16 align 3 bytes 112233445566778899aabbccddeeff00
sym @four_in_i64 fn global
fn @four_in_i64
  sig (i64) -> i64
b0(v0: i64):
  v1 = symaddr @buf
  v2 = ptradd v1, v0 * 1 inbounds
  v3 = load.i8 v2 align 0
  v4 = load.i8 v2+1 align 0
  v5 = load.i8 v2+2 align 0
  v6 = load.i8 v2+3 align 0
  v7 = zext.i64 v3
  v8 = zext.i64 v4
  v9 = zext.i64 v5
  v10 = zext.i64 v6
  v11 = iconst.i64 8
  v12 = iconst.i64 16
  v13 = iconst.i64 24
  v14 = shl.i64 v8, v11
  v15 = shl.i64 v9, v12
  v16 = shl.i64 v10, v13
  v17 = or.i64 v7, v14
  v18 = or.i64 v17, v15
  v19 = or.i64 v18, v16
  ret v19

sym @two_in_i32 fn global
fn @two_in_i32
  sig (i64) -> i32
b0(v0: i64):
  v1 = symaddr @buf
  v2 = ptradd v1, v0 * 1 inbounds
  v3 = load.i8 v2 align 0
  v4 = load.i8 v2+1 align 0
  v5 = zext.i32 v3
  v6 = zext.i32 v4
  v7 = iconst.i32 8
  v8 = shl.i32 v6, v7
  v9 = or.i32 v5, v8
  ret v9

sym @mixed_half_and_bytes fn global
fn @mixed_half_and_bytes
  sig (i64) -> i32
b0(v0: i64):
  v1 = symaddr @buf
  v2 = ptradd v1, v0 * 1 inbounds
  v3 = load.i16 v2 align 0
  v4 = load.i8 v2+2 align 0
  v5 = load.i8 v2+3 align 0
  v6 = zext.i32 v3
  v7 = zext.i32 v4
  v8 = zext.i32 v5
  v9 = iconst.i32 16
  v10 = iconst.i32 24
  v11 = shl.i32 v7, v9
  v12 = shl.i32 v8, v10
  v13 = or.i32 v6, v11
  v14 = or.i32 v13, v12
  ret v14
)";
    let (before, after) = optimized(src);
    let t4 = text_of(&after, "four_in_i64");
    assert(t4.contains("load.i32") && !t4.contains("load.i8"), t4.as_str());
    let t2 = text_of(&after, "two_in_i32");
    assert(t2.contains("load.i16") && !t2.contains("load.i8"), t2.as_str());
    let tm = text_of(&after, "mixed_half_and_bytes");
    assert(tm.contains("load.i32") && !tm.contains("load.i16") && !tm.contains("load.i8"), tm.as_str());
    let arg2: [u64; 1] = [2];
    same_result(&before, &after, "four_in_i64", arg2[0..1], 0x66554433);
    same_result(&before, &after, "two_in_i32", arg2[0..1], 0x4433);
    same_result(&before, &after, "mixed_half_and_bytes", arg2[0..1], 0x66554433);
}

// Small `.rodata` `memcpy` folds to constant stores, single-slice `SugarPrintBuf` collapses to
// `sugar_write_out_ln` with no 272-byte slot, and `store.i64 0 -> load.ptr` + `recall_back`
// forwards a slot field across a disjoint `OBJ_FRESH` heap store and a sibling field store.
@test
fn rodata_memcpy_print_collapse_and_disjoint_forward() {
    // 1. Small non-power-of-two `.rodata` `memcpy` (7 bytes) folds into constant stores.
    let copy_src = M"(lir ptr 8
sym @hello data local
sym @copy7 fn global noinline
sym @drive_copy7 fn global
data @hello size 7 align 0 ro bytes 736f727465643a
fn @copy7
  sig (ptr) -> void
b0(v0: ptr):
  v1 = symaddr @hello
  v2 = iconst.i64 7
  memcpy v0, v1, v2
  ret
fn @drive_copy7
  sig () -> i64
  slot s0 size 8 align 3
b0:
  v0 = slotaddr s0
  v1 = iconst.i64 0
  store v1, v0 align 3
  call @copy7(v0) : (ptr) -> void
  v2 = load.i64 v0 align 3
  ret v2
)";
    let (cb, ca) = optimized(copy_src);
    let bc = &ca.bodies[ca.syms[ca.find_symbol("copy7") as usize].def as usize];
    let mut n_memcpy: u32 = 0;
    for i in 0..bc.insts.len() {
        if bc.insts[i].op == O_MEMCPY {
            n_memcpy += 1;
        }
    }
    assert_eq(n_memcpy, 0u32);
    let no_args: []u64 = [];
    same_result(&cb, &ca, "drive_copy7", no_args, 0x003a646574726f73u64);

    // 2. Single-slice runtime `SugarPrintBuf` collapses to `sugar_write_out_ln` with no 272 B slot.
    let print_src = M"(lir ptr 8
sym @SugarPrintBuf__push_bytes fn global
sym @sugar_pw_finish_ln fn global
sym @sugar_write_out_ln fn global
sym @print_one fn global
fn @print_one
  sig (ptr, i64) -> void
  slot s0 size 272 align 3
b0(v0: ptr, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 0
  v4 = iconst.i8 0
  store v3, v2 align 3
  store v4, v2+8 align 0
  store v4, v2+264 align 0
  call @SugarPrintBuf__push_bytes(v2, v0, v1) : (ptr, ptr, i64) -> void
  call @sugar_pw_finish_ln(v2) : (ptr) -> void
  ret
)";
    let pa = optimized_only(print_src);
    let pt = text_of(&pa, "print_one");
    assert(pt.contains("call @sugar_write_out_ln"), pt.as_str());
    assert(!pt.contains("SugarPrintBuf__push_bytes"), pt.as_str());
    assert(!pt.contains("sugar_pw_finish_ln"), pt.as_str());
    let bp = &pa.bodies[pa.syms[pa.find_symbol("print_one") as usize].def as usize];
    assert_eq(bp.slots.len(), 0usize);

    // 3. `store.i64 0 -> load.ptr` forwards null to `sc_lk_realloc` (marking result `OBJ_FRESH`),
    // and `recall_back` forwards `s0+16` across a store to the fresh heap buffer and `s0+8`.
    let fwd_src = M"(lir ptr 8
sym @sc_lk_realloc fn global
sym @sc_lk_free_sized fn global
sym @vec_cap_forward fn global
fn @vec_cap_forward
  sig () -> i64
  slot s0 size 24 align 3
b0:
  v0 = slotaddr s0
  v1 = iconst.i64 0
  v2 = iconst.i64 64
  v3 = iconst.i64 8
  v4 = iconst.i64 42
  v5 = iconst.i64 1
  store v1, v0 align 3
  v6 = load.ptr v0 align 3
  v7 = call.ptr @sc_lk_realloc(v6, v2) : (ptr, i64) -> ptr
  store v7, v0 align 3
  store v3, v0+16 align 3
  store v4, v7 align 3
  store v5, v0+8 align 3
  v8 = load.i64 v0+16 align 3
  call @sc_lk_free_sized(v7, v2) : (ptr, i64) -> void
  ret v8
)";
    let fa = optimized_only(fwd_src);
    let ft = text_of(&fa, "vec_cap_forward");
    assert(!ft.contains("load.i64") && !ft.contains("load.ptr"), ft.as_str());
    assert(ft.contains("iconst.i64 8"), ft.as_str());
}
