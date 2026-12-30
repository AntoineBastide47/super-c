// LIR optimizer tests for LICM, loop simplification, and hoisting.
import tests::codegen::lir_opt_test::helpers as *;
import lir::ir as *;
import lir::parse as lparse;
import lir::eval as leval;
import lir::opt as lopt;
import lir::run as lrun;
import lir::inline as il;
import lir::loops as lu;
import tests::harness as h;
import tests::cli_harness as cli;
import target::table as tgt;
import target::native as nat;

// The block of body text `t` that byte `at` is in: from its label to the next label.
const fn block_at(t: str, at: usize) str {
    let mut from = at;
    // Each step goes back one byte.
    while from > 0 && !(t.byte_at(from - 1) == b'\n' && t.byte_at(from) == b'b') {
        from -= 1;
    }
    let n = t.slice(at, t.len()).find("\nb");
    let to = if n >= 0 {
        at + n as usize
    } else {
        t.len()
    };
    return t.slice(from, to);
}

const VERSION_LEVELS: str = M"(@noinline
fn ver_one(a: []i32, n: usize) i32 {
    let mut s: i32 = 0;
    for i in 0..n {
        s = s.wrapping_mul(31).wrapping_add(a[i]);
    }
    return s;
}

@noinline
fn ver_sum(a: []i32, n: usize) i32 {
    let mut s: i32 = 0;
    for i in 0..n {
        s = s.wrapping_add(a[i]);
    }
    return s;
}

@noinline
fn ver_two(a: []i32, b: []i32, n: usize) i32 {
    let mut s: i32 = 0;
    for i in 0..n {
        s = s.wrapping_mul(31).wrapping_add(a[i]).wrapping_add(b[i]);
    }
    return s;
}

fn main() i32 {
    let mut v = Vector::<i32>::new();
    for k in 0..40usize {
        v.push(k as i32);
    }
    println("{} {} {}", ver_one(&v, 40), ver_sum(&v, 40), ver_two(&v, &v, 30));
    return 0;
}
)";

// Whether body text `t` has a bounds check (`icmp.uge`) in a block that is neither cold nor unlikely: one
// each iteration runs, not one only a versioned loop's checked copy or its last step runs.
const fn hot_check(t: str) bool {
    let mut rest = t;
    let mut cold = false;
    // Each step reads one line.
    while rest.len() != 0 {
        let n = rest.find("\n");
        let end = if n < 0 {
            rest.len()
        } else {
            n as usize
        };
        let line = rest.slice(0, end);
        if line.starts_with("b") {
            cold = line.contains("unlikely") || line.contains("cold");
        } else if !cold && line.contains("icmp.uge") {
            return true;
        }
        rest = rest.slice(
            if n < 0 {
                end
            } else {
                end + 1
            },
            rest.len(),
        );
    }
    return false;
}

// `-O2` versions a loop with one bounds check and keeps the checks of a loop with two (`version_checks`
// 1); `-O3` versions both: no check runs each iteration. The sums are recurrences, which no vectoriser
// takes with their checks before versioning does. A plain sum versions before it vectorizes: its vector
// loop compares no lane's index with the length.
@test
fn o2_versions_loops_with_one_check() {
    let levels: [str; 2] = ["-O2", "-O3"];
    for k in 0..2usize {
        // A fresh project each time: the first build's cache would replay the unit, whose bodies then
        // print nothing.
        let p = cli::proj_new();
        p.mkfile("main.spc", VERSION_LEVELS);
        let r = cli::superc_env_in(
            p.dir(),
            "SC_LIR_PRINT",
            "ver_",
            format("build {} main.spc -o app", levels[k]).as_str(),
        );
        let one = hot_check(printed(r.text(), "ver_one"));
        let two = hot_check(printed(r.text(), "ver_two"));
        let sum = printed(r.text(), "ver_sum");
        let clean = !hot_check(sum) && sum.contains("load.v") && !sum.contains("vcmp.uge");
        let ok = r.ok() && !one && two == (k == 0) && clean;
        if !ok {
            r.show();
        }
        assert(ok, levels[k]);
    }
}

// A copy loop goes, a `memcpy` in its place, whatever the numbers of its instructions: `mem_run` reads the
// other instructions' operands and the edges' arguments, not their other fields (with 4, 6 or 8 stores before
// it, an edge's or a constant's field equals the load's number). `@run` copies 5 bytes after `@c4`'s stores.
@test
fn copy_loops_go_whatever_their_numbers() {
    let (b, a) = optimized_loops(
        M"(lir ptr 4
sym @c4 fn global noinline
sym @c6 fn global noinline
sym @c8 fn global noinline
sym @run fn global
sym @buf data global
sym @src data global
sym @pad data global
fn @c4
  sig (ptr, ptr, i32, ptr) -> void
  ref p0 0 noalias
  ref p1 0 readonly
b0(v0: ptr, v1: ptr, v2: i32, v3: ptr):
  store v2, v3+0 align 0
  store v2, v3+4 align 0
  store v2, v3+8 align 0
  store v2, v3+12 align 0
  v4 = iconst.i32 0
  v5 = iconst.i32 1
  jmp b1(v4)
b1(v6: i32):
  v7 = icmp.ult v6, v2
  br v7, b2, b3
b2:
  v8 = ptradd v1, v6 * 1
  v9 = load.i8 v8 align 0
  v10 = ptradd v0, v6 * 1
  store v9, v10 align 0
  v11 = add.i32 v6, v5
  jmp b1(v11)
b3:
  ret
fn @c6
  sig (ptr, ptr, i32, ptr) -> void
  ref p0 0 noalias
  ref p1 0 readonly
b0(v0: ptr, v1: ptr, v2: i32, v3: ptr):
  store v2, v3+0 align 0
  store v2, v3+4 align 0
  store v2, v3+8 align 0
  store v2, v3+12 align 0
  store v2, v3+16 align 0
  store v2, v3+20 align 0
  v4 = iconst.i32 0
  v5 = iconst.i32 1
  jmp b1(v4)
b1(v6: i32):
  v7 = icmp.ult v6, v2
  br v7, b2, b3
b2:
  v8 = ptradd v1, v6 * 1
  v9 = load.i8 v8 align 0
  v10 = ptradd v0, v6 * 1
  store v9, v10 align 0
  v11 = add.i32 v6, v5
  jmp b1(v11)
b3:
  ret
fn @c8
  sig (ptr, ptr, i32, ptr) -> void
  ref p0 0 noalias
  ref p1 0 readonly
b0(v0: ptr, v1: ptr, v2: i32, v3: ptr):
  store v2, v3+0 align 0
  store v2, v3+4 align 0
  store v2, v3+8 align 0
  store v2, v3+12 align 0
  store v2, v3+16 align 0
  store v2, v3+20 align 0
  store v2, v3+24 align 0
  store v2, v3+28 align 0
  v4 = iconst.i32 0
  v5 = iconst.i32 1
  jmp b1(v4)
b1(v6: i32):
  v7 = icmp.ult v6, v2
  br v7, b2, b3
b2:
  v8 = ptradd v1, v6 * 1
  v9 = load.i8 v8 align 0
  v10 = ptradd v0, v6 * 1
  store v9, v10 align 0
  v11 = add.i32 v6, v5
  jmp b1(v11)
b3:
  ret
fn @run
  sig (i32) -> i64
b0(v0: i32):
  v1 = symaddr @buf
  v2 = symaddr @src
  v3 = symaddr @pad
  call @c4(v1, v2, v0, v3) : (ptr, ptr, i32, ptr) -> void
  v4 = load.i64 v1 align 3
  ret v4
data @buf size 8 align 3 bytes aaaaaaaaaaaaaaaa
data @src size 8 align 3 bytes 0001020304050607
data @pad size 32 align 3 bytes 0000000000000000000000000000000000000000000000000000000000000000
)",
        0,
        false,
        lu::Budgets {
            peel: 0,
            partial: 0,
            version: 0,
            version_checks: u32::MAX,
            unswitch: 0,
            rotate: 0,
            vector: 0,
            interleave: 0,
            fin: 512,
        },
    );
    for name in ["c4", "c6", "c8"] {
        let c = text_of(&a, name);
        assert(c.contains("memcpy") && !c.contains("load.i8"), c.as_str());
    }
    let five: []u64 = [5];
    same_result(&b, &a, "run", five, 0xAAAAAA0403020100u64);
}

// A loop that copies each 12-byte element as an 8-byte and a 4-byte pair goes, one `memcpy` of 12 bytes an
// element in its place (`mem_pairs`); one whose pairs leave 4 bytes of each element (a 16-byte step) stays.
@test
fn a_copy_loop_of_pairs_covering_its_element_goes() {
    let (b, a) = optimized_loops(
        M"(lir ptr 8
sym @pairs fn global noinline
sym @holes fn global noinline
sym @run fn global
fn @pairs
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
  v8 = load.i64 v7 align 0
  v9 = load.i32 v7+8 align 0
  v10 = ptradd v0, v5 * 12
  store v8, v10 align 0
  store v9, v10+8 align 0
  v11 = add.i64 v5, v4
  jmp b1(v11)
b3:
  ret
fn @holes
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
  v7 = ptradd v1, v5 * 16
  v8 = load.i64 v7 align 0
  v9 = load.i32 v7+8 align 0
  v10 = ptradd v0, v5 * 16
  store v8, v10 align 0
  store v9, v10+8 align 0
  v11 = add.i64 v5, v4
  jmp b1(v11)
b3:
  ret
fn @run
  sig (i64) -> i64
  slot s0 size 64 align 3
  slot s1 size 64 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 72623859790382856
  v4 = iconst.i64 -1
  store v3, v1 align 3
  store v4, v1+8 align 3
  store v3, v1+16 align 3
  store v4, v1+24 align 3
  store v3, v1+32 align 3
  store v4, v1+40 align 3
  call @pairs(v2, v1, v0) : (ptr, ptr, i64) -> void
  v5 = load.i64 v2 align 3
  v6 = load.i64 v2+16 align 3
  v7 = xor.i64 v5, v6
  ret v7
)",
        0,
        false,
        lu::Budgets {
            peel: 0,
            partial: 0,
            version: 0,
            version_checks: u32::MAX,
            unswitch: 0,
            rotate: 0,
            vector: 0,
            interleave: 0,
            fin: 512,
        },
    );
    let p = text_of(&a, "pairs");
    assert(p.contains("memcpy") && !p.contains("load.i32"), p.as_str());
    let h = text_of(&a, "holes");
    assert(!h.contains("memcpy") && h.contains("load.i32"), h.as_str());
    for n in 0..4u64 {
        let args: []u64 = [n];
        same_result(&b, &a, "run", args, run_of(&b, "run", args));
    }
}

// A load of an aggregate argument (a copy the callee owns) that nothing writes leaves the loop, though
// the loop stores through another pointer.
@test
fn a_load_of_an_unwritten_aggregate_argument_leaves_its_loop() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @sum fn global noinline
sym @main fn global
fn @sum
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0, ptr) -> i64
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jmp b1(v2, v2)
b1(v4: i64, v5: i64):
  v6 = load.i64 v0+8 align 3
  v7 = icmp.ult v4, v6
  br v7, b2, b3
b2:
  store v4, v1 align 3
  v8 = add.i64 v5, v4
  v9 = add.i64 v4, v3
  jmp b1(v9, v8)
b3:
  ret v5
fn @main
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig () -> i64
  slot s0 size 16 align 3
  slot s1 size 8 align 3
b0:
  v0 = slotaddr s0
  v1 = slotaddr s1
  v2 = iconst.i64 5
  store v2, v0+8 align 3
  v3 = call.i64 @sum(v0, v1) : (l0, ptr) -> i64
  ret v3
)",
    );
    let t = text_of(&a, "sum");
    let ld = t.as_str().find("load");
    let loop_head = t.as_str().find("b1(");
    assert(ld >= 0 && loop_head >= 0 && ld < loop_head, t.as_str());
    let none: []u64 = [];
    same_result(&b, &a, "main", none, 10);
}

// A counted loop whose body may leave it (a search, the vectorizer's `vexit` shape) does not partially
// unroll: the unroller copies a body that jumps back. Each result is the one of the body before.
@test
fn a_search_loop_stays_one_loop_when_partial_unrolling_runs() {
    let (b, a) = optimized_loops(
        M"(lir ptr 8
sym @find fn global
fn @find
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jmp b1(v2)
b1(v4: i64):
  v5 = icmp.ult v4, v0
  br v5, b2, b4(v0)
b2:
  v6 = mul.i64 v4, v4
  v7 = add.i64 v4, v3
  v8 = icmp.eq v6, v1
  br v8, b3, b1(v7)
b3:
  ret v4
b4(v9: i64):
  ret v9
)",
        0,
        false,
        lu::Budgets {
            peel: 0,
            partial: 16,
            version: 0,
            version_checks: u32::MAX,
            unswitch: 0,
            rotate: 0,
            vector: 0,
            interleave: 0,
            fin: 0,
        },
    );
    let cases: [[u64; 3]; 5] = [[100, 49, 7], [100, 50, 100], [10, 81, 9], [5, 81, 5], [0, 0, 0]];
    for k in 0..5 {
        let x: []u64 = [cases[k][0], cases[k][1]];
        same_result(&b, &a, "find", x, cases[k][2]);
    }
}

// A load of an exclusive reference parameter's referent (`ref p0 16 noalias`, a `&mut`) leaves a loop
// whose stores go through other pointers; not when the parameter escapes into a call (one that keeps the
// pointer), nor when it is a shared reference, which another pointer may reach.
@test
fn a_load_of_an_exclusive_reference_leaves_a_loop_that_writes_elsewhere() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @sink fn global noinline
sym @fill fn global noinline
sym @leaky fn global noinline
sym @shared fn global noinline
sym @drive fn global
sym @kept data global
data @kept size 8 align 3
fn @sink
  sig (ptr) -> void
b0(v0: ptr):
  v1 = symaddr @kept
  store v0, v1 align 3
  ret
fn @fill
  sig (ptr) -> i64
  ref p0 16 noalias
b0(v0: ptr):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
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
fn @leaky
  sig (ptr) -> i64
  ref p0 16 noalias
b0(v0: ptr):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  call @sink(v0) : (ptr) -> void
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
fn @shared
  sig (ptr) -> i64
  ref p0 16
b0(v0: ptr):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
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
  store v1, v0 align 3
  store v2, v0+8 align 3
  v3 = call.i64 @fill(v0) : (ptr) -> i64
  v4 = call.i64 @leaky(v0) : (ptr) -> i64
  v5 = call.i64 @shared(v0) : (ptr) -> i64
  v6 = add.i64 v3, v4
  v7 = add.i64 v6, v5
  ret v7
)",
    );
    let f = text_of(&a, "fill");
    let at = f.as_str().find("load.i64 v0+8");
    assert(at >= 0 && at < f.as_str().find("b1("), f.as_str());
    let l = text_of(&a, "leaky");
    assert(l.as_str().find("load.i64 v0+8") > l.as_str().find("b1("), l.as_str());
    let s = text_of(&a, "shared");
    assert(s.as_str().find("load.i64 v0+8") > s.as_str().find("b1("), s.as_str());
    let none: []u64 = [];
    same_result(&b, &a, "drive", none, 48);
}

// A `static mut` a loop reads and writes stays in a register across it (`promote_places`): loaded before,
// stored back after only when the loop changed it (a loop that wrote nothing, as one that ran no
// iteration, writes nothing), when the loop's other accesses touch other objects or type tags (`tally`,
// `other`). A call, a fence, or a store through a pointer of the static's type tag keeps it in memory.
@test
fn a_static_a_loop_updates_stays_in_a_register() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @count data global
data @count size 4 align 2
sym @base data global
data @base size 4 align 2
sym @opaque fn global noinline
sym @tally fn global noinline
sym @other fn global noinline
sym @called fn global noinline
sym @fenced fn global noinline
sym @pointed fn global noinline
sym @drive fn global
fn @opaque
  sig () -> void
b0:
  v0 = symaddr @base
  v1 = iconst.i32 1
  store v1, v0 align 2
  ret
fn @tally
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = symaddr @count
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3)
b1(v5: i64):
  v6 = icmp.slt v5, v1
  br v6, b2, b3
b2:
  v7 = ptradd v0, v5 * 8
  v8 = load.i64 v7 align 3 tbaa 4
  v9 = trunc.i32 v8
  v10 = load.i32 v2 align 2 tbaa 3
  v11 = add.i32 v10, v9
  store v11, v2 align 2 tbaa 3
  v12 = add.i64 v5, v4
  jmp b1(v12)
b3:
  ret
fn @other
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = symaddr @count
  v3 = symaddr @base
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  jmp b1(v4)
b1(v6: i64):
  v7 = icmp.slt v6, v1
  br v7, b2, b3
b2:
  v8 = ptradd v0, v6 * 8
  v9 = load.i64 v8 align 3 tbaa 4
  v10 = trunc.i32 v9
  v11 = load.i32 v2 align 2 tbaa 3
  v12 = add.i32 v11, v10
  store v12, v2 align 2 tbaa 3
  v13 = load.i32 v3 align 2 tbaa 3
  v14 = add.i32 v13, v10
  store v14, v3 align 2 tbaa 3
  v15 = add.i64 v6, v5
  jmp b1(v15)
b3:
  ret
fn @called
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = symaddr @count
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3)
b1(v5: i64):
  v6 = icmp.slt v5, v1
  br v6, b2, b3
b2:
  v7 = ptradd v0, v5 * 8
  v8 = load.i64 v7 align 3 tbaa 4
  v9 = trunc.i32 v8
  v10 = load.i32 v2 align 2 tbaa 3
  v11 = add.i32 v10, v9
  store v11, v2 align 2 tbaa 3
  call @opaque() : () -> void
  v12 = add.i64 v5, v4
  jmp b1(v12)
b3:
  ret
fn @fenced
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = symaddr @count
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3)
b1(v5: i64):
  v6 = icmp.slt v5, v1
  br v6, b2, b3
b2:
  v7 = ptradd v0, v5 * 8
  v8 = load.i64 v7 align 3 tbaa 4
  v9 = trunc.i32 v8
  v10 = load.i32 v2 align 2 tbaa 3
  v11 = add.i32 v10, v9
  store v11, v2 align 2 tbaa 3
  fence seq_cst
  v12 = add.i64 v5, v4
  jmp b1(v12)
b3:
  ret
fn @pointed
  sig (ptr, i64, ptr) -> void
b0(v0: ptr, v1: i64, v2: ptr):
  v3 = symaddr @count
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  jmp b1(v4)
b1(v6: i64):
  v7 = icmp.slt v6, v1
  br v7, b2, b3
b2:
  v8 = ptradd v0, v6 * 8
  v9 = load.i64 v8 align 3 tbaa 4
  v10 = trunc.i32 v9
  v11 = load.i32 v3 align 2 tbaa 3
  v12 = add.i32 v11, v10
  store v12, v3 align 2 tbaa 3
  store v10, v2 align 2 tbaa 3
  v13 = add.i64 v6, v5
  jmp b1(v13)
b3:
  ret
fn @drive
  sig () -> i32
  slot s0 size 32 align 3
  slot s1 size 4 align 2
b0:
  v0 = slotaddr s0
  v1 = slotaddr s1
  v2 = iconst.i64 3
  v3 = iconst.i64 5
  v4 = iconst.i64 0
  store v2, v0 align 3
  store v3, v0+8 align 3
  store v2, v0+16 align 3
  store v3, v0+24 align 3
  call @tally(v0, v4) : (ptr, i64) -> void
  call @tally(v0, v2) : (ptr, i64) -> void
  call @other(v0, v2) : (ptr, i64) -> void
  call @called(v0, v2) : (ptr, i64) -> void
  call @fenced(v0, v2) : (ptr, i64) -> void
  call @pointed(v0, v2, v1) : (ptr, i64, ptr) -> void
  v5 = symaddr @count
  v6 = load.i32 v5 align 2
  v7 = load.i32 v1 align 2
  v8 = add.i32 v6, v7
  ret v8
)",
    );
    let kept: [str; 2] = ["tally", "other"];
    for name in kept {
        let t = text_of(&a, name);
        assert(!stored_in_loop(&t) && t.as_str().find("icmp.ne") >= 0, t.as_str());
    }
    let stay: [str; 3] = ["called", "fenced", "pointed"];
    for name in stay {
        let t = text_of(&a, name);
        assert(stored_in_loop(&t), t.as_str());
    }
    // tally 0, then 3 + 5 + 3; other, called, fenced and pointed the same each; pointed's slot 3.
    let none: []u64 = [];
    same_result(&b, &a, "drive", none, 58);
}

// A thread-local variable a loop reads and writes stays in a register across it as a `static mut` does: a
// loop that calls nothing has no suspension point, so the address from before it stays the thread's.
@test
fn a_thread_local_a_loop_updates_stays_in_a_register() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @count tls global
sym @tally fn global noinline
sym @drive fn global
fn @tally
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = symaddr @count
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3)
b1(v5: i64):
  v6 = icmp.slt v5, v1
  br v6, b2, b3
b2:
  v7 = ptradd v0, v5 * 8
  v8 = load.i64 v7 align 3 tbaa 4
  v9 = trunc.i32 v8
  v10 = load.i32 v2 align 2 tbaa 3
  v11 = add.i32 v10, v9
  store v11, v2 align 2 tbaa 3
  v12 = add.i64 v5, v4
  jmp b1(v12)
b3:
  ret
fn @drive
  sig () -> i32
  slot s0 size 24 align 3
b0:
  v0 = slotaddr s0
  v1 = iconst.i64 3
  v2 = iconst.i64 5
  store v1, v0 align 3
  store v2, v0+8 align 3
  store v1, v0+16 align 3
  call @tally(v0, v1) : (ptr, i64) -> void
  call @tally(v0, v1) : (ptr, i64) -> void
  v3 = symaddr @count
  v4 = load.i32 v3 align 2
  ret v4
data @count size 4 align 2
)",
    );
    let t = text_of(&a, "tally");
    assert(!stored_in_loop(&t) && t.as_str().find("icmp.ne") >= 0, t.as_str());
    let none: []u64 = [];
    same_result(&b, &a, "drive", none, 22);
}

// Whether body text `t` stores to `@count` in the block that loads its loop's elements (`load.i64`).
fn stored_in_loop(t: &String) bool {
    let s = t.as_str();
    let at = s.find(" = symaddr @count");
    assert(at >= 0, s);
    let mut from = at as usize;
    // Each step goes back one byte, to the value's name.
    while from > 0 && s.byte_at(from - 1) != b' ' {
        from -= 1;
    }
    let pat = format(", {} align", s.slice(from, at as usize));
    return block_at(s, s.find("load.i64") as usize).find(&pat) >= 0;
}

// Loads of an exclusive reference's fields leave a loop that stores only another field through the
// parameter itself (`self.len += 1`, a `Vector` push): `cap` and `data` move out; `len`, which the loop
// also stores, stays in a register across it and is stored back after it (`promote_places`), and so
// does a field the loop stores what it loaded to (`stuck`).
@test
fn loads_of_fields_the_loop_does_not_store_leave_it() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @count fn global noinline
sym @stuck fn global noinline
sym @drive fn global
fn @count
  sig (ptr) -> i64
  ref p0 24 noalias
b0(v0: ptr):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  jmp b1(v1)
b1(v3: i64):
  v4 = load.i64 v0+16 align 3
  v5 = icmp.ult v3, v4
  br v5, b2, b3
b2:
  v6 = load.ptr v0 align 3
  v7 = ptradd v6, v3 * 8
  store v3, v7 align 3
  v8 = load.i64 v0+8 align 3
  v9 = add.i64 v8, v2
  store v9, v0+8 align 3
  v10 = add.i64 v3, v2
  jmp b1(v10)
b3:
  v11 = load.i64 v0+8 align 3
  ret v11
fn @stuck
  sig (ptr) -> i64
  ref p0 24 noalias
b0(v0: ptr):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  jmp b1(v1)
b1(v3: i64):
  v4 = load.i64 v0+16 align 3
  v5 = icmp.ult v3, v4
  br v5, b2, b3
b2:
  v6 = load.ptr v0 align 3
  v7 = ptradd v6, v3 * 8
  store v3, v7 align 3
  store v4, v0+16 align 3
  v8 = add.i64 v3, v2
  jmp b1(v8)
b3:
  ret v3
fn @drive
  sig () -> i64
  slot s0 size 24 align 3
  slot s1 size 64 align 3
b0:
  v0 = slotaddr s0
  v1 = slotaddr s1
  v2 = iconst.i64 0
  v3 = iconst.i64 5
  store v1, v0 align 3
  store v2, v0+8 align 3
  store v3, v0+16 align 3
  v4 = call.i64 @count(v0) : (ptr) -> i64
  v5 = call.i64 @stuck(v0) : (ptr) -> i64
  v6 = load.i64 v1+32 align 3
  v7 = add.i64 v4, v5
  v8 = add.i64 v7, v6
  ret v8
)",
    );
    let c = text_of(&a, "count");
    let head = c.as_str().find("b1(");
    let cap = c.as_str().find("load.i64 v0+16");
    let data = c.as_str().find("load.ptr v0");
    assert(cap >= 0 && cap < head && data >= 0 && data < head, c.as_str());
    let len = c.as_str().find("load.i64 v0+8");
    assert(len >= 0 && len < head && c.as_str().find(", v0+8 align") > head, c.as_str());
    let s = text_of(&a, "stuck");
    let sl = s.as_str().find("load.i64 v0+16");
    assert(sl >= 0 && sl < s.as_str().find("b1("), s.as_str());
    let none: []u64 = [];
    same_result(&b, &a, "drive", none, 14);
}

// A by-value view parameter the body does not rebind (`ref inner`) keeps its own words, the element
// pointer and the length, for the whole call: an inlined length getter (an exclusive `self`, whose copy
// reads the view through its entry parameter) after a store of an element of the length's type reads
// the length the first copy read, for an exclusive view and for a read-only one. The referent of a plain
// reference parameter has no such promise: its second load stays.
@test
fn a_view_parameter_keeps_its_length_across_element_stores() {
    let (_, a) = optimized(
        M"(lir ptr 8
file f0 "view.spc"
sym @len fn global
sym @put fn global
sym @get fn global
sym @plain fn global
fn @len
  sig (ptr) -> i64
  ref p0 16 noalias
b0(v0: ptr):
  v1 = load.i64 v0+8 align 3 tbaa 4
  ret v1
fn @put
  file f0
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0, i64) -> i64
  ref p0 8 inner noalias
b0(v0: ptr, v1: i64):
  v2 = call.i64 @len(v0) : (ptr) -> i64 !3:5
  v3 = load.ptr v0 align 3 tbaa 8
  store v1, v3 align 3 tbaa 4
  v4 = call.i64 @len(v0) : (ptr) -> i64 !4:5
  v5 = load.ptr v0 align 3 tbaa 8
  store v1, v5+8 align 3 tbaa 4
  v6 = add.i64 v2, v4
  ret v6
fn @get
  file f0
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0, ptr) -> i64
  ref p0 8 inner readonly
b0(v0: ptr, v1: ptr):
  v2 = call.i64 @len(v0) : (ptr) -> i64 !7:5
  v3 = iconst.i64 7
  store v3, v1 align 3 tbaa 4
  v4 = call.i64 @len(v0) : (ptr) -> i64 !8:5
  v5 = add.i64 v2, v4
  ret v5
fn @plain
  file f0
  sig (ptr, ptr) -> i64
  ref p0 16
b0(v0: ptr, v1: ptr):
  v2 = call.i64 @len(v0) : (ptr) -> i64 !11:5
  v3 = iconst.i64 7
  store v3, v1 align 3 tbaa 4
  v4 = call.i64 @len(v0) : (ptr) -> i64 !12:5
  v5 = add.i64 v2, v4
  ret v5
)",
    );
    let names: []str = ["put", "get"];
    for k in 0..names.len() {
        let t = text_of(&a, names[k]);
        assert(!t.contains("call") && count_of(&t, "load.i64 v0+8") == 1, t.as_str());
    }
    let p = text_of(&a, "plain");
    assert(!p.contains("call") && count_of(&p, "load.i64 v0+8") == 2, p.as_str());
}

// A loop that a branch enters gets a preheader before the walk, which hoists into it a load the loop
// does not write: here a field of the aggregate the caller passes, read through a constant offset.
@test
fn a_load_leaves_a_loop_a_branch_enters() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f fn global noinline
sym @top fn global
fn @f
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i64]
  sig (l0, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = icmp.ne v1, v2
  br v4, b1(v2, v2), b2(v2)
b1(v5: i64, v6: i64):
  v7 = ptradd v0+8
  v8 = load.i64 v7 align 3
  v9 = add.i64 v6, v8
  v10 = add.i64 v5, v3
  v11 = icmp.ult v10, v1
  br v11, b1(v10, v9), b2(v9)
b2(v12: i64):
  ret v12
fn @top
  layout l0 size 24 align 3 [0 i64, 8 i64, 16 i64]
  sig (i64) -> i64
  slot s0 size 24 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 5
  store v2, v1+8 align 3
  v3 = call.i64 @f(v1, v0) : (l0, i64) -> i64
  ret v3
)",
    );
    let t = text_of(&a, "f");
    // The load sits in a block of no parameters: the preheader, not the loop.
    let mut label = "";
    let mut ok = false;
    for line in t.as_str().split("\n") {
        if line.starts_with("b") {
            label = line;
        } else if line.contains("load.i64") {
            ok = !label.contains("(");
        }
    }
    assert(ok, t.as_str());
    let x: []u64 = [4];
    same_result(&b, &a, "top", x, 20);
}

// A loop whose only writes go to a private slot leaves the loads of other memory unchanged: they leave
// the loop.
@test
fn a_loop_writing_a_private_slot_hoists_other_loads() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f fn global noinline
sym @top fn global
fn @f
  sig (ptr, i64) -> i64
  ref p0 8
  slot s0 size 64 align 3
b0(v0: ptr, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 7
  jmp b1(v3)
b1(v6: i64):
  v7 = load.i64 v0 align 3
  v8 = and.i64 v6, v5
  v9 = ptradd v2, v8 * 8
  store v7, v9 align 3
  v10 = add.i64 v6, v4
  v11 = icmp.slt v10, v1
  br v11, b1(v10), b2
b2:
  v12 = load.i64 v2 align 3
  ret v12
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
    let at = t.as_str().find("load.i64 v0");
    let loop_at = t.as_str().find("b1(");
    assert(at >= 0 && loop_at >= 0 && at < loop_at, t.as_str());
    let x: []u64 = [42];
    same_result(&b, &a, "top", x, 42);
}

// A slot whose address goes to a call that keeps no pointer of it (`Sym.esc`) is a class of its own: a call
// in the loop that takes no address of it writes none of its bytes, so its load leaves the loop.
@test
fn a_load_of_a_slot_no_call_of_the_loop_takes_leaves_it() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @fill fn global noinline
sym @tick fn global noinline
sym @f fn global noinline
sym @g data global
data @g size 8 align 3 bytes 0000000000000000
fn @fill
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  store v1, v0+8 align 3
  ret
fn @tick
  sig () -> i64
b0:
  v0 = symaddr @g
  v1 = load.i64 v0 align 3
  v2 = iconst.i64 1
  v3 = add.i64 v1, v2
  store v3, v0 align 3
  ret v3
fn @f
  sig (i64) -> i64
  slot s0 size 16 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  call @fill(v1, v0) : (ptr, i64) -> void
  jmp b1(v2, v2)
b1(v4: i64, v5: i64):
  v6 = load.i64 v1+8 align 3
  v7 = call.i64 @tick() : () -> i64
  v8 = add.i64 v5, v6
  v9 = add.i64 v4, v3
  v10 = icmp.slt v9, v0
  br v10, b1(v9, v8), b2(v8)
b2(v11: i64):
  ret v11
)",
    );
    let t = text_of(&a, "f");
    let at = t.as_str().find("load.i64 v1+8");
    let loop_at = t.as_str().find("b1(");
    assert(at >= 0 && loop_at >= 0 && at < loop_at, t.as_str());
    let x: []u64 = [4];
    same_result(&b, &a, "f", x, 16);
}

// A loop that writes a private slot keeps that slot's loads: a counter kept in it counts.
@test
fn a_loop_writing_a_private_slot_keeps_its_loads() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f fn global noinline
sym @top fn global
fn @f
  sig (ptr, i64) -> i64
  slot s0 size 32 align 3
b0(v0: ptr, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i8 32
  store v3, v2+16 align 3
  jmp b1
b1:
  v6 = load.i64 v2+16 align 3
  v7 = icmp.ult v6, v1
  br v7, b2, b4
b2:
  v8 = ptradd v0, v6 * 1
  v9 = load.i8 v8 align 0
  v10 = icmp.eq v9, v5
  br v10, b3, b4
b3:
  v11 = load.i64 v2+16 align 3
  v12 = add.i64 v11, v4
  store v12, v2+16 align 3
  jmp b1
b4:
  v13 = load.i64 v2+16 align 3
  ret v13
fn @top
  sig (i64) -> i64
  slot s0 size 8 align 3
b0(v0: i64):
  v1 = slotaddr s0
  store v0, v1 align 3
  v2 = iconst.i64 8
  v3 = call.i64 @f(v1, v2) : (ptr, i64) -> i64
  ret v3
)",
    );
    let x: []u64 = [0x2020202041202020];
    same_result(&b, &a, "top", x, 3);
}

// A call of a function that only reads, first in its loop's header with arguments from outside the loop,
// which writes no memory, leaves the loop: the preheader runs it once.
@test
fn a_reading_call_leaves_a_loop_that_writes_nothing() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @rd fn global noinline
sym @f fn global noinline
sym @top fn global
fn @rd
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i64 v0 align 3
  ret v1
fn @f
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jmp b1(v2, v2)
b1(v4: i64, v5: i64):
  v6 = call.i64 @rd(v0) : (ptr) -> i64
  v7 = add.i64 v5, v6
  v8 = add.i64 v4, v3
  v9 = icmp.slt v8, v1
  br v9, b1(v8, v7), b2
b2:
  ret v7
fn @top
  sig (i64) -> i64
  slot s0 size 8 align 3
b0(v0: i64):
  v1 = slotaddr s0
  store v0, v1 align 3
  v2 = iconst.i64 5
  v3 = call.i64 @f(v1, v2) : (ptr, i64) -> i64
  ret v3
)",
    );
    let t = text_of(&a, "f");
    let at = t.as_str().find("call.i64 @rd");
    let loop_at = t.as_str().find("b1(");
    assert(at >= 0 && loop_at >= 0 && at < loop_at, t.as_str());
    let x: []u64 = [7];
    same_result(&b, &a, "top", x, 35);
}

// A load at the start of a loop's header, before anything that may leave or trap, runs on every entry
// into the loop: it leaves the loop though its address may fault (a view's element), when the loop's
// stores keep apart from it (the exclusive view's elements).
@test
fn a_load_each_iteration_starts_with_leaves_its_loop() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f fn global
fn @f
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0, l0) -> i64
  ref p0 0 inner noalias
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 0
  v3 = iconst.i64 3
  v4 = iconst.i64 1
  v5 = load.i64 v0+8 align 3 tbaa 4
  v6 = load.ptr v0 align 3 tbaa 8
  v7 = load.ptr v1 align 3 tbaa 8
  v8 = icmp.ne v5, v2
  br v8, b1(v2, v2), b2(v2)
b1(v9: i64, v10: i64):
  v11 = load.i64 v7 align 3 tbaa 4
  v12 = ptradd v6, v9 * 8
  v13 = load.i64 v12 align 3 tbaa 4
  v14 = mul.i64 v13, v3
  store v14, v12 align 3 tbaa 4
  v15 = add.i64 v10, v11
  v16 = add.i64 v9, v4
  v17 = icmp.ult v16, v5
  br v17, b1(v16, v15), b2(v15)
b2(v18: i64):
  ret v18
)",
    );
    let t = text_of(&a, "f");
    let at = t.as_str().find("b1(");
    let end = t.as_str().find("\nb2(");
    assert(at >= 0 && end > at && !t.as_str().slice(at as usize, end as usize).contains("load.i64 v7"), t.as_str());
    let _ = b;
}

// A loop that reads and writes a place through an exclusive pointer from outside it, and touches no other
// byte of it, keeps the place in a register: one load before the loop, one store after it, each loop of
// a body its own place; not when the loop also writes through a pointer that may be the same.
@test
fn a_loop_keeps_an_exclusive_place_in_a_register() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @mix fn global noinline
sym @mixany fn global noinline
sym @twice fn global noinline
sym @top fn global
fn @mix
  sig (ptr, ptr, i64) -> void
  ref p0 8 noalias
  ref p1 24
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 31
  jmp b1(v3)
b1(v6: i64):
  v7 = icmp.ult v6, v2
  br v7, b2, b3
b2:
  v8 = ptradd v1, v6 * 8
  v9 = load.i64 v8 align 3
  v10 = load.i64 v0 align 3
  v11 = mul.i64 v10, v5
  v12 = add.i64 v11, v9
  store v12, v0 align 3
  v13 = add.i64 v6, v4
  jmp b1(v13)
b3:
  ret
fn @mixany
  sig (ptr, ptr, i64) -> void
  ref p0 8
  ref p1 24
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 31
  jmp b1(v3)
b1(v6: i64):
  v7 = icmp.ult v6, v2
  br v7, b2, b3
b2:
  v8 = ptradd v1, v6 * 8
  v9 = load.i64 v8 align 3
  v10 = load.i64 v0 align 3
  v11 = mul.i64 v10, v5
  v12 = add.i64 v11, v9
  store v12, v0 align 3
  store v12, v8 align 3
  v13 = add.i64 v6, v4
  jmp b1(v13)
b3:
  ret
fn @twice
  sig (ptr, i64) -> void
  ref p0 16 noalias
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jmp b1(v2)
b1(v4: i64):
  v5 = icmp.ult v4, v1
  br v5, b2, b3(v2)
b2:
  v6 = load.i64 v0 align 3
  v7 = add.i64 v6, v4
  store v7, v0 align 3
  v8 = add.i64 v4, v3
  jmp b1(v8)
b3(v9: i64):
  v10 = icmp.ult v9, v1
  br v10, b4, b5
b4:
  v11 = load.i64 v0+8 align 3
  v12 = load.i64 v0 align 3
  v13 = add.i64 v11, v12
  store v13, v0+8 align 3
  v14 = add.i64 v9, v3
  jmp b3(v14)
b5:
  ret
fn @top
  sig (i64) -> i64
  slot s0 size 8 align 3
  slot s1 size 24 align 3
  slot s2 size 16 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 2
  v4 = iconst.i64 3
  v5 = iconst.i64 5
  v6 = iconst.i64 3
  store v0, v1 align 3
  store v3, v2 align 3
  store v4, v2+8 align 3
  store v5, v2+16 align 3
  call @mix(v1, v2, v6) : (ptr, ptr, i64) -> void
  call @mixany(v1, v2, v6) : (ptr, ptr, i64) -> void
  v7 = load.i64 v1 align 3
  v8 = load.i64 v2+16 align 3
  v9 = add.i64 v7, v8
  v10 = slotaddr s2
  store v0, v10 align 3
  store v0, v10+8 align 3
  call @twice(v10, v6) : (ptr, i64) -> void
  v11 = load.i64 v10+8 align 3
  v12 = add.i64 v9, v11
  ret v12
)",
    );
    // The loop's body: the block of the multiplication.
    let m = text_of(&a, "mix");
    let mul = m.as_str().find("mul.i64");
    assert(mul >= 0 && m.as_str().find("load.i64 v0") >= 0, m.as_str());
    let body = block_at(&m, mul as usize);
    assert(!body.contains(", v0 ") && !body.contains("load.i64 v0"), m.as_str());
    let n = text_of(&a, "mixany");
    let nmul = n.as_str().find("mul.i64");
    assert(nmul >= 0 && block_at(&n, nmul as usize).contains("load.i64 v0"), n.as_str());
    // mix: x = ((x * 31 + 2) * 31 + 3) * 31 + 5; mixany: the same again, each element set to the running
    // value, the last of which it returns beside x.
    let x: []u64 = [1];
    let m1 = ((1u64 * 31 + 2) * 31 + 3) * 31 + 5;
    let e0 = m1 * 31 + 2;
    let e1 = e0 * 31 + 3;
    let e2 = e1 * 31 + 5;
    // twice: x + 0 + 1 + 2 into the first field, then the second field adds it three times.
    let w = text_of(&a, "twice");
    assert(!w.contains("slot"), w.as_str());
    same_result(&b, &a, "top", x, e2 + e2 + 1 + 3 * 4);
}

// A place the loop reaches on its first pass only after a check (`d[0] += a[k]` over an exclusive `Vector`
// `d`: `d.len() == 0` panics) stays in a register through a guard before the loop (`Opt::guarded`): the
// header's test on the entry values (an empty `a` reads nothing, not even through `d`'s null buffer), then the
// check, to its panic, then the place's load. The loop stores nothing and its sum vectorizes. Every path
// gives the original's result: an empty loop, the panic, the sums.
@test
fn a_checked_place_stays_in_a_register_through_a_guard() {
    let src = M"(lir ptr 8
sym @sum2 fn global
sym @drive fn global
fn @sum2
  sig (ptr, ptr) -> void
  ref p0 24 noalias
  ref p1 24 readonly
  owned p0 0
  owned p1 0
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = load.i64 v1+8 align 3 tbaa 4
  v5 = load.ptr v1 align 3 tbaa 8
  v6 = load.i64 v0+8 align 3 tbaa 4
  v7 = icmp.eq v6, v2
  v8 = load.ptr v0 align 3 tbaa 8
  jmp b1(v2)
b1(v9: i64):
  v10 = icmp.ult v9, v4
  br v10, b3, b2
b2:
  ret
b3:
  v11 = ptradd v5, v9 * 4
  v12 = load.i32 v11 align 2 tbaa 3
  br v7, b5, b4
b4:
  v13 = load.i32 v8 align 2 tbaa 3
  v14 = add.i32 v13, v12
  store v14, v8 align 2 tbaa 3
  v15 = add.i64 v9, v3
  jmp b1(v15)
b5: cold
  panic "index out of bounds"
fn @drive
  sig (i64, i64) -> i32
  slot s0 size 24 align 3
  slot s1 size 24 align 3
  slot s2 size 64 align 2
  slot s3 size 4 align 2
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = slotaddr s2
  v5 = slotaddr s3
  v6 = iconst.i32 10
  store v6, v5 align 2
  v7 = iconst.i64 0
  v8 = iconst.i64 1
  v9 = iconst.i64 16
  jmp b1(v7)
b1(v10: i64):
  v11 = icmp.ult v10, v9
  br v11, b2, b3
b2:
  v12 = ptradd v4, v10 * 4
  v13 = trunc.i32 v10
  v14 = mul.i32 v13, v13
  store v14, v12 align 2
  v15 = add.i64 v10, v8
  jmp b1(v15)
b3:
  v16 = icmp.eq v1, v7
  v17 = iconst.ptr 0
  v18 = select.ptr v16, v17, v5
  store v18, v2 align 3
  store v1, v2+8 align 3
  store v4, v3 align 3
  store v0, v3+8 align 3
  call @sum2(v2, v3) : (ptr, ptr) -> void
  v19 = load.i32 v5 align 2
  ret v19
)";
    let bu = lu::Budgets {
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
    let (b, a) = optimized_loops(src, 0, false, bu);
    // (the length of `a`, the length of `d`): an empty `a` with an empty `d`, one with a non-empty `d`, a
    // non-empty `a` with an empty `d` (the panic), sums of 1, 4, 5, 13 and 16 squares.
    let cases: [(u64, u64); 8] = [(0, 0), (0, 1), (3, 0), (1, 1), (4, 1), (5, 1), (13, 1), (16, 1)];
    for k in 0..8usize {
        let (n, dl) = unsafe cases[k];
        let xs: [u64; 2] = [n, dl];
        let mut e = leval::Eval::new(&b);
        let o = e.run(b.find_symbol("drive"), xs);
        let mut e2 = leval::Eval::new(&a);
        let o2 = e2.run(a.find_symbol("drive"), xs);
        assert_eq(o2.kind, o.kind);
        let mut want: u64 = 10;
        for q in 0..n {
            want += q * q;
        }
        if n != 0 && dl == 0 {
            assert(o.kind != leval::EV_OK, "the panic");
        } else {
            assert_eq(o.kind, leval::EV_OK);
            assert_eq(o.value & 0xFFFFFFFF, want);
            assert_eq(o2.value & 0xFFFFFFFF, want);
        }
    }
    let ts = text_of(&a, "sum2");
    assert(ts.contains("add.v4i32") && count_of(&ts, "store") == 1, ts.as_str());
}

// A loop's counter step tested against 0 after other work moves right before the test, where the backends
// test the flags it sets (`step_next`): `pow`'s `sub` follows the `mul`. `upto`'s step compared with the
// bound moves so too (its old value's reads end before it). `kept`'s product reads the step, which stays.
@test
fn a_counter_step_moves_to_its_comparison() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @pow fn global
sym @upto fn global
sym @kept fn global
fn @pow
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = iconst.i64 0
  v4 = icmp.eq v1, v3
  br v4, b2(v2), b1(v1, v2)
b1(v5: i64, v6: i64):
  v7 = sub.i64 v5, v2
  v8 = mul.i64 v6, v0
  v9 = icmp.ne v7, v3
  br v9, b1(v7, v8), b2(v8)
b2(v10: i64):
  ret v10
fn @upto
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = icmp.eq v1, v2
  br v4, b2(v2), b1(v2, v2)
b1(v5: i64, v6: i64):
  v7 = add.i64 v5, v3
  v8 = ptradd v0, v5 * 8
  v9 = load.i64 v8 align 3
  v10 = add.i64 v6, v9
  v11 = icmp.ult v7, v1
  br v11, b1(v7, v10), b2(v10)
b2(v12: i64):
  ret v12
fn @kept
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = iconst.i64 0
  v4 = icmp.eq v1, v3
  br v4, b2(v2), b1(v1, v2)
b1(v5: i64, v6: i64):
  v7 = sub.i64 v5, v2
  v8 = mul.i64 v6, v7
  v9 = icmp.ne v7, v3
  br v9, b1(v7, v8), b2(v8)
b2(v10: i64):
  ret v10
)",
    );
    let tp = text_of(&a, "pow");
    let tk = text_of(&a, "kept");
    let sp = tp.as_str().find("sub.i64");
    let mp = tp.as_str().find("mul.i64");
    assert(sp >= 0 && mp >= 0 && mp < sp, tp.as_str());
    let tu = text_of(&a, "upto");
    let su = tu.as_str().find("add.i64 v5");
    let lu = tu.as_str().find("load.i64");
    assert(su >= 0 && lu >= 0 && lu < su, tu.as_str());
    let sk = tk.as_str().find("sub.i64");
    let mk = tk.as_str().find("mul.i64");
    assert(sk >= 0 && mk >= 0 && sk < mk, tk.as_str());
    let p0: [u64; 2] = [3, 0];
    let p5: [u64; 2] = [3, 5];
    same_result(&b, &a, "pow", p0[0..2], 1);
    same_result(&b, &a, "pow", p5[0..2], 243);
    let k3: [u64; 2] = [0, 3];
    same_result(&b, &a, "kept", k3[0..2], 0);
}

// The place a loop keeps in a register (`promote_places`) is kept before the loop transforms: the final
// value of the loop's sum through an exclusive referent leaves no loop (`*d += n * *a`).
@test
fn an_exclusive_referent_sums_without_a_loop() {
    let (b, a) = optimized_loops(
        M"(lir ptr 8
sym @acc fn global noinline
sym @run fn global
sym @d data global
sym @x data global
fn @acc
  sig (ptr, ptr, i32) -> void
  ref p0 4 noalias
  ref p1 4 readonly
b0(v0: ptr, v1: ptr, v2: i32):
  v3 = iconst.i32 0
  v4 = iconst.i32 1
  v5 = icmp.ne v2, v3
  br v5, b1(v3), b2
b1(v6: i32):
  v7 = load.i32 v0 align 2
  v8 = load.i32 v1 align 2
  v9 = add.i32 v7, v8
  store v9, v0 align 2
  v10 = add.i32 v6, v4
  v11 = icmp.ult v10, v2
  br v11, b1(v10), b2
b2:
  ret
fn @run
  sig (i32) -> i32
b0(v0: i32):
  v1 = symaddr @d
  v2 = symaddr @x
  call @acc(v1, v2, v0) : (ptr, ptr, i32) -> void
  v3 = load.i32 v1 align 2
  ret v3
data @d size 4 align 2 bytes 05000000
data @x size 4 align 2 bytes 07000000
)",
        0,
        false,
        lu::Budgets {
            peel: 0,
            partial: 0,
            version: 0,
            version_checks: u32::MAX,
            unswitch: 0,
            rotate: 0,
            vector: 0,
            interleave: 0,
            fin: 512,
        },
    );
    let t = text_of(&a, "acc");
    assert(count_of(&t, "load.") == 2 && count_of(&t, "store ") == 1 && t.contains("mul.i32"), t.as_str());
    for n in 0..6u64 {
        let args: []u64 = [n];
        same_result(&b, &a, "run", args, 5 + 7 * n);
    }
}

// A block's pointer parameter that every edge passes as one address of the integer it passes beside it
// (`opt::address_params`; a rotated loop's header address, the base beside 0 from before the loop and the
// stepped counter's address on the back edge) is that address of the integer: `@sum`'s loop carries the
// counter and the sum alone, and the block after it takes no pointer. `@apart`'s pointer starts one
// element past the counter's address and stays. The results stay.
@test
fn a_pointer_parameter_that_is_an_address_of_a_counter_goes() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @sum fn global noinline
sym @apart fn global noinline
sym @run fn global
sym @arr data global
fn @sum
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.ne v1, v2
  br v3, b1(v2, v0, v2), b2(v2, v0, v2)
b1(v4: i64, v5: ptr, v6: i64):
  v7 = load.i64 v5 align 3
  v8 = add.i64 v6, v7
  v9 = iconst.i64 1
  v10 = add.i64 v4, v9
  v11 = ptradd v0, v4 * 8+8
  v12 = icmp.ult v10, v1
  br v12, b1(v10, v11, v8), b2(v10, v11, v8)
b2(v13: i64, v14: ptr, v15: i64):
  v16 = load.i64 v14 align 3
  v17 = add.i64 v15, v16
  v18 = add.i64 v17, v13
  ret v18
fn @apart
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = ptradd v0+8
  jmp b1(v2, v3, v2)
b1(v4: i64, v5: ptr, v6: i64):
  v7 = load.i64 v5 align 3
  v8 = add.i64 v6, v7
  v9 = iconst.i64 1
  v10 = add.i64 v4, v9
  v11 = ptradd v0, v4 * 8+8
  v12 = icmp.ult v10, v1
  br v12, b1(v10, v11, v8), b2
b2:
  ret v8
fn @run
  sig (i64) -> i64
b0(v0: i64):
  v1 = symaddr @arr
  v2 = call.i64 @sum(v1, v0) : (ptr, i64) -> i64
  v3 = call.i64 @apart(v1, v0) : (ptr, i64) -> i64
  v4 = iconst.i64 1000
  v5 = mul.i64 v2, v4
  v6 = add.i64 v5, v3
  ret v6
data @arr size 40 align 3 bytes 01000000000000000200000000000000030000000000000004000000000000000500000000000000
)",
    );
    let t = text_of(&a, "sum");
    assert_eq(count_of(&t, ": ptr"), 1);
    assert(t.contains("ptradd v0, v"), t.as_str());
    let u = text_of(&a, "apart");
    assert_eq(count_of(&u, ": ptr"), 2);
    for n in [0u64, 1, 3, 4] {
        let args: []u64 = [n];
        let mut e = leval::Eval::new(&b);
        same_result(&b, &a, "run", args, e.run(b.find_symbol("run"), args).value);
    }
}

// A counted loop whose one effect writes the element after the last one goes, a `memset` or `memcpy` in its
// place (`final_values`' `mem_run`): a fill of 4-byte elements of one repeated byte, its test at its end
// (the store runs once more than the back edge), a copy from a read-only source to an exclusive destination,
// its test in the header (the store in the latch runs as often as the back edge). A fill whose bytes differ
// stays a loop.
@test
fn fill_and_copy_loops_become_calls() {
    let (b, a) = optimized_loops(
        M"(lir ptr 8
sym @fill fn global noinline
sym @mixed fn global noinline
sym @copy fn global noinline
sym @run fn global
sym @runm fn global
sym @runc fn global
sym @buf data global
sym @src data global
fn @fill
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.ne v1, v2
  br v3, b1(v2), b2
b1(v4: i64):
  v5 = ptradd v0, v4 * 4
  v6 = iconst.i32 16843009
  store v6, v5 align 2
  v7 = iconst.i64 1
  v8 = add.i64 v4, v7
  v9 = icmp.ult v8, v1
  br v9, b1(v8), b2
b2:
  ret
fn @mixed
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.ne v1, v2
  br v3, b1(v2), b2
b1(v4: i64):
  v5 = ptradd v0, v4 * 4
  v6 = iconst.i32 258
  store v6, v5 align 2
  v7 = iconst.i64 1
  v8 = add.i64 v4, v7
  v9 = icmp.ult v8, v1
  br v9, b1(v8), b2
b2:
  ret
fn @copy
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
  v7 = ptradd v1, v5 * 2
  v8 = load.i16 v7 align 1
  v9 = ptradd v0, v5 * 2
  store v8, v9 align 1
  v10 = add.i64 v5, v4
  jmp b1(v10)
b3:
  ret
fn @run
  sig (i64) -> i64
b0(v0: i64):
  v1 = symaddr @buf
  call @fill(v1, v0) : (ptr, i64) -> void
  v2 = iconst.i64 1
  v3 = sub.i64 v0, v2
  v4 = ptradd v1, v3 * 4
  v5 = load.i32 v4 align 2
  v6 = ptradd v1, v0 * 4
  v7 = load.i32 v6 align 2
  v8 = zext.i64 v5
  v9 = zext.i64 v7
  v10 = add.i64 v8, v9
  ret v10
fn @runm
  sig (i64) -> i64
b0(v0: i64):
  v1 = symaddr @buf
  call @mixed(v1, v0) : (ptr, i64) -> void
  v2 = ptradd v1, v0 * 4
  v3 = load.i64 v1 align 3
  v4 = load.i32 v2 align 2
  v5 = zext.i64 v4
  v6 = add.i64 v3, v5
  ret v6
fn @runc
  sig (i64) -> i64
b0(v0: i64):
  v1 = symaddr @buf
  v2 = symaddr @src
  call @copy(v1, v2, v0) : (ptr, ptr, i64) -> void
  v3 = load.i64 v1 align 3
  v4 = ptradd v1, v0 * 2
  v5 = load.i16 v4 align 1
  v6 = zext.i64 v5
  v7 = add.i64 v3, v6
  ret v7
data @buf size 64 align 3 bytes aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
data @src size 64 align 3 bytes 000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f
)",
        0,
        false,
        lu::Budgets {
            peel: 0,
            partial: 0,
            version: 0,
            version_checks: u32::MAX,
            unswitch: 0,
            rotate: 0,
            vector: 0,
            interleave: 0,
            fin: 512,
        },
    );
    let f = text_of(&a, "fill");
    assert(f.contains("memset") && !f.contains("store"), f.as_str());
    let m = text_of(&a, "mixed");
    assert(!m.contains("memset") && m.contains("store"), m.as_str());
    let c = text_of(&a, "copy");
    assert(c.contains("memcpy") && !c.contains("store"), c.as_str());
    for n in 1..16u64 {
        let args: []u64 = [n];
        same_result(&b, &a, "run", args, 0x01010101u64 + 0xAAAAAAAAu64);
    }
    let zero: []u64 = [0];
    same_result(&b, &a, "runm", zero, 0xAAAAAAAAAAAAAAAAu64 + 0xAAAAAAAAu64);
    let three: []u64 = [3];
    same_result(&b, &a, "runm", three, 0x0000010200000102u64 + 0xAAAAAAAAu64);
    same_result(&b, &a, "runc", zero, 0xAAAAAAAAAAAAAAAAu64 + 0xAAAAu64);
    let five: []u64 = [5];
    same_result(&b, &a, "runc", five, 0x0706050403020100u64 + 0xAAAAu64);
    let two: []u64 = [2];
    same_result(&b, &a, "runc", two, 0xAAAAAAAA03020100u64 + 0xAAAAu64);
}

// A call in a loop's body (not its header) of a function that writes no memory and comes back moves before
// the loop, though the body may not run (`hoist_call`); one of a function that may panic stays.
@test
fn calls_that_come_back_leave_loop_bodies() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @sq fn global noinline
sym @chk fn global noinline
sym @sum fn global
sym @sumc fn global
fn @sq
  sig (i32) -> i32
b0(v0: i32):
  v1 = mul.i32 v0, v0
  ret v1
fn @chk
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 100
  v2 = icmp.ult v0, v1
  br v2, b1, b2
b1:
  ret v0
b2: cold
  panic "too large"
fn @sum
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = iconst.i32 1
  jmp b1(v2, v2)
b1(v4: i32, v5: i32):
  v6 = icmp.ult v4, v0
  br v6, b2, b3
b2:
  v7 = call.i32 @sq(v1) : (i32) -> i32
  v8 = add.i32 v5, v7
  v9 = add.i32 v4, v3
  jmp b1(v9, v8)
b3:
  ret v5
fn @sumc
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = iconst.i32 1
  jmp b1(v2, v2)
b1(v4: i32, v5: i32):
  v6 = icmp.ult v4, v0
  br v6, b2, b3
b2:
  v7 = call.i32 @chk(v1) : (i32) -> i32
  v8 = add.i32 v5, v7
  v9 = add.i32 v4, v3
  jmp b1(v9, v8)
b3:
  ret v5
)",
    );
    // The call before the loop's header: the first block holds it.
    let s = text_of(&a, "sum");
    let first = s.find("b1");
    assert(s.find("call.i32 @sq") < first, s.as_str());
    let c = text_of(&a, "sumc");
    let cfirst = c.find("b1");
    assert(c.find("call.i32 @chk") > cfirst && c.find("call.i32 @chk") != usize::MAX, c.as_str());
    for (n, k) in [(0u64, 3u64), (4, 3), (7, 9)] {
        let args: []u64 = [n, k];
        same_result(&b, &a, "sum", args, n * k * k);
        same_result(&b, &a, "sumc", args, n * k);
    }
}

// A loop's test `i + 1 <u n` of a counter from 0 by 1 becomes `i <u n - min(n, 1)` (`offset_test`), the
// difference before the loop; the step that only the back edge reads leaves the header (`sink_heads`).
// Not from a start that is no constant: the sum might wrap there.
@test
fn tests_of_a_counter_plus_a_constant_become_counted() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @pairs fn global
sym @from fn global
fn @pairs
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  jmp b1(v1, v1)
b1(v3: i64, v4: i64):
  v5 = add.i64 v3, v2
  v6 = icmp.ult v5, v0
  br v6, b2, b3
b2:
  v7 = add.i64 v4, v3
  jmp b1(v5, v7)
b3:
  ret v4
fn @from
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jmp b1(v1, v2)
b1(v4: i64, v5: i64):
  v6 = add.i64 v4, v3
  v7 = icmp.ult v6, v0
  br v7, b2, b3
b2:
  v8 = add.i64 v5, v4
  jmp b1(v6, v8)
b3:
  ret v5
)",
    );
    let p = text_of(&a, "pairs");
    assert(p.contains("select.i64") && count_of(&p, "icmp.ult v") == 1, p.as_str());
    let f = text_of(&a, "from");
    assert(!f.contains("select"), f.as_str());
    for n in [0u64, 1, 2, 3, 10] {
        let x: [u64; 1] = [n];
        let want = if n < 2 {
            0u64
        } else {
            (n - 1) * (n - 2) / 2
        };
        same_result(&b, &a, "pairs", x[0..1], want);
    }
    let w: [u64; 2] = [5, 0xFFFFFFFFFFFFFFFF];
    same_result(&b, &a, "from", w[0..2], 5);
}

// A loop that leaves where `i + 3 <u n` holds runs while it fails: its counter steps past the wrap of
// `i + 3`, where `i <u n - min(n, 3)` would answer otherwise, so the test stays (`offset_test`).
@test
fn a_test_that_leaves_where_it_holds_stays() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @inv fn global
fn @inv
  sig (i16) -> i64
b0(v0: i16):
  v1 = iconst.i16 -5536
  v2 = iconst.i16 3
  v3 = iconst.i16 1
  v4 = iconst.i64 0
  jmp b1(v1, v4)
b1(v5: i16, v6: i64):
  v7 = add.i16 v5, v2
  v8 = icmp.ult v7, v0
  br v8, b3, b2
b2:
  v9 = zext.i64 v5
  v10 = add.i64 v6, v9
  v11 = add.i16 v5, v3
  jmp b1(v11, v10)
b3:
  ret v6
)",
    );
    let p = text_of(&a, "inv");
    assert(!p.contains("select"), p.as_str());
    // The sum of 60000 to 65532: at 65533 `v7` wraps to 0, below 7.
    let x: [u64; 1] = [7];
    same_result(&b, &a, "inv", x[0..1], 347284278);
}

// A test `i + 3 <u n` of a counter from 0 by 2 becomes `i <u n - min(n, 3)` (`offset_test`) where a branch
// before the loop bounds `n` by `max - 1`: each sum stays below `n + 2`. Not without that bound, nor with it
// for a step by 4, whose sums may wrap past `max - 3`.
@test
fn tests_of_a_counter_by_a_wider_step_become_counted_under_a_bound() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @step2 fn global
sym @open2 fn global
sym @step4 fn global
fn @step2
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 3
  v3 = iconst.i64 2
  v4 = iconst.i64 -2
  v5 = icmp.ule v0, v4
  br v5, b1, b5
b1:
  jmp b2(v1, v1)
b2(v6: i64, v7: i64):
  v8 = add.i64 v6, v2
  v9 = icmp.ult v8, v0
  br v9, b3, b4
b3:
  v10 = add.i64 v7, v6
  v11 = add.i64 v6, v3
  jmp b2(v11, v10)
b4:
  ret v7
b5:
  ret v1
fn @open2
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 3
  v3 = iconst.i64 2
  jmp b1(v1, v1)
b1(v4: i64, v5: i64):
  v6 = add.i64 v4, v2
  v7 = icmp.ult v6, v0
  br v7, b2, b3
b2:
  v8 = add.i64 v5, v4
  v9 = add.i64 v4, v3
  jmp b1(v9, v8)
b3:
  ret v5
fn @step4
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 3
  v3 = iconst.i64 4
  v4 = iconst.i64 -2
  v5 = icmp.ule v0, v4
  br v5, b1, b5
b1:
  jmp b2(v1, v1)
b2(v6: i64, v7: i64):
  v8 = add.i64 v6, v2
  v9 = icmp.ult v8, v0
  br v9, b3, b4
b3:
  v10 = add.i64 v7, v6
  v11 = add.i64 v6, v3
  jmp b2(v11, v10)
b4:
  ret v7
b5:
  ret v1
)",
    );
    let s2 = text_of(&a, "step2");
    assert(s2.contains("select.i64"), s2.as_str());
    let o2 = text_of(&a, "open2");
    assert(!o2.contains("select"), o2.as_str());
    let s4 = text_of(&a, "step4");
    assert(!s4.contains("select"), s4.as_str());
    for n in [0u64, 1, 2, 3, 4, 5, 6, 9, 10, 11] {
        let x: [u64; 1] = [n];
        let mut w2: u64 = 0;
        let mut i: u64 = 0;
        while i + 3 < n {
            w2 += i;
            i += 2;
        }
        let mut w4: u64 = 0;
        i = 0;
        while i + 3 < n {
            w4 += i;
            i += 4;
        }
        same_result(&b, &a, "step2", x[0..1], w2);
        same_result(&b, &a, "open2", x[0..1], w2);
        same_result(&b, &a, "step4", x[0..1], w4);
    }
}

// In a loop, a call in an inlined call's copy whose argument is at an offset from the base its scope's root
// is at (`v0+24`, root `v0+16`) writes the scope's class, as the copy's folded read of those bytes is of it:
// the read stays in the loop (`Opt::block_writes` takes the argument's class as `Opt::acc` does).
@test
fn a_call_on_an_inlined_calls_folded_bytes_keeps_their_read_in_the_loop() {
    let (b, a) = optimized(
        M"(lir ptr 8
file f0 "t.spc"
sym @bump fn global noinline
sym @g fn global noinline
sym @top fn global
fn @bump
  sig (ptr) -> void
b0(v0: ptr):
  v1 = load.i64 v0 align 3
  v2 = iconst.i64 1
  v3 = add.i64 v1, v2
  store v3, v0 align 3
  ret
fn @g
  file f0
  sig (ptr, i64) -> i64
  ref p0 40 noalias
  scope @20:3 g0 v4
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = ptradd v0+16 inbounds nonnull !20:9
  jmp b1(v2, v2)
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v1
  br v7, b2, b3
b2:
  v8 = load.i64 v0+24 align 3 tbaa 4 !10:5@20:3
  v9 = add.i64 v6, v8 !10:5@20:3
  v10 = ptradd v0+24 inbounds nonnull !11:5@20:3
  call @bump(v10) : (ptr) -> void !11:5@20:3
  v11 = add.i64 v5, v3
  jmp b1(v11, v9)
b3:
  ret v6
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
    // n = 3: 5 + 6 + 7.
    let x: []u64 = [3];
    same_result(&b, &a, "top", x, 18);
}
// An outer read of `v0+24` outside an inlined scope (`scope @20:3 g0 v4`, `v4 = v0+16`) aliases a scoped store
// to `v4+8`: `fields_apart` must check `under_bits` rather than `class_bit`, so LICM keeps the read in the loop.
@test
fn an_outer_read_sees_stores_inside_an_inlined_scope() {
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
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = ptradd v0+16 inbounds nonnull !20:9
  jmp b1(v2, v2)
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v1
  br v7, b2, b3
b2:
  v8 = load.i64 v0+24 align 3 tbaa 4
  v9 = add.i64 v6, v8
  v10 = add.i64 v8, v3 !10:5@20:3
  store v10, v4+8 align 3 tbaa 4 !11:5@20:3
  v11 = add.i64 v5, v3
  jmp b1(v11, v9)
b3:
  ret v6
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
    // n = 3: 5 + 6 + 7.
    let x: []u64 = [3];
    same_result(&b, &a, "top", x, 18);
}

// Loop promotion (`place_apart`) must normalize both classes to their common scope: a scoped store to `v4+8`
// (`v4 = v0+16`, inside `scope @20:3`) is not disjoint from an outer load of `v0+24` outside that scope.
@test
fn loop_promotion_does_not_split_scoped_store_from_outer_load() {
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
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = ptradd v0+16 inbounds nonnull !20:9
  jmp b1(v2)
b1(v5: i64):
  v6 = load.i64 v0+24 align 3 tbaa 4
  v7 = icmp.ugt v6, v1
  br v7, b2, b3
b2:
  v8 = load.i64 v4+8 align 3 tbaa 4 !10:5@20:3
  v9 = sub.i64 v8, v3 !10:5@20:3
  store v9, v4+8 align 3 tbaa 4 !11:5@20:3
  v10 = add.i64 v5, v3
  jmp b1(v10)
b3:
  ret v5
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
    // Decrements from 5 down to 2: 3 iterations.
    let x: []u64 = [2];
    same_result(&b, &a, "top", x, 3);
}

// A loop counter that feeds only its step by 1 and the exit test counts the iterations left down to 0
// (`lu::down_counts`): from `n` when it starts at 0 (`calls`), from `n - a` in a new block on the entry
// edge (`span`, signed). The guard before the loop keeps the first value below the bound. A counter the
// body reads (`sums`), and an unsigned test under a signed guard (`mixed`), keep their tests.
const DOWN_COUNTS: str = M"(lir ptr 8
sym @calls fn global
sym @span fn global
sym @sums fn global
sym @mixed fn global
fn @calls
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 1
  v3 = iconst.i32 3
  v4 = icmp.ne v0, v1
  br v4, b1(v2, v1), b3
b1(v5: i32, v6: i32):
  v7 = mul.i32 v5, v3
  v8 = add.i32 v7, v2
  v9 = add.i32 v6, v2
  v10 = icmp.ult v9, v0
  br v10, b1(v8, v9), b2(v8)
b2(v11: i32):
  ret v11
b3:
  ret v1
fn @span
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 1
  v3 = iconst.i32 5
  v4 = icmp.slt v0, v1
  br v4, b1(v2, v0), b3
b1(v5: i32, v6: i32):
  v7 = mul.i32 v5, v3
  v8 = add.i32 v6, v2
  v9 = icmp.slt v8, v1
  br v9, b1(v7, v8), b2(v7)
b2(v10: i32):
  ret v10
b3:
  ret v2
fn @sums
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 1
  v3 = icmp.ne v0, v1
  br v3, b1(v1, v1), b3
b1(v4: i32, v5: i32):
  v6 = xor.i32 v4, v5
  v7 = add.i32 v5, v2
  v8 = icmp.ult v7, v0
  br v8, b1(v6, v7), b2(v6)
b2(v9: i32):
  ret v9
b3:
  ret v1
fn @mixed
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 1
  v3 = iconst.i32 5
  v4 = icmp.slt v0, v1
  br v4, b1(v2, v0), b3
b1(v5: i32, v6: i32):
  v7 = mul.i32 v5, v3
  v8 = add.i32 v6, v2
  v9 = icmp.ult v8, v1
  br v9, b1(v7, v8), b2(v7)
b2(v10: i32):
  ret v10
b3:
  ret v2
)";

// The value of `f(x) = x * k (+ 1 when `inc`)` applied `n` times to `x0`, as i32.
const fn iterated(x0: u64, k: u64, inc: bool, n: u64) u64 {
    let mut x = x0;
    for _ in 0..n {
        x = x * k + inc as u64 & 0xFFFFFFFF;
    }
    return x;
}

@test
fn a_counter_that_only_meets_its_bound_counts_down() {
    let (b, a) = optimized(DOWN_COUNTS);
    let calls = text_of(&a, "calls");
    assert(count_of(&calls, "icmp.ult") == 0 && count_of(&calls, "sub.i32") == 1, calls.as_str());
    let span = text_of(&a, "span");
    assert(count_of(&span, "icmp.slt") == 1 && count_of(&span, "sub.i32") == 2, span.as_str());
    let sums = text_of(&a, "sums");
    assert(count_of(&sums, "icmp.ult") == 1, sums.as_str());
    let mixed = text_of(&a, "mixed");
    assert(count_of(&mixed, "icmp.ult") == 1, mixed.as_str());
    for n in [0u64, 1, 2, 7, 100] {
        let args: []u64 = [n];
        let want = if n == 0 {
            0
        } else {
            iterated(1, 3, true, n)
        };
        same_result(&b, &a, "calls", args, want);
    }
    // (a, n) as i32 bits: n - a iterations where a <s n, else none.
    let pairs: [u64; 10] = [0xFFFFFFFD, 4, 5, 5, 6, 5, 0xFFFFFFF6, 0xFFFFFFFE, 0x80000000, 0x80000003];
    let runs: [u64; 5] = [7, 0, 0, 8, 3];
    for k in 0..5 {
        let args = pairs[2 * k..2 * k + 2];
        same_result(&b, &a, "span", args, iterated(1, 5, false, runs[k]));
    }
}

// A side-effect-free counted loop with non-volatile loads and an early break to the same exit
// (`Map::clear` after no-op `drop` inlining) is eliminated completely.
@test
fn dead_finite_loop_with_early_break_and_loads_is_eliminated() {
    let lir = M"(lir ptr 8
sym @f fn global noinline
sym @drive fn global
fn @f
  sig (ptr, i64, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64):
  v3 = iconst.i64 0
  jmp b1(v3, v2)
b1(v4: i64, v5: i64):
  v6 = icmp.ult v4, v1
  br v6, b2, b5
b2:
  v7 = ptradd v0, v4 * 1
  v8 = load.i8 v7 align 0
  v9 = iconst.i8 0
  v10 = icmp.ne v8, v9
  br v10, b3, b4(v5)
b3:
  v11 = iconst.i64 1
  v12 = sub.i64 v5, v11
  v13 = icmp.eq v12, v3
  br v13, b5, b4(v12)
b4(v14: i64):
  v15 = iconst.i64 1
  v16 = add.i64 v4, v15
  jmp b1(v16, v14)
b5:
  v17 = iconst.i64 42
  ret v17
fn @drive
  sig (i64) -> i64
  slot s0 size 8 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 72058693549555968
  store v2, v1 align 3
  v3 = iconst.i64 8
  v4 = call.i64 @f(v1, v3, v0) : (ptr, i64, i64) -> i64
  ret v4
)";
    let (before, after) = optimized_loops(
        lir,
        0,
        false,
        lu::Budgets {
            peel: 0,
            partial: 0,
            version: 0,
            version_checks: u32::MAX,
            unswitch: 0,
            rotate: 0,
            vector: 0,
            interleave: 0,
            fin: 64,
        },
    );
    let tf = text_of(&after, "f");
    assert_eq(count_of(&tf, "load.i8"), 0);
    let a1: []u64 = [2];
    same_result(&before, &after, "drive", a1, 42);
    let a2: []u64 = [9];
    same_result(&before, &after, "drive", a2, 42);
}

// Post-unroll full cleanup runs `Promoter` after loop peeling once variable slot indices fold to
// constant offsets, and runs jump threading on newly exposed constant block-parameter branches.
@test
fn post_unroll_promotes_scalarizable_slot_and_threads_branch() {
    let lir = M"(lir ptr 8
sym @f fn global noinline
sym @thread_peel fn global noinline
fn @f
  sig (i64, i64) -> i64
  slot s0 size 32 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 0
  jmp b1(v3)
b1(v4: i64):
  v5 = iconst.i64 4
  v6 = icmp.ult v4, v5
  br v6, b2, b3
b2:
  v7 = add.i64 v0, v4
  v8 = ptradd v2, v4 * 8
  store v7, v8 align 3
  v9 = iconst.i64 1
  v10 = add.i64 v4, v9
  jmp b1(v10)
b3:
  v11 = load.i64 v2 align 3
  v12 = load.i64 v2+24 align 3
  v13 = add.i64 v11, v12
  v14 = add.i64 v13, v1
  ret v14
fn @thread_peel
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  jmp b1(v1, v1)
b1(v2: i64, v3: i64):
  v4 = iconst.i64 2
  v5 = icmp.ult v2, v4
  br v5, b2, b5(v3)
b2:
  v6 = icmp.eq v0, v2
  br v6, b3, b4
b3:
  v7 = iconst.i64 1
  jmp b5(v7)
b4:
  v8 = iconst.i64 1
  v9 = add.i64 v2, v8
  jmp b1(v9, v3)
b5(v10: i64):
  v11 = iconst.i64 0
  v12 = icmp.ne v10, v11
  br v12, b6, b7
b6:
  v13 = iconst.i64 100
  ret v13
b7:
  v14 = iconst.i64 200
  ret v14
)";
    let (before, after) = optimized_loops(
        lir,
        0,
        false,
        lu::Budgets {
            peel: 64,
            partial: 0,
            version: 0,
            version_checks: u32::MAX,
            unswitch: 0,
            rotate: 0,
            vector: 0,
            interleave: 0,
            fin: 0,
        },
    );
    let tf = text_of(&after, "f");
    assert_eq(count_of(&tf, "slotaddr"), 0);
    assert_eq(count_of(&tf, "store"), 0);
    assert_eq(count_of(&tf, "load"), 0);
    let a1: []u64 = [10, 5];
    same_result(&before, &after, "f", a1, 28);
    let tt = text_of(&after, "thread_peel");
    assert_eq(count_of(&tt, "icmp.ne"), 0);
    let t0: []u64 = [0];
    let t1: []u64 = [1];
    let t2: []u64 = [5];
    same_result(&before, &after, "thread_peel", t0, 100);
    same_result(&before, &after, "thread_peel", t1, 100);
    same_result(&before, &after, "thread_peel", t2, 200);
}

// `dead_loop` eliminates finite side-effect-free loops whose exit arguments are unused outside the
// loop, as well as pointer-IV (`inbounds ptradd`) and shrinking-IV (`lshr` by `>= 1`) finite loops.
@test
fn dead_finite_loop_eliminates_dead_exit_param_ptr_iv_and_shr_iv() {
    let lir = M"(lir ptr 8
sym @dead_out fn global noinline
sym @dead_ptr fn global noinline
sym @dead_shr fn global noinline
sym @drive_ptr fn global
fn @dead_out
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.eq v1, v2
  br v3, b4(v0), b1
b1:
  jmp b2(v2, v2)
b2(v4: i64, v5: i64):
  v6 = icmp.ult v4, v0
  br v6, b3, b4(v5)
b3:
  v7 = add.i64 v5, v4
  v8 = iconst.i64 1
  v9 = add.i64 v4, v8
  jmp b2(v9, v7)
b4(v10: i64):
  ret v1
fn @dead_ptr
  sig (ptr, ptr) -> i64
b0(v0: ptr, v1: ptr):
  jmp b1(v0)
b1(v2: ptr):
  v3 = icmp.ult v2, v1
  br v3, b2, b3
b2:
  v4 = load.i64 v2 align 3
  v5 = iconst.i64 1
  v6 = ptradd v2, v5 * 8 inbounds
  jmp b1(v6)
b3:
  v7 = iconst.i64 77
  ret v7
fn @dead_shr
  sig (i64) -> i64
b0(v0: i64):
  jmp b1(v0)
b1(v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.ne v1, v2
  br v3, b2, b3
b2:
  v4 = iconst.i64 4
  v5 = lshr.i64 v1, v4
  jmp b1(v5)
b3:
  v6 = iconst.i64 55
  ret v6
fn @drive_ptr
  sig (i64) -> i64
  slot s0 size 32 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = ptradd v1+32 inbounds
  v3 = call.i64 @dead_ptr(v1, v2) : (ptr, ptr) -> i64
  ret v3
)";
    let (before, after) = optimized_loops(
        lir,
        0,
        false,
        lu::Budgets {
            peel: 0,
            partial: 0,
            version: 0,
            version_checks: u32::MAX,
            unswitch: 0,
            rotate: 0,
            vector: 0,
            interleave: 0,
            fin: 64,
        },
    );
    let to = text_of(&after, "dead_out");
    assert_eq(count_of(&to, "icmp.ult"), 0);
    let ao: []u64 = [10, 42];
    same_result(&before, &after, "dead_out", ao, 42);
    let tp = text_of(&after, "dead_ptr");
    assert_eq(count_of(&tp, "load.i64"), 0);
    let ap: []u64 = [0];
    same_result(&before, &after, "drive_ptr", ap, 77);
    let ts = text_of(&after, "dead_shr");
    assert_eq(count_of(&ts, "lshr.i64"), 0);
    let ash: []u64 = [0x12345];
    same_result(&before, &after, "dead_shr", ash, 55);
}

// `LoopOpt::close` must only land the values read under each exit target: passing a loop-body value
// (used only by a body-exited panic block) on the loop header's normal exit edge breaks SSA dominance
// and crashes x86-64 codegen when the versioned/rotated preheader emits that edge before the loop body.
@test
fn loop_close_per_target_exit_values() {
    let lir = M"(lir ptr 8
sym @__sc_bc_delta tls global
sym @step fn global ext
sym @sink fn global ext
sym @loop_two_exits fn global
fn @loop_two_exits
  sig (ptr, i64, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3, v3)
b1(v5: i64, v6: i64):
  v7 = symaddr @__sc_bc_delta
  v8 = load.i64 v7 align 3 tbaa 14
  v9 = icmp.ult v5, v1
  br v9, b2, b4
b2:
  v10 = call.i64 @step(v5) : (i64) -> i64
  v11 = icmp.ult v5, v2
  br v11, b3, b5
b3:
  v12 = ptradd v0, v5 * 8 inbounds
  v13 = load.i64 v12 align 3 tbaa 4
  v14 = add.i64 v6, v13
  v15 = add.i64 v5, v4
  jmp b1(v15, v14)
b4:
  v16 = add.i64 v6, v8
  ret v16
b5: unlikely
  call @sink(v10) : (i64) -> void
  panic "index out of bounds"
)";
    let bu = lu::Budgets {
        peel: 0,
        partial: 0,
        version: 256,
        version_checks: u32::MAX,
        unswitch: 0,
        rotate: 64,
        vector: 0,
        interleave: 0,
        fin: 0,
    };
    let (before, after) = optimized_loops(lir, 0, false, bu);
    let s = after.find_symbol("loop_two_exits");
    assert(
        after.bodies[after.syms[s as usize].def as usize].blocks.len() > before.bodies[before.syms[before.find_symbol(
            "loop_two_exits",
        ) as usize].def as usize].blocks.len(),
        "loop must actually be versioned so close runs on both exit targets",
    );
    let mut fs = Vector::<u32>::new();
    fs.push(s);
    let ds = Vector::<u32>::new();
    let targets: [(str, str); 3] = [("windows", "x86_64"), ("linux", "x86_64"), ("linux", "aarch64")];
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

// A loop-invariant safe load in a block that dominates every latch of its loop hoists to the preheader,
// whereas safe loads inside a conditional non-latch-dominating arm (e.g. a hash-match check inside a
// probe loop) stay in their conditional block instead of being speculatively hoisted and spilled.
@test
fn conditional_loop_load_does_not_speculatively_hoist() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @probe fn global noinline
sym @drive fn global
fn @probe
  sig (ptr, i64, i64) -> i64
  ref p0 48 noalias
b0(v0: ptr, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = icmp.ne v1, v3
  br v5, b1(v3), b5
b1(v6: i64):
  v7 = load.i64 v0+0 align 3
  v8 = icmp.eq v6, v7
  br v8, b2, b3
b2:
  v9 = load.i64 v0+8 align 3
  v10 = load.i64 v0+16 align 3
  v11 = load.i64 v0+24 align 3
  v12 = add.i64 v9, v10
  v13 = add.i64 v12, v11
  v14 = icmp.eq v13, v2
  br v14, b4(v13), b3
b3:
  v15 = add.i64 v6, v4
  v16 = icmp.ult v15, v1
  br v16, b1(v15), b5
b4(v17: i64):
  ret v17
b5:
  ret v3
fn @drive
  sig (i64, i64) -> i64
  slot s0 size 48 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 3
  v4 = iconst.i64 10
  v5 = iconst.i64 20
  v6 = iconst.i64 30
  store v3, v2+0 align 3
  store v4, v2+8 align 3
  store v5, v2+16 align 3
  store v6, v2+24 align 3
  v7 = call.i64 @probe(v2, v0, v1) : (ptr, i64, i64) -> i64
  ret v7
)",
    );
    let t = text_of(&a, "probe");
    // Locate the preheader block (the block ending in an unconditional `jmp b<hdr>(...)` into the
    // parameterized loop header): the must-execute `+0` load hoists into it (or `b0`), whereas the
    // conditional `+8`/`+16`/`+24` loads stay out of `b0` and the preheader.
    let mut pre_blk = "";
    let mut cur_blk = "";
    for line in t.as_str().split("\n") {
        if line.starts_with("b") && line.contains(":") {
            cur_blk = line;
        } else if line.contains("jmp b") && line.contains("(") {
            pre_blk = cur_blk;
        }
    }
    let mut hdr_hoisted = false;
    let mut cond_hoisted = false;
    let mut cond_stayed = false;
    cur_blk = "";
    for line in t.as_str().split("\n") {
        if line.starts_with("b") && line.contains(":") {
            cur_blk = line;
        } else if line.contains("load.i64") {
            let in_pre = cur_blk == pre_blk || cur_blk.starts_with("b0(");
            if line.contains("+8") || line.contains("+16") || line.contains("+24") {
                if in_pre {
                    cond_hoisted = true;
                } else {
                    cond_stayed = true;
                }
            } else if in_pre {
                hdr_hoisted = true;
            }
        }
    }
    assert(pre_blk.len() != 0 && hdr_hoisted, t.as_str());
    assert(!cond_hoisted && cond_stayed, t.as_str());
    let x1: [u64; 2] = [5, 60];
    same_result(&b, &a, "drive", x1[0..2], 60);
    let x2: [u64; 2] = [5, 99];
    same_result(&b, &a, "drive", x2[0..2], 0);
    let x3: [u64; 2] = [2, 60];
    same_result(&b, &a, "drive", x3[0..2], 0);
}

// `hoist_common` hoists identical integer divisions when guaranteed to run before any effect in both
// arms or when `safe_div_at` proves no trap (`d > 0`), and keeps trapping divisions in place past stores
// or when `sdiv` can still overflow (`INT_MIN / -1`).
@test
fn hoist_common_division_and_trap_safety() {
    let lir = M"(lir ptr 8
sym @div_both_arms fn global noinline
sym @div_after_store_blocked fn global noinline
sym @sdiv_safe_after_store fn global noinline
sym @sdiv_neg1_unsafe_blocked fn global noinline
sym @drv_store_blocked fn global
sym @drv_sdiv_safe fn global
sym @drv_sdiv_neg1 fn global
fn @div_both_arms
  sig (i8, i64, i64) -> i64
b0(v0: i8, v1: i64, v2: i64):
  br v0, b1, b2
b1:
  v3 = udiv.i64 v1, v2
  v4 = iconst.i64 1
  v5 = add.i64 v3, v4
  ret v5
b2:
  v6 = udiv.i64 v1, v2
  v7 = iconst.i64 3
  v8 = mul.i64 v6, v7
  ret v8
fn @div_after_store_blocked
  sig (i8, ptr, i64, i64) -> i64
b0(v0: i8, v1: ptr, v2: i64, v3: i64):
  br v0, b1, b2
b1:
  v4 = iconst.i64 7
  store v4, v1 align 3
  v5 = udiv.i64 v2, v3
  v6 = iconst.i64 1
  v7 = add.i64 v5, v6
  ret v7
b2:
  v8 = udiv.i64 v2, v3
  v9 = iconst.i64 3
  v10 = mul.i64 v8, v9
  ret v10
fn @sdiv_safe_after_store
  sig (i8, ptr, i64, i64) -> i64
b0(v0: i8, v1: ptr, v2: i64, v3: i64):
  v4 = iconst.i64 0
  v5 = icmp.sle v3, v4
  br v5, b1, b2
b1:
  ret v4
b2:
  br v0, b3, b4
b3:
  v6 = iconst.i64 1
  store v6, v1 align 3
  v7 = sdiv.i64 v2, v3
  v8 = add.i64 v7, v6
  ret v8
b4:
  v9 = iconst.i64 2
  store v9, v1 align 3
  v10 = sdiv.i64 v2, v3
  v11 = iconst.i64 3
  v12 = mul.i64 v10, v11
  ret v12
fn @sdiv_neg1_unsafe_blocked
  sig (i8, ptr, i64, i64) -> i64
b0(v0: i8, v1: ptr, v2: i64, v3: i64):
  v4 = iconst.i64 0
  v5 = icmp.eq v3, v4
  br v5, b1, b2
b1:
  ret v4
b2:
  br v0, b3, b4
b3:
  v6 = iconst.i64 1
  store v6, v1 align 3
  v7 = sdiv.i64 v2, v3
  v8 = add.i64 v7, v6
  ret v8
b4:
  v9 = sdiv.i64 v2, v3
  v10 = iconst.i64 3
  v11 = mul.i64 v9, v10
  ret v11
fn @drv_store_blocked
  sig (i8, i64, i64) -> i64
  slot s0 size 8 align 3
b0(v0: i8, v1: i64, v2: i64):
  v3 = slotaddr s0
  v4 = call.i64 @div_after_store_blocked(v0, v3, v1, v2) : (i8, ptr, i64, i64) -> i64
  ret v4
fn @drv_sdiv_safe
  sig (i8, i64, i64) -> i64
  slot s0 size 8 align 3
b0(v0: i8, v1: i64, v2: i64):
  v3 = slotaddr s0
  v4 = call.i64 @sdiv_safe_after_store(v0, v3, v1, v2) : (i8, ptr, i64, i64) -> i64
  ret v4
fn @drv_sdiv_neg1
  sig (i8, i64, i64) -> i64
  slot s0 size 8 align 3
b0(v0: i8, v1: i64, v2: i64):
  v3 = slotaddr s0
  v4 = call.i64 @sdiv_neg1_unsafe_blocked(v0, v3, v1, v2) : (i8, ptr, i64, i64) -> i64
  ret v4
)";
    let (before, after) = optimized(lir);
    verified(&after);
    let t_both = text_of(&after, "div_both_arms");
    assert(count_of(&t_both, "udiv.i64") == 1, t_both.as_str());
    let t_blk = text_of(&after, "div_after_store_blocked");
    assert(count_of(&t_blk, "udiv.i64") == 2, t_blk.as_str());
    let t_safe = text_of(&after, "sdiv_safe_after_store");
    assert(count_of(&t_safe, "sdiv.i64") == 1, t_safe.as_str());
    let t_neg1 = text_of(&after, "sdiv_neg1_unsafe_blocked");
    assert(count_of(&t_neg1, "sdiv.i64") == 2, t_neg1.as_str());
    let a1: []u64 = [1, 42, 6];
    let a0: []u64 = [0, 42, 6];
    let az: []u64 = [1, 42, 0];
    same_result(&before, &after, "div_both_arms", a1, 8);
    same_result(&before, &after, "div_both_arms", a0, 21);
    same_panic(&before, &after, "div_both_arms", az);
    same_result(&before, &after, "drv_store_blocked", a1, 8);
    same_result(&before, &after, "drv_store_blocked", a0, 21);
    same_panic(&before, &after, "drv_store_blocked", az);
    let s_pos: []u64 = [1, 0x8000000000000000, 2];
    let s_neg: []u64 = [1, 0x8000000000000000, 0xffffffffffffffff];
    same_result(&before, &after, "drv_sdiv_safe", s_pos, 0xc000000000000001);
    same_result(&before, &after, "drv_sdiv_safe", s_neg, 0);
    same_result(&before, &after, "drv_sdiv_neg1", a1, 8);
    same_panic(&before, &after, "drv_sdiv_neg1", s_neg);
}

// Loop hoisting (`Opt::hoist`) lifts invariant divisions when proved safe at the preheader (`ub_end`)
// or guaranteed to run first in the loop header, and keeps divisions whose guard is inside the loop.
@test
fn hoist_division_out_of_loops_with_watermark_safety() {
    let lir = M"(lir ptr 8
sym @licm_udiv_before fn global noinline
sym @licm_udiv_inside fn global noinline
sym @licm_sdiv_pos_before fn global noinline
sym @licm_udiv_header_first fn global noinline
fn @licm_udiv_before
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = icmp.eq v2, v3
  br v4, b1, b2
b1:
  ret v3
b2:
  jmp b3(v3, v3)
b3(v5: i64, v6: i64):
  v7 = icmp.ult v5, v0
  br v7, b4, b5
b4:
  v8 = udiv.i64 v1, v2
  v9 = add.i64 v6, v8
  v10 = iconst.i64 1
  v11 = add.i64 v5, v10
  jmp b3(v11, v9)
b5:
  ret v6
fn @licm_udiv_inside
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  jmp b1(v3, v3)
b1(v4: i64, v5: i64):
  v6 = icmp.ult v4, v0
  br v6, b2, b5
b2:
  v7 = icmp.ne v2, v3
  br v7, b3, b4(v5)
b3:
  v8 = udiv.i64 v1, v2
  v9 = add.i64 v5, v8
  jmp b4(v9)
b4(v10: i64):
  v11 = iconst.i64 1
  v12 = add.i64 v4, v11
  jmp b1(v12, v10)
b5:
  ret v5
fn @licm_sdiv_pos_before
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = icmp.sle v2, v3
  br v4, b1, b2
b1:
  ret v3
b2:
  jmp b3(v3, v3)
b3(v5: i64, v6: i64):
  v7 = icmp.ult v5, v0
  br v7, b4, b5
b4:
  v8 = sdiv.i64 v1, v2
  v9 = add.i64 v6, v8
  v10 = iconst.i64 1
  v11 = add.i64 v5, v10
  jmp b3(v11, v9)
b5:
  ret v6
fn @licm_udiv_header_first
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  jmp b1(v3, v3)
b1(v4: i64, v5: i64):
  v6 = udiv.i64 v1, v2
  v7 = add.i64 v5, v6
  v8 = iconst.i64 1
  v9 = add.i64 v4, v8
  v10 = icmp.ult v9, v0
  br v10, b1(v9, v7), b2
b2:
  ret v7
)";
    let (before, after) = optimized(lir);
    verified(&after);
    // Helper: check whether `op` lives inside a back-edge loop block of `name`.
    let in_loop_op = |p: &Package, name: str, op: u8| {
        let bf = body_of(p, name);
        let mut hit = false;
        for k in 0..bf.blocks.len() {
            let bk = bf.blocks[k];
            let mut has = false;
            for i in bk.start..bk.start + bk.len {
                if bf.insts[i as usize].op == op {
                    has = true;
                }
            }
            if !has {
                continue;
            }
            // Check if block `k` can reach itself via a back-edge (target <= k).
            for m in k..bf.blocks.len() {
                let tm = bf.insts[(bf.blocks[m].start + bf.blocks[m].len - 1) as usize];
                if tm.op == O_JMP && bf.edge_target(tm.a) as usize <= k {
                    hit = true;
                } else if tm.op == O_BR && (bf.edge_target(tm.b) as usize <= k || bf.edge_target(tm.c) as usize <= k) {
                    hit = true;
                }
            }
        }
        return hit;
    };
    let t_bef = text_of(&after, "licm_udiv_before");
    assert(!in_loop_op(&after, "licm_udiv_before", O_UDIV), t_bef.as_str());
    let t_ins = text_of(&after, "licm_udiv_inside");
    assert(in_loop_op(&after, "licm_udiv_inside", O_UDIV), t_ins.as_str());
    let t_spos = text_of(&after, "licm_sdiv_pos_before");
    assert(!in_loop_op(&after, "licm_sdiv_pos_before", O_SDIV), t_spos.as_str());
    let t_hdr = text_of(&after, "licm_udiv_header_first");
    assert(!in_loop_op(&after, "licm_udiv_header_first", O_UDIV), t_hdr.as_str());
    let a_zero_n: []u64 = [0, 100, 0];
    let a_run: []u64 = [4, 42, 6];
    let a_ins_zero: []u64 = [4, 42, 0];
    let a_sneg: []u64 = [4, 0x8000000000000000, 0xffffffffffffffff];
    let a_spos: []u64 = [3, 0xffffffffffffff9c, 10];
    same_result(&before, &after, "licm_udiv_before", a_zero_n, 0);
    same_result(&before, &after, "licm_udiv_before", a_run, 28);
    same_result(&before, &after, "licm_udiv_inside", a_ins_zero, 0);
    same_result(&before, &after, "licm_udiv_inside", a_run, 28);
    same_result(&before, &after, "licm_sdiv_pos_before", a_sneg, 0);
    same_result(&before, &after, "licm_sdiv_pos_before", a_spos, 0xffffffffffffffe2);
    same_result(&before, &after, "licm_udiv_header_first", a_run, 28);
    same_panic(&before, &after, "licm_udiv_header_first", a_ins_zero);
}

// `hoist_common` handles `O_SWITCH` (including duplicate case edges to one arm), common `O_LOAD`s,
// dependent `load -> div` chains, disjoint-store loads, and blocks hoisting loads across aliasing stores.
@test
fn hoist_common_switch_loads_and_chains() {
    let lir = M"(lir ptr 8
sym @switch_load_div fn global noinline
sym @load_alias_blocked fn global noinline
sym @load_disjoint_store fn global noinline
sym @drv_switch fn global
sym @drv_alias fn global
sym @drv_disjoint fn global
fn @switch_load_div
  sig (i32, ptr, i64) -> i64
b0(v0: i32, v1: ptr, v2: i64):
  switch v0 [0 -> b1, 1 -> b1, 2 -> b2] else b3
b1:
  v3 = load.i64 v1 align 3
  v4 = udiv.i64 v3, v2
  v5 = iconst.i64 1
  v6 = add.i64 v4, v5
  ret v6
b2:
  v7 = load.i64 v1 align 3
  v8 = udiv.i64 v7, v2
  v9 = iconst.i64 2
  v10 = add.i64 v8, v9
  ret v10
b3:
  v11 = load.i64 v1 align 3
  v12 = udiv.i64 v11, v2
  v13 = iconst.i64 3
  v14 = add.i64 v12, v13
  ret v14
fn @load_alias_blocked
  sig (i8, ptr) -> i64
b0(v0: i8, v1: ptr):
  br v0, b1, b2
b1:
  v2 = iconst.i64 99
  store v2, v1 align 3
  v3 = load.i64 v1 align 3
  v4 = iconst.i64 1
  v5 = add.i64 v3, v4
  ret v5
b2:
  v6 = load.i64 v1 align 3
  v7 = iconst.i64 2
  v8 = add.i64 v6, v7
  ret v8
fn @load_disjoint_store
  sig (i8, ptr) -> i64
  ref p1 16
b0(v0: i8, v1: ptr):
  br v0, b1, b2
b1:
  v2 = iconst.i64 11
  store v2, v1+8 align 3
  v3 = load.i64 v1 align 3
  v4 = iconst.i64 1
  v5 = add.i64 v3, v4
  ret v5
b2:
  v6 = iconst.i64 22
  store v6, v1+8 align 3
  v7 = load.i64 v1 align 3
  v8 = iconst.i64 5
  v9 = mul.i64 v7, v8
  ret v9
fn @drv_switch
  sig (i32, i64, i64) -> i64
  slot s0 size 8 align 3
b0(v0: i32, v1: i64, v2: i64):
  v3 = slotaddr s0
  store v1, v3 align 3
  v4 = call.i64 @switch_load_div(v0, v3, v2) : (i32, ptr, i64) -> i64
  ret v4
fn @drv_alias
  sig (i8, i64) -> i64
  slot s0 size 8 align 3
b0(v0: i8, v1: i64):
  v2 = slotaddr s0
  store v1, v2 align 3
  v3 = call.i64 @load_alias_blocked(v0, v2) : (i8, ptr) -> i64
  ret v3
fn @drv_disjoint
  sig (i8, i64) -> i64
  slot s0 size 16 align 3
b0(v0: i8, v1: i64):
  v2 = slotaddr s0
  store v1, v2 align 3
  v3 = call.i64 @load_disjoint_store(v0, v2) : (i8, ptr) -> i64
  ret v3
)";
    let (before, after) = optimized(lir);
    verified(&after);
    let t_sw = text_of(&after, "switch_load_div");
    assert(count_of(&t_sw, "load.i64") == 1, t_sw.as_str());
    assert(count_of(&t_sw, "udiv.i64") == 1, t_sw.as_str());
    let t_dis = text_of(&after, "load_disjoint_store");
    assert(count_of(&t_dis, "load.i64") == 1, t_dis.as_str());
    let sw0: []u64 = [0, 42, 6];
    let sw1: []u64 = [1, 42, 6];
    let sw2: []u64 = [2, 42, 6];
    let sw9: []u64 = [9, 42, 6];
    let swz: []u64 = [2, 42, 0];
    same_result(&before, &after, "drv_switch", sw0, 8);
    same_result(&before, &after, "drv_switch", sw1, 8);
    same_result(&before, &after, "drv_switch", sw2, 9);
    same_result(&before, &after, "drv_switch", sw9, 10);
    same_panic(&before, &after, "drv_switch", swz);
    let al1: []u64 = [1, 10];
    let al0: []u64 = [0, 10];
    same_result(&before, &after, "drv_alias", al1, 100);
    same_result(&before, &after, "drv_alias", al0, 12);
    same_result(&before, &after, "drv_disjoint", al1, 11);
    same_result(&before, &after, "drv_disjoint", al0, 50);
}

// A loop with a `BLOCK_RARE` cold call (`@grow`) promotes both written (`len` at +8) and read-only
// (`cap` at +16) scalar places into registers across the hot loop, writing back `len` before the cold
// call and on loop exit, and reloading `cap` after the cold call. A non-rare call blocks promotion.
@test
fn a_loop_keeps_places_across_a_cold_call() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @grow fn global noinline
sym @push_cold fn global noinline
sym @push_hot fn global noinline
sym @run_cold fn global
sym @run_hot fn global
fn @grow
  sig (ptr) -> void
  ref p0 24 noalias
b0(v0: ptr):
  v1 = load.i64 v0+16 align 3
  v2 = iconst.i64 4
  v3 = add.i64 v1, v2
  store v3, v0+16 align 3
  v4 = load.i64 v0+8 align 3
  v5 = iconst.i64 100
  v6 = add.i64 v4, v5
  store v6, v0 align 3
  ret
fn @push_cold
  sig (ptr, i64) -> void
  ref p0 24 noalias
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jmp b1(v2)
b1(v4: i64):
  v5 = icmp.ult v4, v1
  br v5, b2, b5
b2:
  v6 = load.i64 v0+8 align 3
  v7 = load.i64 v0+16 align 3
  v8 = icmp.eq v6, v7
  br v8, b3, b4
b3: cold unlikely
  call @grow(v0) : (ptr) -> void
  jmp b4
b4:
  v9 = load.i64 v0+8 align 3
  v10 = add.i64 v9, v3
  store v10, v0+8 align 3
  v11 = add.i64 v4, v3
  jmp b1(v11)
b5:
  ret
fn @push_hot
  sig (ptr, i64) -> void
  ref p0 24 noalias
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jmp b1(v2)
b1(v4: i64):
  v5 = icmp.ult v4, v1
  br v5, b2, b5
b2:
  v6 = load.i64 v0+8 align 3
  v7 = load.i64 v0+16 align 3
  v8 = icmp.eq v6, v7
  br v8, b3, b4
b3:
  call @grow(v0) : (ptr) -> void
  jmp b4
b4:
  v9 = load.i64 v0+8 align 3
  v10 = add.i64 v9, v3
  store v10, v0+8 align 3
  v11 = add.i64 v4, v3
  jmp b1(v11)
b5:
  ret
fn @run_cold
  sig (i64) -> i64
  slot s0 size 24 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 0
  v3 = iconst.i64 2
  store v2, v1 align 3
  store v2, v1+8 align 3
  store v3, v1+16 align 3
  call @push_cold(v1, v0) : (ptr, i64) -> void
  v4 = load.i64 v1 align 3
  v5 = load.i64 v1+8 align 3
  v6 = load.i64 v1+16 align 3
  v7 = add.i64 v4, v5
  v8 = add.i64 v7, v6
  ret v8
fn @run_hot
  sig (i64) -> i64
  slot s0 size 24 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 0
  v3 = iconst.i64 2
  store v2, v1 align 3
  store v2, v1+8 align 3
  store v3, v1+16 align 3
  call @push_hot(v1, v0) : (ptr, i64) -> void
  v4 = load.i64 v1 align 3
  v5 = load.i64 v1+8 align 3
  v6 = load.i64 v1+16 align 3
  v7 = add.i64 v4, v5
  v8 = add.i64 v7, v6
  ret v8
)",
    );
    // Cold call: `push_cold` reloads `cap` (+16) only inside the cold block (after `@grow`) and holds both
    // `len` (+8) and `cap` (+16) in registers across the hot loop body.
    let s_cold = a.find_symbol("push_cold");
    let bc = &a.bodies[a.syms[s_cold as usize].def as usize];
    let mut hot_loads: u32 = 0;
    let mut hot_stores: u32 = 0;
    let mut cold_reloads: u32 = 0;
    let mut cold_wbs: u32 = 0;
    for k in 0..bc.blocks.len() {
        let bk = bc.blocks[k];
        let rare = (bk.flags & BLOCK_RARE) != 0;
        let is_entry = k == 0;
        // Count loads/stores in loop hot blocks vs cold blocks (skipping entry/exit blocks).
        let te = bc.insts[(bk.start + bk.len - 1) as usize].op;
        let is_exit = te == O_RET;
        for i in bk.start..bk.start + bk.len {
            let t = bc.insts[i as usize];
            if t.op == O_LOAD {
                if rare {
                    cold_reloads += 1;
                } else if !is_entry && !is_exit {
                    hot_loads += 1;
                }
            } else if t.op == O_STORE {
                if rare {
                    cold_wbs += 1;
                } else if !is_entry && !is_exit {
                    hot_stores += 1;
                }
            }
        }
    }
    assert(hot_loads == 0 && hot_stores == 0, "cold-call loop keeps len and cap in registers across hot blocks");
    assert(cold_wbs >= 1 && cold_reloads >= 1, "cold block writes back len and reloads cap across @grow");
    // Hot call: `push_hot` cannot promote across the non-rare call, so loads/stores remain in hot blocks.
    let s_hot = a.find_symbol("push_hot");
    let bh = &a.bodies[a.syms[s_hot as usize].def as usize];
    let mut non_rare_mem: u32 = 0;
    for k in 1..bh.blocks.len() {
        let bk = bh.blocks[k];
        if bc.blocks.len() > 0 && (bk.flags & BLOCK_RARE) == 0 && bh.insts[(bk.start + bk.len - 1) as usize].op != O_RET {
            for i in bk.start..bk.start + bk.len {
                let op = bh.insts[i as usize].op;
                if op == O_LOAD || op == O_STORE {
                    non_rare_mem += 1;
                }
            }
        }
    }
    assert(non_rare_mem >= 2, "non-rare call keeps len/cap accesses in memory");
    // Semantic equivalence across 0 iterations, no-grow (1, 2), single-grow (3), and multi-grow (11).
    let cases: [](u64, u64) = [(0, 2), (1, 3), (2, 4), (3, 111), (11, 135)];
    for tc in cases {
        let args: []u64 = [tc.0];
        same_result(&b, &a, "run_cold", args, tc.1);
        same_result(&b, &a, "run_hot", args, tc.1);
    }
}

// A counted loop whose body runs `memset(base + i * S, byte, S)` collapses to a single `memset(base, byte, n * S)`.
@test
fn struct_memset_loop_collapses_to_single_memset() {
    let (b, a) = optimized_loops(
        M"(lir ptr 8
sym @fill_struct fn global noinline
sym @check fn global
sym @buf data global
fn @fill_struct
  sig (ptr, i64, i8) -> void
b0(v0: ptr, v1: i64, v2: i8):
  v3 = iconst.i64 0
  v4 = icmp.ne v1, v3
  br v4, b1(v3), b2
b1(v5: i64):
  v6 = ptradd v0, v5 * 40
  v7 = iconst.i64 40
  memset v6, v2, v7
  v8 = iconst.i64 1
  v9 = add.i64 v5, v8
  v10 = icmp.ult v9, v1
  br v10, b1(v9), b2
b2:
  ret
fn @check
  sig (i64, i8) -> i64
b0(v0: i64, v1: i8):
  v2 = symaddr @buf
  v3 = iconst.i8 0
  v4 = iconst.i64 200
  memset v2, v3, v4
  call @fill_struct(v2, v0, v1) : (ptr, i64, i8) -> void
  v5 = iconst.i64 0
  jmp b1(v5, v5)
b1(v6: i64, v7: i64):
  v8 = iconst.i64 200
  v9 = icmp.ult v6, v8
  br v9, b2, b3
b2:
  v10 = ptradd v2, v6 * 1
  v11 = load.i8 v10 align 1
  v12 = zext.i64 v11
  v13 = add.i64 v7, v12
  v14 = iconst.i64 1
  v15 = add.i64 v6, v14
  jmp b1(v15, v13)
b3:
  ret v7
data @buf size 200 align 8
)",
        0,
        false,
        lu::Budgets {
            peel: 0,
            partial: 0,
            version: 0,
            version_checks: u32::MAX,
            unswitch: 0,
            rotate: 0,
            vector: 0,
            interleave: 0,
            fin: 64,
        },
    );
    let a0: [u64; 2] = [0u64, 7u64];
    let a1: [u64; 2] = [3u64, 5u64];
    let a2: [u64; 2] = [5u64, 3u64];
    same_result(&b, &a, "check", a0[0..2], 0u64);
    same_result(&b, &a, "check", a1[0..2], 600u64);
    same_result(&b, &a, "check", a2[0..2], 600u64);
    let ft = text_of(&a, "fill_struct");
    assert(ft.contains("memset") && !ft.contains("icmp.ult"), ft.as_str());
}

// `Package.no_coro_migrate` allows `O_SYMADDR` of `SK_TLS` to CSE/LICM across calls; when false
// (Super-C default for M:N coroutine safety), each post-call TLS address stays unhoisted.
@test
fn no_coro_migrate_hoists_and_cses_tls_addr() {
    let src = M"(lir ptr 8
sym @tls_slot tls global
sym @ext_work fn global
sym @tls_loop fn global
fn @tls_loop
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  jmp b1(v1, v1)
b1(v2: i64, v3: i64):
  v4 = icmp.slt v2, v0
  br v4, b2, b3
b2:
  v5 = symaddr @tls_slot
  v6 = load.i64 v5 align 3
  call @ext_work(v6) : (i64) -> void
  v7 = symaddr @tls_slot
  v8 = load.i64 v7 align 3
  v9 = add.i64 v3, v8
  v10 = iconst.i64 1
  v11 = add.i64 v2, v10
  jmp b1(v11, v9)
b3:
  ret v3
)";
    let mut err = String::new();
    let mut pk_mig = lparse::parse(src, &mut err).unwrap();
    let mut pk_nomig = lparse::parse(src, &mut err).unwrap();
    pk_nomig.no_coro_migrate = true;

    let none = Vector::<bool>::new();
    let cfg = lopt::Config {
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
    };
    lrun::optimize(&mut pk_mig, &none, cfg);
    verified(&pk_mig);
    lrun::optimize(&mut pk_nomig, &none, cfg);
    verified(&pk_nomig);

    let s1 = pk_mig.find_symbol("tls_loop");
    let b1 = &pk_mig.bodies[pk_mig.syms[s1 as usize].def as usize];
    let mut n_mig: usize = 0;
    for i in 0..b1.insts.len() {
        if b1.insts[i].op == O_SYMADDR {
            n_mig += 1;
        }
    }
    let s2 = pk_nomig.find_symbol("tls_loop");
    let b2 = &pk_nomig.bodies[pk_nomig.syms[s2 as usize].def as usize];
    let mut n_nomig: usize = 0;
    for i in 0..b2.insts.len() {
        if b2.insts[i].op == O_SYMADDR {
            n_nomig += 1;
        }
    }
    assert(n_mig == 2, "coro-migrating package must keep both TLS symaddrs across call");
    assert(n_nomig == 1, "no_coro_migrate package must CSE/LICM TLS symaddr to 1");
    // Verify the single remaining symaddr in `pk_nomig` was hoisted out of the loop (in b0).
    let b0_end = b2.blocks[0].start as usize + b2.blocks[0].len as usize;
    let mut in_b0 = false;
    for i in b2.blocks[0].start as usize..b0_end {
        if b2.insts[i].op == O_SYMADDR {
            in_b0 = true;
        }
    }
    assert(in_b0, "no_coro_migrate TLS symaddr must be LICM-hoisted into preheader b0");
}

// Leaked local stack slots: trailing non-volatile stores after the last observable read/call
// before `ret` are dead and removed by `dse_slots`, while stores before an observable call stay.
// Monotone loop-header IVs starting in `[1, bound)` with non-wrapping positive step prove
// `iv != 0` and fold entry guards, while `start = 0` or wrapping loops keep the check.
@test
fn leaked_slot_exit_dse_and_iv_nonzero() {
    let no_args: []u64 = [];

    let dse_src = M"(lir ptr 8
sym @read_byte fn global noinline
sym @drop_dead_store fn global
sym @live_before_call fn global
fn @read_byte
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i8 v0+23 align 0
  v2 = zext.i64 v1
  ret v2
fn @drop_dead_store
  sig () -> i64
  slot s0 size 24 align 3
b0:
  v0 = slotaddr s0
  v1 = iconst.i8 7
  v2 = iconst.i8 0
  store v1, v0+23 align 0
  v3 = call.i64 @read_byte(v0) : (ptr) -> i64
  store v2, v0+23 align 0
  ret v3
fn @live_before_call
  sig () -> i64
  slot s0 size 24 align 3
b0:
  v0 = slotaddr s0
  v1 = iconst.i8 7
  v2 = iconst.i8 9
  store v1, v0+23 align 0
  v3 = call.i64 @read_byte(v0) : (ptr) -> i64
  store v2, v0+23 align 0
  v4 = call.i64 @read_byte(v0) : (ptr) -> i64
  v5 = add.i64 v3, v4
  ret v5
)";
    let (db, da) = optimized(dse_src);
    let dt = text_of(&da, "drop_dead_store");
    assert_eq(count_of(&dt, "store "), 1u32);
    same_result(&db, &da, "drop_dead_store", no_args, 7);
    let lt = text_of(&da, "live_before_call");
    assert_eq(count_of(&lt, "store "), 2u32);
    same_result(&db, &da, "live_before_call", no_args, 16);

    let iv_src = M"(lir ptr 8
sym @sink fn global noinline
sym @bounded_nonzero fn global
sym @starts_zero fn global
sym @may_wrap_zero fn global
sym @sink_g data global
data @sink_g size 8 align 3
fn @sink
  sig (i64) -> void
b0(v0: i64):
  v1 = symaddr @sink_g
  store v0, v1 align 3
  ret
fn @bounded_nonzero
  sig () -> i64
b0:
  v0 = iconst.i64 1
  v1 = iconst.i64 0
  v2 = iconst.i64 6
  jmp b1(v0, v1)
b1(v3: i64, v4: i64):
  call @sink(v3) : (i64) -> void
  v5 = icmp.ne v3, v1
  v6 = zext.i64 v5
  v7 = add.i64 v4, v6
  v8 = add.i64 v3, v0
  v9 = icmp.ult v8, v2
  br v9, b1(v8, v7), b2(v7)
b2(v10: i64):
  ret v10
fn @starts_zero
  sig () -> i64
b0:
  v0 = iconst.i64 0
  v1 = iconst.i64 1
  v2 = iconst.i64 6
  jmp b1(v0, v0)
b1(v3: i64, v4: i64):
  call @sink(v3) : (i64) -> void
  v5 = icmp.ne v3, v0
  v6 = zext.i64 v5
  v7 = add.i64 v4, v6
  v8 = add.i64 v3, v1
  v9 = icmp.ult v8, v2
  br v9, b1(v8, v7), b2(v7)
b2(v10: i64):
  ret v10
fn @may_wrap_zero
  sig () -> i64
b0:
  v0 = iconst.i8 -2
  v1 = iconst.i8 1
  v2 = iconst.i8 0
  v3 = iconst.i8 2
  v4 = iconst.i64 0
  jmp b1(v0, v4)
b1(v5: i8, v6: i64):
  v7 = zext.i64 v5
  call @sink(v7) : (i64) -> void
  v8 = icmp.ne v5, v2
  v9 = zext.i64 v8
  v10 = add.i64 v6, v9
  v11 = add.i8 v5, v1
  v12 = icmp.ne v11, v3
  br v12, b1(v11, v10), b2(v10)
b2(v13: i64):
  ret v13
)";
    let (ib, ia) = optimized(iv_src);
    let bt = text_of(&ia, "bounded_nonzero");
    assert(!bt.contains("icmp.ne"), bt.as_str());
    same_result(&ib, &ia, "bounded_nonzero", no_args, 5);
    let zt = text_of(&ia, "starts_zero");
    assert(zt.contains("icmp.ne"), zt.as_str());
    same_result(&ib, &ia, "starts_zero", no_args, 5);
    let wt = text_of(&ia, "may_wrap_zero");
    assert(wt.contains("icmp.ne"), wt.as_str());
    same_result(&ib, &ia, "may_wrap_zero", no_args, 3);
}
