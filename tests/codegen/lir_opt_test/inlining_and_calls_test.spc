// LIR optimizer tests for inlining, devirtualization, and call transforms.
import tests::codegen::lir_opt_test::helpers as *;
import lir::ir as *;
import lir::parse as lparse;
import lir::eval as leval;
import lir::opt as lopt;
import lir::run as lrun;
import lir::hold as lhold;
import lir::inline as il;
import lir::loops as lu;
import tests::cli_harness as cli;

// A constant-time body (`ct`) is copied only into a constant-time caller, where the check sees the copy
// (`lir::ct`); a caller that is not keeps the call, whose body the check saw.
@test
fn a_constant_time_body_inlines_only_into_a_constant_time_caller() {
    let (_, a) = optimized(
        M"(lir ptr 8
sym @k fn global
sym @plain fn global
sym @both fn global
fn @k
  sig (i64) -> i64
  ct
b0(v0: i64):
  v1 = iconst.i64 3
  v2 = add.i64 v0, v1
  ret v2
fn @plain
  sig (i64) -> i64
b0(v0: i64):
  v1 = call.i64 @k(v0) : (i64) -> i64
  ret v1
fn @both
  sig (i64) -> i64
  ct
b0(v0: i64):
  v1 = call.i64 @k(v0) : (i64) -> i64
  ret v1
)",
    );
    let p = text_of(&a, "plain");
    assert(p.as_str().find("call.i64 @k(") >= 0, p.as_str());
    let b = text_of(&a, "both");
    assert(b.as_str().find("call") < 0 && b.as_str().find("add.i64") >= 0, b.as_str());
}

// A callee past the inline budget (75 instructions against `FAST`'s 60) inlines when it is `@always_inline`
// (`Sym.always`) and stays a call otherwise.
const ALWAYS_INLINE: str = M"(@always_inline
fn mix(x: u64) u64 {
    let mut h = x;
    h = (h ^ (h >> 7)).wrapping_mul(0x9E3779B97F4A7C15);
    h = (h ^ (h >> 8)).wrapping_mul(0xC37D6E4ACEB75933);
    h = (h ^ (h >> 9)).wrapping_mul(0xE8C362DC1E24364F);
    h = (h ^ (h >> 10)).wrapping_mul(0xE09576D6D91136D);
    h = (h ^ (h >> 11)).wrapping_mul(0x334F4BFEBCFDF089);
    h = (h ^ (h >> 12)).wrapping_mul(0x589540900C6ACDA7);
    h = (h ^ (h >> 13)).wrapping_mul(0x7DDB35215BD7AAC3);
    h = (h ^ (h >> 14)).wrapping_mul(0xA32129B2AB4487E1);
    h = (h ^ (h >> 15)).wrapping_mul(0xC8671E43FAB164FD);
    h = (h ^ (h >> 16)).wrapping_mul(0xEDAD12D54A1E421B);
    h = (h ^ (h >> 17)).wrapping_mul(0x12F30766998B1F37);
    h = (h ^ (h >> 18)).wrapping_mul(0x3838FBF7E8F7FC55);
    h = (h ^ (h >> 19)).wrapping_mul(0x5D7EF0893864D971);
    h = (h ^ (h >> 20)).wrapping_mul(0x82C4E51A87D1B68F);
    h = (h ^ (h >> 21)).wrapping_mul(0xA80AD9ABD73E93AB);
    h = (h ^ (h >> 22)).wrapping_mul(0xCD50CE3D26AB70C9);
    h = (h ^ (h >> 23)).wrapping_mul(0xF296C2CE76184DE5);
    h = (h ^ (h >> 24)).wrapping_mul(0x17DCB75FC5852B03);
    h = (h ^ (h >> 25)).wrapping_mul(0x3D22ABF114F2081F);
    h = (h ^ (h >> 26)).wrapping_mul(0x6268A082645EE53D);
    h = (h ^ (h >> 27)).wrapping_mul(0x87AE9513B3CBC259);
    h = (h ^ (h >> 28)).wrapping_mul(0xACF489A503389F77);
    h = (h ^ (h >> 29)).wrapping_mul(0xD23A7E3652A57C93);
    h = (h ^ (h >> 30)).wrapping_mul(0xF78072C7A21259B1);
    h = (h ^ (h >> 31)).wrapping_mul(0x1CC66758F17F36CD);
    return h;
}

fn mix_plain(x: u64) u64 {
    let mut h = x;
    h = (h ^ (h >> 7)).wrapping_mul(0x9E3779B97F4A7C15);
    h = (h ^ (h >> 8)).wrapping_mul(0xC37D6E4ACEB75933);
    h = (h ^ (h >> 9)).wrapping_mul(0xE8C362DC1E24364F);
    h = (h ^ (h >> 10)).wrapping_mul(0xE09576D6D91136D);
    h = (h ^ (h >> 11)).wrapping_mul(0x334F4BFEBCFDF089);
    h = (h ^ (h >> 12)).wrapping_mul(0x589540900C6ACDA7);
    h = (h ^ (h >> 13)).wrapping_mul(0x7DDB35215BD7AAC3);
    h = (h ^ (h >> 14)).wrapping_mul(0xA32129B2AB4487E1);
    h = (h ^ (h >> 15)).wrapping_mul(0xC8671E43FAB164FD);
    h = (h ^ (h >> 16)).wrapping_mul(0xEDAD12D54A1E421B);
    h = (h ^ (h >> 17)).wrapping_mul(0x12F30766998B1F37);
    h = (h ^ (h >> 18)).wrapping_mul(0x3838FBF7E8F7FC55);
    h = (h ^ (h >> 19)).wrapping_mul(0x5D7EF0893864D971);
    h = (h ^ (h >> 20)).wrapping_mul(0x82C4E51A87D1B68F);
    h = (h ^ (h >> 21)).wrapping_mul(0xA80AD9ABD73E93AB);
    h = (h ^ (h >> 22)).wrapping_mul(0xCD50CE3D26AB70C9);
    h = (h ^ (h >> 23)).wrapping_mul(0xF296C2CE76184DE5);
    h = (h ^ (h >> 24)).wrapping_mul(0x17DCB75FC5852B03);
    h = (h ^ (h >> 25)).wrapping_mul(0x3D22ABF114F2081F);
    h = (h ^ (h >> 26)).wrapping_mul(0x6268A082645EE53D);
    h = (h ^ (h >> 27)).wrapping_mul(0x87AE9513B3CBC259);
    h = (h ^ (h >> 28)).wrapping_mul(0xACF489A503389F77);
    h = (h ^ (h >> 29)).wrapping_mul(0xD23A7E3652A57C93);
    h = (h ^ (h >> 30)).wrapping_mul(0xF78072C7A21259B1);
    h = (h ^ (h >> 31)).wrapping_mul(0x1CC66758F17F36CD);
    return h;
}

@noinline
fn forced_mix(x: u64) u64 {
    return mix(x) ^ mix(x + 1);
}

@noinline
fn plain_mix(x: u64) u64 {
    return mix_plain(x) ^ mix_plain(x + 1);
}

fn main(args: Vector<str>) i32 {
    let n = args.len() as u64;
    return ((forced_mix(n) ^ plain_mix(n)) & 1) as i32;
}
)";

@test
fn an_always_inline_callee_inlines_whatever_its_size() {
    let p = cli::proj_new();
    p.mkfile("main.spc", ALWAYS_INLINE);
    let r = cli::superc_env_in(p.dir(), "SC_LIR_PRINT", "_mix", "build -O3 main.spc -o app");
    let forced = printed(r.text(), "forced_mix");
    let plain = printed(r.text(), "plain_mix");
    let ok = r.ok() && forced.len() != 0 && !forced.contains("call") && plain.contains("@mix_plain(");
    if !ok {
        r.show();
    }
    assert(ok, "the forced callee inlines, the other stays a call");
}

// Tail recursion elimination (`Package.tail`): a call of the body's own function whose result its block
// returns becomes a jump back to the body's start; not when a slot's address escapes to another call,
// since each call had a frame of its own.
fn optimized_tail(text: str) (Package, Package) {
    let mut err = String::new();
    let before = lparse::parse(text, &mut err).unwrap();
    let mut after = lparse::parse(text, &mut err).unwrap();
    after.tail = true;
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
    return (before, after);
}

@test
fn a_call_of_itself_returned_at_once_is_a_loop() {
    let text = M"(lir ptr 8
sym @kept_ptr data global
sym @keep fn global noinline
sym @sum fn global
sym @esc fn global
fn @keep
  sig (ptr) -> void
b0(v0: ptr):
  v1 = symaddr @kept_ptr
  store v0, v1 align 3
  ret
fn @sum
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.eq v0, v2
  br v3, b1, b2
b1:
  ret v1
b2:
  v4 = iconst.i64 1
  v5 = sub.i64 v0, v4
  v6 = add.i64 v1, v0
  v7 = call.i64 @sum(v5, v6) : (i64, i64) -> i64
  ret v7
fn @esc
  sig (i64) -> i64
  slot s0 size 8 align 3
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.eq v0, v1
  br v2, b1, b2
b1:
  ret v0
b2:
  v3 = slotaddr s0
  store v0, v3 align 3
  call @keep(v3) : (ptr) -> void
  v4 = iconst.i64 1
  v5 = sub.i64 v0, v4
  v6 = call.i64 @esc(v5) : (i64) -> i64
  ret v6
data @kept_ptr size 8 align 3
)";
    let (before, after) = optimized_tail(text);
    let s = text_of(&after, "sum");
    assert(!s.contains("call"), s.as_str());
    let e = text_of(&after, "esc");
    assert(e.contains("call.i64 @esc"), e.as_str());
    let x: []u64 = [1000, 7];
    same_result(&before, &after, "sum", x, 500507);
    let y: []u64 = [5];
    same_result(&before, &after, "esc", y, 0);
}

// Accumulator recursion elimination: a call of the body's own function whose block returns an integer
// add, mul, and, or or xor of its result and another value becomes a jump back with an accumulator, the
// operation's identity first, and every other return combines the accumulator with its value. A result
// of another type than the last parameter (`ipow`), a bool toggled by xor (`even`), the identity of `and`
// (`band`) and a plain tail call beside an accumulating one (`mix`); calls of two operations (`two`) stay.
@test
fn a_call_of_itself_combined_with_a_value_is_a_loop_with_an_accumulator() {
    let text = M"(lir ptr 8
sym @fact fn global
sym @ipow fn global
sym @even fn global
sym @band fn global
sym @mix fn global
sym @two fn global
fn @fact
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.eq v0, v1
  br v2, b1, b2
b1:
  v3 = iconst.i64 1
  ret v3
b2:
  v4 = iconst.i64 1
  v5 = sub.i64 v0, v4
  v6 = call.i64 @fact(v5) : (i64) -> i64
  v7 = mul.i64 v0, v6
  ret v7
fn @ipow
  sig (i64, i32) -> i64
b0(v0: i64, v1: i32):
  v2 = iconst.i32 0
  v3 = icmp.eq v1, v2
  br v3, b1, b2
b1:
  v4 = iconst.i64 1
  ret v4
b2:
  v5 = iconst.i32 1
  v6 = sub.i32 v1, v5
  v7 = call.i64 @ipow(v0, v6) : (i64, i32) -> i64
  v8 = mul.i64 v7, v0
  ret v8
fn @even
  sig (i32) -> i8
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = icmp.eq v0, v1
  br v2, b1, b2
b1:
  v3 = iconst.i8 1
  ret v3
b2:
  v4 = iconst.i32 1
  v5 = sub.i32 v0, v4
  v6 = call.i8 @even(v5) : (i32) -> i8
  v7 = iconst.i8 1
  v8 = xor.i8 v6, v7
  ret v8
fn @band
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = icmp.eq v0, v1
  br v2, b1, b2
b1:
  v3 = iconst.i32 65535
  ret v3
b2:
  v4 = iconst.i32 61680
  v5 = or.i32 v0, v4
  v6 = iconst.i32 1
  v7 = sub.i32 v0, v6
  v8 = call.i32 @band(v7) : (i32) -> i32
  v9 = and.i32 v5, v8
  ret v9
fn @mix
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.eq v0, v2
  br v3, b1, b2
b1:
  ret v1
b2:
  v4 = iconst.i64 1
  v5 = sub.i64 v0, v4
  v6 = iconst.i64 3
  v7 = icmp.eq v1, v6
  br v7, b3, b4
b3:
  v8 = add.i64 v1, v4
  v9 = call.i64 @mix(v5, v8) : (i64, i64) -> i64
  ret v9
b4:
  v10 = iconst.i64 7
  v11 = mul.i64 v0, v10
  v12 = call.i64 @mix(v5, v1) : (i64, i64) -> i64
  v13 = add.i64 v11, v12
  ret v13
fn @two
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 2
  v2 = icmp.ult v0, v1
  br v2, b1, b2
b1:
  ret v0
b2:
  v3 = iconst.i64 1
  v4 = sub.i64 v0, v3
  v5 = and.i64 v0, v3
  v6 = icmp.eq v5, v3
  br v6, b3, b4
b3:
  v7 = call.i64 @two(v4) : (i64) -> i64
  v8 = add.i64 v7, v0
  ret v8
b4:
  v9 = call.i64 @two(v4) : (i64) -> i64
  v10 = mul.i64 v9, v1
  ret v10
)";
    let (before, after) = optimized_tail(text);
    let names: []str = ["fact", "ipow", "even", "band", "mix"];
    for k in 0..names.len() {
        let s = text_of(&after, names[k]);
        assert(!s.contains("call"), s.as_str());
    }
    let two = text_of(&after, "two");
    assert(two.contains("call.i64 @two"), two.as_str());
    let f: []u64 = [20];
    same_result(&before, &after, "fact", f, 2432902008176640000);
    let p: []u64 = [3, 40];
    same_result(&before, &after, "ipow", p, 12157665459056928801);
    let e: []u64 = [1001];
    same_result(&before, &after, "even", e, 0);
    let ev: []u64 = [1000];
    same_result(&before, &after, "even", ev, 1);
    let n: []u64 = [0];
    same_result(&before, &after, "band", n, 65535);
    let a: []u64 = [5];
    same_result(&before, &after, "band", a, 0xF0F0);
    let m: []u64 = [6, 1];
    same_result(&before, &after, "mix", m, 1 + 7 * (6 + 5 + 4 + 3 + 2 + 1));
    let m2: []u64 = [6, 3];
    same_result(&before, &after, "mix", m2, 4 + 7 * (5 + 4 + 3 + 2 + 1));
    let w: []u64 = [10];
    same_result(&before, &after, "two", w, 166);
}

// A small callee inlines into its caller; a `noinline` one stays a call.
@test
fn a_small_callee_inlines_and_a_noinline_one_stays_a_call() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @double fn global
sym @keep fn global noinline
sym @caller fn global
fn @double
  sig (i64) -> i64
b0(v0: i64):
  v1 = add.i64 v0, v0
  ret v1
fn @keep
  sig (i64) -> i64
b0(v0: i64):
  v1 = add.i64 v0, v0
  ret v1
fn @caller
  sig (i64) -> i64
b0(v0: i64):
  v1 = call.i64 @double(v0) : (i64) -> i64
  v2 = call.i64 @keep(v1) : (i64) -> i64
  ret v2
)",
    );
    let t = text_of(&a, "caller");
    assert(!t.contains("@double") && t.contains("@keep("), t.as_str());
    let x: []u64 = [3];
    same_result(&b, &a, "caller", x, 12);
}

// The inliner keeps the caller's reference parameters' bytes and exclusivity.
@test
fn an_inlining_caller_keeps_its_references() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @callee fn global
sym @caller fn global
fn @callee
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = add.i64 v0, v1
  ret v2
fn @caller
  sig (ptr) -> i64
  ref p0 8 noalias
b0(v0: ptr):
  v1 = load.i64 v0 align 3
  v2 = call.i64 @callee(v1) : (i64) -> i64
  ret v2
)",
    );
    let t = text_of(&a, "caller");
    assert(t.contains("ref p0 8 noalias") && !t.contains("call"), t.as_str());
    let _ = b;
}

// An inlined call's exclusive view keeps its exclusivity in its copy (`Body.scopes`): a load the copy
// makes through another pointer leaves the caller's loop past the copy's stores through the view, whose
// element pointer the loop does not change; when the loop makes a new view each iteration, the load stays.
// (A call needs a location for its copy to have a site.)
@test
fn an_inlined_exclusive_view_stays_exclusive_in_its_copy() {
    let (b, a) = optimized(
        M"(lir ptr 8
file f0 "view.spc"
sym @bump fn global
sym @same fn global noinline
sym @moving fn global noinline
sym @top fn global
fn @bump
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0, ptr) -> void
  ref p0 0 inner noalias
b0(v0: ptr, v1: ptr):
  v2 = load.ptr v0 align 3
  v3 = load.i64 v1 align 3
  v4 = load.i64 v2 align 3
  v5 = add.i64 v4, v3
  store v5, v2 align 3
  ret
fn @same
  file f0
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (ptr, ptr, i64) -> void
  ref p1 8
  slot s0 size 16 align 3
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = slotaddr s0
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  store v0, v3 align 3
  store v5, v3+8 align 3
  jmp b1(v4)
b1(v6: i64):
  v7 = icmp.ult v6, v2
  br v7, b2, b3
b2:
  call @bump(v3, v1) : (l0, ptr) -> void !7:5
  v8 = add.i64 v6, v5
  jmp b1(v8)
b3:
  ret
fn @moving
  file f0
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (ptr, ptr, i64) -> void
  ref p1 8
  slot s0 size 16 align 3
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = slotaddr s0
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  jmp b1(v4)
b1(v6: i64):
  v7 = icmp.ult v6, v2
  br v7, b2, b3
b2:
  v8 = ptradd v0, v6 * 8
  store v8, v3 align 3
  store v5, v3+8 align 3
  call @bump(v3, v1) : (l0, ptr) -> void !9:5
  v9 = add.i64 v6, v5
  jmp b1(v9)
b3:
  ret
fn @top
  sig (i64) -> i64
  slot s0 size 32 align 3
  slot s1 size 8 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 0
  v4 = iconst.i64 3
  store v3, v1 align 3
  store v3, v1+8 align 3
  store v3, v1+16 align 3
  store v3, v1+24 align 3
  store v0, v2 align 3
  call @same(v1, v2, v4) : (ptr, ptr, i64) -> void
  call @moving(v1, v2, v4) : (ptr, ptr, i64) -> void
  v5 = load.i64 v1 align 3
  v6 = load.i64 v1+8 align 3
  v7 = load.i64 v1+16 align 3
  v8 = add.i64 v5, v6
  v9 = add.i64 v8, v7
  ret v9
)",
    );
    let s = text_of(&a, "same");
    let at = s.as_str().find("load.i64 v1");
    assert(!s.contains("call") && s.contains("scope") && at >= 0 && at < s.as_str().find("b1("), s.as_str());
    let m = text_of(&a, "moving");
    let mt = m.as_str().find("load.i64 v1");
    assert(!m.contains("call") && mt > m.as_str().find("b1("), m.as_str());
    // Element 0: 3 x 5 from `same`, then 5 from `moving`; elements 1 and 2: 5 each.
    let x: []u64 = [5];
    same_result(&b, &a, "top", x, 20 + 5 + 5);
}

// A callee whose packing makes vectors inlines as it was before the packing: the caller's slots become
// values, which the callee's vector accesses of them would prevent; the callee's own body keeps its vectors.
@test
fn a_packed_callee_inlines_unpacked() {
    let (b, a) = optimized_with(
        M"(lir ptr 8
sym @x2 fn global
sym @top fn global
fn @x2
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.i64 v1 align 3
  v4 = load.i64 v1+8 align 3
  v5 = load.i64 v2 align 3
  v6 = load.i64 v2+8 align 3
  v7 = xor.i64 v3, v5
  v8 = xor.i64 v4, v6
  store v7, v0 align 3
  store v8, v0+8 align 3
  ret
fn @top
  sig (i64, i64) -> i64
  slot s0 size 16 align 3
  slot s1 size 16 align 3
  slot s2 size 16 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = slotaddr s2
  store v0, v2 align 3
  store v1, v2+8 align 3
  store v1, v3 align 3
  store v0, v3+8 align 3
  call @x2(v4, v2, v3) : (ptr, ptr, ptr) -> void
  v5 = load.i64 v4 align 3
  v6 = load.i64 v4+8 align 3
  v7 = add.i64 v5, v6
  ret v7
)",
        0,
        false,
        4,
    );
    let f = text_of(&a, "x2");
    assert(count_of(&f, "xor.v2i64") == 1, f.as_str());
    let t = text_of(&a, "top");
    assert(count_of(&t, "slotaddr") == 0 && count_of(&t, "v2i64") == 0 && count_of(&t, "call") == 0, t.as_str());
    let x: []u64 = [0x0F0F, 0x3C3C];
    same_result(&b, &a, "top", x, 2 * (0x0F0F ^ 0x3C3C));
}

// A callee over the budget by its loads and stores through a parameter inlines where the argument is a
// slot's address (`il::slot_params`, LLVM's SROA arguments): the copy's accesses become the slot's values.
// Through another pointer the same callee stays a call.
@test
fn a_callee_that_accesses_a_slot_argument_inlines_by_its_other_instructions() {
    let (b, a) = optimized_cfg(
        M"(lir ptr 8
file f0 "acc.spc"
sym @acc fn global
sym @top fn global
sym @via fn global
fn @acc
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = load.i64 v0 align 3
  v3 = add.i64 v2, v1
  store v3, v0 align 3
  v4 = load.i64 v0+8 align 3
  v5 = mul.i64 v4, v1
  store v5, v0+8 align 3
  v6 = load.i64 v0+16 align 3
  v7 = xor.i64 v6, v1
  store v7, v0+16 align 3
  ret
fn @top
  file f0
  sig (i64) -> i64
  slot s0 size 24 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 1
  v3 = iconst.i64 2
  v4 = iconst.i64 3
  store v2, v1 align 3
  store v3, v1+8 align 3
  store v4, v1+16 align 3
  call @acc(v1, v0) : (ptr, i64) -> void !3:5
  v5 = load.i64 v1 align 3
  v6 = load.i64 v1+8 align 3
  v7 = load.i64 v1+16 align 3
  v8 = add.i64 v5, v6
  v9 = add.i64 v8, v7
  ret v9
fn @via
  file f0
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  call @acc(v0, v1) : (ptr, i64) -> void !9:5
  ret
)",
        0,
        false,
        il::Budget { warm: 5, all: 20 },
        lu::Budgets {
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
    );
    let top = text_of(&a, "top");
    assert(top.as_str().find("call") < 0, top.as_str());
    assert(top.as_str().find("slotaddr") < 0, top.as_str());
    let via = text_of(&a, "via");
    assert(via.as_str().find("call @acc") >= 0, via.as_str());
    let x: []u64 = [5];
    same_result(&b, &a, "top", x, 22);
}

// A parser's position kept in a structure on the caller's frame, advanced by an inlined loop with an
// inner loop, at -O3's budgets: the loops keep reading it.
@test
fn an_inlined_scanner_keeps_its_position() {
    let (b, a) = optimized_cfg(
        M"(lir ptr 8
file f0 "scan.spc"
sym @skip fn global
sym @run fn global noinline
sym @top fn global
fn @skip
  sig (ptr, i8) -> void
  ref p0 32 noalias
b0(v0: ptr, v1: i8):
  v2 = iconst.i8 32
  v3 = iconst.i8 9
  v4 = iconst.i8 13
  v5 = iconst.i8 10
  v6 = iconst.i8 35
  v7 = iconst.i64 1
  v8 = load.ptr v0 align 3 tbaa 8
  jmp b1
b1:
  v9 = load.i64 v0+8 align 3 tbaa 4
  v10 = load.i64 v0+16 align 3 tbaa 4
  v11 = icmp.ult v10, v9
  br v11, b2, b7
b2:
  v12 = ptradd v8, v10 * 1
  v13 = load.i8 v12 align 0
  v14 = icmp.eq v13, v2
  br v14, b13, b3
b3:
  v15 = icmp.eq v13, v3
  br v15, b13, b4
b4:
  v16 = icmp.eq v13, v4
  br v16, b13, b5
b5:
  v17 = icmp.eq v13, v5
  br v17, b12, b6
b6:
  v18 = icmp.eq v13, v6
  br v18, b14, b7
b7:
  ret
b8:
  v19 = load.i64 v0+8 align 3 tbaa 4
  v20 = load.i64 v0+16 align 3 tbaa 4
  v21 = icmp.ult v20, v19
  br v21, b9, b10(v21)
b9:
  v22 = ptradd v8, v20 * 1
  v23 = load.i8 v22 align 0
  v24 = icmp.ne v23, v5
  jmp b10(v24)
b10(v25: i8):
  br v25, b11, b1
b11:
  v26 = add.i64 v20, v7
  store v26, v0+16 align 3 tbaa 4
  jmp b8
b12:
  v27 = add.i64 v10, v7
  store v27, v0+16 align 3 tbaa 4
  jmp b1
b13:
  v28 = add.i64 v10, v7
  store v28, v0+16 align 3 tbaa 4
  jmp b1
b14:
  jmp b8
fn @run
  file f0
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0, i8) -> i64
  slot s0 size 32 align 3
  slot s1 size 32 align 3
b0(v0: ptr, v1: i8):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = iconst.i64 16
  v5 = iconst.i64 0
  v6 = iconst.i32 0
  v7 = iconst.i64 32
  memcpy.overlap v3, v0, v4
  store v5, v3+16 align 3
  store v6, v3+24 align 2
  memcpy.overlap v2, v3, v7
  call @skip(v2, v1) : (ptr, i8) -> void !40:5
  v8 = load.i32 v2+24 align 2 tbaa 3
  v9 = zext.i64 v8
  v10 = load.i64 v2+16 align 3 tbaa 4
  v11 = add.i64 v10, v9
  ret v11
fn @top
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (i64) -> i64
  slot s0 size 16 align 3
  slot s1 size 8 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  store v0, v2 align 3
  store v2, v1 align 3
  v3 = iconst.i64 8
  store v3, v1+8 align 3
  v4 = iconst.i8 1
  v5 = call.i64 @run(v1, v4) : (l0, i8) -> i64
  ret v5
)",
        0,
        false,
        il::FAST,
        lu::Budgets {
            peel: 300,
            partial: 0,
            version: 200,
            version_checks: u32::MAX,
            unswitch: 50,
            rotate: 8,
            vector: 4,
            interleave: 4,
            fin: 0,
        },
    );
    let x: []u64 = [0x2020202041202020];
    same_result(&b, &a, "top", x, 3);
}

// A call of the C library's `fabsf` reads and writes no memory and comes back (`ir::pure_libm`): two calls
// of one value, a store between them, are one call.
@test
fn calls_of_exact_c_math_number_as_values() {
    let (_, a) = optimized(
        M"(lir ptr 8
sym @fabsf fn global
sym @f fn global noinline
fn @f
  sig (ptr, f32) -> f32
b0(v0: ptr, v1: f32):
  v2 = call.f32 @fabsf(v1) : (f32) -> f32
  store v2, v0 align 2
  v3 = call.f32 @fabsf(v1) : (f32) -> f32
  v4 = fadd.f32 v2, v3
  ret v4
)",
    );
    let t = text_of(&a, "f");
    assert(count_of(&t, "call.f32 @fabsf") == 1, t.as_str());
}

// An inlined call's exclusive parameter rooted at an offset into the caller's (`Body.scopes`) escapes
// through a call argument in its copy, though the callee keeps no pointer (`Sym.esc`): the copy's loads
// fold onto the caller's parameter, and the call writes them. The buffer pointer and capacity of the
// inlined `push` stay in the loop past `grow`, which replaces them.
@test
fn an_inlined_scope_passed_to_a_call_that_keeps_no_pointer_escapes() {
    let (b, a) = optimized(
        M"(lir ptr 8
file f0 "grow.spc"
sym @grow fn global noinline
sym @push fn global
sym @fill fn global noinline
sym @top fn global
sym @small data global
sym @big data global
data @small size 8 align 3
data @big size 64 align 3
fn @grow
  sig (ptr) -> void
b0(v0: ptr):
  v1 = symaddr @big
  store v1, v0 align 3
  v2 = iconst.i64 8
  store v2, v0+16 align 3
  ret
fn @push
  sig (ptr, i64) -> void
  ref p0 24 noalias
b0(v0: ptr, v1: i64):
  v2 = load.i64 v0+8 align 3
  v3 = load.i64 v0+16 align 3
  v4 = icmp.eq v2, v3
  br v4, b1, b2
b1:
  call @grow(v0) : (ptr) -> void
  jmp b2
b2:
  v5 = load.ptr v0 align 3
  v6 = load.i64 v0+8 align 3
  v7 = ptradd v5, v6 * 8
  store v1, v7 align 3
  v8 = iconst.i64 1
  v9 = add.i64 v6, v8
  store v9, v0+8 align 3
  ret
fn @fill
  file f0
  sig (ptr, i64) -> i64
  ref p0 32 noalias
b0(v0: ptr, v1: i64):
  v2 = ptradd v0+8
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v3)
b1(v5: i64):
  v6 = icmp.ult v5, v1
  br v6, b2, b3
b2:
  call @push(v2, v5) : (ptr, i64) -> void !7:5
  v7 = add.i64 v5, v4
  jmp b1(v7)
b3:
  v8 = load.i64 v0+16 align 3
  ret v8
fn @top
  sig (i64) -> i64
  slot s0 size 32 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = symaddr @small
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  store v3, v1 align 3
  store v2, v1+8 align 3
  store v3, v1+16 align 3
  store v4, v1+24 align 3
  v5 = call.i64 @fill(v1, v0) : (ptr, i64) -> i64
  v6 = symaddr @big
  v7 = load.i64 v6+24 align 3
  v8 = add.i64 v5, v7
  ret v8
)",
    );
    let t = text_of(&a, "fill");
    assert(t.contains("scope") && !t.contains("call @push"), t.as_str());
    let x: [u64; 1] = [4];
    same_result(&b, &a, "top", x, 4 + 3);
}

// An indirect call through a function's address is a direct call of it, which inlines; not when the call's
// signature differs from the function's (`other`).
@test
fn calls_through_a_known_address_are_direct() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @add1 fn global
sym @f fn global
sym @other fn global
fn @add1
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 1
  v2 = add.i32 v0, v1
  ret v2
fn @f
  sig (i32) -> i32
b0(v0: i32):
  v1 = symaddr @add1
  v2 = call.ind.i32 v1(v0) : (i32) -> i32
  ret v2
fn @other
  sig (i64) -> i64
b0(v0: i64):
  v1 = symaddr @add1
  v2 = call.ind.i64 v1(v0) : (i64) -> i64
  ret v2
)",
    );
    let t = text_of(&a, "f");
    assert(!t.contains("call"), t.as_str());
    let x: []u64 = [41];
    same_result(&b, &a, "f", x, 42);
    let o = text_of(&a, "other");
    assert(o.contains("call.ind"), o.as_str());
}

// An unused call of a function that writes no memory goes whatever body the optimizer ran before: the
// list of an instruction's values starts empty (`@kept`'s return reads its call `v1`, the number of
// `@dead`'s call).
@test
fn an_unused_pure_call_goes_after_any_body() {
    let (_b, a) = optimized(
        M"(lir ptr 8
sym @square fn global noinline
sym @kept fn global
sym @dead fn global
fn @square
  sig (i32) -> i32
b0(v0: i32):
  v1 = mul.i32 v0, v0
  ret v1
fn @kept
  sig (i32) -> i32
b0(v0: i32):
  v1 = call.i32 @square(v0) : (i32) -> i32
  ret v1
fn @dead
  sig (i32) -> i32
b0(v0: i32):
  v1 = call.i32 @square(v0) : (i32) -> i32
  v2 = iconst.i32 1
  v3 = add.i32 v0, v2
  ret v3
)",
    );
    let d = text_of(&a, "dead");
    assert(!d.contains("call"), d.as_str());
}

// A pointer load from read-only data at a relocation's place (a method of a conformance table) is that
// symbol's address, and the call through it is direct; a writable table's load stays.
@test
fn a_method_a_constant_table_holds_is_called_directly() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @area fn global noinline
sym @vtbl data global
sym @wtbl data global
sym @f fn global
sym @g fn global
fn @area
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.i32 v0 align 2
  v2 = iconst.i32 3
  v3 = mul.i32 v1, v2
  ret v3
fn @f
  sig (i32) -> i32
  slot s0 size 4 align 2
b0(v0: i32):
  v1 = slotaddr s0
  store v0, v1 align 2
  v2 = symaddr @vtbl
  v3 = load.ptr v2+8 align 3
  v4 = call.ind.i32 v3(v1) : (ptr) -> i32
  ret v4
fn @g
  sig (i32) -> i32
  slot s0 size 4 align 2
b0(v0: i32):
  v1 = slotaddr s0
  store v0, v1 align 2
  v2 = symaddr @wtbl
  v3 = load.ptr v2+8 align 3
  v4 = call.ind.i32 v3(v1) : (ptr) -> i32
  ret v4
data @vtbl size 16 align 3 ro bytes 00000000000000000000000000000000 reloc 8 @area
data @wtbl size 16 align 3 bytes 00000000000000000000000000000000 reloc 8 @area
)",
    );
    let f = text_of(&a, "f");
    assert(f.contains("call.i32 @area") && !f.contains("load.ptr"), f.as_str());
    let g = text_of(&a, "g");
    assert(g.contains("call.ind") && g.contains("load.ptr"), g.as_str());
    let x: []u64 = [7];
    same_result(&b, &a, "f", x, 21);
}

// A body waits for the functions of the read-only tables it names (`Calls`): a call through one that the
// walk makes direct (`fold_ptr`) inlines as a direct call does (`Run::direct_known`). `@f`'s call of `@area`
// through `@vtbl` is gone, the product in its place; `@g`'s, through the writable `@wtbl`, stays.
@test
fn a_method_a_constant_table_holds_inlines() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @area fn global
sym @vtbl data global
sym @wtbl data global
sym @f fn global
sym @g fn global
fn @area
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.i32 v0 align 2
  v2 = iconst.i32 3
  v3 = mul.i32 v1, v2
  ret v3
fn @f
  sig (i32) -> i32
  slot s0 size 4 align 2
b0(v0: i32):
  v1 = slotaddr s0
  store v0, v1 align 2
  v2 = symaddr @vtbl
  v3 = load.ptr v2+8 align 3
  v4 = call.ind.i32 v3(v1) : (ptr) -> i32
  ret v4
fn @g
  sig (i32) -> i32
  slot s0 size 4 align 2
b0(v0: i32):
  v1 = slotaddr s0
  store v0, v1 align 2
  v2 = symaddr @wtbl
  v3 = load.ptr v2+8 align 3
  v4 = call.ind.i32 v3(v1) : (ptr) -> i32
  ret v4
data @vtbl size 16 align 3 ro bytes 00000000000000000000000000000000 reloc 8 @area
data @wtbl size 16 align 3 bytes 00000000000000000000000000000000 reloc 8 @area
)",
    );
    let f = text_of(&a, "f");
    assert(!f.contains("call") && f.contains("mul.i32") && !f.contains("slotaddr"), f.as_str());
    let g = text_of(&a, "g");
    assert(g.contains("call.ind"), g.as_str());
    let x: []u64 = [7];
    same_result(&b, &a, "f", x, 21);
}

// A body waits for the functions whose address it takes (`Calls`): a call through one that an inlined
// callee's parameter brings becomes direct and inlines (`Run::direct_known`). `@f`'s call of `@add1` through
// `@apply` is gone, the sum in its place; `@apply`'s own call stays indirect.
@test
fn a_function_an_inlined_callee_calls_through_its_address_inlines() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @add1 fn global
sym @apply fn global
sym @f fn global
fn @add1
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 1
  v2 = add.i32 v0, v1
  ret v2
fn @apply
  sig (ptr, i32) -> i32
b0(v0: ptr, v1: i32):
  v2 = call.ind.i32 v0(v1) : (i32) -> i32
  ret v2
fn @f
  sig (i32) -> i32
b0(v0: i32):
  v1 = symaddr @add1
  v2 = call.i32 @apply(v1, v0) : (ptr, i32) -> i32
  ret v2
)",
    );
    let f = text_of(&a, "f");
    assert(!f.contains("call") && f.contains("add.i32"), f.as_str());
    let g = text_of(&a, "apply");
    assert(g.contains("call.ind"), g.as_str());
    let x: []u64 = [41];
    same_result(&b, &a, "f", x, 42);
}

// A call whose result nothing reads goes when its function writes no memory and comes back (no `FX_WRITE`,
// `FX_ARG` or `FX_STALL`): not when the function may panic, loops, or calls itself.
@test
fn unused_calls_without_effects_go() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @sq fn global noinline
sym @chk fn global noinline
sym @spin fn global noinline
sym @rec fn global noinline
sym @f fn global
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
fn @spin
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  jmp b1(v0)
b1(v2: i32):
  v3 = icmp.eq v2, v1
  br v3, b2, b1(v2)
b2:
  ret v2
fn @rec
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = icmp.eq v0, v1
  br v2, b1, b2
b1:
  ret v0
b2:
  v3 = call.i32 @rec(v0) : (i32) -> i32
  ret v3
fn @f
  sig (i32) -> i32
b0(v0: i32):
  v1 = call.i32 @sq(v0) : (i32) -> i32
  v2 = call.i32 @chk(v0) : (i32) -> i32
  v3 = call.i32 @spin(v0) : (i32) -> i32
  v4 = call.i32 @rec(v0) : (i32) -> i32
  v5 = iconst.i32 1
  v6 = add.i32 v0, v5
  ret v6
)",
    );
    let f = text_of(&a, "f");
    assert(!f.contains("@sq") && f.contains("@chk") && f.contains("@spin") && f.contains("@rec"), f.as_str());
    let zero: []u64 = [0];
    same_result(&b, &a, "f", zero, 1);
}

// A callee over the inline budget inlines at a call whose constant argument selects a small part of it
// (`folds_small`): a switch on that parameter reaches one arm. A call with a variable argument stays.
@test
fn constant_arguments_that_shrink_a_callee_inline() {
    let mut src = String::from_str(
        M"(lir ptr 8
sym @pick fn global
sym @one fn global
sym @any fn global
fn @pick
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 3
  v3 = iconst.i32 1
  switch v1 [0 -> b1, 1 -> b2] else b3
b1:
  ret v0
b2:
  v4 = mul.i32 v0, v2
  v5 = add.i32 v4, v3
  ret v5
b3:
  v6 = add.i32 v0, v3)",
    );
    // A long default arm puts the body past the budget's 40 instructions.
    for k in 0..48u32 {
        src.push_str(format("\n  v{} = mul.i32 v{}, v{}", 7 + k, 6 + k, 6 + k).as_str());
    }
    src.push_str(
        M"(
  ret v54
fn @one
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 1
  v2 = call.i32 @pick(v0, v1) : (i32, i32) -> i32
  ret v2
fn @any
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = call.i32 @pick(v0, v1) : (i32, i32) -> i32
  ret v2
)",
    );
    let (b, a) = optimized(&src);
    let o = text_of(&a, "one");
    assert(!o.contains("call"), o.as_str());
    let y = text_of(&a, "any");
    assert(y.contains("call.i32 @pick"), y.as_str());
    let x: []u64 = [5];
    same_result(&b, &a, "one", x, 16);
    let xy: []u64 = [5, 1];
    same_result(&b, &a, "any", xy, 16);
}

// A local function past the inline budget whose one call is its only reference, reading an aggregate
// through the caller's slot, inlines (`Run.sole`): `once`. Not one called twice (`twice`) or one other
// objects may call (`open`, global).
@test
fn the_only_call_of_a_local_function_inlines_whatever_its_size() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @once fn local
sym @twice fn local
sym @open fn global
sym @use fn global
fn @once
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i64 v0+0 align 3
  v2 = load.i64 v0+8 align 3
  v3 = load.i64 v0+16 align 3
  v4 = load.i64 v0+24 align 3
  v5 = load.i64 v0+32 align 3
  v6 = load.i64 v0+40 align 3
  v7 = load.i64 v0+48 align 3
  v8 = load.i64 v0+56 align 3
  v9 = add.i64 v1, v2
  v10 = xor.i64 v9, v3
  v11 = mul.i64 v10, v4
  v12 = sub.i64 v11, v5
  v13 = add.i64 v12, v6
  v14 = xor.i64 v13, v7
  v15 = mul.i64 v14, v8
  v16 = sub.i64 v15, v1
  v17 = add.i64 v16, v2
  v18 = xor.i64 v17, v3
  v19 = mul.i64 v18, v4
  v20 = sub.i64 v19, v5
  v21 = add.i64 v20, v6
  v22 = xor.i64 v21, v7
  v23 = mul.i64 v22, v8
  v24 = sub.i64 v23, v1
  v25 = add.i64 v24, v2
  v26 = xor.i64 v25, v3
  v27 = mul.i64 v26, v4
  v28 = sub.i64 v27, v5
  v29 = add.i64 v28, v6
  v30 = xor.i64 v29, v7
  v31 = mul.i64 v30, v8
  v32 = sub.i64 v31, v1
  v33 = add.i64 v32, v2
  v34 = xor.i64 v33, v3
  v35 = mul.i64 v34, v4
  v36 = sub.i64 v35, v5
  v37 = add.i64 v36, v6
  v38 = xor.i64 v37, v7
  v39 = mul.i64 v38, v8
  v40 = sub.i64 v39, v1
  v41 = add.i64 v40, v2
  v42 = xor.i64 v41, v3
  v43 = mul.i64 v42, v4
  v44 = sub.i64 v43, v5
  v45 = add.i64 v44, v6
  v46 = xor.i64 v45, v7
  v47 = mul.i64 v46, v8
  v48 = sub.i64 v47, v1
  v49 = add.i64 v48, v2
  v50 = xor.i64 v49, v3
  v51 = mul.i64 v50, v4
  v52 = sub.i64 v51, v5
  v53 = add.i64 v52, v6
  v54 = xor.i64 v53, v7
  v55 = mul.i64 v54, v8
  v56 = sub.i64 v55, v1
  ret v56
fn @twice
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i64 v0+0 align 3
  v2 = load.i64 v0+8 align 3
  v3 = load.i64 v0+16 align 3
  v4 = load.i64 v0+24 align 3
  v5 = load.i64 v0+32 align 3
  v6 = load.i64 v0+40 align 3
  v7 = load.i64 v0+48 align 3
  v8 = load.i64 v0+56 align 3
  v9 = add.i64 v1, v2
  v10 = xor.i64 v9, v3
  v11 = mul.i64 v10, v4
  v12 = sub.i64 v11, v5
  v13 = add.i64 v12, v6
  v14 = xor.i64 v13, v7
  v15 = mul.i64 v14, v8
  v16 = sub.i64 v15, v1
  v17 = add.i64 v16, v2
  v18 = xor.i64 v17, v3
  v19 = mul.i64 v18, v4
  v20 = sub.i64 v19, v5
  v21 = add.i64 v20, v6
  v22 = xor.i64 v21, v7
  v23 = mul.i64 v22, v8
  v24 = sub.i64 v23, v1
  v25 = add.i64 v24, v2
  v26 = xor.i64 v25, v3
  v27 = mul.i64 v26, v4
  v28 = sub.i64 v27, v5
  v29 = add.i64 v28, v6
  v30 = xor.i64 v29, v7
  v31 = mul.i64 v30, v8
  v32 = sub.i64 v31, v1
  v33 = add.i64 v32, v2
  v34 = xor.i64 v33, v3
  v35 = mul.i64 v34, v4
  v36 = sub.i64 v35, v5
  v37 = add.i64 v36, v6
  v38 = xor.i64 v37, v7
  v39 = mul.i64 v38, v8
  v40 = sub.i64 v39, v1
  v41 = add.i64 v40, v2
  v42 = xor.i64 v41, v3
  v43 = mul.i64 v42, v4
  v44 = sub.i64 v43, v5
  v45 = add.i64 v44, v6
  v46 = xor.i64 v45, v7
  v47 = mul.i64 v46, v8
  v48 = sub.i64 v47, v1
  v49 = add.i64 v48, v2
  v50 = xor.i64 v49, v3
  v51 = mul.i64 v50, v4
  v52 = sub.i64 v51, v5
  v53 = add.i64 v52, v6
  v54 = xor.i64 v53, v7
  v55 = mul.i64 v54, v8
  v56 = sub.i64 v55, v1
  ret v56
fn @open
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i64 v0+0 align 3
  v2 = load.i64 v0+8 align 3
  v3 = load.i64 v0+16 align 3
  v4 = load.i64 v0+24 align 3
  v5 = load.i64 v0+32 align 3
  v6 = load.i64 v0+40 align 3
  v7 = load.i64 v0+48 align 3
  v8 = load.i64 v0+56 align 3
  v9 = add.i64 v1, v2
  v10 = xor.i64 v9, v3
  v11 = mul.i64 v10, v4
  v12 = sub.i64 v11, v5
  v13 = add.i64 v12, v6
  v14 = xor.i64 v13, v7
  v15 = mul.i64 v14, v8
  v16 = sub.i64 v15, v1
  v17 = add.i64 v16, v2
  v18 = xor.i64 v17, v3
  v19 = mul.i64 v18, v4
  v20 = sub.i64 v19, v5
  v21 = add.i64 v20, v6
  v22 = xor.i64 v21, v7
  v23 = mul.i64 v22, v8
  v24 = sub.i64 v23, v1
  v25 = add.i64 v24, v2
  v26 = xor.i64 v25, v3
  v27 = mul.i64 v26, v4
  v28 = sub.i64 v27, v5
  v29 = add.i64 v28, v6
  v30 = xor.i64 v29, v7
  v31 = mul.i64 v30, v8
  v32 = sub.i64 v31, v1
  v33 = add.i64 v32, v2
  v34 = xor.i64 v33, v3
  v35 = mul.i64 v34, v4
  v36 = sub.i64 v35, v5
  v37 = add.i64 v36, v6
  v38 = xor.i64 v37, v7
  v39 = mul.i64 v38, v8
  v40 = sub.i64 v39, v1
  v41 = add.i64 v40, v2
  v42 = xor.i64 v41, v3
  v43 = mul.i64 v42, v4
  v44 = sub.i64 v43, v5
  v45 = add.i64 v44, v6
  v46 = xor.i64 v45, v7
  v47 = mul.i64 v46, v8
  v48 = sub.i64 v47, v1
  v49 = add.i64 v48, v2
  v50 = xor.i64 v49, v3
  v51 = mul.i64 v50, v4
  v52 = sub.i64 v51, v5
  v53 = add.i64 v52, v6
  v54 = xor.i64 v53, v7
  v55 = mul.i64 v54, v8
  v56 = sub.i64 v55, v1
  ret v56
fn @use
  sig (i64, i64) -> i64
  slot s0 size 64 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = mul.i64 v0, v1
  store v3, v2+0 align 3
  v4 = add.i64 v0, v1
  store v4, v2+8 align 3
  v5 = mul.i64 v0, v1
  store v5, v2+16 align 3
  v6 = add.i64 v0, v1
  store v6, v2+24 align 3
  v7 = mul.i64 v0, v1
  store v7, v2+32 align 3
  v8 = add.i64 v0, v1
  store v8, v2+40 align 3
  v9 = mul.i64 v0, v1
  store v9, v2+48 align 3
  v10 = add.i64 v0, v1
  store v10, v2+56 align 3
  v11 = call.i64 @once(v2) : (ptr) -> i64
  v12 = call.i64 @twice(v2) : (ptr) -> i64
  v13 = call.i64 @twice(v2) : (ptr) -> i64
  v14 = call.i64 @open(v2) : (ptr) -> i64
  v15 = xor.i64 v11, v12
  v16 = add.i64 v15, v13
  v17 = xor.i64 v16, v14
  ret v17
)",
    );
    let u = text_of(&a, "use");
    assert(!u.contains("@once(") && u.contains("@twice(") && u.contains("@open("), u.as_str());
    let x: [u64; 2] = [0x1234567, 0x89];
    let mut e = leval::Eval::new(&b);
    let r = e.run(b.find_symbol("use"), x[0..2]);
    same_result(&b, &a, "use", x[0..2], r.value);
}

// A single-caller local helper taking a pointer parameter (not a caller stack slot) that exceeds
// `SPEED.warm` still inlines at `-O2`/`-O3` via `IL_SOLE` on a warm call site, while a multi-caller
// copy of the same size stays out-of-line.
@test
fn r2_5_sole_caller_local_pointer_helper_inlines_on_warm_site() {
    let lir = M"(lir ptr 8
sym @once fn local
sym @twice fn local
sym @call_once fn global
sym @call_twice fn global
fn @once
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = load.i64 v0 align 3
  v3 = load.i64 v0+8 align 3
  v4 = load.i64 v0+16 align 3
  v5 = load.i64 v0+24 align 3
  v6 = add.i64 v2, v1
  v7 = xor.i64 v6, v3
  v8 = add.i64 v7, v4
  v9 = xor.i64 v8, v5
  v10 = add.i64 v9, v2
  v11 = xor.i64 v10, v3
  v12 = add.i64 v11, v4
  v13 = xor.i64 v12, v5
  v14 = add.i64 v13, v1
  v15 = xor.i64 v14, v2
  v16 = add.i64 v15, v3
  v17 = xor.i64 v16, v4
  v18 = add.i64 v17, v5
  v19 = xor.i64 v18, v1
  v20 = add.i64 v19, v2
  v21 = xor.i64 v20, v3
  v22 = add.i64 v21, v4
  v23 = xor.i64 v22, v5
  v24 = add.i64 v23, v1
  v25 = xor.i64 v24, v2
  v26 = add.i64 v25, v3
  v27 = xor.i64 v26, v4
  v28 = add.i64 v27, v5
  v29 = xor.i64 v28, v1
  v30 = add.i64 v29, v2
  v31 = xor.i64 v30, v3
  v32 = add.i64 v31, v4
  v33 = xor.i64 v32, v5
  v34 = add.i64 v33, v1
  v35 = xor.i64 v34, v2
  v36 = add.i64 v35, v3
  v37 = xor.i64 v36, v4
  v38 = add.i64 v37, v5
  v39 = xor.i64 v38, v1
  v40 = add.i64 v39, v2
  v41 = xor.i64 v40, v3
  v42 = add.i64 v41, v4
  v43 = xor.i64 v42, v5
  store v43, v0 align 3
  ret v43
fn @twice
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = load.i64 v0 align 3
  v3 = load.i64 v0+8 align 3
  v4 = load.i64 v0+16 align 3
  v5 = load.i64 v0+24 align 3
  v6 = add.i64 v2, v1
  v7 = xor.i64 v6, v3
  v8 = add.i64 v7, v4
  v9 = xor.i64 v8, v5
  v10 = add.i64 v9, v2
  v11 = xor.i64 v10, v3
  v12 = add.i64 v11, v4
  v13 = xor.i64 v12, v5
  v14 = add.i64 v13, v1
  v15 = xor.i64 v14, v2
  v16 = add.i64 v15, v3
  v17 = xor.i64 v16, v4
  v18 = add.i64 v17, v5
  v19 = xor.i64 v18, v1
  v20 = add.i64 v19, v2
  v21 = xor.i64 v20, v3
  v22 = add.i64 v21, v4
  v23 = xor.i64 v22, v5
  v24 = add.i64 v23, v1
  v25 = xor.i64 v24, v2
  v26 = add.i64 v25, v3
  v27 = xor.i64 v26, v4
  v28 = add.i64 v27, v5
  v29 = xor.i64 v28, v1
  v30 = add.i64 v29, v2
  v31 = xor.i64 v30, v3
  v32 = add.i64 v31, v4
  v33 = xor.i64 v32, v5
  v34 = add.i64 v33, v1
  v35 = xor.i64 v34, v2
  v36 = add.i64 v35, v3
  v37 = xor.i64 v36, v4
  v38 = add.i64 v37, v5
  v39 = xor.i64 v38, v1
  v40 = add.i64 v39, v2
  v41 = xor.i64 v40, v3
  v42 = add.i64 v41, v4
  v43 = xor.i64 v42, v5
  store v43, v0 align 3
  ret v43
fn @call_once
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = call.i64 @once(v0, v1) : (ptr, i64) -> i64
  ret v2
fn @call_twice
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = call.i64 @twice(v0, v1) : (ptr, i64) -> i64
  v3 = call.i64 @twice(v0, v2) : (ptr, i64) -> i64
  ret v3
)";
    let (_, after) = optimized(lir);
    assert(!text_of(&after, "call_once").contains("call.i64 @once"), text_of(&after, "call_once").as_str());
    assert(text_of(&after, "call_twice").contains("call.i64 @twice"), text_of(&after, "call_twice").as_str());
}

// A large sole-caller local helper called conditionally from a small multi-caller wrapper must not
// inline into the wrapper (which would destroy the wrapper's own inlinability) and must not duplicate
// into the wrapper's callers during the second inline pass (`site_of != 0`).
@test
fn r3_1_sole_cold_helper_does_not_bloat_small_wrapper_or_duplicate() {
    let lir = M"(lir ptr 8
sym @slow_path fn local
sym @get_fast fn global
sym @caller1 fn global
sym @caller2 fn global
sym @drive fn global
fn @slow_path
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = load.i64 v0 align 3
  v3 = load.i64 v0+8 align 3
  v4 = load.i64 v0+16 align 3
  v5 = load.i64 v0+24 align 3
  v6 = add.i64 v2, v1
  v7 = xor.i64 v6, v3
  v8 = add.i64 v7, v4
  v9 = xor.i64 v8, v5
  v10 = add.i64 v9, v2
  v11 = xor.i64 v10, v3
  v12 = add.i64 v11, v4
  v13 = xor.i64 v12, v5
  v14 = add.i64 v13, v1
  v15 = xor.i64 v14, v2
  v16 = add.i64 v15, v3
  v17 = xor.i64 v16, v4
  v18 = add.i64 v17, v5
  v19 = xor.i64 v18, v1
  v20 = add.i64 v19, v2
  v21 = xor.i64 v20, v3
  v22 = add.i64 v21, v4
  v23 = xor.i64 v22, v5
  v24 = add.i64 v23, v1
  v25 = xor.i64 v24, v2
  v26 = add.i64 v25, v3
  v27 = xor.i64 v26, v4
  v28 = add.i64 v27, v5
  v29 = add.i64 v28, v1
  v30 = xor.i64 v29, v2
  v31 = add.i64 v30, v3
  v32 = xor.i64 v31, v4
  v33 = add.i64 v32, v5
  v34 = add.i64 v33, v1
  v35 = xor.i64 v34, v2
  v36 = add.i64 v35, v3
  v37 = xor.i64 v36, v4
  v38 = add.i64 v37, v5
  v39 = add.i64 v38, v1
  v40 = xor.i64 v39, v2
  v41 = add.i64 v40, v3
  v42 = xor.i64 v41, v4
  v43 = add.i64 v42, v5
  store v43, v0 align 3
  ret v43
fn @get_fast
  sig (ptr, i64, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = icmp.ne v1, v3
  br v4, b1, b2
b1:
  v5 = call.i64 @slow_path(v0, v2) : (ptr, i64) -> i64
  jmp b2
b2:
  v6 = load.i64 v0 align 3
  v7 = add.i64 v6, v2
  ret v7
fn @caller1
  sig (ptr, i64, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64):
  v3 = call.i64 @get_fast(v0, v1, v2) : (ptr, i64, i64) -> i64
  v4 = iconst.i64 1
  v5 = add.i64 v3, v4
  ret v5
fn @caller2
  sig (ptr, i64, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64):
  v3 = call.i64 @get_fast(v0, v1, v2) : (ptr, i64, i64) -> i64
  v4 = iconst.i64 2
  v5 = add.i64 v3, v4
  ret v5
fn @drive
  sig (i64, i64) -> i64
  slot s0 size 32 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 10
  v4 = iconst.i64 20
  v5 = iconst.i64 30
  v6 = iconst.i64 40
  store v3, v2 align 3
  store v4, v2+8 align 3
  store v5, v2+16 align 3
  store v6, v2+24 align 3
  v7 = call.i64 @caller1(v2, v0, v1) : (ptr, i64, i64) -> i64
  v8 = call.i64 @caller2(v2, v0, v1) : (ptr, i64, i64) -> i64
  v9 = add.i64 v7, v8
  ret v9
)";
    let (before, after) = optimized(lir);
    let gf = text_of(&after, "get_fast");
    let c1 = text_of(&after, "caller1");
    let c2 = text_of(&after, "caller2");
    assert(gf.contains("call.i64 @slow_path"), gf.as_str());
    assert(!c1.contains("call.i64 @get_fast") && c1.contains("call.i64 @slow_path"), c1.as_str());
    assert(!c2.contains("call.i64 @get_fast") && c2.contains("call.i64 @slow_path"), c2.as_str());
    let mut e0 = leval::Eval::new(&before);
    let mut e1 = leval::Eval::new(&after);
    let fast_args: [u64; 2] = [0, 7];
    let r0 = e0.run(before.find_symbol("drive"), fast_args[0..2]);
    let r1 = e1.run(after.find_symbol("drive"), fast_args[0..2]);
    assert_eq(r0.kind, leval::EV_OK);
    assert_eq(r1.kind, leval::EV_OK);
    assert_eq(r1.value, r0.value);
    let slow_args: [u64; 2] = [1, 7];
    let s0 = e0.run(before.find_symbol("drive"), slow_args[0..2]);
    let s1 = e1.run(after.find_symbol("drive"), slow_args[0..2]);
    assert_eq(s0.kind, leval::EV_OK);
    assert_eq(s1.kind, leval::EV_OK);
    assert_eq(s1.value, s0.value);
}

// A large sole-caller local helper called inside a warm loop of an already-large caller (`!c_small`)
// still inlines via `IL_SOLE` (preserving the `Sat::solve` -> `propagate`/`pick_var` win).
@test
fn r3_1_sole_loop_helper_still_inlines_into_large_caller() {
    let lir = M"(lir ptr 8
sym @loop_helper fn local
sym @driver fn global noinline
sym @drive fn global
fn @loop_helper
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = load.i64 v0 align 3
  v3 = load.i64 v0+8 align 3
  v4 = load.i64 v0+16 align 3
  v5 = load.i64 v0+24 align 3
  v6 = add.i64 v2, v1
  v7 = xor.i64 v6, v3
  v8 = add.i64 v7, v4
  v9 = xor.i64 v8, v5
  v10 = add.i64 v9, v2
  v11 = xor.i64 v10, v3
  v12 = add.i64 v11, v4
  v13 = xor.i64 v12, v5
  v14 = add.i64 v13, v1
  v15 = xor.i64 v14, v2
  v16 = add.i64 v15, v3
  v17 = xor.i64 v16, v4
  v18 = add.i64 v17, v5
  v19 = xor.i64 v18, v1
  v20 = add.i64 v19, v2
  v21 = xor.i64 v20, v3
  v22 = add.i64 v21, v4
  v23 = xor.i64 v22, v5
  v24 = add.i64 v23, v1
  v25 = xor.i64 v24, v2
  v26 = add.i64 v25, v3
  v27 = xor.i64 v26, v4
  v28 = add.i64 v27, v5
  v29 = add.i64 v28, v1
  v30 = xor.i64 v29, v2
  v31 = add.i64 v30, v3
  v32 = xor.i64 v31, v4
  v33 = add.i64 v32, v5
  v34 = add.i64 v33, v1
  v35 = xor.i64 v34, v2
  v36 = add.i64 v35, v3
  v37 = xor.i64 v36, v4
  v38 = add.i64 v37, v5
  v39 = add.i64 v38, v1
  v40 = xor.i64 v39, v2
  v41 = add.i64 v40, v3
  v42 = xor.i64 v41, v4
  v43 = add.i64 v42, v5
  store v43, v0 align 3
  ret v43
fn @driver
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = load.i64 v0 align 3
  v5 = load.i64 v0+8 align 3
  v6 = add.i64 v4, v5
  v7 = xor.i64 v6, v1
  v8 = add.i64 v7, v4
  v9 = xor.i64 v8, v5
  v10 = add.i64 v9, v1
  v11 = xor.i64 v10, v4
  v12 = add.i64 v11, v5
  v13 = xor.i64 v12, v1
  v14 = add.i64 v13, v4
  v15 = xor.i64 v14, v5
  v16 = add.i64 v15, v1
  v17 = xor.i64 v16, v4
  v18 = add.i64 v17, v5
  v19 = xor.i64 v18, v1
  v20 = add.i64 v19, v4
  v21 = xor.i64 v20, v5
  v22 = add.i64 v21, v1
  v23 = xor.i64 v22, v4
  v24 = add.i64 v23, v5
  v25 = xor.i64 v24, v1
  v26 = add.i64 v25, v4
  v27 = xor.i64 v26, v5
  v28 = add.i64 v27, v1
  v29 = xor.i64 v28, v4
  v30 = add.i64 v29, v5
  v31 = xor.i64 v30, v1
  v32 = add.i64 v31, v4
  v33 = xor.i64 v32, v5
  v34 = xor.i64 v33, v1
  v35 = add.i64 v34, v4
  v36 = xor.i64 v35, v5
  v37 = add.i64 v36, v1
  v38 = xor.i64 v37, v4
  v39 = add.i64 v38, v5
  jmp b1(v2, v39)
b1(v40: i64, v41: i64):
  v42 = icmp.ult v40, v1
  br v42, b2, b3
b2:
  v43 = call.i64 @loop_helper(v0, v41) : (ptr, i64) -> i64
  v44 = add.i64 v40, v3
  jmp b1(v44, v43)
b3:
  ret v41
fn @drive
  sig (i64) -> i64
  slot s0 size 32 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 3
  v3 = iconst.i64 5
  v4 = iconst.i64 7
  v5 = iconst.i64 11
  store v2, v1 align 3
  store v3, v1+8 align 3
  store v4, v1+16 align 3
  store v5, v1+24 align 3
  v6 = call.i64 @driver(v1, v0) : (ptr, i64) -> i64
  ret v6
)";
    let (before, after) = optimized(lir);
    let dr = text_of(&after, "driver");
    assert(!dr.contains("call.i64 @loop_helper"), dr.as_str());
    let mut e0 = leval::Eval::new(&before);
    let mut e1 = leval::Eval::new(&after);
    let args: [u64; 1] = [4];
    let r0 = e0.run(before.find_symbol("drive"), args[0..1]);
    let r1 = e1.run(after.find_symbol("drive"), args[0..1]);
    assert_eq(r0.kind, leval::EV_OK);
    assert_eq(r1.kind, leval::EV_OK);
    assert_eq(r1.value, r0.value);
}

// A compact multi-caller warm-leaf helper just past `SPEED.warm` inlines inside a warm loop via the
// hot-loop bonus while staying out-of-line at a non-loop call site.
@test
fn r3_6a_warm_leaf_helper_inlines_in_loop_not_outside() {
    let lir = M"(lir ptr 8
sym @leaf_helper fn global
sym @in_loop fn global noinline
sym @out_loop fn global noinline
sym @drive fn global
fn @leaf_helper
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = load.i64 v0 align 3
  v3 = load.i64 v0+8 align 3
  v4 = load.i64 v0+16 align 3
  v5 = load.i64 v0+24 align 3
  v6 = add.i64 v2, v1
  v7 = xor.i64 v6, v3
  v8 = add.i64 v7, v4
  v9 = xor.i64 v8, v5
  v10 = add.i64 v9, v2
  v11 = xor.i64 v10, v3
  v12 = add.i64 v11, v4
  v13 = xor.i64 v12, v5
  v14 = add.i64 v13, v1
  v15 = xor.i64 v14, v2
  v16 = add.i64 v15, v3
  v17 = xor.i64 v16, v4
  v18 = add.i64 v17, v5
  v19 = xor.i64 v18, v1
  v20 = add.i64 v19, v2
  v21 = xor.i64 v20, v3
  v22 = add.i64 v21, v4
  v23 = xor.i64 v22, v5
  v24 = add.i64 v23, v1
  v25 = xor.i64 v24, v2
  v26 = add.i64 v25, v3
  v27 = xor.i64 v26, v4
  v28 = add.i64 v27, v5
  v29 = add.i64 v28, v1
  v30 = xor.i64 v29, v2
  v31 = add.i64 v30, v3
  v32 = xor.i64 v31, v4
  v33 = add.i64 v32, v5
  v34 = add.i64 v33, v1
  v35 = xor.i64 v34, v2
  v36 = add.i64 v35, v3
  v37 = xor.i64 v36, v4
  v38 = add.i64 v37, v5
  v39 = add.i64 v38, v1
  v40 = xor.i64 v39, v2
  v41 = add.i64 v40, v3
  v42 = xor.i64 v41, v4
  v43 = add.i64 v42, v5
  store v43, v0 align 3
  ret v43
fn @in_loop
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jmp b1(v2, v1)
b1(v4: i64, v5: i64):
  v6 = icmp.ult v4, v1
  br v6, b2, b3
b2:
  v7 = call.i64 @leaf_helper(v0, v5) : (ptr, i64) -> i64
  v8 = add.i64 v4, v3
  jmp b1(v8, v7)
b3:
  ret v5
fn @out_loop
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = call.i64 @leaf_helper(v0, v1) : (ptr, i64) -> i64
  ret v2
fn @drive
  sig (i64) -> i64
  slot s0 size 32 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 2
  v3 = iconst.i64 4
  v4 = iconst.i64 6
  v5 = iconst.i64 8
  store v2, v1 align 3
  store v3, v1+8 align 3
  store v4, v1+16 align 3
  store v5, v1+24 align 3
  v6 = call.i64 @in_loop(v1, v0) : (ptr, i64) -> i64
  v7 = call.i64 @out_loop(v1, v6) : (ptr, i64) -> i64
  ret v7
)";
    let (before, after) = optimized(lir);
    let ilp = text_of(&after, "in_loop");
    let olp = text_of(&after, "out_loop");
    assert(!ilp.contains("call.i64 @leaf_helper"), ilp.as_str());
    assert(olp.contains("call.i64 @leaf_helper"), olp.as_str());
    let mut e0 = leval::Eval::new(&before);
    let mut e1 = leval::Eval::new(&after);
    let args: [u64; 1] = [5];
    let r0 = e0.run(before.find_symbol("drive"), args[0..1]);
    let r1 = e1.run(after.find_symbol("drive"), args[0..1]);
    assert_eq(r0.kind, leval::EV_OK);
    assert_eq(r1.kind, leval::EV_OK);
    assert_eq(r1.value, r0.value);
}

// A compact callee whose unmarked cold blocks are only reachable through a `BLOCK_UNLIKELY` block
// (as in a pre-rotation snapshot before the final `estimate` pass, e.g. `terms__gcd_u64`) still counts
// only its warm-reachable instructions in `il::small`.
@test
fn r3_6a_unpropagated_rare_blocks_do_not_block_small_inlining() {
    let lir = M"(lir ptr 8
sym @helper_with_rare fn global
fn @helper_with_rare
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.eq v0, v2
  br v3, b1, b3
b1: unlikely
  v4 = add.i64 v0, v1
  jmp b2(v4)
b2(v5: i64):
  v6 = add.i64 v5, v1
  v7 = xor.i64 v6, v1
  v8 = add.i64 v7, v1
  v9 = xor.i64 v8, v1
  v10 = add.i64 v9, v1
  v11 = xor.i64 v10, v1
  v12 = add.i64 v11, v1
  v13 = xor.i64 v12, v1
  v14 = add.i64 v13, v1
  v15 = xor.i64 v14, v1
  v16 = add.i64 v15, v1
  v17 = xor.i64 v16, v1
  v18 = add.i64 v17, v1
  v19 = xor.i64 v18, v1
  v20 = add.i64 v19, v1
  v21 = xor.i64 v20, v1
  v22 = add.i64 v21, v1
  v23 = xor.i64 v22, v1
  v24 = add.i64 v23, v1
  v25 = xor.i64 v24, v1
  v26 = add.i64 v25, v1
  v27 = xor.i64 v26, v1
  v28 = add.i64 v27, v1
  v29 = xor.i64 v28, v1
  v30 = add.i64 v29, v1
  v31 = xor.i64 v30, v1
  v32 = add.i64 v31, v1
  v33 = xor.i64 v32, v1
  v34 = add.i64 v33, v1
  v35 = xor.i64 v34, v1
  v36 = add.i64 v35, v1
  v37 = xor.i64 v36, v1
  v38 = add.i64 v37, v1
  v39 = xor.i64 v38, v1
  v40 = add.i64 v39, v1
  ret v40
b3:
  v41 = add.i64 v0, v1
  ret v41
)";
    let mut err = String::new();
    let pk = lparse::parse(lir, &mut err).unwrap();
    let b = &pk.bodies[pk.syms[pk.find_symbol("helper_with_rare") as usize].def as usize];
    assert(il::small(b, il::SPEED));
}

// Inlining a callee unconditionally in block 0 transfers its `Body.ranges` and `Body.bools` to matching
// caller entry parameters so subsequent checks in the caller fold too.
@test
fn inliner_preserves_callee_entry_ranges_and_bools() {
    let lir = M"(lir ptr 8
sym @leaf fn local
sym @caller fn global noinline
fn @leaf
  sig (i64, i8) -> i64
  bool p1
  range p0 u 0 7
b0(v0: i64, v1: i8):
  v2 = zext.i64 v1
  v3 = add.i64 v0, v2
  ret v3
fn @caller
  sig (i64, i8) -> i64
b0(v0: i64, v1: i8):
  v2 = call.i64 @leaf(v0, v1) : (i64, i8) -> i64
  v3 = iconst.i64 10
  v4 = icmp.ult v0, v3
  v5 = iconst.i8 2
  v6 = icmp.ult v1, v5
  v7 = and.i8 v4, v6
  v8 = zext.i64 v7
  v9 = add.i64 v2, v8
  ret v9
)";
    let (before, after) = optimized(lir);
    let tc = text_of(&after, "caller");
    assert(!tc.contains("icmp.ult"), tc.as_str());
    let a: []u64 = [5, 1];
    same_result(&before, &after, "caller", a, 7);
}

// `Sym.pkg_internal` enables `IL_SOLE` on a global-linkage helper (like `pub(package)` or a generic
// instance in an executable build) and `internalize_and_prune` prunes unreachable `pkg_internal`
// functions and localizes live single-part `pkg_internal` functions while preserving `@used` and
// non-`pkg_internal` symbols.
@test
fn pkg_internal_sole_and_pruning() {
    let lir = M"(lir ptr 8
sym @helper fn global
sym @dead_helper fn global
sym @live_other fn global noinline
sym @kept_export fn global
sym @main fn global
fn @helper
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = load.i64 v0 align 3
  v3 = load.i64 v0+8 align 3
  v4 = load.i64 v0+16 align 3
  v5 = load.i64 v0+24 align 3
  v6 = add.i64 v2, v1
  v7 = xor.i64 v6, v3
  v8 = add.i64 v7, v4
  v9 = xor.i64 v8, v5
  v10 = add.i64 v9, v2
  v11 = xor.i64 v10, v3
  v12 = add.i64 v11, v4
  v13 = xor.i64 v12, v5
  v14 = add.i64 v13, v1
  v15 = xor.i64 v14, v2
  v16 = add.i64 v15, v3
  v17 = xor.i64 v16, v4
  v18 = add.i64 v17, v5
  v19 = xor.i64 v18, v1
  v20 = add.i64 v19, v2
  v21 = xor.i64 v20, v3
  v22 = add.i64 v21, v4
  v23 = xor.i64 v22, v5
  v24 = add.i64 v23, v1
  v25 = xor.i64 v24, v2
  v26 = add.i64 v25, v3
  v27 = xor.i64 v26, v4
  v28 = add.i64 v27, v5
  v29 = add.i64 v28, v1
  v30 = xor.i64 v29, v2
  v31 = add.i64 v30, v3
  v32 = xor.i64 v31, v4
  v33 = add.i64 v32, v5
  v34 = add.i64 v33, v1
  v35 = xor.i64 v34, v2
  v36 = add.i64 v35, v3
  v37 = xor.i64 v36, v4
  v38 = add.i64 v37, v5
  v39 = add.i64 v38, v1
  v40 = xor.i64 v39, v2
  v41 = add.i64 v40, v3
  v42 = xor.i64 v41, v4
  v43 = add.i64 v42, v5
  store v43, v0 align 3
  ret v43
fn @dead_helper
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = add.i64 v0, v1
  ret v2
fn @live_other
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 3
  v2 = add.i64 v0, v1
  ret v2
fn @main
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = call.i64 @helper(v0, v1) : (ptr, i64) -> i64
  ret v2
fn @kept_export
  sig (i64) -> i64
b0(v0: i64):
  v1 = call.i64 @live_other(v0) : (i64) -> i64
  ret v1
)";
    let mut err = String::new();
    let mut pk = lparse::parse(lir, &mut err).unwrap();
    for s in 0..pk.syms.len() {
        pk.syms.index_mut(s).unit = 0;
    }
    let sh = pk.find_symbol("helper");
    let sd = pk.find_symbol("dead_helper");
    let sl = pk.find_symbol("live_other");
    let sk = pk.find_symbol("kept_export");
    pk.syms.index_mut(sh as usize).pkg_internal = true;
    pk.syms.index_mut(sd as usize).pkg_internal = true;
    pk.syms.index_mut(sl as usize).pkg_internal = true;
    pk.syms.index_mut(sk as usize).used = true;
    let none = Vector::<bool>::new();
    let bu = lu::Budgets { version_checks: u32::MAX };
    lrun::optimize(&mut pk, &none, lopt::Config { inline: il::SPEED, loops: bu });
    verified(&pk);
    let tm = text_of(&pk, "main");
    assert(!tm.contains("call.i64 @helper"), tm.as_str());
    let held_ref = Vector::<bool>::new();
    lopt::internalize_and_prune(&mut pk, &held_ref, false);
    // `helper` (now inlined into `main`) and `dead_helper` are dead: detached and localized.
    assert_eq(pk.syms[sh as usize].linkage, SL_LOCAL);
    assert_eq(pk.syms[sh as usize].unit, NONE);
    assert_eq(pk.syms[sd as usize].linkage, SL_LOCAL);
    assert_eq(pk.syms[sd as usize].unit, NONE);
    // `live_other` is live single-part `pkg_internal`: localized, unit kept.
    assert_eq(pk.syms[sl as usize].linkage, SL_LOCAL);
    assert_eq(pk.syms[sl as usize].unit, 0u32);
    // `kept_export` (`@used`) and `main` (not `pkg_internal`) stay global and live.
    assert_eq(pk.syms[sk as usize].linkage, SL_GLOBAL);
    assert_eq(pk.syms[sk as usize].unit, 0u32);
    let sm = pk.find_symbol("main");
    assert_eq(pk.syms[sm as usize].linkage, SL_GLOBAL);
    assert_eq(pk.syms[sm as usize].unit, 0u32);
}

// Post-opt `BodySum` summaries propagate refined callee purity, nonnull pointer returns (`RET_NONNULL`),
// and integer return ranges (`RET_RANGE`) bottom-up to callers so dead checks and redundant loads fold.
@test
fn post_opt_summaries_propagate_purity_nonnull_and_return_range() {
    let lir = M"(lir ptr 8
sym @gdata data global
sym @pure_after_opt fn global noinline
sym @ret_nonnull_fn fn global noinline
sym @ret_bounded_fn fn global noinline
sym @caller fn global noinline
sym @drive fn global
data @gdata size 8 align 3 bytes 0000000000000000
fn @pure_after_opt
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.ne v2, v2
  br v3, b1, b2
b1:
  store v1, v0 align 3
  jmp b2
b2:
  v4 = iconst.i64 5
  v5 = add.i64 v1, v4
  ret v5
fn @ret_nonnull_fn
  sig () -> ptr
b0:
  v0 = symaddr @gdata
  ret v0
fn @ret_bounded_fn
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 7
  v2 = and.i64 v0, v1
  v3 = iconst.i64 1
  v4 = add.i64 v2, v3
  ret v4
fn @caller
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 42
  store v2, v0 align 3
  v3 = call.i64 @pure_after_opt(v0, v1) : (ptr, i64) -> i64
  v4 = load.i64 v0 align 3
  v5 = call.ptr @ret_nonnull_fn() : () -> ptr
  v6 = iconst.ptr 0
  v7 = icmp.eq v5, v6
  v8 = zext.i64 v7
  v9 = call.i64 @ret_bounded_fn(v1) : (i64) -> i64
  v10 = iconst.i64 10
  v11 = icmp.slt v9, v10
  v12 = zext.i64 v11
  v13 = add.i64 v3, v4
  v14 = add.i64 v13, v8
  v15 = add.i64 v14, v12
  ret v15
fn @drive
  sig (i64) -> i64
  slot s0 size 8 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = call.i64 @caller(v1, v0) : (ptr, i64) -> i64
  ret v2
)";
    let (before, after) = optimized(lir);
    let tc = text_of(&after, "caller");
    // Dead store in `pure_after_opt` vanished -> `load.i64 v0` forwards 42 across the call.
    assert(!tc.contains("load.i64"), tc.as_str());
    // `ret_nonnull_fn` returns `symaddr @gdata` -> `icmp.eq v5, 0` folds to 0.
    assert(!tc.contains("icmp.eq"), tc.as_str());
    // `ret_bounded_fn` returns `[1, 8]` -> `icmp.slt v9, 10` folds to 1.
    assert(!tc.contains("icmp.slt"), tc.as_str());
    // Post-opt `Sym.fx` of `pure_after_opt` has no write/arg bits.
    let sp = after.find_symbol("pure_after_opt");
    assert((after.syms[sp as usize].fx & (FX_WRITE | FX_ARG)) == 0, "refined fx clears write/arg");
    let a: []u64 = [12];
    same_result(&before, &after, "drive", a, 60);
}

// Dead-Argument Elimination (DAE) drops parameters that have zero uses (including parameters whose
// only use vanishes during optimization) from `pkg_internal` functions whose address is never taken,
// while preserving parameters of address-taken (`symaddr`) and non-`pkg_internal` global functions.
@test
fn dead_argument_elimination_drops_unused_params_safely() {
    let lir = M"(lir ptr 8
sym @dae_pre fn global noinline
sym @dae_post fn global noinline
sym @addr_taken fn global noinline
sym @public_fn fn global noinline
sym @drive fn global
fn @dae_pre
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = add.i64 v0, v2
  ret v3
fn @dae_post
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = mul.i64 v1, v2
  v4 = add.i64 v0, v3
  ret v4
fn @addr_taken
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  ret v0
fn @public_fn
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  ret v0
fn @drive
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = call.i64 @dae_pre(v0, v1, v2) : (i64, i64, i64) -> i64
  v4 = call.i64 @dae_post(v3, v1) : (i64, i64) -> i64
  v5 = symaddr @addr_taken
  v6 = call.ind.i64 v5(v4, v1) : (i64, i64) -> i64
  v7 = call.i64 @public_fn(v6, v2) : (i64, i64) -> i64
  ret v7
)";
    let mut err = String::new();
    let before = lparse::parse(lir, &mut err).unwrap();
    let mut after = lparse::parse(lir, &mut err).unwrap();
    after.syms.index_mut(after.find_symbol("dae_pre") as usize).pkg_internal = true;
    after.syms.index_mut(after.find_symbol("dae_post") as usize).pkg_internal = true;
    after.syms.index_mut(after.find_symbol("addr_taken") as usize).pkg_internal = true;
    let none = Vector::<bool>::new();
    let bu = lu::Budgets { version_checks: u32::MAX };
    lrun::optimize(&mut after, &none, lopt::Config { inline: il::SPEED, loops: bu });
    verified(&after);
    assert(text_of(&after, "dae_pre").contains("sig (i64, i64) -> i64"), text_of(&after, "dae_pre").as_str());
    assert(text_of(&after, "dae_post").contains("sig (i64) -> i64"), text_of(&after, "dae_post").as_str());
    assert(text_of(&after, "addr_taken").contains("sig (i64, i64) -> i64"), text_of(&after, "addr_taken").as_str());
    assert(text_of(&after, "public_fn").contains("sig (i64, i64) -> i64"), text_of(&after, "public_fn").as_str());
    let args: []u64 = [10, 99, 7];
    same_result(&before, &after, "drive", args, 17);
}

// Regression: when an `own` body inlines a non-`own` wrapper that calls a non-`own` `noinline` leaf
// with a dead parameter, DAE must NOT strip the leaf's parameter (a clean build and a TUC-replayed
// build where the `own` unit emits the post-inlining call into `held.emit_refs` must agree on the
// leaf's signature). Meanwhile, a purely non-`own` transitive dead-arg chain still collapses.
@test
fn dead_argument_elimination_matches_tuc_after_inlining_into_own() {
    let lir = M"(lir ptr 8
sym @leaf fn global noinline
sym @wrap fn global
sym @own_caller fn global noinline
sym @deep fn global noinline
sym @mid fn global noinline
sym @drive_chain fn global
fn @leaf
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = add.i64 v0, v2
  ret v3
fn @wrap
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = call.i64 @leaf(v0, v1, v2) : (i64, i64, i64) -> i64
  ret v3
fn @own_caller
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = call.i64 @wrap(v0, v1, v2) : (i64, i64, i64) -> i64
  ret v3
fn @deep
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = add.i64 v0, v2
  ret v3
fn @mid
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = call.i64 @deep(v0, v1, v2) : (i64, i64, i64) -> i64
  ret v3
fn @drive_chain
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = call.i64 @mid(v0, v1, v2) : (i64, i64, i64) -> i64
  ret v3
)";
    let mut err = String::new();
    let before = lparse::parse(lir, &mut err).unwrap();
    let mut clean = lparse::parse(lir, &mut err).unwrap();
    clean.syms.index_mut(clean.find_symbol("leaf") as usize).pkg_internal = true;
    clean.syms.index_mut(clean.find_symbol("wrap") as usize).pkg_internal = true;
    clean.syms.index_mut(clean.find_symbol("own_caller") as usize).own = true;
    clean.syms.index_mut(clean.find_symbol("deep") as usize).pkg_internal = true;
    clean.syms.index_mut(clean.find_symbol("mid") as usize).pkg_internal = true;
    let none = Vector::<bool>::new();
    let bu = lu::Budgets { version_checks: u32::MAX };
    lrun::optimize(&mut clean, &none, lopt::Config { inline: il::SPEED, loops: bu });
    verified(&clean);
    assert(text_of(&clean, "leaf").contains("sig (i64, i64, i64) -> i64"), text_of(&clean, "leaf").as_str());
    assert(
        text_of(&clean, "own_caller").contains("call.i64 @leaf(") && text_of(&clean, "own_caller").contains(
            ": (i64, i64, i64) -> i64",
        ),
        text_of(&clean, "own_caller").as_str(),
    );
    assert(text_of(&clean, "deep").contains("sig (i64, i64) -> i64"), text_of(&clean, "deep").as_str());
    assert(text_of(&clean, "mid").contains("sig (i64, i64) -> i64"), text_of(&clean, "mid").as_str());
    let args: []u64 = [10, 99, 7];
    same_result(&before, &clean, "own_caller", args, 17);
    same_result(&before, &clean, "drive_chain", args, 17);
}

// Relaxed `IL_SOLE` inlines a sole-caller `pkg_internal` helper called in a warm non-entry block of a
// large caller (`!c_small`, e.g. after a guard branch in `b0`, matching `sort_pdq` -> `sort_partition_by`).
@test
fn relaxed_sole_inlines_warm_non_entry_into_large_caller() {
    let lir = M"(lir ptr 8
sym @partition fn global
sym @pdq fn global noinline
fn @partition
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = load.i64 v0 align 3
  v3 = load.i64 v0+8 align 3
  v4 = load.i64 v0+16 align 3
  v5 = load.i64 v0+24 align 3
  v6 = add.i64 v2, v1
  v7 = xor.i64 v6, v3
  v8 = add.i64 v7, v4
  v9 = xor.i64 v8, v5
  v10 = add.i64 v9, v2
  v11 = xor.i64 v10, v3
  v12 = add.i64 v11, v4
  v13 = xor.i64 v12, v5
  v14 = add.i64 v13, v1
  v15 = xor.i64 v14, v2
  v16 = add.i64 v15, v3
  v17 = xor.i64 v16, v4
  v18 = add.i64 v17, v5
  v19 = xor.i64 v18, v1
  v20 = add.i64 v19, v2
  v21 = xor.i64 v20, v3
  v22 = add.i64 v21, v4
  v23 = xor.i64 v22, v5
  v24 = add.i64 v23, v1
  v25 = xor.i64 v24, v2
  v26 = add.i64 v25, v3
  v27 = xor.i64 v26, v4
  v28 = add.i64 v27, v5
  v29 = add.i64 v28, v1
  v30 = xor.i64 v29, v2
  v31 = add.i64 v30, v3
  v32 = xor.i64 v31, v4
  v33 = add.i64 v32, v5
  v34 = add.i64 v33, v1
  v35 = xor.i64 v34, v2
  v36 = add.i64 v35, v3
  v37 = xor.i64 v36, v4
  v38 = add.i64 v37, v5
  v39 = add.i64 v38, v1
  v40 = xor.i64 v39, v2
  v41 = add.i64 v40, v3
  v42 = xor.i64 v41, v4
  v43 = add.i64 v42, v5
  store v43, v0 align 3
  ret v43
fn @pdq
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = load.i64 v0 align 3
  v4 = load.i64 v0+8 align 3
  v5 = add.i64 v3, v4
  v6 = xor.i64 v5, v1
  v7 = add.i64 v6, v3
  v8 = xor.i64 v7, v4
  v9 = add.i64 v8, v1
  v10 = xor.i64 v9, v3
  v11 = add.i64 v10, v4
  v12 = xor.i64 v11, v1
  v13 = add.i64 v12, v3
  v14 = xor.i64 v13, v4
  v15 = add.i64 v14, v1
  v16 = xor.i64 v15, v3
  v17 = add.i64 v16, v4
  v18 = add.i64 v17, v1
  v19 = xor.i64 v18, v3
  v20 = add.i64 v19, v4
  v21 = add.i64 v20, v1
  v22 = xor.i64 v21, v3
  v23 = add.i64 v22, v4
  v24 = add.i64 v23, v1
  v25 = xor.i64 v24, v3
  v26 = add.i64 v25, v4
  v27 = add.i64 v26, v1
  v28 = xor.i64 v27, v3
  v29 = add.i64 v28, v4
  v30 = add.i64 v29, v1
  v31 = xor.i64 v30, v3
  v32 = add.i64 v31, v4
  v33 = add.i64 v32, v1
  v34 = xor.i64 v33, v3
  v35 = add.i64 v34, v4
  v36 = add.i64 v35, v1
  v37 = xor.i64 v36, v3
  v38 = add.i64 v37, v4
  v39 = add.i64 v38, v1
  v40 = xor.i64 v39, v3
  v41 = add.i64 v40, v4
  v42 = add.i64 v41, v1
  v43 = xor.i64 v42, v3
  v44 = add.i64 v43, v4
  v45 = add.i64 v44, v1
  v46 = xor.i64 v45, v3
  v47 = add.i64 v46, v4
  v48 = add.i64 v47, v1
  v49 = icmp.eq v1, v2
  br v49, b2, b1
b1:
  v50 = call.i64 @partition(v0, v48) : (ptr, i64) -> i64
  ret v50
b2:
  ret v48
)";
    let mut err = String::new();
    let mut pk = lparse::parse(lir, &mut err).unwrap();
    pk.syms.index_mut(pk.find_symbol("partition") as usize).pkg_internal = true;
    let none = Vector::<bool>::new();
    let bu = lu::Budgets { version_checks: u32::MAX };
    lrun::optimize(&mut pk, &none, lopt::Config { inline: il::SPEED, loops: bu });
    verified(&pk);
    let tp = text_of(&pk, "pdq");
    assert(!tp.contains("call.i64 @partition"), tp.as_str());
}

// Tarjan SCC + size-guided `levels()` orders smaller inlinable bodies below larger callers inside a
// mutual-recursion SCC regardless of alphabetical symbol order: `z_large` inlines `a_small` even though
// `"a_small" < "z_large"`.
@test
fn mutual_recursion_scc_inlines_smaller_callee_into_larger_caller() {
    let lir = M"(lir ptr 8
sym @a_small fn local
sym @z_large fn global
fn @a_small
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = sub.i64 v0, v2
  v4 = add.i64 v1, v2
  v5 = call.i64 @z_large(v3, v4) : (i64, i64) -> i64
  ret v5
fn @z_large
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 3
  v4 = iconst.i64 5
  v5 = iconst.i64 7
  v6 = icmp.sle v0, v2
  br v6, b1, b2
b1:
  ret v1
b2:
  v7 = xor.i64 v1, v3
  v8 = add.i64 v7, v4
  v9 = xor.i64 v8, v5
  v10 = add.i64 v9, v0
  v11 = xor.i64 v10, v3
  v12 = add.i64 v11, v4
  v13 = xor.i64 v12, v5
  v14 = add.i64 v13, v0
  v15 = xor.i64 v14, v3
  v16 = add.i64 v15, v4
  v17 = xor.i64 v16, v5
  v18 = add.i64 v17, v0
  v19 = xor.i64 v18, v3
  v20 = add.i64 v19, v4
  v21 = xor.i64 v20, v5
  v22 = add.i64 v21, v0
  v23 = xor.i64 v22, v3
  v24 = add.i64 v23, v4
  v25 = xor.i64 v24, v5
  v26 = add.i64 v25, v0
  v27 = xor.i64 v26, v3
  v28 = add.i64 v27, v4
  v29 = xor.i64 v28, v5
  v30 = add.i64 v29, v0
  v31 = xor.i64 v30, v3
  v32 = add.i64 v31, v4
  v33 = xor.i64 v32, v5
  v34 = add.i64 v33, v0
  v35 = xor.i64 v34, v3
  v36 = add.i64 v35, v4
  v37 = xor.i64 v36, v5
  v38 = add.i64 v37, v0
  v39 = call.i64 @a_small(v0, v38) : (i64, i64) -> i64
  ret v39
)";
    let (before, after) = optimized(lir);
    let tz = text_of(&after, "z_large");
    assert(!tz.contains("call.i64 @a_small"), tz.as_str());
    let mut e0 = leval::Eval::new(&before);
    let mut e1 = leval::Eval::new(&after);
    let args: [u64; 2] = [4, 11];
    let r0 = e0.run(before.find_symbol("z_large"), args[0..2]);
    let r1 = e1.run(after.find_symbol("z_large"), args[0..2]);
    assert_eq(r0.kind, leval::EV_OK);
    assert_eq(r1.kind, leval::EV_OK);
    assert_eq(r1.value, r0.value);
}

// `RET_BOOL` propagates `SIG_BOOL` onto both the callee's return flags and direct `O_CALL` sites.
@test
fn ret_bool_propagates_sig_bool_to_callee_and_call_sites() {
    let lir = M"(lir ptr 8
sym @is_even fn global noinline
sym @caller fn global
fn @is_even
  sig (i64) -> i8
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = and.i64 v0, v1
  v3 = iconst.i64 0
  v4 = icmp.eq v2, v3
  ret v4
fn @caller
  sig (i64) -> i8
b0(v0: i64):
  v1 = call.i8 @is_even(v0) : (i64) -> i8
  ret v1
)";
    let (_, after) = optimized(lir);
    verified(&after);
    let eb = &after.bodies[after.syms[after.find_symbol("is_even") as usize].def as usize];
    assert((eb.pool[eb.sig as usize + 2] & SIG_BOOL) != 0, "callee sig has SIG_BOOL");
    let cb = &after.bodies[after.syms[after.find_symbol("caller") as usize].def as usize];
    let mut call_bool = false;
    for i in 0..cb.insts.len() {
        let t = cb.insts[i];
        if t.op == O_CALL && (cb.pool[t.b as usize + 2] & SIG_BOOL) != 0 {
            call_bool = true;
        }
    }
    assert(call_bool, "direct call site stamped with SIG_BOOL");
}

// `BodySum` keeps `RET_RANGE` (`ret_lo`/`ret_hi`) and `RET_REL`/`RET_REL2` (`rel0`/`rel1`) in separate
// fields so a callee with both a proved return range and return-to-parameter relations folds all three
// caller checks simultaneously without clobbering.
@test
fn bodysum_ret_range_and_ret_rel_coexist() {
    let lir = M"(lir ptr 8
sym @clamp_both fn local noinline
sym @caller fn global
fn @clamp_both
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.ult v0, v1
  v3 = select.i64 v2, v0, v1
  v4 = iconst.i64 50
  v5 = icmp.ult v3, v4
  v6 = select.i64 v5, v3, v4
  ret v6
fn @caller
  sig (i64, i64) -> i8
b0(v0: i64, v1: i64):
  v2 = call.i64 @clamp_both(v0, v1) : (i64, i64) -> i64
  v3 = iconst.i64 100
  v4 = icmp.slt v2, v3
  v5 = icmp.ule v2, v0
  v6 = icmp.ule v2, v1
  v7 = and.i8 v4, v5
  v8 = and.i8 v7, v6
  ret v8
)";
    let mut err = String::new();
    let mut pk = lparse::parse(lir, &mut err).unwrap();
    let s_b = pk.find_symbol("clamp_both");
    let bd = pk.syms[s_b as usize].def as usize;
    // Seed BOTH proved `RET_RANGE_PARAM` `[0, 50]` AND two `REL_RET_PARAM` relations (`r <=u v0`, `r <=u v1`).
    pk.bodies.index_mut(bd).ranges.push(RET_RANGE_PARAM << 1 | 1u64);
    pk.bodies.index_mut(bd).ranges.push(0u64);
    pk.bodies.index_mut(bd).ranges.push(50u64);
    pk.bodies.index_mut(bd).rels.push(REL_RET_PARAM << 36 | 0u64 << 12 | REL_LE);
    pk.bodies.index_mut(bd).rels.push(REL_RET_PARAM << 36 | 1u64 << 12 | REL_LE);
    let sealed = Vector::<bool>::new();
    lrun::optimize(
        &mut pk,
        &sealed,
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
            jobs: 1,
        },
    );
    verified(&pk);
    let s_c = pk.find_symbol("caller");
    let c_after = &pk.bodies[pk.syms[s_c as usize].def as usize];
    let mut has_icmp = false;
    for i in 0..c_after.insts.len() {
        if c_after.insts[i].op == O_ICMP {
            has_icmp = true;
        }
    }
    assert(!has_icmp, "both RET_RANGE and RET_REL/RET_REL2 fold caller's comparisons");
}

@test
fn top_down_scalar_and_nonnull_arg_propagation() {
    let lir = M"(lir ptr 8
sym @helper fn local noinline
sym @exported fn global noinline
sym @drive fn global
fn @helper
  sig (i64, ptr) -> i64
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 100
  v3 = icmp.ult v0, v2
  br v3, b1, b4
b1:
  v4 = iconst.i64 0
  v5 = inttoptr.ptr v4
  v6 = icmp.ne v1, v5
  br v6, b2, b3
b2:
  v7 = load.i64 v1 align 8
  v8 = add.i64 v7, v0
  ret v8
b3:
  v9 = iconst.i64 999
  ret v9
b4:
  v10 = iconst.i64 777
  ret v10
fn @exported
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 100
  v2 = icmp.ult v0, v1
  br v2, b1, b2
b1:
  ret v0
b2:
  v3 = iconst.i64 777
  ret v3
fn @drive
  sig (i64) -> i64
  slot s0 size 8 align 8
b0(v0: i64):
  v1 = slotaddr s0
  store v0, v1 align 8
  v2 = iconst.i64 5
  v3 = iconst.i64 20
  v4 = iconst.i64 0
  v5 = icmp.eq v0, v4
  br v5, b1, b2
b1:
  v6 = call.i64 @helper(v2, v1) : (i64, ptr) -> i64
  v7 = call.i64 @exported(v2) : (i64) -> i64
  v8 = add.i64 v6, v7
  ret v8
b2:
  v9 = call.i64 @helper(v3, v1) : (i64, ptr) -> i64
  ret v9
)";
    let (before, after) = optimized(lir);
    verified(&after);
    let th = text_of(&after, "helper");
    // Top-down propagation proves v0 in [5, 20] (< 100) and v1 non-null across all callers of local @helper.
    assert(!th.contains("777"), th.as_str());
    assert(!th.contains("999"), th.as_str());
    // Global @exported must NOT be specialized by internal call sites.
    let te = text_of(&after, "exported");
    assert(te.contains("777"), te.as_str());
    let a0: []u64 = [0];
    let a1: []u64 = [42];
    same_result(&before, &after, "drive", a0, 10);
    same_result(&before, &after, "drive", a1, 62);
}

@test
fn top_down_pre_rare_skips_speed_unroll_on_cold_callee() {
    let lir = M"(lir ptr 8
sym @cold_loop fn local noinline
sym @warm_loop fn local noinline
sym @drive fn global
fn @cold_loop
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = iconst.i64 0
  jmp b1(v1, v1)
b1(v2: i64, v3: i64):
  v4 = iconst.i64 8
  v5 = icmp.ult v2, v4
  br v5, b2, b3
b2:
  v6 = ptradd v0, v2 * 8
  v7 = load.i64 v6 align 8
  v8 = add.i64 v3, v7
  v9 = iconst.i64 1
  v10 = add.i64 v2, v9
  jmp b1(v10, v8)
b3:
  ret v3
fn @warm_loop
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = iconst.i64 0
  jmp b1(v1, v1)
b1(v2: i64, v3: i64):
  v4 = iconst.i64 8
  v5 = icmp.ult v2, v4
  br v5, b2, b3
b2:
  v6 = ptradd v0, v2 * 8
  v7 = load.i64 v6 align 8
  v8 = add.i64 v3, v7
  v9 = iconst.i64 1
  v10 = add.i64 v2, v9
  jmp b1(v10, v8)
b3:
  ret v3
fn @drive
  sig (i64, ptr) -> i64
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 0
  v3 = icmp.eq v0, v2
  br v3, b1, b2
b1: cold
  v4 = call.i64 @cold_loop(v1) : (ptr) -> i64
  ret v4
b2:
  v5 = call.i64 @warm_loop(v1) : (ptr) -> i64
  ret v5
)";
    let (_, after) = optimized_loops(
        lir,
        0,
        false,
        lu::Budgets {
            peel: 64,
            partial: 0,
            version: 0,
            version_checks: 0,
            unswitch: 0,
            rotate: 0,
            vector: 0,
            interleave: 0,
            fin: 0,
        },
    );
    verified(&after);
    let tc = text_of(&after, "cold_loop");
    let tw = text_of(&after, "warm_loop");
    // Cold-only callee skips full peeling/unrolling (keeps its loop back-edge); warm callee peels completely.
    assert(tc.contains("icmp.ult"), tc.as_str());
    assert(!tw.contains("icmp.ult"), tw.as_str());
}

@test
fn inlined_non_entry_callee_ranges_fold_caller_check() {
    let lir = M"(lir ptr 8
sym @bounded_step fn local always
sym @drive fn global
fn @bounded_step
  sig (i64) -> i64
  range p0 u 0 50
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = add.i64 v0, v1
  ret v2
fn @drive
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.ne v0, v2
  br v3, b1, b4
b1:
  v4 = call.i64 @bounded_step(v1) : (i64) -> i64
  v5 = iconst.i64 100
  v6 = icmp.ult v1, v5
  br v6, b2, b3
b2:
  ret v4
b3:
  v7 = iconst.i64 999
  ret v7
b4:
  ret v2
)";
    let (before, after) = optimized(lir);
    verified(&after);
    let td = text_of(&after, "drive");
    // Non-entry call site in `b1` emits `O_ASSUME(v1 <= 50)`, folding `v1 < 100` and eliminating `999`.
    assert(!td.contains("999"), td.as_str());
    let a0: []u64 = [1, 10];
    let a1: []u64 = [0, 200];
    same_result(&before, &after, "drive", a0, 11);
    same_result(&before, &after, "drive", a1, 0);
}

// Top-down argument fact propagation must agree between a clean build and a TUC-replayed build
// where `own` unit 0 is replayed via `lhold`: direct calls from `own` disqualify their non-`own`
// callee in both builds, while a non-`own` leaf reached only through an inlined non-`own` wrapper
// stays eligible in both builds even though it appears in `held.emit_refs`.
@test
fn top_down_arg_prop_matches_tuc_replay() {
    let lir_clean = M"(lir ptr 8
sym @direct_callee fn global noinline
sym @indirect_leaf fn global noinline
sym @mid_wrap fn global
sym @own_caller fn global noinline
fn @direct_callee
  sig (i64, ptr) -> i64
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 100
  v3 = icmp.uge v0, v2
  br v3, b1, b2
b1:
  v4 = iconst.i64 777
  ret v4
b2:
  v5 = iconst.ptr 0
  v6 = icmp.eq v1, v5
  br v6, b3, b4
b3:
  v7 = iconst.i64 999
  ret v7
b4:
  v8 = load.i64 v1 align 3
  v9 = add.i64 v0, v8
  ret v9
fn @indirect_leaf
  sig (i64, ptr) -> i64
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 100
  v3 = icmp.uge v0, v2
  br v3, b1, b2
b1:
  v4 = iconst.i64 777
  ret v4
b2:
  v5 = iconst.ptr 0
  v6 = icmp.eq v1, v5
  br v6, b3, b4
b3:
  v7 = iconst.i64 999
  ret v7
b4:
  v8 = load.i64 v1 align 3
  v9 = add.i64 v0, v8
  ret v9
fn @mid_wrap
  sig (i64) -> i64
  slot s0 size 8 align 3
b0(v0: i64):
  v1 = slotaddr s0
  store v0, v1 align 3
  v2 = iconst.i64 5
  v3 = iconst.i64 20
  v4 = iconst.i64 0
  v5 = icmp.eq v0, v4
  br v5, b1, b2
b1:
  v6 = call.i64 @indirect_leaf(v2, v1) : (i64, ptr) -> i64
  ret v6
b2:
  v7 = call.i64 @indirect_leaf(v3, v1) : (i64, ptr) -> i64
  ret v7
fn @own_caller
  sig (i64) -> i64
  slot s0 size 8 align 3
b0(v0: i64):
  v1 = slotaddr s0
  store v0, v1 align 3
  v2 = iconst.i64 10
  v3 = call.i64 @direct_callee(v2, v1) : (i64, ptr) -> i64
  v4 = call.i64 @mid_wrap(v0) : (i64) -> i64
  v5 = add.i64 v3, v4
  ret v5
)";
    let mut err = String::new();
    let mut clean = lparse::parse(lir_clean, &mut err).unwrap();
    clean.syms.index_mut(clean.find_symbol("direct_callee") as usize).pkg_internal = true;
    clean.syms.index_mut(clean.find_symbol("indirect_leaf") as usize).pkg_internal = true;
    clean.syms.index_mut(clean.find_symbol("mid_wrap") as usize).pkg_internal = true;
    let s_own = clean.find_symbol("own_caller") as usize;
    clean.syms.index_mut(s_own).unit = 0;
    clean.syms.index_mut(s_own).own = true;
    let sealed = Vector::<bool>::new();
    let cf = lopt::Config { inline: il::SPEED, loops: lu::Budgets { version_checks: u32::MAX }, jobs: 1 };
    let mut r0 = lrun::Run::new(&mut clean, &sealed, cf);
    for k in 0..r0.order.len() {
        r0.job(r0.order[k]);
    }
    r0.finish(&mut clean);
    verified(&clean);
    let mut want = Vector::<bool>::new();
    want.push(true);
    let us = lhold::units(&clean, &want);
    let no_dead = Vector::<bool>::new();
    let mut held0 = lhold::record(&mut clean, &mut r0, &us, &no_dead, 0);
    let mut w = Writer::new();
    held0.write(&clean, &mut w);
    held0.restore(&mut clean);
    let clean_direct = text_of(&clean, "direct_callee");
    let clean_leaf = text_of(&clean, "indirect_leaf");
    // Direct callee of `own` stays unspecialized (matches TUC); indirect non-`own` leaf folds both checks.
    assert(clean_direct.contains("777") && clean_direct.contains("999"), clean_direct.as_str());
    assert(!clean_leaf.contains("777") && !clean_leaf.contains("999"), clean_leaf.as_str());

    let lir_inc = M"(lir ptr 8
sym @direct_callee fn global noinline
sym @indirect_leaf fn global noinline
sym @mid_wrap fn global
sym @own_caller fn global noinline
fn @direct_callee
  sig (i64, ptr) -> i64
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 100
  v3 = icmp.uge v0, v2
  br v3, b1, b2
b1:
  v4 = iconst.i64 777
  ret v4
b2:
  v5 = iconst.ptr 0
  v6 = icmp.eq v1, v5
  br v6, b3, b4
b3:
  v7 = iconst.i64 999
  ret v7
b4:
  v8 = load.i64 v1 align 3
  v9 = add.i64 v0, v8
  ret v9
fn @indirect_leaf
  sig (i64, ptr) -> i64
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 100
  v3 = icmp.uge v0, v2
  br v3, b1, b2
b1:
  v4 = iconst.i64 777
  ret v4
b2:
  v5 = iconst.ptr 0
  v6 = icmp.eq v1, v5
  br v6, b3, b4
b3:
  v7 = iconst.i64 999
  ret v7
b4:
  v8 = load.i64 v1 align 3
  v9 = add.i64 v0, v8
  ret v9
fn @mid_wrap
  sig (i64) -> i64
  slot s0 size 8 align 3
b0(v0: i64):
  v1 = slotaddr s0
  store v0, v1 align 3
  v2 = iconst.i64 5
  v3 = iconst.i64 20
  v4 = iconst.i64 0
  v5 = icmp.eq v0, v4
  br v5, b1, b2
b1:
  v6 = call.i64 @indirect_leaf(v2, v1) : (i64, ptr) -> i64
  ret v6
b2:
  v7 = call.i64 @indirect_leaf(v3, v1) : (i64, ptr) -> i64
  ret v7
)";
    let mut inc = lparse::parse(lir_inc, &mut err).unwrap();
    inc.syms.index_mut(inc.find_symbol("direct_callee") as usize).pkg_internal = true;
    inc.syms.index_mut(inc.find_symbol("indirect_leaf") as usize).pkg_internal = true;
    inc.syms.index_mut(inc.find_symbol("mid_wrap") as usize).pkg_internal = true;
    let rec = lhold::read(&w.buf, 8, null).unwrap();
    lhold::add(&mut inc, 0, &rec);
    let mut r1 = lrun::Run::new(&mut inc, &sealed, cf);
    for k in 0..r1.order.len() {
        r1.job(r1.order[k]);
    }
    r1.finish(&mut inc);
    assert_eq(text_of(&inc, "direct_callee").as_str(), clean_direct.as_str());
    assert_eq(text_of(&inc, "indirect_leaf").as_str(), clean_leaf.as_str());
}

// Top-down `pre_rare_callees` must agree between a clean build and a TUC-replayed build: a non-`own`
// callee called from a cold block of an `own` caller cannot be marked `pre_rare` (the `own` caller
// is absent on TUC replay), while a non-`own` callee called only from cold non-`own` blocks stays
// `pre_rare` in both builds.
@test
fn top_down_pre_rare_matches_tuc_replay() {
    let lir_clean = M"(lir ptr 8
sym @from_own fn global noinline
sym @from_non_own fn global noinline
sym @own_cold fn global noinline
sym @non_own_cold fn global noinline
fn @from_own
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = iconst.i64 0
  jmp b1(v1, v1)
b1(v2: i64, v3: i64):
  v4 = iconst.i64 8
  v5 = icmp.ult v2, v4
  br v5, b2, b3
b2:
  v6 = ptradd v0, v2 * 8
  v7 = load.i64 v6 align 8
  v8 = add.i64 v3, v7
  v9 = iconst.i64 1
  v10 = add.i64 v2, v9
  jmp b1(v10, v8)
b3:
  ret v3
fn @from_non_own
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = iconst.i64 0
  jmp b1(v1, v1)
b1(v2: i64, v3: i64):
  v4 = iconst.i64 8
  v5 = icmp.ult v2, v4
  br v5, b2, b3
b2:
  v6 = ptradd v0, v2 * 8
  v7 = load.i64 v6 align 8
  v8 = add.i64 v3, v7
  v9 = iconst.i64 1
  v10 = add.i64 v2, v9
  jmp b1(v10, v8)
b3:
  ret v3
fn @own_cold
  sig (i64, ptr) -> i64
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 0
  v3 = icmp.eq v0, v2
  br v3, b1, b2
b1: cold
  v4 = call.i64 @from_own(v1) : (ptr) -> i64
  ret v4
b2:
  ret v2
fn @non_own_cold
  sig (i64, ptr) -> i64
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 0
  v3 = icmp.eq v0, v2
  br v3, b1, b2
b1: cold
  v4 = call.i64 @from_non_own(v1) : (ptr) -> i64
  ret v4
b2:
  ret v2
)";
    let mut err = String::new();
    let mut clean = lparse::parse(lir_clean, &mut err).unwrap();
    clean.syms.index_mut(clean.find_symbol("from_own") as usize).pkg_internal = true;
    clean.syms.index_mut(clean.find_symbol("from_non_own") as usize).pkg_internal = true;
    let s_own = clean.find_symbol("own_cold") as usize;
    clean.syms.index_mut(s_own).unit = 0;
    clean.syms.index_mut(s_own).own = true;
    let sealed = Vector::<bool>::new();
    let cf = lopt::Config {
        inline: il::SPEED,
        loops: lu::Budgets {
            peel: 64,
            partial: 0,
            version: 0,
            version_checks: 0,
            unswitch: 0,
            rotate: 0,
            vector: 0,
            interleave: 0,
            fin: 0,
        },
        jobs: 1,
    };
    let mut r0 = lrun::Run::new(&mut clean, &sealed, cf);
    for k in 0..r0.order.len() {
        r0.job(r0.order[k]);
    }
    r0.finish(&mut clean);
    verified(&clean);
    let mut want = Vector::<bool>::new();
    want.push(true);
    let us = lhold::units(&clean, &want);
    let no_dead = Vector::<bool>::new();
    let mut held0 = lhold::record(&mut clean, &mut r0, &us, &no_dead, 0);
    let mut w = Writer::new();
    held0.write(&clean, &mut w);
    held0.restore(&mut clean);
    let clean_from_own = text_of(&clean, "from_own");
    let clean_from_non_own = text_of(&clean, "from_non_own");
    assert(!clean_from_own.contains("icmp.ult"), clean_from_own.as_str());
    assert(clean_from_non_own.contains("icmp.ult"), clean_from_non_own.as_str());

    let lir_inc = M"(lir ptr 8
sym @from_own fn global noinline
sym @from_non_own fn global noinline
sym @own_cold fn global noinline
sym @non_own_cold fn global noinline
fn @from_own
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = iconst.i64 0
  jmp b1(v1, v1)
b1(v2: i64, v3: i64):
  v4 = iconst.i64 8
  v5 = icmp.ult v2, v4
  br v5, b2, b3
b2:
  v6 = ptradd v0, v2 * 8
  v7 = load.i64 v6 align 8
  v8 = add.i64 v3, v7
  v9 = iconst.i64 1
  v10 = add.i64 v2, v9
  jmp b1(v10, v8)
b3:
  ret v3
fn @from_non_own
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = iconst.i64 0
  jmp b1(v1, v1)
b1(v2: i64, v3: i64):
  v4 = iconst.i64 8
  v5 = icmp.ult v2, v4
  br v5, b2, b3
b2:
  v6 = ptradd v0, v2 * 8
  v7 = load.i64 v6 align 8
  v8 = add.i64 v3, v7
  v9 = iconst.i64 1
  v10 = add.i64 v2, v9
  jmp b1(v10, v8)
b3:
  ret v3
fn @non_own_cold
  sig (i64, ptr) -> i64
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 0
  v3 = icmp.eq v0, v2
  br v3, b1, b2
b1: cold
  v4 = call.i64 @from_non_own(v1) : (ptr) -> i64
  ret v4
b2:
  ret v2
)";
    let mut inc = lparse::parse(lir_inc, &mut err).unwrap();
    inc.syms.index_mut(inc.find_symbol("from_own") as usize).pkg_internal = true;
    inc.syms.index_mut(inc.find_symbol("from_non_own") as usize).pkg_internal = true;
    let rec = lhold::read(&w.buf, 8, null).unwrap();
    lhold::add(&mut inc, 0, &rec);
    let mut r1 = lrun::Run::new(&mut inc, &sealed, cf);
    for k in 0..r1.order.len() {
        r1.job(r1.order[k]);
    }
    r1.finish(&mut inc);
    assert_eq(text_of(&inc, "from_own").as_str(), clean_from_own.as_str());
    assert_eq(text_of(&inc, "from_non_own").as_str(), clean_from_non_own.as_str());
}
