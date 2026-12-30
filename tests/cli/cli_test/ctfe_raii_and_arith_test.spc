// CLI tests for CTFE, RAII/drops, ownership, and scalar arithmetic.
import tests::cli_harness as cli;
import tests::harness as h;
import driver_shim as shim;

// A `const fn` call whose arguments are constant runs at compile time and its value replaces it: an
// integer, a `bool`, a float, a `str`, a bare enum, or a struct, tuple struct or array of them
// (nested calls and a method of a literal too); a call whose evaluation fails stays a run-time call,
// and a folded call still may not move an owning constant.
const CONST_FOLD: str = M"(const fn square(x: i64) i64 { return x * x; }
const fn greet(n: u32) str<'static> { return if n > 1 { "many\t\u{e9}" } else { "one" }; }
const fn half(x: f64) f64 { return x / 2.0; }
const fn third(x: f32) f32 { return x / 3.0; }
const fn tri(n: u64) u64 { let mut s: u64 = 0; for i in 0..n + 1 { s += i; } return s; }
const fn even(n: u32) bool { return n % 2 == 0; }
const fn div(a: i32, b: i32) i32 { return a / b; }
fn add(a: i64, b: i64) i64 { return a + b; }
struct P { pub x: i32, pub y: f64, pub name: str<'static> }
struct Pair(u8, bool);
enum Color { Red = 3, Green = 7, Blue }
struct Wrap<T> { pub v: T, pub n: [u16; 3] }
const fn make(k: i32) P { return P { x: k * 2, y: 0.5, name: "pt" }; }
const fn pair() Pair { return Pair(9, true); }
const fn color(n: i32) Color { return if n > 0 { Color::Green } else { Color::Blue }; }
const fn table() [u32; 4] { let mut t: [u32; 4] = [0; 4]; for i in 0..4 { unsafe t[i] = (i * i) as u32; } return t; }
const fn wrap() Wrap<i64> { return Wrap::<i64> { v: -5, n: [1, 2, 3] }; }
fn main(argv: Vector<str>) i32 {
    let p = make(21);
    let q = pair();
    let c = color(1);
    let tb = table();
    let wr = wrap();
    if p.x != 42 || p.y != 0.5 || p.name.len() != 2 || q.0 != 9 || !q.1 || c != Color::Green || color(-1) != Color::Blue || tb[3] != 9 || wr.v != -5 || wr.n[2] != 3 {
        return 3;
    }
    let x = square(12);
    let g = greet(3);
    let h = half(5.0);
    let t = tri(100);
    let w = add(square(3), 4);
    let n = "abcd".len();
    if x != 144 || g.len() != 7 || h != 2.5 || third(1.0) != 1.0f32 / 3.0f32 || t != 5050 || w != 13 || n != 4 || !even(10) {
        return 1;
    }
    // Run-time arguments keep the call; a trapping evaluation keeps it too.
    if square(argv.len() as i64) != 1 {
        return 2;
    }
    if argv.len() > 5 {
        return div(1, 0);
    }
    return 0;
}
)";

@test
fn const_fn_calls_fold() {
    let _env = cli::set_env("SC_INLINE", "0");
    let p = cli::proj_new();
    p.mkfile("main.spc", CONST_FOLD);
    let r = p.compile("main.spc");
    assert(r.ok(), "the program compiles");
    assert(p.gen_has("main.c", "int64_t x = 144LL;"), "an integer result folds");
    assert(p.gen_has("main.c", M"("many\t\303\251")"), "a str result folds to its bytes");
    assert(p.gen_has("main.c", "double h = (0x1.4000000000000p1);"), "a float result folds to its exact bits");
    assert(p.gen_has("main.c", "uint64_t t = 5050ULL;"), "a loop folds");
    assert(p.gen_has("main.c", "add(9LL, 4LL)"), "an argument folds inside a run-time call");
    assert(p.gen_has("main.c", "size_t n = 4ULL;"), "a method of a literal folds");
    assert(p.gen_has("main.c", "square("), "a run-time argument keeps the call");
    assert(p.gen_has("main.c", "div_(1LL, 0LL)"), "a trapping evaluation keeps the call");
    assert(
        p.gen_has("main.c", "P p = (P){ .x = 42LL, .y = (0x1.0000000000000p-1), .name = (str){ (const uint8_t *)\"pt\""),
        "a struct result folds",
    );
    assert(p.gen_has("main.c", "Pair q = (Pair){ ._0 = 9U, ._1 = true };"), "a tuple struct result folds");
    assert(p.gen_has("main.c", "Color c = Color_Green;"), "an enum result folds to its variant");
    assert(p.gen_has("main.c", "uint32_t tb[4] = { 0U, 1U, 4U, 9U };"), "an array result folds");
    assert(p.gen_has("main.c", "(Wrap__i64){ .v = -5LL }"), "a generic struct result folds");
    if cli::has_cc() {
        assert(p.cc_build("").ok(), "the C compiler builds it");
        assert_eq(p.run_bin(), 0);
    }
    // The native backend folds the same calls.
    let nb = cli::superc_in(p.dir(), "build main.spc -o bin");
    assert(nb.ok(), "the native build");
    assert_eq(p.run_bin(), 0);
    // A signaling NaN result keeps its bits, in C and natively.
    p.mkfile(
        "main.spc",
        "import std::mem::ptr;\nconst fn snan32() f32 { return ptr::bit_cast::<f32, u32>(0x7F800123); }\nconst fn snan64() f64 { return ptr::bit_cast::<f64, u64>(0x7FF0000000000123); }\nfn main() i32 {\n    let s32 = snan32();\n    let s64 = snan64();\n    return (ptr::bit_cast::<u32, f32>(s32) != 0x7F800123 || ptr::bit_cast::<u64, f64>(s64) != 0x7FF0000000000123) as i32;\n}\n",
    );
    assert(p.compile("main.spc").ok() && p.gen_has("main.c", "__builtin_nans"), "a signaling NaN in C");
    if cli::has_cc() {
        assert(p.cc_build("").ok(), "the C compiler builds it");
        assert_eq(p.run_bin(), 0);
    }
    assert(cli::superc_in(p.dir(), "build main.spc -o bin").ok(), "the native build");
    assert_eq(p.run_bin(), 0);
    // A folded call's argument is still consumed: an owning constant moves into none.
    p.mkfile(
        "main.spc",
        "const S: String = String::from_str(\"ab\");\nconst fn size(s: String) usize { return s.len(); }\nfn main() i32 { return size(S) as i32; }\n",
    );
    let m = p.compile("main.spc");
    assert(
        m.exit != 0 && m.out_has("cannot move a value out of a 'const' binding"),
        "the move out of the constant is an error",
    );
}

// Compile-time evaluation in constant contexts (recursion, loops, switch, floats), run-time calls of
// plain functions outside them, and the step budget.
@test
fn ctfe() {
    let _env3 = cli::set_env("SC_INLINE", "0");
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(extern "C" { fn rand() i32; }
fn fib(n: i32) i32 {
  if n < 2 { return n; }
  return fib(n - 1) + fib(n - 2);
}
fn collatz(mut n: u64) i32 {
  let mut c = 0;
  while n != 1 { n = switch n % 2 { 0 => n / 2, _ => 3 * n + 1 }; c += 1; }
  return c;
}
fn half(x: f64) f64 { return x / 2.0; }
fn late() i32 { return unsafe rand(); }
static_assert(fib(20) == 6_765, "ctfe");
static_assert(collatz(27) == 111, "loops fold");
static_assert(half(3.0) == 1.5, "floats fold");
fn main() i32 {
  fib(9);
  let x = fib(10) - 47;
  if late() < 0 { return 1; }
  return x;
}
)",
    );
    let r = p.compile("main.spc");
    assert(r.ok());
    assert(p.gen_has("main.c", M"(_Static_assert(true, "ctfe"))"), "fib(20) ran at compile time");
    assert(p.gen_has("main.c", M"(_Static_assert(true, "loops fold"))"), "collatz(27) ran at compile time");
    assert(p.gen_has("main.c", M"(_Static_assert(true, "floats fold"))"), "float CTFE ran at compile time");
    assert(p.gen_has("main.c", "fib(10"), "a plain function's call outside a constant context runs at run time");
    let cc = p.native_build("", "main.spc");
    assert(cc.ok());
    assert_eq(p.run_bin(), 8);

    // --const-eval-steps starves a loop-driven assert -> reports the budget.
    p.mkfile(
        "main.spc",
        M"(fn burn() i32 { let mut i = 0; while i < 1_000_000 { i += 1; } return i; }
static_assert(burn() == 1_000_000, "needs execution");
fn main() i32 { return 0; }
)",
    );
    let b = p.compile_flags("--const-eval-steps=4096", "main.spc");
    assert(b.exit != 0, "a starved assert fails the build");
    assert(b.out_has("step budget exceeded"), "and blames the budget");

    // The (fn, args) call memo folds fib(40) comfortably inside a 100k-step budget.
    p.mkfile(
        "main.spc",
        M"(fn fib(n: i32) i32 { if n < 2 { return n; } return fib(n - 1) + fib(n - 2); }
static_assert(fib(40) == 102_334_155, "memoized");
fn main() i32 { return 0; }
)",
    );
    let m = p.compile_flags("--const-eval-steps=100000", "main.spc");
    assert(m.ok());
    assert(p.gen_has("main.c", M"(_Static_assert(true, "memoized"))"), "the call cache collapsed the recursion");

    // Matchertext literals are CTFE-visible (verbatim content with an interior quote folds like any literal).
    p.mkfile(
        "main.spc",
        M"(const G: str = M"[say "hi"]";
static_assert(G.len() == 8, "raw folds");
fn main() i32 { return 0; }
)",
    );
    let rw = p.compile("main.spc");
    assert(rw.ok(), "the program compiles");
    assert(
        p.gen_has("main.c", M"(_Static_assert(true, "raw folds"))"),
        "matchertext literal len folded at compile time",
    );
}

// A call's frame, its temporaries and every freed heap block return to the memory budget, so the
// budget, not a count of calls or objects, limits an evaluation.
@test
fn ctfe_memory_budget_is_the_only_limit() {
    let p = cli::proj_new();
    let calls = M"(const fn inc(x: u64) u64 { return x + 1; }
const fn count(n: u64) u64 {
    let mut s: u64 = 0;
    let mut i: u64 = 0;
    while i < n { s = inc(s); i += 1; }
    return s;
}
const A: u64 = count(100000);
fn main() i32 { return (A % 7) as i32; }
)";
    h::expect_ok("100000 calls fold", calls);
    p.mkfile("calls.spc", calls);
    let cs = p.compile_flags("--const-eval-memory=16K", "calls.spc");
    assert(cs.ok(), "the frames of returned calls leave a 16 KiB budget");
    // std's constants and statics (the runtime's too) evaluate under the default budgets, which the
    // build's do not bound.
    p.mkfile("bare.spc", "fn main() i32 {\n    return 0;\n}\n");
    let bare = p.compile_flags("--const-eval-steps=1 --const-eval-memory=1K", "bare.spc");
    assert(bare.ok(), "std evaluates under the default budgets");
    h::expect_ok(
        "70000 live objects fold inside the budget",
        M"(struct Pair { pub a: u32, pub b: u32 }
const fn pairs() u32 {
    let ps: [Pair; 70000] = [Pair { a: 1, b: 2 }; 70000];
    return ps[69999].a + ps[3].b;
}
const N: u32 = pairs();
fn main() i32 { return N as i32; }
)",
    );
    p.mkfile(
        "heap.spc",
        M"(extern "C" { fn malloc(size: usize) *mut void; fn free(ptr: *mut void) void; }
const fn block(n: usize) u64 {
    let p = unsafe malloc(n * 8) as *mut u64;
    unsafe p[n - 1] = 5;
    let v = unsafe p[n - 1];
    unsafe free(p);
    return v;
}
const fn blocks() u64 {
    let mut s: u64 = 0;
    for i in 0..20usize { s += block(100000 + i); }
    return s;
}
const H: u64 = blocks();
fn main() i32 { return (H % 7) as i32; }
)",
    );
    let h = p.compile_flags("--const-eval-memory=4M", "heap.spc");
    assert(h.ok(), "freed heap blocks return to the budget");
    p.mkfile(
        "big.spc",
        M"(extern "C" { fn malloc(size: usize) *mut void; fn free(ptr: *mut void) void; }
const fn block(n: usize) u64 {
    let p = unsafe malloc(n * 8) as *mut u64;
    unsafe p[n - 1] = 5;
    let v = unsafe p[n - 1];
    unsafe free(p);
    return v;
}
const B: u64 = block(4000000);
fn main() i32 { return B as i32; }
)",
    );
    // A slot holds one 24-byte value: 96 MiB holds the 4000000 elements, 72 MiB does not.
    let b96 = p.compile_flags("--const-eval-memory=96M", "big.spc");
    assert(b96.ok(), "--const-eval-memory=96M is 96 MiB");
    let b72 = p.compile_flags("--const-eval-memory=72M", "big.spc");
    assert(b72.exit != 0, "a block past the budget fails");
    assert(
        b72.out_shows("constant 'B' cannot be evaluated at compile time: const-eval memory budget exceeded"),
        "and names the budget",
    );
}

// A constant's result does not depend on the constants evaluated before it: the call memo lives for
// one evaluation, and a referenced constant evaluates under its own budget.
@test
fn ctfe_constant_result_is_independent_of_order() {
    let p = cli::proj_new();
    let spins = M"(const fn spin(n: u64) u64 {
    let mut s: u64 = 0;
    let mut i: u64 = 0;
    while i < n { s += i; i += 1; }
    return s;
}
const fn spin2(n: u64) u64 {
    let mut s: u64 = 0;
    let mut i: u64 = 0;
    while i < n { s += i; i += 1; }
    return s;
}
fn main() i32 { return 0; }
)";
    let q = "const Q: u64 = spin(5000) + spin2(5000);\n";
    let pc = "const P: u64 = spin(5000);\n";
    let why = "constant 'Q' cannot be evaluated at compile time: const-eval step budget exceeded (call stack: spin2; steps: 50001/50000)";
    p.mkfile("alone.spc", format("{}{}", spins, q).as_str());
    p.mkfile("after.spc", format("{}{}{}", spins, pc, q).as_str());
    p.mkfile("before.spc", format("{}{}{}", spins, q, pc).as_str());
    let alone = p.compile_flags("--const-eval-steps=50000", "alone.spc");
    assert(alone.exit != 0, "Q alone fails the build");
    assert(alone.out_shows(why), "Q alone exceeds the step budget");
    let after = p.compile_flags("--const-eval-steps=50000", "after.spc");
    assert(after.exit != 0, "Q after P fails the build");
    assert(after.out_shows(why), "Q after P fails as alone");
    let before = p.compile_flags("--const-eval-steps=50000", "before.spc");
    assert(before.exit != 0, "Q before P fails the build");
    assert(before.out_shows(why), "Q before P fails as alone");
    assert(!after.out_has("constant 'P'"), "P before Q folds");
    assert(!before.out_has("constant 'P'"), "P after Q folds");
    // A referenced constant's steps are its own: B passes before and after A.
    let a = "const A: u64 = spin(5000);\n";
    let b = "const B: u64 = A + spin2(5001);\n";
    p.mkfile("ref_first.spc", format("{}{}{}", spins, b, a).as_str());
    p.mkfile("ref_last.spc", format("{}{}{}", spins, a, b).as_str());
    let rf = p.compile_flags("--const-eval-steps=50000", "ref_first.spc");
    assert(rf.ok(), "B before A folds");
    let rl = p.compile_flags("--const-eval-steps=50000", "ref_last.spc");
    assert(rl.ok(), "B after A folds");
}

// A pointer into a returned call's local is dangling: reading it in a constant is an error.
@test
fn ctfe_pointer_into_a_returned_call_traps() {
    h::expect_err_msg(
        "the dangling read fails the build",
        M"(struct Holder { pub p: *const i32 }
fn keep(h: &mut Holder, x: i32) {
    let v = x + 1;
    h.p = &v;
}
const fn read() i32 {
    let mut h = Holder { p: null };
    keep(&mut h, 4);
    return unsafe *h.p;
}
const D: i32 = read();
fn main() i32 { return D; }
)",
        "constant 'D' cannot be evaluated at compile time: use after return",
    );
}

// CTFE over aggregates and the abstract heap: structs + methods + extend dispatch, local arrays, generics,
// intercepted malloc/free, payload enums through switch, and a std Vector round trip: all interpreted.
// Also: an assert may precede its callee (deferred re-check) and a would-be trap reports its reason.
@test
fn ctfe_memory() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(static_assert(vec_sum() == 44, "deferred: asserts may precede their callee");
struct Pt { x: i32, y: i32 }
extend Pt {
  pub fn mag2(self: &Pt) i32 { return self.x * self.x + self.y * self.y; }
  pub fn shift(self: &mut Pt, dx: i32) { self.x += dx; }
  pub fn make(x: i32, y: i32) Pt { return Pt { x: x, y: y }; }
}
extern "C" { fn malloc(size: usize) *mut void; fn free(ptr: *mut void) void; }
fn structs() i32 {
  let mut p = Pt::make(3, 4);
  p.shift(1);
  let a: [i32; 4] = [[1] = p.mag2(), 1];
  let mut s = 0;
  for v in a { s += v; }
  return s;
}
static_assert(structs() == 33, "aggregates fold");
fn heap() i32 {
  let p = unsafe malloc(2 * sizeof(i64)) as *mut i64;
  unsafe p[0] = 40;
  unsafe p[1] = unsafe p[0] + 2;
  let r = unsafe p[1];
  unsafe free(p);
  return (r as i32);
}
static_assert(heap() == 42, "the abstract heap folds");
fn opt(k: i32) i32 {
  let o = if k > 0 { Option::<i32>::Some(k) } else { Option::<i32>::None };
  return switch o { Some(v) => v + 1, None => -1, };
}
static_assert(opt(4) == 5 && opt(-4) == -1, "payload enums fold");
fn vec_sum() i32 {
  let mut x = Vector::<i32>::with_capacity(2);
  x.push(7);
  x.push(35);
  let s = x[0] + x[1] + (x.len() as i32);
  return s;
}
fn main() i32 { return structs() + heap() - 75 + vec_sum() - 44; }
)",
    );
    let r = p.compile("main.spc");
    assert(r.ok(), "the program compiles");
    assert(
        p.gen_has("main.c", M"(_Static_assert(true, "deferred: asserts may precede their callee"))"),
        "assert above its callee folds",
    );
    assert(p.gen_has("main.c", M"(_Static_assert(true, "aggregates fold"))"), "structs/arrays/methods fold");
    assert(p.gen_has("main.c", M"(_Static_assert(true, "the abstract heap folds"))"), "malloc/free fold");
    assert(p.gen_has("main.c", M"(_Static_assert(true, "payload enums fold"))"), "Option + switch folds");
    let cc = p.native_build("", "main.spc");
    assert(cc.ok(), "the program builds");
    assert_eq(p.run_bin(), 0);

    // A would-be runtime trap in a required-const context reports its reason.
    h::expect_err_msg(
        "a trapping assert fails the build",
        M"(fn div0(n: i32) i32 { return 10 / n; }
static_assert(div0(0) == 1, "traps");
fn main() i32 { return 0; }
)",
        "division by zero",
    );

    // Use-after-free is caught by the abstract heap.
    h::expect_err_msg(
        "use-after-free fails the build",
        M"(extern "C" { fn malloc(size: usize) *mut void; fn free(ptr: *mut void) void; }
fn uaf() i32 {
  let p = unsafe malloc(sizeof(i32)) as *mut i32;
  unsafe p[0] = 1;
  unsafe free(p);
  return unsafe p[0];
}
static_assert(uaf() == 1, "uaf");
fn main() i32 { return 0; }
)",
        "use after free",
    );
}

// The last CTFE surface: `?` early return, array->slice coercion, range indexing into a Vector, struct-
// payload variants + struct patterns, &CONST, interface DEFAULT bodies, and Map/Set.
@test
fn ctfe_gaps() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(const K: i32 = 40;
fn check(k: i32) Result<i32, i32> {
  if k < 0 { return Result::<i32, i32>::Err(-1); }
  return Result::<i32, i32>::Ok(k + 1);
}
fn step1(k: i32) Result<i32, i32> {
  let v = check(k)?;
  return Result::<i32, i32>::Ok(v * 2);
}
fn g1(k: i32) i32 { return switch step1(k) { Ok(v) => v, Err(e) => e, }; }
static_assert(g1(20) == 42 && g1(-5) == -1, "try both paths");
fn g2() i32 {
  let a: [i32; 5] = [1, 2, 3, 4, 5];
  let s: []i32 = a;
  let mut x = Vector::<i32>::with_capacity(4);
  x.push(10); x.push(20); x.push(30);
  let w = x[1..3];
  let r = (s.len() as i32) + *s.get(4) + *w.get(0) + *w.get(1) + (w.len() as i32);
  return r;
}
static_assert(g2() == 62, "slices + range indexing");
enum Shape { Dot, Rect { w: i32, h: i32 }, }
fn g3(w: i32, h: i32) i32 {
  let s = Shape::Rect { w: w, h: h };
  let p = &K;
  return switch s { Dot => 0, Rect { w, h } => w * h + *p, };
}
static_assert(g3(6, 7) == 82, "struct patterns + &const");
interface Doubler {
  fn base(self: &Self) i32;
  fn twice(self: &Self) i32 { return self.base() * 2; }
}
struct G { pub v: i32 }
extend G as Doubler { pub fn base(self: &G) i32 { return self.v; } }
fn g4() i32 { let g = G { v: 21 }; return g.twice(); }
static_assert(g4() == 42, "interface default body");
fn g5() i32 {
  let mut m = Map::<i32, i32>::new();
  m.insert(1, 40);
  m.insert(2, 60);
  let v = switch m.get(&1) { Some(x) => *x, None => -1, };
  let mut s = Set::<i32>::new();
  s.insert(7);
  s.insert(7);
  let r = v + (m.len() as i32) + (s.len() as i32);
  return r;
}
static_assert(g5() == 43, "Map and Set fold");
fn main() i32 { return g1(20) - 42 + g2() - 62 + g3(6, 7) - 82 + g4() - 42 + g5() - 43; }
)",
    );
    let r = p.compile("main.spc");
    assert(r.ok());
    assert(p.gen_has("main.c", M"(_Static_assert(true, "try both paths"))"), "? folds both ways");
    assert(p.gen_has("main.c", M"(_Static_assert(true, "slices + range indexing"))"), "slices fold");
    assert(p.gen_has("main.c", M"(_Static_assert(true, "struct patterns + &const"))"), "struct patterns fold");
    assert(p.gen_has("main.c", M"(_Static_assert(true, "interface default body"))"), "interface defaults fold");
    assert(p.gen_has("main.c", M"(_Static_assert(true, "Map and Set fold"))"), "Map/Set fold");
    let cc = p.native_build("", "main.spc");
    assert(cc.ok());
    assert_eq(p.run_bin(), 0);
}

// RAII lowering of a reassignment to a binding whose move sits under control flow (a call argument
// inside a loop): the free-before-assign must be guarded by the binding's runtime move flag and the
// flag reset after: an unguarded free double-frees the moved-out buffer (miscompile, not a
// borrow-check error: the source is legal).
@test
fn raii_cond_move_reassign() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        "fn consume(s: String) usize {\n    return s.len();\n}\n\nfn main() i32 {\n    let mut buf = String::from_str(\"seed\");\n    let mut total: usize = 0;\n    for _i in 0..3 {\n        total = total + consume(buf);\n        buf = String::from_str(\"abcd\");\n    }\n    return (total + buf.len()) as i32 - 16;\n}\n",
    );
    let r = p.native_build("", "main.spc");
    assert(r.ok());
    let lk0 = p.run_bin_env("SC_LEAK_CHECK=fatal ");
    assert(lk0.ok(), "reassign after a loop-conditional move neither leaks nor double-frees");
}

// Drop-on-assign: `place = v` frees the place's old value for fields and indexes too, not only
// locals: overwriting a live Free field neither leaks nor needs manual glue. The owner-swap idiom
// (`let a = s.f; s.f = fresh;`) still lowers to a bare store (the previous statement moved the
// place out), so no double-free.
@test
fn raii_drop_on_field_assign() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        "struct Holder {\n    pub name: String,\n}\n\nextend Holder as Free {\n    pub fn free(self: &mut Holder) {\n        self.name.free();\n    }\n}\n\nfn take_name(h: &mut Holder) String {\n    return replace(&mut h.name, String::new());\n}\n\nfn main() i32 {\n    let mut h = Holder { name: String::from_str(\"first\") };\n    let mut n: usize = 0;\n    for _i in 0..3 {\n        h.name = String::from_str(\"abcdefgh\");\n        n = n + h.name.len();\n    }\n    let taken = take_name(&mut h);\n    n = n + taken.len();\n    return n as i32 - 32;\n}\n",
    );
    let r = p.compile("main.spc");
    assert(r.ok());
    // The free is in `main` itself (Holder's own `free` also calls it), and the run passes the
    // harness's fatal leak gate.
    assert(p.gen_fn_has("main.c", "__sc_user_main", "String__free("), "field overwrite frees the old value");
    let cc = p.native_build("", "main.spc");
    assert(cc.ok());
    assert_eq(p.run_bin(), 0);

    // A field moved out ANYWHERE in the body (even conditionally) guards the assign-free for that
    // place: the take goes through an `unsafe` ref-take (the safe form is rejected: E0507).
    p.mkfile(
        "cond.spc",
        "struct H {\n    pub name: String,\n}\n\nextend H as Free {\n    pub fn free(self: &mut H) {\n        self.name.free();\n    }\n}\n\nfn sink(s: String) usize {\n    return s.len();\n}\n\nfn shuffle(h: &mut H) usize {\n    let mut n: usize = 0;\n    if h.name.len() > 3 {\n        let a = unsafe h.name;\n        n = n + sink(a);\n    }\n    h.name = String::from_str(\"next\");\n    return n + h.name.len();\n}\n\nfn main() i32 {\n    let mut h = H { name: String::from_str(\"abcdefghijklmnopqrstuvwxyz012345\") };\n    let n = shuffle(&mut h);\n    return n as i32 - 36;\n}\n",
    );
    let c2 = p.compile("cond.spc");
    assert(c2.ok());
    assert(p.gen_has("cond.c", "{ String__free"), "conditionally-moved field assign-free is flag-guarded");
    let cc2 = p.native_build("", "cond.spc");
    assert(cc2.ok());
    assert_eq(p.run_bin(), 0);
}

// Validation (SC_BC_VALIDATE) verifies the drop elaboration of the bodies the checker accepts: a
// rejected body has no correct schedule (a field moved out of a `Free` value cannot be released), so
// its diagnostic is reported and nothing aborts.
@test
fn validation_skips_rejected_bodies() {
    let _env4 = cli::set_env("SC_BC_VALIDATE", "1");
    let p = cli::proj_new();
    p.mkfile(
        "condfree.spc",
        "struct G {\n    pub name: String,\n}\n\nextend G as Free {\n    pub fn free(self: &mut G) {\n        self.name.free();\n    }\n}\n\nfn sink(s: String) usize {\n    return s.len();\n}\n\nfn main() i32 {\n    let g = G { name: String::from_str(\"abcdefghijklmnopqrstuvwxyz012345\") };\n    let mut n: usize = 0;\n    if g.name.len() > 3 {\n        let a = g.name;\n        n = n + sink(a);\n    }\n    return n as i32 - 32;\n}\n",
    );
    let c = p.compile("condfree.spc");
    assert(c.exit == 1, "the rejected program fails with its diagnostic");
    assert(c.out_has("cannot move a field out of a value implementing Free"));
    assert(!c.out_has("SC_BC_VALIDATE"), "no elaborated body fails verification");
}

// In a package where a fn value can accept a cancellation, a call through one carries a check whose
// probe-1 edge (the callee returned through its own ladder) holds poison in the call's result: the edge
// takes it out, so no path returns with it, and an operand temporary a later check's ladder registered
// still gets its scope-exit drop on the normal path.
@test
fn validation_accepts_owned_results_of_cancellable_fn_values() {
    let _env4 = cli::set_env("SC_BC_VALIDATE", "1");
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        "import std::parallel::runtime as rt;\nimport std::parallel::task;\n\nfn run(f: fn() i32) i32 {\n    return f();\n}\n\nfn lt_by<K: Ord, F: fn() K>(f: F) bool {\n    return f() < f();\n}\n\nfn held(f: fn() String) usize {\n    let s = f();\n    return s.len();\n}\n\nfn work() {\n    let g = || {\n        let _ = rt::cancel_point();\n        return 0;\n    };\n    let _ = lt_by(|| String::from_str(\"abcdefghijklmnopqrstuvwxyz012345\"));\n    let _ = held(|| String::from_str(\"abcdefghijklmnopqrstuvwxyz012345\"));\n    let _ = run(g);\n}\n\nfn main() i32 {\n    let mut group = task::TaskGroup::new();\n    group.spawn(|| {\n        work();\n    });\n    let _ = group.join();\n    rt::shutdown();\n    return 0;\n}\n",
    );
    let c = cli::superc_in(p.dir(), "build main.spc -o bin");
    assert(c.ok(), "the program builds");
    assert(!c.out_has("SC_BC_VALIDATE"), "no elaborated body fails verification");
    assert(p.run_bin_env("SC_LEAK_CHECK=fatal ").ok(), "the operand temporaries are freed");
}

// Transpiler-inserted auto-free of untouched fields: a Free impl's body runs, then every owning
// Free-typed field it never referenced is freed by generated glue (early returns covered by the
// A tuple struct's untouched owning members get the same wrapper glue, spelled positionally `_i`.
@test
fn raii_free_glue_tuple_fields() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        "struct Pair(String, String);\n\nextend Pair as Free {\n    pub fn free(self: &mut Pair) {\n        self.0.free();\n    }\n}\n\nfn main() i32 {\n    let mut q = Pair(String::from_str(\"abcdefghijklmnopqrstuvwxyz\"), String::from_str(\"abcdefghijklmnopqrstuvwxyz012345\"));\n    return q.0.len() as i32 + q.1.len() as i32 - 58;\n}\n",
    );
    let r = p.compile("main.spc");
    assert(r.ok());
    assert(p.gen_has("main.c", "Pair__free__fb("), "partial tuple impl gets the wrapper");
    assert(p.gen_has("main.c", "String__free(&self->_1);"), "untouched tuple member is glue-freed by position");
    let cc = p.native_build("", "main.spc");
    assert(cc.ok());
    let lk = p.run_bin_env("SC_LEAK_CHECK=fatal ");
    // _1 is freed by the glue: no leak under the fatal gate.
    assert(lk.ok());
}

// Wrapper form). Complete impls emit without a wrapper; raw-pointer fields are borrows and exempt.
@test
fn raii_free_glue_untouched_fields() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        "struct Pair {\n    pub a: String,\n    pub b: String,\n    pub n: i32,\n    pub peek: *const String,\n}\n\nextend Pair as Free {\n    pub fn free(self: &mut Pair) {\n        self.a.free();\n    }\n}\n\nstruct Whole {\n    pub s: String,\n}\n\nextend Whole as Free {\n    pub fn free(self: &mut Whole) {\n        self.s.free();\n    }\n}\n\nfn main() i32 {\n    let mut q = Pair {\n        a: String::from_str(\"abcdefghijklmnopqrstuvwxyz\"),\n        b: String::from_str(\"abcdefghijklmnopqrstuvwxyz012345\"),\n        n: 0,\n        peek: null,\n    };\n    q.n = q.a.len() as i32 + q.b.len() as i32;\n    let w = Whole { s: String::from_str(\"zz\") };\n    return q.n + w.s.len() as i32 - 60;\n}\n",
    );
    let r = p.compile("main.spc");
    assert(r.ok());
    assert(p.gen_has("main.c", "Pair__free__fb("), "incomplete impl gets the wrapper");
    assert(p.gen_has("main.c", "String__free(&self->b);"), "untouched field is glue-freed");
    assert(!p.gen_has("main.c", "Whole__free__fb"), "complete impl emits no wrapper");
    let cc = p.native_build("", "main.spc");
    assert(cc.ok());
    assert_eq(p.run_bin(), 0);
}

// A local const is a compile-time value whatever its initializer calls: an owning one is
// materialized into static data like a global one and never freed, a value one folds to static
// data instead of a call, and moving an owning one out is rejected.
@test
fn local_const_lifecycle() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        "struct P {\n    pub x: i32,\n    pub y: i32,\n}\n\nconst fn mk() P {\n    return P { x: 3, y: 4 };\n}\n\nfn build() Vector<u32> {\n    let mut v = Vector::<u32>::new();\n    v.push(5u32);\n    v.push(9u32);\n    return v;\n}\n\nfn main() i32 {\n    const A: P = mk();\n    const L: Vector<u32> = build();\n    return A.x + A.y + L.len() as i32 + *L.at(0) as i32 - 14;\n}\n",
    );
    let r = p.compile("main.spc");
    assert(r.ok());
    assert(!p.gen_has("main.c", "build()"), "owning local const is not computed at run time");
    assert(p.gen_has("main__inst.c", "static const uint32_t "), "its buffer is static data");
    assert(!p.gen_has("main.c", "Vector__u32__free(&"), "a materialized const is never freed");
    assert(!p.gen_has("main.c", "mk()"), "value const folds to static data instead of a call");
    let cc = p.native_build("", "main.spc");
    assert(cc.ok());
    let lk = p.run_bin_env("SC_LEAK_CHECK=fatal ");
    // Runs with no leak under the fatal gate: static data is not a heap allocation.
    assert(lk.ok());

    // A GLOBAL owning const is materialized the same way (buffer included) and never freed: its own
    // project, built and run under the fatal gate. A non-const function reads it (`V.len()` folds).
    let q = cli::proj_new();
    q.mkfile(
        "g.spc",
        "fn mk() Vector<u32> {\n    let mut v = Vector::<u32>::new();\n    v.push(1u32);\n    return v;\n}\n\nconst V: Vector<u32> = mk();\n\nfn first(v: &Vector<u32>) u32 {\n    return *v.at(0);\n}\n\nfn main() i32 {\n    return (first(&V) - 1) as i32;\n}\n",
    );
    let g = q.compile("g.spc");
    assert(g.ok());
    assert(q.gen_has("g__inst.c", "static const uint32_t "), "the buffer is static data");
    assert(q.gen_has("g__inst.c", ".ptr = (void *)"), "the const points at it");
    assert(!q.gen_has("g.c", "Vector__u32__free(&V)"), "a materialized const is never freed");
    assert(q.native_build("", "g.spc").ok());
    let gr = q.run_bin_env("SC_LEAK_CHECK=fatal ");
    assert(gr.ok());
    // Moving an owning const out is rejected.
    p.mkfile(
        "m.spc",
        "fn eat(v: Vector<u32>) usize {\n    return v.len();\n}\n\nfn build() Vector<u32> {\n    let mut v = Vector::<u32>::new();\n    v.push(1u32);\n    return v;\n}\n\nfn main() i32 {\n    const L: Vector<u32> = build();\n    return (eat(L) - 1) as i32;\n}\n",
    );
    p.expect_fail("m.spc", "cannot move a value out of a 'const' binding");
}

// A boxed `dyn fn` (an owning capturing closure moved to the heap) is allocated and freed through
// the default Global allocator by generated glue. A module that uses no container still needs
// `interfaces.h` for those Global references: exercised here by a `Box<dyn fn>` returned, called,
// and freed, with nothing else pulling the allocator in.
@test
fn dyn_fn_box_roundtrip() {
    let src = "fn make_adder(k: i32) Box<dyn fn(i32) i32> {\n    return |x: i32| x + k;\n}\n\nfn main() i32 {\n    let f = make_adder(10);\n    return f(5) - 15;\n}\n";
    h::expect_c("owned dyn compiles against the package forward header", src, "#include \"__sc_fwd.h\"");
    let p = cli::proj_new();
    p.mkfile("main.spc", src);
    let cc = p.native_build("", "main.spc");
    assert(cc.ok());
    let lk = p.run_bin_env("SC_LEAK_CHECK=fatal ");
    // The boxed closure env is freed: no leak under the fatal gate.
    assert(lk.ok());
}

// The self-hosted leak tracker: the emitter spells the program's malloc/realloc/free calls as the entries
// of std/rt/base.spc's registry, gated at runtime by SC_LEAK_CHECK. A survivor (here a String
// buffer abandoned through `forget`) is reported at exit with its byte count; leak-free runs and
// disabled runs print nothing.
@test
fn leak_tracker() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import stdlib;
extern "C" {
    fn malloc(n: usize) *mut void;
    fn free(pt: *mut void) void;
}
fn main(args: Vector<str>) i32 {
    let m = stdlib::getenv("CASE");
    let mode = if m == null { "" } else { unsafe str::from_cstr(m) };
    if mode == "clean" {
        let mut v = Vector::<String>::new();
        v.push(String::from_str("owned and freed"));
        v.push(String::from_str("also freed"));
        return (v.len() - 2) as i32;
    }
    if mode == "double" {
        let pt = unsafe malloc(64 + args.len());
        unsafe free(pt);
        unsafe free(pt);
        return 0;
    }
    forget(String::from_str("deliberately abandoned, past the inline budget"));
    return 0;
}
)",
    );
    let r = p.compile("main.spc");
    assert(r.ok());
    assert(p.gen_exists("std/rt/base.c") && !p.gen_exists("super_rt.c"), "the tracker is the runtime module");
    let cc = p.native_build("", "main.spc");
    assert(cc.ok());
    let lk = p.run_bin_env("CASE=leak SC_LEAK_CHECK=1 ");
    assert(lk.ok());
    assert(lk.out_has("super-c leaks: 1 allocation"), "survivor reported at exit");
    let off = p.run_bin_env("CASE=leak SC_LEAK_CHECK=0 "); // =0 disables even when the suite itself runs traced
    assert(off.ok());
    assert(!off.out_has("super-c leaks"), "inert when disabled");

    let ok = p.run_bin_env("CASE=clean SC_LEAK_CHECK=1 ");
    assert(ok.ok());
    assert(!ok.out_has("super-c leaks"), "leak-free run reports nothing");

    // Fatal mode: survivors turn the exit code nonzero (23), so CI can gate on leak-freedom.
    let ft = p.run_bin_env("CASE=leak SC_LEAK_CHECK=fatal ");
    assert_eq(ft.exit, 23);
    assert(ft.out_has("super-c leaks: 1 allocation"), "fatal mode still prints the report");
    let ftc = p.run_bin_env("CASE=clean SC_LEAK_CHECK=fatal ");
    assert(ftc.ok());

    let t = cli::proj_new();
    t.mkfile(
        "main.spc",
        "@test\nfn leaks_in_child() {\n    forget(String::from_str(\"deliberate test child leak past the inline budget\"));\n}\n\nfn main() i32 { return 0; }\n",
    );
    let child = t.test_file("--quiet", "main.spc", "SC_LEAK_CHECK=fatal ");
    assert_eq(child.exit, 1);
    assert(child.out_has("test main::leaks_in_child ... FAILED"), "child leak fails the test");
    assert(child.out_has("super-c leaks: 1 allocation"), "child leak report is captured");

    // Double frees are detected via the freed-entry history: both sites report, exit 0 in
    // report mode, abort in fatal mode.
    let dbl = p.run_bin_env("CASE=double SC_LEAK_CHECK=1 ");
    assert(dbl.ok());
    assert(dbl.out_has("super-c double free:"), "double free detected");
    assert(dbl.out_has("freed again at:"), "both sites reported");
    let dblf = p.run_bin_env("CASE=double SC_LEAK_CHECK=fatal ");
    assert(dblf.exit != 0 && dblf.out_has("super-c double free:"), "fatal mode aborts on double free");
}

// The runtime's cache of freed blocks (std/rt/base.spc, `sc_lk_free_sized`): blocks of 0 to 4999 bytes
// (past the cache's largest class) churn in five threads, each checked byte by byte before its drop, so a
// block handed out twice or written after its free fails the run, without the tracker and under it (where
// blocks reach the cache as they leave the freed history), leak-free. Under the tracker, a free whose owner
// sizes the block larger than it was allocated is reported (fatal mode aborts): the cache would hand such
// a block out for that size. A second free of a cached block stops the program with a report. Built without
// proofs, which reject those frees at compile time.
@test
fn freed_blocks_return_whole_and_a_free_never_claims_more_than_its_block() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import stdlib;
import std::parallel::thread;

// Blocks of 0 to 4999 bytes, up to 64 live, dropped in pseudo-random order: each block's bytes are checked
// before its drop, so a block handed out twice or written after its free shows.
fn churn(seed: u64) u64 {
    let mut live = Vector::<Vector<u8>>::new();
    let mut h = seed;
    let mut bad: u64 = 0;
    for i in 0..4000u64 {
        h = h.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let n = ((h >> 33) % 5000) as usize;
        let mut v = Vector::<u8>::with_capacity(n);
        for k in 0..n {
            v.push((i as usize).wrapping_add(k) as u8);
        }
        live.push(v);
        if live.len() > 64 {
            let w = live.pop().unwrap();
            for k in 0..w.len() {
                bad += (w[k] != w[0].wrapping_add(k as u8)) as u64;
            }
        }
    }
    return bad;
}

// 1000 blocks of 64 bytes holding one byte each: the second word of each block stays as the allocator left it.
fn round() u64 {
    let mut vs = Vector::<Vector<u8>>::with_capacity(1000);
    for i in 0..1000usize {
        let mut v = Vector::<u8>::with_capacity(64);
        v.push(i as u8);
        vs.push(v);
    }
    let mut s: u64 = 0;
    for i in 0..vs.len() {
        s += vs[i][0];
    }
    return s;
}

fn main() i32 {
    let m = stdlib::getenv("CASE");
    if m != null && (unsafe str::from_cstr(m)) == "reclaim" {
        // A thread frees its blocks into its cache, then exits: its cache goes back to the C allocator.
        let h = thread::spawn(fn() u64 {
            return round();
        });
        let a = h.join();
        // The C allocator hands those addresses out again; freeing them is no double free.
        let mut b: u64 = 0;
        for _ in 0..4 {
            b += round();
        }
        return (a * 4 != b) as i32;
    }
    let mut hs = Vector::<thread::JoinHandle<u64>>::new();
    for t in 0..4u64 {
        hs.push(thread::spawn(fn() u64 {
            return churn(t + 1);
        }));
    }
    let mut bad = churn(99);
    while hs.len() > 0 {
        bad += hs.pop().unwrap().join();
    }
    return (bad != 0) as i32;
}
)",
    );
    assert(p.native_build("", "main.spc").ok());
    assert(p.run_bin_env("CASE=churn SC_LEAK_CHECK=0 ").ok());
    assert(p.run_bin_env("CASE=churn SC_LEAK_CHECK=fatal ").ok());
    assert(p.run_bin_env("CASE=reclaim SC_LEAK_CHECK=fatal ").ok());
    assert(p.run_bin_env("CASE=reclaim SC_LEAK_CHECK=0 ").ok());

    let q = cli::proj_new();
    q.mkfile(
        "main.spc",
        M"(import stdlib;
fn main() i32 {
    let m = stdlib::getenv("CASE");
    let mut g = Global {};
    if m != null && (unsafe str::from_cstr(m)) == "double" {
        let p = unsafe g.alloc(32, 8);
        println("{}", p as usize % 7 < 7);
        unsafe g.dealloc(p, 32, 8);
        unsafe g.dealloc(p, 32, 8);
        return 0;
    }
    let p = unsafe g.alloc(16, 8);
    println("{}", p as usize % 7 < 7);
    unsafe g.dealloc(p, 64, 8);
    return 0;
}
)",
    );
    assert(q.native_build("-fno-prove", "main.spc").ok());
    let r = q.run_bin_env("CASE=oversized SC_LEAK_CHECK=1 ");
    assert(r.ok());
    assert(r.out_has("super-c free of a block sized larger than allocated"), "the oversized free is reported");
    let rf = q.run_bin_env("CASE=oversized SC_LEAK_CHECK=fatal ");
    assert(
        rf.exit != 0 && rf.out_has("super-c free of a block sized larger than allocated"),
        "fatal mode aborts on oversized free",
    );
    // A second free of a block the cache holds stops the program, as the tracker's history does.
    let off = q.run_bin_env("CASE=double SC_LEAK_CHECK=0 ");
    assert(off.exit != 0, "a double free stops the program");
    assert(off.out_has("super-c double free:"), "the cache reports it");
    let on = q.run_bin_env("CASE=double SC_LEAK_CHECK=1 ");
    assert(on.out_has("super-c double free:"), "the tracker reports it");
}

// A leak's site is the function that asked for the block, in every profile: the tracker's entry
// points never inline into their caller (whose return address would name the caller's caller), and
// `Global`'s methods inline into the container that calls them. The push is onto a vector of unknown
// capacity: one known empty takes the growth inline (the caller then asks for the block). Only macOS
// prints a site by name: `backtrace_symbols` elsewhere prints an offset for a function the binary does
// not export. The release build keeps its symbols (`strip = false`): a stripped binary names no function.
@test
fn leak_sites_name_the_allocating_function() {
    if PLATFORM != Platform::MacOS {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        "extern \"C\" { fn malloc(n: usize) *mut void; }\n@noinline\nfn leak_site(n: usize) usize {\n    let pt = unsafe malloc(48 + n);\n    return (pt != null) as usize + n;\n}\n@noinline\nfn one_more(v: &mut Vector<i32>) {\n    v.push(1);\n}\nfn main(args: Vector<str>) i32 {\n    let mut v = Vector::<i32>::new();\n    one_more(&mut v);\n    forget(v);\n    return (leak_site(args.len()) - 2) as i32;\n}\n",
    );
    p.mkfile("build.toml", "bin = \"bin\"\nroot = \"main.spc\"\n\n[profile.release]\nstrip = false\n");
    let root = p.dir();
    for prof in ["debug", "release"] {
        let mut args = String::new();
        args.format_into("build --profile={}", prof);
        assert(cli::superc_in(root, &args).ok(), "the program builds");
        let lk = p.run_bin_env("SC_LEAK_CHECK=1 ");
        assert(lk.ok(), "the program runs");
        assert(lk.out_has(" leak_site + "), "the raw block names its function");
        assert(lk.out_has(" Vector__i32__grow"), "the vector's block names the vector's growth");
    }
}

@test
fn casting_an_immutable_reference_to_mut_is_rejected() {
    h::expect_err_msg(
        "casting an immutable &T to *mut T is rejected",
        "fn main() i32 {\n    let x: i32 = 5;\n    let q = (&x) as *mut i32;\n    return unsafe {\n        q[0]\n    };\n}\n",
        "cannot cast an immutable reference to a '*mut' pointer",
    );
}

@test
fn ctfe_hardening() {
    h::expect_err_msg(
        "a constant cycle",
        M"(const A: i32 = B;
const B: i32 = A;
static_assert(A == 0);
fn main() i32 { return 0; }
)",
        "cyclic constant dependency",
    );
    h::expect_err_msg(
        "a division by a zero constant",
        M"(const Z: i32 = 0;
fn scale(x: i32) i32 { return x * 2 / Z; }
fn main() i32 { return scale(4); }
)",
        "undefined behavior",
    );
    h::expect_err_msg(
        "a run-time array length",
        M"(fn main() i32 { let n = 4; let a: [i32; n] = [1, 2, 3, 4]; return a[0] - 1; }
)",
        "array length must be a constant expression",
    );
}

fn ctfe_hardening_runs(b: &mut h::ExitBatch) {
    b.add(
        "a short-circuit guards the division by a zero constant",
        M"(const Z: i32 = 0;
fn main() i32 { if Z != 0 && 10 / Z > 1 { return 1; } return 0; }
)",
        0,
    );
    // A provable panic in a NON-const fn stays runtime behavior (build ok, binary aborts).
    b.add_trap(
        "the panic still aborts at runtime",
        M"(fn boom() i32 { panic("boom"); }
fn main() i32 { return boom(); }
)",
        "boom",
    );
}

// A cycle and a failing constant at the far end of a 5000-constant chain report their own
// diagnostics: the evaluation reaches them without nesting per constant.
@test
fn deep_constant_chain_failures() {
    let mut cyc = String::new();
    for i in 0..5000 {
        cyc.push_str(format("const C{}: i32 = C{} + 1;\n", i, (i + 1) % 5000).as_str());
    }
    cyc.push_str("static_assert(C0 == 0);\nfn main() i32 { return 0; }\n");
    h::expect_err_msg("a 5000-constant cycle", &cyc, "cyclic constant dependency");

    let mut ub = String::from_str("const C0: i32 = 1 / 0;\n");
    for i in 1..5000 {
        ub.push_str(format("const C{}: i32 = C{} % 7 + 1;\n", i, i - 1).as_str());
    }
    ub.push_str("fn main() i32 { return C4999; }\n");
    h::expect_err_msg(
        "a trap at the far end of a 5000-constant chain",
        &ub,
        "error: constant 'C0' cannot be evaluated at compile time: division by zero",
    );
}

// A call-free constant used only by a function body that cannot fold reports at the constant before
// emission: a cycle at every constant on it, a refusal once the flush finds it still undecided.
@test
fn call_free_constant_failures() {
    // The cycle's program is two cases: one per constant on it. The build reports the second
    // constant and the flush's refusal, which the in-process check does not reach.
    let cyc = "const A: i32 = B + 1;\nconst B: i32 = A + 1;\nfn main() i32 { return A; }\n";
    let mut b = cli::Batch::new("", "");
    b.forbid("internal");
    b.add("the cycle at A", cyc, "error: constant 'A' cannot be evaluated at compile time: cyclic constant dependency");
    b.add("the cycle at B", cyc, "error: constant 'B' cannot be evaluated at compile time: cyclic constant dependency");
    b.add(
        "a constant that reads a static",
        "static mut S: i32 = 1;\nconst C: i32 = unsafe S;\nfn main() i32 { return C; }\n",
        "error: constant cannot be evaluated at compile time: the initializer does not fold to a constant",
    );
    let p = cli::proj_new();
    p.expect_batch(b);
}

// A discriminant naming a variant of an enum in another module folds to its value there.
@test
fn enum_discriminant_across_modules() {
    let p = cli::proj_new();
    p.mkfile("lib/codes.spc", "pub const BASE: i32 = 40;\npub enum Code { Low = BASE, High }\n");
    p.mkfile(
        "use.spc",
        M"(import lib::codes;
enum Mine { First = lib::codes::Code::High as i32 + 1, Second }
static_assert(Mine::Second as i32 == 43);
fn main() i32 { let m = Mine::Second; return m as i32; }
)",
    );
    let r = p.native_build("", "use.spc");
    assert(r.ok());
    assert_eq(p.run_bin(), 43);
}

// const fn: definition-site validation (direct and transitive disqualifiers), a call with known
// arguments folds, and legal recursion between const fns.
@test
fn const_fn_semantics() {
    // The programs import stdlib, which the in-process compile does not load: a build.
    let mut b = cli::Batch::new("", "");
    b.add(
        "a const fn that calls an extern function",
        M"(import stdlib;
const fn bad() i32 { return unsafe stdlib::rand(); }
fn main() i32 { return 0; }
)",
        "declared 'const fn' but calls an extern function",
    );

    b.add(
        "a const fn that calls a function that cannot be evaluated",
        M"(import stdlib;
fn helper() i32 { return unsafe stdlib::rand(); }
const fn outer() i32 { return helper(); }
fn main() i32 { return 0; }
)",
        "calls a function that cannot be evaluated at compile time",
    );
    let bp = cli::proj_new();
    bp.expect_batch(b);
}

fn const_fn_semantics_runs(b: &mut h::ExitBatch) {
    // A dangling-sentinel pointer (`dangling::<T>()`) folds: the shape every ZST buffer in
    // std relies on, and a `const fn` caller with known arguments must evaluate through it.
    b.add(
        "a dangling-sentinel pointer folds",
        M"(extern "C" { fn exit(c: i32) void; }
const fn dang<T>() *mut T { return dangling::<T>(); }
const fn probe() i32 {
    let a = dang::<u64>();
    if a == null { return 1; }
    return 0;
}
fn main() i32 { unsafe exit(probe()); return 0; }
)",
        0,
    );
    // A `const fn` call with known arguments outside a constant context folds to its value.
    b.add(
        "a const fn call with known arguments folds",
        M"(const fn spin(n: u64) u64 {
    let mut s: u64 = 0;
    let mut i: u64 = 0;
    while i < n { s = s + i; i = i + 1; }
    return s;
}
fn main() i32 { let x = spin(1000u64); if x != 499500u64 { return 1; } return 0; }
)",
        0,
    );
    // Mutually recursive const fns are legal; const fn also runs as a normal function at runtime.
    b.add(
        "mutually recursive const fns fold and run",
        M"(const fn is_even(n: u32) bool { if n == 0 { return true; } return is_odd(n - 1); }
const fn is_odd(n: u32) bool { if n == 0 { return false; } return is_even(n - 1); }
static_assert(is_even(10));
fn main(argv: Vector<str>) i32 { if is_even(argv.len() as u32 * 2) { return 0; } return 1; }
)",
        0,
    );
}

// Mandatory evaluation of call-bearing const initializers: a non-evaluable initializer is a hard
// error (even when the failure is silent, via the flush pass), a trapping one carries the trap,
// and cross-module const-fn initializers work.
@test
fn mandatory_consts() {
    let p = cli::proj_new();
    // Two programs import stdlib, which the in-process compile does not load: one build for the three.
    let mut b = cli::Batch::new("", "");
    b.add(
        "a silent failure of an initializer",
        M"(import stdlib;
fn noisy() i32 { return unsafe stdlib::rand(); }
const X: i32 = noisy() + 1;
fn main() i32 { return X * 0; }
)",
        "constant cannot be evaluated at compile time",
    );

    b.add(
        "a trapping initializer",
        M"(fn div(a: i32, b: i32) i32 { return a / b; }
const D: i32 = div(1, 0);
fn main() i32 { return D; }
)",
        "division by zero",
    );

    let p3 = cli::proj_new();
    p3.mkfile("lib/cf.spc", "pub const fn triple(x: i32) i32 { return x * 3; }\n");
    p3.mkfile(
        "use.spc",
        M"(import lib::cf;
const T: i32 = lib::cf::triple(9);
static_assert(T == 27);
fn main() i32 { return T - 27; }
)",
    );
    let r3 = p3.native_build("", "use.spc");
    assert(r3.ok(), "the program compiles");
    assert_eq(p3.run_bin(), 0);

    // A const pointing at freed compile-time memory is rejected.
    b.add(
        "a constant that points at freed compile-time memory",
        M"(import stdlib;
pub struct Holder { pub p: *mut i32 }
fn mk() Holder {
    let q = unsafe stdlib::malloc(4) as *mut i32;
    unsafe stdlib::free(q as *mut void);
    return Holder { p: q };
}
const H: Holder = mk();
fn main() i32 { return 0; }
)",
        "freed compile-time memory",
    );
    p.expect_batch(b);
}

// A local constant is a compile-time value like an item constant, whatever its initializer calls:
// a plain function call folds to static data, a silent failure is an error, a read of a variable is
// an error, and a per-instance constant's failure names the constant.
@test
fn local_consts_are_compile_time() {
    let c = h::compile_c(LOCAL_FOLD);
    assert(c.ok(), "the program compiles");
    assert(c.code_has("LOC__"), "the local constant is static data");
    assert(c.code_has(" = 36;"), "its value is computed at compile time");

    // The silent failure imports stdlib, which the in-process compile does not load, and the
    // instance's constant fails when the build lowers the instance: one build for the two.
    let mut b = cli::Batch::new("", "");
    b.add(
        "a silent failure of a local constant",
        M"(import stdlib;
fn noisy() i32 { return unsafe stdlib::rand(); }
fn main() i32 {
    const X: i32 = noisy();
    return X * 0;
}
)",
        "constant cannot be evaluated at compile time",
    );
    b.add(
        "a per-instance constant's failure names the constant",
        M"(fn bad<T>(x: usize) usize {
    if x > 3 {
        const B: usize = 10 / (sizeof(T) - sizeof(T));
        return B;
    }
    return x;
}
fn main(argv: Vector<str>) i32 { return bad::<u8>(argv.len()) as i32 - 1; }
)",
        "constant 'B' cannot be evaluated at compile time for an instance: division by zero",
    );
    let bp = cli::proj_new();
    bp.expect_batch(b);
    h::expect_err_msg(
        "a local constant cannot read a variable",
        M"(fn sq(x: i32) i32 { return x * x; }
fn main(argv: Vector<str>) i32 {
    let y = argv.len() as i32;
    const Z: i32 = sq(y);
    return Z - 1;
}
)",
        "a constant cannot read the variable 'y'",
    );
}

const LOCAL_FOLD: str = M"(fn sq(x: i32) i32 { return x * x; }
fn main() i32 {
    const LOC: i32 = sq(6);
    return LOC - 36;
}
)";

fn local_consts_run(b: &mut h::ExitBatch) {
    b.add("a local constant folds", LOCAL_FOLD, 0);
}

// Aggregate materialization: compile-time-computed structs, Vectors, strings, shared pointers, and
// cyclic heap graphs land as deterministic static C data (with relocations) and behave at runtime.
@test
fn materialized_consts() {
    let p = cli::proj_new();
    p.mkfile(
        "mat.spc",
        M"(import stdlib;
pub struct Pt { pub x: i32, pub y: i32 }
pub struct Node { pub v: i32, pub next: *mut Node }
pub struct Pair { pub a: *mut Node, pub b: *mut Node }
fn mid(a: Pt, b: Pt) Pt { return Pt { x: (a.x + b.x) / 2, y: (a.y + b.y) / 2 }; }
fn evens(n: u32) Vector<u32> {
    let mut v = Vector::<u32>::new();
    for i in 0..n { v.push(i * 2); }
    return v;
}
fn evens_arr() Array<u32, 5> {
    let src = evens(5);
    let mut a = Array::<u32, 5>::new();
    for i in 0..a.len() { a.set(i, *src.at(i)); }
    return a;
}
fn greet() str<'static> { return "hello"; }
fn ring() Pair {
    let a = unsafe stdlib::malloc(sizeof(Node)) as *mut Node;
    let b = unsafe stdlib::malloc(sizeof(Node)) as *mut Node;
    unsafe {
        *a = Node { v: 1, next: b };
        *b = Node { v: 2, next: a };
    }
    return Pair { a: a, b: b };
}
const M: Pt = mid(Pt { x: 2, y: 10 }, Pt { x: 6, y: 30 });
const V: Array<u32, 5> = evens_arr();
const S: str = greet();
const P: Pair = ring();
fn main() i32 {
    if M.x != 4 || M.y != 20 { return 1; }
    if V.len() != 5 || *V.at(4) != 8u32 { return 2; }
    if S.len() != 5 { return 3; }
    unsafe {
        if (*(*P.a).next).v != 2 { return 4; }
        if (*(*P.b).next).v != 1 { return 5; }
    }
    let lv = evens(3); // a LOCAL owning value is fine: real scope exit, real ownership
    if lv.len() != 3 { return 6; }
    return 0;
}
)",
    );
    let r = p.compile("mat.spc");
    assert(r.ok());
    assert(p.gen_has("mat__inst.c", "__ct0"), "auxiliary statics are emitted");
    assert(p.gen_has("mat__inst.c", ".next = (void *)"), "pointer relocations are emitted");
    let cc = p.native_build("", "mat.spc");
    assert(cc.ok());
    assert_eq(p.run_bin(), 0);

    // An owning (Free) type materializes too: buffer and all. What keeps it sound is that no copy
    // can exist to free it: the value is immutable and cannot be moved out of the constant.
    let p2 = cli::proj_new();
    p2.mkfile(
        "own.spc",
        M"(fn evens(n: u32) Vector<u32> {
    let mut v = Vector::<u32>::new();
    for i in 0..n { v.push(i * 2); }
    return v;
}
const V: Vector<u32> = evens(5);
fn main() i32 {
    let mut t: u32 = 0;
    for i in 0..V.len() { t = t + *V.at(i); }
    if t != 20u32 { return 1; }
    return 0;
}
)",
    );
    let r2 = p2.compile("own.spc");
    assert(r2.ok(), "the program compiles");
    assert(p2.gen_has("own__inst.c", "static const uint32_t V__ct0[8]"), "the Vector's buffer is static data");
    assert(!p2.gen_has("own__inst.c", "Vector__u32__free(&V)"), "a materialized const is never freed");
    let cc2 = p2.native_build("", "own.spc");
    assert(cc2.ok(), "the program builds");
    // Bind it: run_bin_env hands the captured output to the caller, and dropping it leaks the buffer.
    let lk2 = p2.run_bin_env("SC_LEAK_CHECK=fatal ");
    assert(lk2.ok(), "the program runs without a leak");

    // And nothing can obtain a copy to free, or mutate it in place.
    h::expect_err_msg(
        "a copy of an owning constant",
        "const V: Vector<u32> = [1u32, 2u32].into();\nfn main() i32 {\n    let c = V;\n    return (c.len()) as i32;\n}\n",
        "cannot move a value out of a 'const' binding",
    );
    h::expect_err_msg(
        "a mutation of an owning constant",
        "const V: Vector<u32> = [1u32, 2u32].into();\nfn main() i32 {\n    V.push(3u32);\n    return 0;\n}\n",
        "cannot call a '&mut self' method on an immutable binding",
    );
    // An owning constant has no runtime construction to fall back on: it folds, or it is an error.
    // The flush before emission reports the two below, which the in-process check does not reach.
    let mut b = cli::Batch::new("", "");
    b.add(
        "an owning constant built from a run-time value",
        "extern \"C\" { fn rand() i32; }\nfn mk() Vector<i32> {\n    let mut v = Vector::<i32>::new();\n    v.push(unsafe rand());\n    return v;\n}\nconst V: Vector<i32> = mk();\nfn main() i32 { return 0; }\n",
        "cannot be evaluated at compile time",
    );
    // Inline assembly has no compile-time meaning either: a constant cannot be built from it.
    b.add(
        "a constant built from inline assembly",
        "fn mk() i64 {\n    let mut o: i64 = 0;\n    unsafe { asm(\"mov %0, #1\" : \"=r\"(o)); }\n    return o;\n}\nconst V: i64 = mk();\nfn main() i32 { return V as i32; }\n",
        "cannot be evaluated at compile time",
    );
    let bp = cli::proj_new();
    bp.expect_batch(b);
}

const BC_PRUNE: str = M"(@platform(windows)
fn win_only() i32 {
    return 10;
}

@platform(linux)
fn lin_only() i32 {
    return 20;
}

@platform(macos)
fn mac_only() i32 {
    return 30;
}

fn pick() i32 {
    if PLATFORM == Platform::Windows {
        return win_only();
    } else if PLATFORM == Platform::Linux {
        return lin_only();
    } else if (PLATFORM == Platform::MacOS) && !TEST {
        return mac_only();
    }
    return 40;
}

fn arch() i32 {
    return switch ARCH {
        X86_64 => 1,
        AArch64 | Wasm32 => 2,
    };
}

fn main() i32 {
    let base = switch PLATFORM {
        Windows | Linux | MacOS => 0,
        _ => 100,
    };
    return base + pick() + arch();
}
)";

// The platform filter decides an `if` chain or a `switch` over the build constants before name
// resolution: the removed branches call `@platform` items of other targets, which do not exist there.
@test
fn build_constants_prune_other_platforms() {
    let p = cli::proj_new();
    p.mkfile("main.spc", BC_PRUNE);
    assert(p.compile_flags("--target=windows", "main.spc").ok(), "windows transpiles");
    assert(!p.gen_has("main.c", "lin_only") && !p.gen_has("main.c", "mac_only"));
    assert(p.compile_flags("--target=linux", "main.spc").ok(), "linux transpiles");
    assert(!p.gen_has("main.c", "win_only") && !p.gen_has("main.c", "mac_only"));
    if cli::on_wasm() {
        return;
    }
    assert(p.native_build("", "main.spc").ok());
    let hp = unsafe shim::sc_host_platform();
    let want = if hp == 0 {
        10
    } else if hp == 2 {
        20
    } else {
        30
    };
    let wa = if unsafe shim::sc_host_arch() == 0 {
        1
    } else {
        2
    };
    assert_eq(p.run_bin(), want + wa);
}

// TEST is true only in a `--test` build.
@test
fn build_constant_test_follows_the_test_flag() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(fn main() i32 {
    if TEST {
        return 1;
    }
    return 0;
}

@test
fn sees_test() {
    assert(TEST);
}
)",
    );
    let t = p.test_file("--quiet", "main.spc", "");
    assert(t.ok(), "the test sees TEST");
    assert(t.out_has("1 passed"));
    if cli::on_wasm() {
        return;
    }
    assert(p.native_build("", "main.spc").ok());
    assert_eq(p.run_bin(), 0);
}

// POINTER_WIDTH and ENDIAN follow the target: the untaken branch is not emitted.
@test
fn build_constants_follow_the_target() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(fn width() i32 {
    if POINTER_WIDTH == 32 {
        return 3232;
    }
    return 6464;
}

fn order() i32 {
    return if ENDIAN == Endian::Little {
        1111
    } else {
        2222
    };
}

fn main() i32 {
    return width() + order();
}
)",
    );
    assert(p.compile_flags("--target=wasm", "main.spc").ok(), "wasm transpiles");
    assert(p.gen_has("main.c", "3232") && !p.gen_has("main.c", "6464"));
    assert(p.gen_has("main.c", "1111") && !p.gen_has("main.c", "2222"));
    if cli::on_wasm() {
        return;
    }
    assert(p.compile("main.spc").ok());
    assert(p.gen_has("main.c", "6464") && !p.gen_has("main.c", "3232"));
}

const BC_PROFILE: str = M"(fn level() i32 {
    if PROFILE == "release" {
        return 7003;
    }
    return 7001;
}

fn tag() i32 {
    return switch PROFILE {
        "debug" => 7110,
        "release" => 7130,
        _ => 7150,
    };
}

fn config_flags() i32 {
    let mut n = 0;
    if LOCKDEP {
        n += 8303;
    }
    if !OVERFLOW_CHECKS {
        n += 8404;
    }
    return n % 7;
}

fn main() i32 {
    let _ = config_flags();
    return level() - 7000 + tag() - 7100;
}
)";

// PROFILE, LOCKDEP, and OVERFLOW_CHECKS fold after type checking: each profile emits only its own
// branches into its own tree and runs its selected branch.
@test
fn build_constants_follow_the_profile() {
    let p = cli::proj_new();
    p.mkfile(
        "build.toml",
        "bin = \"bin\"\nroot = \"main.spc\"\n\n[profile.ld]\nlockdep = true\n\n[profile.wrap]\noverflow-checks = false\n",
    );
    p.mkfile("main.spc", BC_PROFILE);
    let root = p.dir();
    if !cli::on_wasm() {
        for (prof, code) in [("debug", 11), ("release", 33)] {
            assert(cli::superc_in(root, format("build --no-lint --profile={} -o bin", prof).as_str()).ok());
            assert_eq(p.run_bin(), code);
        }
    }
    let cases: [](str, str) = [
        ("debug", "7001 7110"),
        ("ld", "7001 7150 8303"),
        ("release", "7003 7130"),
        ("wrap", "7001 7150 8404"),
    ];
    let all: []str = ["7001", "7003", "7110", "7130", "7150", "8303", "8404"];
    for i in 0..cases.len() {
        let (prof, want) = cases[i];
        let label = format("the build of profile '{}'", prof);
        assert(
            cli::superc_in(root, format("build --no-lint --profile={} --emit-c", prof).as_str()).ok(),
            label.as_str(),
        );
        let c = cli::read_text(format("{}/build/{}/raw/main.c", root, prof).as_str());
        for k in 0..all.len() {
            let branch = format("profile '{}' emits the branch {} exactly when it sets its constant", prof, all[k]);
            assert(c.as_str().contains(all[k]) == want.contains(all[k]), branch.as_str());
        }
    }
    // The debug tree is untouched by the release build.
    assert(p.gen_has("main.c", "7001"));
}

// The run-time arithmetic rules (types.md "Arithmetic Semantics"), with the constant evaluator's answers
// asserted in the same program: the narrow wrapping methods and `<<` `~` truncate at the width, a widened
// operand computes at the result's width, a float `%` keeps the dividend's sign, a float-to-integer cast
// saturates, `char` is unsigned. Signed overflow (cases 1
// to 8, the last a `+=` loop step) and unsigned overflow (cases 16 to 22: each width, `-=` and a `+=` loop
// step) trap with overflow checks (including `release`) and wrap under explicit `overflow-checks = false`; division by zero,
// MIN / -1 and out-of-range shifts (cases 9 to 15) trap under both.
const ARITH_RULES: str = M"(import stdlib;
static mut I32: i32 = i32::MAX;
static mut I32MIN: i32 = i32::MIN;
static mut I64MIN: i64 = i64::MIN;
static mut I8V: i8 = i8::MAX;
static mut I16V: i16 = i16::MIN;
static mut ZERO: i32 = 0;
static mut NEG1: i32 = -1;
static mut U32V: u32 = 1;
static mut C40: u32 = 40;
static mut B0: u8 = 0;
static mut B1: u8 = 1;
static mut B2: u8 = 2;
static mut B3: u8 = 3;
static mut H0: u16 = 0;
static mut H2: u16 = 2;
static mut BIG: f64 = 1e20;
static mut F: f64 = -7.5;
static mut C200: i32 = 200;
static mut P399: f64 = 3.99;
static mut B255: u8 = 255;
static mut H1: u16 = 1;
static mut U32M: u32 = 4294967295;
static mut U64M: u64 = 18446744073709551615;
static mut UZ: usize = 0;

// The narrow wrapping methods, `<<` and `~` truncate at the width, at compile time and at run time.
fn nsub(b: u16) u16 { return b.wrapping_sub(1) / 2; }
fn nadd(b: u8) u8 { return b.wrapping_add(255) / 2; }
fn nmul(b: u16) u16 { return b.wrapping_mul(65535) >> 1; }
fn nshl(b: u8) u8 { return (b << 7) >> 1; }
fn nneg(b: u8) u8 { return b.wrapping_neg() / 2; }
fn nnot(b: u8) u8 { return ~b / 2; }
static_assert(nsub(0) == 32767 && nadd(1) == 0 && nmul(2) == 32767, "narrow wrapping + - * truncate at the width");
static_assert(nshl(3) == 64 && nneg(2) == 127 && nnot(0) == 127, "narrow << wrapping_neg ~ truncate at the width");
// A narrower operand widens to the result's type: `u8 + u64` and `u8 | u64` compute at u64.
fn wadd(b: u8) u64 { return b + 1000u64; }
fn wor(b: u8) u64 { return b | 1u64 << 8; }
static_assert(wadd(255) == 1255 && wor(0) == 256, "a widened operand computes at the result's width");
static_assert(-7.5 % 2.0 == -1.5 && 7.5 % -2.0 == 1.5, "a float remainder has the dividend's sign");
static_assert(1e20 as i32 == i32::MAX && (0.0 - 1e20) as i64 == i64::MIN, "casts saturate");
static_assert((0.0 - 1e20) as u32 == 0 && 1e20 as u8 == 255 && (0.0 / 0.0) as i32 == 0, "casts saturate");
static_assert((1.0 / 0.0) as i16 == 32767 && 3.99 as u8 == 3 && (0.0 - 3.99) as i8 == -3, "casts truncate");
static_assert(200 as char as i32 == 200 && Reflect::type_info::<char>().kind == TypeTag::Uint, "char is unsigned");

fn main() i32 {
    let c = unsafe stdlib::atoi(stdlib::getenv("CASE"));
    if c == 0 {
        print("{} {} {} ", nsub(unsafe H0), nadd(unsafe B1), nmul(unsafe H2));
        print("{} {} {}\n", nshl(unsafe B3), nneg(unsafe B2), nnot(unsafe B0));
        print("{} {}\n", unsafe F % 2.0, (0.0 - unsafe F) % -2.0);
        let big = unsafe BIG;
        print("{} {} {} {}\n", big as i32, (0.0 - big) as i64, (0.0 - big) as u32, big as u8);
        let p = unsafe P399;
        print("{} {} {} {}\n", ((big - big) / (big - big)) as i32, (big / 0.0) as i16, p as u8, (0.0 - p) as i8);
        print("{}\n", unsafe C200 as u8 as char as i32);
        print("{} {}\n", wadd(unsafe B255), wor(unsafe B0));
    } else if c == 1 {
        print("{}\n", unsafe I32 + 1);
    } else if c == 2 {
        print("{}\n", unsafe I32MIN - 1);
    } else if c == 3 {
        print("{}\n", unsafe I32 * 2);
    } else if c == 4 {
        print("{}\n", -unsafe I64MIN);
    } else if c == 5 {
        print("{}\n", unsafe I8V + 1);
    } else if c == 6 {
        let mut x = unsafe I16V;
        x -= 1;
        print("{}\n", x);
    } else if c == 7 {
        print("{}\n", (unsafe I32MIN).abs());
    } else if c == 8 {
        let mut i = unsafe I32 - 1;
        while i > 0 {
            i += 1;
        }
        print("{}\n", i);
    } else if c == 9 {
        print("{}\n", 7 / unsafe ZERO);
    } else if c == 10 {
        print("{}\n", 7 % unsafe ZERO);
    } else if c == 11 {
        print("{}\n", unsafe I32MIN / unsafe NEG1);
    } else if c == 12 {
        print("{}\n", unsafe I32MIN % unsafe NEG1);
    } else if c == 13 {
        print("{}\n", unsafe U32V << unsafe C40);
    } else if c == 14 {
        print("{}\n", unsafe U32V >> unsafe C40);
    } else if c == 15 {
        print("{}\n", unsafe NEG1 << unsafe NEG1);
    } else if c == 16 {
        print("{}\n", unsafe B255 + 1);
    } else if c == 17 {
        print("{}\n", unsafe H0 - unsafe H1);
    } else if c == 18 {
        print("{}\n", unsafe U32M * 2);
    } else if c == 19 {
        print("{}\n", unsafe U64M + 1);
    } else if c == 20 {
        let mut z = unsafe UZ;
        z -= 1;
        print("{}\n", z);
    } else if c == 21 {
        let mut i: u8 = unsafe B255 - 5;
        while i > 0 {
            i += 1;
        }
        print("{}\n", i);
    } else if c == 22 {
        print("{}\n", unsafe B3 * 100);
    }
    return 0;
}
)";

@test
fn runtime_arithmetic_follows_the_profile() {
    let p = cli::proj_new();
    p.mkfile("main.spc", ARITH_RULES);
    // Off the wasm lane the two builds below compile the program.
    if cli::on_wasm() {
        assert(p.compile("main.spc").ok(), "the program compiles");
    }
    // Negating MIN overflows at compile time too.
    h::expect_err_msg(
        "negating MIN in a constant",
        "const M: i8 = -128;\nconst N: i8 = -M;\nfn main() i32 {\n    return N as i32;\n}\n",
        "error: constant 'N' cannot be evaluated at compile time: arithmetic overflow",
    );
    // Unsigned overflow in a constant expression is an error too, at every width.
    h::expect_err_msg(
        "a u8 constant past its range",
        "const C: u8 = 255 + 1;\nfn main() i32 {\n    return C as i32;\n}\n",
        "error: constant 'C' cannot be evaluated at compile time: arithmetic overflow",
    );
    h::expect_err_msg(
        "an unsigned subtraction below zero",
        "fn main() i32 {\n    let x: u32 = 0 - 231;\n    return x as i32;\n}\n",
        "error: this operation is undefined behavior when executed: arithmetic overflow",
    );
    h::expect_err_msg(
        "a u64 constant product past its range",
        "const fn twice(x: u64) u64 {\n    return x * 2;\n}\nconst C: u64 = twice(u64::MAX);\nfn main() i32 {\n    return C as i32;\n}\n",
        "error: constant 'C' cannot be evaluated at compile time: arithmetic overflow",
    );
    h::expect_err_msg(
        "a u32 addition past its range",
        "fn main() i32 {\n    let x: u32 = u32::MAX + 1;\n    let z: usize = 0;\n    return (x + (z - 1) as u32) as i32;\n}\n",
        "error: this operation is undefined behavior when executed: arithmetic overflow",
    );
    if cli::on_wasm() {
        return;
    }
    let root = p.dir();
    let checked: []str = [
        "",
        "add",
        "subtract",
        "multiply",
        "negate",
        "add",
        "subtract",
        "negate",
        "add",
        "add",
        "subtract",
        "multiply",
        "add",
        "subtract",
        "add",
        "multiply",
    ];
    let wrapped: []str = [
        "",
        "-2147483648",
        "2147483647",
        "-2",
        "-9223372036854775808",
        "-128",
        "32767",
        "-2147483648",
        "-2147483648",
        "0",
        "65535",
        "4294967294",
        "0",
        "18446744073709551615",
        "0",
        "44",
    ];
    let always: []str = [
        "divide by zero",
        "calculate the remainder with a divisor of zero",
        "divide with overflow",
        "calculate the remainder with overflow",
        "shift left with overflow",
        "shift right with overflow",
        "shift left with overflow",
    ];
    p.mkfile(
        "build.toml",
        "bin = \"bin\"\nroot = \"main.spc\"\n\n[profile.wrap]\nopt-level = 0\noverflow-checks = false\n",
    );
    for (prof, wraps) in [("release", false), ("wrap", true)] {
        let args = format("build --no-lint -fno-prove --profile={} -o bin", prof);
        assert(cli::superc_in(root, &args).ok(), args.as_str());
        let r0 = p.run_bin_env("CASE=0 ");
        assert(r0.ok(), "case 0 runs");
        assert(r0.out_shows("32767 0 32767 64 127 127"), "case 0's output");
        assert(r0.out_shows("-1.5 1.5"), "case 0's output");
        assert(r0.out_shows("2147483647 -9223372036854775808 0 255"), "case 0's output");
        assert(r0.out_shows("0 32767 3 -3"), "case 0's output");
        assert(r0.out_shows("200"), "case 0's output");
        assert(r0.out_shows("1255 256"), "case 0's output");
        for c in 1usize..23 {
            let mut env = String::new();
            env.format_into("CASE={} ", c);
            let r = p.run_bin_env(&env);
            let mut want = String::new();
            // Cases 16 to 22 follow 1 to 8 in the tables.
            let k = if c >= 16 {
                c - 7
            } else {
                c
            };
            if (c < 9 || c >= 16) && wraps {
                want.push_str(wrapped[k]);
                assert(r.ok(), env.as_str());
            } else if c < 9 || c >= 16 {
                want.format_into("attempt to {} with overflow", checked[k]);
                assert(r.exit != 0, env.as_str());
            } else {
                want.format_into("attempt to {}", always[c - 9]);
                assert(r.exit != 0, env.as_str());
            }
            assert(r.out_shows(&want), env.as_str());
        }
    }
}

// The C compiler never fuses a float multiply and subtract, also under `release`: a fused `a * a - c` keeps
// the 2^-60 that the rounded product drops. The operands come from argv, so the C compiler cannot fold them.
@test
fn release_float_has_no_contraction() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        "fn main(argv: Vector<str>) i32 {\n    let one = argv.len() as f64;\n    let a = 1.0 + one / 1073741824.0;\n    let c = 1.0 + one / 536870912.0;\n    if a * a - c == 0.0 {\n        return 0;\n    }\n    return 1;\n}\n",
    );
    let root = p.dir();
    let mut args = String::new();
    args.format_into("build --profile=release \"{}/main.spc\" -o \"{}/bin\"", root, root);
    assert(p.run_raw(&args).ok());
    assert_eq(p.run_bin(), 0);
}

// std's library integers follow the profile as the built-in ones do: `Int<N>` and `UInt<N>` overflow in
// `+ - *` and `pow` (cases 1 to 6 and 11 to 16, the last a `+=` at a width that is not a multiple of 64),
// and `Int<N>`'s `abs`, traps with overflow checks (including `release`) and wraps under `overflow-checks = false`; MIN / -1 and a zero divisor
// trap under both; the `wrapping_*`, `overflowing_*` and `saturating_*` methods (case 0) never trap; and at
// compile time the overflow is the built-in operators' "arithmetic overflow" error.
const INT_RULES: str = M"(import stdlib;
const PROD: i128 = i128::from_i64(-5) * i128::from_i64(3);
static_assert(PROD.to_i64() == -15, "i128 arithmetic evaluates at compile time");
const UDIFF: u128 = u128::max() - u128::one();
static_assert(UDIFF.limb(0) == 18446744073709551614 && UDIFF.limb(1) == 18446744073709551615, "u128 at compile time");

fn methods() String {
    let mx = u128::max();
    let one = u128::one();
    let two = u128::from_u64(2);
    let (s, so) = mx.overflowing_add(&two);
    return format(
        "{} {} {} {} {} {}",
        mx.wrapping_add(&one),
        u128::zero().wrapping_sub(&one),
        mx.saturating_mul(&two) == mx,
        two.wrapping_pow(129),
        s,
        so,
    );
}
fn methods_hold() bool {
    let mx = u128::max();
    let one = u128::one();
    let two = u128::from_u64(2);
    let (s, so) = mx.overflowing_add(&two);
    let (d, dO) = u128::zero().overflowing_sub(&one);
    return mx.wrapping_add(&one).is_zero() && mx.saturating_mul(&two).eq(&mx) && two.wrapping_pow(129).is_zero() && s.eq(&one) && so && d.eq(&mx) && dO;
}
static_assert(methods_hold(), "the methods never trap");

fn main() i32 {
    let c = unsafe stdlib::atoi(stdlib::getenv("CASE"));
    let one = i128::one();
    let uone = u128::one();
    if c == 0 {
        print("{} {}\n", methods(), methods_hold());
    } else if c == 1 {
        print("{}\n", i128::max() + one);
    } else if c == 2 {
        print("{}\n", i128::min() - one);
    } else if c == 3 {
        print("{}\n", i128::max() * i128::from_i64(2));
    } else if c == 4 {
        print("{}\n", i128::min().abs());
    } else if c == 5 {
        print("{}\n", i128::max().pow(2));
    } else if c == 6 {
        print("{}\n", i256::max() + i256::one());
    } else if c == 7 {
        print("{}\n", i128::min() / i128::from_i64(-1));
    } else if c == 8 {
        print("{}\n", i128::min() % i128::from_i64(-1));
    } else if c == 9 {
        print("{}\n", i128::one() / i128::zero());
    } else if c == 10 {
        print("{}\n", u128::one() % u128::zero());
    } else if c == 11 {
        print("{}\n", u128::max() + uone);
    } else if c == 12 {
        print("{}\n", u128::zero() - uone);
    } else if c == 13 {
        print("{}\n", u128::max() * u128::from_u64(2));
    } else if c == 14 {
        print("{}\n", u128::from_u64(2).pow(128));
    } else if c == 15 {
        print("{}\n", u256::zero() - u256::one());
    } else if c == 16 {
        let mut x = UInt::<100>::max();
        x += UInt::<100>::one();
        print("{}\n", x);
    }
    return 0;
}
)";

@test
fn library_int_overflow_follows_the_profile() {
    let p = cli::proj_new();
    p.mkfile("main.spc", INT_RULES);
    // Off the wasm lane the two builds below compile the program.
    if cli::on_wasm() {
        assert(p.compile("main.spc").ok(), "the program compiles");
    }
    h::expect_err_msg(
        "i128 MAX + 1 in a constant",
        "fn f() i128 {\n    return i128::max() + i128::one();\n}\n\nconst F: i128 = f();\n\nfn main() i32 {\n    return 0;\n}\n",
        "error: constant 'F' cannot be evaluated at compile time: arithmetic overflow",
    );
    h::expect_err_msg(
        "u128 0 - 1 in a constant",
        "fn f() u128 {\n    return u128::zero() - u128::one();\n}\n\nconst F: u128 = f();\n\nfn main() i32 {\n    return 0;\n}\n",
        "error: constant 'F' cannot be evaluated at compile time: arithmetic overflow",
    );
    h::expect_err_msg(
        "u256 two to the 256 in a constant",
        "const F: u256 = u256::from_u64(2).pow(256);\n\nfn main() i32 {\n    return 0;\n}\n",
        "error: constant 'F' cannot be evaluated at compile time: arithmetic overflow",
    );
    // Division traps as the built-in `/` does at compile time: MIN / -1 overflows, a zero divisor
    // divides by zero.
    h::expect_err_msg(
        "i128 MIN / -1 in a constant",
        "fn f() i128 {\n    return i128::min() / i128::from_i64(-1);\n}\n\nconst F: i128 = f();\n\nfn main() i32 {\n    return 0;\n}\n",
        "error: constant 'F' cannot be evaluated at compile time: arithmetic overflow",
    );
    h::expect_err_msg(
        "an i128 remainder by zero in a constant",
        "fn f() i128 {\n    return i128::one() % i128::zero();\n}\n\nconst F: i128 = f();\n\nfn main() i32 {\n    return 0;\n}\n",
        "error: constant 'F' cannot be evaluated at compile time: division by zero",
    );
    if cli::on_wasm() {
        return;
    }
    let root = p.dir();
    // Cases 11 to 16 follow 1 to 6 in the tables.
    let checked: []str = [
        "",
        "add",
        "subtract",
        "multiply",
        "negate",
        "multiply",
        "add",
        "add",
        "subtract",
        "multiply",
        "multiply",
        "subtract",
        "add",
    ];
    let wrapped: []str = [
        "",
        "-170141183460469231731687303715884105728",
        "170141183460469231731687303715884105727",
        "-2",
        "-170141183460469231731687303715884105728",
        "1",
        "-57896044618658097711785492504343953926634992332820282019728792003956564819968",
        "0",
        "340282366920938463463374607431768211455",
        "340282366920938463463374607431768211454",
        "0",
        "115792089237316195423570985008687907853269984665640564039457584007913129639935",
        "0",
    ];
    p.mkfile(
        "build.toml",
        "bin = \"bin\"\nroot = \"main.spc\"\n\n[profile.wrap]\nopt-level = 0\noverflow-checks = false\n",
    );
    for (prof, wraps) in [("release", false), ("wrap", true)] {
        let args = format("build --no-lint -fno-prove --profile={} -o bin", prof);
        assert(cli::superc_in(root, &args).ok(), args.as_str());
        // Division traps in every profile, with the built-in messages.
        let traps: []str = [
            "attempt to divide with overflow",
            "attempt to calculate the remainder with overflow",
            "attempt to divide by zero",
            "attempt to calculate the remainder with a divisor of zero",
        ];
        let r0 = p.run_bin_env("CASE=0 ");
        assert(r0.ok(), "case 0 runs");
        assert(r0.out_shows("0 340282366920938463463374607431768211455 true 0 1 true true"), "case 0's output");
        for c in 1usize..17 {
            let mut env = String::new();
            env.format_into("CASE={} ", c);
            let r = p.run_bin_env(&env);
            let mut want = String::new();
            let k = if c >= 11 {
                c - 4
            } else {
                c
            };
            if c >= 7 && c < 11 {
                want.push_str(traps[c - 7]);
                assert(r.exit != 0, env.as_str());
            } else if wraps {
                want.push_str(wrapped[k]);
                assert(r.ok(), env.as_str());
            } else {
                want.format_into("attempt to {} with overflow", checked[k]);
                assert(r.exit != 0, env.as_str());
            }
            assert(r.out_shows(&want), env.as_str());
        }
    }
}

// Literal-only arithmetic (types.md "Numeric Literals"): with a declared type it is computed in that type;
// without one, in the first of i32, i64 and u64 where no step overflows (f32, then f64, for a float
// expression). Compile time and run time agree.
const LIT_RULES: str = M"(static mut Y64: i64 = 3;
const DECL: i64 = 2000000000 * 2;
const MIN64: i64 = -9223372036854775807 - 1;
const NEG_MIN: i64 = -9223372036854775808;
const TOP: u64 = 1 << 63;
const WIDE_F: f64 = 1e30 * 1e10;
const FLT: f32 = 1.5 * 2.0;
static_assert(DECL == 4000000000 && MIN64 == NEG_MIN && TOP == 9223372036854775808, "declared types");
static_assert(2000000000 * 2 == 4000000000 && 2147483647 + 1 == 2147483648, "undeclared widening");
static_assert(-9223372036854775807 - 1 == MIN64 && FLT == 3.0, "i64 minimum and float operands");

fn main() i32 {
    let z: i64 = 2000000000 * 2;
    let w = 2000000000 * 2;
    let i = 2147483647 + 1;
    let im = i32::MAX + 1;
    let u = 9223372036854775807 + 1;
    let s = 1 << 40;
    let m = 1 << 31;
    let n: i64 = -(2000000000 * 2);
    let b: u8 = 2 + 3;
    let big = 1e39;
    let bigx = 1e30 * 1e10;
    let small = 1.5 * 2.0;
    let t = 2000000000 * 2 + unsafe Y64;
    static_assert(sizeof(w) == 8 && sizeof(i) == 8 && sizeof(im) == 8 && sizeof(u) == 8 && sizeof(s) == 8, "widened to 64 bits");
    static_assert(sizeof(m) == 4 && sizeof(b) == 1, "i32 and the declared u8");
    static_assert(sizeof(big) == 8 && sizeof(bigx) == 8 && sizeof(small) == 4, "f64 past the f32 range");
    print("{} {} {} {} {} {} {} {} {}\n", z, w, i, u, s, m, n, b, im);
    print("{} {} {} {} {} {}\n", big, bigx, small, t, DECL, MIN64);
    print("{} {} {}\n", TOP, WIDE_F, FLT);
    return 0;
}
)";

@test
fn literal_arithmetic_is_computed_in_its_type() {
    let p = cli::proj_new();
    p.mkfile("main.spc", LIT_RULES);
    // The build compiles the program the script compile would: the guest only compiles.
    if cli::on_wasm() {
        assert(p.compile("main.spc").ok(), "the program compiles");
    } else {
        let root = p.dir();
        let mut args = String::new();
        args.format_into("build \"{}/main.spc\" -o \"{}/bin\"", root, root);
        assert(p.run_raw(&args).ok(), "the program builds");
        let r = p.run_bin_env("");
        assert(r.ok(), "the program runs");
        assert(
            r.out_shows(
                "4000000000 4000000000 2147483648 9223372036854775808 1099511627776 -2147483648 -4000000000 5 2147483648",
            ),
        );
        assert(r.out_shows("1e+39 1e+40 3 4000000003 4000000000 -9223372036854775808"));
        assert(r.out_shows("9223372036854775808 1e+40 3"));
    }
    // A declared or suffixed type that overflows is an error, at run time and at compile time.
    h::expect_err_msg(
        "a declared i32 that overflows",
        "fn main() i32 {\n    let i: i32 = i32::MAX + 1;\n    return i;\n}\n",
        "error: this operation is undefined behavior when executed: arithmetic overflow",
    );
    h::expect_err_msg(
        "a suffixed i32 that overflows",
        "fn main() i32 {\n    let i = 2000000000i32 * 2;\n    return i;\n}\n",
        "error: this operation is undefined behavior when executed: arithmetic overflow",
    );
    h::expect_err_msg(
        "an i32 constant that overflows",
        "const C: i32 = i32::MAX + 1;\n\nfn main() i32 {\n    return C;\n}\n",
        "error: constant 'C' cannot be evaluated at compile time: arithmetic overflow",
    );
    // A literal past 64 bits that no wide expectation takes is the checker's error, also in a constant
    // initializer the evaluator runs.
    h::expect_err_msg(
        "a literal past 64 bits in a constant initializer",
        "fn f(x: u256) u256 {\n    return x;\n}\n\nconst C: u256 = f(123456789012345678901234567890123);\n\nfn main() i32 {\n    return 0;\n}\n",
        "error: integer literal is too large to fit in a 64-bit integer\n--> ",
    );
    // An integer literal never becomes a float: mixing the two kinds is a type error, in literal-only
    // arithmetic, beside a float value and against a declared float type.
    h::expect_err_msg(
        "integer literal arithmetic times a float literal",
        "fn main() i32 {\n    let x = (1 / 2) * 2.0;\n    return 0;\n}\n",
        "error: mismatched types: expected 'i32', found 'f32'",
    );
    h::expect_err_msg(
        "a float constant times an integer literal",
        "const F: f32 = 1.5 * 2;\n\nfn main() i32 {\n    return 0;\n}\n",
        "error: mismatched types: expected 'f32', found 'i32'",
    );
    h::expect_err_msg(
        "a float value times an integer literal",
        "fn main() i32 {\n    let y: f64 = 2.0;\n    let x = y * 2;\n    return 0;\n}\n",
        "error: mismatched types: expected 'f64', found 'i32'",
    );
    h::expect_err_msg(
        "an integer literal for a declared float",
        "fn main() i32 {\n    let f: f32 = 1 + 2;\n    let g: f32 = 1;\n    return 0;\n}\n",
        "error: mismatched types: expected 'f32', found 'i32'",
    );
}

// The builtin numeric types' MIN and MAX: Rust's values (a float's are the finite extremes), usable in
// constants, static_assert, const generics and array lengths; isize and usize follow the target's
// pointer width, at compile time too. In literal-only arithmetic they are literals of their value.
@test
fn builtin_numeric_limits() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(struct B<const N: i64> { pub x: i32 }
extend<const N: i64> B<N> { fn n(self: &Self) i64 { return N; } }
const WIDE: i64 = i32::MAX + 1;
static_assert(i8::MIN == -128 && i8::MAX == 127 && i16::MIN == -32768 && i16::MAX == 32767);
static_assert(i32::MIN == -2147483648 && i32::MAX == 2147483647 && WIDE == 2147483648);
static_assert(i64::MIN == -9223372036854775807 - 1 && i64::MAX == 9223372036854775807);
static_assert(u8::MIN == 0 && u8::MAX == 255 && u16::MAX == 65535 && u32::MAX == 4294967295);
static_assert(u64::MAX == 18446744073709551615 && usize::MAX == 18446744073709551615);
static_assert(isize::MIN == -9223372036854775807 - 1 && isize::MAX == 9223372036854775807);
static_assert(f32::MAX == 3.40282347e38 && f32::MIN == -3.40282347e38);
static_assert(f64::MAX == 1.7976931348623157e308 && f64::MIN == -1.7976931348623157e308);
fn main() i32 {
    let i = i32::MAX + 1;
    static_assert(sizeof(i) == 8);
    let a: [u8; u8::MAX as usize] = [0; u8::MAX as usize];
    let b = B::<{i32::MAX}> { x: 1 };
    let m = i32::MIN;
    print("{} {} {} {} {} {}\n", i, sizeof(a), b.n(), m, u64::MAX, i16::MIN);
    return 0;
}
)",
    );
    // Off the wasm lane the build below compiles the program.
    if cli::on_wasm() {
        assert(p.compile("main.spc").ok(), "the program compiles");
    }
    // wasm32: 32-bit isize and usize, checked by the constant evaluator.
    p.mkfile(
        "wasm.spc",
        "static_assert(usize::MAX == 4294967295 && isize::MIN == -2147483648 && isize::MAX == 2147483647);\n\nfn main() i32 {\n    return 0;\n}\n",
    );
    let root = p.dir();
    let mut wargs = String::new();
    wargs.format_into("build --emit-c \"{}/wasm.spc\" --target=wasm", root);
    assert(p.run_raw(&wargs).ok(), "the wasm32 limits check");
    // A declared type rejects the widened value.
    h::expect_err_msg(
        "a declared type rejects the widened value",
        "fn main() i32 {\n    let i: i32 = i32::MAX + 1;\n    return i;\n}\n",
        "error: this operation is undefined behavior when executed: arithmetic overflow",
    );
    if cli::on_wasm() {
        return;
    }
    let mut args = String::new();
    args.format_into("build \"{}/main.spc\" -o \"{}/bin\"", root, root);
    assert(p.run_raw(&args).ok(), "the program builds");
    let r = p.run_bin_env("");
    assert(r.ok(), "the program runs");
    assert(r.out_shows("2147483648 255 2147483647 -2147483648 18446744073709551615 -32768"), "the limits print");
}

@test
fn build_constant_mistakes_are_errors() {
    h::expect_err_msg(
        "an unknown Endian variant in a switch arm",
        "fn main() i32 {\n    return switch ENDIAN {\n        Little => 0,\n        Large => 1,\n    };\n}\n",
        "unknown Endian variant 'Large'; expected Little or Big",
    );
    h::expect_err_msg(
        "a local named TEST",
        "fn main() i32 {\n    let TEST = 1;\n    return TEST;\n}\n",
        "'TEST' is a reserved build constant name",
    );
    h::expect_err_msg(
        "an item named PLATFORM",
        "fn PLATFORM() i32 {\n    return 0;\n}\n\nfn main() i32 {\n    return 0;\n}\n",
        "'PLATFORM' is a reserved build constant name",
    );
    h::expect_err_msg(
        "a parameter named POINTER_WIDTH",
        "fn f(POINTER_WIDTH: i32) i32 {\n    return POINTER_WIDTH;\n}\n\nfn main() i32 {\n    return f(0);\n}\n",
        "'POINTER_WIDTH' is a reserved build constant name",
    );
    // The enums' names are reserved too: a `Platform` of the program's own would make the filter
    // decide `PLATFORM == Platform::Windows` against std's `Platform` without a type check.
    h::expect_err_msg(
        "an enum named Platform",
        "enum Platform { Windows, Other }\n\nfn main() i32 {\n    if PLATFORM == Platform::Windows {\n        return 1;\n    }\n    return 0;\n}\n",
        "'Platform' is a reserved build constant type name",
    );
    h::expect_err_msg(
        "a struct named Arch",
        "struct Arch { pub w: i32 }\n\nfn main() i32 {\n    return 0;\n}\n",
        "'Arch' is a reserved build constant type name",
    );
    h::expect_err_msg(
        "a type parameter named Endian",
        "fn f<Endian>(x: Endian) Endian {\n    return x;\n}\n\nfn main() i32 {\n    return f(0);\n}\n",
        "'Endian' is a reserved build constant type name",
    );
    // The profile names are the build's: a build checks them.
    let p = cli::proj_new();
    let mut b = cli::Batch::new("", "");
    b.add(
        "an unknown profile in a comparison",
        "fn main() i32 {\n    if PROFILE == \"relase\" {\n        return 1;\n    }\n    return 0;\n}\n",
        "unknown profile 'relase'; this build knows",
    );
    b.add(
        "an unknown profile in a switch arm",
        "fn main() i32 {\n    return switch PROFILE {\n        \"debug\" => 0,\n        \"bogus\" => 1,\n        _ => 2,\n    };\n}\n",
        "unknown profile 'bogus'",
    );
    p.expect_batch(b);
}

// The exit-code and trap cases of the provider functions above, one program per group (`h::ExitBatch`).
@test
fn exit_cases_00() {
    let mut b = h::ExitBatch::new();
    ctfe_hardening_runs(&mut b);
    const_fn_semantics_runs(&mut b);
    local_consts_run(&mut b);
    b.run();
}
