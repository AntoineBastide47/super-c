// The LIR optimizer (`lir::opt`) and inliner (`lir::inline`): after `optimize` each body still verifies,
// the evaluator gives the same results, and each transform happens where it is sound and only there.
import lir::ir as *;
import lir::verify as verify;
import lir::print as lprint;
import lir::parse as lparse;
import lir::eval as leval;
import lir::opt as lopt;
import lir::run as lrun;
import lir::hold as lhold;
import lir::inline as il;
import lir::loops as lu;
import tests::harness as h;
import tests::cli_harness as cli;
import tests::codegen::lir_harness as lh;
import target::table as tgt;
import target::native as nat;
import codegen::place as place;
import std::cpu;
import std::cpu::detect as detect;

// Package text `text` read, then optimized: each body verifies before and after.
fn optimized(text: str) (Package, Package) {
    return optimized_fm(text, 0, false);
}

// `optimized` with the float rewrites `fm` (`FM_*`) allowed, and a fused multiply-add when `fma`.
fn optimized_fm(text: str, fm: u8, fma: bool) (Package, Package) {
    return optimized_with(text, fm, fma, 0);
}

// `optimized_fm` with `vector` vectors interleaved (`lu::Budgets`): straight-line values pack too.
fn optimized_with(text: str, fm: u8, fma: bool, vector: u32) (Package, Package) {
    return optimized_loops(
        text,
        fm,
        fma,
        lu::Budgets {
            peel: 0,
            partial: 0,
            version: 0,
            version_checks: u32::MAX,
            unswitch: 0,
            rotate: 0,
            vector: vector,
            interleave: vector,
            fin: 0,
        },
    );
}

// `optimized_fm` with the loop transforms' budgets `bu`.
fn optimized_loops(text: str, fm: u8, fma: bool, bu: lu::Budgets) (Package, Package) {
    return optimized_cfg(text, fm, fma, il::SPEED, bu);
}

fn optimized_cfg(text: str, fm: u8, fma: bool, inl: il::Budget, bu: lu::Budgets) (Package, Package) {
    return optimized_split(text, fm, fma, inl, bu, false, false);
}

// `optimized_cfg` with each 128-bit integer split into its two words when `pairs` (`Package.pairs`), the
// switches lowered to compares and branches when `switches` (`Package.switch_tree`).
fn optimized_split(text: str, fm: u8, fma: bool, inl: il::Budget, bu: lu::Budgets, pairs: bool, switches: bool) (
    Package,
    Package
) {
    let mut err = String::new();
    let q = lparse::parse(text, &mut err);
    assert(q.is_some(), err.as_str());
    let before = q.unwrap();
    let mut after = lparse::parse(text, &mut err).unwrap();
    after.fmath = fm;
    after.cpu.fma = fma;
    after.pairs = pairs;
    after.switch_tree = switches;
    let none = Vector::<bool>::new();
    lrun::optimize(&mut after, &none, lopt::Config { inline: inl, loops: bu });
    verified(&after);
    return (before, after);
}

// `optimized` when the caller needs only the optimized package (parses once).
fn optimized_only(text: str) Package {
    let mut err = String::new();
    let q = lparse::parse(text, &mut err);
    assert(q.is_some(), err.as_str());
    let mut after = q.unwrap();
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
    lrun::optimize(&mut after, &none, lopt::Config { inline: il::SPEED, loops: bu });
    verified(&after);
    return after;
}

// Identical instance bodies at one level form a class whose first body alone runs the passes; the others
// take its result (`Run::copies`). A unit's own function (`Sym.own`: a cached unit holds its object) and a
// body that differs stay out, and the copy is the body the passes give: the own function's, which ran them.
@test
fn identical_instance_bodies_optimize_once() {
    let text = M"(lir ptr 8
sym @a fn global
sym @b fn global
sym @c fn global
sym @d fn global
fn @a
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 3
  v2 = mul.i64 v0, v1
  v3 = add.i64 v2, v1
  v4 = add.i64 v3, v1
  ret v4
fn @b
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 3
  v2 = mul.i64 v0, v1
  v3 = add.i64 v2, v1
  v4 = add.i64 v3, v1
  ret v4
fn @c
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 3
  v2 = mul.i64 v0, v1
  v3 = add.i64 v2, v1
  v4 = add.i64 v3, v1
  ret v4
fn @d
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 4
  v2 = mul.i64 v0, v1
  v3 = add.i64 v2, v1
  v4 = add.i64 v3, v1
  ret v4
)";
    let mut err = String::new();
    let mut pk = lparse::parse(text, &mut err).unwrap();
    let c = pk.find_symbol("c");
    pk.syms.index_mut(c as usize).own = true;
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
    let mut r = lrun::Run::new(&mut pk, &none, lopt::Config { inline: il::SPEED, loops: bu, jobs: 1 });
    assert_eq(r.copies(), 1);
    for k in 0..r.order.len() {
        r.job(r.order[k]);
    }
    r.finish(&mut pk);
    verified(&pk);
    assert(body_of(&pk, "b").same(body_of(&pk, "c")), "the copy is the body the passes give");
    assert(body_of(&pk, "a").same(body_of(&pk, "b")), "the copy is its class's first body");
    assert(!body_of(&pk, "d").same(body_of(&pk, "a")), "a body that differs runs its own passes");
}

// The body of function `name` of `pk`.
const fn body_of<'a>(pk: &'a Package, name: str) &'a Body {
    return &pk.bodies[pk.syms[pk.find_symbol(name) as usize].def as usize];
}

// Each function of `p` verifies.
fn verified(p: &Package) {
    let mut v = verify::Verifier::new();
    for i in 0..p.syms.len() {
        let s = p.syms[i];
        if s.def != NONE && s.kind == SK_FUNC {
            let b = &p.bodies[s.def as usize];
            assert(v.check(p, p.spell(s.name), b) && v.check_calls(p, p.spell(s.name), b), v.err.as_str());
        }
    }
}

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

// The text of function `name` of `p`.
fn text_of(p: &Package, name: str) String {
    let si = p.find_symbol(name);
    assert(si != NONE, name);
    let s = p.syms[si as usize];
    assert(s.def != NONE && s.kind == SK_FUNC, name);
    let mut out = String::new();
    lprint::print_body(p, name, &p.bodies[s.def as usize], &mut out);
    let nl = out.as_str().find("\n");
    assert(nl >= 0, name);
    return String::from_str(out.as_str().slice(nl as usize + 1, out.len()));
}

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

// Function `name` of `before` and of `after` on arguments `args` end alike, with value `want`.
fn same_result(before: &Package, after: &Package, name: str, args: []u64, want: u64) {
    let mut e = leval::Eval::new(before);
    let o = e.run(before.find_symbol(name), args);
    let mut e2 = leval::Eval::new(after);
    let o2 = e2.run(after.find_symbol(name), args);
    assert_eq(o.kind, leval::EV_OK);
    assert_eq(o2.kind, leval::EV_OK);
    assert_eq(o.value, want);
    assert_eq(o2.value, want);
}

// Batched release-profile LIR optimization program covering constant-arg specialization, mut-view header
// preservation, vector first-growth inlining, loop branch merging, tail-recursion slice register carry,
// per-statement temporary slots, `@associative_math`, scope slot sharing & dead store elimination,
// raw-pointer inbounds compare folding, enum tag range loads, loop load hoisting past push, truncate(0),
// scalar array fills, string switches & byte dispatch, and sole-conformance direct dyn calls.
const RELEASE_OPT_BATCH: str<'static> = M"(static mut OPT_SINK: usize = 0;

@noinline
fn opt_cp_opr<T>(x: T) T {
    unsafe OPT_SINK += 1;
    return x;
}

@noinline
fn opt_cp_mode(x: u32, m: u32) u32 {
    if m == 3 {
        return x * 5;
    }
    return x / m + x % m;
}

@noinline
fn opt_cp_scaled(n: u32, k: u32) u32 {
    if n == 0 {
        return 0;
    }
    return k + opt_cp_scaled(n - 1, k);
}

@noinline
fn opt_cp_seven<T>(x: u32) u32 {
    return opt_cp_mode(x, 7);
}

@noinline
fn opt_hdr_elems(mut a: []mut i64) i64 {
    a[6] = 1;
    let r = &mut a[2];
    *r = 4;
    a[5] = 1;
    return 13;
}

@noinline
fn opt_hdr_rebound(mut a: []mut i64, n: usize) i64 {
    a = a.index_range_mut(0..n);
    a[0] = 1;
    return 1;
}

@noinline
fn opt_hdr_captured<'a>(mut a: []'a mut i64, short: []'a mut i64) i64 {
    a[3] = 1;
    let mut f = || {
        a = short;
    };
    f();
    a[0] = 1;
    return 1;
}

@noinline
fn opt_two(x: u32) u32 {
    let mut v = Vector::<u32>::new();
    v.push(x);
    v.push(x + 1);
    return v[0] + v[1];
}

@noinline
fn opt_two_more(v: &mut Vector<u32>, x: u32) {
    v.push(x);
}

@noinline
fn opt_bump(s: []mut u32, f: bool) {
    for k in 0..s.len() {
        if f {
            s[k] = s[k].wrapping_add(1);
        } else {
            s[k] = s[k].wrapping_sub(1);
        }
    }
}

@noinline
fn opt_slsum(s: []u32, acc: u32) u32 {
    if s.len() == 0 {
        return acc;
    }
    return opt_slsum(s[1..s.len()], acc.wrapping_add(s[0]));
}

enum OptJ {
    Str(String),
    Num(i64),
}

@noinline
@noreturn
fn opt_fail(m: &str) {
    panic(*m);
}

@noinline
fn opt_sc_get(j: &OptJ) str {
    return switch j {
        Str(s) => s.as_str(),
        _ => opt_fail(&"not a string"),
    };
}

@noinline
@associative_math
fn opt_am_fast(s: []f32) f32 {
    let mut t: f32 = 0.0;
    for i in 0..s.len() {
        t += s[i];
    }
    return t;
}

@noinline
fn opt_am_exact(s: []f32) f32 {
    let mut t: f32 = 0.0;
    for i in 0..s.len() {
        t += s[i];
    }
    return t;
}

fn opt_am_inner(s: []f32) f32 {
    let mut t: f32 = 0.0;
    for i in 0..s.len() {
        t += s[i];
    }
    return t;
}

@noinline
@associative_math
fn opt_am_outer(s: []f32) f32 {
    return opt_am_inner(s) * 2.0;
}

struct OptBig {
    a: [u64; 16],
    n: u64,
}

@noinline
fn opt_sc_fill(b: &mut OptBig, k: u64) {
    for i in 0..16 {
        b.a[i] = k + i as u64;
    }
}

@noinline
fn opt_sc_sum(b: &OptBig) u64 {
    let mut s = b.n;
    for i in 0..16 {
        s += b.a[i];
    }
    return s;
}

@noinline
fn opt_sc_seq(k: u64) u64 {
    let mut t: u64 = 0;
    {
        let mut x = OptBig { a: [0; 16], n: 1 };
        opt_sc_fill(&mut x, k);
        t += opt_sc_sum(&x);
        x.n = 7;
    }
    {
        let mut y = OptBig { a: [0; 16], n: 2 };
        opt_sc_fill(&mut y, k + 1);
        y.n = 9;
        t += opt_sc_sum(&y);
    }
    return t;
}

@noinline
fn opt_sc_both(k: u64) u64 {
    let mut x = OptBig { a: [0; 16], n: 1 };
    opt_sc_fill(&mut x, k);
    let mut y = OptBig { a: [0; 16], n: 2 };
    opt_sc_fill(&mut y, k + 1);
    return opt_sc_sum(&x) + opt_sc_sum(&y);
}

@noinline
fn opt_raw_before(p: *const u32, i: usize, n: usize) bool {
    return unsafe { (p + i) < (p + n) };
}

enum OptColor {
    Red,
    Green,
    Blue,
    Black,
}

enum OptShape {
    Circle(f64),
    Rect(f64, f64),
    Dot,
}

enum OptSigned {
    Low = -1,
    Zero,
    One,
}

@noinline
fn opt_tag_name(c: &OptColor) i32 {
    return switch *c {
        OptColor::Red => 10,
        OptColor::Green => 27,
        OptColor::Blue => 33,
        OptColor::Black => 41,
    };
}

@noinline
fn opt_tag_small(c: &OptColor) bool {
    return (*c as i32) < 4;
}

@noinline
fn opt_tag_area(s: &OptShape) f64 {
    return switch *s {
        OptShape::Circle(r) => r * r,
        OptShape::Rect(a, b) => a * b,
        OptShape::Dot => 0.0,
    };
}

@noinline
fn opt_tag_signed(s: &OptSigned) i32 {
    return *s as i32 + 1;
}

struct OptQ {
    a: Vector<u32>,
    b: Vector<u32>,
    c: Vector<u32>,
    d: Vector<u32>,
}

struct OptS {
    q0: OptQ,
    q1: OptQ,
    q2: OptQ,
    q3: OptQ,
    q4: OptQ,
    q5: OptQ,
    q6: OptQ,
    q7: OptQ,
    q8: OptQ,
    q9: OptQ,
    q10: OptQ,
    q11: OptQ,
    q12: OptQ,
    q13: OptQ,
    q14: OptQ,
    q15: OptQ,
    q16: OptQ,
    q17: OptQ,
    live: Vector<bool>,
    work: Vector<u32>,
    uses: Vector<u32>,
}

extend OptS {
    fn mark(self: &mut Self, x: u32) {
        if !self.live[x as usize] {
            self.live[x as usize] = true;
            self.work.push(x);
        }
    }

    @noinline
    fn opt_mark_all(self: &mut Self, first: u32) {
        self.work.truncate(0);
        self.work.reserve(4);
        self.work.push(first);
        for u in 0..self.uses.len() {
            self.mark((self.uses[u] + self.uses[0]) % 31);
        }
        self.work.truncate(self.work.len() - 1);
    }

    @noinline
    fn opt_mark_rest(self: &mut Self, first: u32) {
        self.work.push(first);
        for u in 0..self.uses.len() {
            self.mark(self.uses[u]);
        }
    }
}

@noinline
fn opt_clear_all(v: &mut Vector<u32>) {
    v.truncate(0);
}

@noinline
fn opt_fill_count(a: []*mut u8, x: *mut u8) usize {
    let mut n: usize = 0;
    for i in 0..a.len() {
        if a[i] == x {
            n += 1;
        }
    }
    return n;
}

@noinline
fn opt_fill_nulls() usize {
    let f = [null as *mut u8; 40];
    return opt_fill_count(f[0..40], null);
}

@noinline
fn opt_fill_same(x: *mut u8) usize {
    let f = [x; 40];
    return opt_fill_count(f[0..40], x);
}

@noinline
fn opt_sw_kw(s: str) u32 {
    let r: u32 = switch s {
        "fn" => 1,
        "let" => 2,
        "mut" => 3,
        "match" => 4,
        "while" => 5,
        "struct" => 6,
        "interface" => 7,
        _ => 0,
    };
    return r;
}

@noinline
fn opt_sd_kw(s: str) u32 {
    return switch s {
        "return" => 1,
        "struct" => 2,
        "extend" => 3,
        "import" => 4,
        "abcx" => 5,
        "abcy" => 6,
        "abdz" => 7,
        "" => 8,
        "a" => 9,
        _ => 0,
    };
}

@noinline
fn opt_sd_esc(s: str) u32 {
    return switch s {
        "a\\tb" => 1,
        "fn" => 2,
        "let" => 3,
        "mut" => 4,
        _ => 0,
    };
}

interface OptNamed {
    fn tag(self: &Self) u64 {
        return 5;
    }
}

interface OptBase {
    fn a(self: &Self) u64;
}

interface OptSub: OptBase {
    fn b(self: &Self) u64;
}

@derive(OptNamed)
struct OptA {
    pub v: u64,
}

struct OptB {
    pub v: u64,
}

extend OptB as OptNamed {
    fn tag(self: &Self) u64 {
        return self.v;
    }
}

struct OptX {
    pub v: u64,
}

extend OptX as OptBase {
    fn a(self: &Self) u64 {
        return self.v + 1;
    }
}

extend OptX as OptSub {
    fn b(self: &Self) u64 {
        return self.v + 2;
    }
}

@noinline
fn opt_sole_calls(d: &dyn OptNamed, e: &dyn OptBase, s: &dyn OptSub) u64 {
    return d.tag() + e.a() * 100 + s.b() * 10000;
}

@noinline
fn run_marks() {
    let mut s = OptS {
        q0: OptQ { a: Vector::<u32>::new(), b: Vector::<u32>::new(), c: Vector::<u32>::new(), d: Vector::<u32>::new() },
        q1: OptQ { a: Vector::<u32>::new(), b: Vector::<u32>::new(), c: Vector::<u32>::new(), d: Vector::<u32>::new() },
        q2: OptQ { a: Vector::<u32>::new(), b: Vector::<u32>::new(), c: Vector::<u32>::new(), d: Vector::<u32>::new() },
        q3: OptQ { a: Vector::<u32>::new(), b: Vector::<u32>::new(), c: Vector::<u32>::new(), d: Vector::<u32>::new() },
        q4: OptQ { a: Vector::<u32>::new(), b: Vector::<u32>::new(), c: Vector::<u32>::new(), d: Vector::<u32>::new() },
        q5: OptQ { a: Vector::<u32>::new(), b: Vector::<u32>::new(), c: Vector::<u32>::new(), d: Vector::<u32>::new() },
        q6: OptQ { a: Vector::<u32>::new(), b: Vector::<u32>::new(), c: Vector::<u32>::new(), d: Vector::<u32>::new() },
        q7: OptQ { a: Vector::<u32>::new(), b: Vector::<u32>::new(), c: Vector::<u32>::new(), d: Vector::<u32>::new() },
        q8: OptQ { a: Vector::<u32>::new(), b: Vector::<u32>::new(), c: Vector::<u32>::new(), d: Vector::<u32>::new() },
        q9: OptQ { a: Vector::<u32>::new(), b: Vector::<u32>::new(), c: Vector::<u32>::new(), d: Vector::<u32>::new() },
        q10: OptQ { a: Vector::<u32>::new(), b: Vector::<u32>::new(), c: Vector::<u32>::new(), d: Vector::<u32>::new() },
        q11: OptQ { a: Vector::<u32>::new(), b: Vector::<u32>::new(), c: Vector::<u32>::new(), d: Vector::<u32>::new() },
        q12: OptQ { a: Vector::<u32>::new(), b: Vector::<u32>::new(), c: Vector::<u32>::new(), d: Vector::<u32>::new() },
        q13: OptQ { a: Vector::<u32>::new(), b: Vector::<u32>::new(), c: Vector::<u32>::new(), d: Vector::<u32>::new() },
        q14: OptQ { a: Vector::<u32>::new(), b: Vector::<u32>::new(), c: Vector::<u32>::new(), d: Vector::<u32>::new() },
        q15: OptQ { a: Vector::<u32>::new(), b: Vector::<u32>::new(), c: Vector::<u32>::new(), d: Vector::<u32>::new() },
        q16: OptQ { a: Vector::<u32>::new(), b: Vector::<u32>::new(), c: Vector::<u32>::new(), d: Vector::<u32>::new() },
        q17: OptQ { a: Vector::<u32>::new(), b: Vector::<u32>::new(), c: Vector::<u32>::new(), d: Vector::<u32>::new() },
        live: Vector::<bool>::new(),
        work: Vector::<u32>::new(),
        uses: Vector::<u32>::new(),
    };
    for k in 0..40u32 {
        s.live.push(false);
        s.uses.push(k * 7 % 31);
    }
    s.opt_mark_all(3);
    s.opt_mark_rest(5);
    println("{} {}", s.work.len(), s.work[s.work.len() - 1]);
}

fn main(argv: Vector<str>) i32 {
    let argc = argv.len();
    let ca = opt_cp_mode(opt_cp_opr::<u32>(10), 3) + opt_cp_mode(opt_cp_opr::<u32>(11), 3);
    let cb = opt_cp_scaled(opt_cp_opr::<u32>(4), 6);
    let cc = opt_cp_seven::<u8>(opt_cp_opr::<u32>(20));
    println("cp {} {} {}", ca, cb, cc);

    let mut hv = Vector::<i64>::new();
    let mut hw = Vector::<i64>::new();
    for k in 0..8 {
        hv.push(k as i64);
        hw.push(k as i64);
    }
    let hn = opt_hdr_elems(hv.as_mut_slice()) + opt_hdr_rebound(hv.as_mut_slice(), argc);
    println("hdr {}", hn + opt_hdr_captured(hv.as_mut_slice(), hw.as_mut_slice()));

    let mut tv = Vector::<u32>::new();
    for i in 0..100 {
        opt_two_more(&mut tv, i as u32);
    }
    println("two {} {}", opt_two(20), tv[99]);

    let mut bv = Vector::<u32>::new();
    for k in 0..37u32 {
        bv.push(k * 3 + 5);
    }
    opt_bump(bv.as_mut_slice(), true);
    opt_bump(bv.as_mut_slice(), argc == 0);
    opt_bump(bv.as_mut_slice(), true);
    let mut bt: u32 = 0;
    for k in 0..37usize {
        bt += bv[k] * (k as u32 + 1);
    }
    println("bump {}", bt);

    let slv: [u32; 64] = [3; 64];
    println("slsum {}", opt_slsum(slv[0..argc * 10], 0));

    let j = OptJ::Str(String::from_str("abc"));
    println("tmp {}", opt_sc_get(&j).len());

    let mut fa: [f32; 64] = [0.0; 64];
    for i in 0..64 {
        fa[i] = i as f32 * 0.5;
    }
    println(
        "am {} {} {} {}",
        opt_am_fast(fa[0..64]),
        opt_am_exact(fa[0..64]),
        opt_am_outer(fa[0..64]),
        opt_am_inner(fa[0..9]),
    );

    println("sc {} {}", opt_sc_seq(3), opt_sc_both(5));

    let ra: [u32; 4] = [1, 2, 3, 4];
    println("raw {} {}", opt_raw_before(&ra[0], 1, 3), opt_raw_before(&ra[0], 3, 1));

    let cs: [OptColor; 4] = [OptColor::Red, OptColor::Green, OptColor::Blue, OptColor::Black];
    for c in cs {
        print("{} {} ", opt_tag_name(&c), opt_tag_small(&c));
    }
    let ss: [OptShape; 3] = [OptShape::Circle(2.0), OptShape::Rect(2.0, 3.0), OptShape::Dot];
    for s in ss {
        print("{} ", opt_tag_area(&s));
    }
    let gs: [OptSigned; 3] = [OptSigned::Low, OptSigned::Zero, OptSigned::One];
    for g in gs {
        print("{} ", opt_tag_signed(&g));
    }
    println("");

    run_marks();

    let mut tr = Vector::<u32>::new();
    for k in 0..5u32 {
        tr.push(k);
    }
    tr.truncate(9);
    let tr_before = tr.len();
    tr.truncate(2);
    let tr_mid = tr.len();
    opt_clear_all(&mut tr);
    println("tr {} {} {}", tr_before, tr_mid, tr.len());

    let mut fb: u8 = 0;
    println("fill {} {}", opt_fill_nulls(), opt_fill_same(&mut fb));

    let sw_words: [str; 11] = ["fn", "let", "mut", "match", "while", "struct", "interface", "fm", "lex", "interfacf", ""];
    let mut sw_s: u64 = 0;
    for i in 0..11usize {
        sw_s = sw_s * 8 + opt_sw_kw(sw_words[i]) as u64;
    }
    println("sw {}", sw_s);

    let sd_words: [str; 22] = ["return", "struct", "extend", "import", "abcx", "abcy", "abdz", "", "a", "returm", "struc", "structs", "abcz", "abdx", "b", "impor", "importt", "exten", "a\\tb", "fn", "let", "mut"];
    let mut sd_s: u64 = 0;
    for i in 0..22usize {
        sd_s = sd_s.wrapping_mul(16).wrapping_add(opt_sd_kw(sd_words[i]) as u64).wrapping_mul(8).wrapping_add(opt_sd_esc(sd_words[i]) as u64);
    }
    println("sd {}", sd_s);

    let sn = argc as u64;
    let sa = OptA { v: sn };
    let sb = OptB { v: sn + 10 };
    let sx = OptX { v: sn };
    let ssub: &dyn OptSub = &sx;
    println("sole {} {}", opt_sole_calls(&sa, ssub, ssub), opt_sole_calls(&sb, &sx, ssub));
    return 0;
}
)";

// `copysign(1.0, x) < 0.0` (`f32::is_sign_negative` as `copysign_bits` expands it) is the test of `x`'s sign
// bit, `> 0.0` its negation, on any `x`: zeros, NaNs and infinities of either sign. A constant's bits read
// as a float, and the float negated, are constants.
@test
fn a_copysign_test_of_zero_is_a_sign_bit_test() {
    let src = M"(lir ptr 8
sym @neg fn global noinline
sym @pos fn global noinline
fn @neg
  sig (f32) -> i8
b0(v0: f32):
  v1 = fconst.f32 0x3f800000
  v2 = bitcast.i32 v1
  v3 = iconst.i32 2147483647
  v4 = and.i32 v2, v3
  v5 = bitcast.i32 v0
  v6 = iconst.i32 -2147483648
  v7 = and.i32 v5, v6
  v8 = or.i32 v4, v7
  v9 = bitcast.f32 v8
  v10 = fconst.f32 0x0
  v11 = fcmp.olt v9, v10
  ret v11
fn @pos
  sig (f32) -> i8
b0(v0: f32):
  v1 = iconst.i32 1073741824
  v2 = bitcast.i32 v0
  v3 = iconst.i32 -2147483648
  v4 = and.i32 v2, v3
  v5 = or.i32 v1, v4
  v6 = bitcast.f32 v5
  v7 = fconst.f32 0x80000000
  v8 = fneg.f32 v7
  v9 = fcmp.ogt v6, v8
  ret v9
)";
    let (b, a) = optimized(src);
    for f in ["neg", "pos"] {
        let t = text_of(&a, f);
        assert(!t.contains("fcmp") && !t.contains("bitcast.f32") && !t.contains("fneg"), t.as_str());
    }
    let xs: [u64; 8] = [0x80000000, 0, 0x7FC00000, 0xFFC00000, 0x7F800000, 0xFF800000, 0xBF800000, 0x00000001];
    for k in 0..8usize {
        let args: []u64 = [unsafe xs[k]];
        let neg = unsafe xs[k] >> 31;
        same_result(&b, &a, "neg", args, neg);
        same_result(&b, &a, "pos", args, 1 - neg);
    }
}

// The text of function `name` in `SC_LIR_PRINT` output `out`: to the next function.
fn printed<'a>(out: str<'a>, name: str) str<'a> {
    let head = format("fn @{}\n", name);
    let at = out.find(&head);
    if at < 0 {
        return "";
    }
    let rest = out.slice(at as usize, out.len());
    let end = rest.slice(1, rest.len()).find("\nfn @");
    return if end < 0 {
        rest
    } else {
        rest.slice(0, end as usize + 1)
    };
}

@test
fn release_opt_pipeline_end_to_end() {
    let text = h::same_and_printed("release opt batch", RELEASE_OPT_BATCH, "opt_");
    let t = text.as_str();
    // Constant-argument specialization.
    let m = printed(t, "opt_cp_mode.cp2");
    assert(
        m.contains("sig (i32) -> i32") && m.contains("mulo.u.i32") && !m.contains("udiv") && printed(t, "opt_cp_mode").contains(
            "udiv",
        ),
        "the copy of mode multiplies; mode keeps its division for the instance's call",
    );
    assert(printed(t, "opt_cp_scaled.cp2").contains("sig (i32) -> i32"), "the recursion's copy takes the count alone");
    // Element-only `mut` view parameter keeps its header.
    assert(
        printed(t, "opt_hdr_elems").contains("ref p0 8 inner noalias") && !printed(t, "opt_hdr_rebound").contains(
            "ref p0 8 inner",
        ) && !printed(t, "opt_hdr_captured").contains("ref p0 8 inner"),
        "the element-only `mut` view keeps its header; the reassigned and the captured ones do not",
    );
    // A new vector's first growth inlines and its buffer goes.
    let two = printed(t, "opt_two");
    assert(
        two.len() != 0 && !two.contains("call") && !two.contains("load") && !two.contains("store") && !two.contains(
            "slot",
        ),
        "no allocation, growth, free or memory access",
    );
    let more = printed(t, "opt_two_more");
    assert(
        more.contains("grow_for") && !more.contains("realloc"),
        "a push onto a vector of unknown capacity calls the growth",
    );
    // Sides that add and subtract one merge.
    let bump = printed(t, "opt_bump");
    assert(
        bump.contains("select.i32") && bump.contains("add.v4i32") && !bump.contains("sub.v4i32"),
        "one loop adds the select",
    );
    // Tail recursion copy carries its slice in registers.
    let slc = printed(t, "opt_slsum.cp2");
    assert(slc.contains("sig (l0) -> i32") && !slc.contains("store"), "the copy stores nothing");
    // Per-statement temporaries take slots of their own.
    let scg = String::from_str(printed(t, "opt_sc_get"));
    assert(
        count_of(&scg, "store") == 4 && count_of(&scg, "memcpy") == 0,
        "the message's two stores and the result's two",
    );
    // `@associative_math` reassociates its function alone.
    let fast = printed(t, "opt_am_fast");
    let exact = printed(t, "opt_am_exact");
    let outer = printed(t, "opt_am_outer");
    assert(
        fast.contains("reduce_add") && fast.contains("fmath 1") && !exact.contains("reduce_add") && !exact.contains(
            "fmath",
        ) && outer.contains("call") && !outer.contains("reduce_add"),
        "the attributed function's sum reassociates; the others add in order",
    );
    h::expect_err_msg(
        "associative_math on struct",
        "@associative_math\nstruct S {\n    x: f32,\n}\n\nfn main() i32 {\n    return 0;\n}\n",
        "may only be applied to a function with a body",
    );
    // Scope locals share slots and drop dead stores.
    let seq = printed(t, "opt_sc_seq");
    let both = printed(t, "opt_sc_both");
    assert(
        seq.contains("slot s0 size 136") && !seq.contains("slot s1") && !seq.contains("iconst.i64 7") && seq.contains(
            "iconst.i64 9",
        ) && both.find("size 136") != String::from_str(both).rfind("size 136") as isize,
        "the scopes share a slot; the dead store goes, the read one stays; overlapping locals keep two",
    );
    // Raw pointers of one base compare as their indices.
    let raw = printed(t, "opt_raw_before");
    assert(raw.contains("icmp.slt") && !raw.contains("ptradd"), "the comparison of the addresses is one of the indices");
    // Enum tags load with their greatest discriminant.
    let tname = printed(t, "opt_tag_name");
    let tsmall = printed(t, "opt_tag_small");
    let tarea = printed(t, "opt_tag_area");
    let tsigned = printed(t, "opt_tag_signed");
    assert(
        tname.contains("range 3") && !tname.contains("icmp") && !tsmall.contains("icmp") && tarea.contains("range 2") && tsigned.contains(
            "load",
        ) && !tsigned.contains("range"),
        "the tags load bounded; the bound decides the comparisons and the table's range",
    );
    // Loop loads of other fields leave past a push.
    let all = loop_loads(printed(t, "OptS__opt_mark_all"));
    let rest = loop_loads(printed(t, "OptS__opt_mark_rest"));
    assert(
        all != 0 && all <= 6 && rest != 0 && rest <= 6,
        "only the pushed vector's fields and the read elements load in the loops",
    );
    // Truncation to zero is one store.
    let clr = printed(t, "opt_clear_all");
    assert(clr.contains("store") && !clr.contains("= load") && !clr.contains(" br "), "one store");
    // Array of one scalar fills without reading an element back.
    let fz = printed(t, "opt_fill_nulls");
    let fs = printed(t, "opt_fill_same");
    assert(fz.contains("memset") && !fz.contains("load"), fz);
    assert(fs.contains("store") && !fs.contains("load"), fs);
    // String switch compares lengths before bytes without calling memcmp.
    let sw = printed(t, "opt_sw_kw");
    assert(sw.len() != 0 && !sw.contains("@memcmp") && (sw.contains("switch ") || sw.contains("icmp.eq")), sw);
    // String switch dispatches on a byte.
    let sd = printed(t, "opt_sd_kw");
    assert(sd.len() != 0 && sd.contains("switch ") && !sd.contains("@memcmp"), sd);
    // Dyn call of an interface of one conformance is direct.
    let sole = printed(t, "opt_sole_calls");
    assert(sole.contains("@OptX__OptBase_") && sole.contains("@OptX__OptSub_") && !sole.contains("OptNamed_"), sole);
    assert(sole.contains("icmp.eq") && sole.contains("call.ind"), sole);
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

// A parameter's range for the call (`range`: a pattern type, a proved `requires`) settles a compare and
// an overflow check of it, unsigned and signed; the same body without the range keeps both.
@test
fn parameter_ranges_settle_compares_and_overflow_checks() {
    let body = M"(  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 3
  v3, v4 = mulo.u.i32 v0, v2
  br v4, b3, b1
b1:
  v5 = iconst.i32 200
  v6 = icmp.ult v0, v5
  br v6, b2, b4
b2:
  v7 = iconst.i32 -10
  v8 = icmp.slt v1, v7
  v9 = zext.i32 v8
  v10 = add.i32 v3, v9
  ret v10
b3: cold
  panic "attempt to multiply with overflow"
b4:
  v11 = iconst.i32 7
  ret v11
)";
    let text = format(
        "lir ptr 8\nsym @ranged fn global noinline\nsym @plain fn global noinline\nsym @drive fn global\nfn @ranged\n  range p0 u 1 99\n  range p1 s -5 5\n{}fn @plain\n{}fn @drive\n  sig () -> i32\nb0:\n  v0 = iconst.i32 4\n  v1 = iconst.i32 -2\n  v2 = call.i32 @ranged(v0, v1) : (i32, i32) -> i32\n  v3 = call.i32 @plain(v0, v1) : (i32, i32) -> i32\n  v4 = add.i32 v2, v3\n  ret v4\n",
        body,
        body,
    );
    let (b, a) = optimized(&text);
    let r = text_of(&a, "ranged");
    assert(r.contains("range p0 u 1 99") && r.contains("range p1 s -5 5"), "the ranges print");
    assert(!r.contains("icmp") && !r.contains("mulo") && !r.contains("panic"), r.as_str());
    let p = text_of(&a, "plain");
    assert(p.contains("icmp.ult") && p.contains("mulo") && p.contains("icmp.slt"), p.as_str());
    let none: []u64 = [];
    same_result(&b, &a, "drive", none, 24);
}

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

// A view's length is at most `isize::MAX` over its element's bytes (`ref p0 4 inner`), so it never passes
// `usize::MAX - 8`; a length of an element size unknown (`ref p1 0 inner`) may. The minimum of two values is
// at most each, and a select is at most the larger of its sides: `min(len0, len2) <= usize::MAX - 8`.
@test
fn view_lengths_and_minimums_settle_compares() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @lens fn global noinline
sym @drive fn global
fn @lens
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0, l0, l0) -> i8
  ref p0 4 inner readonly
  ref p1 0 inner readonly
  ref p2 8 inner readonly
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.i64 v0+8 align 3
  v4 = load.i64 v1+8 align 3
  v5 = load.i64 v2+8 align 3
  v6 = iconst.i64 -9
  v7 = icmp.ugt v3, v6
  v8 = icmp.ugt v4, v6
  v9 = icmp.ult v3, v4
  v10 = select.i64 v9, v3, v4
  v11 = icmp.ule v10, v4
  v12 = icmp.ult v3, v5
  v13 = select.i64 v12, v3, v5
  v14 = icmp.ule v13, v6
  v15 = xor.i8 v7, v8
  v16 = and.i8 v15, v11
  v17 = and.i8 v16, v14
  ret v17
fn @drive
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig () -> i64
  slot s0 size 16 align 3
  slot s1 size 16 align 3
b0:
  v0 = slotaddr s0
  v1 = slotaddr s1
  v2 = iconst.i64 0
  v3 = iconst.i64 3
  v4 = iconst.i64 -1
  store v2, v0 align 3
  store v3, v0+8 align 3
  store v2, v1 align 3
  store v4, v1+8 align 3
  v5 = call.i8 @lens(v0, v1, v0) : (l0, l0, l0) -> i8
  v6 = call.i8 @lens(v0, v0, v0) : (l0, l0, l0) -> i8
  v7 = zext.i64 v5
  v8 = zext.i64 v6
  v9 = add.i64 v7, v7
  v10 = add.i64 v9, v8
  ret v10
)",
    );
    let l = text_of(&a, "lens");
    assert(count_of(&l, "icmp.ugt") == 1 && count_of(&l, "icmp.ule") == 0 && count_of(&l, "select") == 0, l.as_str());
    let none: []u64 = [];
    same_result(&b, &a, "drive", none, 2);
}

// Two exit tests become one (`merge_exits`): the second's copy reads the values the walk gave its operands
// before it (the slot's load is the stored `n`), not the instructions they replaced: the store a later one
// overwrote goes, and the load would read the later value.
@test
fn merged_exit_tests_read_the_forwarded_values() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @sink fn global noinline
sym @g fn global noinline
sym @drive fn global
fn @sink
  sig (ptr) -> void
b0(v0: ptr):
  v1 = load.i64 v0 align 3
  v2 = iconst.i64 1
  v3 = add.i64 v1, v2
  store v3, v0 align 3
  ret
fn @g
  sig (i64, i64, i64) -> i32
  slot s0 size 8 align 3
b0(v0: i64, v1: i64, v2: i64):
  v3 = slotaddr s0
  store v2, v3 align 3
  v4 = load.i64 v3 align 3
  v5 = iconst.i64 7
  store v5, v3 align 3
  call @sink(v3) : (ptr) -> void
  v6 = icmp.ugt v0, v1
  br v6, b2, b1
b1:
  v7 = icmp.ugt v1, v4
  br v7, b2, b3
b2:
  v8 = iconst.i32 1
  ret v8
b3:
  v9 = iconst.i32 0
  ret v9
fn @drive
  sig () -> i32
b0:
  v0 = iconst.i64 1
  v1 = iconst.i64 8
  v2 = iconst.i64 10
  v3 = call.i32 @g(v0, v1, v2) : (i64, i64, i64) -> i32
  ret v3
)",
    );
    let none: []u64 = [];
    same_result(&b, &a, "drive", none, 0);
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

// A release build's vectorized loop interleaves the target's count of vector copies: its first vector
// loop's block loads 2 vectors per pass on wasm32 (each copy is module size), arm64 Linux, and x86-64
// Linux, and 4 on arm64 macOS (Apple cores). On wasm32, the same release build also splits 128-bit
// products into 64-bit words (`Package.pairs`), lowers range switches to compares, and keeps signed
// quotients by 4. The link may fail without the target's sysroot; the optimizer prints before it.
@test
fn vector_loops_interleave_the_targets_copies() {
    let src = "@noinline\nfn xt_vsum(s: []u32) u32 {\n    let mut t: u32 = 0;\n    for i in 0..s.len() {\n        t = t.wrapping_add(s[i]);\n    }\n    return t;\n}\n\n@noinline\nfn xt_mh(a: u64, b: u64) u64 {\n    return ((a as u128 * b as u128) >> 64) as u64;\n}\n\n@noinline\nfn xt_cls(c: u8) u8 {\n    return switch c {\n        97..=122 => 1,\n        65..=90 => 1,\n        48..=57 => 2,\n        32 | 9 | 10 => 3,\n        _ => 0,\n    };\n}\n\n@noinline\nfn xt_q4(x: i32) i32 {\n    return x / 4;\n}\n\nfn main(args: Vector<str>) i32 {\n    let n = args.len() as u64;\n    let v: [u32; 3] = [1, 2, n as u32];\n    return xt_vsum(v[0..3]) as i32 - 4 + (xt_mh(n, n) + xt_cls(n as u8) as u64) as i32 + xt_q4(n as i32);\n}\n";
    let cases: [(str, u32); 4] = [
        ("--target=wasm", 2),
        ("--target=linux --arch=aarch64", 2),
        ("--target=linux --arch=x86_64", 2),
        ("--target=macos --arch=aarch64", 4),
    ];
    for k in 0..4usize {
        let (flags, want) = unsafe cases[k];
        let p = cli::proj_new();
        p.mkfile("main.spc", src);
        let r = cli::superc_env_in(
            p.dir(),
            "SC_LIR_PRINT",
            "xt_",
            format("build --profile=release {} main.spc -o app", flags).as_str(),
        );
        // The root module's names take its prefix when the build has another program module.
        let f0 = printed(r.text(), "xt_vsum");
        let f = if f0.len() != 0 {
            f0
        } else {
            printed(r.text(), "main__xt_vsum")
        };
        let at = f.find("load.v4i32");
        if at < 0 {
            r.show();
        }
        assert(at >= 0, flags);
        let rest = f.slice(at as usize, f.len());
        let block = rest.slice(0, rest.find("br ") as usize);
        let mut n: u32 = 0;
        for l in block.lines() {
            n += l.contains("load.v4i32") as u32;
        }
        assert_eq(n, want);
        if k == 0 {
            let names: [str; 3] = ["xt_mh", "xt_cls", "xt_q4"];
            for j in 0..3usize {
                let w0 = printed(r.text(), unsafe names[j]);
                let wf = if w0.len() != 0 {
                    w0
                } else {
                    printed(r.text(), format("main__{}", unsafe names[j]).as_str())
                };
                let ok = if j == 0 {
                    wf.contains("mulhu.i64") && !wf.contains("i128")
                } else if j == 1 {
                    !wf.contains("switch") && wf.contains("icmp.ule")
                } else {
                    wf.contains("sdiv.i32")
                };
                if !ok {
                    r.show();
                }
                assert(ok, unsafe names[j]);
            }
        }
    }
}

// Loops of C float functions: `max` and `min` reductions, `mul_add`, `floor` and `abs` per element. Built in
// release, the reductions keep a lane per extreme (`vop.max`, `vop.min`) and take the lanes into one by
// halves (lane swaps, `vop.swizzle`), `mul_add` is a fused multiply-add
// per lane (`vop.fma`), `floor` and `abs` lanes too; their results match the debug build's calls bit for
// bit, through NaNs and zeros of both signs at every position and length.
const FLOAT_CALLS: str = M"(@noinline
fn fl_top(s: []f32, m0: f32) f32 {
    let mut m = m0;
    for i in 0..s.len() {
        m = m.max(s[i]);
    }
    return m;
}

@noinline
fn fl_low(s: []f64) f64 {
    let mut m: f64 = 1.0e300;
    for i in 0..s.len() {
        m = s[i].min(m);
    }
    return m;
}

@noinline
fn fl_fused(s: []mut f64, a: f64, b: f64) {
    for i in 0..s.len() {
        s[i] = s[i].mul_add(a, b);
    }
}

@noinline
fn fl_round(s: []mut f32) {
    for i in 0..s.len() {
        s[i] = (s[i] * 0.3).floor().abs();
    }
}

fn main() i32 {
    let odd: [f32; 4] = [f32::NAN, -0.0, 0.0, -3.5];
    let mut h: u64 = 0;
    for n in 0..41usize {
        for k in 0..4usize {
            let mut a = Vector::<f32>::new();
            let mut d = Vector::<f64>::new();
            for i in 0..n {
                let v = if (i * 7 + k) % 5 == 0 {
                    odd[(i + k) % 4]
                } else {
                    ((i * 13 + k * 5) % 17) as f32 - 8.0
                };
                a.push(v);
                d.push(v as f64 * 0.75);
            }
            h = h.wrapping_mul(31) ^ fl_top(&a, odd[k]).to_bits() as u64;
            h = h.wrapping_mul(31) ^ fl_low(&d).to_bits();
            fl_fused(&mut d, 1.0 / 3.0, -0.0);
            fl_round(&mut a);
            for i in 0..n {
                h = h.wrapping_mul(31) ^ d[i].to_bits();
                h = h.wrapping_mul(31) ^ a[i].to_bits() as u64;
            }
        }
    }
    println("{}", h);
    return 0;
}
)";

@test
fn float_function_loops_vectorize_with_the_calls_results() {
    let base = h::diff_build(FLOAT_CALLS, ["--profile=debug"]);
    assert(base.built, base.diag.as_str());
    let host_a64 = tgt::isa(tgt::host_isa()).name == "aarch64" && !h::simd_lane();
    let rel = if host_a64 {
        agrees("float function loops", &base, ["--profile=release", "SC_LIR_PRINT=fl_"])
    } else {
        agrees("float function loops", &base, ["--profile=release"])
    };
    if cli::on_wasm() {
        return;
    }
    // x86-64 runs its packed forms at each level: SSE2's (the roundings stay calls), SSE4.1's ROUNDPS, AVX2's
    // and FMA3's. Not on the vector lane, which builds every program for wasm32.
    let x86 = tgt::isa(tgt::host_isa()).name == "x86_64" && !h::simd_lane();
    if x86 && detect::has_level(cpu::Level::V2) {
        let _ = agrees("float function loops, x86-64-v2", &base, ["--profile=release", "--target-cpu=x86-64-v2"]);
    }
    if x86 && detect::has_level(cpu::Level::V3) {
        let _ = agrees("float function loops, x86-64-v3", &base, ["--profile=release", "--target-cpu=x86-64-v3"]);
    }
    // The lanes of arm64 and of each x86-64 level (a cross build prints its bodies before its link).
    let a = if host_a64 {
        rel
    } else {
        float_calls_printed("--target=macos --arch=aarch64")
    };
    // Each vector exit takes its lanes into one by lane swaps, then calls once.
    let top = String::from_str(printed(&a, "fl_top"));
    let ok = top.contains("lanes [2, 3, 0, 1]") && top.contains("lanes [1, 0, 3, 2]") && count_of(&top, "@fmaxf(") <= 3 && printed(
        &a,
        "fl_top",
    ).contains("vop.max.num") && printed(&a, "fl_low").contains("vop.min.num") && printed(&a, "fl_fused").contains(
        "vop.fma",
    ) && !printed(&a, "fl_fused").contains("call") && printed(&a, "fl_round").contains("vop.floor") && printed(
        &a,
        "fl_round",
    ).contains("vop.abs");
    let x1 = float_calls_printed("--target=linux --arch=x86_64 --target-cpu=x86-64");
    let x2 = float_calls_printed("--target=linux --arch=x86_64 --target-cpu=x86-64-v2");
    let x3 = float_calls_printed("--target=linux --arch=x86_64 --target-cpu=x86-64-v3");
    let ox = printed(&x1, "fl_top").contains("vop.max.num") && printed(&x1, "fl_low").contains("vop.min.num") && !printed(
        &x1,
        "fl_round",
    ).contains("vop.floor") && printed(&x2, "fl_round").contains("vop.floor") && printed(&x2, "fl_round").contains(
        "vop.abs",
    ) && !printed(&x2, "fl_fused").contains("vop.fma") && printed(&x3, "fl_fused").contains("vop.fma");
    if !ok || !ox {
        eprintln("{}\n{}\n{}\n{}", a.as_str(), x1.as_str(), x2.as_str(), x3.as_str());
    }
    assert(ok, "arm64: the reductions keep lanes; the fused multiply-adds, floors and absolute values are lanes");
    assert(ox, "x86-64: the same, the floors with SSE4.1 and the fused multiply-adds with FMA3 alone");
}

// Assert that FLOAT_CALLS built with `opts` gives the output of its build `base`, returning its diagnostics.
fn agrees(label: str, base: &h::DiffBuild, opts: []str) String {
    let b = h::diff_build(FLOAT_CALLS, opts);
    let d = if b.built {
        h::same_runs(base, &b, [""])
    } else {
        format("the program does not build:\n{}", b.diag.as_str())
    };
    if d.len() != 0 {
        eprintln("{}: {}", label, d.as_str());
    }
    assert(d.len() == 0, label);
    return String::from_str(&b.diag);
}

// What the release build of FLOAT_CALLS in a fresh project prints of its bodies `fl_*` (`SC_LIR_PRINT`),
// with target flags `flags`.
fn float_calls_printed(flags: str) String {
    let p = cli::proj_new();
    p.mkfile("main.spc", FLOAT_CALLS);
    let args = format("build -O2 {} main.spc -o app", flags);
    let r = cli::superc_env_in(p.dir(), "SC_LIR_PRINT", "fl_", &args);
    return String::from_str(r.text());
}

// An `Option` built on each side of a join and taken apart after it (`o.map(f).unwrap_or(0)`): each jump into
// the join returns what the join would along it, its tag and payload folded (`Opt::ret_folded`), and the
// two returns are one select (`ret_diamond`).
@test
fn an_option_built_and_taken_apart_across_a_join_folds() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (i64) -> i32
b0(v0: i64):
  v1 = iconst.i32 0
  v2 = iconst.i64 32
  v3 = trunc.i8 v0
  v4 = zext.i32 v3
  v5 = icmp.eq v4, v1
  br v5, b2, b1
b1:
  v6 = iconst.i64 1
  jmp b3(v6)
b2:
  v7 = lshr.i64 v0, v2
  v8 = trunc.i32 v7
  v9 = iconst.i32 1
  v10 = add.i32 v8, v9
  v11 = zext.i64 v10
  v12 = shl.i64 v11, v2
  jmp b3(v12)
b3(v13: i64):
  v14 = trunc.i8 v13
  v15 = zext.i32 v14
  v16 = lshr.i64 v13, v2
  v17 = trunc.i32 v16
  v18 = icmp.eq v15, v1
  v19 = select.i32 v18, v17, v1
  ret v19
)",
    );
    let t = text_of(&a, "f");
    assert(t.contains("select.i32") && !t.contains("b1") && !t.contains("shl"), t.as_str());
    let some: []u64 = [41u64 << 32];
    same_result(&b, &a, "f", some, 42);
    let none: []u64 = [41u64 << 32 | 1];
    same_result(&b, &a, "f", none, 0);
}

// The evaluator's binary16 conversions (`htof`, `ftoh`) agree with `std::float`'s limb code: every
// encoding widened, and each finite one's value, its midpoints to its neighbours and the floats next to
// those rounded, a NaN as a NaN.
@test
fn the_evaluator_converts_binary16_as_std_does() {
    for h in 0u32..65536 {
        let x = f16::from_raw(UInt::<16>::from_u64(h));
        let w = leval::half_to_f32_bits(h);
        if x.is_nan() {
            assert((w & 0x7FFFFFFF) > 0x7F800000, "a NaN widens to a NaN");
            continue;
        }
        assert_eq(w, f32_bits(x.to_f32()));
        if (h & 0x7C00) == 0x7C00 {
            continue;
        }
        let lo = x.to_f32();
        let hi = if (h & 0x7FFF) == 0x7BFF {
            65536.0f32
        } else {
            f16::from_raw(UInt::<16>::from_u64(h as u64 + 1)).to_f32()
        };
        let mid = (lo + hi) / 2.0;
        let probes: []f32 = [
            lo,
            mid,
            f32_from_bits(f32_bits(mid) - 1),
            f32_from_bits(f32_bits(mid) + 1),
            (lo + mid) / 2.0,
        ];
        for k in 0..probes.len() {
            let v = probes[k];
            assert_eq(leval::f32_bits_to_half(f32_bits(v)) as u64, f16::from_f32(v).to_raw().to_u64());
        }
    }
}

// A difference and the unsigned comparison of its operands right after it (`x < y`, or `y <= x` its
// negation) test its borrow (`borrow_of`): the difference becomes `subo` and the comparison its flag, as a
// sum's carry test makes the sum `addo` (`flag_of`), which the backends' carry chains read
// (`lv::FOLD_ADC`).
@test
fn a_comparison_of_a_differences_operands_is_its_borrow() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @lt fn global
sym @ge fn global
fn @lt
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = sub.i64 v0, v1
  v3 = icmp.ult v0, v1
  v4 = zext.i64 v3
  v5 = add.i64 v2, v4
  ret v5
fn @ge
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = sub.i64 v0, v1
  v3 = icmp.ule v1, v0
  v4 = zext.i64 v3
  v5 = add.i64 v2, v4
  ret v5
)",
    );
    for name in ["lt", "ge"] {
        let t = text_of(&a, name);
        assert(t.contains("subo.u.i64") && !t.contains("icmp.ult") && !t.contains("icmp.ule"), t.as_str());
    }
    let xy: []u64 = [5, 7];
    let yx: []u64 = [7, 5];
    same_result(&b, &a, "lt", xy, u64::MAX);
    same_result(&b, &a, "lt", yx, 2);
    same_result(&b, &a, "ge", xy, 0xFFFFFFFFFFFFFFFE);
    same_result(&b, &a, "ge", yx, 3);
}

// std's 128-bit shifts compute in the words with no call (`IntBits`' 128-bit paths), and `i128`'s `/` and
// `%` divide once each, `udiv` alone or `urem` alone (`Int::divmod` inlines into them); an `i128`
// parameter's layout is one i128 leaf, which the calling conventions pass as C's `__int128`
// (`abi::int128`).
@test
fn std_128_bit_shifts_and_divisions_reach_native_operations() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(@export("shl128")
fn shl128(a: i128, n: usize) i128 {
    return a << n;
}

@export("ashr128")
fn ashr128(a: i128, n: usize) i128 {
    return a >> n;
}

@export("lshr128")
fn lshr128(a: u128, n: usize) u128 {
    return a >> n;
}

@export("quo128")
fn quo128(a: i128, b: i128) i128 {
    return a / b;
}

@export("rem128")
fn rem128(a: i128, b: i128) i128 {
    return a % b;
}

fn main() i32 {
    let x = shl128(3, 70) + ashr128(-5, 1) + lshr128(9, 2) as i128 + quo128(9, 2) + rem128(-9, 2);
    return (x == (3i128 << 70) - 3 + 2 + 4 - 1) as i32 - 1;
}
)",
    );
    let r = cli::superc_env_in(p.dir(), "SC_LIR_PRINT", "128", "build --profile=release main.spc -o bin");
    if !r.ok() {
        r.show();
    }
    assert(r.ok(), "the program builds");
    assert_eq(p.run_bin(), 0);
    let out = r.text();
    for name in ["shl128", "ashr128", "lshr128"] {
        let t = printed(out, name);
        assert(t.len() != 0 && !t.contains("call @"), t);
    }
    assert(printed(out, "shl128").contains("[0 i128]"), "an i128 leaf");
    let q = format("{}{}", printed(out, "quo128"), printed(out, "Int__128__div"));
    assert(q.contains("udiv.i128") && !q.contains("urem.i128") && !q.contains("divmod"), q.as_str());
    let m = format("{}{}", printed(out, "rem128"), printed(out, "Int__128__rem"));
    assert(m.contains("urem.i128") && !m.contains("udiv.i128") && !m.contains("divmod"), m.as_str());
}

// A 128-bit integer splits into its two 64-bit words (`Package.pairs`): sums and differences carry
// between the words, products take the high half of the low words' product, shifts move bits within and
// across the words (amounts 0, 1, 63, 64, 65, 100 and 127), orders of both signs compare the high words
// first, and selects, a store, a load and a block parameter take the words; a call's argument and result
// stay whole. Each result is the one of the body before.
@test
fn an_i128_splits_into_its_words() {
    let (b, a) = optimized_split(
        M"(lir ptr 8
sym @wide fn global noinline
sym @mix fn global
fn @wide
  sig (i128) -> i128
b0(v0: i128):
  v1 = wconst.i128 0x9e3779b97f4a7c15, 0x123456789abcdef
  v2 = mul.i128 v0, v1
  ret v2
fn @mix
  sig (i64, i64, i64) -> i64
  slot s0 size 16 align 4
b0(v0: i64, v1: i64, v2: i64):
  v3 = sext.i128 v0
  v4 = zext.i128 v1
  v5 = add.i128 v3, v4
  v6 = sub.i128 v3, v4
  v7 = mul.i128 v5, v6
  v8 = iconst.i64 127
  v9 = and.i64 v2, v8
  v10 = zext.i128 v9
  v11 = shl.i128 v7, v10
  v12 = lshr.i128 v7, v10
  v13 = ashr.i128 v7, v10
  v14 = icmp.slt v11, v13
  v15 = icmp.ult v12, v5
  v16 = icmp.eq v6, v7
  v17 = select.i128 v14, v11, v12
  v18 = select.i128 v15, v17, v13
  v19 = neg.i128 v18
  v20 = not.i128 v19
  v21 = xor.i128 v20, v5
  v22 = slotaddr s0
  store v21, v22 align 4
  v23 = load.i128 v22 align 4
  v24 = call.i128 @wide(v23) : (i128) -> i128
  v25 = trunc.i64 v24
  v26 = wconst.i128 0x40, 0x0
  v27 = lshr.i128 v24, v26
  v28 = trunc.i64 v27
  v29 = xor.i64 v25, v28
  v30 = zext.i64 v16
  v31 = add.i64 v29, v30
  v32 = icmp.sge v21, v5
  v33 = zext.i64 v32
  v34 = add.i64 v31, v33
  jmp b1(v24, v34)
b1(v35: i128, v36: i64):
  v37 = trunc.i32 v35
  v38 = zext.i64 v37
  v39 = add.i64 v36, v38
  ret v39
)",
        0,
        false,
        il::SPEED,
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
        true,
        false,
    );
    let t = text_of(&a, "mix");
    // Only the call's argument joins the words again (`hi << 64 | lo`).
    assert(
        t.as_str().find("mul.i128") < 0 && t.as_str().find("ashr.i128") < 0 && t.as_str().find("load.i128") < 0,
        t.as_str(),
    );
    assert(t.as_str().find("mulhu.i64") >= 0 && t.as_str().find("call.i128 @wide") >= 0, t.as_str());
    // (a, b, the shift amount) per run.
    let args: []u64 = [
        5,
        9,
        3,
        0xFFFFFFFFFFFFFFF9,
        0xFFFFFFFFFFFFFFFF,
        64,
        0x8000000000000000,
        1,
        127,
        123456789,
        987654321,
        0,
        0xFFFFFFFFFFFFFFFF,
        0xFFFFFFFFFFFFFFFF,
        65,
        0x7FFFFFFFFFFFFFFF,
        0x8000000000000000,
        100,
        0,
        0,
        63,
        0x0123456789ABCDEF,
        0xFEDCBA9876543210,
        1,
    ];
    for k in 0..args.len() / 3 {
        let x = args[3 * k..3 * k + 3];
        let mut e = leval::Eval::new(&b);
        let o = e.run(b.find_symbol("mix"), x);
        let mut e2 = leval::Eval::new(&a);
        let o2 = e2.run(a.find_symbol("mix"), x);
        assert_eq(o.kind, leval::EV_OK);
        assert_eq(o2.kind, leval::EV_OK);
        assert_eq(o2.value, o.value);
    }
}

// A truncated sum, difference, product or bitwise operation of extended values is that operation in the
// narrow type; a quotient is not, nor an operand extended from another type, nor a sum another
// instruction reads too (`sat`: the truncation is free, a narrow sum another instruction).
@test
fn a_truncated_operation_of_extensions_narrows() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f fn global
sym @sat fn global
fn @sat
  sig (i8, i8) -> i8
b0(v0: i8, v1: i8):
  v2 = iconst.i32 255
  v3 = iconst.i8 -1
  v4 = zext.i32 v0
  v5 = zext.i32 v1
  v6 = add.i32 v4, v5
  v7 = icmp.ugt v6, v2
  v8 = trunc.i8 v6
  v9 = select.i8 v7, v3, v8
  ret v9
fn @f
  sig (i32, i32, i16) -> i32
b0(v0: i32, v1: i32, v2: i16):
  v3 = zext.i64 v0
  v4 = sext.i64 v1
  v5 = mul.i64 v3, v4
  v6 = trunc.i32 v5
  v7 = udiv.i64 v3, v4
  v8 = trunc.i32 v7
  v9 = zext.i64 v2
  v10 = sub.i64 v3, v9
  v11 = trunc.i32 v10
  v12 = xor.i32 v6, v8
  v13 = add.i32 v12, v11
  ret v13
)",
    );
    let t = text_of(&a, "f");
    assert(t.as_str().find("mul.i32 v0, v1") >= 0 && t.as_str().find("mul.i64") < 0, t.as_str());
    assert(t.as_str().find("udiv.i64") >= 0 && t.as_str().find("sub.i64") >= 0, t.as_str());
    let args: []u64 = [0xFFFFFFF7, 0x80000003, 0xFFFE];
    let mut e = leval::Eval::new(&b);
    let o = e.run(b.find_symbol("f"), args);
    same_result(&b, &a, "f", args, o.value);
    let s = text_of(&a, "sat");
    assert(count_of(&s, "add.") == 1 && s.contains("trunc.i8"), s.as_str());
    let low: []u64 = [100, 55];
    same_result(&b, &a, "sat", low, 155);
    let high: []u64 = [200, 56];
    same_result(&b, &a, "sat", high, 255);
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

// A choice between a flag and another flag on the first is their `and` or `or` (`&&`, `||` of flags), and
// two comparisons of one value with constants are one unsigned comparison of its distance to the lower
// bound: inside the range for an `and` (`lower`, a signed `sin`), outside for an `or` (`out`); an empty
// intersection is a constant (`none`).
@test
fn flag_choices_and_range_checks_fold() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @lower fn global
sym @sin fn global
sym @out fn global
sym @none fn global
sym @both fn global
fn @lower
  sig (i8) -> i8
b0(v0: i8):
  v1 = iconst.i8 97
  v2 = iconst.i8 122
  v3 = icmp.uge v0, v1
  v4 = icmp.ule v0, v2
  v5 = select.i8 v3, v4, v3
  ret v5
fn @sin
  sig (i32) -> i8
b0(v0: i32):
  v1 = iconst.i32 -5
  v2 = iconst.i32 7
  v3 = icmp.sgt v0, v1
  v4 = icmp.slt v0, v2
  v5 = and.i8 v3, v4
  ret v5
fn @out
  sig (i32) -> i8
b0(v0: i32):
  v1 = iconst.i32 10
  v2 = iconst.i32 20
  v3 = icmp.ult v0, v1
  v4 = icmp.ugt v0, v2
  v5 = or.i8 v3, v4
  ret v5
fn @none
  sig (i32) -> i8
b0(v0: i32):
  v1 = iconst.i32 10
  v2 = iconst.i32 5
  v3 = icmp.ugt v0, v1
  v4 = icmp.ult v0, v2
  v5 = and.i8 v3, v4
  ret v5
fn @both
  sig (i32, i32) -> i8
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = icmp.eq v0, v2
  v4 = icmp.eq v1, v2
  v5 = select.i8 v3, v3, v4
  ret v5
)",
    );
    let l = text_of(&a, "lower");
    assert(l.contains("sub.i8") && l.contains("icmp.ule") && !l.contains("select"), l.as_str());
    let s = text_of(&a, "sin");
    assert(s.contains("sub.i32") && s.contains("icmp.ule") && !s.contains("and."), s.as_str());
    let o = text_of(&a, "out");
    assert(o.contains("icmp.ugt") && !o.contains("or."), o.as_str());
    let n = text_of(&a, "none");
    assert(!n.contains("icmp"), n.as_str());
    let x = text_of(&a, "both");
    assert(x.contains("or.i8") && !x.contains("select"), x.as_str());
    let cs: []u64 = [0, 96, 97, 100, 122, 123, 255];
    let lw: []u64 = [0, 0, 1, 1, 1, 0, 0];
    for k in 0..cs.len() {
        let v: []u64 = [cs[k]];
        same_result(&b, &a, "lower", v, lw[k]);
    }
    let xs: []u64 = [0xFFFFFFFB, 0xFFFFFFFC, 0, 6, 7, 9, 10, 15, 20, 21, 0x80000000];
    let si: []u64 = [0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0];
    let ou: []u64 = [1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1];
    for k in 0..xs.len() {
        let v: []u64 = [xs[k]];
        same_result(&b, &a, "sin", v, si[k]);
        same_result(&b, &a, "out", v, ou[k]);
        same_result(&b, &a, "none", v, 0);
    }
    let p: []u64 = [3, 0];
    same_result(&b, &a, "both", p, 1);
    let q: []u64 = [3, 4];
    same_result(&b, &a, "both", q, 0);
}

// A remainder by the divisor of a dominating quotient is a product and a difference (`dm`); a signed
// remainder by 2^s compared with a constant is a mask of the low bits and the sign (`odd`, `neg`), or a
// constant when no remainder equals it (`never`); a bit count of a zero extension counts at the narrow
// type, and the truncations of its sums back to that type drop their extensions (`clz`, `ctz`); a
// population count of an extension another instruction reads stays wide, as the narrow one would extend
// its operand a second time (`pop2`), one of an extension it alone reads counts narrow (`pop`).
@test
fn quotient_remainders_and_narrow_counts_simplify() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @dm fn global
sym @odd fn global
sym @neg fn global
sym @never fn global
sym @clz fn global
sym @ctz fn global
sym @pop fn global
sym @pop2 fn global
fn @dm
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = icmp.eq v1, v2
  br v3, b1, b2
b1: cold
  ret v2
b2:
  v4 = udiv.i32 v0, v1
  v5 = urem.i32 v0, v1
  v6 = add.i32 v4, v5
  ret v6
fn @odd
  sig (i32) -> i8
b0(v0: i32):
  v1 = iconst.i32 2
  v2 = srem.i32 v0, v1
  v3 = iconst.i32 1
  v4 = icmp.eq v2, v3
  ret v4
fn @neg
  sig (i64) -> i8
b0(v0: i64):
  v1 = iconst.i64 8
  v2 = srem.i64 v0, v1
  v3 = iconst.i64 -5
  v4 = icmp.ne v2, v3
  ret v4
fn @never
  sig (i32) -> i8
b0(v0: i32):
  v1 = iconst.i32 4
  v2 = srem.i32 v0, v1
  v3 = iconst.i32 4
  v4 = icmp.eq v2, v3
  ret v4
fn @clz
  sig (i32) -> i32
b0(v0: i32):
  v1 = zext.i64 v0
  v2 = clz.i64 v1
  v3 = trunc.i32 v2
  v4 = zext.i64 v3
  v5 = iconst.i64 32
  v6 = sub.i64 v4, v5
  v7 = trunc.i32 v6
  ret v7
fn @ctz
  sig (i16) -> i32
b0(v0: i16):
  v1 = zext.i64 v0
  v2 = iconst.i64 65536
  v3 = or.i64 v1, v2
  v4 = ctz.i64 v3
  v5 = trunc.i32 v4
  ret v5
fn @pop
  sig (i16) -> i64
b0(v0: i16):
  v1 = zext.i64 v0
  v2 = popcnt.i64 v1
  ret v2
fn @pop2
  sig (i16) -> i64
b0(v0: i16):
  v1 = zext.i64 v0
  v2 = popcnt.i64 v1
  v3 = iconst.i64 8
  v4 = shl.i64 v1, v3
  v5 = add.i64 v2, v4
  ret v5
)",
    );
    let d = text_of(&a, "dm");
    assert(d.contains("udiv") && !d.contains("urem"), d.as_str());
    let names: []str = ["odd", "neg"];
    for k in 0..names.len() {
        let s = text_of(&a, names[k]);
        assert(!s.contains("srem") && !s.contains("ashr") && !s.contains("lshr"), s.as_str());
    }
    let n = text_of(&a, "never");
    assert(!n.contains("srem") && !n.contains("icmp"), n.as_str());
    let c = text_of(&a, "clz");
    assert(c.contains("clz.i32") && !c.contains("i64"), c.as_str());
    let z = text_of(&a, "ctz");
    assert(z.contains("ctz.i16") && !z.contains("i64"), z.as_str());
    let pc = text_of(&a, "pop");
    assert(pc.contains("popcnt.i16"), pc.as_str());
    let pw = text_of(&a, "pop2");
    assert(pw.contains("popcnt.i64") && !pw.contains("popcnt.i16"), pw.as_str());
    let x: []u64 = [100, 7];
    same_result(&b, &a, "dm", x, 16);
    let o: []u64 = [0xFFFFFFFF];
    same_result(&b, &a, "odd", o, 0);
    let p: []u64 = [7];
    same_result(&b, &a, "odd", p, 1);
    let q: []u64 = [0xFFFFFFFFFFFFFFFB];
    same_result(&b, &a, "neg", q, 0);
    let r: []u64 = [3];
    same_result(&b, &a, "neg", r, 1);
    let s: []u64 = [0x8000];
    same_result(&b, &a, "clz", s, 16);
    let u: []u64 = [0];
    same_result(&b, &a, "clz", u, 32);
    same_result(&b, &a, "ctz", u, 16);
    let v: []u64 = [0x40];
    same_result(&b, &a, "ctz", v, 6);
    let w: []u64 = [0xF0F1];
    same_result(&b, &a, "pop", w, 9);
    same_result(&b, &a, "pop2", w, 9 + 0xF0F100);
}

// A jump to a block that only returns returns itself: the value the edge passes (`arms`, whose calls then
// end their blocks), a value from before the block (`outer`), nothing (`none`).
@test
fn jumps_to_returns_return() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @arms fn global
sym @outer fn global
sym @none fn global
sym @g fn global noinline
fn @g
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 3
  v2 = mul.i32 v0, v1
  ret v2
fn @arms
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  switch v0 [0 -> b1, 1 -> b2] else b3(v1)
b1:
  v2 = call.i32 @g(v1) : (i32) -> i32
  jmp b3(v2)
b2:
  v3 = iconst.i32 5
  v4 = add.i32 v1, v3
  v5 = call.i32 @g(v4) : (i32) -> i32
  jmp b3(v5)
b3(v6: i32):
  ret v6
fn @outer
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = icmp.eq v0, v2
  v4 = mul.i32 v1, v1
  br v3, b1, b2
b1:
  v5 = call.i32 @g(v0) : (i32) -> i32
  v6 = icmp.eq v5, v2
  br v6, b2, b3
b2:
  ret v4
b3:
  ret v5
fn @none
  sig (i32) -> void
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = icmp.eq v0, v1
  br v2, b1, b2
b1:
  v3 = call.i32 @g(v0) : (i32) -> i32
  jmp b2
b2:
  ret
)",
    );
    let s = text_of(&a, "arms");
    assert(!s.contains("jmp"), s.as_str());
    let x: []u64 = [0, 4];
    same_result(&b, &a, "arms", x, 12);
    let y: []u64 = [1, 4];
    same_result(&b, &a, "arms", y, 27);
    let z: []u64 = [7, 4];
    same_result(&b, &a, "arms", z, 4);
    let o: []u64 = [0, 6];
    same_result(&b, &a, "outer", o, 36);
    let q: []u64 = [2, 6];
    same_result(&b, &a, "outer", q, 36);
    let n = text_of(&a, "none");
    assert(!n.contains("jmp"), n.as_str());
}

// A branch whose two sides each return a value computed by a few speculable instructions returns the
// select of the two (`max`, `abs`, and a nested `clamp`); a side with a call stays a branch (`call`).
// A float division by a power of 2 whose reciprocal is normal is a product by that reciprocal (`x / 2.0`
// is `x * 0.5`, `x / 4.0f` is `x * 0.25f`, `x / 2^-1022` is `x * 2^1022`); by 3, whose reciprocal is
// inexact, or by 2^1023, whose reciprocal is subnormal, it stays a division.
@test
fn float_divisions_by_powers_of_two_are_products() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @half fn global
sym @quarter fn global
sym @tiny fn global
sym @third fn global
sym @huge fn global
fn @half
  sig (f64) -> f64
b0(v0: f64):
  v1 = fconst.f64 0x4000000000000000
  v2 = fdiv.f64 v0, v1
  ret v2
fn @quarter
  sig (f32) -> f32
b0(v0: f32):
  v1 = fconst.f32 0x40800000
  v2 = fdiv.f32 v0, v1
  ret v2
fn @tiny
  sig (f64) -> f64
b0(v0: f64):
  v1 = fconst.f64 0x0010000000000000
  v2 = fdiv.f64 v0, v1
  ret v2
fn @third
  sig (f64) -> f64
b0(v0: f64):
  v1 = fconst.f64 0x4008000000000000
  v2 = fdiv.f64 v0, v1
  ret v2
fn @huge
  sig (f64) -> f64
b0(v0: f64):
  v1 = fconst.f64 0x7fe0000000000000
  v2 = fdiv.f64 v0, v1
  ret v2
)",
    );
    let h = text_of(&a, "half");
    assert(h.contains("fmul.f64") && h.contains("0x3fe0000000000000") && !h.contains("fdiv"), h.as_str());
    let q = text_of(&a, "quarter");
    assert(q.contains("fmul.f32") && q.contains("0x3e800000"), q.as_str());
    let y = text_of(&a, "tiny");
    assert(y.contains("fmul.f64") && y.contains("0x7fd0000000000000"), y.as_str());
    let d = text_of(&a, "third");
    assert(d.contains("fdiv.f64"), d.as_str());
    let g = text_of(&a, "huge");
    assert(g.contains("fdiv.f64"), g.as_str());
    let _ = b;
}

// `a && b && c` of comparisons: the inner `&&` becomes an `and`, then the outer branch's sides both
// return (the false side the first comparison, which is false there), so it returns an `and` too.
@test
fn a_chain_of_ands_returns_one_value() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (i32, i32, i32) -> i8
b0(v0: i32, v1: i32, v2: i32):
  v3 = iconst.i32 3
  v4 = iconst.i32 9
  v5 = iconst.i32 0
  v6 = icmp.eq v0, v3
  br v6, b1, b2(v6)
b1:
  v7 = icmp.ult v1, v4
  jmp b2(v7)
b2(v8: i8):
  br v8, b3, b4(v8)
b3:
  v9 = icmp.ne v2, v5
  jmp b4(v9)
b4(v10: i8):
  ret v10
)",
    );
    let t = text_of(&a, "f");
    assert(!t.contains("br ") && count_of(&t, "and.i8") == 2, t.as_str());
    let x: []u64 = [3, 4, 1];
    same_result(&b, &a, "f", x, 1);
    let y: []u64 = [3, 9, 1];
    same_result(&b, &a, "f", y, 0);
    let z: []u64 = [2, 4, 1];
    same_result(&b, &a, "f", z, 0);
}

@test
fn return_diamonds_are_selects() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @max fn global
sym @abs fn global
sym @clamp fn global
sym @call fn global
sym @g fn global noinline
fn @g
  sig (i32) -> i32
b0(v0: i32):
  ret v0
fn @max
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = icmp.sgt v0, v1
  br v2, b2, b1
b1:
  ret v1
b2:
  ret v0
fn @abs
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = icmp.slt v0, v1
  br v2, b2, b1
b1:
  ret v0
b2:
  v3 = sub.i32 v1, v0
  ret v3
fn @clamp
  sig (i32, i32, i32) -> i32
b0(v0: i32, v1: i32, v2: i32):
  v3 = icmp.slt v0, v1
  br v3, b4, b1
b1:
  v4 = icmp.sgt v0, v2
  br v4, b3, b2
b2:
  ret v0
b3:
  ret v2
b4:
  ret v1
fn @call
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = icmp.slt v0, v1
  br v2, b2, b1
b1:
  ret v0
b2:
  v3 = call.i32 @g(v0) : (i32) -> i32
  ret v3
)",
    );
    let names: []str = ["max", "abs", "clamp"];
    for k in 0..names.len() {
        let s = text_of(&a, names[k]);
        assert(!s.contains("br ") && s.contains("select"), s.as_str());
    }
    let c = text_of(&a, "call");
    assert(c.contains("br "), c.as_str());
    let x: []u64 = [5, 0xFFFFFFFD];
    same_result(&b, &a, "max", x, 5);
    let y: []u64 = [0xFFFFFFF9];
    same_result(&b, &a, "abs", y, 7);
    let z: []u64 = [50, 10, 20];
    same_result(&b, &a, "clamp", z, 20);
    let w: []u64 = [0xFFFFFFFF, 10, 20];
    same_result(&b, &a, "clamp", w, 10);
    let v: []u64 = [15, 10, 20];
    same_result(&b, &a, "clamp", v, 15);
}

// An `or` of whole bytes of one value through shifts and byte masks is the value when each byte keeps its
// place (`keep`) and its byte reversal when each takes the mirrored one (`swap`); bytes loaded one by one
// into a big-endian word are one load reversed (`be`). A permutation of another order stays (`rot`).
@test
fn byte_permutations_are_byte_swaps() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @swap fn global
sym @keep fn global
sym @be fn global
sym @rot fn global
fn @swap
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 24
  v2 = iconst.i32 8
  v3 = iconst.i32 65280
  v4 = iconst.i32 16711680
  v5 = lshr.i32 v0, v1
  v6 = lshr.i32 v0, v2
  v7 = and.i32 v6, v3
  v8 = or.i32 v5, v7
  v9 = shl.i32 v0, v2
  v10 = and.i32 v9, v4
  v11 = or.i32 v8, v10
  v12 = shl.i32 v0, v1
  v13 = or.i32 v11, v12
  ret v13
fn @keep
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 -71777214294589696
  v2 = iconst.i64 71777214294589695
  v3 = and.i64 v0, v1
  v4 = and.i64 v2, v0
  v5 = or.i64 v3, v4
  ret v5
fn @be
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.i8 v0 align 0
  v2 = load.i8 v0+1 align 0
  v3 = load.i8 v0+2 align 0
  v4 = load.i8 v0+3 align 0
  v5 = zext.i32 v1
  v6 = zext.i32 v2
  v7 = zext.i32 v3
  v8 = zext.i32 v4
  v9 = iconst.i32 24
  v10 = iconst.i32 16
  v11 = iconst.i32 8
  v12 = shl.i32 v5, v9
  v13 = shl.i32 v6, v10
  v14 = shl.i32 v7, v11
  v15 = or.i32 v12, v13
  v16 = or.i32 v15, v14
  v17 = or.i32 v16, v8
  ret v17
fn @rot
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 8
  v2 = iconst.i32 24
  v3 = shl.i32 v0, v1
  v4 = lshr.i32 v0, v2
  v5 = or.i32 v3, v4
  ret v5
)",
    );
    let s = text_of(&a, "swap");
    assert(s.contains("bswap.i32 v0") && !s.contains("or."), s.as_str());
    let k = text_of(&a, "keep");
    assert(!k.contains("or.") && k.contains("ret v0"), k.as_str());
    let e = text_of(&a, "be");
    assert(e.contains("load.i32") && e.contains("bswap.i32") && !e.contains("load.i8"), e.as_str());
    let r = text_of(&a, "rot");
    assert(r.contains("or.") && !r.contains("bswap"), r.as_str());
    let x: []u64 = [0x12345678];
    same_result(&b, &a, "swap", x, 0x78563412);
    same_result(&b, &a, "rot", x, 0x34567812);
    let y: []u64 = [0x0123456789ABCDEF];
    same_result(&b, &a, "keep", y, 0x0123456789ABCDEF);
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

// A copy of no byte goes, and checked arithmetic on constants folds with its branch.
@test
fn an_empty_copy_goes_and_checked_constants_fold() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @fold fn global
fn @fold
  sig (ptr, ptr) -> i64
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 0
  memcpy v0, v1, v2
  v3 = iconst.i64 1
  v4 = iconst.i64 2
  v5, v6 = addo.s.i64 v3, v4
  br v6, b1, b2
b1:
  panic "attempt to add with overflow"
b2:
  ret v5
)",
    );
    let t = text_of(&a, "fold");
    assert(
        !t.contains("memcpy") && !t.contains("addo") && !t.contains("panic") && t.contains("iconst.i64 3"),
        t.as_str(),
    );
    let p: []u64 = [0, 0];
    same_result(&b, &a, "fold", p, 3);
}

// A checked sum a dominating block computed (std's checked `x + 1` of a 128-bit integer: its overflow test's
// branch recomputes the words' sums) is that sum: its value and its flag (`checked_plain`), one carry chain.
@test
fn a_checked_sum_a_dominating_one_computed_is_its_value_and_flag() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @inc fn global
fn @inc
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3, v4 = addo.u.i64 v0, v2
  v5 = zext.i64 v4
  v6, v7 = addo.u.i64 v1, v5
  v8 = iconst.i64 0
  v9 = icmp.eq v1, v8
  br v9, b1, b2
b1:
  v10, v11 = addo.u.i64 v0, v2
  v12 = zext.i64 v11
  v13, v14 = addo.u.i64 v1, v12
  v15 = xor.i64 v10, v13
  ret v15
b2:
  v16 = xor.i64 v3, v6
  ret v16
)",
    );
    let t = text_of(&a, "inc");
    assert_eq(count_of(&t, "addo"), 2);
    let p: []u64 = [u64::MAX, 0];
    same_result(&b, &a, "inc", p, 1);
}

// A body of a unit with its own module-level assembly inlines into the bodies of its unit only: that
// assembly may give the symbols it calls what a reference from another object cannot carry (a wasm
// import module).
@test
fn a_body_of_a_unit_with_assembly_stays_in_its_unit() {
    let mut err = String::new();
    let mut p = lparse::parse(
        M"(lir ptr 8
sym @ext fn global
sym @leaf fn global
sym @same fn global
sym @other fn global
fn @leaf
  sig (i32) -> void
b0(v0: i32):
  call @ext(v0) : (i32) -> void
  ret
fn @same
  sig (i32) -> void
b0(v0: i32):
  call @leaf(v0) : (i32) -> void
  ret
fn @other
  sig (i32) -> void
b0(v0: i32):
  call @leaf(v0) : (i32) -> void
  ret
)",
        &mut err,
    ).unwrap();
    // `leaf` and `same` in unit 1, which has assembly; `other` in unit 0.
    let units: [(str, u32); 3] = [("leaf", 1), ("same", 1), ("other", 0)];
    for (name, u) in units {
        let k = p.find_symbol(name);
        p.syms.index_mut(k as usize).unit = u;
    }
    let mut sealed = Vector::<bool>::new();
    sealed.push(false);
    sealed.push(true);
    lrun::optimize(
        &mut p,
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
        },
    );
    assert(!text_of(&p, "same").contains("@leaf"), "a body of the same unit inlines it");
    assert(text_of(&p, "other").contains("call @leaf"), "a body of another unit calls it");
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

// Whether an integer is a power of two, `x != 0 && (x & (x - 1)) == 0` in either order, is one unsigned
// comparison `(x ^ (x - 1)) >u x - 1`, and its negation `x == 0 || (x & (x - 1)) != 0` the opposite one
// (`pow2_test`); where the target counts bits in one instruction (`Package.popcnt`), `popcnt(x) == 1` and
// `!= 1`. Each result is the one of the body before.
@test
fn power_of_two_tests_compare_once() {
    let src = M"(lir ptr 8
sym @is fn global
sym @isnt fn global
fn @is
  sig (i32) -> i8
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 -1
  v3 = icmp.ne v0, v1
  v4 = add.i32 v0, v2
  v5 = and.i32 v0, v4
  v6 = icmp.eq v5, v1
  v7 = and.i8 v6, v3
  ret v7
fn @isnt
  sig (i64) -> i8
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = icmp.eq v0, v1
  v4 = sub.i64 v0, v2
  v5 = and.i64 v4, v0
  v6 = icmp.ne v5, v1
  v7 = or.i8 v3, v6
  ret v7
)";
    let (b, a) = optimized(src);
    let s = text_of(&a, "is");
    assert(s.contains("xor.i32") && s.contains("icmp.ugt") && !s.contains(" and."), s.as_str());
    let n = text_of(&a, "isnt");
    assert(n.contains("xor.i64") && n.contains("icmp.ule") && !n.contains(" or."), n.as_str());
    let xs: [u64; 8] = [0, 1, 2, 3, 64, 96, 0x80000000, 0xFFFFFFFF];
    for k in 0..8 {
        let x: []u64 = [xs[k]];
        let p = xs[k] != 0 && (xs[k] & xs[k] - 1) == 0;
        same_result(&b, &a, "is", x, p as u64);
        same_result(&b, &a, "isnt", x, (!p) as u64);
    }
    let mut err = String::new();
    let mut c = lparse::parse(src, &mut err).unwrap();
    c.cpu.popcnt = true;
    let none = Vector::<bool>::new();
    lrun::optimize(
        &mut c,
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
    verified(&c);
    let cs = text_of(&c, "is");
    let cn = text_of(&c, "isnt");
    assert(cs.contains("popcnt.i32") && cs.contains("icmp.eq") && !cs.contains("xor"), cs.as_str());
    assert(cn.contains("popcnt.i64") && cn.contains("icmp.ne") && !cn.contains("xor"), cn.as_str());
    for k in 0..8 {
        let x: []u64 = [xs[k]];
        let p = xs[k] != 0 && (xs[k] & xs[k] - 1) == 0;
        same_result(&b, &c, "is", x, p as u64);
        same_result(&b, &c, "isnt", x, (!p) as u64);
    }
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

// The float rewrites `-ffast-math` allows: `x * 1` and `x + 0` go, a division by a constant becomes a
// product by its reciprocal, two constants of an addition chain fold, and a product added becomes one
// fused multiply-add, but for a loop's accumulator, and so does a product less a constant or a constant
// less a product by a constant; none happens without its flag (but the product by the reciprocal of 4,
// which is exact). The values are exact, so the results agree.
@test
fn fast_math_rewrites_float_arithmetic_only_when_allowed() {
    let src = M"(lir ptr 8
sym @f fn global
sym @h fn global
sym @g fn global
sym @acc fn global
sym @sub fn global
fn @f
  sig (f64) -> f64
b0(v0: f64):
  v1 = fconst.f64 0x3ff0000000000000
  v2 = fconst.f64 0x0
  v3 = fconst.f64 0x4010000000000000
  v4 = fmul.f64 v0, v1
  v5 = fadd.f64 v4, v2
  v6 = fdiv.f64 v5, v3
  ret v6
fn @h
  sig (f64) -> f64
b0(v0: f64):
  v1 = fconst.f64 0x3ff0000000000000
  v2 = fadd.f64 v0, v1
  v3 = fadd.f64 v2, v1
  ret v3
fn @g
  sig (f64, f64, f64) -> f64
b0(v0: f64, v1: f64, v2: f64):
  v3 = fmul.f64 v0, v1
  v4 = fadd.f64 v3, v2
  ret v4
fn @acc
  sig (f64, i64) -> f64
b0(v0: f64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = fconst.f64 0x0
  jmp b1(v2, v4)
b1(v5: i64, v6: f64):
  v7 = icmp.ult v5, v1
  br v7, b2, b3
b2:
  v8 = sitofp.f64 v5
  v9 = fmul.f64 v8, v0
  v10 = fadd.f64 v9, v6
  v11 = add.i64 v5, v3
  jmp b1(v11, v10)
b3:
  ret v6
fn @sub
  sig (f64, f64) -> f64
b0(v0: f64, v1: f64):
  v2 = fconst.f64 0x3fe8000000000000
  v3 = fconst.f64 0x4000000000000000
  v4 = fmul.f64 v0, v1
  v5 = fsub.f64 v4, v2
  v6 = fmul.f64 v3, v0
  v7 = fsub.f64 v1, v6
  v8 = fadd.f64 v5, v7
  ret v8
)";
    let all = FM_ASSOC | FM_RECIP | FM_FINITE | FM_NSZ | FM_CONTRACT;
    let (b, a) = optimized_fm(src, all, true);
    let f = text_of(&a, "f");
    assert(
        !f.contains("fdiv") && !f.contains("fadd") && f.contains("fmul.f64 v0, v1") && f.contains("0x3fd0000000000000"),
        f.as_str(),
    );
    let h = text_of(&a, "h");
    assert(h.contains("0x4000000000000000") && count_of(&h, "fadd") == 1, h.as_str());
    let g = text_of(&a, "g");
    assert(g.contains("fma.f64") && !g.contains("fadd"), g.as_str());
    let acc = text_of(&a, "acc");
    assert(!acc.contains("fma") && acc.contains("fmul") && acc.contains("fadd"), acc.as_str());
    // 2 * (0 + 1 + 2) = 6.
    let two3: []u64 = [0x4000000000000000, 3];
    same_result(&b, &a, "acc", two3, 0x4018000000000000);
    let sb = text_of(&a, "sub");
    assert(!sb.contains("fsub") && sb.contains("0xbfe8000000000000") && sb.contains("0xc000000000000000"), sb.as_str());
    // (2 * 3 - 0.75) + (3 - 2 * 2) = 4.25.
    let two_three: []u64 = [0x4000000000000000, 0x4008000000000000];
    same_result(&b, &a, "sub", two_three, 0x4011000000000000);
    let eight: []u64 = [0x4020000000000000];
    // 8 / 4 = 2; 8 + 1 + 1 = 10.
    same_result(&b, &a, "f", eight, 0x4000000000000000);
    same_result(&b, &a, "h", eight, 0x4024000000000000);
    // 2 * 3 + 4 = 10.
    let abc: []u64 = [0x4000000000000000, 0x4008000000000000, 0x4010000000000000];
    same_result(&b, &a, "g", abc, 0x4024000000000000);
    let (_, plain) = optimized_fm(src, 0, true);
    assert(text_of(&plain, "f").contains("fadd") && text_of(&plain, "g").contains("fadd"), "no flag, no rewrite");
    let (_, nofma) = optimized_fm(src, all, false);
    assert(!text_of(&nofma, "g").contains("fma"), "no fused multiply-add on the processor");
}

// The times `text` holds `pat`.
const fn count_of(text: &String, pat: str) u32 {
    let mut n: u32 = 0;
    let mut rest = text.as_str();
    let mut at = rest.find(pat);
    // Each step moves past one match.
    while at >= 0 {
        n += 1;
        rest = rest.slice(at as usize + pat.len(), rest.len());
        at = rest.find(pat);
    }
    return n;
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

// A chain of additions whose leaves are all at hand regroups into a balanced tree (`reassociate`): the
// pairs of parameters add first, and the sum is the same. A partial sum used twice (`v9`) is a leaf, its own
// chain too short to regroup.
@test
fn a_chain_of_additions_regroups_into_a_tree() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @sum8 fn global noinline
sym @drive fn global
fn @sum8
  sig (i64, i64, i64, i64, i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64, v6: i64, v7: i64):
  v8 = add.i64 v0, v1
  v9 = add.i64 v8, v2
  v10 = add.i64 v9, v3
  v11 = add.i64 v10, v4
  v12 = add.i64 v11, v5
  v13 = add.i64 v12, v6
  v14 = add.i64 v13, v7
  v15 = mul.i64 v14, v9
  ret v15
fn @drive
  sig () -> i64
b0:
  v0 = iconst.i64 1
  v1 = iconst.i64 2
  v2 = iconst.i64 3
  v3 = iconst.i64 4
  v4 = iconst.i64 5
  v5 = iconst.i64 6
  v6 = iconst.i64 7
  v7 = iconst.i64 -9
  v8 = call.i64 @sum8(v0, v1, v2, v3, v4, v5, v6, v7) : (i64, i64, i64, i64, i64, i64, i64, i64) -> i64
  ret v8
)",
    );
    let t = text_of(&a, "sum8");
    assert(t.contains("add.i64 v7, v6") && t.contains("add.i64 v5, v4") && t.contains("add.i64 v8, v2"), t.as_str());
    let none: []u64 = [];
    same_result(&b, &a, "drive", none, 114);
}

// An unsigned compare with a constant folds when the largest value of its other side settles it: a shift
// amount masked below 32 is below 32 (its overflow check goes), a bit count of a 32-bit value is at most 32,
// a value shifted right by 28 is below 16 (with the constant on the left too). A compare the bound does not settle
// stays: a bit count against 32 can be equal.
@test
fn compares_the_largest_value_settles_fold() {
    let text = M"(lir ptr 8
sym @shmask fn global
fn @shmask
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 31
  v3 = iconst.i32 32
  v4 = iconst.i32 16
  v5 = iconst.i32 0
  v6 = iconst.i32 28
  v7 = and.i32 v1, v2
  v8 = icmp.uge v7, v3
  br v8, b3, b1
b1:
  v9 = clz.i32 v0
  v10 = icmp.ugt v9, v3
  br v10, b3, b2
b2:
  v11 = lshr.i32 v0, v6
  v12 = icmp.ugt v4, v11
  v13 = icmp.uge v9, v3
  v14 = zext.i32 v13
  v15 = shl.i32 v0, v7
  v16 = add.i32 v15, v14
  br v12, b4(v16), b3
b3:
  ret v5
b4(v17: i32):
  ret v17
)";
    let (b, a) = optimized(text);
    let s = text_of(&a, "shmask");
    assert(!s.contains("icmp.ugt") && s.contains("icmp.uge") && !s.contains("select") && !s.contains("br "), s.as_str());
    same_result(&b, &a, "shmask", [3, 33], 6);
    same_result(&b, &a, "shmask", [0, 2], 1);
}

// A reference is never null (`nonnull`, through `ptrtoint`): a test of `select(c, 0, p)` against null, an
// `Option` of the reference, is the test of `c`, and the `Some` side reads `p` itself. Without the fact
// the select stays.
@test
fn a_null_test_of_a_selected_reference_tests_the_condition() {
    let text = M"(lir ptr 8
sym @last fn global noinline
sym @plain fn global noinline
sym @drive fn global
fn @last
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = iconst.i64 0
  v2 = iconst.i32 0
  v3 = load.i64 v0+8 align 3
  v4 = load.ptr v0 align 3
  v5 = ptradd v4, v3 * 4-4 nonnull
  v6 = ptrtoint.i64 v5
  v7 = icmp.eq v3, v1
  v8 = select.i64 v7, v1, v6
  v9 = icmp.ne v8, v1
  br v9, b1, b2
b1:
  v10 = inttoptr.ptr v8
  v11 = load.i32 v10 align 2
  ret v11
b2:
  ret v2
fn @plain
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = iconst.i64 0
  v2 = iconst.i32 0
  v3 = load.i64 v0+8 align 3
  v4 = load.ptr v0 align 3
  v5 = ptradd v4, v3 * 4-4
  v6 = ptrtoint.i64 v5
  v7 = icmp.eq v3, v1
  v8 = select.i64 v7, v1, v6
  v9 = icmp.ne v8, v1
  br v9, b1, b2
b1:
  v10 = inttoptr.ptr v8
  v11 = load.i32 v10 align 2
  ret v11
b2:
  ret v2
fn @drive
  sig () -> i32
  slot s0 size 16 align 3
  slot s1 size 8 align 2
b0:
  v0 = slotaddr s0
  v1 = slotaddr s1
  v2 = iconst.i32 5
  v3 = iconst.i32 7
  v4 = iconst.i64 2
  v5 = iconst.i64 0
  store v2, v1 align 2
  store v3, v1+4 align 2
  store v1, v0 align 3
  store v4, v0+8 align 3
  v6 = call.i32 @last(v0) : (ptr) -> i32
  v7 = call.i32 @plain(v0) : (ptr) -> i32
  store v5, v0+8 align 3
  v8 = call.i32 @last(v0) : (ptr) -> i32
  v9 = add.i32 v6, v7
  v10 = add.i32 v9, v8
  ret v10
)";
    let (b, a) = optimized(text);
    let l = text_of(&a, "last");
    assert(!l.contains("select"), l.as_str());
    let p = text_of(&a, "plain");
    assert(p.contains("select"), p.as_str());
    // A plain address equal to a reference's takes its place without the fact: its null test stays.
    let (_, a2) = optimized(
        M"(lir ptr 8
sym @twin fn global
fn @twin
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = ptradd v0, v1 * 4 nonnull
  v4 = ptrtoint.i64 v3
  v5 = ptradd v0, v1 * 4
  v6 = ptrtoint.i64 v5
  v7 = icmp.eq v6, v2
  v8 = zext.i64 v7
  v9 = add.i64 v4, v8
  ret v9
)",
    );
    let w = text_of(&a2, "twin");
    assert(w.contains("icmp.eq"), w.as_str());
    let none: []u64 = [];
    same_result(&b, &a, "drive", none, 14);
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

// Inside `i < 1000`, the bound decides: `i % 4096` is `i`, `i / 2000` is 0, `i >> 10` is 0, `i & 1023` is
// `i`, `i < 5000` holds; `i % 500` stays (its one magic product).
@test
fn a_bound_the_loop_test_sets_folds_remainders_shifts_and_masks() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig () -> i64
b0:
  v0 = iconst.i64 0
  v1 = iconst.i64 1
  v2 = iconst.i64 1000
  v3 = iconst.i64 4096
  v4 = iconst.i64 2000
  v5 = iconst.i64 10
  v6 = iconst.i64 1023
  v7 = iconst.i64 5000
  v8 = iconst.i64 500
  jmp b1(v0, v0)
b1(v9: i64, v10: i64):
  v11 = icmp.ult v9, v2
  br v11, b2, b3
b2:
  v12 = urem.i64 v9, v3
  v13 = udiv.i64 v9, v4
  v14 = lshr.i64 v9, v5
  v15 = and.i64 v9, v6
  v16 = icmp.ult v9, v7
  v17 = zext.i64 v16
  v18 = urem.i64 v9, v8
  v19 = add.i64 v12, v13
  v20 = add.i64 v19, v14
  v21 = add.i64 v20, v15
  v22 = add.i64 v21, v17
  v23 = add.i64 v22, v18
  v24 = add.i64 v10, v23
  v25 = add.i64 v9, v1
  jmp b1(v25, v24)
b3:
  ret v10
)",
    );
    let t = text_of(&a, "f");
    assert(count_of(&t, "mulhu") == 1 && count_of(&t, "udiv") == 0 && count_of(&t, "icmp.ult") <= 1, t.as_str());
    let none: []u64 = [];
    same_result(&b, &a, "f", none, 1249500);
}

// A truncation keeps its operand's bound when the narrower type holds it: `trunc.i8 (x & 7) < 8` holds;
// `trunc.i8 (x & 496)` may be any multiple of 16, so its `< 200` stays.
@test
fn a_truncation_keeps_the_bound_its_type_holds() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (i32) -> i64
b0(v0: i32):
  v1 = iconst.i32 7
  v2 = iconst.i8 8
  v3 = iconst.i32 496
  v4 = iconst.i8 200
  v5 = and.i32 v0, v1
  v6 = trunc.i8 v5
  v7 = icmp.ult v6, v2
  v8 = and.i32 v0, v3
  v9 = trunc.i8 v8
  v10 = icmp.ult v9, v4
  v11 = zext.i64 v7
  v12 = zext.i64 v10
  v13 = add.i64 v11, v12
  ret v13
)",
    );
    let t = text_of(&a, "f");
    assert(count_of(&t, "icmp.ult") == 1, t.as_str());
    let small: []u64 = [0x2C];
    same_result(&b, &a, "f", small, 2);
    let big: []u64 = [0xF0];
    same_result(&b, &a, "f", big, 1);
}

// A branch bounds its operand from below too: past `x <=u 1`, `x - 1` is not 0, so its leading zeros are
// below the width and `clz(x - 1) >=u 32` fails (`@f`); past `0 <u x`, `ctz(x) <u 32` holds
// (`@h`). Past `x <=u 0` alone `x - 1` may be 0, so `@g`'s test stays. Past `x != 0`, `31 - clz(x)` clears
// bits of 31 alone: an `xor` (`@l`, whose 0 aborts); so does `-1 - x` of 64 bits, whose mask is every bit (`@n`).
@test
fn a_lower_bound_decides_tests_of_leading_and_trailing_zeros() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f fn global
sym @g fn global
sym @h fn global
sym @l fn global
sym @n fn global
sym @abort fn global
fn @f
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 1
  v2 = iconst.i32 -1
  v3 = iconst.i32 32
  v4 = iconst.i32 99
  v5 = icmp.ule v0, v1
  br v5, b1, b2
b1:
  ret v1
b2:
  v6 = add.i32 v0, v2
  v7 = clz.i32 v6
  v8 = icmp.uge v7, v3
  br v8, b3, b4
b3:
  ret v4
b4:
  ret v7
fn @g
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 -1
  v3 = iconst.i32 32
  v4 = iconst.i32 99
  v5 = icmp.ule v0, v1
  br v5, b1, b2
b1:
  ret v1
b2:
  v6 = add.i32 v0, v2
  v7 = clz.i32 v6
  v8 = icmp.uge v7, v3
  br v8, b3, b4
b3:
  ret v4
b4:
  ret v7
fn @h
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 32
  v3 = iconst.i32 99
  v4 = icmp.ult v1, v0
  br v4, b1, b2
b1:
  v5 = ctz.i32 v0
  v6 = icmp.ult v5, v2
  br v6, b3, b2
b2:
  ret v3
b3:
  ret v5
fn @l
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 31
  v3 = icmp.ne v0, v1
  br v3, b1, b2
b1:
  v4 = clz.i32 v0
  v5 = sub.i32 v2, v4
  ret v5
b2:
  call @abort() : () -> void
  unreachable
fn @n
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 -1
  v2 = sub.i64 v1, v0
  ret v2
)",
    );
    let l = text_of(&a, "l");
    let n = text_of(&a, "n");
    assert(!n.contains("sub"), n.as_str());
    assert(l.contains("xor.i32") && !l.contains("sub"), l.as_str());
    let f = text_of(&a, "f");
    let g = text_of(&a, "g");
    let h = text_of(&a, "h");
    assert(count_of(&f, "icmp") == 1 && !f.contains("99"), f.as_str());
    assert(count_of(&g, "icmp") == 2, g.as_str());
    assert(count_of(&h, "icmp") == 1, h.as_str());
    let xs: [u64; 6] = [0, 1, 2, 3, 0x80000000, 0xFFFFFFFF];
    let fw: [u64; 6] = [1, 1, 31, 30, 1, 0];
    let gw: [u64; 6] = [0, 99, 31, 30, 1, 0];
    let hw: [u64; 6] = [99, 0, 1, 0, 31, 0];
    let lw: [u64; 6] = [0, 0, 1, 1, 31, 31];
    for k in 0..6usize {
        let one: [u64; 1] = [xs[k]];
        same_result(&b, &a, "f", one[0..1], fw[k]);
        same_result(&b, &a, "g", one[0..1], gw[k]);
        same_result(&b, &a, "h", one[0..1], hw[k]);
        same_result(&b, &a, "n", one[0..1], ~xs[k]);
        // 0 calls `abort`.
        if k != 0 {
            same_result(&b, &a, "l", one[0..1], lw[k]);
        }
    }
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

// Lane operations of two constant vectors (a splat of a constant, a wide constant) are a wide constant,
// lane by lane and wrapping: a product, a difference, a sum, an `and`, an `or`.
@test
fn lane_operations_of_constants_fold() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @lanes fn global noinline
fn @lanes
  sig () -> i64
  slot s0 size 16 align 4
b0:
  v0 = iconst.i32 -3
  v1 = splat.v4i32 v0
  v2 = wconst.v4i32 0x200000001, 0x7fffffff80000000
  v3 = mul.v4i32 v1, v2
  v4 = sub.v4i32 v3, v2
  v5 = add.v4i32 v4, v1
  v6 = and.v4i32 v5, v2
  v7 = or.v4i32 v6, v4
  v8 = slotaddr s0
  store v7, v8 align 4
  v9 = load.i64 v8 align 3
  v10 = load.i64 v8+8 align 3
  v11 = xor.i64 v9, v10
  ret v11
)",
    );
    let l = text_of(&a, "lanes");
    assert(!l.contains(".v4i32 v"), l.as_str());
    let none: []u64 = [];
    same_result(&b, &a, "lanes", none, 0xFFFFFFFD7FFFFFFD);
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

// A `bool` payload read only under its tag's test is 0 or 1 there alone: `Err(2)`'s payload byte is 2,
// so the read leaves its test without its bound where promotion reads it at the copy (`@copied`), where
// if-conversion moves it (`@moved`, whose slot a call takes) and where it leaves a loop (`@looped`), and
// `x ? 0 : f` stays a choice.
@test
fn a_payload_read_leaves_its_test_without_its_bound() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @peek fn global noinline
sym @copied fn global noinline
sym @moved fn global noinline
sym @looped fn global noinline
sym @drive fn global
fn @peek
  sig (ptr) -> void
b0(v0: ptr):
  v1 = iconst.i8 0
  store v1, v0+8 align 0
  ret
fn @copied
  sig (ptr) -> i8
  slot s0 size 12 align 2
  slot s1 size 1 align 0
b0(v0: ptr):
  v1 = slotaddr s0
  v2 = iconst.i64 12
  memcpy v1, v0, v2
  v3 = load.i8 v1 align 0 range 1
  v4 = iconst.i8 0
  v5 = icmp.ne v3, v4
  v6 = slotaddr s1
  br v5, b2, b1
b1:
  v7 = load.i8 v1+4 align 0 bool
  store v7, v6 align 0
  jmp b3
b2:
  store v4, v6 align 0
  jmp b3
b3:
  v8 = load.i8 v6 align 0
  ret v8
fn @moved
  sig (ptr) -> i8
  slot s0 size 12 align 2
b0(v0: ptr):
  v1 = slotaddr s0
  v2 = iconst.i64 12
  memcpy v1, v0, v2
  call @peek(v1) : (ptr) -> void
  v3 = load.i8 v1 align 0 range 1
  v4 = iconst.i8 0
  v5 = icmp.ne v3, v4
  br v5, b2, b1
b1:
  v6 = load.i8 v1+4 align 0 bool
  jmp b3(v6)
b2:
  jmp b3(v4)
b3(v7: i8):
  ret v7
fn @looped
  sig (ptr, i64) -> i8
  slot s0 size 12 align 2
  slot s1 size 1 align 0
b0(v0: ptr, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 12
  memcpy v2, v0, v3
  call @peek(v2) : (ptr) -> void
  v4 = load.i8 v2 align 0 range 1
  v5 = iconst.i8 0
  v6 = icmp.ne v4, v5
  v7 = iconst.i64 0
  v8 = slotaddr s1
  jmp b1(v7, v5)
b1(v9: i64, v10: i8):
  v11 = icmp.ult v9, v1
  br v11, b2, b6
b2:
  br v6, b4, b3
b3:
  v12 = load.i8 v2+4 align 0 bool
  store v12, v8 align 0
  jmp b5
b4:
  store v5, v8 align 0
  jmp b5
b5:
  v13 = load.i8 v8 align 0
  v14 = or.i8 v10, v13
  v15 = iconst.i64 1
  v16 = add.i64 v9, v15
  jmp b1(v16, v14)
b6:
  ret v10
fn @drive
  sig () -> i8
  slot s0 size 12 align 2
b0:
  v0 = slotaddr s0
  v1 = iconst.i8 1
  store v1, v0 align 0
  v2 = iconst.i32 2
  store v2, v0+4 align 2
  v3 = call.i8 @copied(v0) : (ptr) -> i8
  v4 = call.i8 @moved(v0) : (ptr) -> i8
  v5 = iconst.i64 3
  v6 = call.i8 @looped(v0, v5) : (ptr, i64) -> i8
  v7 = or.i8 v3, v4
  v8 = or.i8 v7, v6
  ret v8
)",
    );
    let none: []u64 = [];
    same_result(&b, &a, "drive", none, 0);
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

// A branch on a condition a dominating branch decided jumps: the edge into its block fixed the value (the
// one branch left may become a select of the two returns).
@test
fn a_branch_a_dominating_branch_decided_jumps() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @k fn global
fn @k
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.ult v0, v1
  br v2, b1, b2
b1:
  ret v0
b2:
  br v2, b3, b4
b3:
  ret v1
b4:
  v3 = add.i64 v0, v1
  ret v3
)",
    );
    let t = text_of(&a, "k");
    let first = t.as_str().find("br ");
    assert(
        (first < 0 || t.as_str().slice(first as usize + 3, t.len()).find("br ") < 0) && !t.contains("ret v1"),
        t.as_str(),
    );
    let lo: []u64 = [1, 3];
    same_result(&b, &a, "k", lo, 1);
    let hi: []u64 = [5, 3];
    same_result(&b, &a, "k", hi, 8);
}

// A branch whose sides reach one block through empty blocks becomes a select; a loop over the lesser of
// two lengths drops its counter's checks against each (`i <u min(a, b)` decides `i <u a`, `i >=u b`), not
// against the greater one; a side with an instruction that may trap stays a branch.
@test
fn a_minimum_becomes_a_select_whose_bound_decides_checks() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @sum fn global
sym @big fn global
sym @arm fn global
fn @sum
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = icmp.ult v0, v1
  br v4, b1, b2
b1:
  jmp b3(v0)
b2:
  jmp b3(v1)
b3(v5: i64):
  jmp b4(v2, v2)
b4(v6: i64, v7: i64):
  v8 = icmp.ult v6, v5
  br v8, b5, b9
b5:
  v9 = icmp.ult v6, v0
  br v9, b6, b8
b6:
  v10 = icmp.uge v6, v1
  br v10, b8, b7
b7:
  v11 = add.i64 v7, v6
  v12 = add.i64 v6, v3
  jmp b4(v12, v11)
b8: cold
  panic "index out of bounds"
b9:
  ret v7
fn @big
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = icmp.ult v0, v1
  br v4, b1, b2
b1:
  jmp b3(v1)
b2:
  jmp b3(v0)
b3(v5: i64):
  jmp b4(v2, v2)
b4(v6: i64, v7: i64):
  v8 = icmp.ult v6, v5
  br v8, b5, b8
b5:
  v9 = icmp.ult v6, v0
  br v9, b6, b7
b6:
  v10 = add.i64 v7, v6
  v11 = add.i64 v6, v3
  jmp b4(v11, v10)
b7: cold
  panic "index out of bounds"
b8:
  ret v7
fn @arm
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = icmp.ult v0, v1
  br v3, b1, b2
b1:
  v4 = udiv.i64 v0, v1
  jmp b3(v4)
b2:
  jmp b3(v1)
b3(v5: i64):
  ret v5
)",
    );
    let s = text_of(&a, "sum");
    assert(s.contains("select.i64") && !s.contains("panic") && count_of(&s, "icmp") == 2, s.as_str());
    let short_first: []u64 = [3, 5];
    same_result(&b, &a, "sum", short_first, 3);
    let short_second: []u64 = [5, 3];
    same_result(&b, &a, "sum", short_second, 3);
    let g = text_of(&a, "big");
    assert(g.contains("select.i64") && g.contains("panic") && count_of(&g, "icmp") == 3, g.as_str());
    let equal: []u64 = [4, 4];
    same_result(&b, &a, "big", equal, 6);
    let r = text_of(&a, "arm");
    assert(!r.contains("select") && r.contains("br "), r.as_str());
    let greater: []u64 = [9, 7];
    same_result(&b, &a, "arm", greater, 7);
    let lesser: []u64 = [2, 7];
    same_result(&b, &a, "arm", lesser, 0);
}

// Function `name` of `before` and of `after` on arguments `args` both panic.
fn same_panic(before: &Package, after: &Package, name: str, args: []u64) {
    let mut e = leval::Eval::new(before);
    let o = e.run(before.find_symbol(name), args);
    let mut e2 = leval::Eval::new(after);
    let o2 = e2.run(after.find_symbol(name), args);
    assert(o.kind != leval::EV_OK, name);
    assert_eq(o2.kind, o.kind);
    assert(o.msg.as_str() == o2.msg.as_str(), o2.msg.as_str());
}

// An order fact `x <u y` holds for each value `y` is at most: `n` of a saturating `n - 1` (`sat`), the
// length a dominating branch keeps `n` at most (`guarded`), a length equal to the bound (`eqlen`); `w % n`
// is below an `n` of at least 1 (`rem`), and a value below another's lower bound is below it (`low`, and
// `eqk`, a length equal to a constant bounded from both sides). Not
// `n` of an `n - 2` below `n`'s lower bound (`wraps`), nor of a select of `n - 2` on `n >=u 1` (`unsat`),
// nor a shift whose bound reaches the lower bound (`high`): each of those checks fails and panics.
@test
fn order_facts_follow_the_values_a_bound_is_at_most() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @sat fn global
sym @unsat fn global
sym @wraps fn global
sym @guarded fn global
sym @eqlen fn global
sym @rem fn global
sym @low fn global
sym @high fn global
sym @eqk fn global
fn @eqk
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 256
  v4 = iconst.i64 255
  v5 = icmp.ne v0, v3
  br v5, b3, b1
b1:
  v6 = and.i64 v1, v4
  v7 = icmp.ult v6, v0
  br v7, b2, b4
b2:
  ret v6
b3:
  ret v2
b4: cold
  panic "index out of bounds"
fn @sat
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = icmp.uge v0, v2
  v4 = sub.i64 v0, v2
  v5 = select.i64 v3, v4, v1
  jmp b1(v1, v1)
b1(v6: i64, v7: i64):
  v8 = icmp.ult v6, v5
  br v8, b2, b4
b2:
  v9 = icmp.ult v6, v0
  br v9, b3, b5
b3:
  v10 = add.i64 v7, v6
  v11 = add.i64 v6, v2
  jmp b1(v11, v10)
b4:
  ret v7
b5: cold
  panic "index out of bounds"
fn @unsat
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = iconst.i64 2
  v4 = icmp.uge v0, v2
  v5 = sub.i64 v0, v3
  v6 = select.i64 v4, v5, v1
  jmp b1(v1, v1)
b1(v7: i64, v8: i64):
  v9 = icmp.ult v7, v6
  br v9, b2, b4
b2:
  v10 = icmp.ult v7, v0
  br v10, b3, b5
b3:
  v11 = add.i64 v8, v7
  v12 = add.i64 v7, v2
  jmp b1(v12, v11)
b4:
  ret v8
b5: cold
  panic "index out of bounds"
fn @wraps
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = iconst.i64 2
  v4 = icmp.eq v0, v1
  br v4, b5, b1
b1:
  v5 = sub.i64 v0, v3
  jmp b2(v1, v1)
b2(v6: i64, v7: i64):
  v8 = icmp.ult v6, v5
  br v8, b3, b7
b3:
  v9 = icmp.ult v6, v0
  br v9, b4, b6
b4:
  v10 = add.i64 v7, v6
  v11 = add.i64 v6, v2
  jmp b2(v11, v10)
b5:
  ret v1
b6: cold
  panic "index out of bounds"
b7:
  ret v7
fn @guarded
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = icmp.ugt v0, v1
  br v4, b6, b1
b1:
  jmp b2(v2, v2)
b2(v5: i64, v6: i64):
  v7 = icmp.ult v5, v0
  br v7, b3, b5
b3:
  v8 = icmp.ult v5, v1
  br v8, b4, b7
b4:
  v9 = add.i64 v6, v5
  v10 = add.i64 v5, v3
  jmp b2(v10, v9)
b5:
  ret v6
b6:
  ret v2
b7: cold
  panic "index out of bounds"
fn @eqlen
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = icmp.ne v0, v1
  br v4, b6, b1
b1:
  jmp b2(v2, v2)
b2(v5: i64, v6: i64):
  v7 = icmp.ult v5, v0
  br v7, b3, b5
b3:
  v8 = icmp.uge v5, v1
  br v8, b7, b4
b4:
  v9 = add.i64 v6, v5
  v10 = add.i64 v5, v3
  jmp b2(v10, v9)
b5:
  ret v6
b6:
  ret v2
b7: cold
  panic "index out of bounds"
fn @rem
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.eq v1, v2
  br v3, b3, b1
b1:
  v4 = urem.i64 v0, v1
  v5 = icmp.ult v4, v1
  br v5, b2, b4
b2:
  ret v4
b3:
  ret v2
b4: cold
  panic "index out of bounds"
fn @low
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 200
  v4 = iconst.i64 57
  v5 = icmp.ult v0, v3
  br v5, b3, b1
b1:
  v6 = lshr.i64 v1, v4
  v7 = icmp.ult v6, v0
  br v7, b2, b4
b2:
  ret v6
b3:
  ret v2
b4: cold
  panic "index out of bounds"
fn @high
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 200
  v4 = iconst.i64 56
  v5 = icmp.ult v0, v3
  br v5, b3, b1
b1:
  v6 = lshr.i64 v1, v4
  v7 = icmp.ult v6, v0
  br v7, b2, b4
b2:
  ret v6
b3:
  ret v2
b4: cold
  panic "index out of bounds"
)",
    );
    for name in ["sat", "guarded", "eqlen", "rem", "low", "eqk"] {
        let t = text_of(&a, name);
        assert(!t.contains("panic"), t.as_str());
    }
    for name in ["unsat", "wraps", "high"] {
        let t = text_of(&a, name);
        assert(t.contains("panic"), t.as_str());
    }
    let five: []u64 = [5];
    same_result(&b, &a, "sat", five, 6);
    let zero: []u64 = [0];
    same_result(&b, &a, "sat", zero, 0);
    same_result(&b, &a, "unsat", five, 3);
    let one: []u64 = [1];
    same_panic(&b, &a, "unsat", one);
    same_result(&b, &a, "wraps", five, 3);
    same_panic(&b, &a, "wraps", one);
    let fits: []u64 = [4, 10];
    same_result(&b, &a, "guarded", fits, 6);
    let over: []u64 = [10, 4];
    same_result(&b, &a, "guarded", over, 0);
    let equal: []u64 = [4, 4];
    same_result(&b, &a, "eqlen", equal, 6);
    let unequal: []u64 = [4, 5];
    same_result(&b, &a, "eqlen", unequal, 0);
    let r: []u64 = [17, 5];
    same_result(&b, &a, "rem", r, 2);
    let big: []u64 = [200, 0xFFFFFFFFFFFFFFFF];
    same_result(&b, &a, "low", big, 127);
    same_panic(&b, &a, "high", big);
    let small: []u64 = [199, 0xFFFFFFFFFFFFFFFF];
    same_result(&b, &a, "high", small, 0);
    let k: []u64 = [256, 0x1234];
    same_result(&b, &a, "eqk", k, 0x34);
}

// A binary search's midpoint `lo + ((hi - lo) >> 1)` is below `hi` where `lo <u hi` holds, and `hi`,
// whose back edges pass itself or the midpoint, stays at most its start, the length: the check of the
// midpoint goes (`param_bounds`, `mid_top`). Under `lo <=u hi` the midpoint may be `hi`: the check stays
// and fails for a key past every element.
@test
fn a_binary_search_midpoint_stays_below_the_length() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @bs fn global
sym @incl fn global
fn @bs
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jmp b1(v2, v0)
b1(v4: i64, v5: i64):
  v6 = icmp.ult v4, v5
  br v6, b2, b4
b2:
  v7 = sub.i64 v5, v4
  v8 = lshr.i64 v7, v3
  v9 = add.i64 v4, v8
  v10 = icmp.ult v9, v0
  br v10, b3, b5
b3:
  v11 = icmp.ult v9, v1
  v12 = add.i64 v9, v3
  v13 = select.i64 v11, v12, v4
  v14 = select.i64 v11, v5, v9
  jmp b1(v13, v14)
b4:
  ret v4
b5: cold
  panic "index out of bounds"
fn @incl
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jmp b1(v2, v0)
b1(v4: i64, v5: i64):
  v6 = icmp.ule v4, v5
  br v6, b2, b4
b2:
  v7 = sub.i64 v5, v4
  v8 = lshr.i64 v7, v3
  v9 = add.i64 v4, v8
  v10 = icmp.ult v9, v0
  br v10, b3, b5
b3:
  v11 = icmp.ult v9, v1
  v12 = add.i64 v9, v3
  v13 = select.i64 v11, v12, v4
  v14 = select.i64 v11, v5, v9
  jmp b1(v13, v14)
b4:
  ret v4
b5: cold
  panic "index out of bounds"
)",
    );
    let t = text_of(&a, "bs");
    assert(!t.contains("panic"), t.as_str());
    let i = text_of(&a, "incl");
    assert(i.contains("panic"), i.as_str());
    for n in [0u64, 1, 2, 7, 100] {
        for key in [0u64, 3, 1000] {
            let x: [u64; 2] = [n, key];
            same_result(&b, &a, "bs", x[0..2], key.min(n));
        }
    }
    let past: []u64 = [7, 1000];
    same_panic(&b, &a, "incl", past);
}

// A signed counter from 0 by steps of 1 under `i <s n` stays at least 0 (`param_bounds`), so `i <s n` is
// `i <u n`, and its sign extension stays below the extension of `n`, which a branch keeps at most the
// length: the check of `sext(i) <u len` goes. From -1 the extension of the first `i` is huge: it stays.
@test
fn a_signed_counter_from_zero_indexes_below_the_length() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @up fn global
sym @neg fn global
fn @up
  sig (i32, i64) -> i64
b0(v0: i32, v1: i64):
  v2 = iconst.i32 0
  v3 = iconst.i32 1
  v4 = iconst.i64 0
  v5 = icmp.slt v0, v2
  br v5, b6, b1
b1:
  v6 = sext.i64 v0
  v7 = icmp.ugt v6, v1
  br v7, b6, b2(v2, v4)
b2(v8: i32, v9: i64):
  v10 = icmp.slt v8, v0
  br v10, b3, b5
b3:
  v11 = sext.i64 v8
  v12 = icmp.ult v11, v1
  br v12, b4, b7
b4:
  v13 = add.i64 v9, v11
  v14 = add.i32 v8, v3
  jmp b2(v14, v13)
b5:
  ret v9
b6:
  ret v4
b7: cold
  panic "index out of bounds"
fn @neg
  sig (i32, i64) -> i64
b0(v0: i32, v1: i64):
  v2 = iconst.i32 -1
  v3 = iconst.i32 1
  v4 = iconst.i64 0
  v5 = icmp.slt v0, v2
  br v5, b6, b1
b1:
  v6 = sext.i64 v0
  v7 = icmp.ugt v6, v1
  br v7, b6, b2(v2, v4)
b2(v8: i32, v9: i64):
  v10 = icmp.slt v8, v0
  br v10, b3, b5
b3:
  v11 = sext.i64 v8
  v12 = icmp.ult v11, v1
  br v12, b4, b7
b4:
  v13 = add.i64 v9, v11
  v14 = add.i32 v8, v3
  jmp b2(v14, v13)
b5:
  ret v9
b6:
  ret v4
b7: cold
  panic "index out of bounds"
)",
    );
    let t = text_of(&a, "up");
    assert(!t.contains("panic"), t.as_str());
    let n = text_of(&a, "neg");
    assert(n.contains("panic"), n.as_str());
    let five: []u64 = [5, 10];
    same_result(&b, &a, "up", five, 10);
    let all: []u64 = [10, 10];
    same_result(&b, &a, "up", all, 45);
    let over: []u64 = [11, 10];
    same_result(&b, &a, "up", over, 0);
    let negative: []u64 = [0xFFFFFFFF, 10];
    same_result(&b, &a, "up", negative, 0);
    same_panic(&b, &a, "neg", five);
}

// A binary search's `(lo + hi) >> 1` under `lo <u hi` with `hi` from a length at most half the type's range
// stays at most `hi` (`param_bounds`) and below it (`half_sum`): its check goes. From a length of any
// value the sum may wrap and the check stays.
@test
fn a_midpoint_of_a_sum_that_cannot_wrap_stays_below_the_length() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @half fn global
sym @any fn global
fn @half
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = lshr.i64 v0, v2
  v4 = iconst.i64 0
  jmp b1(v4, v3)
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v6
  br v7, b2, b6
b2:
  v8 = add.i64 v5, v6
  v9 = lshr.i64 v8, v2
  v10 = icmp.ult v9, v3
  br v10, b3, b5
b3:
  v11 = icmp.ult v9, v1
  br v11, b4, b1(v5, v9)
b4:
  v12 = add.i64 v9, v2
  jmp b1(v12, v6)
b5: cold
  panic "index out of bounds"
b6:
  ret v5
fn @any
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = sub.i64 v0, v2
  v4 = iconst.i64 0
  jmp b1(v4, v3)
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v6
  br v7, b2, b6
b2:
  v8 = add.i64 v5, v6
  v9 = lshr.i64 v8, v2
  v10 = icmp.ult v9, v3
  br v10, b3, b5
b3:
  v11 = icmp.ult v9, v1
  br v11, b4, b1(v5, v9)
b4:
  v12 = add.i64 v9, v2
  jmp b1(v12, v6)
b5: cold
  panic "index out of bounds"
b6:
  ret v5
)",
    );
    let t = text_of(&a, "half");
    assert(!t.contains("panic"), t.as_str());
    let n = text_of(&a, "any");
    assert(n.contains("panic"), n.as_str());
    // (2 * len, key): the first index from 0 whose value is not below the key, each index its value.
    let mid: []u64 = [20, 7];
    same_result(&b, &a, "half", mid, 7);
    let past: []u64 = [20, 30];
    same_result(&b, &a, "half", past, 10);
    let wide: []u64 = [0xFFFF_FFFF_FFFF_FFFF, 0xFFFF_FFFF_FFFF_FFF0];
    same_result(&b, &a, "half", wide, 0x7FFF_FFFF_FFFF_FFFF);
    let some: []u64 = [21, 7];
    same_result(&b, &a, "any", some, 7);
}

// `y | 1` is at least 1 (`lbound`), so its test against 0 before a division folds; `y & 1` may be 0 and
// keeps its test.
@test
fn a_value_or_a_nonzero_constant_is_no_zero_divisor() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @set fn global
sym @mask fn global
fn @set
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = iconst.i64 0
  v4 = or.i64 v1, v2
  v5 = icmp.eq v4, v3
  br v5, b1, b2
b1: cold
  panic "attempt to divide by zero"
b2:
  v6 = udiv.i64 v0, v4
  ret v6
fn @mask
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = iconst.i64 0
  v4 = and.i64 v1, v2
  v5 = icmp.eq v4, v3
  br v5, b1, b2
b1: cold
  panic "attempt to divide by zero"
b2:
  v6 = udiv.i64 v0, v4
  ret v6
)",
    );
    let t = text_of(&a, "set");
    assert(!t.contains("panic"), t.as_str());
    let m = text_of(&a, "mask");
    assert(m.contains("panic"), m.as_str());
    let even: []u64 = [12, 4];
    same_result(&b, &a, "set", even, 2);
    same_panic(&b, &a, "mask", even);
    let odd: []u64 = [12, 3];
    same_result(&b, &a, "mask", odd, 12);
}

// A header parameter whose every edge in passes a value the edge's test, or on a back edge the header's
// test, keeps below `len`, or a parameter the first is below (`i = j` after `j <u len`), stays below `len`
// (`edge_bound`), also through parameters of blocks with one edge in the walk has not forwarded yet (a
// rotated loop's first test and latch, `edge_value`): its check goes. The
// check of a sum the test does not bound (`j + k`, the test on `j`) stays, and so does one of a start of 5
// that a test of another value (`k <u len`) does not bound, and one that a second back edge passes past
// `len`.
@test
fn a_parameter_every_edge_keeps_below_a_bound_stays_below_it() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @trail fn global
sym @header fn global
sym @lead fn global
sym @five fn global
sym @jump fn global
sym @peeled fn global
fn @trail
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.ult v1, v0
  br v3, b1(v2, v1, v2), b4(v2)
b1(v4: i64, v5: i64, v6: i64):
  v7 = icmp.uge v4, v0
  br v7, b3, b2
b2:
  v8 = add.i64 v6, v4
  v9 = add.i64 v5, v1
  v10 = icmp.ult v9, v0
  br v10, b1(v5, v9, v8), b4(v8)
b3: cold
  panic "index out of bounds"
b4(v11: i64):
  ret v11
fn @header
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.ult v1, v0
  br v3, b1(v2, v1, v2), b4(v2)
b1(v4: i64, v5: i64, v6: i64):
  v7 = icmp.ult v5, v0
  br v7, b2, b4(v6)
b2:
  v8 = icmp.uge v4, v0
  br v8, b3, b5
b3: cold
  panic "index out of bounds"
b4(v9: i64):
  ret v9
b5:
  v10 = add.i64 v6, v4
  v11 = add.i64 v5, v1
  jmp b1(v5, v11, v10)
fn @lead
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.ult v1, v0
  br v3, b1(v2, v1, v2), b4(v2)
b1(v4: i64, v5: i64, v6: i64):
  v7 = add.i64 v5, v1
  v8 = icmp.uge v7, v0
  br v8, b3, b2
b2:
  v9 = add.i64 v6, v4
  v10 = icmp.ult v5, v0
  br v10, b1(v5, v7, v9), b4(v9)
b3: cold
  panic "index out of bounds"
b4(v11: i64):
  ret v11
fn @five
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 5
  v3 = icmp.ult v1, v0
  br v3, b1(v2, v2), b4(v2)
b1(v4: i64, v5: i64):
  v6 = icmp.uge v4, v0
  br v6, b3, b2
b2:
  v7 = add.i64 v5, v4
  v8 = add.i64 v4, v1
  v9 = icmp.ult v8, v0
  br v9, b1(v8, v7), b4(v7)
b3: cold
  panic "index out of bounds"
b4(v10: i64):
  ret v10
fn @jump
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 4
  v4 = iconst.i64 100
  v5 = icmp.ult v1, v0
  br v5, b1(v2, v1, v2), b5(v2)
b1(v6: i64, v7: i64, v8: i64):
  v9 = icmp.ult v7, v0
  br v9, b2, b5(v8)
b2:
  v10 = icmp.uge v6, v0
  br v10, b3, b4
b3: cold
  panic "index out of bounds"
b4:
  v11 = add.i64 v8, v6
  v12 = add.i64 v7, v1
  v13 = icmp.ult v11, v3
  br v13, b1(v7, v12, v11), b6
b5(v14: i64):
  ret v14
b6:
  v15 = add.i64 v7, v4
  jmp b1(v15, v12, v11)
fn @peeled
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  jmp b1(v2, v2)
b1(v3: i64, v4: i64):
  v5 = add.i64 v3, v1
  v6 = icmp.ult v5, v0
  br v6, b2(v3, v5, v4), b6(v4)
b2(v7: i64, v8: i64, v9: i64):
  v10 = icmp.uge v7, v0
  br v10, b5, b3
b3:
  v11 = add.i64 v9, v7
  jmp b4(v8, v11)
b4(v12: i64, v13: i64):
  v14 = add.i64 v12, v1
  v15 = icmp.ult v14, v0
  br v15, b2(v12, v14, v13), b6(v13)
b5: cold
  panic "index out of bounds"
b6(v16: i64):
  ret v16
)",
    );
    for f in ["trail", "header", "peeled"] {
        let t = text_of(&a, f);
        assert(!t.contains("panic"), t.as_str());
    }
    for f in ["lead", "five", "jump"] {
        let t = text_of(&a, f);
        assert(t.contains("panic"), t.as_str());
    }
    // (len, step): the indexes 0, 3, 6.
    let three: []u64 = [9, 3];
    same_result(&b, &a, "trail", three, 3);
    let none: []u64 = [3, 3];
    same_result(&b, &a, "trail", none, 0);
    same_result(&b, &a, "header", three, 3);
    same_result(&b, &a, "header", none, 0);
    same_result(&b, &a, "peeled", three, 3);
    same_result(&b, &a, "peeled", none, 0);
    same_panic(&b, &a, "lead", three);
    let one: []u64 = [9, 1];
    same_result(&b, &a, "five", one, 31);
    let short: []u64 = [3, 1];
    same_panic(&b, &a, "five", short);
    same_result(&b, &a, "jump", three, 3);
    let far: []u64 = [20, 5];
    same_panic(&b, &a, "jump", far);
}

// A counter down by 1 under `0 <u i`, or whose every value in is nonzero (`i != 0` on each edge in), stays
// at most its start and at least 1 (`param_bounds`): `i - 1` is below a start `len`. From a value no edge
// proves nonzero (a start of 0 steps to the type's greatest value), or a start that is no length, the
// check stays. Under `i <u j` and `j <u 11`, `i` is at most 9 (`ubound`).
@test
fn a_counter_down_from_a_nonzero_start_stays_below_it() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @test fn global
sym @rotated fn global
sym @count fn global
sym @zero fn global
sym @wraps fn global
sym @strict fn global
sym @loose fn global
fn @test
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  jmp b1(v0, v1)
b1(v3: i64, v4: i64):
  v5 = icmp.ugt v3, v1
  br v5, b2, b5
b2:
  v6 = sub.i64 v3, v2
  v7 = icmp.ult v6, v0
  br v7, b3, b4
b3:
  v8 = add.i64 v4, v6
  jmp b1(v6, v8)
b4: cold
  panic "index out of bounds"
b5:
  ret v4
fn @rotated
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = icmp.ne v0, v1
  br v3, b1(v0, v1), b4(v1)
b1(v4: i64, v5: i64):
  v6 = sub.i64 v4, v2
  v7 = icmp.ult v6, v0
  br v7, b2, b3
b2:
  v8 = add.i64 v5, v6
  v9 = icmp.ne v6, v1
  br v9, b1(v6, v8), b4(v8)
b3: cold
  panic "index out of bounds"
b4(v10: i64):
  ret v10
fn @count
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jmp b1(v1, v2)
b1(v4: i64, v5: i64):
  v6 = icmp.ugt v4, v2
  br v6, b2, b5
b2:
  v7 = sub.i64 v4, v3
  v8 = icmp.ult v7, v0
  br v8, b3, b4
b3:
  v9 = add.i64 v5, v7
  jmp b1(v7, v9)
b4: cold
  panic "index out of bounds"
b5:
  ret v5
fn @zero
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jmp b1(v1, v2)
b1(v4: i64, v5: i64):
  v6 = sub.i64 v4, v3
  v7 = icmp.ult v6, v0
  br v7, b2, b3
b2:
  v8 = add.i64 v5, v6
  v9 = icmp.ne v6, v2
  br v9, b1(v6, v8), b4(v8)
b3: cold
  panic "index out of bounds"
b4(v10: i64):
  ret v10
fn @wraps
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = icmp.eq v0, v2
  br v4, b6, b1
b1:
  v5 = sub.i64 v0, v3
  jmp b2(v5, v2)
b2(v6: i64, v7: i64):
  v8 = icmp.ult v6, v0
  br v8, b3, b4
b3:
  v9 = add.i64 v7, v6
  v10 = sub.i64 v6, v3
  v11 = icmp.ult v9, v1
  br v11, b2(v10, v9), b5(v9)
b4: cold
  panic "index out of bounds"
b5(v12: i64):
  ret v12
b6:
  ret v2
fn @strict
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 11
  v3 = iconst.i64 10
  v4 = icmp.ult v1, v2
  v5 = icmp.ult v0, v1
  v6 = and.i8 v4, v5
  br v6, b1, b3
b1:
  v7 = icmp.ult v0, v3
  br v7, b2, b4
b2:
  ret v0
b3:
  ret v3
b4: cold
  panic "index out of bounds"
fn @loose
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 12
  v3 = iconst.i64 10
  v4 = icmp.ult v1, v2
  v5 = icmp.ult v0, v1
  v6 = and.i8 v4, v5
  br v6, b1, b3
b1:
  v7 = icmp.ult v0, v3
  br v7, b2, b4
b2:
  ret v0
b3:
  ret v3
b4: cold
  panic "index out of bounds"
)",
    );
    for f in ["test", "rotated", "strict"] {
        let t = text_of(&a, f);
        assert(!t.contains("panic"), t.as_str());
    }
    for f in ["count", "zero", "wraps", "loose"] {
        let t = text_of(&a, f);
        assert(t.contains("panic"), t.as_str());
    }
    let five: []u64 = [5];
    same_result(&b, &a, "test", five, 10);
    same_result(&b, &a, "rotated", five, 10);
    let none: []u64 = [0];
    same_result(&b, &a, "test", none, 0);
    same_result(&b, &a, "rotated", none, 0);
    let within: []u64 = [5, 4];
    same_result(&b, &a, "count", within, 6);
    let past: []u64 = [5, 6];
    same_panic(&b, &a, "count", past);
    same_result(&b, &a, "zero", within, 6);
    let start: []u64 = [5, 0];
    same_panic(&b, &a, "zero", start);
    let three: []u64 = [3, 2];
    same_result(&b, &a, "wraps", three, 2);
    let below: []u64 = [3, 100];
    same_panic(&b, &a, "wraps", below);
    let top: []u64 = [9, 10];
    same_result(&b, &a, "strict", top, 9);
    let over: []u64 = [10, 11];
    same_panic(&b, &a, "loose", over);
    same_result(&b, &a, "loose", top, 9);
}

// A row's element `y * w + x` of rows `y <u h` and columns `x <u w` is below a `len` of at least `w * h`
// where that product wraps nowhere: of two 32-bit counts (`ubound`), or a checked product whose flag the
// entry tests (`product_le`). A product that may wrap keeps the check.
@test
fn a_row_element_stays_below_a_product_that_does_not_wrap() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @narrow fn global
sym @checked fn global
sym @wraps fn global
fn @narrow
  sig (i64, i32, i32) -> i64
b0(v0: i64, v1: i32, v2: i32):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = zext.i64 v1
  v6 = zext.i64 v2
  v7 = mul.i64 v5, v6
  v8 = icmp.ugt v7, v0
  br v8, b9, b1
b1:
  jmp b2(v3, v3)
b2(v9: i64, v10: i64):
  v11 = icmp.ult v9, v6
  br v11, b3, b8
b3:
  v12 = mul.i64 v9, v5
  jmp b4(v3, v10)
b4(v13: i64, v14: i64):
  v15 = icmp.ult v13, v5
  br v15, b5, b7
b5:
  v16 = add.i64 v12, v13
  v17 = icmp.ult v16, v0
  br v17, b6, b10
b6:
  v18 = add.i64 v14, v16
  v19 = add.i64 v13, v4
  jmp b4(v19, v18)
b7:
  v20 = add.i64 v9, v4
  jmp b2(v20, v14)
b8:
  ret v10
b9:
  ret v3
b10: cold
  panic "index out of bounds"
fn @checked
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5, v6 = mulo.u.i64 v1, v2
  v7 = icmp.ugt v5, v0
  v8 = or.i8 v6, v7
  br v8, b9, b1
b1:
  jmp b2(v3, v3)
b2(v9: i64, v10: i64):
  v11 = icmp.ult v9, v2
  br v11, b3, b8
b3:
  v12 = mul.i64 v1, v9
  jmp b4(v3, v10)
b4(v13: i64, v14: i64):
  v15 = icmp.ult v13, v1
  br v15, b5, b7
b5:
  v16 = add.i64 v13, v12
  v17 = icmp.ult v16, v0
  br v17, b6, b10
b6:
  v18 = add.i64 v14, v16
  v19 = add.i64 v13, v4
  jmp b4(v19, v18)
b7:
  v20 = add.i64 v9, v4
  jmp b2(v20, v14)
b8:
  ret v10
b9:
  ret v3
b10: cold
  panic "index out of bounds"
fn @wraps
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = mul.i64 v1, v2
  v6 = icmp.ugt v5, v0
  br v6, b9, b1
b1:
  jmp b2(v3, v3)
b2(v7: i64, v8: i64):
  v9 = icmp.ult v7, v2
  br v9, b3, b8
b3:
  v10 = mul.i64 v7, v1
  jmp b4(v3, v8)
b4(v11: i64, v12: i64):
  v13 = icmp.ult v11, v1
  br v13, b5, b7
b5:
  v14 = add.i64 v10, v11
  v15 = icmp.ult v14, v0
  br v15, b6, b10
b6:
  v16 = add.i64 v12, v14
  v17 = add.i64 v11, v4
  jmp b4(v17, v16)
b7:
  v18 = add.i64 v7, v4
  jmp b2(v18, v12)
b8:
  ret v8
b9:
  ret v3
b10: cold
  panic "index out of bounds"
)",
    );
    for f in ["narrow", "checked"] {
        let t = text_of(&a, f);
        assert(!t.contains("panic"), t.as_str());
    }
    let w = text_of(&a, "wraps");
    assert(w.contains("panic"), w.as_str());
    // (len, w, h): sum of the indexes 0 to w * h - 1.
    let fits: []u64 = [12, 4, 3];
    same_result(&b, &a, "narrow", fits, 66);
    same_result(&b, &a, "checked", fits, 66);
    same_result(&b, &a, "wraps", fits, 66);
    let over: []u64 = [11, 4, 3];
    same_result(&b, &a, "narrow", over, 0);
    same_result(&b, &a, "checked", over, 0);
    let wide: []u64 = [5, 0x8000000000000000, 2];
    same_result(&b, &a, "checked", wide, 0);
    same_panic(&b, &a, "wraps", wide);
}

// A counter from 1 by 1 under `i <u n` stays at least 1 (`param_bounds`), so `i - 1` is below `i`, below `n`
// (`at_most_of`); from a value `c`, `i - c` does not wrap. From 0 the first `i - 1` wraps: its check stays.
// Both comparisons of an `or` that fails fail (`cond_parts`).
@test
fn a_counter_less_its_start_stays_below_the_bound() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @prev fn global
sym @from fn global
sym @zero fn global
sym @orv fn global
fn @prev
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = iconst.i64 0
  jmp b1(v1, v2)
b1(v3: i64, v4: i64):
  v5 = icmp.ult v3, v0
  br v5, b2, b4
b2:
  v6 = sub.i64 v3, v1
  v7 = icmp.ult v6, v0
  br v7, b3, b5
b3:
  v8 = add.i64 v4, v6
  v9 = add.i64 v3, v1
  jmp b1(v9, v8)
b4:
  ret v4
b5: cold
  panic "index out of bounds"
fn @from
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = iconst.i64 0
  jmp b1(v1, v3)
b1(v4: i64, v5: i64):
  v6 = icmp.ult v4, v0
  br v6, b2, b4
b2:
  v7 = sub.i64 v4, v1
  v8 = icmp.ult v7, v0
  br v8, b3, b5
b3:
  v9 = add.i64 v5, v7
  v10 = add.i64 v4, v2
  jmp b1(v10, v9)
b4:
  ret v5
b5: cold
  panic "index out of bounds"
fn @zero
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = iconst.i64 0
  jmp b1(v2, v2)
b1(v3: i64, v4: i64):
  v5 = icmp.ult v3, v0
  br v5, b2, b4
b2:
  v6 = sub.i64 v3, v1
  v7 = icmp.ult v6, v0
  br v7, b3, b5
b3:
  v8 = add.i64 v4, v3
  v9 = add.i64 v3, v1
  jmp b1(v9, v8)
b4:
  ret v4
b5: cold
  panic "index out of bounds"
fn @orv
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = icmp.ne v1, v0
  v6 = icmp.ugt v0, v2
  v7 = or.i8 v5, v6
  br v7, b6, b1(v3, v3)
b1(v8: i64, v9: i64):
  v10 = icmp.ult v8, v0
  br v10, b2, b5
b2:
  v11 = icmp.ult v8, v1
  br v11, b3, b7
b3:
  v12 = icmp.ult v8, v2
  br v12, b4, b7
b4:
  v13 = add.i64 v9, v8
  v14 = add.i64 v8, v4
  jmp b1(v14, v13)
b5:
  ret v9
b6:
  ret v3
b7: cold
  panic "index out of bounds"
)",
    );
    for name in ["prev", "from", "orv"] {
        let t = text_of(&a, name);
        assert(!t.contains("panic"), t.as_str());
    }
    let z = text_of(&a, "zero");
    assert(z.contains("panic"), z.as_str());
    let five: []u64 = [5];
    same_result(&b, &a, "prev", five, 6);
    let fr: []u64 = [6, 2];
    same_result(&b, &a, "from", fr, 6);
    same_panic(&b, &a, "zero", five);
    let fits: []u64 = [4, 4, 9];
    same_result(&b, &a, "orv", fits, 6);
    let unequal: []u64 = [5, 4, 9];
    same_result(&b, &a, "orv", unequal, 0);
    let over: []u64 = [5, 5, 4];
    same_result(&b, &a, "orv", over, 0);
}

// Windows and chunks: a test `i + 3 <=u n` of a counter from 0 by 1, `n` at most `max - 1`, is `i <u n - 2`
// (`offset_test`), and its checked sum wraps nowhere (its flag 0); the window's length `(i + 3) - i` is 3
// (`cancel`, also from a start that is no constant, whose checked sum stays). A chunk `(k << 2) + 4` stays
// at most `n` where `k <u n >> 2` holds; `+ 5` does not. A checked sum of bounded operands is a plain one
// (`checked_range`). A sum
// `i + 1` stays below `n` where `i <u n - 1` and `n >=u 1` hold.
@test
fn window_and_chunk_ends_stay_within_the_length() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @win fn global
sym @ck fn global
sym @from fn global
fn @ck
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 255
  v2 = iconst.i64 1000
  v3 = and.i64 v0, v1
  v4, v5 = addo.u.i64 v3, v2
  br v5, b1, b2
b1:
  panic "attempt to add with overflow"
b2:
  ret v4
sym @chunk fn global
sym @over fn global
sym @next fn global
fn @from
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 3
  v4 = iconst.i64 1
  jmp b1(v1, v2)
b1(v5: i64, v6: i64):
  v7, v8 = addo.u.i64 v5, v3
  v9 = icmp.ule v7, v0
  br v9, b2, b4
b2:
  br v8, b5, b3
b3:
  v10 = sub.i64 v7, v5
  v11 = icmp.ule v10, v4
  br v11, b5, b6
b4:
  ret v6
b5: cold
  panic "index out of bounds"
b6:
  v12 = add.i64 v6, v5
  v13 = add.i64 v5, v4
  jmp b1(v13, v12)
fn @win
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 3
  v3 = iconst.i64 1
  v4 = iconst.i64 1000
  v5 = icmp.ugt v0, v4
  br v5, b5, b1
b1:
  jmp b2(v1, v1)
b2(v6: i64, v7: i64):
  v8, v9 = addo.u.i64 v6, v2
  v10 = icmp.ule v8, v0
  br v10, b3, b6
b3:
  br v9, b7, b4
b4:
  v11 = sub.i64 v8, v6
  v12 = icmp.ule v11, v3
  br v12, b7, b8
b5:
  ret v1
b6:
  ret v7
b7: cold
  panic "index out of bounds"
b8:
  v13 = add.i64 v7, v6
  v14 = add.i64 v6, v3
  jmp b2(v14, v13)
fn @chunk
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 2
  v3 = iconst.i64 4
  v4 = iconst.i64 1
  v5 = lshr.i64 v0, v2
  jmp b1(v1, v1)
b1(v6: i64, v7: i64):
  v8 = icmp.ult v6, v5
  br v8, b2, b4
b2:
  v9 = shl.i64 v6, v2
  v10 = add.i64 v9, v3
  v11 = icmp.ugt v10, v0
  br v11, b5, b3
b3:
  v12 = add.i64 v7, v10
  v13 = add.i64 v6, v4
  jmp b1(v13, v12)
b4:
  ret v7
b5: cold
  panic "index out of bounds"
fn @over
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 2
  v3 = iconst.i64 5
  v4 = iconst.i64 1
  v5 = lshr.i64 v0, v2
  jmp b1(v1, v1)
b1(v6: i64, v7: i64):
  v8 = icmp.ult v6, v5
  br v8, b2, b4
b2:
  v9 = shl.i64 v6, v2
  v10 = add.i64 v9, v3
  v11 = icmp.ugt v10, v0
  br v11, b5, b3
b3:
  v12 = add.i64 v7, v10
  v13 = add.i64 v6, v4
  jmp b1(v13, v12)
b4:
  ret v7
b5: cold
  panic "index out of bounds"
fn @next
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = icmp.eq v0, v1
  br v3, b5, b1
b1:
  v4 = sub.i64 v0, v2
  jmp b2(v1, v1)
b2(v5: i64, v6: i64):
  v7 = icmp.ult v5, v4
  br v7, b3, b6
b3:
  v8 = add.i64 v5, v2
  v9 = icmp.ult v8, v0
  br v9, b4, b7
b4:
  v10 = add.i64 v6, v8
  jmp b2(v8, v10)
b5:
  ret v1
b6:
  ret v6
b7: cold
  panic "index out of bounds"
)",
    );
    for name in ["win", "chunk", "next", "ck"] {
        let t = text_of(&a, name);
        assert(!t.contains("panic") && !t.contains("addo"), t.as_str());
    }
    let o = text_of(&a, "over");
    assert(o.contains("panic"), o.as_str());
    let f = text_of(&a, "from");
    assert(f.contains("addo") && !f.contains("sub.i64"), f.as_str());
    let big: []u64 = [0xFFFFFFFFFFFFFFFF];
    same_result(&b, &a, "ck", big, 1255);
    let fr: []u64 = [10, 4];
    same_result(&b, &a, "from", fr, 4 + 5 + 6 + 7);
    for n in [0u64, 1, 2, 3, 4, 9, 17] {
        let x: [u64; 1] = [n];
        let w = if n < 3 {
            0u64
        } else {
            (n - 3) * (n - 2) / 2
        };
        same_result(&b, &a, "win", x[0..1], w);
        let mut c: u64 = 0;
        for k in 0..n / 4 {
            c += 4 * k + 4;
        }
        same_result(&b, &a, "chunk", x[0..1], c);
        let nx = if n == 0 {
            0u64
        } else {
            n * (n - 1) / 2
        };
        same_result(&b, &a, "next", x[0..1], nx);
    }
    let eight: []u64 = [8];
    same_panic(&b, &a, "over", eight);
}

// Jump threading: a `&&` of comparisons stays a diamond, which becomes an `and` and a select (threading its
// sides apart would leave branches); an `Option` tag a side fixes skips its test (a small join of pure
// instructions its switch alone reads), while the side whose target reads the join's values keeps it.
@test
fn an_edge_that_decides_a_join_passes_it() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @both fn global
sym @tag fn global
fn @both
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.ne v0, v2
  br v3, b1, b2(v3)
b1:
  v4 = icmp.ne v1, v2
  jmp b2(v4)
b2(v5: i8):
  br v5, b3, b4
b3:
  ret v0
b4:
  ret v1
fn @tag
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 10
  v2 = iconst.i8 0
  v3 = iconst.i8 1
  v4 = icmp.ult v0, v1
  br v4, b1, b2
b1:
  v5 = add.i64 v0, v1
  jmp b3(v3, v5)
b2:
  jmp b3(v2, v0)
b3(v6: i8, v7: i64):
  v8 = zext.i32 v6
  switch v8 [0 -> b4] else b5
b4:
  ret v1
b5:
  ret v7
)",
    );
    let t = text_of(&a, "both");
    assert(!t.contains(": i8)") && count_of(&t, "br ") == 0 && t.contains("and.i8"), t.as_str());
    let x: []u64 = [1, 2];
    same_result(&b, &a, "both", x, 1);
    let y: []u64 = [0, 2];
    same_result(&b, &a, "both", y, 2);
    let z: []u64 = [3, 0];
    same_result(&b, &a, "both", z, 0);
    let g = text_of(&a, "tag");
    assert(!g.contains("switch"), g.as_str());
    let some: []u64 = [3];
    same_result(&b, &a, "tag", some, 13);
    let none: []u64 = [12];
    same_result(&b, &a, "tag", none, 10);
}

// If-conversion takes sides of up to SPEC_MAX instructions that cannot fault (a load inside a reference
// parameter's bytes), and a join's parameter every edge passes one value for is that value; a load a
// diamond between two of them leaves unwritten is the first one's value, and a store of the value its
// place holds goes.
@test
fn speculated_sides_and_unwritten_memory_fold() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @len fn global noinline
sym @twice fn global noinline
sym @self_copy fn global noinline
sym @drive fn global
fn @len
  sig (ptr) -> i64
  ref p0 24 noalias
b0(v0: ptr):
  v1 = iconst.i8 -128
  v2 = iconst.i8 0
  v3 = load.i8 v0+23 align 0
  v4 = and.i8 v3, v1
  v5 = icmp.ne v4, v2
  br v5, b1, b2
b1:
  v6 = load.i64 v0+8 align 3
  jmp b3(v6, v0)
b2:
  v7 = zext.i64 v3
  jmp b3(v7, v0)
b3(v8: i64, v9: ptr):
  v10 = load.i8 v9+23 align 0
  v11 = zext.i64 v10
  v12 = add.i64 v8, v11
  ret v12
fn @twice
  sig (ptr, i64, i64) -> i64
  ref p0 8
b0(v0: ptr, v1: i64, v2: i64):
  v3 = load.i64 v0 align 3
  v4 = iconst.i64 0
  v5 = icmp.ne v2, v4
  br v5, b1, b2
b1:
  v6 = udiv.i64 v1, v2
  jmp b3(v6)
b2:
  jmp b3(v1)
b3(v7: i64):
  v8 = load.i64 v0 align 3
  v9 = add.i64 v7, v8
  v10 = add.i64 v9, v3
  ret v10
fn @self_copy
  sig (ptr) -> i64
  ref p0 16
b0(v0: ptr):
  v1 = load.i64 v0 align 3
  v2 = load.i64 v0+8 align 3
  store v1, v0 align 3
  store v2, v0+8 align 3
  v3 = add.i64 v1, v2
  ret v3
fn @drive
  sig (i64, i64, i64) -> i64
  slot s0 size 24 align 3
b0(v0: i64, v1: i64, v2: i64):
  v3 = slotaddr s0
  v4 = iconst.i64 7
  store v4, v3 align 3
  store v4, v3+8 align 3
  v5 = trunc.i8 v0
  store v5, v3+23 align 0
  v6 = call.i64 @len(v3) : (ptr) -> i64
  v7 = call.i64 @twice(v3, v1, v2) : (ptr, i64, i64) -> i64
  v8 = call.i64 @self_copy(v3) : (ptr) -> i64
  v9 = load.i64 v3 align 3
  v10 = add.i64 v6, v7
  v11 = add.i64 v10, v8
  v12 = add.i64 v11, v9
  ret v12
)",
    );
    let l = text_of(&a, "len");
    assert(!l.contains("br ") && l.contains("select.i64") && count_of(&l, "load.i8") == 1, l.as_str());
    let w = text_of(&a, "twice");
    assert(w.contains("udiv") && count_of(&w, "load.i64") == 1, w.as_str());
    assert(!text_of(&a, "self_copy").contains("store"), text_of(&a, "self_copy").as_str());
    // An inline length 5 (5 + 5), 10 / 2 (5 + 7 + 7), 7 + 7, and the slot's first word 7.
    let inline: []u64 = [5, 10, 2];
    same_result(&b, &a, "drive", inline, 10 + 19 + 14 + 7);
    // A heap length 7 with the tag byte 0x80 (7 + 128), and no division by 0 (10 + 7 + 7).
    let heap: []u64 = [0x80, 10, 0];
    same_result(&b, &a, "drive", heap, 135 + 24 + 14 + 7);
}

// Arithmetic rewrites: a product, quotient or remainder by a power of two is a shift or a mask; a quotient
// or remainder by another constant is a high product (`mulhu`, with the fix-up of a multiplier wider
// than the type for 7; of 32 bits, the 64-bit product shifted once); a flag picked as 1 or 0 is the flag, as 0 or 1 or negated the opposite
// comparison; an ordering a `cmp` gives, compared with 0, is the comparison; a pointer turned into an
// integer and back is the pointer.
@test
fn constants_turn_arithmetic_into_cheaper_forms() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @p2 fn global
sym @digits fn global
sym @flags fn global
sym @lt fn global
sym @round fn global
fn @p2
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 8
  v2 = mul.i64 v0, v1
  v3 = udiv.i64 v0, v1
  v4 = urem.i64 v0, v1
  v5 = add.i64 v2, v3
  v6 = add.i64 v5, v4
  ret v6
fn @digits
  sig (i64, i32, i8) -> i64
b0(v0: i64, v1: i32, v2: i8):
  v3 = iconst.i64 10
  v4 = iconst.i32 1000
  v5 = iconst.i8 7
  v6 = iconst.i64 7
  v7 = udiv.i64 v0, v3
  v8 = urem.i32 v1, v4
  v9 = urem.i8 v2, v5
  v10 = udiv.i64 v0, v6
  v11 = zext.i64 v8
  v12 = zext.i64 v9
  v13 = add.i64 v7, v11
  v14 = add.i64 v13, v12
  v15 = add.i64 v14, v10
  ret v15
fn @flags
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i8 1
  v3 = iconst.i8 0
  v4 = icmp.ult v0, v1
  v5 = select.i8 v4, v2, v3
  v6 = select.i8 v4, v3, v2
  v7 = xor.i8 v4, v2
  v8 = zext.i64 v5
  v9 = zext.i64 v6
  v10 = zext.i64 v7
  v11 = add.i64 v8, v9
  v12 = add.i64 v11, v10
  ret v12
fn @lt
  sig (i64, i64) -> i8
b0(v0: i64, v1: i64):
  v2 = iconst.i32 -1
  v3 = iconst.i32 1
  v4 = iconst.i32 0
  v5 = icmp.ult v0, v1
  v6 = icmp.ugt v0, v1
  v7 = select.i32 v6, v3, v4
  v8 = select.i32 v5, v2, v7
  v9 = icmp.slt v8, v4
  ret v9
fn @round
  sig (ptr) -> ptr
b0(v0: ptr):
  v1 = ptrtoint.i64 v0
  v2 = inttoptr.ptr v1
  ret v2
)",
    );
    let p = text_of(&a, "p2");
    assert(!p.contains("mul.") && !p.contains("udiv") && !p.contains("urem"), p.as_str());
    let x: []u64 = [100];
    same_result(&b, &a, "p2", x, 816);
    let d = text_of(&a, "digits");
    assert(
        !d.contains("udiv") && !d.contains("urem") && count_of(&d, "mulhu") == 3 && d.contains("iconst.i64 38"),
        d.as_str(),
    );
    let small: []u64 = [12345, 123456, 200];
    same_result(&b, &a, "digits", small, 1234 + 456 + 4 + 1763);
    let top: []u64 = [0xFFFFFFFFFFFFFFFF, 0xFFFFFFFF, 0xFF];
    same_result(&b, &a, "digits", top, 1844674407370955161 + 295 + 3 + 2635249153387078802);
    let f = text_of(&a, "flags");
    assert(!f.contains("select") && !f.contains("xor"), f.as_str());
    let below: []u64 = [1, 2];
    same_result(&b, &a, "flags", below, 1);
    let above: []u64 = [2, 1];
    same_result(&b, &a, "flags", above, 2);
    let o = text_of(&a, "lt");
    assert(!o.contains("select"), o.as_str());
    same_result(&b, &a, "lt", below, 1);
    same_result(&b, &a, "lt", above, 0);
    let equal: []u64 = [2, 2];
    same_result(&b, &a, "lt", equal, 0);
    assert(!text_of(&a, "round").contains("inttoptr"), text_of(&a, "round").as_str());
}

// A quotient or remainder by a constant is a high product (`mulhu`; signed, `mulhs` by the multiplier of
// the divisor's magnitude, plus the dividend where that multiplier is negative) or, signed by a power of
// two, shifts. The magic-number formulas are universally proved in `src/lir/opt.spc` (`magic_holds`,
// `magic_add_holds`, `smagic_holds`), so this samples representative divisors of each lowering path
// across 8, 16, 32 and 64 bits and checks edge dividends. By 0, and signed by -1, it stays a division.
@test
fn quotients_by_constants_give_the_division() {
    let ops: [str; 4] = ["sdiv", "srem", "udiv", "urem"];
    let mut src = String::from_str("lir ptr 8\n");
    let mut body = String::new();
    // Per function: the operation << 8 | the width, and the divisor sign-extended.
    let mut kind = Vector::<u32>::new();
    let mut divs = Vector::<i64>::new();
    for wi in 0..4u32 {
        let w = 8u32 << wi;
        let mut ds = Vector::<i64>::new();
        let base: [i64; 14] = [-1, 1, 2, -2, 3, -3, 4, -4, 6, 7, -7, 10, 100, -100];
        for q in 0..14usize {
            ds.push(unsafe base[q]);
        }
        if w > 8 {
            ds.push(1i64 << (w / 2) as i64);
            ds.push((1i64 << (w - 2) as i64) - 1);
            ds.push((1i64 << (w - 2) as i64) + 1);
            ds.push(641);
            ds.push(-641);
        }
        ds.push(wmin(w));
        ds.push(wmin(w) + 1);
        ds.push(wmax(w));
        ds.push(wmax(w) - 1);
        for op in 0..4u32 {
            for q in 0..ds.len() {
                let d = ds[q];
                if d == 0 || op < 2 && d == -1 {
                    continue;
                }
                let n = kind.len();
                src.push_str(format("sym @d{} fn global\n", n).as_str());
                body.push_str(
                    format(
                        "fn @d{}\n  sig (i{}) -> i{}\nb0(v0: i{}):\n  v1 = iconst.i{} {}\n  v2 = {}.i{} v0, v1\n  ret v2\n",
                        n,
                        w,
                        w,
                        w,
                        w,
                        d,
                        unsafe ops[op as usize],
                        w,
                    ).as_str(),
                );
                kind.push(op << 8 | w);
                divs.push(d);
            }
        }
    }
    // The two that stay divisions.
    src.push_str("sym @zero fn global\nsym @minus fn global\n");
    body.push_str("fn @zero\n  sig (i32) -> i32\nb0(v0: i32):\n  v1 = iconst.i32 0\n  v2 = udiv.i32 v0, v1\n  ret v2\n");
    body.push_str(
        "fn @minus\n  sig (i64) -> i64\nb0(v0: i64):\n  v1 = iconst.i64 -1\n  v2 = sdiv.i64 v0, v1\n  ret v2\n",
    );
    src.push_str(&body);
    let a = optimized_only(&src);
    assert(text_of(&a, "zero").contains("udiv") && text_of(&a, "minus").contains("sdiv"), "0 and -1 stay");
    // Those two alone divide.
    let mut all = String::new();
    lprint::print_package(&a, &mut all);
    let n = count_of(&all, "div.") + count_of(&all, "rem.");
    assert(n == 2, all.as_str());
    let mut e = leval::Eval::new(&a);
    let mut xs = Vector::<i64>::new();
    let mut args: [u64; 1] = [0];
    for f in 0..kind.len() {
        let w = kind[f] & 0xFF;
        let op = kind[f] >> 8;
        let d = divs[f];
        let name = format("d{}", f);
        xs.truncate(0);
        let lo = wmin(w);
        let hi = wmax(w);
        let edges: [i64; 9] = [0, 1, 2, 3, -1, -2, lo, lo + 1, hi];
        for q in 0..9usize {
            xs.push(unsafe edges[q]);
        }
        let ad = if d < 0 && d != lo {
            -d
        } else {
            d
        };
        if ad > 0 {
            let m = hi - hi % ad;
            let near: [i64; 5] = [m - 1, m, -m - 1, -m, -m + 1];
            for q in 0..5usize {
                xs.push(unsafe near[q]);
            }
            if m < hi {
                xs.push(m + 1);
            }
        }
        let mask = if w == 64 {
            ~0u64
        } else {
            (1u64 << w as u64) - 1
        };
        for q in 0..xs.len() {
            let x = xs[q];
            // The evaluator's values are their bits under the width.
            args[0] = x as u64 & mask;
            let o = e.run(a.find_symbol(&name), args);
            assert(o.kind == leval::EV_OK, o.msg.as_str());
            let want = divided(op, x, d, mask);
            if ((o.value ^ want) & mask) != 0 {
                eprint(
                    "{} {} by {} at {} bits: {} for {}\n",
                    unsafe ops[op as usize],
                    x,
                    d,
                    w,
                    o.value & mask,
                    want & mask,
                );
                assert(false, text_of(&a, &name).as_str());
            }
        }
    }
}

// Without a one-instruction high product (`Package.mul_high` off: wasm32, whose engines divide by a
// constant themselves) a scalar quotient or remainder by a constant stays a division, a signed one by a
// power of two too.
@test
fn quotients_by_constants_stay_without_a_high_product() {
    let src = M"(lir ptr 8
sym @q fn global
fn @q
  sig (i32, i64) -> i64
b0(v0: i32, v1: i64):
  v2 = iconst.i32 4
  v3 = sdiv.i32 v0, v2
  v4 = iconst.i64 7
  v5 = urem.i64 v1, v4
  v6 = sext.i64 v3
  v7 = add.i64 v5, v6
  ret v7
)";
    let mut err = String::new();
    let mut p = lparse::parse(src, &mut err).unwrap();
    p.mul_high = false;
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
    lrun::optimize(&mut p, &none, lopt::Config { inline: il::SPEED, loops: bu });
    let tq = text_of(&p, "q");
    assert(tq.contains("sdiv.i32") && tq.contains("urem.i64") && !tq.contains("mulh"), tq.as_str());
    let b = lparse::parse(src, &mut err).unwrap();
    let xs: [i64; 4] = [-9, 13, 1000003, -2147483648];
    for k in 0..4usize {
        let x = unsafe xs[k];
        let args: [u64; 2] = [x as u64 & 0xFFFFFFFF, x as u64];
        let want = (x as u64 % 7).wrapping_add(((x as i32 / 4) as i64) as u64);
        same_result(&b, &p, "q", args, want);
    }
}

// Operation `op` of `quotients_by_constants_give_the_division` (`sdiv`, `srem`, `udiv`, `urem`) of `x` by
// `d`, both sign-extended; unsigned, their bits under `mask`.
const fn divided(op: u32, x: i64, d: i64, mask: u64) u64 {
    if op == 0 {
        return (x / d) as u64;
    }
    if op == 1 {
        return (x % d) as u64;
    }
    let ux = x as u64 & mask;
    let ud = d as u64 & mask;
    return if op == 2 {
        ux / ud
    } else {
        ux % ud
    };
}

// The least value of `w` signed bits.
const fn wmin(w: u32) i64 {
    return i64::MIN >> (64 - w) as i64;
}

// The greatest value of `w` signed bits.
const fn wmax(w: u32) i64 {
    return i64::MAX >> (64 - w) as i64;
}

// A branch whose sides join a block other edges enter too becomes a select on its own edge; a loop
// header's constant leaves the loop.
@test
fn a_diamond_joins_a_shared_block_and_a_header_constant_leaves() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @three fn global
sym @cnt fn global
fn @three
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 100
  v4 = icmp.eq v1, v2
  br v4, b4(v3), b1
b1:
  v5 = icmp.ult v0, v1
  br v5, b2, b3
b2:
  jmp b4(v0)
b3:
  jmp b4(v1)
b4(v6: i64):
  ret v6
fn @cnt
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  jmp b1(v1, v1)
b1(v2: i64, v3: i64):
  v4 = iconst.i64 3
  v5 = icmp.ult v2, v0
  br v5, b2, b3
b2:
  v6 = add.i64 v3, v4
  v7 = iconst.i64 1
  v8 = add.i64 v2, v7
  jmp b1(v8, v6)
b3:
  ret v3
)",
    );
    let t = text_of(&a, "three");
    assert(t.contains("select.i64"), t.as_str());
    let zero: []u64 = [5, 0];
    same_result(&b, &a, "three", zero, 100);
    let lesser: []u64 = [2, 7];
    same_result(&b, &a, "three", lesser, 2);
    let greater: []u64 = [9, 7];
    same_result(&b, &a, "three", greater, 7);
    let c = text_of(&a, "cnt");
    let k = c.as_str().find("iconst.i64 3");
    assert(k >= 0 && k < c.as_str().find("b1("), c.as_str());
    let four: []u64 = [4];
    same_result(&b, &a, "cnt", four, 12);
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

// An unsigned comparison of a value with one its form keeps at most it is decided: a slice's half
// (`len >> 1`, `len / 2`), its length rounded down (`len & -16`), a remainder, and a minimum with it are
// at most the length, so the range check `hi >u len` of `s[..hi]` folds. A strict order (`x >> 1 <u x`,
// false at 0) and a sum (`x + 1`, which wraps) stay.
@test
fn a_value_at_most_another_by_its_form_decides_their_order() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @forms fn global
sym @kept fn global
fn @forms
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = iconst.i64 2
  v4 = iconst.i64 -16
  v5 = lshr.i64 v0, v2
  v6 = icmp.ugt v5, v0
  v7 = udiv.i64 v0, v3
  v8 = icmp.ult v0, v7
  v9 = and.i64 v0, v4
  v10 = icmp.ule v9, v0
  v11 = urem.i64 v1, v3
  v12 = and.i64 v11, v0
  v13 = lshr.i64 v12, v2
  v14 = icmp.uge v0, v13
  v15 = icmp.ult v0, v1
  v16 = select.i64 v15, v0, v1
  v17 = icmp.ugt v16, v1
  v18 = zext.i64 v6
  v19 = zext.i64 v8
  v20 = zext.i64 v10
  v21 = zext.i64 v14
  v22 = zext.i64 v17
  v23 = add.i64 v18, v19
  v24 = shl.i64 v20, v2
  v25 = shl.i64 v21, v3
  v26 = add.i64 v23, v24
  v27 = add.i64 v26, v25
  v28 = add.i64 v27, v22
  ret v28
fn @kept
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = lshr.i64 v0, v1
  v3 = icmp.ult v2, v0
  v4 = add.i64 v0, v1
  v5 = icmp.ule v4, v0
  v6 = zext.i64 v3
  v7 = zext.i64 v5
  v8 = shl.i64 v7, v1
  v9 = add.i64 v6, v8
  ret v9
)",
    );
    let f = text_of(&a, "forms");
    assert(!f.contains("icmp"), f.as_str());
    let k = text_of(&a, "kept");
    assert(count_of(&k, "icmp") == 2, k.as_str());
    let xs: []u64 = [0, 1, 7, 0xFFFFFFFFFFFFFFFF];
    for q in 0..xs.len() {
        let x: []u64 = [xs[q], 5];
        same_result(&b, &a, "forms", x, 2 + 4);
    }
    let z: []u64 = [7];
    same_result(&b, &a, "kept", z, 1);
    let m: []u64 = [0xFFFFFFFFFFFFFFFF];
    same_result(&b, &a, "kept", m, 1 + 2);
}

// Where `i <u n` and `j <u n` hold, `abs_diff` (a select of the two differences its condition keeps
// from wrapping), `midpoint` (`(i & j) + ((i ^ j) >> 1)`) and `saturating_sub(1)` of them are below `n`:
// their tests fold (`max_parts`). The differences the wrong way round wrap, and their test stays.
@test
fn a_difference_or_midpoint_of_indices_below_a_length_is_below_it() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @parts fn global
sym @wrong fn global
sym @merged fn global
fn @parts
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 99
  v6 = icmp.ult v0, v2
  br v6, b1, b6
b1:
  v7 = icmp.ult v1, v2
  br v7, b2, b6
b2:
  v8 = icmp.ult v0, v1
  v9 = sub.i64 v1, v0
  v10 = sub.i64 v0, v1
  v11 = select.i64 v8, v9, v10
  v12 = icmp.uge v11, v2
  br v12, b7, b3
b3:
  v13 = and.i64 v0, v1
  v14 = xor.i64 v0, v1
  v15 = lshr.i64 v14, v4
  v16 = add.i64 v13, v15
  v17 = icmp.uge v16, v2
  br v17, b7, b4
b4:
  v18 = icmp.ult v0, v4
  v19 = sub.i64 v0, v4
  v20 = select.i64 v18, v3, v19
  v21 = icmp.uge v20, v2
  br v21, b7, b5
b5:
  v22 = add.i64 v11, v16
  v23 = add.i64 v22, v20
  ret v23
b6:
  ret v3
b7: cold
  ret v5
fn @wrong
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 99
  v5 = icmp.ult v0, v2
  br v5, b1, b3
b1:
  v6 = icmp.ult v1, v2
  br v6, b2, b3
b2:
  v7 = icmp.ult v0, v1
  v8 = sub.i64 v0, v1
  v9 = sub.i64 v1, v0
  v10 = select.i64 v7, v8, v9
  v11 = icmp.uge v10, v2
  br v11, b4, b5
b3:
  ret v3
b4: cold
  ret v4
b5:
  ret v10
fn @merged
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 99
  v5 = icmp.ult v0, v1
  v6 = select.i64 v5, v1, v0
  v7 = icmp.ugt v2, v6
  br v7, b1, b2
b1:
  v8 = sub.i64 v1, v0
  v9 = sub.i64 v0, v1
  v10 = select.i64 v5, v8, v9
  v11 = icmp.uge v10, v2
  br v11, b3, b4
b2:
  ret v3
b3: cold
  ret v4
b4:
  ret v10
)",
    );
    // The three tests into `b7` go: no path returns 99. A maximum below `n` keeps both its values below
    // `n` (`i <u n && j <u n` merged into one test).
    let p = text_of(&a, "parts");
    assert(!p.contains("99"), p.as_str());
    let m = text_of(&a, "merged");
    assert(!m.contains("99"), m.as_str());
    let mx: []u64 = [7, 2, 8];
    same_result(&b, &a, "merged", mx, 5);
    let w = text_of(&a, "wrong");
    assert(w.contains("99"), w.as_str());
    let x: []u64 = [1, 3, 10];
    same_result(&b, &a, "parts", x, 2 + 2 + 0);
    let y: []u64 = [0, 0, 1];
    same_result(&b, &a, "parts", y, 0);
    let z: []u64 = [9, 2, 10];
    same_result(&b, &a, "parts", z, 7 + 5 + 8);
    same_result(&b, &a, "wrong", x, 99);
    let e: []u64 = [2, 2, 3];
    same_result(&b, &a, "wrong", e, 0);
}

// A value below `n >> 1` (or `n / 2`) is below `n - (n >> 1)`: the right half of `split_at(n / 2)` is no
// shorter than the left, so its test folds (`half_of`). The half rounded up, `(n + 1) >> 1`, can pass
// the rest, and its test stays.
@test
fn a_value_below_a_half_is_below_the_rest() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @halves fn global
sym @rounded fn global
fn @halves
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = iconst.i64 2
  v4 = iconst.i64 99
  v5 = iconst.i64 0
  v6 = lshr.i64 v0, v2
  v7 = sub.i64 v0, v6
  v8 = udiv.i64 v0, v3
  v9 = sub.i64 v0, v8
  v10 = icmp.ult v1, v6
  br v10, b1, b4
b1:
  v11 = icmp.uge v1, v7
  br v11, b3, b2
b2:
  v12 = icmp.ult v1, v9
  br v12, b5, b3
b3: cold
  ret v4
b4:
  ret v5
b5:
  ret v1
fn @rounded
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = iconst.i64 99
  v4 = iconst.i64 0
  v5 = add.i64 v0, v2
  v6 = lshr.i64 v5, v2
  v7 = sub.i64 v0, v6
  v8 = icmp.ult v1, v6
  br v8, b1, b3
b1:
  v9 = icmp.uge v1, v7
  br v9, b2, b4
b2: cold
  ret v3
b3:
  ret v4
b4:
  ret v1
)",
    );
    let h = text_of(&a, "halves");
    assert(!h.contains("99"), h.as_str());
    let r = text_of(&a, "rounded");
    assert(r.contains("99"), r.as_str());
    let x: []u64 = [9, 3];
    same_result(&b, &a, "halves", x, 3);
    let y: []u64 = [9, 4];
    same_result(&b, &a, "halves", y, 0);
    same_result(&b, &a, "rounded", y, 99);
    same_result(&b, &a, "rounded", x, 3);
}

// `(n - 1) - i <u n` where `i <u n >> 1` holds: `i` is at most `n - 1`, so neither difference wraps (the
// mirror of a swap loop's counter, `below_within`). `(n - 2) - i` wraps at `i = n - 1`, and its test
// stays.
@test
fn the_mirror_of_an_index_below_a_length_is_below_it() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @mirror fn global
sym @skewed fn global
fn @mirror
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = iconst.i64 99
  v4 = iconst.i64 0
  v5 = lshr.i64 v0, v2
  v6 = icmp.ult v1, v5
  br v6, b1, b3
b1:
  v7 = sub.i64 v0, v2
  v8 = sub.i64 v7, v1
  v9 = icmp.uge v8, v0
  br v9, b2, b4
b2: cold
  ret v3
b3:
  ret v4
b4:
  ret v8
fn @skewed
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 2
  v3 = iconst.i64 99
  v4 = iconst.i64 0
  v5 = icmp.ult v1, v0
  br v5, b1, b3
b1:
  v6 = sub.i64 v0, v2
  v7 = sub.i64 v6, v1
  v8 = icmp.uge v7, v0
  br v8, b2, b4
b2: cold
  ret v3
b3:
  ret v4
b4:
  ret v7
)",
    );
    let m = text_of(&a, "mirror");
    assert(!m.contains("99"), m.as_str());
    let s = text_of(&a, "skewed");
    assert(s.contains("99"), s.as_str());
    let x: []u64 = [9, 3];
    same_result(&b, &a, "mirror", x, 5);
    same_result(&b, &a, "skewed", x, 4);
    let e: []u64 = [9, 8];
    same_result(&b, &a, "skewed", e, 99);
}

// Two counters `while i < j { .. i += 1; j -= 1 }`: every edge into the loop passes a `j` above an `i`, so
// `j` is nonzero, its step does not wrap, and it stays at most its start (`nonzero_on`): below the length
// the start is below, or the constant start's bound (`param_bounds`). Under `i <=u j` the step wraps at 0,
// and the test stays.
@test
fn a_counter_down_above_another_stays_at_most_its_start() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @rev fn global
sym @rev200 fn global
sym @rev_le fn global
fn @rev
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 1
  v4 = iconst.i64 99
  v5 = icmp.ult v2, v0
  br v5, b1, b5(v3)
b1:
  v6 = icmp.ult v1, v2
  br v6, b2(v1, v2), b5(v3)
b2(v7: i64, v8: i64):
  v9 = icmp.uge v8, v0
  br v9, b4, b3
b3:
  v10 = add.i64 v7, v3
  v11 = sub.i64 v8, v3
  v12 = icmp.ult v10, v11
  br v12, b2(v10, v11), b5(v11)
b4: cold
  ret v4
b5(v13: i64):
  ret v13
fn @rev200
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = iconst.i64 99
  v4 = iconst.i64 200
  v5 = icmp.ugt v0, v4
  br v5, b1, b5(v2)
b1:
  v6 = icmp.ult v1, v4
  br v6, b2(v1, v4), b5(v2)
b2(v7: i64, v8: i64):
  v9 = icmp.uge v8, v0
  br v9, b4, b3
b3:
  v10 = add.i64 v7, v2
  v11 = sub.i64 v8, v2
  v12 = icmp.ult v10, v11
  br v12, b2(v10, v11), b5(v11)
b4: cold
  ret v3
b5(v13: i64):
  ret v13
fn @rev_le
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 1
  v4 = iconst.i64 99
  v5 = icmp.ult v2, v0
  br v5, b1, b5(v3)
b1:
  v6 = icmp.ule v1, v2
  br v6, b2(v1, v2), b5(v3)
b2(v7: i64, v8: i64):
  v9 = icmp.uge v8, v0
  br v9, b4, b3
b3:
  v10 = add.i64 v7, v3
  v11 = sub.i64 v8, v3
  v12 = icmp.ule v10, v11
  br v12, b2(v10, v11), b5(v11)
b4: cold
  ret v4
b5(v13: i64):
  ret v13
)",
    );
    let r = text_of(&a, "rev");
    assert(!r.contains("99"), r.as_str());
    let c = text_of(&a, "rev200");
    assert(!c.contains("99"), c.as_str());
    let l = text_of(&a, "rev_le");
    assert(l.contains("99"), l.as_str());
    let x: []u64 = [9, 2, 7];
    same_result(&b, &a, "rev", x, 4);
    let y: []u64 = [300, 190];
    same_result(&b, &a, "rev200", y, 195);
    let z: []u64 = [9, 0, 0];
    same_result(&b, &a, "rev_le", z, 99);
}

// Signed ranges (`srange`): a counter down from 89 while `i >s -11` keeps `i + 10` in [0, 99]; a counter
// up by 1 from `MIN + 1` while its next value is `<s MIN + 51` keeps `i - (MIN + 1)` in [0, 49]; the tests
// `x >=s 0` and `x <=s 10` keep `3 * x` at most 30. Their tests against 100, 100 and 31 fold; `i + 9`
// (down to -1) and `3 * x <u 30` stay.
@test
fn signed_ranges_of_counters_and_tests_bound_their_indexes() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @down fn global
sym @rot fn global
sym @tri fn global
sym @flag fn global
sym @both fn global
sym @either fn global
sym @upn fn global
sym @upn_any fn global
fn @down
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 89
  v2 = iconst.i64 -11
  v3 = iconst.i64 10
  v4 = iconst.i64 9
  v5 = iconst.i64 100
  v6 = iconst.i64 1
  v7 = iconst.i64 99
  jmp b1(v1, v0)
b1(v8: i64, v9: i64):
  v10 = icmp.sgt v8, v2
  br v10, b2, b6
b2:
  v11 = add.i64 v8, v3
  v12 = icmp.uge v11, v5
  br v12, b5, b3
b3:
  v13 = add.i64 v8, v4
  v14 = icmp.uge v13, v5
  br v14, b5, b4
b4:
  v15 = add.i64 v9, v11
  v16 = sub.i64 v8, v6
  jmp b1(v16, v15)
b5: cold
  ret v7
b6:
  ret v9
fn @rot
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 -9223372036854775807
  v2 = iconst.i64 -9223372036854775757
  v3 = iconst.i64 100
  v4 = iconst.i64 1
  v5 = iconst.i64 99
  jmp b1(v1, v0)
b1(v6: i64, v7: i64):
  v8 = sub.i64 v6, v1
  v9 = icmp.uge v8, v3
  br v9, b3, b2
b2:
  v10 = add.i64 v7, v8
  v11 = add.i64 v6, v4
  v12 = icmp.slt v11, v2
  br v12, b1(v11, v10), b4
b3: cold
  ret v5
b4:
  ret v10
fn @tri
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 10
  v3 = iconst.i64 3
  v4 = iconst.i64 31
  v5 = iconst.i64 30
  v6 = iconst.i64 99
  v7 = iconst.i64 77
  v8 = icmp.sge v0, v1
  br v8, b1, b5
b1:
  v9 = icmp.sle v0, v2
  br v9, b2, b5
b2:
  v10 = mul.i64 v0, v3
  v11 = icmp.uge v10, v4
  br v11, b4, b3
b3:
  v12 = icmp.uge v10, v5
  br v12, b6, b5
b4: cold
  ret v6
b5:
  ret v1
b6:
  ret v7
fn @flag
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 2
  v3 = iconst.i64 4
  v4 = iconst.i64 99
  v5 = icmp.eq v0, v1
  v6 = zext.i64 v5
  v7 = add.i64 v6, v2
  v8 = icmp.uge v7, v3
  br v8, b1, b2
b1: cold
  ret v4
b2:
  v9 = select.i64 v5, v2, v6
  v10 = icmp.uge v9, v3
  br v10, b1, b3
b3:
  v11 = add.i64 v7, v9
  ret v11
fn @both
  sig (ptr, i64, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64):
  v3 = iconst.i64 1
  v4 = iconst.i64 0
  v5 = iconst.i64 99
  v6 = sub.i64 v1, v3
  v7 = sub.i64 v2, v3
  jmp b1(v6, v7)
b1(v8: i64, v9: i64):
  v10 = icmp.sge v8, v4
  v11 = icmp.sge v9, v4
  v12 = and.i8 v10, v11
  br v12, b2, b6
b2:
  v13 = icmp.uge v8, v1
  br v13, b5, b3
b3:
  store v8, v0 align 3
  v14 = icmp.uge v9, v2
  br v14, b5, b4
b4:
  store v9, v0 align 3
  v15 = sub.i64 v8, v3
  v16 = sub.i64 v9, v3
  jmp b1(v15, v16)
b5: cold
  ret v5
b6:
  ret v4
fn @either
  sig (ptr, i64, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64):
  v3 = iconst.i64 1
  v4 = iconst.i64 0
  v5 = iconst.i64 99
  v6 = sub.i64 v1, v3
  v7 = sub.i64 v2, v3
  jmp b1(v6, v7)
b1(v8: i64, v9: i64):
  v10 = icmp.sge v8, v4
  v11 = icmp.sge v9, v4
  v12 = or.i8 v10, v11
  br v12, b2, b6
b2:
  v13 = icmp.uge v8, v1
  br v13, b5, b3
b3:
  store v8, v0 align 3
  v14 = icmp.uge v9, v2
  br v14, b5, b4
b4:
  store v9, v0 align 3
  v15 = sub.i64 v8, v3
  v16 = sub.i64 v9, v3
  jmp b1(v15, v16)
b5: cold
  ret v5
b6:
  ret v4
fn @upn
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 25
  v4 = iconst.i64 1
  v5 = iconst.i64 99
  v6 = icmp.slt v0, v2
  br v6, b5, b1
b1:
  v7 = icmp.ule v1, v3
  br v7, b5, b2(v0, v2)
b2(v8: i64, v9: i64):
  v10 = icmp.sle v8, v3
  br v10, b3, b6(v9)
b3:
  v11 = icmp.uge v8, v1
  br v11, b4, b7
b4: cold
  ret v5
b5:
  ret v2
b6(v12: i64):
  ret v12
b7:
  v13 = add.i64 v9, v8
  v14 = add.i64 v8, v4
  jmp b2(v14, v13)
fn @upn_any
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 25
  v4 = iconst.i64 1
  v5 = iconst.i64 99
  v6 = icmp.ule v1, v3
  br v6, b4, b1(v0, v2)
b1(v7: i64, v8: i64):
  v9 = icmp.sle v7, v3
  br v9, b2, b5(v8)
b2:
  v10 = icmp.uge v7, v1
  br v10, b3, b6
b3: cold
  ret v5
b4:
  ret v2
b5(v11: i64):
  ret v11
b6:
  v12 = add.i64 v8, v7
  v13 = add.i64 v7, v4
  jmp b1(v13, v12)
)",
    );
    // A counter up from `n >=s 0` while `i <=s 25` keeps its signed bound from below: below a length of at
    // least 26 (`upn`). From any `n` (`upn_any`) the test stays.
    let up = text_of(&a, "upn");
    assert(!up.contains("99"), up.as_str());
    let ua = text_of(&a, "upn_any");
    assert(ua.contains("99"), ua.as_str());
    let n24: []u64 = [24, 30];
    same_result(&b, &a, "upn", n24, 49);
    // Two counters down from `n - 1` and `m - 1` while both are at least 0 (`and`, or their minimum once
    // the optimizer selects it): both stay below their lengths. While either is (`either`), both tests stay.
    let bo = text_of(&a, "both");
    assert(!bo.contains("99"), bo.as_str());
    let ei = text_of(&a, "either");
    assert(count_of(&ei, "icmp.uge") == 2, ei.as_str());
    // A comparison is at most 1 (`ubound`): `flag + 2 <u 4` holds, and so does `select(c, 2, flag) <u 4`.
    let f = text_of(&a, "flag");
    assert(!f.contains("99"), f.as_str());
    let d = text_of(&a, "down");
    assert(count_of(&d, "icmp.uge") == 1, d.as_str());
    let r = text_of(&a, "rot");
    assert(!r.contains("99"), r.as_str());
    let t = text_of(&a, "tri");
    assert(!t.contains("99") && t.contains("77"), t.as_str());
    let z: []u64 = [0];
    same_result(&b, &a, "down", z, 99);
    same_result(&b, &a, "rot", z, 1225);
    let ten: []u64 = [10];
    same_result(&b, &a, "tri", ten, 77);
    let nine: []u64 = [9];
    same_result(&b, &a, "tri", nine, 0);
}

// Offsets that do not wrap (`offset_order`, `room`), inclusive and floor edge bounds (`edge_le`, `edge_floor`),
// counters by 2 (`signed_counter`, `param_bounds`), the count a scan leaves with (`join_out`, `join_in`) and a
// select of checked indexes (`arms_below`) fold their tests (the cold `ret 99`). Near misses keep theirs:
// `i + 1 >u len` under `i <=u len`, a sum of 129 within a room of 128, a step down by 3 past a floor of 2,
// `i + 2` of a counter by 2 below `len - 1`, a count compared with 127, a select with an unchecked index.
@test
fn offsets_steps_and_joins_bound_their_indexes() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @subs fn global
sym @room fn global
sym @room1 fn global
sym @rotle fn global
sym @down2 fn global
sym @down3 fn global
sym @sstep fn global
sym @sstep2 fn global
sym @scan fn global
sym @scan_n fn global
sym @pick3 fn global
sym @pick3_n fn global
sym @scan_h fn global
sym @diamond_join fn global
fn @subs
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 128
  v3 = iconst.i64 96
  v4 = iconst.i64 32
  v5 = iconst.i64 99
  v6 = iconst.i64 1
  v7 = iconst.i64 0
  v8 = icmp.uge v1, v2
  br v8, b1, b9
b1:
  v9 = icmp.ule v1, v0
  br v9, b2, b9
b2:
  v10 = sub.i64 v1, v3
  v11 = icmp.ugt v10, v0
  br v11, b8, b3
b3:
  v12 = sub.i64 v1, v2
  v13 = icmp.ugt v12, v10
  br v13, b8, b4
b4:
  v14 = sub.i64 v1, v4
  v15 = icmp.ugt v14, v1
  br v15, b8, b5
b5:
  v16 = add.i64 v1, v6
  v17 = icmp.ugt v16, v0
  br v17, b7, b6
b6:
  ret v12
b7:
  ret v6
b8: cold
  ret v5
b9:
  ret v7
fn @room
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 128
  v3 = iconst.i64 99
  v4 = iconst.i64 0
  v5 = icmp.uge v0, v2
  br v5, b1, b5
b1:
  v6 = sub.i64 v0, v2
  v7 = icmp.ule v1, v6
  br v7, b2, b5
b2:
  v8, v9 = addo.u.i64 v1, v2
  br v9, b4, b3
b3:
  ret v8
b4: cold
  ret v3
b5:
  ret v4
fn @room1
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 128
  v3 = iconst.i64 99
  v4 = iconst.i64 0
  v5 = iconst.i64 129
  v6 = icmp.uge v0, v2
  br v6, b1, b5
b1:
  v7 = sub.i64 v0, v2
  v8 = icmp.ule v1, v7
  br v8, b2, b5
b2:
  v9, v10 = addo.u.i64 v1, v5
  br v10, b4, b3
b3:
  ret v9
b4: cold
  ret v3
b5:
  ret v4
fn @rotle
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 128
  v2 = iconst.i64 32
  v3 = iconst.i64 99
  v4 = iconst.i64 0
  v5 = icmp.uge v0, v1
  br v5, b1, b5(v4)
b1:
  v6 = sub.i64 v0, v1
  jmp b2(v4, v4)
b2(v7: i64, v8: i64):
  v9, v10 = addo.u.i64 v7, v2
  br v10, b6, b3
b3:
  v11 = icmp.ugt v9, v0
  br v11, b6, b4
b4:
  v12 = add.i64 v8, v9
  v13 = add.i64 v7, v1
  v14 = icmp.ule v13, v6
  br v14, b2(v13, v12), b5(v12)
b5(v15: i64):
  ret v15
b6: cold
  ret v3
fn @down2
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 2
  v2 = iconst.i64 1
  v3 = iconst.i64 99
  v4 = iconst.i64 0
  v5 = icmp.uge v0, v1
  br v5, b1(v0, v4), b4(v4)
b1(v6: i64, v7: i64):
  v8 = sub.i64 v6, v2
  v9 = icmp.uge v8, v0
  br v9, b5, b2
b2:
  v10 = sub.i64 v6, v1
  v11 = icmp.uge v10, v0
  br v11, b5, b3
b3:
  v12 = add.i64 v7, v10
  v13 = icmp.uge v10, v1
  br v13, b1(v10, v12), b4(v12)
b4(v14: i64):
  ret v14
b5: cold
  ret v3
fn @down3
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 2
  v2 = iconst.i64 3
  v3 = iconst.i64 99
  v4 = iconst.i64 0
  v5 = icmp.uge v0, v1
  br v5, b1(v0, v4), b3(v4)
b1(v6: i64, v7: i64):
  v8 = sub.i64 v6, v2
  v9 = icmp.uge v8, v0
  br v9, b4, b2
b2:
  v10 = add.i64 v7, v6
  v11 = icmp.uge v8, v1
  br v11, b1(v8, v10), b3(v10)
b3(v12: i64):
  ret v12
b4: cold
  ret v3
fn @sstep
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0) -> i64
  ref p0 8 inner readonly
b0(v0: ptr):
  v1 = load.i64 v0+8 align 3
  v2 = iconst.i64 1
  v3 = iconst.i64 0
  v4 = iconst.i64 2
  v5 = iconst.i64 99
  v6 = sub.i64 v1, v2
  v7 = icmp.sgt v6, v3
  br v7, b1(v3, v3), b4(v3)
b1(v8: i64, v9: i64):
  v10 = icmp.uge v8, v1
  br v10, b5, b2
b2:
  v11 = add.i64 v8, v2
  v12 = icmp.uge v11, v1
  br v12, b5, b3
b3:
  v13 = add.i64 v9, v11
  v14 = add.i64 v8, v4
  v15 = icmp.slt v14, v6
  br v15, b1(v14, v13), b4(v13)
b4(v16: i64):
  ret v16
b5: cold
  ret v5
fn @sstep2
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0) -> i64
  ref p0 8 inner readonly
b0(v0: ptr):
  v1 = load.i64 v0+8 align 3
  v2 = iconst.i64 1
  v3 = iconst.i64 0
  v4 = iconst.i64 2
  v5 = iconst.i64 99
  v6 = sub.i64 v1, v2
  v7 = icmp.sgt v6, v3
  br v7, b1(v3, v3), b3(v3)
b1(v8: i64, v9: i64):
  v10 = add.i64 v8, v4
  v11 = icmp.uge v10, v1
  br v11, b4, b2
b2:
  v12 = add.i64 v9, v8
  v13 = icmp.slt v10, v6
  br v13, b1(v10, v12), b3(v12)
b3(v14: i64):
  ret v14
b4: cold
  ret v5
fn @scan
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = iconst.i64 0
  v2 = iconst.i64 128
  v3 = iconst.i8 0
  v4 = iconst.i64 1
  v5 = iconst.i64 99
  jmp b1(v1)
b1(v6: i64):
  v7 = ptradd v0, v6 * 1
  v8 = load.i8 v7 align 0
  v9 = icmp.eq v8, v3
  br v9, b3(v6), b2
b2:
  v10 = add.i64 v6, v4
  v11 = icmp.ult v10, v2
  br v11, b1(v10), b3(v10)
b3(v12: i64):
  v13 = icmp.ugt v12, v2
  br v13, b4, b5
b4: cold
  ret v5
b5:
  ret v12
fn @scan_n
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = iconst.i64 0
  v2 = iconst.i64 128
  v3 = iconst.i8 0
  v4 = iconst.i64 1
  v5 = iconst.i64 99
  v6 = iconst.i64 127
  jmp b1(v1)
b1(v7: i64):
  v8 = ptradd v0, v7 * 1
  v9 = load.i8 v8 align 0
  v10 = icmp.eq v9, v3
  br v10, b3(v7), b2
b2:
  v11 = add.i64 v7, v4
  v12 = icmp.ult v11, v2
  br v12, b1(v11), b3(v11)
b3(v13: i64):
  v14 = icmp.ugt v13, v6
  br v14, b4, b5
b4: cold
  ret v5
b5:
  ret v13
fn @pick3
  sig (i64, i64, i64, i64, i8, i8) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i8, v5: i8):
  v6 = iconst.i64 99
  v7 = iconst.i64 0
  v8 = icmp.ult v1, v0
  br v8, b1, b6
b1:
  v9 = icmp.ult v2, v0
  br v9, b2, b6
b2:
  v10 = icmp.ult v3, v0
  br v10, b3, b6
b3:
  v11 = select.i64 v5, v2, v3
  v12 = select.i64 v4, v1, v11
  v13 = icmp.uge v12, v0
  br v13, b4, b5
b4: cold
  ret v6
b5:
  ret v12
b6:
  ret v7
fn @pick3_n
  sig (i64, i64, i64, i64, i8, i8) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i8, v5: i8):
  v6 = iconst.i64 99
  v7 = iconst.i64 0
  v8 = icmp.ult v1, v0
  br v8, b1, b5
b1:
  v9 = icmp.ult v2, v0
  br v9, b2, b5
b2:
  v10 = select.i64 v5, v2, v3
  v11 = select.i64 v4, v1, v10
  v12 = icmp.uge v11, v0
  br v12, b3, b4
b3: cold
  ret v6
b4:
  ret v11
b5:
  ret v7
fn @scan_h
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = iconst.i64 0
  v2 = iconst.i64 128
  v3 = iconst.i8 0
  v4 = iconst.i64 1
  v5 = iconst.i64 99
  jmp b1(v1)
b1(v6: i64):
  v7 = icmp.ult v6, v2
  br v7, b2, b4(v6)
b2:
  v8 = ptradd v0, v6 * 1
  v9 = load.i8 v8 align 0
  v10 = icmp.eq v9, v3
  br v10, b4(v6), b3
b3:
  v11 = add.i64 v6, v4
  jmp b1(v11)
b4(v12: i64):
  v13 = icmp.ugt v12, v2
  br v13, b5, b6
b5: cold
  ret v5
b6:
  ret v12
fn @diamond_join
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 10
  v4 = iconst.i64 5
  v5 = iconst.i64 7
  v6 = iconst.i64 20
  v7 = iconst.i64 99
  v8 = iconst.i64 0
  v9 = icmp.ult v0, v3
  br v9, b1, b3(v8)
b1:
  v10 = icmp.ult v1, v4
  br v10, b3(v2), b2
b2:
  v11 = and.i64 v1, v5
  jmp b3(v11)
b3(v12: i64):
  v13 = icmp.uge v12, v6
  br v13, b4, b5
b4: cold
  ret v7
b5:
  ret v12
)",
    );
    for name in ["subs", "room", "rotle", "down2", "sstep", "scan", "scan_h", "pick3"] {
        let t = text_of(&a, name);
        assert(!t.contains("99"), t.as_str());
    }
    // An if-conversion of a side that is the branch's own edge into the join (`diamond`) takes the join's
    // facts away: `v2` may be 100.
    for name in ["room1", "down3", "sstep2", "scan_n", "pick3_n", "diamond_join"] {
        let t = text_of(&a, name);
        assert(t.contains("99"), t.as_str());
    }
    let s: []u64 = [300, 200];
    same_result(&b, &a, "subs", s, 72);
    let dj: []u64 = [3, 2, 100];
    same_result(&b, &a, "diamond_join", dj, 99);
    let e: []u64 = [200, 200];
    same_result(&b, &a, "subs", e, 1);
    let r: []u64 = [200, 72];
    same_result(&b, &a, "room", r, 200);
    let l: []u64 = [300];
    same_result(&b, &a, "rotle", l, 32 + 160);
    let d: []u64 = [7];
    same_result(&b, &a, "down2", d, 5 + 3 + 1);
    let p: []u64 = [10, 1, 2, 3, 0, 0];
    same_result(&b, &a, "pick3", p, 3);
}

// An equality with a constant bounds the values the facts keep equal to its other side (`equal_const`):
// `i == j && i == 5` keeps `j - 5` below 1; an inequality moves a bound it meets by one (`not_bound`):
// `i != j`, `5 <= j <= 6` and `i == 5` keep `j - 6` below 1. With `j <= 7` (`neq_n`) the test stays.
@test
fn equalities_carry_constant_bounds_to_their_partners() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @eqp fn global
sym @neq fn global
sym @neq_n fn global
sym @notk fn global
fn @eqp
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 5
  v3 = iconst.i64 1
  v4 = iconst.i64 0
  v5 = iconst.i64 99
  v6 = icmp.eq v0, v1
  br v6, b1, b4
b1:
  v7 = icmp.eq v0, v2
  br v7, b2, b4
b2:
  v8 = sub.i64 v1, v2
  v9 = icmp.uge v8, v3
  br v9, b3, b5
b3: cold
  ret v5
b4:
  ret v4
b5:
  ret v8
fn @neq
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 5
  v3 = iconst.i64 6
  v4 = iconst.i64 1
  v5 = iconst.i64 0
  v6 = iconst.i64 99
  v7 = icmp.ne v0, v1
  br v7, b1, b6
b1:
  v8 = icmp.uge v1, v2
  br v8, b2, b6
b2:
  v9 = icmp.ule v1, v3
  br v9, b3, b6
b3:
  v10 = icmp.eq v0, v2
  br v10, b4, b6
b4:
  v11 = sub.i64 v1, v3
  v12 = icmp.uge v11, v4
  br v12, b5, b7
b5: cold
  ret v6
b6:
  ret v5
b7:
  ret v11
fn @neq_n
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 5
  v3 = iconst.i64 6
  v4 = iconst.i64 1
  v5 = iconst.i64 0
  v6 = iconst.i64 99
  v7 = iconst.i64 7
  v8 = icmp.ne v0, v1
  br v8, b1, b6
b1:
  v9 = icmp.uge v1, v2
  br v9, b2, b6
b2:
  v10 = icmp.ule v1, v7
  br v10, b3, b6
b3:
  v11 = icmp.eq v0, v2
  br v11, b4, b6
b4:
  v12 = sub.i64 v1, v3
  v13 = icmp.uge v12, v4
  br v13, b5, b7
b5: cold
  ret v6
b6:
  ret v5
b7:
  ret v12
fn @notk
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 5
  v2 = iconst.i64 6
  v3 = iconst.i64 1
  v4 = iconst.i64 0
  v5 = iconst.i64 99
  v6 = icmp.uge v0, v1
  br v6, b1, b5
b1:
  v7 = icmp.ule v0, v2
  br v7, b2, b5
b2:
  v8 = icmp.ne v0, v1
  br v8, b3, b5
b3:
  v9 = sub.i64 v0, v2
  v10 = icmp.uge v9, v3
  br v10, b4, b6
b4: cold
  ret v5
b5:
  ret v4
b6:
  ret v9
)",
    );
    let e = text_of(&a, "eqp");
    assert(!e.contains("99"), e.as_str());
    let n = text_of(&a, "neq");
    assert(!n.contains("99"), n.as_str());
    let k = text_of(&a, "notk");
    assert(!k.contains("99"), k.as_str());
    let m = text_of(&a, "neq_n");
    assert(m.contains("99"), m.as_str());
    let x: []u64 = [5, 5];
    same_result(&b, &a, "eqp", x, 0);
    let y: []u64 = [5, 6];
    same_result(&b, &a, "neq", y, 0);
    let z: []u64 = [5, 7];
    same_result(&b, &a, "neq_n", z, 99);
}

// Signed bounds across two values (`order_facts`): `i <s len - 2` with `i >= 0` keeps `len - 2` at least 1, so
// it does not wrap and `i + 2 <u len` folds (`dots`); `i + 3` (`dots_n`) stays. The value a counter down by 2
// from `len - 1` leaves with stays at most `len - 1` as a signed one (`join_arg`, `SHV_KEY`): at `i == 0` the
// tail's `a[i]` folds (`downtail`); from `len` (`downtail_n`) it stays.
@test
fn signed_bounds_cross_values_and_joins() {
    let (_b, a) = optimized(
        M"(lir ptr 8
sym @dots fn global
sym @dots_n fn global
sym @downtail fn global
sym @downtail_n fn global
sym @clamp fn global
sym @clamp_n fn global
fn @dots
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0) -> i64
  ref p0 1 inner readonly
b0(v0: ptr):
  v1 = load.i64 v0+8 align 3
  v2 = iconst.i64 0
  v3 = iconst.i64 2
  v4 = iconst.i64 1
  v5 = iconst.i64 99
  v6 = sub.i64 v1, v3
  jmp b1(v2, v2)
b1(v7: i64, v8: i64):
  v9 = icmp.slt v7, v6
  br v9, b2, b4
b2:
  v10 = add.i64 v7, v3
  v11 = icmp.uge v10, v1
  br v11, b5, b3
b3:
  v12 = add.i64 v8, v10
  v13 = add.i64 v7, v4
  jmp b1(v13, v12)
b4:
  ret v8
b5: cold
  ret v5
fn @dots_n
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0) -> i64
  ref p0 1 inner readonly
b0(v0: ptr):
  v1 = load.i64 v0+8 align 3
  v2 = iconst.i64 0
  v3 = iconst.i64 2
  v4 = iconst.i64 1
  v5 = iconst.i64 99
  v6 = iconst.i64 3
  v7 = sub.i64 v1, v3
  jmp b1(v2, v2)
b1(v8: i64, v9: i64):
  v10 = icmp.slt v8, v7
  br v10, b2, b4
b2:
  v11 = add.i64 v8, v6
  v12 = icmp.uge v11, v1
  br v12, b5, b3
b3:
  v13 = add.i64 v9, v11
  v14 = add.i64 v8, v4
  jmp b1(v14, v13)
b4:
  ret v9
b5: cold
  ret v5
fn @downtail
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0) -> i64
  ref p0 8 inner readonly
b0(v0: ptr):
  v1 = load.i64 v0+8 align 3
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 2
  v5 = iconst.i64 99
  v6 = sub.i64 v1, v3
  v7 = icmp.sgt v6, v2
  br v7, b1(v6, v2), b3(v6, v2)
b1(v8: i64, v9: i64):
  v10 = icmp.uge v8, v1
  br v10, b6, b2
b2:
  v11 = add.i64 v9, v8
  v12 = sub.i64 v8, v4
  v13 = icmp.sgt v12, v2
  br v13, b1(v12, v11), b3(v12, v11)
b3(v14: i64, v15: i64):
  v16 = icmp.sge v14, v2
  br v16, b4, b5
b4:
  v17 = icmp.uge v14, v1
  br v17, b6, b7
b5:
  ret v15
b6: cold
  ret v5
b7:
  v18 = add.i64 v15, v15
  ret v18
fn @downtail_n
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0) -> i64
  ref p0 8 inner readonly
b0(v0: ptr):
  v1 = load.i64 v0+8 align 3
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 2
  v5 = iconst.i64 99
  v6 = icmp.sgt v1, v2
  br v6, b1(v1, v2), b3(v1, v2)
b1(v7: i64, v8: i64):
  v9 = sub.i64 v7, v3
  v10 = icmp.uge v9, v1
  br v10, b6, b2
b2:
  v11 = add.i64 v8, v7
  v12 = sub.i64 v7, v4
  v13 = icmp.sgt v12, v2
  br v13, b1(v12, v11), b3(v12, v11)
b3(v14: i64, v15: i64):
  v16 = icmp.sge v14, v2
  br v16, b4, b5
b4:
  v17 = icmp.uge v14, v1
  br v17, b6, b7
b5:
  ret v15
b6: cold
  ret v5
b7:
  v18 = add.i64 v15, v15
  ret v18
fn @clamp
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0, i64) -> i64
  ref p0 8 inner readonly
b0(v0: ptr, v1: i64):
  v2 = load.i64 v0+8 align 3
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 99
  v6 = icmp.eq v2, v3
  br v6, b3, b1
b1:
  v7 = icmp.sgt v1, v3
  v8 = select.i64 v7, v1, v3
  v9 = sub.i64 v2, v4
  v10 = icmp.slt v8, v9
  v11 = select.i64 v10, v8, v9
  v12 = icmp.uge v11, v2
  br v12, b2, b4
b2: cold
  ret v5
b3:
  ret v3
b4:
  ret v11
fn @clamp_n
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0, i64) -> i64
  ref p0 8 inner readonly
b0(v0: ptr, v1: i64):
  v2 = load.i64 v0+8 align 3
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 99
  v6 = icmp.sgt v1, v3
  v7 = select.i64 v6, v1, v3
  v8 = sub.i64 v2, v4
  v9 = icmp.slt v7, v8
  v10 = select.i64 v9, v7, v8
  v11 = icmp.uge v10, v2
  br v11, b1, b2
b1: cold
  ret v5
b2:
  ret v10
)",
    );
    for name in ["dots", "downtail", "clamp"] {
        let t = text_of(&a, name);
        assert(!t.contains("99"), t.as_str());
    }
    // `min(max(i, 0), len - 1)` is below a nonzero `len` (`srange` of the selects, `order_decided`); with `len`
    // possibly 0 (`clamp_n`) its test stays.
    for name in ["dots_n", "downtail_n", "clamp_n"] {
        let t = text_of(&a, name);
        assert(t.contains("99"), t.as_str());
    }
}

// Order facts that decide the checks of suffixes, prefixes, halves and masks (`order_decided`): `n - q == 0`
// and `q >u n` fail where `q <u n` (`suffix`); `i + 1 == 0` fails for a counter below `n` (`prefix`);
// `h & (n - 1) <u n` where `n != 0` (`mask`); `(n + 1) >> 1 <=u n` where `n + 1` does not wrap (`half`);
// `zext(a - 1) <u y` after `zext(a) <u y` and `a != 0` (`zext`); `n - w <=u n` where `w <=u n` (`tail`).
// Their near misses keep their tests: `q <=u n` (`suffix_le`), `h & n` (`mask_n`), `(n + 2) >> 1`
// (`half_2`), no `a != 0` (`zext_any`), no `w <=u n` (`tail_any`).
@test
fn order_facts_decide_suffix_prefix_half_and_mask_checks() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @suffix fn global
sym @prefix fn global
sym @mask fn global
sym @half fn global
sym @zext fn global
sym @tail fn global
sym @suffix_le fn global
sym @mask_n fn global
sym @half_2 fn global
sym @zext_any fn global
sym @tail_any fn global
sym @halfnz fn global
sym @halfnz_any fn global
sym @trunc fn global
sym @trunc_other fn global
fn @suffix
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 99
  v4 = icmp.ult v1, v0
  br v4, b1, b4
b1:
  v5 = sub.i64 v0, v1
  v6 = icmp.eq v5, v2
  br v6, b3, b2
b2:
  v7 = icmp.ugt v1, v0
  br v7, b3, b4
b3: cold
  ret v3
b4:
  ret v2
fn @prefix
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = iconst.i64 99
  v4 = icmp.ne v0, v1
  br v4, b1(v1), b4(v1)
b1(v5: i64):
  v6 = add.i64 v5, v2
  v7 = icmp.eq v6, v1
  br v7, b3, b2
b2:
  v8 = icmp.ult v6, v0
  br v8, b1(v6), b4(v6)
b3: cold
  ret v3
b4(v9: i64):
  ret v9
fn @mask
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 99
  v5 = icmp.eq v0, v2
  br v5, b3, b1
b1:
  v6 = sub.i64 v0, v3
  v7 = and.i64 v1, v6
  v8 = icmp.uge v7, v0
  br v8, b2, b4(v7)
b2: cold
  ret v4
b3:
  ret v2
b4(v9: i64):
  ret v9
fn @half
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1000
  v2 = iconst.i64 1
  v3 = iconst.i64 99
  v4 = iconst.i64 0
  v5 = icmp.ult v0, v1
  br v5, b1, b3
b1:
  v6 = add.i64 v0, v2
  v7 = lshr.i64 v6, v2
  v8 = icmp.ugt v7, v0
  br v8, b2, b4(v7)
b2: cold
  ret v3
b3:
  ret v4
b4(v9: i64):
  ret v9
fn @zext
  sig (i32, i64) -> i64
b0(v0: i32, v1: i64):
  v2 = iconst.i32 0
  v3 = iconst.i32 1
  v4 = iconst.i64 98
  v5 = iconst.i64 99
  v6 = iconst.i64 0
  v7 = zext.i64 v0
  v8 = icmp.uge v7, v1
  br v8, b4, b1
b1:
  v9 = icmp.ne v0, v2
  br v9, b2, b6
b2:
  v10 = sub.i32 v0, v3
  v11 = zext.i64 v10
  v12 = icmp.uge v11, v1
  br v12, b5, b3
b3:
  ret v11
b4: cold
  ret v4
b5: cold
  ret v5
b6:
  ret v6
fn @tail
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 99
  v4 = icmp.ule v1, v0
  br v4, b1, b3
b1:
  v5 = sub.i64 v0, v1
  v6 = icmp.ugt v5, v0
  br v6, b2, b4(v5)
b2: cold
  ret v3
b3:
  ret v2
b4(v7: i64):
  ret v7
fn @suffix_le
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 99
  v4 = icmp.ule v1, v0
  br v4, b1, b3
b1:
  v5 = sub.i64 v0, v1
  v6 = icmp.eq v5, v2
  br v6, b2, b3
b2: cold
  ret v3
b3:
  ret v2
fn @mask_n
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 99
  v4 = icmp.eq v0, v2
  br v4, b3, b1
b1:
  v5 = and.i64 v1, v0
  v6 = icmp.uge v5, v0
  br v6, b2, b4(v5)
b2: cold
  ret v3
b3:
  ret v2
b4(v7: i64):
  ret v7
fn @half_2
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1000
  v2 = iconst.i64 1
  v3 = iconst.i64 2
  v4 = iconst.i64 99
  v5 = iconst.i64 0
  v6 = icmp.ult v0, v1
  br v6, b1, b3
b1:
  v7 = add.i64 v0, v3
  v8 = lshr.i64 v7, v2
  v9 = icmp.ugt v8, v0
  br v9, b2, b4(v8)
b2: cold
  ret v4
b3:
  ret v5
b4(v10: i64):
  ret v10
fn @zext_any
  sig (i32, i64) -> i64
b0(v0: i32, v1: i64):
  v2 = iconst.i32 1
  v3 = iconst.i64 98
  v4 = iconst.i64 99
  v5 = zext.i64 v0
  v6 = icmp.uge v5, v1
  br v6, b3, b1
b1:
  v7 = sub.i32 v0, v2
  v8 = zext.i64 v7
  v9 = icmp.uge v8, v1
  br v9, b4, b2
b2:
  ret v8
b3: cold
  ret v3
b4: cold
  ret v4
fn @tail_any
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 99
  v3 = sub.i64 v0, v1
  v4 = icmp.ugt v3, v0
  br v4, b1, b2(v3)
b1: cold
  ret v2
b2(v5: i64):
  ret v5
fn @halfnz
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = iconst.i64 0
  v3 = iconst.i64 99
  v4 = lshr.i64 v0, v1
  v5 = icmp.eq v4, v2
  br v5, b3, b1
b1:
  v6 = sub.i64 v0, v1
  v7 = icmp.uge v6, v0
  br v7, b2, b4
b2: cold
  ret v3
b3:
  ret v2
b4:
  v8 = sub.i64 v4, v1
  v9 = icmp.uge v8, v0
  br v9, b2, b5
b5:
  v10 = add.i64 v6, v8
  ret v10
fn @halfnz_any
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = iconst.i64 99
  v3 = sub.i64 v0, v1
  v4 = icmp.uge v3, v0
  br v4, b1, b2
b1: cold
  ret v2
b2:
  ret v3
fn @trunc
  sig (i64, i32) -> i64
b0(v0: i64, v1: i32):
  v2 = iconst.i64 0
  v3 = iconst.i64 99
  v4 = trunc.i32 v0
  v5 = icmp.ult v1, v4
  br v5, b1, b3
b1:
  v6 = zext.i64 v1
  v7 = icmp.uge v6, v0
  br v7, b2, b4
b2: cold
  ret v3
b3:
  ret v2
b4:
  ret v6
fn @trunc_other
  sig (i64, i32, i64) -> i64
b0(v0: i64, v1: i32, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 99
  v5 = trunc.i32 v0
  v6 = icmp.ult v1, v5
  br v6, b1, b3
b1:
  v7 = zext.i64 v1
  v8 = icmp.uge v7, v2
  br v8, b2, b4
b2: cold
  ret v4
b3:
  ret v3
b4:
  ret v7
)",
    );
    // `i / 2 != 0` makes `i` at least 1, and `(i >> 1) - 1` is below `i` (`halfnz`); `zext(i) <u len` where
    // `i <u trunc(len)` (`trunc`). Near misses: no `i / 2 != 0` (`halfnz_any`), another bound (`trunc_other`).
    for name in ["suffix", "prefix", "mask", "half", "zext", "tail", "halfnz", "trunc"] {
        let t = text_of(&a, name);
        assert(!t.contains("99"), t.as_str());
    }
    for name in ["suffix_le", "mask_n", "half_2", "zext_any", "tail_any", "halfnz_any", "trunc_other"] {
        let t = text_of(&a, name);
        assert(t.contains("99"), t.as_str());
    }
    let s: []u64 = [5, 2];
    same_result(&b, &a, "suffix", s, 0);
    let s63: []u64 = [6, 3];
    same_result(&b, &a, "mask", s63, 1);
    same_result(&b, &a, "tail", s, 3);
    let s5: []u64 = [5, 5];
    same_result(&b, &a, "suffix_le", s5, 99);
    same_result(&b, &a, "mask_n", s63, 2);
    let n: []u64 = [7];
    same_result(&b, &a, "prefix", n, 7);
    same_result(&b, &a, "half", n, 4);
    let z: []u64 = [0];
    same_result(&b, &a, "half_2", z, 99);
    let a39: []u64 = [3, 9];
    same_result(&b, &a, "zext", a39, 2);
    let a09: []u64 = [0, 9];
    same_result(&b, &a, "zext_any", a09, 99);
    let a25: []u64 = [2, 5];
    same_result(&b, &a, "tail_any", a25, 99);
    let h6: []u64 = [6];
    same_result(&b, &a, "halfnz", h6, 7);
    let t53: []u64 = [5, 3];
    same_result(&b, &a, "trunc", t53, 3);
}

// `i + 3 <u n` where `i <u n & -4` and `i` counts from 0 by 4: both are multiples of 4, so `i` is at most
// `(n & -4) - 4` and the test folds (`low_zeros`). A counter by 2, or a bound rounded to a multiple of 2,
// can pass `n`, and the test stays.
@test
fn a_stride_below_a_bound_of_its_multiple_stays_below_it() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @by4 fn global
sym @by2 fn global
sym @mask2 fn global
fn @by4
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 -4
  v2 = iconst.i64 4
  v3 = iconst.i64 3
  v4 = iconst.i64 0
  v5 = iconst.i64 99
  v6 = and.i64 v0, v1
  jmp b1(v4)
b1(v7: i64):
  v8 = icmp.ult v7, v6
  br v8, b2, b4
b2:
  v9 = add.i64 v7, v3
  v10 = icmp.uge v9, v0
  br v10, b3, b5
b3: cold
  ret v5
b4:
  ret v7
b5:
  v11 = add.i64 v7, v2
  jmp b1(v11)
fn @by2
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 -4
  v2 = iconst.i64 2
  v3 = iconst.i64 3
  v4 = iconst.i64 0
  v5 = iconst.i64 99
  v6 = and.i64 v0, v1
  jmp b1(v4)
b1(v7: i64):
  v8 = icmp.ult v7, v6
  br v8, b2, b4
b2:
  v9 = add.i64 v7, v3
  v10 = icmp.uge v9, v0
  br v10, b3, b5
b3: cold
  ret v5
b4:
  ret v7
b5:
  v11 = add.i64 v7, v2
  jmp b1(v11)
fn @mask2
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 -2
  v2 = iconst.i64 4
  v3 = iconst.i64 3
  v4 = iconst.i64 0
  v5 = iconst.i64 99
  v6 = and.i64 v0, v1
  jmp b1(v4)
b1(v7: i64):
  v8 = icmp.ult v7, v6
  br v8, b2, b4
b2:
  v9 = add.i64 v7, v3
  v10 = icmp.uge v9, v0
  br v10, b3, b5
b3: cold
  ret v5
b4:
  ret v7
b5:
  v11 = add.i64 v7, v2
  jmp b1(v11)
)",
    );
    let f = text_of(&a, "by4");
    assert(!f.contains("99"), f.as_str());
    let t = text_of(&a, "by2");
    assert(t.contains("99"), t.as_str());
    let m = text_of(&a, "mask2");
    assert(m.contains("99"), m.as_str());
    let n9: []u64 = [9];
    same_result(&b, &a, "by4", n9, 8);
    same_result(&b, &a, "by2", n9, 99);
    let n10: []u64 = [10];
    same_result(&b, &a, "mask2", n10, 99);
    same_result(&b, &a, "by4", n10, 8);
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

// A value's bits read as another type and back are the value.
@test
fn a_bitcast_round_trip_is_the_value() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (f64) -> f64
b0(v0: f64):
  v1 = bitcast.i64 v0
  v2 = bitcast.f64 v1
  ret v2
)",
    );
    let t = text_of(&a, "f");
    assert(!t.contains("bitcast"), t.as_str());
    let x: []u64 = [0x4009_21FB_5444_2D18];
    same_result(&b, &a, "f", x, 0x4009_21FB_5444_2D18);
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

// Four stores to consecutive addresses of sums of loads from consecutive addresses become one vector
// store of one vector sum of two vector loads (`lir::slp`).
@test
fn consecutive_stores_of_sums_become_vectors() {
    let (b, a) = optimized_with(
        M"(lir ptr 8
sym @f fn global noinline
sym @top fn global
fn @f
  sig (ptr, ptr) -> i32
b0(v0: ptr, v1: ptr):
  v2 = load.i32 v1 align 2
  v3 = load.i32 v1+4 align 2
  v4 = load.i32 v1+8 align 2
  v5 = load.i32 v1+12 align 2
  v6 = load.i32 v1+16 align 2
  v7 = load.i32 v1+20 align 2
  v8 = load.i32 v1+24 align 2
  v9 = load.i32 v1+28 align 2
  v10 = add.i32 v2, v6
  v11 = add.i32 v3, v7
  v12 = add.i32 v4, v8
  v13 = add.i32 v5, v9
  store v10, v0 align 2
  store v11, v0+4 align 2
  store v12, v0+8 align 2
  store v13, v0+12 align 2
  v14 = load.i32 v0+8 align 2
  ret v14
fn @top
  sig (i32) -> i32
  slot s0 size 32 align 4
  slot s1 size 16 align 4
b0(v0: i32):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i32 1
  v4 = add.i32 v0, v3
  store v0, v1+8 align 2
  store v4, v1+24 align 2
  v5 = call.i32 @f(v2, v1) : (ptr, ptr) -> i32
  ret v5
)",
        0,
        false,
        4,
    );
    let t = text_of(&a, "f");
    assert(count_of(&t, "add.v4i32") == 1 && count_of(&t, "load.v4i32") == 2 && count_of(&t, "store ") == 1, t.as_str());
    let x: []u64 = [20];
    same_result(&b, &a, "top", x, 41);
}

// A slot stored as vectors and read as the pairs across their halves (8 bytes in) is promoted: a pair
// is one vector's lane 1 and the next one's lane 0 (`lir::promote`), one `shuffle` once packed.
@test
fn a_vector_load_across_two_vector_fields_is_promoted() {
    let (b, a) = optimized_with(
        M"(lir ptr 8
sym @f fn global noinline
sym @top fn global
fn @f
  sig (ptr, ptr) -> i64
  slot s0 size 48 align 4
b0(v0: ptr, v1: ptr):
  v2 = load.v2i64 v1 align 3
  v3 = load.v2i64 v1+16 align 3
  v4 = slotaddr s0
  v5 = add.v2i64 v2, v3
  v6 = sub.v2i64 v3, v2
  v7 = xor.v2i64 v3, v2
  store v5, v4 align 3
  store v6, v4+16 align 3
  store v7, v4+32 align 3
  v8 = load.v2i64 v4+8 align 3
  v9 = load.v2i64 v4+24 align 3
  v10 = xor.v2i64 v8, v2
  v11 = add.v2i64 v9, v3
  store v10, v0 align 3
  store v11, v0+16 align 3
  v12 = load.i64 v0+8 align 3
  ret v12
fn @top
  sig (i64) -> i64
  slot s0 size 32 align 4
  slot s1 size 32 align 4
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 5
  v4 = mul.i64 v0, v3
  v5 = add.i64 v0, v3
  v6 = sub.i64 v4, v0
  store v0, v1 align 3
  store v4, v1+8 align 3
  store v5, v1+16 align 3
  store v6, v1+24 align 3
  v7 = call.i64 @f(v2, v1) : (ptr, ptr) -> i64
  v8 = load.i64 v2 align 3
  v9 = xor.i64 v7, v8
  ret v9
)",
        0,
        false,
        4,
    );
    let t = text_of(&a, "f");
    assert(!t.contains("slot") && !t.contains("vinsert") && t.contains("vop.shuffle"), t.as_str());
    let x: []u64 = [20];
    let mut e = leval::Eval::new(&b);
    let r = e.run(b.find_symbol("top"), x);
    same_result(&b, &a, "top", x, r.value);
}

// Scalars inserted into every lane of a vector pack (`lir::slp`'s insert seeds): sums of two vectors'
// lanes, lane by lane, are their vector sum; lanes taken across two vectors are their `shuffle`; secret
// marks on each lane are one on the vector. No insert is left.
@test
fn inserts_of_lane_operations_become_vector_operations() {
    let (b, a) = optimized_with(
        M"(lir ptr 8
sym @f fn global noinline
sym @top fn global
fn @f
  sig (ptr, ptr) -> i64
b0(v0: ptr, v1: ptr):
  v2 = load.v2i64 v1 align 3
  v3 = load.v2i64 v1+16 align 3
  v4 = add.v2i64 v2, v3
  v5 = xor.v2i64 v2, v3
  v6 = vextract.0.i64 v4
  v7 = vextract.1.i64 v4
  v8 = vextract.0.i64 v5
  v9 = vextract.1.i64 v5
  v10 = add.i64 v6, v8
  v11 = add.i64 v7, v9
  v12 = wconst.v2i64 0x0, 0x0
  v13 = vinsert.0.v2i64 v12, v10
  v14 = vinsert.1.v2i64 v13, v11
  store v14, v0 align 3
  v15 = vinsert.0.v2i64 v12, v7
  v16 = vinsert.1.v2i64 v15, v8
  store v16, v0+16 align 3
  v17 = secret.i64 v6
  v18 = secret.i64 v7
  v19 = vinsert.0.v2i64 v12, v17
  v20 = vinsert.1.v2i64 v19, v18
  v21 = xor.v2i64 v20, v5
  store v21, v0+32 align 3
  v22 = load.i64 v0+40 align 3
  ret v22
fn @top
  sig (i64) -> i64
  slot s0 size 32 align 4
  slot s1 size 48 align 4
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 3
  v4 = mul.i64 v0, v3
  v5 = add.i64 v0, v3
  v6 = sub.i64 v4, v0
  store v0, v1 align 3
  store v4, v1+8 align 3
  store v5, v1+16 align 3
  store v6, v1+24 align 3
  v7 = call.i64 @f(v2, v1) : (ptr, ptr) -> i64
  v8 = load.i64 v2 align 3
  v9 = load.i64 v2+16 align 3
  v10 = load.i64 v2+24 align 3
  v11 = xor.i64 v7, v8
  v12 = add.i64 v11, v9
  v13 = sub.i64 v12, v10
  ret v13
)",
        0,
        false,
        4,
    );
    let t = text_of(&a, "f");
    assert(
        !t.contains("vinsert") && count_of(&t, "add.v2i64") == 2 && t.contains("vop.shuffle") && t.contains(
            "secret.v2i64",
        ),
        t.as_str(),
    );
    let x: []u64 = [20];
    let mut e = leval::Eval::new(&b);
    let r = e.run(b.find_symbol("top"), x);
    same_result(&b, &a, "top", x, r.value);
}

// A loop's carried scalars inserted into a vector each round, and passed back as that round's result's
// lanes, are one vector parameter (`lir::slp`: the inserts' pack is the block's parameters, the back edge's
// arguments the result's lanes, the entry's a gather).
@test
fn carried_lanes_of_a_vector_become_a_vector_parameter() {
    let (b, a) = optimized_with(
        M"(lir ptr 8
sym @g fn global
fn @g
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v0, v1, v3)
b1(v5: i64, v6: i64, v7: i64):
  v8 = wconst.v2i64 0x0, 0x0
  v9 = vinsert.0.v2i64 v8, v5
  v10 = vinsert.1.v2i64 v9, v6
  v11 = add.v2i64 v10, v10
  v12 = xor.v2i64 v11, v10
  v13 = vextract.0.i64 v12
  v14 = vextract.1.i64 v12
  v15 = add.i64 v7, v4
  v16 = icmp.ult v15, v2
  br v16, b1(v13, v14, v15), b2
b2:
  v17 = xor.i64 v13, v14
  ret v17
)",
        0,
        false,
        4,
    );
    let t = text_of(&a, "g");
    // The entry's arguments gather into the vector (splat + insert there), the loop's lanes none.
    assert(
        count_of(&t, "vinsert") == 1 && t.contains("splat.v2i64") && t.contains(": v2i64, ") && !t.contains(
            "b1(v8: i64",
        ),
        t.as_str(),
    );
    let x: []u64 = [3, 5, 9];
    let mut e = leval::Eval::new(&b);
    let r = e.run(b.find_symbol("g"), x);
    same_result(&b, &a, "g", x, r.value);
}

// The field-wise sum `o.x = a.x + b.x; o.y = a.y + b.y; ..` loads each lane between the stores: an
// exclusive referent's stores and read-only referents' loads touch different bytes (`Slp::apart`), so
// they pack as one vector store of a sum of two vector loads. Without the references' classes `o` may be
// `a` moved by a lane, and the stores and loads keep their order: `top2` passes such pointers.
@test
fn field_wise_sums_pack_across_the_loads_between_their_stores() {
    let body = M"(b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.i32 v1 align 2
  v4 = load.i32 v2 align 2
  v5 = add.i32 v3, v4
  store v5, v0 align 2
  v6 = load.i32 v1+4 align 2
  v7 = load.i32 v2+4 align 2
  v8 = add.i32 v6, v7
  store v8, v0+4 align 2
  v9 = load.i32 v1+8 align 2
  v10 = load.i32 v2+8 align 2
  v11 = add.i32 v9, v10
  store v11, v0+8 align 2
  v12 = load.i32 v1+12 align 2
  v13 = load.i32 v2+12 align 2
  v14 = add.i32 v12, v13
  store v14, v0+12 align 2
  ret
)";
    let tops = M"(fn @top
  sig (i32) -> i32
  slot s0 size 16 align 4
  slot s1 size 16 align 4
  slot s2 size 16 align 4
b0(v0: i32):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = iconst.i32 3
  v5 = add.i32 v0, v4
  store v0, v2 align 2
  store v5, v2+4 align 2
  store v0, v2+8 align 2
  store v5, v2+12 align 2
  store v5, v3 align 2
  store v5, v3+4 align 2
  store v0, v3+8 align 2
  store v0, v3+12 align 2
  call @f(v1, v2, v3) : (ptr, ptr, ptr) -> void
  v6 = load.i32 v1+4 align 2
  v7 = load.i32 v1+8 align 2
  v8 = add.i32 v6, v7
  ret v8
fn @top2
  sig (i32) -> i32
  slot s0 size 32 align 4
b0(v0: i32):
  v1 = slotaddr s0
  v2 = ptradd v1+4
  store v0, v1 align 2
  store v0, v1+4 align 2
  store v0, v1+8 align 2
  store v0, v1+12 align 2
  store v0, v1+16 align 2
  call @f(v2, v1, v1) : (ptr, ptr, ptr) -> void
  v3 = load.i32 v1+16 align 2
  ret v3
)";
    let head = "lir ptr 8\nsym @f fn global noinline\nsym @top fn global\nsym @top2 fn global\nfn @f\n  sig (ptr, ptr, ptr) -> void\n";
    let refs = format("{}  ref p0 16 noalias\n  ref p1 16 readonly\n  ref p2 16 readonly\n{}{}", head, body, tops);
    let (b, a) = optimized_with(&refs, 0, false, 4);
    let t = text_of(&a, "f");
    assert(count_of(&t, "add.v4i32") == 1 && count_of(&t, "load.v4i32") == 2 && count_of(&t, "store ") == 1, t.as_str());
    let x: []u64 = [20];
    same_result(&b, &a, "top", x, 86);
    // Each lane doubles the lane before it, which the store before wrote: 20 << 4.
    let plain = format("{}{}{}", head, body, tops);
    let (b2, a2) = optimized_with(&plain, 0, false, 4);
    let t2 = text_of(&a2, "f");
    assert(!t2.contains("v4i32"), t2.as_str());
    same_result(&b2, &a2, "top2", x, 320);
}

// Stores written from the highest address down pack as one group (`Slp::store_seeds` takes a group's
// stores in any order), and lanes that are a vector's in reverse order take that vector with its lanes
// moved (`PK_PERM`, a `swizzle` the backends do in registers): one vector store of a sum of a reversed
// vector load and a vector load.
@test
fn stores_in_any_order_and_reversed_lanes_pack() {
    let (b, a) = optimized_with(
        M"(lir ptr 8
sym @f fn global noinline
sym @top fn global
fn @f
  sig (ptr, ptr, ptr) -> void
  ref p0 16 noalias
  ref p1 16 readonly
  ref p2 16 readonly
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.i32 v1 align 2
  v4 = load.i32 v2+12 align 2
  v5 = add.i32 v3, v4
  store v5, v0+12 align 2
  v6 = load.i32 v1+4 align 2
  v7 = load.i32 v2+8 align 2
  v8 = add.i32 v6, v7
  store v8, v0+8 align 2
  v9 = load.i32 v1+8 align 2
  v10 = load.i32 v2+4 align 2
  v11 = add.i32 v9, v10
  store v11, v0+4 align 2
  v12 = load.i32 v1+12 align 2
  v13 = load.i32 v2 align 2
  v14 = add.i32 v12, v13
  store v14, v0 align 2
  ret
fn @top
  sig (i32) -> i32
  slot s0 size 16 align 4
  slot s1 size 16 align 4
  slot s2 size 16 align 4
b0(v0: i32):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = iconst.i32 1
  v5 = iconst.i32 10
  v6 = iconst.i32 0
  v7 = iconst.i32 20
  v8 = iconst.i32 30
  v9 = add.i32 v0, v4
  v10 = add.i32 v9, v4
  v11 = add.i32 v10, v4
  store v0, v2 align 2
  store v9, v2+4 align 2
  store v10, v2+8 align 2
  store v11, v2+12 align 2
  store v6, v3 align 2
  store v5, v3+4 align 2
  store v7, v3+8 align 2
  store v8, v3+12 align 2
  call @f(v1, v2, v3) : (ptr, ptr, ptr) -> void
  v12 = load.i32 v1+4 align 2
  v13 = load.i32 v1+12 align 2
  v14 = load.i32 v1 align 2
  v15 = mul.i32 v14, v5
  v16 = add.i32 v12, v13
  v17 = add.i32 v16, v15
  ret v17
)",
        0,
        false,
        4,
    );
    let t = text_of(&a, "f");
    assert(count_of(&t, "add.v4i32") == 1 && count_of(&t, "swizzle") == 1 && count_of(&t, "store ") == 1, t.as_str());
    // o = [x + 3, x + 12, x + 21, x + 30]: (x + 12) + (x + 30) + 10 * (x + 3).
    let x: []u64 = [5];
    same_result(&b, &a, "top", x, 132);
}

// A load of a stored lane's bytes between a group's stores reads that lane's new value and the next
// lane's old one: the stores do not move past it to the group's last (`Slp::group_last`), and stay
// scalar.
@test
fn a_load_between_a_groups_stores_keeps_them_in_place() {
    let (b, a) = optimized_with(
        M"(lir ptr 8
sym @g fn global noinline
sym @top fn global
fn @g
  sig (ptr, ptr) -> i64
  ref p0 16 noalias
  ref p1 16 readonly
b0(v0: ptr, v1: ptr):
  v2 = iconst.i32 1
  v3 = iconst.i32 2
  v4 = iconst.i32 3
  v5 = iconst.i32 4
  v6 = load.i32 v1+12 align 2
  v7 = add.i32 v6, v5
  store v7, v0+12 align 2
  v8 = load.i32 v1 align 2
  v9 = add.i32 v8, v2
  store v9, v0 align 2
  v10 = load.i64 v0 align 2
  v11 = load.i32 v1+8 align 2
  v12 = add.i32 v11, v4
  store v12, v0+8 align 2
  v13 = load.i32 v1+4 align 2
  v14 = add.i32 v13, v3
  store v14, v0+4 align 2
  ret v10
fn @top
  sig (i32) -> i64
  slot s0 size 16 align 4
  slot s1 size 16 align 4
b0(v0: i32):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i32 0
  store v3, v1 align 2
  store v3, v1+4 align 2
  store v0, v2 align 2
  store v0, v2+4 align 2
  store v0, v2+8 align 2
  store v0, v2+12 align 2
  v4 = call.i64 @g(v1, v2) : (ptr, ptr) -> i64
  ret v4
)",
        0,
        false,
        4,
    );
    let t = text_of(&a, "g");
    assert(count_of(&t, "store ") == 4 && !t.contains("v4i32"), t.as_str());
    // The load reads lane 0 as x + 1 and lane 1 as 0.
    let x: []u64 = [6];
    same_result(&b, &a, "top", x, 7);
}

// A sum of terms past a multiple of the lanes packs the multiple: six loads, a vector of four reduced, the
// two others added to it (`Slp::red_seeds`, `rrest`); the same sum.
@test
fn a_sum_past_a_multiple_of_the_lanes_packs_the_multiple() {
    let (b, a) = optimized_with(
        M"(lir ptr 8
sym @f fn global noinline
sym @top fn global
fn @f
  sig (ptr) -> i32
  ref p0 24 readonly
b0(v0: ptr):
  v1 = load.i32 v0 align 2
  v2 = load.i32 v0+4 align 2
  v3 = load.i32 v0+8 align 2
  v4 = load.i32 v0+12 align 2
  v5 = load.i32 v0+16 align 2
  v6 = load.i32 v0+20 align 2
  v7 = add.i32 v1, v2
  v8 = add.i32 v7, v3
  v9 = add.i32 v8, v4
  v10 = add.i32 v9, v5
  v11 = add.i32 v10, v6
  ret v11
fn @top
  sig (i32) -> i32
  slot s0 size 24 align 4
b0(v0: i32):
  v1 = slotaddr s0
  v2 = iconst.i32 10
  v3 = iconst.i32 200
  store v0, v1 align 2
  store v2, v1+4 align 2
  store v3, v1+8 align 2
  store v0, v1+12 align 2
  store v2, v1+16 align 2
  store v3, v1+20 align 2
  v4 = call.i32 @f(v1) : (ptr) -> i32
  ret v4
)",
        0,
        false,
        4,
    );
    let t = text_of(&a, "f");
    assert(
        count_of(&t, "load.v4i32") == 1 && count_of(&t, "reduce_add") == 1 && count_of(&t, "= add.i32") == 2,
        t.as_str(),
    );
    // x = 3: 2 * (3 + 10 + 200).
    let x: []u64 = [3];
    same_result(&b, &a, "top", x, 426);
}

// Lanes another pack holds rotated, or its low half's lanes twice each, are that pack's vector moved in
// registers (`perm_lane`): a `shuffle` of the vector with itself from lane 1 (arm64 EXT, x86-64 PALIGNR:
// `lv::lane_slide`), an interleave of the vector with itself.
@test
fn rotated_and_doubled_lanes_move_in_registers() {
    let (b, a) = optimized_with(
        M"(lir ptr 8
sym @f fn global noinline
sym @top fn global
fn @f
  sig (ptr, ptr, ptr, ptr) -> void
  ref p0 16 noalias
  ref p1 16 noalias
  ref p2 16 readonly
  ref p3 16 readonly
b0(v0: ptr, v1: ptr, v2: ptr, v3: ptr):
  v4 = load.i32 v2 align 2
  v5 = load.i32 v2+4 align 2
  v6 = load.i32 v2+8 align 2
  v7 = load.i32 v2+12 align 2
  v8 = load.i32 v3 align 2
  v9 = load.i32 v3+4 align 2
  v10 = load.i32 v3+8 align 2
  v11 = load.i32 v3+12 align 2
  v12 = add.i32 v4, v8
  v13 = add.i32 v5, v9
  v14 = add.i32 v6, v10
  v15 = add.i32 v7, v11
  store v12, v1 align 2
  store v13, v1+4 align 2
  store v14, v1+8 align 2
  store v15, v1+12 align 2
  v16 = xor.i32 v5, v12
  v17 = xor.i32 v6, v12
  v18 = xor.i32 v7, v13
  v19 = xor.i32 v4, v13
  store v16, v0 align 2
  store v17, v0+4 align 2
  store v18, v0+8 align 2
  store v19, v0+12 align 2
  ret
fn @top
  sig (i32) -> i32
  slot s0 size 16 align 4
  slot s1 size 16 align 4
  slot s2 size 16 align 4
  slot s3 size 16 align 4
b0(v0: i32):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = slotaddr s3
  v5 = iconst.i32 1
  v6 = iconst.i32 6
  v7 = iconst.i32 40
  store v0, v3 align 2
  store v5, v3+4 align 2
  store v6, v3+8 align 2
  store v7, v3+12 align 2
  store v7, v4 align 2
  store v6, v4+4 align 2
  store v5, v4+8 align 2
  store v0, v4+12 align 2
  call @f(v1, v2, v3, v4) : (ptr, ptr, ptr, ptr) -> void
  v8 = load.i32 v1 align 2
  v9 = load.i32 v1+4 align 2
  v10 = load.i32 v1+8 align 2
  v11 = load.i32 v1+12 align 2
  v12 = add.i32 v8, v9
  v13 = add.i32 v12, v10
  v14 = add.i32 v13, v11
  ret v14
)",
        0,
        false,
        4,
    );
    let t = text_of(&a, "f");
    assert(
        count_of(&t, "shuffle.v4i32") == 1 && count_of(&t, "vziplo") == 1 && count_of(&t, "xor.v4i32") == 1 && count_of(
            &t,
            "xor.i32",
        ) == 0,
        t.as_str(),
    );
    // x = 2: t = [42, 7, 7, 42]; o = [1 ^ 42, 6 ^ 42, 40 ^ 7, 2 ^ 7] = [43, 44, 47, 5].
    let x: []u64 = [2];
    same_result(&b, &a, "top", x, 139);
}

// Four values stored and summed with weights: the sum's packs hold them, and the store group, which the
// sum's reads alone kept scalar before it, then stores their vector (`Slp::plan` tries the stores again
// after the sums): one vector `xor`, one vector store, no scalar `xor`.
@test
fn values_a_sum_packs_are_stored_from_its_vector() {
    let (b, a) = optimized_with(
        M"(lir ptr 8
sym @f fn global noinline
sym @top fn global
fn @f
  sig (ptr, ptr, ptr) -> i32
  ref p0 16 noalias
  ref p1 16 readonly
  ref p2 16 readonly
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = iconst.i32 3
  v4 = iconst.i32 5
  v5 = iconst.i32 7
  v6 = iconst.i32 11
  v7 = load.i32 v1 align 2
  v8 = load.i32 v2 align 2
  v9 = xor.i32 v7, v8
  v10 = load.i32 v1+4 align 2
  v11 = load.i32 v2+4 align 2
  v12 = xor.i32 v10, v11
  v13 = load.i32 v1+8 align 2
  v14 = load.i32 v2+8 align 2
  v15 = xor.i32 v13, v14
  v16 = load.i32 v1+12 align 2
  v17 = load.i32 v2+12 align 2
  v18 = xor.i32 v16, v17
  store v9, v0 align 2
  store v12, v0+4 align 2
  store v15, v0+8 align 2
  store v18, v0+12 align 2
  v19 = mul.i32 v9, v3
  v20 = mul.i32 v12, v4
  v21 = add.i32 v19, v20
  v22 = mul.i32 v15, v5
  v23 = add.i32 v21, v22
  v24 = mul.i32 v18, v6
  v25 = add.i32 v23, v24
  ret v25
fn @top
  sig (i32) -> i32
  slot s0 size 16 align 4
  slot s1 size 16 align 4
  slot s2 size 16 align 4
b0(v0: i32):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = iconst.i32 1
  v5 = iconst.i32 6
  store v0, v2 align 2
  store v4, v2+4 align 2
  store v0, v2+8 align 2
  store v4, v2+12 align 2
  store v5, v3 align 2
  store v5, v3+4 align 2
  store v4, v3+8 align 2
  store v0, v3+12 align 2
  v6 = call.i32 @f(v1, v2, v3) : (ptr, ptr, ptr) -> i32
  v7 = load.i32 v1+12 align 2
  v8 = add.i32 v6, v7
  ret v8
)",
        0,
        false,
        4,
    );
    let t = text_of(&a, "f");
    assert(count_of(&t, "xor.v4i32") == 1 && count_of(&t, "xor.i32") == 0 && count_of(&t, "store ") == 1, t.as_str());
    // x = 2: lanes [4, 7, 3, 3]; 12 + 35 + 21 + 33 = 101, then lane 3.
    let x: []u64 = [2];
    same_result(&b, &a, "top", x, 104);
}

// Each seed's packs count by themselves (`Slp::pays`): four stores of products of parameters gather all
// their lanes, which costs more than they save, and stay scalar; the four stores of sums of loads beside
// them still pack. A lane another instruction reads too keeps its scalar and saves nothing.
@test
fn a_seed_that_gathers_does_not_keep_another_from_packing() {
    let (b, a) = optimized_with(
        M"(lir ptr 8
sym @f fn global noinline
sym @top fn global
fn @f
  sig (ptr, ptr, i32, i32, i32, i32, i32, i32, i32, i32) -> i32
  ref p0 32 noalias
  ref p1 32 readonly
b0(v0: ptr, v1: ptr, v2: i32, v3: i32, v4: i32, v5: i32, v6: i32, v7: i32, v8: i32, v9: i32):
  v10 = load.i32 v1 align 2
  v11 = load.i32 v1+4 align 2
  v12 = load.i32 v1+8 align 2
  v13 = load.i32 v1+12 align 2
  v14 = load.i32 v1+16 align 2
  v15 = load.i32 v1+20 align 2
  v16 = load.i32 v1+24 align 2
  v17 = load.i32 v1+28 align 2
  v18 = add.i32 v10, v14
  v19 = add.i32 v11, v15
  v20 = add.i32 v12, v16
  v21 = add.i32 v13, v17
  store v18, v0 align 2
  store v19, v0+4 align 2
  store v20, v0+8 align 2
  store v21, v0+12 align 2
  v22 = mul.i32 v2, v6
  v23 = mul.i32 v3, v7
  v24 = mul.i32 v4, v8
  v25 = mul.i32 v5, v9
  store v22, v0+16 align 2
  store v23, v0+20 align 2
  store v24, v0+24 align 2
  store v25, v0+28 align 2
  ret v22
fn @top
  sig (i32) -> i32
  slot s0 size 32 align 4
  slot s1 size 32 align 4
b0(v0: i32):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i32 2
  store v0, v2 align 2
  store v0, v2+4 align 2
  store v0, v2+8 align 2
  store v0, v2+12 align 2
  store v3, v2+16 align 2
  store v3, v2+20 align 2
  store v3, v2+24 align 2
  store v3, v2+28 align 2
  v4 = call.i32 @f(v1, v2, v0, v0, v0, v0, v3, v3, v3, v3) : (ptr, ptr, i32, i32, i32, i32, i32, i32, i32, i32) -> i32
  v5 = load.i32 v1+4 align 2
  v6 = load.i32 v1+28 align 2
  v7 = add.i32 v5, v6
  v8 = add.i32 v7, v4
  ret v8
)",
        0,
        false,
        4,
    );
    let t = text_of(&a, "f");
    assert(count_of(&t, "add.v4i32") == 1 && count_of(&t, "mul.i32") == 4 && count_of(&t, "store ") == 5, t.as_str());
    let x: []u64 = [10];
    same_result(&b, &a, "top", x, 52);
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

// A loop's carried values whose start values are loads from consecutive addresses stay one vector across
// the back edge; the stores after the loop become one.
@test
fn a_loops_carried_values_pack_into_a_vector() {
    let (b, a) = optimized_with(
        M"(lir ptr 8
sym @f fn global noinline
sym @top fn global
fn @f
  sig (ptr, ptr, i32) -> void
b0(v0: ptr, v1: ptr, v2: i32):
  v3 = load.i32 v0 align 2
  v4 = load.i32 v0+4 align 2
  v5 = load.i32 v0+8 align 2
  v6 = load.i32 v0+12 align 2
  v7 = load.i32 v1 align 2
  v8 = load.i32 v1+4 align 2
  v9 = load.i32 v1+8 align 2
  v10 = load.i32 v1+12 align 2
  v11 = iconst.i32 0
  v12 = iconst.i32 1
  jmp b1(v3, v4, v5, v6, v11)
b1(v13: i32, v14: i32, v15: i32, v16: i32, v17: i32):
  v18 = add.i32 v13, v7
  v19 = add.i32 v14, v8
  v20 = add.i32 v15, v9
  v21 = add.i32 v16, v10
  v22 = add.i32 v17, v12
  v23 = icmp.slt v22, v2
  br v23, b1(v18, v19, v20, v21, v22), b2
b2:
  store v18, v0 align 2
  store v19, v0+4 align 2
  store v20, v0+8 align 2
  store v21, v0+12 align 2
  ret
fn @top
  sig (i32) -> i32
  slot s0 size 16 align 4
  slot s1 size 16 align 4
b0(v0: i32):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i32 3
  store v0, v1+4 align 2
  store v0, v2+4 align 2
  call @f(v1, v2, v3) : (ptr, ptr, i32) -> void
  v4 = load.i32 v1+4 align 2
  ret v4
)",
        0,
        false,
        4,
    );
    let t = text_of(&a, "f");
    assert(count_of(&t, "add.v4i32") == 1 && count_of(&t, ": v4i32") == 1 && count_of(&t, "store ") == 1, t.as_str());
    let x: []u64 = [10];
    same_result(&b, &a, "top", x, 40);
}

// Two sums of unrelated values stored side by side stay scalar: gathering their operands costs more than
// the one addition and store the vectors save.
@test
fn a_pack_that_gathers_its_operands_stays_scalar() {
    let (_, a) = optimized_with(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (ptr, i64, i64, i64, i64) -> void
b0(v0: ptr, v1: i64, v2: i64, v3: i64, v4: i64):
  v5 = add.i64 v1, v2
  v6 = add.i64 v3, v4
  store v5, v0 align 3
  store v6, v0+8 align 3
  ret
)",
        0,
        false,
        4,
    );
    let t = text_of(&a, "f");
    assert(!t.contains("v2i64") && count_of(&t, "store ") == 2, t.as_str());
}

// A comparison with its constant first reads with the constant second (unsigned `0 < x` is `x != 0`); a
// shift left and right by one constant (either order) is a mask.
@test
fn compares_put_constants_second_and_shift_pairs_mask() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.ult v2, v0
  v4 = iconst.i64 8
  v5 = shl.i64 v1, v4
  v6 = lshr.i64 v5, v4
  v7 = lshr.i64 v1, v4
  v8 = shl.i64 v7, v4
  v9 = add.i64 v6, v8
  v10 = select.i64 v3, v9, v2
  ret v10
)",
    );
    let t = text_of(&a, "f");
    assert(
        t.contains("icmp.ne v0,") && !t.contains("shl") && !t.contains("lshr") && count_of(&t, "and.i64 v1") == 2,
        t.as_str(),
    );
    let x: []u64 = [1, 0x0102030405060708];
    same_result(&b, &a, "f", x, 73190125542837768);
    let z: []u64 = [0, 0x0102030405060708];
    same_result(&b, &a, "f", z, 0);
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

// A branch a constant decides leaves one edge into the join: its argument, defined in a block that does
// not dominate the join, is not final when the walk enters the join (here a load the copy before it
// forwards, which leaves the copy's store dead), so the join's parameter keeps its edges.
@test
fn a_join_keeps_an_argument_its_block_does_not_dominate() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @mk fn global noinline
sym @f fn global
fn @mk
  layout l0 size 16 align 3 [0 i8, 8 i64]
  sig (i64) -> l0
b0(v0: i64, v1: ptr):
  v2 = iconst.i8 0
  store v2, v1 align 0
  store v0, v1+8 align 3
  ret
fn @f
  layout l0 size 16 align 3 [0 i8, 8 i64]
  sig (i64) -> i64
  slot s0 size 16 align 3
  slot s1 size 16 align 3
  slot s2 size 8 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = iconst.i64 16
  v5 = iconst.i64 8
  v6 = iconst.i64 0
  call @mk(v0, v1) : (i64) -> l0
  memcpy.overlap v2, v1, v4
  v7 = ptradd v2+8
  memcpy.overlap v3, v7, v5
  v8 = icmp.eq v5, v6
  br v8, b2(v6), b1
b1:
  v9 = load.i64 v3 align 3
  jmp b2(v9)
b2(v10: i64):
  ret v10
)",
    );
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

// A choice between the sides of an equality on them is one side: `x != y ? x : y` is `x`.
@test
fn a_select_of_an_equalitys_sides_is_one_side() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.ne v0, v1
  v3 = select.i64 v2, v0, v1
  v4 = icmp.eq v0, v1
  v5 = select.i64 v4, v0, v1
  v6 = add.i64 v3, v5
  ret v6
)",
    );
    let t = text_of(&a, "f");
    assert(!t.contains("select"), t.as_str());
    let x: []u64 = [5, 7];
    same_result(&b, &a, "f", x, 12);
}

// A probe loop that stops on a match or an empty slot (its control byte 0), then a merge that tests that
// byte for `None`: every edge into the merge settles the test (the loop runs only with a byte the branch
// into it found nonzero; the other edges leave on a byte found 0), so the test goes. Without the branch
// into the loop (`open`) the loop's byte is unknown and the test stays.
@test
fn an_option_test_the_branches_into_its_block_settle_goes() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @find fn global
sym @open fn global
fn @find
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i8 0
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 3
  v6 = trunc.i8 v0
  v7 = icmp.ne v6, v2
  br v7, b1(v3, v6), b3(v6, v3)
b1(v8: i64, v9: i8):
  v10 = mul.i64 v8, v5
  v11 = icmp.eq v10, v1
  br v11, b3(v9, v8), b2
b2:
  v12 = add.i64 v8, v4
  v13 = sub.i64 v0, v12
  v14 = trunc.i8 v13
  v15 = icmp.ne v14, v2
  br v15, b1(v12, v14), b3(v14, v12)
b3(v16: i8, v17: i64):
  v18 = icmp.eq v16, v2
  br v18, b4, b5
b4:
  v19 = iconst.i64 -1
  ret v19
b5:
  ret v17
fn @open
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i8 0
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 3
  v6 = trunc.i8 v0
  v7 = iconst.i64 7
  jmp b1(v3, v6)
b1(v8: i64, v9: i8):
  v10 = mul.i64 v8, v5
  v11 = icmp.eq v10, v1
  br v11, b3(v9, v8), b2
b2:
  v12 = add.i64 v8, v4
  v13 = sub.i64 v0, v12
  v14 = trunc.i8 v13
  v15 = icmp.ne v14, v2
  br v15, b1(v12, v14), b3(v14, v12)
b3(v16: i8, v17: i64):
  v18 = icmp.eq v16, v2
  br v18, b4, b5
b4:
  v19 = iconst.i64 -1
  ret v19
b5:
  ret v17
)",
    );
    let t = text_of(&a, "find");
    assert(count_of(&t, "icmp.eq") == 1, t.as_str());
    let o = text_of(&a, "open");
    assert(count_of(&o, "icmp.eq") >= 2, o.as_str());
    // (n, key, want): the slot whose key (3 times its index) matches, or -1 past the n used slots.
    let cases: []u64 = [
        10,
        9,
        3,
        10,
        10,
        (-1i64) as u64,
        0,
        0,
        (-1i64) as u64,
        10,
        27,
        9,
        10,
        30,
        (-1i64) as u64,
        300,
        9,
        3,
    ];
    for k in 0..cases.len() / 3 {
        let x: []u64 = [cases[3 * k], cases[3 * k + 1]];
        same_result(&b, &a, "find", x, cases[3 * k + 2]);
    }
    // `open` probes its first slot on any byte: a match there with the byte 0 is still `None`.
    let y: []u64 = [0, 0];
    same_result(&b, &a, "open", y, (-1i64) as u64);
    let z: []u64 = [10, 9];
    same_result(&b, &a, "open", z, 3);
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

// Folds of comparisons and addresses: an unsigned order against 0 is a constant; a select of 1 or 0 on a
// comparison is the comparison widened; a widened comparison against 0 is the opposite comparison; on
// the edge where `x == y` holds, `y - x` is 0; a constant offset or a constant added to an index joins
// the access's offset; the bytes of a word loaded one by one are one load; two stores of constants side
// by side are one; a call of a forwarder on a failure path is the call it forwards to; a select of a
// constant 0 or 1 or another flag on a flag is one operation on the flags; a narrower load of a stored
// integer is its bytes shifted down.
@test
fn comparisons_addresses_and_neighbouring_accesses_fold() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @sunk data global
sym @order0 fn global
sym @widen fn global
sym @negated fn global
sym @room fn global
sym @field fn global
sym @next fn global
sym @word fn global
sym @zeros fn global
sym @fwd fn global
sym @sink fn global
sym @guard fn global
sym @iszero fn global
sym @flagsel fn global
sym @narrow fn global
fn @order0
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.ult v0, v1
  v3 = icmp.uge v0, v1
  v4 = zext.i64 v2
  v5 = zext.i64 v3
  v6 = add.i64 v4, v5
  ret v6
fn @widen
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = iconst.i64 0
  v4 = icmp.ult v0, v1
  v5 = select.i64 v4, v2, v3
  ret v5
fn @negated
  sig (i64, i64) -> i8
b0(v0: i64, v1: i64):
  v2 = iconst.i32 0
  v3 = icmp.ult v0, v1
  v4 = zext.i32 v3
  v5 = icmp.eq v4, v2
  ret v5
fn @room
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = iconst.i64 7
  v4 = icmp.eq v0, v1
  br v4, b1, b3
b1:
  v5 = sub.i64 v1, v0
  v6 = icmp.uge v5, v2
  br v6, b3, b2
b2:
  ret v3
b3:
  ret v2
fn @field
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = ptradd v0+8
  v2 = load.i64 v1 align 3
  ret v2
fn @next
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 1
  v3 = add.i64 v1, v2
  v4 = ptradd v0, v3 * 8
  v5 = load.i64 v4 align 3
  ret v5
fn @word
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = iconst.i64 8
  v2 = iconst.i64 16
  v3 = iconst.i64 24
  v4 = iconst.i64 32
  v5 = iconst.i64 40
  v6 = iconst.i64 48
  v7 = iconst.i64 56
  v8 = load.i8 v0 align 0
  v9 = load.i8 v0+1 align 0
  v10 = load.i8 v0+2 align 0
  v11 = load.i8 v0+3 align 0
  v12 = load.i8 v0+4 align 0
  v13 = load.i8 v0+5 align 0
  v14 = load.i8 v0+6 align 0
  v15 = load.i8 v0+7 align 0
  v16 = zext.i64 v8
  v17 = zext.i64 v9
  v18 = zext.i64 v10
  v19 = zext.i64 v11
  v20 = zext.i64 v12
  v21 = zext.i64 v13
  v22 = zext.i64 v14
  v23 = zext.i64 v15
  v24 = shl.i64 v17, v1
  v25 = shl.i64 v18, v2
  v26 = shl.i64 v19, v3
  v27 = shl.i64 v20, v4
  v28 = shl.i64 v21, v5
  v29 = shl.i64 v22, v6
  v30 = shl.i64 v23, v7
  v31 = or.i64 v16, v24
  v32 = or.i64 v31, v25
  v33 = or.i64 v32, v26
  v34 = or.i64 v33, v27
  v35 = or.i64 v34, v28
  v36 = or.i64 v35, v29
  v37 = or.i64 v36, v30
  ret v37
fn @zeros
  sig (ptr) -> void
b0(v0: ptr):
  v1 = iconst.i32 0
  v2 = iconst.i32 -1
  store v2, v0 align 2
  store v1, v0+4 align 2
  ret
fn @fwd
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (l0) -> void
b0(v0: ptr):
  v1 = load.ptr v0 align 3
  v2 = load.i64 v0+8 align 3
  call @sink(v1, v2) : (ptr, i64) -> void
  unreachable
fn @sink
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = symaddr @sunk
  store v1, v2 align 3
  ret
fn @guard
  layout l0 size 16 align 3 [0 ptr, 8 i64]
  sig (i64, ptr) -> i64
  slot s0 size 16 align 3
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 9
  v3 = icmp.ult v0, v2
  br v3, b2, b1
b1: cold
  v4 = slotaddr s0
  store v1, v4 align 3
  store v0, v4+8 align 3
  call @fwd(v4) : (l0) -> void
  unreachable
b2:
  ret v0
fn @iszero
  sig (ptr) -> i8
  ref p0 16
b0(v0: ptr):
  v1 = iconst.i64 0
  v2 = load.i64 v0 align 3
  v3 = icmp.ne v2, v1
  br v3, b2, b1
b1:
  v4 = load.i64 v0+8 align 3
  v5 = icmp.eq v4, v1
  jmp b3(v5)
b2:
  v6 = iconst.i8 0
  jmp b3(v6)
b3(v7: i8):
  ret v7
fn @flagsel
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i8 0
  v4 = iconst.i8 1
  v5 = icmp.ne v0, v2
  v6 = icmp.eq v1, v2
  v7 = select.i8 v5, v3, v6
  v8 = select.i8 v5, v4, v6
  v9 = select.i8 v5, v6, v3
  v10 = select.i8 v5, v6, v4
  v11 = zext.i64 v7
  v12 = zext.i64 v8
  v13 = zext.i64 v9
  v14 = zext.i64 v10
  v15 = iconst.i64 1
  v16 = iconst.i64 2
  v17 = iconst.i64 3
  v18 = shl.i64 v12, v15
  v19 = shl.i64 v13, v16
  v20 = shl.i64 v14, v17
  v21 = or.i64 v11, v18
  v22 = or.i64 v21, v19
  v23 = or.i64 v22, v20
  ret v23
fn @narrow
  sig (i64) -> i64
  slot s0 size 8 align 3
b0(v0: i64):
  v1 = slotaddr s0
  store v0, v1 align 3
  v2 = load.i32 v1+4 align 2 tbaa 3
  v3 = load.i16 v1+1 align 0
  v4 = zext.i64 v2
  v5 = zext.i64 v3
  v6 = add.i64 v4, v5
  ret v6
data @sunk size 8 align 3
)",
    );
    let iz = text_of(&a, "iszero");
    assert(!iz.contains("select") && !iz.contains("br "), iz.as_str());
    let nw = text_of(&a, "narrow");
    assert(!nw.contains("load") && !nw.contains("slot"), nw.as_str());
    let word: []u64 = [0x1122334455667788];
    same_result(&b, &a, "narrow", word, 0x11223344 + 0x6677);
    let fs = text_of(&a, "flagsel");
    assert(!fs.contains("select"), fs.as_str());
    // Bits: `c ? 0 : f`, `c ? 1 : f`, `c ? f : 0`, `c ? f : 1`, with c = v0 != 0 and f = v1 == 0.
    let c0f0: []u64 = [0, 1];
    same_result(&b, &a, "flagsel", c0f0, 8);
    let c0f1: []u64 = [0, 0];
    same_result(&b, &a, "flagsel", c0f1, 1 | 2 | 8);
    let c1f0: []u64 = [5, 1];
    same_result(&b, &a, "flagsel", c1f0, 2);
    let c1f1: []u64 = [5, 0];
    same_result(&b, &a, "flagsel", c1f1, 2 | 4 | 8);
    let o = text_of(&a, "order0");
    assert(!o.contains("icmp"), o.as_str());
    let x: []u64 = [5];
    same_result(&b, &a, "order0", x, 1);
    let w = text_of(&a, "widen");
    assert(!w.contains("select") && w.contains("zext"), w.as_str());
    let lo: []u64 = [1, 2];
    let hi: []u64 = [2, 1];
    same_result(&b, &a, "widen", lo, 1);
    same_result(&b, &a, "widen", hi, 0);
    let n = text_of(&a, "negated");
    assert(!n.contains("zext") && n.contains("icmp.uge"), n.as_str());
    same_result(&b, &a, "negated", lo, 0);
    same_result(&b, &a, "negated", hi, 1);
    let r = text_of(&a, "room");
    assert(!r.contains("sub."), r.as_str());
    same_result(&b, &a, "room", lo, 1);
    let eq: []u64 = [3, 3];
    same_result(&b, &a, "room", eq, 7);
    let f = text_of(&a, "field");
    assert(!f.contains("ptradd") && f.contains("load.i64 v0+8"), f.as_str());
    let nx = text_of(&a, "next");
    assert(!nx.contains("add.") && nx.contains("+8"), nx.as_str());
    let wd = text_of(&a, "word");
    assert(!wd.contains("load.i8") && !wd.contains("or.") && wd.contains("load.i64 v0"), wd.as_str());
    let z = text_of(&a, "zeros");
    assert(z.contains("store") && !z.contains("v0+4"), z.as_str());
    let g = text_of(&a, "guard");
    assert(g.contains("call @sink") && !g.contains("call @fwd"), g.as_str());
    let small: []u64 = [4, 0];
    same_result(&b, &a, "guard", small, 4);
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

// `x == 32 || x == 9 || x == 10 || x == 13` (the `||` diamonds made selects, not threaded apart, then an
// `or` of equalities): a range test and a shift of the set's mask.
@test
fn an_or_of_equalities_is_a_bit_test() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (i8) -> i8
b0(v0: i8):
  v1 = iconst.i8 32
  v2 = iconst.i8 9
  v3 = iconst.i8 10
  v4 = iconst.i8 13
  v5 = icmp.eq v0, v1
  br v5, b2(v5), b1
b1:
  v6 = icmp.eq v0, v2
  jmp b2(v6)
b2(v7: i8):
  br v7, b4(v7), b3
b3:
  v8 = icmp.eq v0, v3
  jmp b4(v8)
b4(v9: i8):
  br v9, b6(v9), b5
b5:
  v10 = icmp.eq v0, v4
  jmp b6(v10)
b6(v11: i8):
  ret v11
)",
    );
    let t = text_of(&a, "f");
    assert(t.contains("lshr.i64") && !t.contains("br ") && !t.contains("icmp.eq"), t.as_str());
    let xs: [u64; 9] = [9, 10, 13, 32, 0, 8, 11, 41, 255];
    for i in 0..9 {
        let x: [u64; 1] = [xs[i]];
        same_result(&b, &a, "f", x, (i < 4) as u64);
    }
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

// Switches lowered (`Package.switch_tree`): a dense one whose edges pass constants to one block left a
// switch (the backends read a table), one of sparse ranges to range tests, one of three values whose edges
// pass constants to one block (one through a block that only jumps there) to a table in a register, and
// one of few sparse values left a switch. For a backend without tables (`Package.switch_tables`, wasm32's
// `br_table`) the dense one lowers too, as does one whose cases reach the block through blocks that only
// jump there (`classf`: no case passes an argument before the first walk merges those blocks); their two
// letter ranges, which differ in bit 5 alone, are one test of the value without it (`and.i8`).
@test
fn switches_become_range_tests_and_tables() {
    let src = M"(lir ptr 8
sym @class fn global
sym @classf fn global
sym @ranges fn global
sym @table fn global
sym @sparse fn global
fn @class
  sig (i8) -> i32
b0(v0: i8):
  v1 = iconst.i32 0
  v2 = iconst.i32 2
  v3 = iconst.i32 1
  v4 = iconst.i32 3
  switch v0 [48 -> b1(v2), 49 -> b1(v2), 50 -> b1(v2), 51 -> b1(v2), 52 -> b1(v2), 53 -> b1(v2), 54 -> b1(v2), 55 -> b1(v2), 56 -> b1(v2), 57 -> b1(v2), 65 -> b1(v3), 66 -> b1(v3), 67 -> b1(v3), 68 -> b1(v3), 69 -> b1(v3), 70 -> b1(v3), 71 -> b1(v3), 72 -> b1(v3), 73 -> b1(v3), 74 -> b1(v3), 75 -> b1(v3), 76 -> b1(v3), 77 -> b1(v3), 78 -> b1(v3), 79 -> b1(v3), 80 -> b1(v3), 81 -> b1(v3), 82 -> b1(v3), 83 -> b1(v3), 84 -> b1(v3), 85 -> b1(v3), 86 -> b1(v3), 87 -> b1(v3), 88 -> b1(v3), 89 -> b1(v3), 90 -> b1(v3), 97 -> b1(v3), 98 -> b1(v3), 99 -> b1(v3), 100 -> b1(v3), 101 -> b1(v3), 102 -> b1(v3), 103 -> b1(v3), 104 -> b1(v3), 105 -> b1(v3), 106 -> b1(v3), 107 -> b1(v3), 108 -> b1(v3), 109 -> b1(v3), 110 -> b1(v3), 111 -> b1(v3), 112 -> b1(v3), 113 -> b1(v3), 114 -> b1(v3), 115 -> b1(v3), 116 -> b1(v3), 117 -> b1(v3), 118 -> b1(v3), 119 -> b1(v3), 120 -> b1(v3), 121 -> b1(v3), 122 -> b1(v3), 9 -> b1(v4), 10 -> b1(v4), 32 -> b1(v4)] else b1(v1)
b1(v5: i32):
  ret v5
fn @classf
  sig (i8) -> i32
b0(v0: i8):
  v1 = iconst.i32 0
  v2 = iconst.i32 2
  v3 = iconst.i32 1
  v4 = iconst.i32 3
  switch v0 [48 -> b2, 49 -> b2, 50 -> b2, 51 -> b2, 52 -> b2, 53 -> b2, 54 -> b2, 55 -> b2, 56 -> b2, 57 -> b2, 65 -> b3, 66 -> b3, 67 -> b3, 68 -> b3, 69 -> b3, 70 -> b3, 71 -> b3, 72 -> b3, 73 -> b3, 74 -> b3, 75 -> b3, 76 -> b3, 77 -> b3, 78 -> b3, 79 -> b3, 80 -> b3, 81 -> b3, 82 -> b3, 83 -> b3, 84 -> b3, 85 -> b3, 86 -> b3, 87 -> b3, 88 -> b3, 89 -> b3, 90 -> b3, 97 -> b3, 98 -> b3, 99 -> b3, 100 -> b3, 101 -> b3, 102 -> b3, 103 -> b3, 104 -> b3, 105 -> b3, 106 -> b3, 107 -> b3, 108 -> b3, 109 -> b3, 110 -> b3, 111 -> b3, 112 -> b3, 113 -> b3, 114 -> b3, 115 -> b3, 116 -> b3, 117 -> b3, 118 -> b3, 119 -> b3, 120 -> b3, 121 -> b3, 122 -> b3, 9 -> b4, 10 -> b4, 32 -> b4] else b5
b1(v5: i32):
  ret v5
b2:
  jmp b1(v2)
b3:
  jmp b1(v3)
b4:
  jmp b1(v4)
b5:
  jmp b1(v1)
fn @ranges
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 2
  v3 = iconst.i32 1
  switch v0 [48 -> b1(v2), 49 -> b1(v2), 50 -> b1(v2), 51 -> b1(v2), 52 -> b1(v2), 53 -> b1(v2), 54 -> b1(v2), 55 -> b1(v2), 56 -> b1(v2), 57 -> b1(v2), 1000 -> b1(v3), 1001 -> b1(v3), 1002 -> b1(v3), 1003 -> b1(v3), 1004 -> b1(v3), 1005 -> b1(v3), 1006 -> b1(v3), 1007 -> b1(v3), 1008 -> b1(v3), 1009 -> b1(v3), 1010 -> b1(v3)] else b1(v1)
b1(v4: i32):
  ret v4
fn @table
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 7
  v3 = iconst.i32 33
  v4 = iconst.i32 10
  switch v0 [0 -> b1(v4), 1 -> b1(v3), 2 -> b2] else b3
b1(v5: i32):
  ret v5
b2:
  jmp b1(v2)
b3:
  jmp b1(v1)
fn @sparse
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 3
  v3 = iconst.i32 9
  v4 = iconst.i32 4
  switch v0 [1 -> b1(v2), 1000 -> b1(v3), 77777 -> b1(v4)] else b2
b1(v5: i32):
  ret v5
b2:
  v6 = iconst.i32 6
  v7 = mul.i32 v0, v6
  ret v7
)";
    let none = lu::Budgets {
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
    let (b, a) = optimized_split(src, 0, false, il::SPEED, none, false, true);
    let tc = text_of(&a, "class");
    assert(tc.contains("switch"), tc.as_str());
    let mut err = String::new();
    let mut w = lparse::parse(src, &mut err).unwrap();
    w.switch_tree = true;
    w.switch_tables = false;
    let no = Vector::<bool>::new();
    lrun::optimize(&mut w, &no, lopt::Config { inline: il::SPEED, loops: none });
    for name in ["class", "classf"] {
        let tw = text_of(&w, name);
        assert(!tw.contains("switch") && tw.contains("icmp.ule") && tw.contains("and.i8 v0"), tw.as_str());
    }
    for x in 0..256u64 {
        let c = x as u8;
        let want: u64 = if c >= 48 && c <= 57 {
            2
        } else if c >= 65 && c <= 90 || c >= 97 && c <= 122 {
            1
        } else if c == 9 || c == 10 || c == 32 {
            3
        } else {
            0
        };
        let xs: [u64; 1] = [x];
        same_result(&b, &a, "class", xs, want);
        same_result(&b, &w, "class", xs, want);
        same_result(&b, &w, "classf", xs, want);
    }
    let tr = text_of(&a, "ranges");
    assert(!tr.contains("switch") && tr.contains("icmp.ule"), tr.as_str());
    for x in 0..1100u64 {
        let want: u64 = if x >= 48 && x <= 57 {
            2
        } else if x >= 1000 && x <= 1010 {
            1
        } else {
            0
        };
        let xs: [u64; 1] = [x];
        same_result(&b, &a, "ranges", xs, want);
    }
    let tt = text_of(&a, "table");
    assert(!tt.contains("switch") && !tt.contains("br ") && tt.contains("select"), tt.as_str());
    let want: [u64; 5] = [10, 33, 7, 0, 0];
    for x in 0..5u64 {
        let xs: [u64; 1] = [x];
        same_result(&b, &a, "table", xs, want[x as usize]);
    }
    let big: [u64; 1] = [0xFFFFFFFF];
    same_result(&b, &a, "table", big, 0);
    let ts = text_of(&a, "sparse");
    assert(ts.contains("switch"), ts.as_str());
}

// Addresses in bounds of one base (`inbounds`) compare as their offsets: `p + i * 4 <u p + n * 4` is
// `i <s n`, and two constant offsets decide the comparison. Without the flag, or through a step that may
// leave the object (`p + 8` not in bounds, then in bounds of that), the comparison stays.
@test
fn in_bounds_addresses_compare_as_their_offsets() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @cmp fn global
sym @plain fn global
sym @consts fn global
sym @mixed fn global
fn @cmp
  sig (ptr, i64, i64) -> i8
b0(v0: ptr, v1: i64, v2: i64):
  v3 = ptradd v0, v1 * 4 inbounds
  v4 = ptradd v0, v2 * 4 inbounds
  v5 = icmp.ult v3, v4
  ret v5
fn @plain
  sig (ptr, i64, i64) -> i8
b0(v0: ptr, v1: i64, v2: i64):
  v3 = ptradd v0, v1 * 4
  v4 = ptradd v0, v2 * 4
  v5 = icmp.ult v3, v4
  ret v5
fn @consts
  sig (ptr) -> i8
b0(v0: ptr):
  v1 = ptradd v0+8 inbounds
  v2 = ptradd v0+4 inbounds
  v3 = icmp.ugt v1, v2
  ret v3
fn @mixed
  sig (ptr) -> i8
b0(v0: ptr):
  v1 = ptradd v0+8
  v2 = ptradd v1+8 inbounds
  v3 = ptradd v0+4 inbounds
  v4 = icmp.ugt v2, v3
  ret v4
)",
    );
    let tc = text_of(&a, "cmp");
    assert(tc.contains("icmp.slt v1, v2") && !tc.contains("ptradd"), tc.as_str());
    let tp = text_of(&a, "plain");
    assert(tp.contains("icmp.ult") && tp.contains("ptradd"), tp.as_str());
    let tk = text_of(&a, "consts");
    assert(!tk.contains("icmp"), tk.as_str());
    let tm = text_of(&a, "mixed");
    assert(tm.contains("icmp.ugt"), tm.as_str());
    let xs: [u64; 3] = [4096, 3, 9];
    same_result(&b, &a, "cmp", xs, 1);
    same_result(&b, &a, "plain", xs, 1);
    let ys: [u64; 3] = [4096, 9, 3];
    same_result(&b, &a, "cmp", ys, 0);
    let p: [u64; 1] = [4096];
    same_result(&b, &a, "consts", p, 1);
    same_result(&b, &a, "mixed", p, 1);
}

// A load of an enum's tag carries its greatest discriminant (`range`): a comparison that every value up to
// it answers alike folds (a signed one too, the bound clear of the sign bit), and a switch on it lowered
// to a table in a register spans to the bound, with no range test. The same code on a load without the
// bound keeps both.
@test
fn bounded_loads_decide_comparisons_and_switch_tables() {
    let (b, a) = optimized_split(
        M"(lir ptr 8
sym @cmp fn global noinline
sym @plain fn global noinline
sym @name fn global noinline
sym @plain_name fn global noinline
sym @drive fn global
sym @TAG data global
fn @cmp
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.i8 v0 align 0 range 3
  v2 = zext.i32 v1
  v3 = iconst.i32 4
  v4 = icmp.slt v2, v3
  v5 = iconst.i8 7
  v6 = icmp.ne v1, v5
  v7 = and.i8 v4, v6
  v8 = zext.i32 v7
  ret v8
fn @plain
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.i8 v0 align 0
  v2 = zext.i32 v1
  v3 = iconst.i32 4
  v4 = icmp.slt v2, v3
  v5 = iconst.i8 7
  v6 = icmp.ne v1, v5
  v7 = and.i8 v4, v6
  v8 = zext.i32 v7
  ret v8
fn @name
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.i8 v0 align 0 range 3
  v2 = iconst.i32 10
  v3 = iconst.i32 27
  v4 = iconst.i32 33
  v5 = iconst.i32 41
  switch v1 [0 -> b1(v2), 1 -> b1(v3), 2 -> b1(v4)] else b1(v5)
b1(v6: i32):
  ret v6
fn @plain_name
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.i8 v0 align 0
  v2 = iconst.i32 10
  v3 = iconst.i32 27
  v4 = iconst.i32 33
  v5 = iconst.i32 41
  switch v1 [0 -> b1(v2), 1 -> b1(v3), 2 -> b1(v4)] else b1(v5)
b1(v6: i32):
  ret v6
fn @drive
  sig (i8) -> i32
b0(v0: i8):
  v1 = symaddr @TAG
  store v0, v1 align 0
  v2 = call.i32 @name(v1) : (ptr) -> i32
  v3 = call.i32 @cmp(v1) : (ptr) -> i32
  v4 = call.i32 @plain(v1) : (ptr) -> i32
  v5 = call.i32 @plain_name(v1) : (ptr) -> i32
  v6 = iconst.i32 100
  v7 = mul.i32 v2, v6
  v8 = add.i32 v7, v3
  v9 = mul.i32 v8, v6
  v10 = add.i32 v9, v4
  v11 = mul.i32 v10, v6
  v12 = add.i32 v11, v5
  ret v12
data @TAG size 1 align 0
)",
        0,
        false,
        il::SPEED,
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
        false,
        true,
    );
    let tc = text_of(&a, "cmp");
    assert(!tc.contains("icmp") && !tc.contains("load"), tc.as_str());
    let tp = text_of(&a, "plain");
    assert(tp.contains("icmp"), tp.as_str());
    let tn = text_of(&a, "name");
    assert(!tn.contains("icmp") && !tn.contains("select") && tn.contains("lshr"), tn.as_str());
    let tq = text_of(&a, "plain_name");
    assert(tq.contains("icmp") && tq.contains("select"), tq.as_str());
    let names: [u64; 4] = [10, 27, 33, 41];
    for x in 0..4u64 {
        let xs: [u64; 1] = [x];
        same_result(&b, &a, "drive", xs, ((names[x as usize] * 100 + 1) * 100 + 1) * 100 + names[x as usize]);
    }
}

// A sum or difference of a constant and another of a constant is one sum (`(x + 1) + 1` is `x + 2`).
@test
fn chained_constant_sums_combine() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 1
  v2 = iconst.i32 3
  v3 = iconst.i32 5
  v4 = add.i32 v0, v1
  v5 = add.i32 v4, v1
  v6 = sub.i32 v5, v2
  v7 = add.i32 v6, v3
  ret v7
)",
    );
    let t = text_of(&a, "f");
    assert(count_of(&t, "add.") + count_of(&t, "sub.") == 1 && t.contains("iconst.i32 4"), t.as_str());
    let x: []u64 = [10];
    same_result(&b, &a, "f", x, 14);
    let y: []u64 = [0xFFFFFFFE];
    same_result(&b, &a, "f", y, 2);
}

// A branch edge into a block that only returns its parameter returns from a block of its own, but one edge
// into that block stays.
@test
fn branch_edges_into_a_return_return_at_once() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @g fn global noinline
sym @f fn global
fn @g
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 9
  v2 = mul.i64 v0, v1
  ret v2
fn @f
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 10
  v2 = iconst.i64 20
  v3 = iconst.i64 5
  v4 = iconst.i64 7
  v5 = icmp.ult v0, v1
  br v5, b1(v3), b2
b1(v6: i64):
  ret v6
b2:
  v7 = call.i64 @g(v0) : (i64) -> i64
  v8 = icmp.ult v7, v2
  br v8, b1(v4), b3
b3:
  v9 = call.i64 @g(v7) : (i64) -> i64
  ret v9
)",
    );
    let t = text_of(&a, "f");
    assert(count_of(&t, "ret ") == 3 && t.contains("ret v3") && t.contains("b1(v4)"), t.as_str());
    let x: []u64 = [3];
    same_result(&b, &a, "f", x, 5);
    let y: []u64 = [11];
    same_result(&b, &a, "f", y, 891);
    let z: []u64 = [1];
    same_result(&b, &a, "f", z, 5);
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

// A branch between two blocks that compute the same values and jump alike is a jump to one (`twins`):
// the flag that chose between them is then dead. A block that differs in one constant stays.
@test
fn identical_branch_targets_merge() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f fn global
sym @g fn global
fn @f
  sig (i64, i8) -> i64
b0(v0: i64, v1: i8):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i8 1
  jmp b1(v0, v2, v1)
b1(v5: i64, v6: i64, v7: i8):
  v8 = icmp.eq v5, v2
  br v8, b5, b2
b2:
  br v7, b3, b4
b3:
  v9 = sub.i64 v5, v3
  v10 = add.i64 v6, v5
  v11 = xor.i8 v7, v4
  jmp b1(v9, v10, v11)
b4:
  v12 = sub.i64 v5, v3
  v13 = add.i64 v6, v5
  v14 = xor.i8 v7, v4
  jmp b1(v12, v13, v14)
b5:
  ret v6
fn @g
  sig (i64, i8) -> i64
b0(v0: i64, v1: i8):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i8 1
  jmp b1(v0, v2, v1)
b1(v5: i64, v6: i64, v7: i8):
  v8 = icmp.eq v5, v2
  br v8, b5, b2
b2:
  br v7, b3, b4
b3:
  v9 = sub.i64 v5, v3
  v10 = add.i64 v6, v5
  v11 = xor.i8 v7, v4
  jmp b1(v9, v10, v11)
b4:
  v12 = sub.i64 v5, v3
  v13 = add.i64 v6, v3
  v14 = add.i64 v13, v3
  v15 = xor.i8 v7, v4
  jmp b1(v12, v14, v15)
b5:
  ret v6
)",
    );
    let t = text_of(&a, "f");
    assert(!t.contains("xor."), t.as_str());
    let u = text_of(&a, "g");
    assert(u.contains("xor."), u.as_str());
    let x: []u64 = [10, 0];
    same_result(&b, &a, "f", x, 55);
    let y: []u64 = [10, 1];
    same_result(&b, &a, "f", y, 55);
    let z: []u64 = [5, 1];
    same_result(&b, &a, "g", z, 5 + 2 + 3 + 2 + 1);
}

// A reference parameter (`ref`) is never null: its equality with 0 folds. A pointer parameter's stays.
@test
fn a_reference_parameter_is_not_null() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (ptr, ptr) -> i8
  ref p0 4 readonly
b0(v0: ptr, v1: ptr):
  v2 = iconst.ptr 0
  v3 = icmp.eq v0, v2
  v4 = icmp.ne v2, v0
  v5 = icmp.eq v1, v2
  v6 = and.i8 v4, v5
  v7 = or.i8 v3, v6
  ret v7
)",
    );
    let t = text_of(&a, "f");
    assert(count_of(&t, "icmp.") == 1 && t.contains("icmp.eq v1"), t.as_str());
    let x: []u64 = [16, 0];
    same_result(&b, &a, "f", x, 1);
    let y: []u64 = [16, 32];
    same_result(&b, &a, "f", y, 0);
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

// The bits a truncation, a shift or a mask reads: an `or` operand of none of them goes; `x << c >> c` of an
// `x` whose top `c` bits are 0 is `x`; a mask that keeps every bit its operand may have goes; an `or` with
// a value of no possible bit is the other operand. A mask that drops a possible bit stays.
@test
fn bits_no_reader_takes_go() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @lo fn global
sym @hi fn global
sym @mask fn global
sym @kept fn global
fn @lo
  sig (i8, i32) -> i8
b0(v0: i8, v1: i32):
  v2 = iconst.i64 32
  v3 = zext.i64 v0
  v4 = zext.i64 v1
  v5 = shl.i64 v4, v2
  v6 = or.i64 v3, v5
  v7 = trunc.i8 v6
  ret v7
fn @hi
  sig (i8, i32) -> i32
b0(v0: i8, v1: i32):
  v2 = iconst.i64 32
  v3 = zext.i64 v0
  v4 = zext.i64 v1
  v5 = shl.i64 v4, v2
  v6 = xor.i64 v3, v5
  v7 = lshr.i64 v6, v2
  v8 = trunc.i32 v7
  ret v8
fn @mask
  sig (i16) -> i64
b0(v0: i16):
  v1 = iconst.i64 65535
  v2 = iconst.i64 0
  v3 = zext.i64 v0
  v4 = and.i64 v3, v1
  v5 = or.i64 v4, v2
  ret v5
fn @kept
  sig (i16) -> i64
b0(v0: i16):
  v1 = iconst.i64 255
  v2 = zext.i64 v0
  v3 = and.i64 v2, v1
  ret v3
)",
    );
    let l = text_of(&a, "lo");
    assert(!l.contains("or.") && !l.contains("shl"), l.as_str());
    let h = text_of(&a, "hi");
    assert(!h.contains("xor") && !h.contains("shl") && !h.contains("lshr"), h.as_str());
    let m = text_of(&a, "mask");
    assert(!m.contains("and") && !m.contains("or."), m.as_str());
    let k = text_of(&a, "kept");
    assert(k.contains("and"), k.as_str());
    let x: []u64 = [0xAB, 0x12345678];
    same_result(&b, &a, "lo", x, 0xAB);
    same_result(&b, &a, "hi", x, 0x12345678);
    let y: []u64 = [0xBEEF];
    same_result(&b, &a, "mask", y, 0xBEEF);
    same_result(&b, &a, "kept", y, 0xEF);
}

// A select whose arm is a select on a condition the outer one decides takes that arm's decided side: the
// same comparison, its opposite, its mirror (`b > a` for `a < b`), one it implies (`a < b` gives
// `a <= b`); a comparison of the other signedness decides nothing.
@test
fn selects_on_decided_conditions_fold() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @opp fn global
sym @mir fn global
sym @weak fn global
sym @sign fn global
fn @opp
  sig (i32, i32, i32, i32) -> i32
b0(v0: i32, v1: i32, v2: i32, v3: i32):
  v4 = icmp.ult v0, v1
  v5 = select.i32 v4, v2, v3
  v6 = icmp.uge v0, v1
  v7 = select.i32 v6, v5, v2
  ret v7
fn @mir
  sig (i32, i32, i32, i32) -> i32
b0(v0: i32, v1: i32, v2: i32, v3: i32):
  v4 = icmp.slt v0, v1
  v5 = select.i32 v4, v2, v3
  v6 = icmp.sgt v1, v0
  v7 = select.i32 v6, v5, v3
  ret v7
fn @weak
  sig (i32, i32, i32, i32) -> i32
b0(v0: i32, v1: i32, v2: i32, v3: i32):
  v4 = icmp.sle v0, v1
  v5 = select.i32 v4, v2, v3
  v6 = icmp.slt v0, v1
  v7 = select.i32 v6, v5, v3
  ret v7
fn @sign
  sig (i32, i32, i32, i32) -> i32
b0(v0: i32, v1: i32, v2: i32, v3: i32):
  v4 = icmp.ult v0, v1
  v5 = select.i32 v4, v2, v3
  v6 = icmp.slt v0, v1
  v7 = select.i32 v6, v5, v3
  ret v7
)",
    );
    let o = text_of(&a, "opp");
    assert(count_of(&o, "select") == 1 && count_of(&o, "icmp") == 1, o.as_str());
    let m = text_of(&a, "mir");
    assert(count_of(&m, "select") == 1, m.as_str());
    let w = text_of(&a, "weak");
    assert(count_of(&w, "select") == 1 && w.contains("icmp.slt"), w.as_str());
    let s = text_of(&a, "sign");
    assert(count_of(&s, "select") == 2, s.as_str());
    let x: []u64 = [1, 2, 10, 20];
    let y: []u64 = [2, 1, 10, 20];
    let z: []u64 = [0xFFFFFFFF, 1, 10, 20];
    same_result(&b, &a, "opp", x, 10);
    same_result(&b, &a, "opp", y, 20);
    same_result(&b, &a, "mir", x, 10);
    same_result(&b, &a, "mir", y, 20);
    same_result(&b, &a, "weak", x, 10);
    same_result(&b, &a, "weak", y, 20);
    same_result(&b, &a, "sign", z, 20);
}

// A three-way comparison `(x > y) - (x < y)` compared with -1, 0 or 1 is one comparison of `x` and `y` (or
// a constant), signed or unsigned as its parts; a select of such values compared is a select of the
// comparisons. A byte swap or bit count of a constant is a constant.
@test
fn three_way_comparisons_fold() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @neg fn global
sym @pos fn global
sym @never fn global
sym @pick fn global
sym @consts fn global
fn @neg
  sig (i32, i32) -> i8
b0(v0: i32, v1: i32):
  v2 = icmp.sgt v0, v1
  v3 = icmp.slt v0, v1
  v4 = zext.i32 v2
  v5 = zext.i32 v3
  v6 = sub.i32 v4, v5
  v7 = iconst.i32 -1
  v8 = icmp.eq v6, v7
  ret v8
fn @pos
  sig (i64, i64) -> i8
b0(v0: i64, v1: i64):
  v2 = icmp.ugt v0, v1
  v3 = icmp.ugt v1, v0
  v4 = zext.i32 v2
  v5 = zext.i32 v3
  v6 = sub.i32 v4, v5
  v7 = iconst.i32 0
  v8 = icmp.sge v6, v7
  ret v8
fn @never
  sig (i32, i32) -> i8
b0(v0: i32, v1: i32):
  v2 = icmp.sgt v0, v1
  v3 = icmp.slt v0, v1
  v4 = zext.i32 v2
  v5 = zext.i32 v3
  v6 = sub.i32 v4, v5
  v7 = iconst.i32 2
  v8 = icmp.sge v6, v7
  ret v8
fn @pick
  sig (i32, i32, i8) -> i8
b0(v0: i32, v1: i32, v2: i8):
  v3 = icmp.sgt v0, v1
  v4 = icmp.slt v0, v1
  v5 = zext.i32 v3
  v6 = zext.i32 v4
  v7 = sub.i32 v5, v6
  v8 = iconst.i32 5
  v9 = select.i32 v2, v7, v8
  v10 = iconst.i32 0
  v11 = icmp.sgt v9, v10
  ret v11
fn @consts
  sig () -> i32
b0:
  v0 = iconst.i32 287454020
  v1 = bswap.i32 v0
  v2 = popcnt.i32 v1
  v3 = add.i32 v1, v2
  ret v3
)",
    );
    let n = text_of(&a, "neg");
    assert(count_of(&n, "icmp") == 1 && n.contains("icmp.slt v0, v1") && !n.contains("sub"), n.as_str());
    let p = text_of(&a, "pos");
    assert(count_of(&p, "icmp") == 1 && p.contains("icmp.uge v0, v1"), p.as_str());
    let v = text_of(&a, "never");
    assert(!v.contains("icmp"), v.as_str());
    let k = text_of(&a, "pick");
    assert(count_of(&k, "icmp") == 1 && !k.contains("sub"), k.as_str());
    let c = text_of(&a, "consts");
    assert(!c.contains("bswap") && !c.contains("popcnt"), c.as_str());
    let args: [[u64; 2]; 3] = [[1, 2], [2, 2], [3, 0xFFFFFFFF]];
    for q in 0..3 {
        let x: []u64 = [args[q][0], args[q][1]];
        same_result(&b, &a, "neg", x, run_of(&b, "neg", x));
        same_result(&b, &a, "pos", x, run_of(&b, "pos", x));
        same_result(&b, &a, "never", x, 0);
        let y: []u64 = [args[q][0], args[q][1], 1];
        same_result(&b, &a, "pick", y, run_of(&b, "pick", y));
        let z: []u64 = [args[q][0], args[q][1], 0];
        same_result(&b, &a, "pick", z, 1);
    }
    let none: []u64 = [];
    same_result(&b, &a, "consts", none, 0x44332211 + 10);
}

// What function `name` of `p` returns for `args`.
fn run_of(p: &Package, name: str, args: []u64) u64 {
    let mut e = leval::Eval::new(p);
    let o = e.run(p.find_symbol(name), args);
    assert_eq(o.kind, leval::EV_OK);
    return o.value;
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

// A sum compared below one of its addends (either order) is the unsigned addition's carry, and at or above
// it the carry's absence: the addition becomes `addo`, a select on the negated flag swaps its arms. A
// compare with a value that is not an addend stays.
@test
fn sums_below_an_addend_are_carries() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @carry fn global
sym @fits fn global
sym @other fn global
fn @carry
  sig (i32, i32) -> i8
b0(v0: i32, v1: i32):
  v2 = add.i32 v0, v1
  v3 = icmp.ugt v1, v2
  ret v3
fn @fits
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = add.i64 v0, v1
  v4 = icmp.uge v3, v0
  v5 = select.i64 v4, v3, v2
  ret v5
fn @other
  sig (i32, i32, i32) -> i8
b0(v0: i32, v1: i32, v2: i32):
  v3 = add.i32 v0, v1
  v4 = icmp.ult v3, v2
  ret v4
)",
    );
    let c = text_of(&a, "carry");
    assert(c.contains("addo.u.i32") && !c.contains("icmp"), c.as_str());
    let f = text_of(&a, "fits");
    assert(f.contains("addo.u.i64") && !f.contains("icmp"), f.as_str());
    let o = text_of(&a, "other");
    assert(!o.contains("addo") && o.contains("icmp"), o.as_str());
    let x: []u64 = [0xFFFFFFF0, 0x20];
    let y: []u64 = [5, 7];
    same_result(&b, &a, "carry", x, 1);
    same_result(&b, &a, "carry", y, 0);
    let p: []u64 = [0xFFFFFFFFFFFFFFF0, 0x20];
    same_result(&b, &a, "fits", p, 0);
    same_result(&b, &a, "fits", y, 12);
}

// The sign of `(x ^ s) & (y ^ s)` for `s = x + y`, and of `(x ^ y) & (x ^ s)` for `s = x - y`, is the
// signed overflow of `addo` and `subo`; a select by a sign of `~c` or `c` is a shift and an `xor`; a plain
// product beside the checked one on its operands is that one's value.
@test
fn signed_overflow_idioms_fold() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @sat fn global
sym @dif fn global
sym @prod fn global
fn @sat
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = iconst.i32 2147483647
  v4 = iconst.i32 -2147483648
  v5 = add.i32 v0, v1
  v6 = xor.i32 v0, v5
  v7 = xor.i32 v5, v1
  v8 = and.i32 v6, v7
  v9 = icmp.sge v8, v2
  v10 = icmp.slt v1, v2
  v11 = select.i32 v10, v4, v3
  v12 = select.i32 v9, v5, v11
  ret v12
fn @dif
  sig (i64, i64) -> i8
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = sub.i64 v0, v1
  v4 = xor.i64 v1, v0
  v5 = xor.i64 v0, v3
  v6 = and.i64 v4, v5
  v7 = icmp.slt v6, v2
  ret v7
fn @prod
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = mul.i64 v0, v1
  v4, v5 = mulo.u.i64 v0, v1
  v6 = select.i64 v5, v2, v3
  ret v6
)",
    );
    let s = text_of(&a, "sat");
    assert(
        s.contains("addo.s.i32") && s.contains("ashr") && !s.contains("icmp") && count_of(&s, "select") == 1,
        s.as_str(),
    );
    let d = text_of(&a, "dif");
    assert(d.contains("subo.s.i64") && !d.contains("icmp"), d.as_str());
    let p = text_of(&a, "prod");
    assert(count_of(&p, "mul") == 1, p.as_str());
    let sv: [[u64; 2]; 4] = [[3, 4], [0x7FFFFFFF, 1], [0x80000000, 0xFFFFFFFF], [0xFFFFFFFE, 1]];
    let sw: [u64; 4] = [7, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF];
    for q in 0..4 {
        let x: []u64 = [sv[q][0], sv[q][1]];
        same_result(&b, &a, "sat", x, sw[q]);
    }
    let dv: [[u64; 2]; 3] = [[5, 3], [0x8000000000000000, 1], [0x7FFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF]];
    let dw: [u64; 3] = [0, 1, 1];
    for q in 0..3 {
        let x: []u64 = [dv[q][0], dv[q][1]];
        same_result(&b, &a, "dif", x, dw[q]);
    }
    let m: []u64 = [6, 7];
    same_result(&b, &a, "prod", m, 42);
    let n: []u64 = [0x100000000, 0x100000000];
    same_result(&b, &a, "prod", n, 0);
}

// An `or` tree of shifts, masks and byte swaps that puts the bits of one value in reverse order is that
// value's `bitrev` (`u8` and `u32` `reverse_bits`); one that swaps nibbles only stays.
@test
fn bit_reversals_are_one_operation() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @r8 fn global
sym @r32 fn global
sym @nib fn global
fn @r8
  sig (i8) -> i8
b0(v0: i8):
  v1 = iconst.i8 4
  v2 = iconst.i8 2
  v3 = iconst.i8 1
  v4 = iconst.i8 51
  v5 = iconst.i8 85
  v6 = lshr.i8 v0, v1
  v7 = shl.i8 v0, v1
  v8 = or.i8 v6, v7
  v9 = lshr.i8 v8, v2
  v10 = and.i8 v9, v4
  v11 = and.i8 v8, v4
  v12 = shl.i8 v11, v2
  v13 = or.i8 v10, v12
  v14 = lshr.i8 v13, v3
  v15 = and.i8 v14, v5
  v16 = and.i8 v13, v5
  v17 = shl.i8 v16, v3
  v18 = or.i8 v15, v17
  ret v18
fn @r32
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 4
  v2 = iconst.i32 2
  v3 = iconst.i32 1
  v4 = iconst.i32 252645135
  v5 = iconst.i32 858993459
  v6 = iconst.i32 1431655765
  v7 = bswap.i32 v0
  v8 = lshr.i32 v7, v1
  v9 = and.i32 v8, v4
  v10 = and.i32 v7, v4
  v11 = shl.i32 v10, v1
  v12 = or.i32 v9, v11
  v13 = lshr.i32 v12, v2
  v14 = and.i32 v13, v5
  v15 = and.i32 v12, v5
  v16 = shl.i32 v15, v2
  v17 = or.i32 v14, v16
  v18 = lshr.i32 v17, v3
  v19 = and.i32 v18, v6
  v20 = and.i32 v17, v6
  v21 = shl.i32 v20, v3
  v22 = or.i32 v21, v19
  ret v22
fn @nib
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 4
  v2 = iconst.i32 252645135
  v3 = lshr.i32 v0, v1
  v4 = and.i32 v3, v2
  v5 = and.i32 v0, v2
  v6 = shl.i32 v5, v1
  v7 = or.i32 v4, v6
  ret v7
)",
    );
    let e = text_of(&a, "r8");
    assert(e.contains("bitrev.i8 v0") && !e.contains("or."), e.as_str());
    let f = text_of(&a, "r32");
    assert(f.contains("bitrev.i32 v0") && !f.contains("bswap"), f.as_str());
    let n = text_of(&a, "nib");
    assert(!n.contains("bitrev"), n.as_str());
    let x: []u64 = [0x01];
    same_result(&b, &a, "r8", x, 0x80);
    let y: []u64 = [0x12345678];
    same_result(&b, &a, "r32", y, 0x1E6A2C48);
}

// Differences that cancel a term: `(x - y) - x` and `x - (x + y)` are `-y` (a constant for a constant
// `y`), `x - (x - y)` is `y`; a product by -1 is a negation, and a sum with a negation a difference.
@test
fn differences_that_cancel_a_term_fold() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 5
  v3 = sub.i32 v0, v2
  v4 = sub.i32 v3, v0
  v5 = add.i32 v0, v1
  v6 = sub.i32 v0, v5
  v7 = sub.i32 v0, v1
  v8 = sub.i32 v0, v7
  v9 = iconst.i32 -1
  v10 = mul.i32 v8, v9
  v11 = add.i32 v4, v6
  v12 = add.i32 v11, v10
  v13 = add.i32 v12, v8
  ret v13
)",
    );
    let t = text_of(&a, "f");
    assert(!t.contains("mul") && count_of(&t, "sub") + count_of(&t, "add") <= 2, t.as_str());
    let xs: [u64; 3] = [0, 7, 0xFFFFFFF0];
    for p in 0..3 {
        for q in 0..3 {
            let args: []u64 = [xs[p], xs[q]];
            let want = 0xFFFFFFFBu64.wrapping_sub(xs[q]) & 0xFFFFFFFF;
            same_result(&b, &a, "f", args, want);
        }
    }
}

// Package text `text` read, then optimized for a target that copies each by-value aggregate argument of at
// most `arg_copy` bytes itself (`Package.arg_copy`): each body verifies after.
fn optimized_copying(text: str, arg_copy: u32) (Package, Package) {
    let mut err = String::new();
    let q = lparse::parse(text, &mut err);
    assert(q.is_some(), err.as_str());
    let before = q.unwrap();
    let mut after = lparse::parse(text, &mut err).unwrap();
    after.arg_copy = arg_copy;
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
    lrun::optimize(&mut after, &none, lopt::Config { inline: il::SPEED, loops: bu });
    let mut v = verify::Verifier::new();
    for i in 0..after.syms.len() {
        let s = after.syms[i];
        if s.def != NONE && s.kind == SK_FUNC {
            assert(v.check(&after, after.spell(s.name), &after.bodies[s.def as usize]), v.err.as_str());
        }
    }
    return (before, after);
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

// A subtraction floored at 0 (`n - a` when `a <u n`, else 0) whose `a` is at most `n` on every edge into
// its block (0, or `n` masked) is the subtraction alone (`floor_sub`): `rem` takes it either way round the
// select. `open`'s `a` comes from the caller, which may pass more than `n`: the select stays.
@test
fn subtractions_floored_at_zero_drop_a_select_a_bound_settles() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @rem fn global
sym @open fn global
fn @rem
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 -16
  v3 = and.i64 v0, v2
  v4 = iconst.i64 0
  v5 = icmp.ne v1, v4
  br v5, b1(v3), b1(v4)
b1(v6: i64):
  v7 = sub.i64 v0, v6
  v8 = icmp.ult v6, v0
  v9 = select.i64 v8, v7, v4
  v10 = icmp.uge v6, v0
  v11 = select.i64 v10, v4, v7
  v12 = add.i64 v9, v11
  ret v12
fn @open
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = sub.i64 v0, v1
  v4 = icmp.ult v1, v0
  v5 = select.i64 v4, v3, v2
  ret v5
)",
    );
    let tr = text_of(&a, "rem");
    let to = text_of(&a, "open");
    assert(!tr.contains("icmp.ult") && !tr.contains("icmp.uge"), tr.as_str());
    assert(to.contains("select"), to.as_str());
    let r1: [u64; 2] = [37, 1];
    let r0: [u64; 2] = [37, 0];
    let o1: [u64; 2] = [5, 9];
    let o2: [u64; 2] = [9, 5];
    same_result(&b, &a, "rem", r1[0..2], 10);
    same_result(&b, &a, "rem", r0[0..2], 74);
    same_result(&b, &a, "open", o1[0..2], 0);
    same_result(&b, &a, "open", o2[0..2], 4);
}

// A comparison of an extended value with a constant its narrow type holds compares the narrow value
// (`narrow_cmp`): equalities and unsigned orders of a zero extension, signed orders of a sign extension,
// two values extended alike. `kept` keeps its extensions: a signed order of a zero extension, a constant
// past the narrow type.
@test
fn comparisons_of_extended_values_compare_them_narrow() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @narrow fn global
sym @kept fn global
fn @narrow
  sig (i8, i8, i16) -> i32
b0(v0: i8, v1: i8, v2: i16):
  v3 = zext.i32 v0
  v4 = iconst.i32 200
  v5 = icmp.ugt v3, v4
  v6 = sext.i32 v2
  v7 = iconst.i32 -5
  v8 = icmp.slt v6, v7
  v9 = zext.i32 v1
  v10 = icmp.eq v3, v9
  v11 = zext.i32 v5
  v12 = zext.i32 v8
  v13 = zext.i32 v10
  v14 = iconst.i32 2
  v15 = mul.i32 v12, v14
  v16 = iconst.i32 4
  v17 = mul.i32 v13, v16
  v18 = add.i32 v11, v15
  v19 = add.i32 v18, v17
  ret v19
fn @kept
  sig (i8) -> i32
b0(v0: i8):
  v1 = zext.i32 v0
  v2 = iconst.i32 -5
  v3 = icmp.slt v1, v2
  v4 = iconst.i32 300
  v5 = icmp.ult v1, v4
  v6 = zext.i32 v3
  v7 = zext.i32 v5
  v8 = add.i32 v6, v7
  ret v8
)",
    );
    let tn = text_of(&a, "narrow");
    assert(tn.contains("iconst.i8") && tn.contains("iconst.i16"), tn.as_str());
    let tk = text_of(&a, "kept");
    assert(!tk.contains("iconst.i8"), tk.as_str());
    let c1: [u64; 3] = [201, 201, 0xFFF0];
    let c2: [u64; 3] = [7, 9, 3];
    let c3: [u64; 3] = [255, 3, 0xFFFB];
    same_result(&b, &a, "narrow", c1[0..3], 7);
    same_result(&b, &a, "narrow", c2[0..3], 0);
    same_result(&b, &a, "narrow", c3[0..3], 1);
    let k1: [u64; 1] = [255];
    same_result(&b, &a, "kept", k1[0..1], 1);
}

// A parameter compared with a constant takes each edge's comparison result instead (`param_cmp`), and
// the comparison reads that result: a jump whose target only returns returns the right arm
// (`ret_folded`, which reads the target's instructions as they stand).
@test
fn a_compared_parameter_returns_through_its_edges() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @calls data global
sym @tag fn global
sym @g fn global noinline
fn @g
  sig () -> void
b0:
  v0 = symaddr @calls
  v1 = load.i64 v0 align 3
  v2 = iconst.i64 1
  v3 = add.i64 v1, v2
  store v3, v0 align 3
  ret
fn @tag
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i8 0
  v2 = iconst.i8 1
  v3 = iconst.i32 0
  v4 = iconst.i32 4
  v5 = icmp.ne v0, v3
  br v5, b2, b1
b1:
  call @g() : () -> void
  jmp b3(v1)
b2:
  call @g() : () -> void
  jmp b3(v2)
b3(v6: i8):
  v7 = icmp.eq v6, v1
  v8 = select.i32 v7, v3, v4
  ret v8
data @calls size 8 align 3
)",
    );
    let tt = text_of(&a, "tag");
    assert(!tt.contains("select"), tt.as_str());
    let c1: [u64; 1] = [1];
    let c0: [u64; 1] = [0];
    same_result(&b, &a, "tag", c1[0..1], 4);
    same_result(&b, &a, "tag", c0[0..1], 0);
}

// A dense switch that passes one block a function's address per case reads it from a read-only table
// (`symbol_tables`): the default's address fills a hole, values past the table take the default's edge.
@test
fn a_switch_of_function_addresses_reads_a_table() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f0 fn global noinline
sym @f1 fn global noinline
sym @f2 fn global noinline
sym @pick fn global
sym @run fn global
fn @f0
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 1
  v2 = add.i32 v0, v1
  ret v2
fn @f1
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 3
  v2 = mul.i32 v0, v1
  ret v2
fn @f2
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 7
  v2 = xor.i32 v0, v1
  ret v2
fn @pick
  sig (i32) -> ptr
b0(v0: i32):
  switch v0 [2 -> b1, 3 -> b2, 4 -> b3, 6 -> b2] else b4
b1:
  v1 = symaddr @f0
  jmp b5(v1)
b2:
  v2 = symaddr @f1
  jmp b5(v2)
b3:
  v3 = symaddr @f2
  jmp b5(v3)
b4:
  v4 = symaddr @f2
  jmp b5(v4)
b5(v5: ptr):
  ret v5
fn @run
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = call.ptr @pick(v0) : (i32) -> ptr
  v3 = call.ind.i32 v2(v1) : (i32) -> i32
  ret v3
)",
    );
    let tp = text_of(&a, "pick");
    assert(!tp.contains("switch") && tp.contains("load.ptr"), tp.as_str());
    let want: [u64; 10] = [13, 13, 11, 30, 13, 13, 30, 13, 13, 13];
    for x in 0..10u64 {
        let args: [u64; 2] = [x, 10];
        same_result(&b, &a, "run", args[0..2], want[x as usize]);
    }
}

// Branches that share one edge record into a block whose parameter a comparison with a constant reads:
// `param_cmp` passes the comparison's result along that edge once, not once per branch.
@test
fn a_shared_edge_passes_a_compared_parameter_once() {
    let text = M"(lir ptr 8
sym @g fn global noinline
sym @f fn global
fn @g
  sig () -> void
b0:
  ret
fn @f
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = iconst.i8 0
  v4 = iconst.i8 1
  v5 = iconst.i32 5
  v6 = iconst.i32 6
  v7 = icmp.eq v0, v2
  br v7, b1, b2
b1:
  call @g() : () -> void
  v8 = icmp.eq v1, v5
  br v8, b5(v4), b3
b2:
  call @g() : () -> void
  v9 = icmp.eq v1, v6
  br v9, b5(v4), b4
b3:
  jmp b5(v3)
b4:
  v10 = iconst.i32 40
  ret v10
b5(v11: i8):
  v12 = icmp.eq v11, v3
  br v12, b6, b7
b6:
  v13 = iconst.i32 10
  ret v13
b7:
  v14 = iconst.i32 20
  ret v14
)";
    let mut err = String::new();
    let q = lparse::parse(text, &mut err);
    assert(q.is_some(), err.as_str());
    let before = q.unwrap();
    let mut after = lparse::parse(text, &mut err).unwrap();
    for k in 0..after.bodies.len() {
        lh::share_edges(after.bodies.index_mut(k));
    }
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
    let c05: [u64; 2] = [0, 5];
    let c06: [u64; 2] = [1, 6];
    let c07: [u64; 2] = [0, 7];
    let c17: [u64; 2] = [1, 7];
    same_result(&before, &after, "f", c05[0..2], 20);
    same_result(&before, &after, "f", c06[0..2], 20);
    same_result(&before, &after, "f", c07[0..2], 10);
    same_result(&before, &after, "f", c17[0..2], 40);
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

// A loop exit whose arguments the back edge passes too keeps them on the branch: `split_exits` gives it no
// block of its own, and the back edge's moves before the branch serve it.
@test
fn exits_that_share_the_back_edge_keep_their_arguments() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @gcd fn global
fn @gcd
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = icmp.eq v1, v2
  br v3, b2(v0), b1(v0, v1)
b1(v4: i32, v5: i32):
  v6 = urem.i32 v4, v5
  v7 = icmp.eq v6, v2
  br v7, b2(v5), b1(v5, v6)
b2(v8: i32):
  ret v8
)",
    );
    let g = text_of(&a, "gcd");
    assert(g.contains("br v7, b2(v5), b1(v5, v6)"), g.as_str());
    for (x, y, r) in [(12u64, 18u64, 6u64), (7, 0, 7), (0, 5, 5), (35, 14, 7)] {
        let args: []u64 = [x, y];
        same_result(&b, &a, "gcd", args, r);
    }
}

// A comparison the branches decide is a constant where they decide it: `@eq3` (three fields compared, each
// load after the test before it) returns its first test on that test's false edge and passes its second
// along the second's false edge: both 0 (`iconst.i8 0`); `@ret1` has the return alone, `@edge1` the edges
// alone (both false ones into one block). The results stay.
@test
fn decided_comparisons_are_constants() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @eq3 fn global noinline
sym @ret1 fn global noinline
sym @edge1 fn global noinline
sym @same fn global
sym @differ fn global
sym @x data global
sym @y data global
fn @eq3
  sig (ptr, ptr) -> i8
b0(v0: ptr, v1: ptr):
  v2 = load.i32 v0 align 2
  v3 = load.i32 v1 align 2
  v4 = icmp.eq v2, v3
  br v4, b1, b4
b1:
  v5 = load.i32 v0+4 align 2
  v6 = load.i32 v1+4 align 2
  v7 = icmp.eq v5, v6
  br v7, b2, b3(v7)
b2:
  v8 = load.i32 v0+8 align 2
  v9 = load.i32 v1+8 align 2
  v10 = icmp.eq v8, v9
  ret v10
b3(v11: i8):
  ret v11
b4:
  ret v4
fn @ret1
  sig (ptr, ptr) -> i8
b0(v0: ptr, v1: ptr):
  v2 = load.i32 v0 align 2
  v3 = load.i32 v1 align 2
  v4 = icmp.eq v2, v3
  br v4, b1, b2
b1:
  v5 = load.i32 v0+4 align 2
  v6 = load.i32 v1+4 align 2
  v7 = icmp.eq v5, v6
  ret v7
b2:
  ret v4
fn @edge1
  sig (ptr, ptr) -> i8
b0(v0: ptr, v1: ptr):
  v2 = load.i32 v0 align 2
  v3 = load.i32 v1 align 2
  v4 = icmp.eq v2, v3
  br v4, b1, b3(v4)
b1:
  v5 = load.i32 v0+4 align 2
  v6 = load.i32 v1+4 align 2
  v7 = icmp.eq v5, v6
  br v7, b2, b3(v7)
b2:
  v8 = load.i32 v0+8 align 2
  v9 = load.i32 v1+8 align 2
  v10 = icmp.eq v8, v9
  ret v10
b3(v11: i8):
  ret v11
fn @same
  sig () -> i64
b0:
  v0 = symaddr @x
  v1 = call.i8 @eq3(v0, v0) : (ptr, ptr) -> i8
  v2 = zext.i64 v1
  ret v2
fn @differ
  sig () -> i64
b0:
  v0 = symaddr @x
  v1 = symaddr @y
  v2 = call.i8 @eq3(v0, v1) : (ptr, ptr) -> i8
  v3 = zext.i64 v2
  ret v3
data @x size 12 align 2 bytes 010000000200000003000000
data @y size 12 align 2 bytes 010000000500000003000000
)",
    );
    for name in ["eq3", "ret1", "edge1"] {
        let e = text_of(&a, name);
        assert(e.contains("iconst.i8 0"), e.as_str());
    }
    let none: []u64 = [];
    same_result(&b, &a, "same", none, 1);
    same_result(&b, &a, "differ", none, 0);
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

// Outside loops, an operation of truncations from one wider type (or constants) is the truncation of the
// wide operation: `@sum2`'s `add.i32` of two truncated `i64`s an `add.i64`, `@pick`'s `select.i32` of one and
// a constant a `select.i64`, `@flip`'s `sub.i16` from -1 an operation of the `i32`, whose constant has the
// `i32`'s bits and no more (the package verifies). `@narrow`'s `select.i8` and the `add.i32` in `@loop`'s
// loop stay. The results stay.
@test
fn operations_of_truncations_outside_loops_are_wide() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @sum2 fn global noinline
sym @pick fn global noinline
sym @narrow fn global noinline
sym @loop fn global noinline
sym @flip fn global noinline
sym @run fn global
sym @arr data global
fn @flip
  sig (i32) -> i16
b0(v0: i32):
  v1 = trunc.i16 v0
  v2 = iconst.i16 -1
  v3 = sub.i16 v2, v1
  ret v3
fn @sum2
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = trunc.i32 v0
  v3 = trunc.i32 v1
  v4 = add.i32 v2, v3
  v5 = zext.i64 v4
  v6 = xor.i64 v5, v0
  ret v6
fn @pick
  sig (i8, i64) -> i32
b0(v0: i8, v1: i64):
  v2 = trunc.i32 v1
  v3 = iconst.i32 -7
  v4 = select.i32 v0, v2, v3
  ret v4
fn @narrow
  sig (i8, i32) -> i8
b0(v0: i8, v1: i32):
  v2 = trunc.i8 v1
  v3 = iconst.i8 3
  v4 = select.i8 v0, v2, v3
  ret v4
fn @loop
  sig (i64, ptr) -> i32
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 0
  v3 = iconst.i32 0
  jmp b1(v2, v3)
b1(v4: i64, v5: i32): novec
  v6 = icmp.ult v4, v0
  br v6, b2, b3
b2:
  v7 = trunc.i32 v4
  v8 = ptradd v1, v4 * 8
  v9 = load.i64 v8 align 3
  v10 = trunc.i32 v9
  v11 = add.i32 v7, v10
  v12 = add.i32 v5, v11
  v13 = iconst.i64 1
  v14 = add.i64 v4, v13
  jmp b1(v14, v12)
b3:
  ret v5
fn @run
  sig () -> i64
b0:
  v0 = iconst.i64 4294967301
  v1 = iconst.i64 8589934599
  v2 = iconst.i64 12884901897
  v3 = iconst.i8 1
  v4 = iconst.i8 0
  v5 = iconst.i32 511
  v6 = iconst.i64 4
  v7 = symaddr @arr
  v8 = call.i64 @sum2(v0, v1) : (i64, i64) -> i64
  v9 = call.i32 @pick(v3, v2) : (i8, i64) -> i32
  v10 = call.i32 @pick(v4, v2) : (i8, i64) -> i32
  v11 = call.i8 @narrow(v3, v5) : (i8, i32) -> i8
  v12 = call.i32 @loop(v6, v7) : (i64, ptr) -> i32
  v13 = zext.i64 v9
  v14 = zext.i64 v10
  v15 = zext.i64 v11
  v16 = zext.i64 v12
  v17 = add.i64 v8, v13
  v18 = add.i64 v17, v14
  v19 = add.i64 v18, v15
  v20 = add.i64 v19, v16
  ret v20
data @arr size 32 align 3 bytes 0100000000000000020000000000000003000000000000000400000000000000
)",
    );
    let s = text_of(&a, "sum2");
    let p = text_of(&a, "pick");
    let n = text_of(&a, "narrow");
    let l = text_of(&a, "loop");
    assert(s.contains("add.i64") && !s.contains("add.i32"), s.as_str());
    assert(p.contains("select.i64"), p.as_str());
    assert(n.contains("select.i8"), n.as_str());
    assert(l.find("add.i32") != l.rfind("add.i32"), l.as_str());
    let f = text_of(&a, "flip");
    assert(f.contains("sub.i32") && !f.contains("sub.i16"), f.as_str());
    let none: []u64 = [];
    same_result(&b, &a, "run", none, 8589934874);
    same_result(&b, &a, "flip", [0x12345u64], 0xDCBA);
}

// A count read only where its operand is not 0 is `.nz`: `@guard`'s `clz`, the arm for `x != 0` of a
// select on `x == 0`; `@above`'s `ctz` of `x - 1` after `x >u 1` (a store keeps the branch); `@plain`'s
// (no test) stays, and so does `@bit`'s narrowed `ctz` of `x | 2^32` (`x` may be 0); `@wide`'s count of a
// zero extension narrows marked. The results stay.
@test
fn counts_of_operands_above_zero_are_marked() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @guard fn global noinline
sym @above fn global noinline
sym @plain fn global noinline
sym @top fn global noinline
sym @bit fn global noinline
sym @wide fn global noinline
sym @run fn global
sym @cell data global
fn @guard
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = icmp.eq v0, v1
  br v2, b2, b1
b1:
  v3 = clz.i32 v0
  ret v3
b2:
  v4 = iconst.i32 99
  ret v4
fn @above
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = icmp.ule v0, v1
  br v2, b2, b1
b1:
  v3 = sub.i64 v0, v1
  v4 = ctz.i64 v3
  ret v4
b2:
  v5 = iconst.i64 77
  v6 = symaddr @cell
  store v5, v6 align 3
  ret v5
fn @plain
  sig (i32) -> i32
b0(v0: i32):
  v1 = clz.i32 v0
  ret v1
fn @wide
  sig (i32) -> i64
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = icmp.eq v0, v1
  br v2, b2, b1
b1:
  v3 = zext.i64 v0
  v4 = clz.i64 v3
  ret v4
b2: unlikely
  v5 = call.i32 @plain(v0) : (i32) -> i32
  unreachable
fn @bit
  sig (i32) -> i64
b0(v0: i32):
  v1 = zext.i64 v0
  v2 = iconst.i64 4294967296
  v3 = or.i64 v1, v2
  v4 = ctz.nz.i64 v3
  ret v4
fn @top
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 31
  v3 = icmp.eq v0, v1
  br v3, b2, b1
b1:
  v4 = clz.i32 v0
  v5 = xor.i32 v4, v2
  ret v5
b2: unlikely
  v6 = call.i32 @plain(v0) : (i32) -> i32
  unreachable
fn @run
  sig () -> i64
b0:
  v0 = iconst.i32 0
  v1 = iconst.i32 4096
  v2 = iconst.i64 1
  v3 = iconst.i64 9
  v4 = call.i32 @guard(v0) : (i32) -> i32
  v5 = call.i32 @guard(v1) : (i32) -> i32
  v6 = call.i64 @above(v2) : (i64) -> i64
  v7 = call.i64 @above(v3) : (i64) -> i64
  v8 = call.i32 @plain(v0) : (i32) -> i32
  v9 = iconst.i64 1000
  v10 = zext.i64 v4
  v11 = mul.i64 v10, v9
  v12 = zext.i64 v5
  v13 = add.i64 v11, v12
  v14 = mul.i64 v13, v9
  v15 = add.i64 v14, v6
  v16 = mul.i64 v15, v9
  v17 = add.i64 v16, v7
  v18 = mul.i64 v17, v9
  v19 = zext.i64 v8
  v20 = add.i64 v18, v19
  ret v20
data @cell size 8 align 3 bytes 0000000000000000
)",
    );
    let g = text_of(&a, "guard");
    let o = text_of(&a, "above");
    let p = text_of(&a, "plain");
    assert(g.contains("clz.nz.i32"), g.as_str());
    assert(o.contains("ctz.nz.i64"), o.as_str());
    assert(!p.contains(".nz"), p.as_str());
    let q = text_of(&a, "top");
    assert(q.contains("clz.nz.i32"), q.as_str());
    let w = text_of(&a, "wide");
    assert(w.contains("clz.nz.i32"), w.as_str());
    let n = text_of(&a, "bit");
    assert(n.contains("ctz.i32") && !n.contains(".nz"), n.as_str());
    let none: []u64 = [];
    same_result(&b, &a, "run", none, 99019077003032);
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

// A rewrite along one edge of a branch leaves the terminators that share the edge as they were: the jumps
// through `@thread`'s empty `b3` share its edge into `b4`, the true path's too, so the branch's comparison
// becomes 0 along its false edge alone, and `@thread` still returns 1 where it holds.
@test
fn edge_rewrites_keep_shared_edges() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @thread fn global noinline
sym @one fn global
sym @two fn global
sym @x data global
fn @thread
  sig (i32, ptr) -> i32
b0(v0: i32, v1: ptr):
  v2 = iconst.i32 1
  v3 = icmp.eq v0, v2
  br v3, b1, b2
b1:
  store v0, v1 align 2
  jmp b3
b2:
  jmp b3
b3:
  jmp b4(v3)
b4(v4: i8):
  v5 = zext.i32 v4
  ret v5
fn @one
  sig () -> i64
b0:
  v0 = symaddr @x
  v1 = iconst.i32 1
  v2 = call.i32 @thread(v1, v0) : (i32, ptr) -> i32
  v3 = zext.i64 v2
  ret v3
fn @two
  sig () -> i64
b0:
  v0 = symaddr @x
  v1 = iconst.i32 2
  v2 = call.i32 @thread(v1, v0) : (i32, ptr) -> i32
  v3 = zext.i64 v2
  ret v3
data @x size 4 align 2 bytes 00000000
)",
    );
    let none: []u64 = [];
    same_result(&b, &a, "one", none, 1);
    same_result(&b, &a, "two", none, 0);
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

// Block parameters that pass one another around a loop and its join, every other value they take one
// constant (a flag only a constant sets), are that constant (`param_cycles`): its test folds. A cycle that
// also takes another value stays.
@test
fn parameter_cycles_of_one_value_fold() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @flag fn global
sym @mixed fn global
fn @flag
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = iconst.i8 0
  jmp b1(v1, v1, v3)
b1(v4: i64, v5: i64, v6: i8):
  v7 = icmp.ult v4, v0
  br v7, b2, b5
b2:
  v8 = and.i64 v4, v2
  v9 = icmp.ne v8, v1
  br v9, b3, b4(v6)
b3:
  jmp b4(v3)
b4(v10: i8):
  v11 = zext.i64 v10
  v12 = add.i64 v5, v4
  v13 = add.i64 v12, v11
  v14 = add.i64 v4, v2
  jmp b1(v14, v13, v10)
b5:
  ret v5
fn @mixed
  sig (i64, i8) -> i64
b0(v0: i64, v1: i8):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i8 0
  jmp b1(v2, v2, v1)
b1(v5: i64, v6: i64, v7: i8):
  v8 = icmp.ult v5, v0
  br v8, b2, b5
b2:
  v9 = icmp.ne v7, v4
  br v9, b3, b4(v7)
b3:
  v10 = add.i64 v6, v3
  jmp b4(v4)
b4(v11: i8):
  v12 = add.i64 v6, v5
  v13 = select.i64 v9, v10, v12
  v14 = add.i64 v5, v3
  jmp b1(v14, v13, v11)
b5:
  ret v6
)",
    );
    let f = text_of(&a, "flag");
    assert(!f.contains("i8"), f.as_str());
    let m = text_of(&a, "mixed");
    assert(m.contains("icmp.ne"), m.as_str());
    let x: [u64; 1] = [5];
    same_result(&b, &a, "flag", x[0..1], 10);
    let y: [u64; 2] = [5, 1];
    same_result(&b, &a, "mixed", y[0..2], 11);
}

// Cheap arithmetic can run on both sides of a select. Division, square root and long multiply chains
// stay conditional, both at returns and at a join.
@test
fn costly_float_arms_keep_their_branch() {
    let arms: []str = [
        "  v3 = fadd.f64 v1, v2\n",
        "  v3 = fdiv.f64 v1, v2\n",
        "  v3 = fsqrt.f64 v1\n",
        "  v3 = fmul.f64 v1, v2\n  v4 = fmul.f64 v3, v2\n  v5 = fmul.f64 v4, v2\n",
    ];
    for join in 0..2 {
        for i in 0..arms.len() {
            let mut src = String::from_str(
                "lir ptr 8\nsym @f fn global\nfn @f\n  sig (i8, f64, f64) -> f64\nb0(v0: i8, v1: f64, v2: f64):\n  br v0, b1, b2\nb1:\n",
            );
            src.push_str(arms[i]);
            let result = if i == 3 {
                5
            } else {
                3
            };
            if join == 0 {
                src.format_into("  ret v{}\nb2:\n  ret v2\n", result);
            } else {
                src.format_into(
                    "  jmp b3(v{})\nb2:\n  jmp b3(v2)\nb3(v{}: f64):\n  ret v{}\n",
                    result,
                    result + 1,
                    result + 1,
                );
            }
            let (_, after) = optimized(&src);
            let text = text_of(&after, "f");
            assert_eq(text.contains("br "), i != 0);
            assert_eq(text.contains("select.f64"), i == 0);
        }
    }
}

// A stepping iterator's loop: a flag only the first iteration sees set, an `Option` slot its `next`
// writes as a tag byte (`None`) or as its tag widened to a word over that byte (`Some`). The word's
// store spans the tag's field, so the slot becomes values (`lir::promote`); the jump that only passes
// them on and the test of the tag thread away (`Opt::thread`): no slot access and no tag test is left.
// In `wide`, a word load reads bytes only the word's store writes: its slot keeps its memory.
@test
fn a_tag_stored_as_a_word_over_its_byte_promotes_and_threads() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @steps fn global
sym @wide fn global
fn @steps
  sig (i64) -> i64
  slot s0 size 16 align 3
b0(v0: i64):
  v1 = iconst.i8 0
  v2 = iconst.i64 0
  v3 = slotaddr s0
  v4 = iconst.i64 1
  v5 = iconst.i64 3
  v6 = iconst.i8 1
  jmp b1(v2, v2, v6)
b1(v7: i64, v8: i64, v9: i8):
  v10 = xor.i8 v9, v6
  br v10, b2, b6(v8)
b2:
  v11 = icmp.ult v8, v0
  br v11, b3, b5(v8)
b3:
  v12 = sub.i64 v0, v8
  v13 = icmp.uge v12, v5
  br v13, b4, b5(v0)
b4:
  v14 = add.i64 v8, v5
  jmp b6(v14)
b5(v15: i64):
  store v6, v3 align 0
  store v2, v3+8 align 0
  jmp b9(v15, v9)
b6(v16: i64):
  v17 = icmp.ult v16, v0
  br v17, b7, b8(v6, v2, v16)
b7:
  v18 = add.i64 v16, v4
  jmp b8(v1, v16, v18)
b8(v19: i8, v20: i64, v21: i64):
  v22 = zext.i64 v19
  store v22, v3 align 0
  store v20, v3+8 align 0
  jmp b9(v21, v1)
b9(v23: i64, v24: i8):
  v25 = load.i8 v3 align 0
  v26 = icmp.eq v25, v1
  br v26, b11, b10
b10:
  ret v7
b11:
  v27 = load.i64 v3+8 align 3
  v28 = add.i64 v7, v27
  jmp b1(v28, v23, v24)
fn @wide
  sig (i64, i8) -> i64
  slot s0 size 8 align 3
b0(v0: i64, v1: i8):
  v2 = slotaddr s0
  v3 = iconst.i8 1
  br v1, b1, b2
b1:
  store v3, v2 align 0
  jmp b3
b2:
  store v0, v2 align 3
  jmp b3
b3:
  v4 = load.i8 v2 align 0
  v5 = load.i64 v2 align 3
  v6 = zext.i64 v4
  v7 = add.i64 v5, v6
  ret v7
)",
    );
    let s = text_of(&a, "steps");
    assert(!s.contains("load") && !s.contains("store"), s.as_str());
    assert(!s.contains("icmp.eq"), s.as_str());
    let cases: [u64; 4] = [0, 1, 5, 10];
    let want: [u64; 4] = [0, 0, 4, 12];
    for c in 0..4 {
        let x: [u64; 1] = [cases[c]];
        same_result(&b, &a, "steps", x[0..1], want[c]);
    }
    let y: [u64; 2] = [0x123456789, 0];
    same_result(&b, &a, "wide", y[0..2], 0x123456789 + 0x89);
}

// The same loop once its slot is values: a block that only jumps on with the values it takes (the
// join of a branch whose sides differ in three of them, too many selects) is threaded through; then
// every edge into the tag's test passes a constant tag, the test threads along each, though blocks
// below its `Some` side read its other parameters (`Opt::apart`: one block only that side enters
// dominates them). No tag test is left.
@test
fn jumps_that_pass_parameters_on_thread() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @steps fn global
fn @steps
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i8 0
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 3
  v5 = iconst.i8 1
  jmp b1(v2, v2, v5)
b1(v6: i64, v7: i64, v8: i8):
  v9 = xor.i8 v8, v5
  br v9, b2, b6(v7)
b2:
  v10 = icmp.ult v7, v0
  br v10, b3, b5(v7)
b3:
  v11 = sub.i64 v0, v7
  v12 = icmp.uge v11, v4
  br v12, b4, b5(v0)
b4:
  v13 = add.i64 v7, v4
  jmp b6(v13)
b5(v14: i64):
  jmp b9(v14, v8, v5, v2)
b6(v15: i64):
  v16 = icmp.ult v15, v0
  br v16, b7, b8(v5, v2, v15)
b7:
  v17 = add.i64 v15, v3
  jmp b8(v1, v15, v17)
b8(v18: i8, v19: i64, v20: i64):
  jmp b9(v20, v1, v18, v19)
b9(v21: i64, v22: i8, v23: i8, v24: i64):
  v25 = icmp.eq v23, v1
  br v25, b11, b10
b10:
  ret v6
b11:
  v26 = icmp.ult v24, v0
  br v26, b12, b10
b12:
  v27 = add.i64 v6, v24
  jmp b1(v27, v21, v22)
)",
    );
    let s = text_of(&a, "steps");
    assert(!s.contains("icmp.eq"), s.as_str());
    let cases: [u64; 4] = [0, 1, 5, 10];
    let want: [u64; 4] = [0, 0, 4, 12];
    for c in 0..4 {
        let x: [u64; 1] = [cases[c]];
        same_result(&b, &a, "steps", x[0..1], want[c]);
    }
}

// A rare block that only jumps on holds the mark of its edge (a hinted branch's rare side into a block
// the other side enters too): the edge from the warm block is not threaded through it, so the mark
// stays.
@test
fn a_rare_block_that_only_jumps_is_not_threaded_through() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @leaf fn global noinline
sym @hinted fn global
fn @leaf
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 3
  v2 = mul.i64 v0, v1
  ret v2
fn @hinted
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = icmp.sgt v0, v1
  br v3, b1, b2
b1:
  v4 = call.i64 @leaf(v0) : (i64) -> i64
  jmp b3(v4)
b2: unlikely
  jmp b3(v2)
b3(v5: i64):
  v6 = add.i64 v5, v2
  ret v6
)",
    );
    let s = text_of(&a, "hinted");
    assert(s.contains(": unlikely"), s.as_str());
    let cases: [u64; 2] = [5, 0];
    let want: [u64; 2] = [16, 2];
    for c in 0..2 {
        let x: [u64; 1] = [cases[c]];
        same_result(&b, &a, "hinted", x[0..1], want[c]);
    }
}

// A branch on a parameter every edge into its block passes as a constant threads along each edge,
// though two blocks below its taken side read the block's other parameters: the block only that side
// enters dominates both (`Opt::apart`, the readers' nearest common dominator). No block is left that
// branches on the parameter alone.
@test
fn a_branch_threads_past_readers_its_side_dominates() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @found fn global
fn @found
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i8 0
  v2 = iconst.i8 1
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 3
  jmp b1(v3, v3, v2)
b1(v6: i64, v7: i64, v8: i8):
  v9 = xor.i8 v8, v2
  br v9, b2, b5(v7)
b2:
  v10 = icmp.ult v7, v0
  br v10, b3, b7(v7, v8, v1, v3)
b3:
  v11 = sub.i64 v0, v7
  v12 = icmp.uge v11, v5
  br v12, b4, b7(v0, v8, v1, v3)
b4:
  v13 = add.i64 v7, v5
  jmp b5(v13)
b5(v14: i64):
  v15 = icmp.ult v14, v0
  br v15, b6, b7(v14, v1, v1, v3)
b6:
  v16 = add.i64 v14, v4
  jmp b7(v16, v1, v2, v14)
b7(v17: i64, v18: i8, v19: i8, v20: i64):
  br v19, b9, b8
b8:
  ret v6
b9:
  v21 = icmp.uge v20, v0
  br v21, b11, b10
b10:
  v22 = add.i64 v6, v20
  jmp b1(v22, v17, v18)
b11:
  ret v3
)",
    );
    let s = text_of(&a, "found");
    assert(!s.contains("i8, v"), s.as_str());
    let cases: [u64; 4] = [0, 1, 5, 10];
    let want: [u64; 4] = [0, 0, 4, 12];
    for c in 0..4 {
        let x: [u64; 1] = [cases[c]];
        same_result(&b, &a, "found", x[0..1], want[c]);
    }
}

// Inserts of one scalar into every lane of a vector, in any order, are its splat; inserts that leave a lane
// of the vector inserted into are not.
@test
fn inserts_of_one_scalar_into_every_lane_are_a_splat() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @every fn global
sym @three fn global
fn @every
  sig (i32) -> i32
b0(v0: i32):
  v1 = wconst.v4i32 0x700000007, 0x700000007
  v2 = vinsert.2.v4i32 v1, v0
  v3 = vinsert.0.v4i32 v2, v0
  v4 = vinsert.3.v4i32 v3, v0
  v5 = vinsert.1.v4i32 v4, v0
  v6 = vop.reduce_add.i32 (v5)
  ret v6
fn @three
  sig (i32) -> i32
b0(v0: i32):
  v1 = wconst.v4i32 0x700000007, 0x700000007
  v2 = vinsert.0.v4i32 v1, v0
  v3 = vinsert.1.v4i32 v2, v0
  v4 = vinsert.2.v4i32 v3, v0
  v5 = vop.reduce_add.i32 (v4)
  ret v5
)",
    );
    let e = text_of(&a, "every");
    assert(e.contains("splat.v4i32 v0") && !e.contains("vinsert"), e.as_str());
    let t = text_of(&a, "three");
    assert(!t.contains("splat"), t.as_str());
    let x: [u64; 1] = [5];
    same_result(&b, &a, "every", x[0..1], 20);
    same_result(&b, &a, "three", x[0..1], 22);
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

// A vector of 8-byte lanes over a slot read and written as 4-byte words (x86-64's `__m128i` over a `[u32;
// 4]`) becomes a vector of 4-byte lanes: the slot promotes, its words read as lanes and written as inserts.
@test
fn a_vector_slot_of_narrower_words_promotes() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @words fn global
fn @words
  sig (i64, i32) -> i32
  slot s0 size 16 align 3
b0(v0: i64, v1: i32):
  v2 = slotaddr s0
  v3 = splat.v2i64 v0
  v4 = iconst.i64 8070450533590106112
  v5 = vinsert.1.v2i64 v3, v4
  store v5, v2 align 3
  store v1, v2+4 align 2
  v6 = load.v2i64 v2 align 3
  v7 = add.v2i64 v6, v5
  store v7, v2 align 3
  v8 = load.i32 v2 align 2
  v9 = load.i32 v2+4 align 2
  v10 = load.i32 v2+12 align 2
  v11 = add.i32 v8, v9
  v12 = xor.i32 v11, v10
  ret v12
)",
    );
    let c = text_of(&a, "words");
    assert(!c.contains("slot"), c.as_str());
    let args: [u64; 2] = [0x0000000380000001, 9];
    let mut e = leval::Eval::new(&b);
    let r = e.run(b.find_symbol("words"), args[0..2]);
    same_result(&b, &a, "words", args[0..2], r.value);
}

// The parts of a wider vector a slot holds (`lir::wide`'s parts of a whole vector) stay loads of the slot:
// no lane by lane build of each part.
@test
fn a_part_of_a_wider_vector_field_stays_a_load() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @parts fn global
fn @parts
  sig (i32, i32) -> i32
  slot s0 size 32 align 4
b0(v0: i32, v1: i32):
  v2 = slotaddr s0
  v3 = splat.v8i32 v0
  v4 = vinsert.6.v8i32 v3, v1
  store v4, v2 align 4
  v5 = load.v4i32 v2 align 4
  v6 = load.v4i32 v2+16 align 4
  v7 = add.v4i32 v5, v6
  v8 = vextract.2.i32 v7
  ret v8
)",
    );
    let c = text_of(&a, "parts");
    assert(!c.contains("vinsert.0.v4i32"), c.as_str());
    let args: [u64; 2] = [7, 9];
    let mut e = leval::Eval::new(&b);
    let r = e.run(b.find_symbol("parts"), args[0..2]);
    assert(r.value == 16, "parts: lane 2 of the sum is 7 + 9");
    same_result(&b, &a, "parts", args[0..2], r.value);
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

// Inserts of every lane of one vector (a sum: lanes of a load read as loads), each into its own lane, are
// that vector, also through the secret marks the constant-time check reads (the vector takes one mark);
// inserts that move a lane are not.
@test
fn inserts_of_a_vectors_own_lanes_are_the_vector() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @plain fn global
sym @marked fn global
sym @moved fn global
fn @plain
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.v4i32 v0 align 2
  v2 = add.v4i32 v1, v1
  v3 = vextract.0.i32 v2
  v4 = vextract.1.i32 v2
  v5 = vextract.2.i32 v2
  v6 = vextract.3.i32 v2
  v7 = wconst.v4i32 0x0, 0x0
  v8 = vinsert.0.v4i32 v7, v3
  v9 = vinsert.1.v4i32 v8, v4
  v10 = vinsert.2.v4i32 v9, v5
  v11 = vinsert.3.v4i32 v10, v6
  v12 = vop.reduce_add.i32 (v11)
  ret v12
fn @marked
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.v4i32 v0 align 2
  v2 = add.v4i32 v1, v1
  v3 = vextract.0.i32 v2
  v4 = vextract.1.i32 v2
  v5 = vextract.2.i32 v2
  v6 = vextract.3.i32 v2
  v7 = secret.i32 v3
  v8 = secret.i32 v4
  v9 = secret.i32 v5
  v10 = secret.i32 v6
  v11 = wconst.v4i32 0x0, 0x0
  v12 = vinsert.0.v4i32 v11, v7
  v13 = vinsert.1.v4i32 v12, v8
  v14 = vinsert.2.v4i32 v13, v9
  v15 = vinsert.3.v4i32 v14, v10
  v16 = vop.reduce_add.i32 (v15)
  ret v16
fn @moved
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.v4i32 v0 align 2
  v2 = add.v4i32 v1, v1
  v3 = vextract.0.i32 v2
  v4 = vextract.1.i32 v2
  v5 = vextract.2.i32 v2
  v6 = vextract.3.i32 v2
  v7 = wconst.v4i32 0x0, 0x0
  v8 = vinsert.0.v4i32 v7, v4
  v9 = vinsert.1.v4i32 v8, v3
  v10 = vinsert.2.v4i32 v9, v5
  v11 = vinsert.3.v4i32 v10, v6
  v12 = vop.reduce_add.i32 (v11)
  ret v12
)",
    );
    let p = text_of(&a, "plain");
    assert(!p.contains("vinsert") && !p.contains("vextract"), p.as_str());
    let m = text_of(&a, "marked");
    assert(!m.contains("vinsert") && m.contains("secret.v4i32"), m.as_str());
    let v = text_of(&a, "moved");
    assert(v.contains("vinsert"), v.as_str());
    let _ = b;
}

// A sum of four adjacent loads packs into a vector and its lane sum (`reduce_add`) where a halving step of
// the lane sum costs nothing past the addition it replaces (`Package.vec_reduce` 0), not where it costs 4
// (wasm32's shuffle through a local). The result stays.
@test
fn lane_sums_pack_where_they_are_cheap() {
    let text = M"(lir ptr 8
sym @sum4 fn global noinline
sym @drive fn global
sym @arr data global
fn @sum4
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.i32 v0 align 2
  v2 = load.i32 v0+4 align 2
  v3 = load.i32 v0+8 align 2
  v4 = load.i32 v0+12 align 2
  v5 = add.i32 v1, v2
  v6 = add.i32 v5, v3
  v7 = add.i32 v6, v4
  ret v7
fn @drive
  sig () -> i32
b0:
  v0 = symaddr @arr
  v1 = call.i32 @sum4(v0) : (ptr) -> i32
  ret v1
data @arr size 16 align 2 bytes 07000000fdffffffa0860100ffffff7f
)";
    let mut err = String::new();
    let b = lparse::parse(text, &mut err).unwrap();
    let none = Vector::<bool>::new();
    let steps: [u8; 2] = [0, 4];
    for k in 0..2usize {
        let mut a = lparse::parse(text, &mut err).unwrap();
        a.vec_reduce = steps[k];
        lrun::optimize(
            &mut a,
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
                    vector: 4,
                    interleave: 4,
                    fin: 0,
                },
            },
        );
        let t = text_of(&a, "sum4");
        assert(t.contains("reduce_add") == (k == 0), t.as_str());
        let none_args: []u64 = [];
        same_result(&b, &a, "drive", none_args, 2147583651);
    }
}

// The element-wise sum of two aggregates of four `f32`s into a third: where the calling convention passes
// such an aggregate one element per register (`Package.hfa_regs`, AAPCS64), its loads and the result's
// stores stay scalars, which the native backend takes from and returns in those registers; elsewhere they
// pack into vectors (`lir::slp`).
@test
fn float_aggregates_in_registers_do_not_pack() {
    let text = M"(lir ptr 8
sym @add4 fn global noinline
sym @drive fn global
fn @add4
  layout l0 size 16 align 2 [0 f32, 4 f32, 8 f32, 12 f32]
  sig (l0, l0) -> l0
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.f32 v0 align 2
  v4 = load.f32 v0+4 align 2
  v5 = load.f32 v0+8 align 2
  v6 = load.f32 v0+12 align 2
  v7 = load.f32 v1 align 2
  v8 = load.f32 v1+4 align 2
  v9 = load.f32 v1+8 align 2
  v10 = load.f32 v1+12 align 2
  v11 = fadd.f32 v3, v7
  v12 = fadd.f32 v4, v8
  v13 = fadd.f32 v5, v9
  v14 = fadd.f32 v6, v10
  store v11, v2 align 2
  store v12, v2+4 align 2
  store v13, v2+8 align 2
  store v14, v2+12 align 2
  ret
fn @drive
  layout l0 size 16 align 2 [0 f32, 4 f32, 8 f32, 12 f32]
  sig (i32) -> i32
  slot s0 size 16 align 2
  slot s1 size 16 align 2
  slot s2 size 16 align 2
b0(v0: i32):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = sitofp.f32 v0
  v5 = fconst.f32 0x3fc00000
  store v4, v1 align 2
  store v5, v1+4 align 2
  store v4, v1+8 align 2
  store v5, v1+12 align 2
  store v5, v2 align 2
  store v5, v2+4 align 2
  store v4, v2+8 align 2
  store v4, v2+12 align 2
  call @add4(v1, v2, v3) : (l0, l0) -> l0
  v6 = load.f32 v3+8 align 2
  v7 = fptosi.i32 v6
  ret v7
)";
    let mut err = String::new();
    let b = lparse::parse(text, &mut err).unwrap();
    let none = Vector::<bool>::new();
    let packs: []bool = [false, true];
    for k in 0..2usize {
        let mut a = lparse::parse(text, &mut err).unwrap();
        a.hfa_regs = packs[k];
        lrun::optimize(
            &mut a,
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
                    vector: 4,
                    interleave: 4,
                    fin: 0,
                },
            },
        );
        let t = text_of(&a, "add4");
        assert(t.contains("v4f32") != packs[k], t.as_str());
        let x: []u64 = [7];
        same_result(&b, &a, "drive", x, 14);
    }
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

// `optimized` for a target of `vector`-byte vectors that chains conditional comparisons when `ccmp` and
// pairs no accesses.
fn optimized_target(text: str, vector: u32, ccmp: bool) (Package, Package) {
    let mut err = String::new();
    let q = lparse::parse(text, &mut err);
    assert(q.is_some(), err.as_str());
    let before = q.unwrap();
    let mut after = lparse::parse(text, &mut err).unwrap();
    after.cpu.vector = vector;
    after.ccmp = ccmp;
    after.apairs = false;
    let none = Vector::<bool>::new();
    // Straight-line values pack where vectors interleave (`lir::slp`).
    let nv: u32 = if vector != 0 {
        2
    } else {
        0
    };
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
                vector: nv,
                interleave: nv,
                fin: 0,
            },
        },
    );
    verified(&after);
    return (before, after);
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

// Stores of a value and of that value plus 1 to 7 at consecutive places pack as vector sums of the value
// in every lane and the constants (the value's lane adds 0), on a target of 16-byte vectors; on a target
// that pairs scalar stores (`Package.apairs`) the scalar stores stay, which take as few instructions.
@test
fn a_value_and_its_neighbours_pack_with_an_identity_lane() {
    let text = M"(lir ptr 8
sym @mk fn global
fn @mk
  sig (i64, ptr) -> void
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 1
  v3 = iconst.i64 2
  v4 = iconst.i64 3
  v5 = iconst.i64 4
  v6 = iconst.i64 5
  v7 = iconst.i64 6
  v8 = iconst.i64 7
  v9 = add.i64 v0, v2
  v10 = add.i64 v0, v3
  v11 = add.i64 v0, v4
  v12 = add.i64 v0, v5
  v13 = add.i64 v0, v6
  v14 = add.i64 v0, v7
  v15 = add.i64 v0, v8
  store v0, v1 align 3
  store v9, v1+8 align 3
  store v10, v1+16 align 3
  store v11, v1+24 align 3
  store v12, v1+32 align 3
  store v13, v1+40 align 3
  store v14, v1+48 align 3
  store v15, v1+56 align 3
  ret
)";
    let (b, a) = optimized_target(text, 16, false);
    let m = text_of(&a, "mk");
    assert(count_of(&m, "add.v2i64") == 4 && count_of(&m, "store") == 4, m.as_str());
    let mut err = String::new();
    let mut p = lparse::parse(text, &mut err).unwrap();
    p.cpu.vector = 16;
    p.apairs = true;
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
                vector: 2,
                interleave: 2,
                fin: 0,
            },
        },
    );
    let q = text_of(&p, "mk");
    assert(!q.contains("v2i64"), q.as_str());
    let _ = b;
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

// The loads of the first loop of printed body `m`: the blocks from the latest one a branch goes back to
// through that branch's block, in the text's order.
fn loop_loads(m: str) u32 {
    let mut labels = Vector::<str>::new();
    let mut loads = Vector::<u32>::new();
    for l in m.lines() {
        if l.starts_with("b") {
            let mut e: usize = 1;
            while e < l.len() && l.byte_at(e) >= b'0' && l.byte_at(e) <= b'9' {
                e += 1;
            }
            labels.push(l.slice(0, e));
            loads.push(0);
            continue;
        }
        if labels.len() == 0 {
            continue;
        }
        let k = loads.len() - 1;
        if l.contains("= load") {
            loads[k] += 1;
        }
        if l.contains(" br ") || l.contains(" jmp ") {
            // The header is the latest block before the branch it names: an exit may come earlier.
            for d in 0..k + 1 {
                let x = k - d;
                let (open, comma, gap) = (
                    format(" {}(", labels[x]),
                    format(" {},", labels[x]),
                    format(" {} ", labels[x])
                );
                if l.contains(&open) || l.contains(&comma) || l.contains(&gap) {
                    let mut n: u32 = 0;
                    for y in x..k + 1 {
                        n += loads[y];
                    }
                    return n;
                }
            }
        }
    }
    return 0;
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

// A chain of branches to one block, each block between them one `==` test of one value, is one branch on
// their `or` (`common_true`), which the bit test of the constants' mask then decides: at most one `br`, a
// shift, no `icmp.eq`. The value is the same for each input.
@test
fn an_or_chain_of_equalities_is_one_bit_test() {
    let (before, after) = optimized(
        M"(lir ptr 8
sym @chain fn global
fn @chain
  sig (i8) -> i32
b0(v0: i8):
  v1 = iconst.i8 12
  v2 = icmp.eq v0, v1
  br v2, b4, b1
b1:
  v3 = iconst.i8 13
  v4 = icmp.eq v0, v3
  br v4, b4, b2
b2:
  v5 = iconst.i8 14
  v6 = icmp.eq v0, v5
  br v6, b4, b3
b3:
  v7 = iconst.i8 21
  v8 = icmp.eq v0, v7
  br v8, b4, b5
b4:
  v9 = iconst.i32 7
  ret v9
b5:
  v10 = iconst.i32 0
  ret v10
)",
    );
    let t = text_of(&after, "chain");
    assert(count_of(&t, " br ") <= 1 && t.as_str().contains("lshr") && !t.as_str().contains("icmp.eq"), t.as_str());
    for x in 0..70u64 {
        let want: u64 = if x == 12 || x == 13 || x == 14 || x == 21 {
            7
        } else {
            0
        };
        same_result(&before, &after, "chain", [x], want);
    }
}

// A pointer's constant index, an index plus a constant, and an index times a constant whose product with
// the scale does not fit 64 bits fold without overflow (`simplify`): each address is the same modulo 2^64.
@test
fn huge_index_constants_fold_without_overflow() {
    let (before, after) = optimized(
        M"(lir ptr 8
sym @at_const fn global
sym @at_sum fn global
sym @at_product fn global
fn @at_const
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = iconst.i64 4611686018427387905
  v2 = ptradd v0, v1 * 4
  v3 = ptrtoint.i64 v2
  ret v3
fn @at_sum
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 4611686018427387905
  v3 = add.i64 v1, v2
  v4 = ptradd v0, v3 * 4
  v5 = ptrtoint.i64 v4
  ret v5
fn @at_product
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 9223372036854775807
  v3 = mul.i64 v1, v2
  v4 = ptradd v0, v3 * 4
  v5 = ptrtoint.i64 v4
  ret v5
)",
    );
    same_result(&before, &after, "at_const", [1000], 1004);
    same_result(&before, &after, "at_sum", [1000, 3], 1016);
    same_result(&before, &after, "at_product", [1000, 3], 988);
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

// A chain `c == a || c == b || c == d` whose edges pass the tests' values into a join merges into one branch
// on their `or` (`common_true`); the merged branch's false edge enters the join from a block the walk's
// predecessor list does not hold, so the join's parameter is not taken as the one value the listed edges
// pass (`same_args`): codes outside both chains stay false.
@test
fn a_merged_chain_leaves_its_join_its_false_edge() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f fn global
sym @core__SIMD_REDUCE_AND data global
sym @core__SIMD_REDUCE_OR data global
sym @core__SIMD_REDUCE_XOR data global
sym @core__SIMD_REDUCE_ADD data global
sym @core__SIMD_REDUCE_MIN data global
sym @core__SIMD_REDUCE_MAX data global
data @core__SIMD_REDUCE_AND size 1 align 0 ro bytes 4d
data @core__SIMD_REDUCE_OR size 1 align 0 ro bytes 4e
data @core__SIMD_REDUCE_XOR size 1 align 0 ro bytes 4f
data @core__SIMD_REDUCE_ADD size 1 align 0 ro bytes 3f
data @core__SIMD_REDUCE_MIN size 1 align 0 ro bytes 47
data @core__SIMD_REDUCE_MAX size 1 align 0 ro bytes 48
fn @f
  sig (i8, i8, i8, i8, i8, i32, i8, i32, i32) -> i8
b0(v0: i8, v1: i8, v2: i8, v3: i8, v4: i8, v5: i32, v6: i8, v7: i32, v8: i32):
  v9 = iconst.i32 0
  v10 = iconst.i32 8
  v11 = iconst.i32 16
  v12 = iconst.i8 1
  v13 = symaddr @core__SIMD_REDUCE_OR
  v14 = symaddr @core__SIMD_REDUCE_XOR
  v15 = symaddr @core__SIMD_REDUCE_ADD
  v16 = symaddr @core__SIMD_REDUCE_MIN
  v17 = symaddr @core__SIMD_REDUCE_MAX
  v18 = iconst.i32 2
  v19 = iconst.i8 0
  v20 = symaddr @core__SIMD_REDUCE_AND
  v21 = or.i8 v3, v3
  v22 = or.i8 v4, v4
  br v22, b1, b3(v22)
b1:
  v23 = or.i32 v5, v5
  v24 = icmp.eq v23, v10
  br v24, b3(v24), b2
b2:
  v25 = or.i32 v5, v5
  v26 = icmp.eq v25, v11
  jmp b3(v26)
b3(v27: i8):
  v28 = xor.i8 v27, v12
  br v28, b5(v28), b4
b4:
  v29 = or.i8 v6, v6
  jmp b5(v29)
b5(v30: i8):
  br v30, b7(v30), b6
b6:
  v31 = or.i32 v7, v7
  v32 = or.i32 v8, v8
  v33 = icmp.ne v31, v32
  jmp b7(v33)
b7(v34: i8):
  br v34, b23, b8
b8:
  v35 = or.i32 v8, v8
  v36 = or.i32 v5, v5
  v37 = icmp.eq v35, v9
  br v37, b24, b25
b9:
  v38 = load.i8 v13 align 0
  v39 = icmp.eq v0, v38
  jmp b10(v39)
b10(v40: i8):
  br v40, b12(v40), b11
b11:
  v41 = load.i8 v14 align 0
  v42 = icmp.eq v0, v41
  jmp b12(v42)
b12(v43: i8):
  br v43, b22(v43), b13
b13:
  v44 = load.i8 v15 align 0
  v45 = icmp.eq v0, v44
  br v45, b15(v45), b14
b14:
  v46 = load.i8 v16 align 0
  v47 = icmp.eq v0, v46
  jmp b15(v47)
b15(v48: i8):
  br v48, b17(v48), b16
b16:
  v49 = load.i8 v17 align 0
  v50 = icmp.eq v0, v49
  jmp b17(v50)
b17(v51: i8):
  br v51, b18, b22(v51)
b18:
  v52 = icmp.eq v35, v10
  br v52, b19, b21(v52)
b19:
  v53 = load.i8 v15 align 0
  v54 = icmp.ne v0, v53
  br v54, b21(v54), b20
b20:
  v55 = icmp.ne v59, v18
  jmp b21(v55)
b21(v56: i8):
  v57 = xor.i8 v56, v12
  jmp b22(v57)
b22(v58: i8):
  ret v58
b23:
  ret v19
b24: cold
  panic "attempt to divide by zero"
b25:
  v59 = udiv.i32 v36, v35
  v60 = load.i8 v20 align 0
  v61 = icmp.eq v0, v60
  br v61, b10(v61), b9)",
    );
    for c in [0u64, 62, 63, 64, 70, 71, 72, 73, 76, 77, 78, 79, 80] {
        let want: u64 = if c == 63 || c == 71 || c == 72 || c == 77 || c == 78 || c == 79 {
            1
        } else {
            0
        };
        same_result(&b, &a, "f", [c, 17, 1, 1, 1, 16, 0, 2, 2], want);
    }
}

// `a && b` decides between four loads from consecutive addresses and four constants for a join's
// parameters: the block that tests `a` and the block that tests `b` take the one edge of the block that
// only jumped to the join with the constants (one record for both), the parameters pack into two
// vectors, and each block passes a wide constant that its own edge can read (the body verifies: each use
// is dominated by its definition).
@test
fn a_packed_joins_constants_dominate_each_edge() {
    let text = M"(lir ptr 8
sym @f fn global
fn @f
  sig (ptr, ptr, ptr, i64) -> void
b0(v0: ptr, v1: ptr, v2: ptr, v3: i64):
  v4 = iconst.i64 0
  v5 = iconst.i64 -4294967296
  v6 = iconst.i64 1
  v7 = load.i64 v2+16 align 3
  v8 = icmp.ne v7, v6
  br v8, b1, b7
b1:
  v9 = load.i64 v1 align 0
  v10 = load.i64 v1+8 align 0
  v11 = load.i64 v1+16 align 0
  v12 = load.i64 v1+24 align 0
  v13 = icmp.eq v3, v4
  br v13, b2, b4
b2:
  v14 = load.i64 v2 align 3
  v15 = icmp.uge v3, v14
  br v15, b6, b3
b3:
  v16 = load.i64 v2+8 align 3
  v17 = icmp.eq v16, v3
  br v17, b5(v9, v10, v11, v12), b4
b4:
  jmp b5(v4, v4, v5, v4)
b5(v18: i64, v19: i64, v20: i64, v21: i64):
  store v18, v0 align 0
  store v19, v0+8 align 0
  store v20, v0+16 align 0
  store v21, v0+24 align 0
  ret
b6: unlikely
  unreachable
b7:
  ret
)";
    let mut err = String::new();
    let mut p = lparse::parse(text, &mut err).unwrap();
    p.cpu.vector = 16;
    p.apairs = false;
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
                vector: 2,
                interleave: 2,
                fin: 0,
            },
        },
    );
    verified(&p);
    let t = text_of(&p, "f");
    assert(t.contains("load.v2i64"), t.as_str());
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

// Two blocks that end the program the same way (the failure paths of two copies of one checked access:
// each fills a slot of its own and calls the same function with it) are one block, which both branches
// enter. The second block's slot address comes from a block that does not reach the first branch: the
// shared block reads a copy of it in the entry. `other` fails with another value: its two blocks stay.
@test
fn blocks_that_end_the_program_alike_are_one() {
    let (_, a) = optimized(
        M"(lir ptr 8
sym @fail fn global ext
sym @f fn global
sym @other fn global
fn @f
  sig (i64, i64, i64) -> i64
  slot s0 size 16 align 3
  slot s1 size 16 align 3
b0(v0: i64, v1: i64, v2: i64):
  v3 = icmp.uge v0, v2
  br v3, b2, b1
b1:
  v4 = slotaddr s1
  v5 = icmp.uge v1, v2
  br v5, b4, b3
b2: unlikely
  v6 = slotaddr s0
  v7 = iconst.i64 7
  store v7, v6 align 3
  store v7, v6+8 align 3
  call @fail(v6) : (ptr) -> void
  unreachable
b3:
  v8 = add.i64 v0, v1
  ret v8
b4: unlikely
  v9 = iconst.i64 7
  store v9, v4 align 3
  store v9, v4+8 align 3
  call @fail(v4) : (ptr) -> void
  unreachable
fn @other
  sig (i64, i64, i64) -> i64
  slot s0 size 16 align 3
  slot s1 size 16 align 3
b0(v0: i64, v1: i64, v2: i64):
  v3 = icmp.uge v0, v2
  br v3, b2, b1
b1:
  v4 = icmp.uge v1, v2
  br v4, b4, b3
b2: unlikely
  v5 = slotaddr s0
  v6 = iconst.i64 7
  store v6, v5 align 3
  call @fail(v5) : (ptr) -> void
  unreachable
b3:
  v7 = add.i64 v0, v1
  ret v7
b4: unlikely
  v8 = slotaddr s1
  v9 = iconst.i64 8
  store v9, v8 align 3
  call @fail(v8) : (ptr) -> void
  unreachable
)",
    );
    verified(&a);
    let f = text_of(&a, "f");
    assert_eq(count_of(&f, "call @fail"), 1);
    assert_eq(count_of(&f, "slot s"), 1);
    let o = text_of(&a, "other");
    assert_eq(count_of(&o, "call @fail"), 2);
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

// Two branches that take one edge (what `thread` leaves of two edges through a block that only jumps),
// which passes a pointer's `ptrtoint` to a parameter every edge passes one to: the parameter becomes a
// pointer and each edge passes the pointer itself, the shared edge's argument rewritten once
// (`ptr_params`). `@pick` reads through the pointer its two arguments select.
@test
fn a_shared_edges_pointer_argument_is_rewritten_once() {
    let src = M"(lir ptr 8
sym @cell fn global
sym @pick fn global
fn @cell
  sig (ptr, i64, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64):
  v3 = ptradd v0+8
  v4 = ptrtoint.i64 v3
  v5 = ptradd v0+16
  v6 = ptrtoint.i64 v5
  v7 = iconst.i64 0
  v8 = icmp.ne v1, v7
  br v8, b1, b3(v4)
b1:
  v9 = load.ptr v0 align 3
  v10 = load.i64 v9 align 3
  v11 = icmp.ne v10, v7
  br v11, b2, b3(v4)
b2:
  store v2, v0+24 align 3
  jmp b3(v6)
b3(v12: i64):
  v13 = inttoptr.ptr v12
  v14 = load.i64 v13 align 3
  ret v14
fn @pick
  slot s0 size 32 align 3
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = ptradd v2+24
  v4 = iconst.i64 11
  v5 = iconst.i64 22
  store v3, v2 align 3
  store v4, v2+8 align 3
  store v5, v2+16 align 3
  store v1, v2+24 align 3
  v6 = call.i64 @cell(v2, v0, v1) : (ptr, i64, i64) -> i64
  ret v6
)";
    let mut err = String::new();
    let b = lparse::parse(src, &mut err).unwrap();
    let mut a = lparse::parse(src, &mut err).unwrap();
    // The second branch takes the first one's edge into the last block.
    let cell = a.find_symbol("cell");
    let body = a.bodies.index_mut(a.syms[cell as usize].def as usize);
    let mut edge = NONE;
    for i in 0..body.insts.len() {
        if body.insts[i].op == O_BR {
            if edge == NONE {
                edge = body.insts[i].c;
            } else {
                body.insts.index_mut(i).c = edge;
            }
        }
    }
    let none = Vector::<bool>::new();
    lrun::optimize(
        &mut a,
        &none,
        lopt::Config {
            inline: il::NONE_INLINES,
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
    verified(&a);
    let a00: [u64; 2] = [0, 0];
    let a10: [u64; 2] = [1, 0];
    let a11: [u64; 2] = [1, 1];
    same_result(&b, &a, "pick", a00[0..2], 11);
    same_result(&b, &a, "pick", a10[0..2], 11);
    same_result(&b, &a, "pick", a11[0..2], 22);
    let text = text_of(&a, "cell");
    assert(text.as_str().find("inttoptr") < 0 && text.as_str().find("ptrtoint") < 0, text.as_str());
}

// A branch on a flag's `xor` with 1 (`!f`) is a branch on the flag, its edges swapped: `@neg` tests its
// `bool` parameter itself and no `xor` is left. A parameter that is no `bool` keeps the `xor` (`@raw`: 2
// gives 3, which is true). Each argument gives what it gave.
@test
fn a_branch_on_a_negated_flag_tests_the_flag() {
    let src = M"(lir ptr 8
sym @neg fn global
sym @raw fn global
sym @run fn global
fn @neg
  sig (i8, ptr) -> i64
  bool p0
b0(v0: i8, v1: ptr):
  v2 = iconst.i8 1
  v3 = xor.i8 v0, v2
  br v3, b1, b2
b1:
  v4 = iconst.i64 7
  store v4, v1 align 3
  ret v4
b2:
  v5 = iconst.i64 9
  ret v5
fn @raw
  sig (i8, ptr) -> i64
b0(v0: i8, v1: ptr):
  v2 = iconst.i8 1
  v3 = xor.i8 v0, v2
  br v3, b1, b2
b1:
  v4 = iconst.i64 7
  store v4, v1 align 3
  ret v4
b2:
  v5 = iconst.i64 9
  ret v5
fn @run
  slot s0 size 8 align 3
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 0
  store v3, v2 align 3
  v4 = trunc.i8 v0
  v5 = icmp.ne v1, v3
  br v5, b1, b2
b1:
  v6 = call.i64 @raw(v4, v2) : (i8, ptr) -> i64
  jmp b3(v6)
b2:
  v7 = call.i64 @neg(v4, v2) : (i8, ptr) -> i64
  jmp b3(v7)
b3(v8: i64):
  v9 = load.i64 v2 align 3
  v10 = add.i64 v8, v9
  ret v10
)";
    let mut err = String::new();
    let b = lparse::parse(src, &mut err).unwrap();
    let mut a = lparse::parse(src, &mut err).unwrap();
    let none = Vector::<bool>::new();
    lrun::optimize(
        &mut a,
        &none,
        lopt::Config {
            inline: il::NONE_INLINES,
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
    verified(&a);
    let neg = text_of(&a, "neg");
    assert(neg.as_str().find("xor") < 0 && neg.as_str().find("br v0, ") >= 0, neg.as_str());
    let raw = text_of(&a, "raw");
    assert(raw.as_str().find("xor.i8 v0") >= 0, raw.as_str());
    let n0: [u64; 2] = [0, 0];
    let n1: [u64; 2] = [1, 0];
    let r0: [u64; 2] = [0, 1];
    let r2: [u64; 2] = [2, 1];
    same_result(&b, &a, "run", n0[0..2], 14);
    same_result(&b, &a, "run", n1[0..2], 9);
    same_result(&b, &a, "run", r0[0..2], 14);
    same_result(&b, &a, "run", r2[0..2], 14);
}

// A call's `bool` result (`i8.b` in its signature) is 0 or 1: a branch on its inversion (`xor` with 1)
// is a branch on the result with the sides exchanged. The result of a call whose signature does not say
// so may be any byte, so its `xor` stays.
@test
fn a_calls_bool_result_is_zero_or_one() {
    for flagged in 0..2 {
        let mark = if flagged == 1 {
            ".b"
        } else {
            ""
        };
        let pred_body = if flagged == 1 {
            "  v1 = iconst.i64 3\n  v2 = icmp.ugt v0, v1\n  ret v2"
        } else {
            "  v1 = iconst.i64 3\n  v2 = icmp.ugt v0, v1\n  v3 = zext.i64 v2\n  v4 = symaddr @btab\n  v5 = ptradd v4, v3 * 1\n  v6 = load.i8 v5 align 0 volatile\n  ret v6"
        };
        let text = format(
            M"(lir ptr 8
sym @btab data global
sym @pred fn global noinline
sym @use fn global
data @btab size 2 align 0 bytes 0001
fn @pred
  sig (i64) -> i8{}
b0(v0: i64):
{}
fn @use
  sig (i64) -> i64
b0(v0: i64):
  v1 = call.i8 @pred(v0) : (i64) -> i8{}
  v2 = iconst.i8 1
  v3 = xor.i8 v1, v2
  v4 = iconst.i64 10
  v5 = iconst.i64 20
  br v3, b1, b2
b1:
  ret v4
b2:
  ret v5
)",
            mark,
            pred_body,
            mark,
        );
        let (b, a) = optimized(&text);
        let s = text_of(&a, "use");
        assert_eq(s.contains("xor"), flagged == 0);
        let cases: [u64; 2] = [1, 9];
        let want: [u64; 2] = [10, 20];
        for c in 0..2 {
            let x: [u64; 1] = [cases[c]];
            same_result(&b, &a, "use", x[0..1], want[c]);
        }
    }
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

// The join of an `||` chain returns its parameter: each side of the chain's last branch returns as a
// return diamond takes it, though the join has other predecessors, and the second range test becomes one
// comparison (`range_placed`): `c - '0' <=u 9 || c - 'a' <=u 5` with no branch.
@test
fn a_range_test_of_an_or_chain_join_is_one_comparison() {
    let src = M"(lir ptr 8
sym @hex fn global
fn @hex
  sig (i8) -> i8
b0(v0: i8):
  v1 = iconst.i8 48
  v2 = sub.i8 v0, v1
  v3 = iconst.i8 9
  v4 = icmp.ule v2, v3
  v5 = iconst.i8 1
  br v4, b3(v5), b1
b1:
  v6 = iconst.i8 97
  v7 = icmp.uge v0, v6
  v8 = iconst.i8 0
  br v7, b2, b3(v8)
b2:
  v9 = iconst.i8 102
  v10 = icmp.ule v0, v9
  jmp b3(v10)
b3(v11: i8):
  ret v11
)";
    let (b, a) = optimized(src);
    let tt = text_of(&a, "hex");
    let t = tt.as_str();
    assert(t.find(" br ") < 0, tt.as_str());
    assert(t.find("icmp.uge") < 0, tt.as_str());
    let cs: [u64; 10] = [48, 57, 97, 102, 103, 47, 58, 96, 0, 255];
    let want: [u64; 10] = [1, 1, 1, 1, 0, 0, 0, 0, 0, 0];
    for k in 0..10usize {
        let x: [u64; 1] = [cs[k]];
        same_result(&b, &a, "hex", x[0..1], want[k]);
    }
}

// Checks of one length that fail into one block, with nothing between them that writes memory or traps,
// are one check (`coalesce_checks`): the first fails as the chain would and the others pass. A chain of
// lengths at most constants is one `n <=u 3`; a chain of indices `i`, `i + 1`, `i + 2` below a length of
// at most `isize::MAX` is one test of `i` and `i + 2`. A store between two checks keeps both: a panic may
// unwind, and the first store is seen.
const CHECK_CHAINS: str = M"(lir ptr 8
sym @four fn global
sym @window fn global
sym @stores fn global
fn @four
  sig (i64) -> i64
  slot s0 size 32 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 1
  store v2, v1 align 3
  v3 = iconst.i64 2
  store v3, v1+8 align 3
  v4 = iconst.i64 4
  store v4, v1+16 align 3
  v5 = iconst.i64 8
  store v5, v1+24 align 3
  v6 = iconst.i64 0
  v7 = icmp.eq v0, v6
  br v7, b2, b1
b1:
  v8 = icmp.ule v0, v2
  br v8, b2, b3
b2: unlikely
  panic "index out of bounds"
b3:
  v9 = load.i64 v1 align 3
  v10 = load.i64 v1+8 align 3
  v11 = xor.i64 v9, v10
  v12 = icmp.ule v0, v3
  br v12, b2, b4
b4:
  v13 = load.i64 v1+16 align 3
  v14 = xor.i64 v11, v13
  v15 = iconst.i64 3
  v16 = icmp.ule v0, v15
  br v16, b2, b5
b5:
  v17 = load.i64 v1+24 align 3
  v18 = xor.i64 v14, v17
  ret v18
fn @window
  sig (i64, i64) -> i64
  range p1 u 0 8
  slot s0 size 64 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 1
  store v3, v2 align 3
  v4 = iconst.i64 2
  store v4, v2+8 align 3
  v5 = iconst.i64 3
  store v5, v2+16 align 3
  v6 = iconst.i64 4
  store v6, v2+24 align 3
  v7 = iconst.i64 5
  store v7, v2+32 align 3
  v8 = iconst.i64 6
  store v8, v2+40 align 3
  v9 = iconst.i64 7
  store v9, v2+48 align 3
  v10 = iconst.i64 8
  store v10, v2+56 align 3
  v11 = icmp.uge v0, v1
  br v11, b2, b1
b1:
  v12 = add.i64 v0, v3
  v13 = icmp.uge v12, v1
  br v13, b2, b3
b2: unlikely
  panic "index out of bounds"
b3:
  v14 = ptradd v2, v0 * 8
  v15 = load.i64 v14 align 3
  v16 = load.i64 v14+8 align 3
  v17 = xor.i64 v15, v16
  v18 = add.i64 v0, v4
  v19 = icmp.uge v18, v1
  br v19, b2, b4
b4:
  v20 = load.i64 v14+16 align 3
  v21 = xor.i64 v17, v20
  ret v21
fn @stores
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.eq v1, v2
  br v3, b2, b1
b1:
  v4 = iconst.i8 17
  store v4, v0 align 0
  v5 = iconst.i64 1
  v6 = icmp.ule v1, v5
  br v6, b2, b3
b2: unlikely
  panic "index out of bounds"
b3:
  v7 = iconst.i8 34
  store v7, v0+1 align 0
  ret
)";

@test
fn a_chain_of_checks_of_one_length_is_one_check() {
    let (b, a) = optimized(CHECK_CHAINS);
    let four = text_of(&a, "four");
    assert(count_of(&four, " br ") == 1 && count_of(&four, " icmp.") == 1, four.as_str());
    let window = text_of(&a, "window");
    assert(count_of(&window, " br ") == 1, window.as_str());
    let stores = text_of(&a, "stores");
    assert(count_of(&stores, " br ") == 2, stores.as_str());
    for n in 0..4u64 {
        let args: []u64 = [n];
        same_panic(&b, &a, "four", args);
    }
    for n in [4u64, 9] {
        let args: []u64 = [n];
        same_result(&b, &a, "four", args, 15);
    }
    let fails: [u64; 12] = [0, 2, 6, 8, 7, 8, 8, 8, 0xFFFFFFFFFFFFFFFF, 8, 0xFFFFFFFFFFFFFFFE, 8];
    for k in 0..6 {
        let args = fails[2 * k..2 * k + 2];
        same_panic(&b, &a, "window", args);
    }
    let first: []u64 = [0, 3];
    same_result(&b, &a, "window", first, 1 ^ 2 ^ 3);
    let last: []u64 = [5, 8];
    same_result(&b, &a, "window", last, 6 ^ 7 ^ 8);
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

// A chain of four checks of `i + c` against one length, with a store after each, runs a copy without the
// checks where one test shows all pass (`clone_checks`): the stores are there twice (but the last, which
// the walk then sinks into the block after both), the chain's checks once. Where a check fails, the chain runs and fails at that check; where all pass, both write the same.
const CHECK_CLONES: str = M"(lir ptr 8
sym @offsets fn global
fn @offsets
  sig (i64, i64) -> i64
  range p1 u 0 16
  slot s0 size 128 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 1
  v4 = iconst.i64 3
  v5 = iconst.i64 5
  v6 = iconst.i64 8
  v7 = iconst.i64 77
  v8 = iconst.i8 0
  v9 = iconst.i64 128
  memset v2, v8, v9
  v10 = add.i64 v0, v3
  v11 = icmp.uge v10, v1
  br v11, b2, b1
b1:
  v12 = ptradd v2, v0 * 8
  store v7, v12+8 align 3
  v13 = add.i64 v0, v4
  v14 = icmp.uge v13, v1
  br v14, b2, b3
b2: unlikely
  panic "index out of bounds"
b3:
  store v7, v12+24 align 3
  v15 = add.i64 v0, v5
  v16 = icmp.uge v15, v1
  br v16, b2, b4
b4:
  store v7, v12+40 align 3
  v17 = add.i64 v0, v6
  v18 = icmp.uge v17, v1
  br v18, b2, b5
b5:
  store v7, v12+64 align 3
  v19 = load.i64 v2+64 align 3
  v20 = load.i64 v2+72 align 3
  v21 = add.i64 v19, v20
  v22 = load.i64 v12+8 align 3
  v23 = add.i64 v21, v22
  ret v23
)";

@test
fn a_chain_of_checks_with_stores_runs_a_copy_without_them() {
    let (b, a) = optimized(CHECK_CLONES);
    let t = text_of(&a, "offsets");
    assert(count_of(&t, "store ") >= 7 && count_of(&t, "panic") == 1, t.as_str());
    // (i, n): all pass, or pass as the sums wrap past the type's top (the chain runs).
    let ok: [u64; 8] = [0, 9, 1, 16, 7, 16, 0xFFFFFFFFFFFFFFFF, 16];
    for k in 0..4 {
        let args = ok[2 * k..2 * k + 2];
        let mut e = leval::Eval::new(&b);
        let o = e.run(b.find_symbol("offsets"), args);
        assert_eq(o.kind, leval::EV_OK);
        same_result(&b, &a, "offsets", args, o.value);
    }
    // The last fails, the first fails, the third fails.
    let bad: [u64; 6] = [8, 16, 15, 16, 12, 16];
    for k in 0..3 {
        let args = bad[2 * k..2 * k + 2];
        same_panic(&b, &a, "offsets", args);
    }
}

// A training run's block counts guide the build (`lrun::profile_use`): a function the profile does not
// name never ran and is cold; one it names, whole or past a module prefix the counting build added, ran
// and goes to the hot text; a profile that names no function of the package changes nothing. The parser
// (`profile_parse`) adds up the block counts of a function's lines, gives none for a line of one count and
// skips a line that is not counts.
@test
fn a_profile_makes_the_functions_that_never_ran_cold() {
    let text = M"(lir ptr 8
sym @hot fn global
sym @warm fn global
sym @never fn global
fn @hot
  sig () -> i64
b0:
  v0 = iconst.i64 1
  ret v0
fn @warm
  sig () -> i64
b0:
  v0 = iconst.i64 2
  ret v0
fn @never
  sig () -> i64
b0:
  v0 = iconst.i64 3
  ret v0
)";
    let mut err = String::new();
    let mut pk = lparse::parse(text, &mut err).unwrap();
    let other = profile_parse("other\t4\n");
    assert(!lrun::profile_use(&mut pk, &other), "a profile of another program");
    assert(!pk.syms[pk.find_symbol("never") as usize].cold, "unchanged");
    let blocks = profile_parse("f\t1 0 2\nf\t3 0 0\nf\t9\ng\t5\nbad\t1 x\nnone\t\n");
    let f = blocks.get(&fnv("f")).unwrap();
    assert(f.len() == 3 && f[0] == 4 && f[1] == 0 && f[2] == 2, "block counts add up");
    assert(blocks.get(&fnv("g")).unwrap().len() == 0 && blocks.get(&fnv("bad")).is_none(), "totals and bad lines");
    assert(blocks.get(&fnv("none")).is_none(), "a line without counts");
    let ran = profile_parse("hot\t903\nmain__warm\t6\n");
    assert(lrun::profile_use(&mut pk, &ran), "the profile");
    let hot = pk.syms[pk.find_symbol("hot") as usize];
    let warm = pk.syms[pk.find_symbol("warm") as usize];
    let never = pk.syms[pk.find_symbol("never") as usize];
    assert(!hot.cold && !warm.cold && never.cold, "cold marks");
    assert(
        hot.hot && warm.hot && !never.hot && hot.sect == NONE && warm.sect == NONE && never.sect == NONE,
        "hot marks",
    );
}

// A region whose every path ends the program moves to a cold function of its own (`lopt::outline_cold`):
// the body calls it with the values it reads, the constants among them made again there. A region of too
// few instructions stays.
const COLD_REGION: str = M"(lir ptr 8
sym @f fn global
sym @report fn global
fn @f
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 7
  v3 = icmp.ult v0, v1
  br v3, b1, b2
b1:
  ret v0
b2:
  v4 = add.i64 v0, v2
  v5 = mul.i64 v4, v1
  v6 = add.i64 v5, v2
  v7 = mul.i64 v6, v0
  v8 = add.i64 v7, v1
  v9 = mul.i64 v8, v2
  v10 = add.i64 v9, v0
  v11 = mul.i64 v10, v1
  v12 = add.i64 v11, v2
  v13 = mul.i64 v12, v0
  call @report(v13) : (i64) -> void
  unreachable
)";

@test
fn an_error_path_moves_to_a_cold_function() {
    let mut err = String::new();
    let mut pk = lparse::parse(COLD_REGION, &mut err).unwrap();
    lopt::outline_cold(&mut pk);
    let c = pk.find_symbol("f.cold0");
    assert(c != NONE && pk.syms[c as usize].cold && pk.syms[c as usize].def != NONE, "the cold function");
    verified(&pk);
    let mut f = String::new();
    lprint::print_body(&pk, "f", &pk.bodies[pk.syms[pk.find_symbol("f") as usize].def as usize], &mut f);
    assert(f.as_str().contains("call @f.cold0(v0, v1)") && !f.as_str().contains("mul"), f.as_str());
    let mut g = String::new();
    lprint::print_body(&pk, "f.cold0", &pk.bodies[pk.syms[c as usize].def as usize], &mut g);
    assert(g.as_str().contains("iconst.i64 7") && g.as_str().contains("call @report"), g.as_str());
    // Without enough instructions the region stays.
    let short = M"(lir ptr 8
sym @f fn global
sym @report fn global
fn @f
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.ult v0, v1
  br v2, b1, b2
b1:
  ret v0
b2:
  v3 = mul.i64 v0, v1
  call @report(v3) : (i64) -> void
  unreachable
)";
    let mut ps = lparse::parse(short, &mut err).unwrap();
    lopt::outline_cold(&mut ps);
    assert(ps.find_symbol("f.cold0") == NONE, "a short region stays");
}

// An unlikely region (`BLOCK_UNLIKELY`) entered from a likely block moves to a cold function too
// (`lopt::outline_cold`): one that goes on to one block returns the value it passes there, which the entry
// passes on; one that returns returns the body's value, which the entry returns. A body whose rest
// addresses a slot keeps its region: the function could write the slot.
const COLD_RETURNS: str = M"(lir ptr 8
sym @g fn global
sym @h fn global
sym @s fn global
sym @mix fn global
fn @g
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.ult v0, v1
  br v2, b2(v0), b1
b1: unlikely
  v3 = iconst.i64 7
  v4 = mul.i64 v0, v3
  v5 = call.i64 @mix(v4) : (i64) -> i64
  v6 = add.i64 v5, v1
  v7 = call.i64 @mix(v6) : (i64) -> i64
  v8 = mul.i64 v7, v0
  v9 = call.i64 @mix(v8) : (i64) -> i64
  v10 = xor.i64 v9, v5
  v11 = call.i64 @mix(v10) : (i64) -> i64
  v12 = add.i64 v11, v7
  v13 = call.i64 @mix(v12) : (i64) -> i64
  jmp b2(v13)
b2(v14: i64):
  v15 = add.i64 v14, v1
  ret v15
fn @h
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.ult v0, v1
  br v2, b2, b1
b1: unlikely
  v3 = iconst.i64 7
  v4 = mul.i64 v0, v3
  v5 = call.i64 @mix(v4) : (i64) -> i64
  v6 = add.i64 v5, v1
  v7 = call.i64 @mix(v6) : (i64) -> i64
  v8 = mul.i64 v7, v0
  v9 = call.i64 @mix(v8) : (i64) -> i64
  v10 = xor.i64 v9, v5
  v11 = call.i64 @mix(v10) : (i64) -> i64
  v12 = add.i64 v11, v7
  v13 = call.i64 @mix(v12) : (i64) -> i64
  ret v13
b2:
  ret v1
fn @s
  sig (i64, i64) -> i64
  slot s0 size 8 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  store v1, v2+0 align 3
  v3 = icmp.ult v0, v1
  br v3, b2, b1
b1: unlikely
  v4 = iconst.i64 7
  v5 = mul.i64 v0, v4
  v6 = call.i64 @mix(v5) : (i64) -> i64
  v7 = add.i64 v6, v1
  v8 = call.i64 @mix(v7) : (i64) -> i64
  v9 = mul.i64 v8, v0
  v10 = call.i64 @mix(v9) : (i64) -> i64
  v11 = xor.i64 v10, v6
  v12 = call.i64 @mix(v11) : (i64) -> i64
  v13 = add.i64 v12, v8
  v14 = call.i64 @mix(v13) : (i64) -> i64
  ret v14
b2:
  v15 = load.i64 v2+0 align 3
  ret v15
)";

@test
fn an_unlikely_path_moves_to_a_cold_function_that_returns() {
    let mut err = String::new();
    let parsed = lparse::parse(COLD_RETURNS, &mut err);
    assert(parsed.is_some(), err.as_str());
    let mut pk = parsed.unwrap();
    lopt::outline_cold(&mut pk);
    verified(&pk);
    for name in ["g", "h"] {
        let c = pk.find_symbol(format("{}.cold0", name).as_str());
        assert(c != NONE && pk.syms[c as usize].cold, name);
        let mut f = String::new();
        lprint::print_body(&pk, name, &pk.bodies[pk.syms[pk.find_symbol(name) as usize].def as usize], &mut f);
        assert(
            f.as_str().contains(format("call.i64 @{}.cold0(v0, v1)", name).as_str()) && !f.as_str().contains("@mix"),
            f.as_str(),
        );
        let mut g = String::new();
        lprint::print_body(&pk, "", &pk.bodies[pk.syms[c as usize].def as usize], &mut g);
        assert(g.as_str().contains("-> i64") && g.as_str().contains("ret v"), g.as_str());
    }
    assert(pk.find_symbol("s.cold0") == NONE, "a body whose rest addresses a slot keeps its region");
}

// A branch's odds (`BR_ODDS`) print and parse, stay with its edges when its comparison turns over, and
// follow its edges when a branch on a flag's `!` becomes one on the flag with its edges swapped
// (`br_swap`).
const ODDS: str = M"(lir ptr 8
sym @pick fn global
sym @flip fn global
sym @side fn global noinline
fn @side
  sig (i64) -> i64
b0(v0: i64):
  v1 = mul.i64 v0, v0
  ret v1
fn @pick
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.ult v0, v1
  v3 = iconst.i8 1
  v4 = xor.i8 v2, v3
  br v4, b1, b2 odds 100
b1:
  v5 = call.i64 @side(v0) : (i64) -> i64
  ret v5
b2:
  ret v1
fn @flip
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = load.i8 v0 align 0 bool
  v3 = iconst.i8 1
  v4 = xor.i8 v2, v3
  br v4, b1, b2 odds 100
b1:
  v5 = call.i64 @side(v1) : (i64) -> i64
  ret v5
b2:
  ret v1
)";

@test
fn a_branch_keeps_its_odds_with_its_edges() {
    let (_, o) = optimized(ODDS);
    let t = text_of(&o, "pick");
    assert(t.as_str().contains("icmp.uge") && t.as_str().contains("odds 100"), t.as_str());
    let f = text_of(&o, "flip");
    assert(f.as_str().contains("odds 65434"), f.as_str());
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

// A float comparison of an integer's bits against a parameter: the sign-test rewrite (`sign_test`)
// reads its second operand's instruction only when it is one. The comparison stays.
@test
fn a_bit_comparison_against_a_parameter_stays() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (i64, f64) -> i64
b0(v0: i64, v1: f64):
  v2 = bitcast.f64 v0
  v3 = fcmp.olt v2, v1
  v4 = zext.i64 v3
  ret v4
)",
    );
    let t = text_of(&a, "f");
    assert(t.contains("fcmp.olt"), t.as_str());
    // 1.0 < 2.0 and 3.0 < 2.0, the second argument as its bits.
    let lt: []u64 = [0x3FF0000000000000, 0x4000000000000000];
    same_result(&b, &a, "f", lt, 1);
    let ge: []u64 = [0x4008000000000000, 0x4000000000000000];
    same_result(&b, &a, "f", ge, 0);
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

// `icmp.eq/ne (trunc a), 0` drops the truncation when `a`'s high bits are already known zero, and
// `lshr(trunc(lshr(x, 32)), 16)` folds into one `lshr.i64 x, 48`.
@test
fn trunc_zero_and_chained_lshr_simplify() {
    let src = M"(lir ptr 8
sym @bit31 fn global
sym @byte6 fn global
fn @bit31
  sig (i64) -> i8
b0(v0: i64):
  v1 = iconst.i64 2147483648
  v2 = and.i64 v0, v1
  v3 = trunc.i32 v2
  v4 = iconst.i32 0
  v5 = icmp.ne v3, v4
  ret v5
fn @byte6
  sig (i64) -> i8
b0(v0: i64):
  v1 = iconst.i64 32
  v2 = lshr.i64 v0, v1
  v3 = trunc.i32 v2
  v4 = iconst.i32 16
  v5 = lshr.i32 v3, v4
  v6 = trunc.i8 v5
  ret v6
)";
    let (before, after) = optimized(src);
    let b31 = text_of(&after, "bit31");
    assert(b31.as_str().find("trunc.") < 0, b31.as_str());
    let b6 = text_of(&after, "byte6");
    assert_eq(count_of(&b6, "lshr."), 1);
    assert(b6.as_str().find("iconst.i64 48") >= 0, b6.as_str());
    let vals: [u64; 4] = [0, 0x80000000u64, 0x005d_0000_0000_0000u64, 0xFFAB_CDEF_8000_0001u64];
    for v in vals {
        let mut e = leval::Eval::new(&before);
        let args: [u64; 1] = [v];
        same_result(&before, &after, "bit31", args[0..1], e.run(before.find_symbol("bit31"), args[0..1]).value);
        same_result(&before, &after, "byte6", args[0..1], e.run(before.find_symbol("byte6"), args[0..1]).value);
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

// `W - (x & (W - 1))` under `x & (W - 1) != 0` lies in `1..W - 1`, so its shift-bounds trap folds away;
// without the nonzero guard `W - 0 == W` still traps.
@test
fn shift_width_minus_masked_nonzero_drops_trap() {
    let (before, after) = optimized(
        M"(lir ptr 8
sym @guarded fn global
sym @unguarded fn global
fn @guarded
  sig (i64, i64, i8) -> i64
b0(v0: i64, v1: i64, v2: i8):
  v3 = iconst.i64 63
  v4 = iconst.i64 64
  v5 = iconst.i64 0
  v6 = and.i64 v1, v3
  v7 = icmp.ne v6, v5
  v8 = sub.i64 v4, v6
  v9 = icmp.uge v8, v4
  v10 = and.i8 v7, v2
  br v10, b1, b4(v5)
b1:
  br v9, b2, b3
b2: cold
  panic "shift overflow"
b3:
  v11 = lshr.i64 v0, v8
  jmp b4(v11)
b4(v12: i64):
  ret v12
fn @unguarded
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 63
  v3 = iconst.i64 64
  v4 = and.i64 v1, v2
  v5 = sub.i64 v3, v4
  v6 = icmp.uge v5, v3
  br v6, b1, b2
b1: cold
  panic "shift overflow"
b2:
  v7 = lshr.i64 v0, v5
  ret v7
)",
    );
    let g = text_of(&after, "guarded");
    assert(!g.contains("panic"), g.as_str());
    let u = text_of(&after, "unguarded");
    assert(u.contains("panic"), u.as_str());
    for n in [0u64, 1, 7, 63, 64, 65] {
        let s = n & 63;
        let want = if s != 0 {
            0xF000000000000000u64 >> 64 - s
        } else {
            0u64
        };
        let args1: [u64; 3] = [0xF000000000000000u64, n, 1u64];
        let args0: [u64; 3] = [0xF000000000000000u64, n, 0u64];
        same_result(&before, &after, "guarded", args1[0..3], want);
        same_result(&before, &after, "guarded", args0[0..3], 0u64);
    }
}

// Dominating equality (`x == 0`), complement bounds (`4 - (ls + 1)` and `4 - (ls + 2)` under `4 - (ls + 1) != 0`),
// and non-wrapping upper bounds (`ls + 3 < 4` -> `ls == 0`) fold post-unroll dead checks and `neg(0)`.
@test
fn pinned_zero_and_complement_bounds_fold_post_unroll_checks() {
    let (before, after) = optimized(
        M"(lir ptr 8
sym @neg_zero fn global
sym @complement_bounds fn global
sym @add_upper_back fn global
fn @neg_zero
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 4
  v3 = icmp.ne v0, v1
  br v3, b4(v0), b1
b1:
  v4 = neg.i64 v0
  v5 = icmp.uge v4, v2
  br v5, b4(v2), b2
b2:
  v6 = icmp.ne v4, v1
  br v6, b4(v2), b3
b3:
  v7 = iconst.i64 7
  jmp b4(v7)
b4(v8: i64):
  ret v8
fn @complement_bounds
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 256
  v2 = iconst.i64 6
  v3 = iconst.i64 1
  v4 = iconst.i64 2
  v5 = iconst.i64 4
  v6 = iconst.i64 0
  v7 = icmp.uge v0, v1
  br v7, b5(v6), b1
b1:
  v8 = lshr.i64 v0, v2
  v9 = add.i64 v8, v3
  v10 = add.i64 v8, v4
  v11 = sub.i64 v5, v9
  v12 = icmp.uge v11, v5
  br v12, b5(v5), b2
b2:
  v13 = icmp.ne v11, v6
  br v13, b3, b5(v11)
b3:
  v14 = sub.i64 v5, v10
  v15 = icmp.uge v14, v5
  br v15, b5(v5), b4
b4:
  jmp b5(v14)
b5(v16: i64):
  ret v16
fn @add_upper_back
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 256
  v2 = iconst.i64 6
  v3 = iconst.i64 3
  v4 = iconst.i64 4
  v5 = iconst.i64 0
  v6 = icmp.uge v0, v1
  br v6, b3(v5), b1
b1:
  v7 = lshr.i64 v0, v2
  v8 = add.i64 v7, v3
  v9 = icmp.uge v8, v4
  br v9, b3(v7), b2
b2:
  v10 = add.i64 v7, v4
  v11 = icmp.ult v10, v4
  v12 = zext.i64 v11
  jmp b3(v12)
b3(v13: i64):
  ret v13
)",
    );
    let nz = text_of(&after, "neg_zero");
    assert(!nz.contains("neg.") && count_of(&nz, "icmp.") == 1, nz.as_str());
    for x in [0u64, 1, 2] {
        let a: [u64; 1] = [x];
        same_result(
            &before,
            &after,
            "neg_zero",
            a[0..1],
            if x == 0 {
                7
            } else {
                x
            },
        );
    }
    let cb = text_of(&after, "complement_bounds");
    assert(count_of(&cb, "icmp.uge") == 1, cb.as_str());
    for x in [0u64, 63, 64, 128, 192, 255, 256] {
        let want = if x >= 256 {
            0u64
        } else {
            let ls = x >> 6;
            let s1 = 3 - ls;
            if s1 != 0 {
                2 - ls
            } else {
                0
            }
        };
        let a: [u64; 1] = [x];
        same_result(&before, &after, "complement_bounds", a[0..1], want);
    }
    let ab = text_of(&after, "add_upper_back");
    assert(!ab.contains("addo.") && !ab.contains("icmp.ult"), ab.as_str());
    for x in [0u64, 63, 64, 192, 255, 256] {
        let want = if x >= 256 || x >> 6 == 0 {
            0u64
        } else {
            x >> 6
        };
        let a: [u64; 1] = [x];
        same_result(&before, &after, "add_upper_back", a[0..1], want);
    }
}

// Differences and xors of values proved unequal (`!=`, `<u`, `>s`) are nonzero (`lbound`), so their
// `ctz`/`clz` counts stay below the bit width (`ubound`) and shift-bounds checks fold away; a select of
// bounded counts keeps their bound (`ubound`). When equality is not ruled out, the check stays.
@test
fn unequal_diff_and_select_counts_drop_shift_traps() {
    let (before, after) = optimized(
        M"(lir ptr 8
sym @ne_ctz fn global noinline
sym @ult_clz fn global noinline
sym @sgt_ctz fn global noinline
sym @ne_xor_clz fn global noinline
sym @min_ctz fn global noinline
sym @may_eq fn global noinline
fn @ne_ctz
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 64
  v3 = icmp.eq v0, v1
  br v3, b3, b1
b1:
  v4 = sub.i64 v1, v0
  v5 = ctz.i64 v4
  v6 = icmp.uge v5, v2
  br v6, b4, b2
b2:
  v7 = lshr.i64 v4, v5
  ret v7
b3:
  ret v0
b4: cold
  panic "shift"
fn @ult_clz
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 64
  v3 = icmp.ult v0, v1
  br v3, b1, b3
b1:
  v4 = sub.i64 v1, v0
  v5 = clz.i64 v4
  v6 = icmp.uge v5, v2
  br v6, b4, b2
b2:
  v7 = shl.i64 v4, v5
  ret v7
b3:
  ret v0
b4: cold
  panic "shift"
fn @sgt_ctz
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 64
  v3 = icmp.sgt v0, v1
  br v3, b1, b3
b1:
  v4 = sub.i64 v0, v1
  v5 = ctz.i64 v4
  v6 = icmp.uge v5, v2
  br v6, b4, b2
b2:
  v7 = lshr.i64 v4, v5
  ret v7
b3:
  ret v0
b4: cold
  panic "shift"
fn @ne_xor_clz
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 64
  v3 = icmp.ne v0, v1
  br v3, b1, b3
b1:
  v4 = xor.i64 v0, v1
  v5 = clz.i64 v4
  v6 = icmp.uge v5, v2
  br v6, b4, b2
b2:
  v7 = shl.i64 v4, v5
  ret v7
b3:
  ret v0
b4: cold
  panic "shift"
fn @min_ctz
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 64
  v4 = icmp.eq v0, v2
  br v4, b5, b1
b1:
  v5 = icmp.eq v1, v2
  br v5, b5, b2
b2:
  v6 = ctz.i64 v0
  v7 = ctz.i64 v1
  v8 = icmp.ult v6, v7
  v9 = select.i64 v8, v6, v7
  v10 = icmp.uge v9, v3
  br v10, b4, b3
b3:
  v11 = shl.i64 v0, v9
  ret v11
b4: cold
  panic "shift"
b5:
  ret v2
fn @may_eq
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 64
  v3 = sub.i64 v0, v1
  v4 = ctz.i64 v3
  v5 = icmp.uge v4, v2
  br v5, b2, b1
b1:
  v6 = lshr.i64 v3, v4
  ret v6
b2: cold
  panic "shift"
)",
    );
    for name in ["ne_ctz", "ult_clz", "sgt_ctz", "ne_xor_clz", "min_ctz"] {
        let t = text_of(&after, name);
        assert(!t.contains("panic"), t.as_str());
    }
    let me = text_of(&after, "may_eq");
    assert(me.contains("panic"), me.as_str());
    same_result(&before, &after, "ne_ctz", [12, 20], 1);
    same_result(&before, &after, "ne_ctz", [20, 12], 0x1FFFFFFFFFFFFFFF);
    same_result(&before, &after, "ult_clz", [4, 20], 0x8000000000000000);
    // Negative signed inputs: -2 >s -10, difference is 8, 8 >> 3 == 1.
    same_result(&before, &after, "sgt_ctz", [(-2i64) as u64, (-10i64) as u64], 1);
    same_result(&before, &after, "ne_xor_clz", [0x10, 0x18], 0x8000000000000000);
    same_result(&before, &after, "min_ctz", [48, 24], 48 << 3);
    same_result(&before, &after, "may_eq", [12, 4], 1);
}

// A loop diamond whose arms shift by counts proved below the width in the branching block's scope
// (`gcd_u64` pattern) drops its shift traps and if-converts into selects; a shift guarded only by the
// branch itself, an unguarded `a == b` difference, or a shift fed by a guarded load stays branched.
@test
fn diamond_if_converts_bounded_shifts_and_keeps_unguarded_ones() {
    let (before, after) = optimized(
        M"(lir ptr 8
sym @gcd fn global noinline
sym @guarded_shift fn global noinline
sym @may_eq_diamond fn global noinline
sym @guarded_load_shift fn global noinline
fn @gcd
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 64
  v4 = iconst.i32 0
  v5 = iconst.i32 1
  v6 = iconst.i32 128
  v7 = icmp.eq v0, v2
  br v7, b11, b1
b1:
  v8 = icmp.eq v1, v2
  br v8, b12, b2
b2:
  v9 = ctz.i64 v0
  v10 = ctz.i64 v1
  v11 = icmp.ult v9, v10
  v12 = select.i64 v11, v9, v10
  v13 = lshr.i64 v0, v9
  v14 = lshr.i64 v1, v10
  jmp b3(v13, v14, v4)
b3(v15: i64, v16: i64, v17: i32):
  v18 = icmp.slt v17, v6
  br v18, b4, b13(v15)
b4:
  v19 = icmp.eq v15, v16
  br v19, b13(v15), b5
b5:
  v20 = icmp.ugt v15, v16
  br v20, b6, b8
b6:
  v21 = sub.i64 v15, v16
  v22 = ctz.i64 v21
  v23 = icmp.uge v22, v3
  br v23, b14, b7
b7:
  v24 = lshr.i64 v21, v22
  jmp b10(v24, v16)
b8:
  v25 = sub.i64 v16, v15
  v26 = ctz.i64 v25
  v27 = icmp.uge v26, v3
  br v27, b14, b9
b9:
  v28 = lshr.i64 v25, v26
  jmp b10(v15, v28)
b10(v29: i64, v30: i64):
  v31 = add.i32 v17, v5
  jmp b3(v29, v30, v31)
b11:
  ret v1
b12:
  ret v0
b13(v32: i64):
  v33 = icmp.uge v12, v3
  br v33, b14, b15
b14: cold
  panic "shift"
b15:
  v34 = shl.i64 v32, v12
  ret v34
fn @guarded_shift
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 64
  v3 = iconst.i64 0
  v4 = icmp.ult v1, v2
  br v4, b1, b2
b1:
  v5 = lshr.i64 v0, v1
  jmp b3(v5)
b2:
  jmp b3(v3)
b3(v6: i64):
  ret v6
fn @may_eq_diamond
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.ugt v0, v1
  br v2, b1, b2
b1:
  v3 = sub.i64 v0, v1
  v4 = ctz.i64 v3
  v5 = lshr.i64 v3, v4
  jmp b3(v5)
b2:
  v6 = iconst.i64 0
  jmp b3(v6)
b3(v7: i64):
  ret v7
fn @guarded_load_shift
  sig (ptr, i8, i8) -> i8
  ref p0 1 readonly
b0(v0: ptr, v1: i8, v2: i8):
  v3 = iconst.i8 0
  v4 = icmp.ne v2, v3
  br v4, b1, b2
b1:
  v5 = load.i8 v0 align 0 range 3
  v6 = lshr.i8 v1, v5
  jmp b3(v6)
b2:
  jmp b3(v3)
b3(v7: i8):
  ret v7
)",
    );
    let g = text_of(&after, "gcd");
    assert(!g.contains("panic"), g.as_str());
    assert(count_of(&g, "select.i64") >= 3, g.as_str());
    let gs = text_of(&after, "guarded_shift");
    assert(!gs.contains("select"), gs.as_str());
    let me = text_of(&after, "may_eq_diamond");
    assert(!me.contains("select"), me.as_str());
    let gl = text_of(&after, "guarded_load_shift");
    assert(!gl.contains("select"), gl.as_str());
    same_result(&before, &after, "gcd", [48, 18], 6);
    same_result(&before, &after, "gcd", [0, 7], 7);
    same_result(&before, &after, "gcd", [7, 0], 7);
    same_result(&before, &after, "gcd", [1071, 462], 21);
    same_result(&before, &after, "gcd", [17, 13], 1);
    same_result(&before, &after, "gcd", [1u64 << 63, 1u64 << 60], 1u64 << 60);
    same_result(&before, &after, "guarded_shift", [0xFF00, 8], 0xFF);
    same_result(&before, &after, "guarded_shift", [0xFF00, 64], 0);
    same_result(&before, &after, "guarded_shift", [0xFF00, 100], 0);
    same_result(&before, &after, "may_eq_diamond", [20, 12], 1);
    same_result(&before, &after, "may_eq_diamond", [12, 12], 0);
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

// Identical differing parameter pairs in a diamond deduplicate into one select (folding 3+
// sign-extension words into one `ashr`), `trunc+icmp.eq 0` join blocks thread `addo`/`mulo`
// overflow flags directly and fold edge-arg selects, and `ctz(b - a)` reuses `ctz(a - b)`.
@test
fn r2_2_dedup_diamond_sign_select_trunc_thread_and_ctz_sub() {
    let lir = M"(lir ptr 8
sym @slow fn global noinline
sym @sign3 fn global
sym @checked_join fn global
sym @gcd_step fn global
fn @slow
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 99
  v2 = xor.i64 v0, v1
  ret v2
fn @sign3
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 -1
  v3 = icmp.slt v0, v1
  br v3, b1, b2
b1:
  jmp b3(v2, v2, v2)
b2:
  jmp b3(v1, v1, v1)
b3(v4: i64, v5: i64, v6: i64):
  v7 = add.i64 v4, v5
  v8 = add.i64 v7, v6
  ret v8
fn @checked_join
  sig (i64, i64, i8) -> i64
b0(v0: i64, v1: i64, v2: i8):
  v3 = iconst.i8 0
  v4 = iconst.i64 0
  br v2, b2, b1
b1:
  v5, v6 = addo.s.i64 v0, v1
  v7 = select.i64 v6, v4, v5
  v8 = zext.i64 v6
  jmp b3(v8, v7)
b2:
  v9, v10 = mulo.s.i64 v0, v1
  v11 = select.i64 v10, v4, v9
  v12 = zext.i64 v10
  jmp b3(v12, v11)
b3(v13: i64, v14: i64):
  v15 = trunc.i8 v13
  v16 = icmp.eq v15, v3
  br v16, b5, b4
b4:
  v17 = call.i64 @slow(v0) : (i64) -> i64
  ret v17
b5:
  v18 = iconst.i64 1
  v19 = add.i64 v14, v18
  ret v19
fn @gcd_step
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = sub.i64 v0, v1
  v3 = ctz.i64 v2
  v4 = lshr.i64 v2, v3
  v5, v6 = subo.u.i64 v1, v0
  v7 = ctz.i64 v5
  v8 = lshr.i64 v5, v7
  v9 = select.i64 v6, v4, v8
  ret v9
)";
    let (before, after) = optimized(lir);
    let s3 = text_of(&after, "sign3");
    assert(s3.contains("ashr.i64") && !s3.contains("br "), s3.as_str());
    let cj = text_of(&after, "checked_join");
    assert(!cj.contains("trunc.i8") && !cj.contains("select.i64"), cj.as_str());
    let gs = text_of(&after, "gcd_step");
    assert(count_of(&gs, "ctz.i64") == 1, gs.as_str());
    let neg: []u64 = [(-5i64) as u64];
    same_result(&before, &after, "sign3", neg, (-3i64) as u64);
    let pos: []u64 = [5];
    same_result(&before, &after, "sign3", pos, 0);
    let cj1: []u64 = [10, 20, 0];
    same_result(&before, &after, "checked_join", cj1, 31);
    let cj2: []u64 = [10, 20, 1];
    same_result(&before, &after, "checked_join", cj2, 201);
    let cj3: []u64 = [0x7FFFFFFFFFFFFFFFu64, 2, 0];
    same_result(&before, &after, "checked_join", cj3, 0x7FFFFFFFFFFFFFFFu64 ^ 99);
    let g1: []u64 = [48, 16];
    same_result(&before, &after, "gcd_step", g1, 1);
    let g2: []u64 = [16, 48];
    same_result(&before, &after, "gcd_step", g2, 1);
}

// Inside a loop, a compound comparison (`ar > au || (ar == au && r < u)`) selecting 3 values into a
// non-jump join merges via `common_true` and if-converts via `diamond` into 3 selects with no inner
// branch.
@test
fn r2_3_loop_compound_three_select_diamond() {
    let lir = M"(lir ptr 8
sym @sift fn global
fn @sift
  sig (i64, i32, i32, i64, i32, i32) -> i64
b0(v0: i64, v1: i32, v2: i32, v3: i64, v4: i32, v5: i32):
  v6 = iconst.i32 0
  v7 = iconst.i32 1
  jmp b1(v6, v0, v1, v2)
b1(v8: i32, v9: i64, v10: i32, v11: i32):
  v12 = icmp.ult v8, v5
  br v12, b2, b7
b2:
  v13 = icmp.ugt v3, v9
  br v13, b4, b3
b3:
  v14 = icmp.eq v3, v9
  v15 = icmp.ult v4, v10
  v16 = and.i8 v14, v15
  br v16, b4, b5(v9, v10, v11)
b4:
  v17 = add.i32 v11, v7
  jmp b5(v3, v4, v17)
b5(v18: i64, v19: i32, v20: i32):
  v21 = add.i32 v8, v7
  v22 = icmp.ult v21, v5
  br v22, b1(v21, v18, v19, v20), b6
b6:
  v23 = zext.i64 v19
  v24 = zext.i64 v20
  v25 = xor.i64 v18, v23
  v26 = xor.i64 v25, v24
  ret v26
b7:
  ret v9
)";
    let (before, after) = optimized(lir);
    let s = text_of(&after, "sift");
    assert(count_of(&s, "select.") == 3 && s.contains("or.i8"), s.as_str());
    let a1: []u64 = [10, 5, 1, 20, 3, 2];
    same_result(&before, &after, "sift", a1, 20 ^ 3 ^ 2);
    let a2: []u64 = [20, 5, 1, 20, 3, 2];
    same_result(&before, &after, "sift", a2, 20 ^ 3 ^ 2);
    let a3: []u64 = [20, 2, 1, 20, 3, 2];
    same_result(&before, &after, "sift", a3, 20 ^ 2 ^ 1);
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

// Identical cold/rare error tail blocks across multiple branches merge into one shared tail block
// (`dedup_tails`), eliminating duplicate cold call sequences.
@test
fn r3_6b_dedup_tails_merges_identical_cold_error_blocks() {
    let lir = M"(lir ptr 8
sym @fail fn global noinline
sym @f fn global noinline
sym @drive fn global
fn @fail
  sig (i64, i64) -> void
b0(v0: i64, v1: i64):
  panic "fail"
fn @f
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 10
  v4 = icmp.ugt v0, v3
  br v4, b1, b2
b1: unlikely
  v5 = iconst.i64 1
  v6 = iconst.i64 2
  call @fail(v5, v6) : (i64, i64) -> void
  unreachable
b2:
  v7 = icmp.ugt v1, v3
  br v7, b3, b4
b3: unlikely
  v8 = iconst.i64 1
  v9 = iconst.i64 2
  call @fail(v8, v9) : (i64, i64) -> void
  unreachable
b4:
  v10 = icmp.ugt v2, v3
  br v10, b5, b6
b5: unlikely
  v11 = iconst.i64 1
  v12 = iconst.i64 2
  call @fail(v11, v12) : (i64, i64) -> void
  unreachable
b6:
  v13 = add.i64 v0, v1
  v14 = add.i64 v13, v2
  ret v14
fn @drive
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = call.i64 @f(v0, v1, v2) : (i64, i64, i64) -> i64
  ret v3
)";
    let (before, after) = optimized(lir);
    let tf = text_of(&after, "f");
    assert_eq(count_of(&tf, "call @fail"), 1);
    let ok: []u64 = [2, 3, 4];
    same_result(&before, &after, "drive", ok, 9);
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

// `Opt::thread` must not assume a non-boolean `O_BR` condition equals `1` on the true edge.
@test
fn thread_branch_non_boolean_i8_does_not_fold_eq_one() {
    let lir = M"(lir ptr 8
sym @f fn global noinline
sym @drive fn global
fn @f
  sig (i8) -> i64
b0(v0: i8):
  br v0, b1, b2
b1:
  v1 = iconst.i8 1
  v2 = icmp.eq v0, v1
  br v2, b3, b4
b2:
  v3 = iconst.i64 30
  ret v3
b3:
  v4 = iconst.i64 10
  ret v4
b4:
  v5 = iconst.i64 20
  ret v5
fn @drive
  sig (i64) -> i64
b0(v0: i64):
  v1 = trunc.i8 v0
  v2 = call.i64 @f(v1) : (i8) -> i64
  ret v2
)";
    let (before, after) = optimized(lir);
    let a0: []u64 = [0];
    same_result(&before, &after, "drive", a0, 30);
    let a1: []u64 = [1];
    same_result(&before, &after, "drive", a1, 10);
    let a2: []u64 = [2];
    same_result(&before, &after, "drive", a2, 20);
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

// `bit_set` folds >= 3 `icmp.eq` leaves inside an `O_OR` tree that also contains a range test
// (`icmp.uge`) or shares equality leaves with another `O_OR` chain.
@test
fn bit_set_folds_mixed_or_chain_and_shared_leaves() {
    let lir = M"(lir ptr 8
sym @f fn global noinline
sym @drive fn global
fn @f
  sig (i8) -> i64
b0(v0: i8):
  v1 = iconst.i8 16
  v2 = iconst.i8 25
  v3 = iconst.i8 26
  v4 = iconst.i8 39
  v5 = iconst.i8 0
  v6 = iconst.i8 32
  v7 = icmp.eq v0, v1
  v8 = icmp.eq v0, v2
  v9 = icmp.eq v0, v3
  v10 = icmp.eq v0, v4
  v11 = or.i8 v7, v8
  v12 = or.i8 v11, v9
  v13 = or.i8 v12, v10
  v14 = icmp.eq v0, v5
  v15 = icmp.uge v0, v6
  v16 = or.i8 v14, v7
  v17 = or.i8 v16, v8
  v18 = or.i8 v17, v15
  v19 = zext.i64 v13
  v20 = zext.i64 v18
  v21 = iconst.i64 1
  v22 = shl.i64 v20, v21
  v23 = or.i64 v19, v22
  ret v23
fn @drive
  sig (i64) -> i64
b0(v0: i64):
  v1 = trunc.i8 v0
  v2 = call.i64 @f(v1) : (i8) -> i64
  ret v2
)";
    let (before, after) = optimized(lir);
    let tf = text_of(&after, "f");
    assert(count_of(&tf, "lshr.i64") >= 2, "both OR chains fold to bitmask tests");
    let cases: [u64; 8] = [0, 5, 16, 25, 26, 31, 32, 39];
    for x in cases {
        let a: []u64 = [x];
        let want1 = (x == 16 || x == 25 || x == 26 || x == 39) as u64;
        let want2 = (x == 0 || x == 16 || x == 25 || x >= 32) as u64;
        same_result(&before, &after, "drive", a, want1 | want2 << 1);
    }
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

// `nonnull` folds null checks on `symaddr`, `inbounds` `ptradd` of a nonnull base, `ptr.n`
// (`SIG_NONNULL`) call results, and `select` of two nonnull arms; `umax_of` consumes `Body.ranges`.
@test
fn nonnull_and_param_range_fold_checks() {
    let lir = M"(lir ptr 8
sym @g data global
sym @ref_ret fn global ext
sym @f fn global noinline
sym @rng fn global noinline
data @g size 8 align 3
fn @f
  sig (i8, i64) -> i8
b0(v0: i8, v1: i64):
  v2 = symaddr @g
  v3 = ptradd v2, v1 * 1 inbounds
  v4 = call.ptr @ref_ret() : () -> ptr.n
  v5 = select.ptr v0, v3, v4
  v6 = iconst.ptr 0
  v7 = icmp.ne v5, v6
  ret v7
fn @rng
  sig (i8) -> i8
  range p0 u 0 3
b0(v0: i8):
  v1 = iconst.i8 10
  v2 = icmp.ult v0, v1
  ret v2
)";
    let (_, after) = optimized(lir);
    let tf = text_of(&after, "f");
    assert(!tf.contains("icmp.ne"), tf.as_str());
    let tr = text_of(&after, "rng");
    assert(!tr.contains("icmp.ult"), tr.as_str());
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

// `merge_exits` must not bitwise-AND a non-0/1 byte branch condition with a 0/1 comparison: an even
// non-zero byte such as 0x76 ('v') has bit 0 == 0, so `0x76 & 1` would wrongly branch as false.
@test
fn merge_exits_keeps_non_bool_branch_condition() {
    let lir = M"(lir ptr 8
sym @f fn global noinline
fn @f
  sig (i8) -> i64
b0(v0: i8):
  v1 = iconst.i8 59
  v2 = iconst.i8 0
  v3 = icmp.eq v0, v1
  v4 = select.i8 v3, v2, v0
  br v4, b1, b3
b1:
  v5 = iconst.i8 33
  v6 = icmp.ne v4, v5
  br v6, b2, b3
b2:
  v7 = iconst.i64 1
  ret v7
b3:
  v8 = iconst.i64 0
  ret v8
)";
    let (before, after) = optimized(lir);
    let tv: []u64 = [0x76];
    let tw: []u64 = [0x77];
    let tb: []u64 = [0x21];
    let tz: []u64 = [0x00];
    let ts: []u64 = [0x3b];
    same_result(&before, &after, "f", tv, 1);
    same_result(&before, &after, "f", tw, 1);
    same_result(&before, &after, "f", tb, 0);
    same_result(&before, &after, "f", tz, 0);
    same_result(&before, &after, "f", ts, 0);
}

// `merge_exits` widens `k -> x` after `join_out` already ran on `k` and turns `s -> x` dead: `x`'s
// `JoinFact` must be invalidated (`JOIN_BAD`) so `join_in` does not prove `v10 != 0` and delete `b6`.
@test
fn merge_exits_invalidates_join_facts() {
    let lir = M"(lir ptr 8
sym @f fn global noinline
fn @f
  sig (i64, i64) -> i64
  slot s0 size 1 align 0
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  jmp b1(v1)
b1(v3: i64):
  v4 = iconst.i64 0
  v5 = icmp.eq v3, v4
  br v5, b2, b4(v3)
b2:
  v6 = iconst.i64 24
  v7 = icmp.ult v0, v6
  br v7, b3, b4(v3)
b3:
  v8 = iconst.i64 8
  jmp b4(v8)
b4(v9: i64):
  v10 = iconst.i64 0
  v11 = icmp.eq v9, v10
  br v11, b6, b5
b5:
  v12 = iconst.i8 0
  store v12, v2 align 0
  jmp b7
b6:
  v13 = iconst.i8 1
  store v13, v2 align 0
  jmp b7
b7:
  v14 = load.i8 v2 align 0
  br v14, b9, b8
b8:
  v15 = iconst.i64 1
  v16 = sub.i64 v9, v15
  jmp b1(v16)
b9:
  ret v9
)";
    let (before, after) = optimized(lir);
    let a0: []u64 = [24, 0];
    let a1: []u64 = [24, 3];
    same_result(&before, &after, "f", a0, 0);
    same_result(&before, &after, "f", a1, 0);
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

// `Run::finish` marks defined internal/pkg_internal functions whose every direct call site is in a
// `BLOCK_RARE` block and whose address is never taken as `Sym.rare_callee`, enabling `cold_abi` and
// `preserve_most` on both arm64 and x86-64 while excluding warm-called and address-taken functions.
@test
fn rare_only_internal_callee_gets_cold_abi_and_preserve_most() {
    let lir = M"(lir ptr 8
sym @ext_work fn global ext
sym @rare_only fn local noinline
sym @pkg_rare fn global noinline
sym @warm_used fn local noinline
sym @addr_used fn local noinline
sym @caller fn global
fn @rare_only
  sig (i64) -> i64
b0(v0: i64):
  v1 = call.i64 @ext_work(v0) : (i64) -> i64
  ret v1
fn @pkg_rare
  sig (i64) -> i64
b0(v0: i64):
  v1 = call.i64 @ext_work(v0) : (i64) -> i64
  ret v1
fn @warm_used
  sig (i64) -> i64
b0(v0: i64):
  v1 = call.i64 @ext_work(v0) : (i64) -> i64
  ret v1
fn @addr_used
  sig (i64) -> i64
b0(v0: i64):
  v1 = call.i64 @ext_work(v0) : (i64) -> i64
  ret v1
fn @caller
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = call.i64 @warm_used(v0) : (i64) -> i64
  v3 = symaddr @addr_used
  v4 = iconst.i64 0
  v5 = icmp.ne v1, v4
  br v5, b1, b2
b1: unlikely
  v6 = call.i64 @rare_only(v2) : (i64) -> i64
  v7 = call.i64 @pkg_rare(v6) : (i64) -> i64
  v8 = call.i64 @addr_used(v7) : (i64) -> i64
  ret v8
b2:
  v9 = ptrtoint.i64 v3
  v10 = add.i64 v2, v9
  ret v10
)";
    let mut err = String::new();
    let mut pk = lparse::parse(lir, &mut err).unwrap();
    let s_rare = pk.find_symbol("rare_only");
    let s_pkg = pk.find_symbol("pkg_rare");
    let s_warm = pk.find_symbol("warm_used");
    let s_addr = pk.find_symbol("addr_used");
    pk.syms.index_mut(s_rare as usize).internal = true;
    pk.syms.index_mut(s_pkg as usize).pkg_internal = true;
    pk.syms.index_mut(s_warm as usize).internal = true;
    pk.syms.index_mut(s_addr as usize).internal = true;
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
    assert(pk.syms[s_rare as usize].rare_callee, "rare_only marked rare_callee");
    assert(pk.syms[s_pkg as usize].rare_callee, "pkg_rare marked rare_callee");
    assert(!pk.syms[s_warm as usize].rare_callee, "warm_used not marked rare_callee");
    assert(!pk.syms[s_addr as usize].rare_callee, "addr_used not marked rare_callee");
    assert(place::cold_abi(pk.syms[s_rare as usize], "rare_only"), "rare_only gets cold_abi");
    assert(place::preserve_most(&pk, s_rare, 0), "rare_only gets preserve_most");
    assert(place::preserve_most(&pk, s_pkg, 0), "pkg_rare gets preserve_most");
    assert(!place::preserve_most(&pk, s_warm, 0), "warm_used stays standard ABI");
    assert(!place::preserve_most(&pk, s_addr, 0), "addr_used stays standard ABI");
    // Compiles cleanly on both arm64 and x86-64 (Linux + Windows).
    let mut fs = Vector::<u32>::new();
    for s in 0..pk.syms.len() as u32 {
        if pk.syms[s as usize].kind == SK_FUNC && pk.syms[s as usize].def != NONE {
            fs.push(s);
        }
    }
    let ds = Vector::<u32>::new();
    let targets: [(str, str); 3] = [("linux", "aarch64"), ("linux", "x86_64"), ("windows", "x86_64")];
    for t in targets {
        let mut obj = Vector::<u8>::new();
        let mut why = String::new();
        assert(
            nat::object(&pk, tgt::axis_index(t.0, false), tgt::axis_index(t.1, true), &fs, &ds, "", &mut obj, &mut why),
            why.as_str(),
        );
    }
}

// A SIMD-dispatched function (`il::dispatch_of` non-empty) tail-jumps directly to separate `__fs*` copy
// symbols, so `mark_rare_callees` must keep it on the standard ABI even when only called from a rare block.
@test
fn simd_dispatched_rare_callee_keeps_standard_abi() {
    let lir = M"(lir ptr 8
sym @__sc_simd_lv data global
sym @ext_work fn global ext
sym @vec_rare__fs01 fn local noinline
sym @vec_rare fn local noinline
sym @caller fn global
fn @vec_rare__fs01
  sig (i64) -> i64
b0(v0: i64):
  v1 = call.i64 @ext_work(v0) : (i64) -> i64
  ret v1
fn @vec_rare
  sig (i64) -> i64
b0(v0: i64):
  v1 = symaddr @__sc_simd_lv
  v2 = aload.i8 v1 relaxed
  v3 = iconst.i8 1
  v4 = icmp.uge v2, v3
  br v4, b1, b2
b1:
  v5 = call.i64 @vec_rare__fs01(v0) : (i64) -> i64
  ret v5
b2:
  v6 = call.i64 @ext_work(v0) : (i64) -> i64
  ret v6
fn @caller
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.ne v1, v2
  br v3, b1, b2
b1: unlikely
  v4 = call.i64 @vec_rare(v0) : (i64) -> i64
  ret v4
b2:
  ret v0
)";
    let mut err = String::new();
    let mut pk = lparse::parse(lir, &mut err).unwrap();
    let s_disp = pk.find_symbol("vec_rare");
    let s_copy = pk.find_symbol("vec_rare__fs01");
    pk.syms.index_mut(s_disp as usize).internal = true;
    pk.syms.index_mut(s_copy as usize).internal = true;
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
    assert(!pk.syms[s_disp as usize].rare_callee, "SIMD-dispatched callee must not be marked rare_callee");
    assert(!place::preserve_most(&pk, s_disp, 0), "SIMD-dispatched callee stays standard ABI");
    assert(!place::preserve_most(&pk, s_copy, 0), "SIMD copy stays standard ABI");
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

// SLP vectorizes adjacent `-fblock-counts` i64 counter increments (`TBAA_COUNT = 15`) into `v2i64`;
// the LIR verifier must accept `TBAA_COUNT` on integer vectors whose lane type is `i64`.
@test
fn verify_vectorized_tbaa_count_load_store() {
    let lir = M"(lir ptr 8
sym @f fn global
fn @f
  sig (ptr) -> void
b0(v0: ptr):
  v1 = wconst.v2i64 0x1, 0x1
  v2 = load.v2i64 v0 align 3 tbaa 15
  v3 = add.v2i64 v2, v1
  store v3, v0 align 3 tbaa 15
  ret
)";
    let mut err = String::new();
    let pk = lparse::parse(lir, &mut err).unwrap();
    verified(&pk);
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

// `profile_use` must never mark a `@unsafe(naked)` function cold/preserve-most (since `-fblock-counts`
// does not instrument naked functions), and `Sym.hot` must keep `sc_conv` and `sc_wide_ret` intact.
@test
fn profile_use_skips_naked_and_hot_keeps_sc_conv() {
    let lir = M"(lir ptr 8
sym @hot_fn fn global
sym @swap_naked fn local
fn @hot_fn
  sig (i64) -> i64
b0(v0: i64):
  ret v0
fn @swap_naked
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  ret
)";
    let mut err = String::new();
    let mut pk = lparse::parse(lir, &mut err).unwrap();
    let s_hot = pk.find_symbol("hot_fn");
    let s_naked = pk.find_symbol("swap_naked");
    pk.bodies.index_mut(pk.syms[s_naked as usize].def as usize).naked = true;
    let prof = lrun::profile_parse("hot_fn\t100\n");
    assert(lrun::profile_use(&mut pk, &prof), "profile_use matches hot_fn");
    assert(pk.syms[s_hot as usize].hot, "executed hot_fn marked Sym.hot");
    assert_eq(pk.syms[s_hot as usize].sect, NONE);
    assert(place::sc_conv(&pk, s_hot), "Sym.hot preserves sc_conv");
    assert(place::sc_wide_ret(&pk, s_hot, 0), "Sym.hot preserves sc_wide_ret");
    assert(!pk.syms[s_naked as usize].cold, "naked function must not be marked cold by profile_use");
    assert(!place::preserve_most(&pk, s_naked, 0), "naked function must never use preserve_most");
}

// Proved `Body.rels` entry relations (`k1 <u k2`) seed `Opt` GVN so redundant comparisons fold to constants,
// and `RET_RANGE_PARAM` in `Body.ranges` feeds `BodySum` (`RET_RANGE`) for callers.
@test
fn prover_entry_rels_and_ret_range_fold_in_lir_opt() {
    let lir = M"(lir ptr 8
sym @bounded fn local noinline
sym @caller fn global
fn @bounded
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.ult v0, v1
  br v2, b1, b2
b1:
  ret v0
b2:
  v3 = iconst.i64 99
  ret v3
fn @caller
  sig (i64, i64) -> i8
b0(v0: i64, v1: i64):
  v2 = call.i64 @bounded(v0, v1) : (i64, i64) -> i64
  v3 = iconst.i64 100
  v4 = icmp.slt v2, v3
  ret v4
)";
    let mut err = String::new();
    let mut pk = lparse::parse(lir, &mut err).unwrap();
    let s_b = pk.find_symbol("bounded");
    let bd = pk.syms[s_b as usize].def as usize;
    // Seed `v0 <u v1` (`REL_LT`, unsigned) and proved `ensures` return range `[0, 50]` on `bounded`.
    pk.bodies.index_mut(bd).rels.push(0u64 << 36 | 1u64 << 12 | REL_LT);
    pk.bodies.index_mut(bd).ranges.push(RET_RANGE_PARAM << 1 | 1u64);
    pk.bodies.index_mut(bd).ranges.push(0u64);
    pk.bodies.index_mut(bd).ranges.push(50u64);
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
    // `bounded`'s `icmp.ult v0, v1` folds to true, leaving one block returning v0.
    let b_after = &pk.bodies[pk.syms[s_b as usize].def as usize];
    assert_eq(b_after.blocks.len(), 1);
    // `caller`'s `v2 <s 100` folds to constant 1 using `bounded`'s proved `RET_RANGE_PARAM` `[0, 50]`.
    let s_c = pk.find_symbol("caller");
    let c_after = &pk.bodies[pk.syms[s_c as usize].def as usize];
    let mut has_icmp = false;
    for i in 0..c_after.insts.len() {
        if c_after.insts[i].op == O_ICMP {
            has_icmp = true;
        }
    }
    assert(!has_icmp, "proved return range [0, 50] folds caller's `< 100` comparison");
}

// Helper for overflow-check elimination tests: counts remaining O_ADDO/O_SUBO/O_MULO in `sym_name`.
const fn count_checked_ops(pk: &Package, sym_name: str) usize {
    let s = pk.find_symbol(sym_name);
    let b = &pk.bodies[pk.syms[s as usize].def as usize];
    let mut n: usize = 0;
    for i in 0..b.insts.len() {
        let op = b.insts[i].op;
        if op == O_ADDO || op == O_SUBO || op == O_MULO {
            n += 1;
        }
    }
    return n;
}

fn opt_lir_no_loops(lir: str) Package {
    let mut err = String::new();
    let mut pk = lparse::parse(lir, &mut err).unwrap();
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
    return pk;
}

// Rule 1: unsigned `subo` eliminates when `a >=u b` is proved by `lbound`, `rel`, transitive `note_le`,
// structural monotone ops (`&`, `%u`, `>>u`), or equality; unproved subtractions keep `subo`.
@test
fn overflow_elim_unsigned_subo() {
    let lir = M"(lir ptr 8
sym @sub_gt_zero fn global
sym @sub_ge fn global
sym @sub_lt fn global
sym @sub_chain fn global
sym @sub_rem fn global
sym @sub_eq fn global
sym @sub_unproved fn global
sym @sub_unsafe_zero fn global
fn @sub_gt_zero
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.ugt v0, v1
  br v2, b1, b3
b1:
  v3 = iconst.i64 1
  v4, v5 = subo.u.i64 v0, v3
  br v5, b2, b4
b2: cold
  panic "attempt to subtract with overflow"
b3:
  ret v1
b4:
  ret v4
fn @sub_ge
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.uge v0, v1
  br v2, b1, b3
b1:
  v3, v4 = subo.u.i64 v0, v1
  br v4, b2, b4
b2: cold
  panic "attempt to subtract with overflow"
b3:
  v5 = iconst.i64 0
  ret v5
b4:
  ret v3
fn @sub_lt
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.ult v0, v1
  br v2, b1, b3
b1:
  v3, v4 = subo.u.i64 v1, v0
  br v4, b2, b4
b2: cold
  panic "attempt to subtract with overflow"
b3:
  v5 = iconst.i64 0
  ret v5
b4:
  ret v3
fn @sub_chain
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = icmp.ule v0, v1
  br v3, b1, b4
b1:
  v4 = icmp.ule v1, v2
  br v4, b2, b4
b2:
  v5, v6 = subo.u.i64 v2, v0
  br v6, b3, b5
b3: cold
  panic "attempt to subtract with overflow"
b4:
  v7 = iconst.i64 0
  ret v7
b5:
  ret v5
fn @sub_rem
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 4
  v2 = urem.i64 v0, v1
  v3, v4 = subo.u.i64 v0, v2
  br v4, b1, b2
b1: cold
  panic "attempt to subtract with overflow"
b2:
  ret v3
fn @sub_eq
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.eq v0, v1
  br v2, b1, b3
b1:
  v3, v4 = subo.u.i64 v0, v1
  br v4, b2, b4
b2: cold
  panic "attempt to subtract with overflow"
b3:
  ret v0
b4:
  ret v3
fn @sub_unproved
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2, v3 = subo.u.i64 v0, v1
  br v3, b1, b2
b1: cold
  panic "attempt to subtract with overflow"
b2:
  ret v2
fn @sub_unsafe_zero
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.ult v0, v1
  br v2, b1, b3
b1:
  v3 = iconst.i64 1
  v4, v5 = subo.u.i64 v0, v3
  br v5, b2, b4
b2: cold
  panic "attempt to subtract with overflow"
b3:
  ret v0
b4:
  ret v4
)";
    let pk = opt_lir_no_loops(lir);
    assert_eq(count_checked_ops(&pk, "sub_gt_zero"), 0);
    assert_eq(count_checked_ops(&pk, "sub_ge"), 0);
    assert_eq(count_checked_ops(&pk, "sub_lt"), 0);
    assert_eq(count_checked_ops(&pk, "sub_chain"), 0);
    assert_eq(count_checked_ops(&pk, "sub_rem"), 0);
    assert_eq(count_checked_ops(&pk, "sub_eq"), 0);
    assert_eq(count_checked_ops(&pk, "sub_unproved"), 1);
    assert_eq(count_checked_ops(&pk, "sub_unsafe_zero"), 1);
}

// Rule 2: signed `addo` / `subo` / `mulo` eliminate via `srange` in `i128` and strict `<s` bounds,
// while ranges that can exceed `[tmin, tmax]` keep their checks.
@test
fn overflow_elim_signed_ranges() {
    let lir = M"(lir ptr 8
sym @signed_bounded fn global
sym @signed_nonneg_sub fn global
sym @signed_lt_inc_dec fn global
sym @signed_le_keeps fn global
sym @signed_i8_overflow_keeps fn global
sym @signed_min_neg1_keeps fn global
fn @signed_bounded
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 -1000
  v3 = iconst.i64 1000
  v4 = icmp.sge v0, v2
  br v4, b1, b7
b1:
  v5 = icmp.sle v0, v3
  br v5, b2, b7
b2:
  v6 = icmp.sge v1, v2
  br v6, b3, b7
b3:
  v7 = icmp.sle v1, v3
  br v7, b4, b7
b4:
  v8, v9 = addo.s.i64 v0, v1
  br v9, b8, b5
b5:
  v10, v11 = subo.s.i64 v8, v1
  br v11, b8, b6
b6:
  v12, v13 = mulo.s.i64 v10, v1
  br v13, b8, b9
b7:
  v14 = iconst.i64 0
  ret v14
b8: cold
  panic "attempt to add with overflow"
b9:
  ret v12
fn @signed_nonneg_sub
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.sge v0, v2
  br v3, b1, b4
b1:
  v4 = icmp.sge v1, v2
  br v4, b2, b4
b2:
  v5, v6 = subo.s.i64 v0, v1
  br v6, b3, b5
b3: cold
  panic "attempt to subtract with overflow"
b4:
  ret v2
b5:
  ret v5
fn @signed_lt_inc_dec
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.slt v0, v1
  br v2, b1, b4
b1:
  v3 = iconst.i64 1
  v4, v5 = addo.s.i64 v0, v3
  br v5, b3, b2
b2:
  v6, v7 = subo.s.i64 v1, v3
  br v7, b3, b5
b3: cold
  panic "attempt to add with overflow"
b4:
  ret v0
b5:
  v8 = xor.i64 v4, v6
  ret v8
fn @signed_le_keeps
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.sle v0, v1
  br v2, b1, b3
b1:
  v3 = iconst.i64 1
  v4, v5 = addo.s.i64 v0, v3
  br v5, b2, b4
b2: cold
  panic "attempt to add with overflow"
b3:
  ret v0
b4:
  ret v4
fn @signed_i8_overflow_keeps
  sig (i8, i8) -> i8
b0(v0: i8, v1: i8):
  v2 = iconst.i8 0
  v3 = iconst.i8 100
  v4 = icmp.sge v0, v2
  br v4, b1, b5
b1:
  v5 = icmp.sle v0, v3
  br v5, b2, b5
b2:
  v6 = icmp.sge v1, v2
  br v6, b3, b5
b3:
  v7 = icmp.sle v1, v3
  br v7, b4, b5
b4:
  v8, v9 = addo.s.i8 v0, v1
  br v9, b6, b7
b5:
  ret v2
b6: cold
  panic "attempt to add with overflow"
b7:
  ret v8
fn @signed_min_neg1_keeps
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.sle v0, v1
  br v2, b1, b3
b1:
  v3 = iconst.i64 -1
  v4, v5 = mulo.s.i64 v0, v3
  br v5, b2, b4
b2: cold
  panic "attempt to multiply with overflow"
b3:
  ret v0
b4:
  ret v4
)";
    let pk = opt_lir_no_loops(lir);
    assert_eq(count_checked_ops(&pk, "signed_bounded"), 0);
    assert_eq(count_checked_ops(&pk, "signed_nonneg_sub"), 0);
    assert_eq(count_checked_ops(&pk, "signed_lt_inc_dec"), 0);
    assert_eq(count_checked_ops(&pk, "signed_le_keeps"), 1);
    assert_eq(count_checked_ops(&pk, "signed_i8_overflow_keeps"), 1);
    assert_eq(count_checked_ops(&pk, "signed_min_neg1_keeps"), 1);
}

// Rule 3: loop counter steps (`i + 1` under `<u`, `<s`, `!=` from 0; `i - 1` under `>u 0` / `>s lo`)
// lose their overflow checks; `<=u n` keeps its check because `n` can be `u64::MAX`.
@test
fn overflow_elim_loop_counters() {
    let lir = M"(lir ptr 8
sym @loop_ult fn global
sym @loop_slt fn global
sym @loop_ne_from_zero fn global
sym @loop_down_u fn global
sym @loop_down_s fn global
sym @loop_ule_keeps fn global
fn @loop_ult
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  jmp b1(v1, v1)
b1(v3: i64, v4: i64):
  v5 = icmp.ult v3, v0
  br v5, b2, b4
b2:
  v6 = xor.i64 v4, v3
  v7, v8 = addo.u.i64 v3, v2
  br v8, b3, b1(v7, v6)
b3: cold
  panic "attempt to add with overflow"
b4:
  ret v4
fn @loop_slt
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  jmp b1(v1, v1)
b1(v3: i64, v4: i64):
  v5 = icmp.slt v3, v0
  br v5, b2, b4
b2:
  v6 = xor.i64 v4, v3
  v7, v8 = addo.s.i64 v3, v2
  br v8, b3, b1(v7, v6)
b3: cold
  panic "attempt to add with overflow"
b4:
  ret v4
fn @loop_ne_from_zero
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  jmp b1(v1, v1)
b1(v3: i64, v4: i64):
  v5 = icmp.ne v3, v0
  br v5, b2, b4
b2:
  v6 = xor.i64 v4, v3
  v7, v8 = addo.u.i64 v3, v2
  br v8, b3, b1(v7, v6)
b3: cold
  panic "attempt to add with overflow"
b4:
  ret v4
fn @loop_down_u
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  jmp b1(v0, v1)
b1(v3: i64, v4: i64):
  v5 = icmp.ugt v3, v1
  br v5, b2, b4
b2:
  v6 = xor.i64 v4, v3
  v7, v8 = subo.u.i64 v3, v2
  br v8, b3, b1(v7, v6)
b3: cold
  panic "attempt to subtract with overflow"
b4:
  ret v4
fn @loop_down_s
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jmp b1(v0, v2)
b1(v4: i64, v5: i64):
  v6 = icmp.sgt v4, v1
  br v6, b2, b4
b2:
  v7 = xor.i64 v5, v4
  v8, v9 = subo.s.i64 v4, v3
  br v9, b3, b1(v8, v7)
b3: cold
  panic "attempt to subtract with overflow"
b4:
  ret v5
fn @loop_ule_keeps
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  jmp b1(v1, v1)
b1(v3: i64, v4: i64):
  v5 = icmp.ule v3, v0
  br v5, b2, b4
b2:
  v6 = xor.i64 v4, v3
  v7, v8 = addo.u.i64 v3, v2
  br v8, b3, b1(v7, v6)
b3: cold
  panic "attempt to add with overflow"
b4:
  ret v4
)";
    let pk = opt_lir_no_loops(lir);
    assert_eq(count_checked_ops(&pk, "loop_ult"), 0);
    assert_eq(count_checked_ops(&pk, "loop_slt"), 0);
    assert_eq(count_checked_ops(&pk, "loop_ne_from_zero"), 0);
    assert_eq(count_checked_ops(&pk, "loop_down_u"), 0);
    assert_eq(count_checked_ops(&pk, "loop_down_s"), 0);
    assert_eq(count_checked_ops(&pk, "loop_ule_keeps"), 1);
}

// Rule 4: bit-mask, extension, shift, rem, div and select bounds prove safe arithmetic overflow-free,
// while masks/shifts that can still overflow keep their checks.
@test
fn overflow_elim_bitmask_ext_shift_bounds() {
    let lir = M"(lir ptr 8
sym @zext_u32_add fn global
sym @zext_u16_mul fn global
sym @sext_i32_ops fn global
sym @and_mask_add fn global
sym @lshr_u_s_add fn global
sym @ashr_s_add fn global
sym @urem_udiv_sel fn global
sym @and_high_bit_keeps fn global
sym @lshr1_signed_keeps fn global
fn @zext_u32_add
  sig (i32, i32) -> i64
b0(v0: i32, v1: i32):
  v2 = zext.i64 v0
  v3 = zext.i64 v1
  v4, v5 = addo.u.i64 v2, v3
  br v5, b1, b2
b1: cold
  panic "attempt to add with overflow"
b2:
  v6, v7 = addo.s.i64 v2, v3
  br v7, b1, b3
b3:
  v8 = xor.i64 v4, v6
  ret v8
fn @zext_u16_mul
  sig (i16, i16) -> i64
b0(v0: i16, v1: i16):
  v2 = zext.i64 v0
  v3 = zext.i64 v1
  v4, v5 = mulo.u.i64 v2, v3
  br v5, b1, b2
b1: cold
  panic "attempt to multiply with overflow"
b2:
  v6, v7 = mulo.s.i64 v2, v3
  br v7, b1, b3
b3:
  v8 = xor.i64 v4, v6
  ret v8
fn @sext_i32_ops
  sig (i32, i32) -> i64
b0(v0: i32, v1: i32):
  v2 = sext.i64 v0
  v3 = sext.i64 v1
  v4, v5 = addo.s.i64 v2, v3
  br v5, b1, b2
b1: cold
  panic "attempt to add with overflow"
b2:
  v6, v7 = subo.s.i64 v2, v3
  br v7, b1, b3
b3:
  v8, v9 = mulo.s.i64 v2, v3
  br v9, b1, b4
b4:
  v10 = xor.i64 v4, v6
  v11 = xor.i64 v10, v8
  ret v11
fn @and_mask_add
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 65535
  v3 = and.i64 v0, v2
  v4 = and.i64 v1, v2
  v5, v6 = addo.u.i64 v3, v4
  br v6, b1, b2
b1: cold
  panic "attempt to add with overflow"
b2:
  v7, v8 = addo.s.i64 v3, v4
  br v8, b1, b3
b3:
  v9 = xor.i64 v5, v7
  ret v9
fn @lshr_u_s_add
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = lshr.i64 v0, v2
  v4 = lshr.i64 v1, v2
  v5, v6 = addo.u.i64 v3, v4
  br v6, b1, b2
b1: cold
  panic "attempt to add with overflow"
b2:
  v7 = iconst.i64 2
  v8 = lshr.i64 v0, v7
  v9 = lshr.i64 v1, v7
  v10, v11 = addo.s.i64 v8, v9
  br v11, b1, b3
b3:
  v12 = xor.i64 v5, v10
  ret v12
fn @ashr_s_add
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = ashr.i64 v0, v2
  v4 = ashr.i64 v1, v2
  v5, v6 = addo.s.i64 v3, v4
  br v6, b1, b2
b1: cold
  panic "attempt to add with overflow"
b2:
  ret v5
fn @urem_udiv_sel
  sig (i8, i64, i64) -> i64
b0(v0: i8, v1: i64, v2: i64):
  v3 = iconst.i64 1000
  v4 = urem.i64 v1, v3
  v5 = iconst.i64 2
  v6 = udiv.i64 v2, v5
  v7, v8 = addo.u.i64 v4, v6
  br v8, b1, b2
b1: cold
  panic "attempt to add with overflow"
b2:
  v9 = select.i64 v0, v4, v3
  v10, v11 = addo.s.i64 v9, v3
  br v11, b1, b3
b3:
  v12 = xor.i64 v7, v10
  ret v12
fn @and_high_bit_keeps
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 -2147483648
  v3 = and.i32 v0, v2
  v4 = and.i32 v1, v2
  v5, v6 = addo.u.i32 v3, v4
  br v6, b1, b2
b1: cold
  panic "attempt to add with overflow"
b2:
  ret v5
fn @lshr1_signed_keeps
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = lshr.i64 v0, v2
  v4 = lshr.i64 v1, v2
  v5, v6 = addo.s.i64 v3, v4
  br v6, b1, b2
b1: cold
  panic "attempt to add with overflow"
b2:
  ret v5
)";
    let pk = opt_lir_no_loops(lir);
    assert_eq(count_checked_ops(&pk, "zext_u32_add"), 0);
    assert_eq(count_checked_ops(&pk, "zext_u16_mul"), 0);
    assert_eq(count_checked_ops(&pk, "sext_i32_ops"), 0);
    assert_eq(count_checked_ops(&pk, "and_mask_add"), 0);
    assert_eq(count_checked_ops(&pk, "lshr_u_s_add"), 0);
    assert_eq(count_checked_ops(&pk, "ashr_s_add"), 0);
    assert_eq(count_checked_ops(&pk, "urem_udiv_sel"), 0);
    assert_eq(count_checked_ops(&pk, "and_high_bit_keeps"), 1);
    assert_eq(count_checked_ops(&pk, "lshr1_signed_keeps"), 1);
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

// `levels()` must order a mutual-recursion SCC by pre-optimization instruction count (`pre_insts`) even
// when one unit is replayed via `lir::hold` and its post-optimization body grew larger than its caller.
@test
fn held_scc_levels_match_clean_build() {
    let lir = M"(lir ptr 8
sym @leaf fn local
sym @a_small fn global
sym @z_large fn global
fn @leaf
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 3
  v2 = iconst.i64 5
  v3 = iconst.i64 7
  v4 = xor.i64 v0, v1
  v5 = add.i64 v4, v2
  v6 = xor.i64 v5, v3
  v7 = add.i64 v6, v0
  v8 = xor.i64 v7, v1
  v9 = add.i64 v8, v2
  v10 = xor.i64 v9, v3
  v11 = add.i64 v10, v0
  v12 = xor.i64 v11, v1
  v13 = add.i64 v12, v2
  v14 = xor.i64 v13, v3
  v15 = add.i64 v14, v0
  v16 = xor.i64 v15, v1
  v17 = add.i64 v16, v2
  v18 = xor.i64 v17, v3
  v19 = add.i64 v18, v0
  ret v19
fn @a_small
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = sub.i64 v0, v2
  v4 = call.i64 @leaf(v1) : (i64) -> i64
  v5 = call.i64 @z_large(v3, v4) : (i64, i64) -> i64
  ret v5
fn @z_large
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 3
  v4 = iconst.i64 5
  v5 = icmp.sle v0, v2
  br v5, b1, b2
b1:
  ret v1
b2:
  v6 = xor.i64 v1, v3
  v7 = add.i64 v6, v4
  v8 = xor.i64 v7, v0
  v9 = add.i64 v8, v3
  v10 = xor.i64 v9, v4
  v11 = add.i64 v10, v0
  v12 = call.i64 @a_small(v0, v11) : (i64, i64) -> i64
  ret v12
)";
    let mut err = String::new();
    let mut clean = lparse::parse(lir, &mut err).unwrap();
    let s_leaf = clean.find_symbol("leaf") as usize;
    let s_small = clean.find_symbol("a_small") as usize;
    let s_large = clean.find_symbol("z_large") as usize;
    clean.syms.index_mut(s_leaf).unit = 0;
    clean.syms.index_mut(s_leaf).own = true;
    clean.syms.index_mut(s_small).unit = 0;
    clean.syms.index_mut(s_small).own = true;
    clean.syms.index_mut(s_large).unit = 1;
    clean.syms.index_mut(s_large).own = true;
    let sealed = Vector::<bool>::new();
    let cf = lopt::Config {
        inline: il::FAST,
        loops: lu::Budgets {
            peel: 0,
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
    let mut want = Vector::<bool>::new();
    want.push(true);
    want.push(false);
    let us = lhold::units(&clean, &want);
    let no_dead = Vector::<bool>::new();
    let mut held0 = lhold::record(&mut clean, &mut r0, &us, &no_dead, 0);
    let mut w = Writer::new();
    held0.write(&clean, &mut w);
    held0.restore(&mut clean);
    let clean_z = text_of(&clean, "z_large");
    assert(!clean_z.contains("call.i64 @a_small"), clean_z.as_str());

    let lir_u1 = M"(lir ptr 8
sym @a_small fn global
sym @z_large fn global
fn @z_large
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 3
  v4 = iconst.i64 5
  v5 = icmp.sle v0, v2
  br v5, b1, b2
b1:
  ret v1
b2:
  v6 = xor.i64 v1, v3
  v7 = add.i64 v6, v4
  v8 = xor.i64 v7, v0
  v9 = add.i64 v8, v3
  v10 = xor.i64 v9, v4
  v11 = add.i64 v10, v0
  v12 = call.i64 @a_small(v0, v11) : (i64, i64) -> i64
  ret v12
)";
    let mut inc = lparse::parse(lir_u1, &mut err).unwrap();
    inc.syms.index_mut(inc.find_symbol("z_large") as usize).unit = 1;
    let rec = lhold::read(&w.buf, 8, null).unwrap();
    lhold::add(&mut inc, 0, &rec);
    let mut r1 = lrun::Run::new(&mut inc, &sealed, cf);
    for k in 0..r1.order.len() {
        r1.job(r1.order[k]);
    }
    r1.finish(&mut inc);
    let inc_z = text_of(&inc, "z_large");
    assert_eq(inc_z.as_str(), clean_z.as_str());
}

// Jump threading pushes live-through join-block parameters down into the decided target block so hot
// preemption-tick edges bypass the join's cancel branch completely.
@test
fn jump_thread_live_through_params() {
    let lir = M"(lir ptr 8
sym @__sc_preempt_check fn global ext
sym @__sc_cancel_tick fn global ext
sym @tick_loop fn global noinline
sym @tick_both_use fn global noinline
fn @tick_loop
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  jmp b1(v1, v2, v2)
b1(v3: i64, v4: i64, v5: i64):
  v6 = icmp.slt v5, v0
  br v6, b2, b7
b2:
  v7 = iconst.i64 1
  v8 = sub.i64 v3, v7
  v9 = iconst.i64 0
  v10 = icmp.eq v8, v9
  v11 = iconst.i32 0
  br v10, b3, b4(v8, v11)
b3: unlikely
  v12 = call.i32 @__sc_preempt_check() : () -> i32
  v13 = call.i32 @__sc_cancel_tick() : () -> i32
  v14 = sext.i64 v12
  jmp b4(v14, v13)
b4(v15: i64, v16: i32):
  v17 = iconst.i32 1
  v18 = icmp.eq v16, v17
  br v18, b5, b6
b5:
  v19 = iconst.i64 -1
  ret v19
b6:
  v20 = add.i64 v4, v5
  v21 = iconst.i64 1
  v22 = add.i64 v5, v21
  jmp b1(v15, v20, v22)
b7:
  v23 = add.i64 v4, v3
  ret v23
fn @tick_both_use
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  jmp b1(v1, v2, v2)
b1(v3: i64, v4: i64, v5: i64):
  v6 = icmp.slt v5, v0
  br v6, b2, b7
b2:
  v7 = iconst.i64 1
  v8 = sub.i64 v3, v7
  v9 = iconst.i64 0
  v10 = icmp.eq v8, v9
  v11 = iconst.i32 0
  br v10, b3, b4(v8, v11)
b3: unlikely
  v12 = call.i32 @__sc_preempt_check() : () -> i32
  v13 = call.i32 @__sc_cancel_tick() : () -> i32
  v14 = sext.i64 v12
  jmp b4(v14, v13)
b4(v15: i64, v16: i32):
  v17 = iconst.i32 1
  v18 = icmp.eq v16, v17
  br v18, b5, b6
b5:
  ret v15
b6:
  v19 = add.i64 v4, v5
  v20 = iconst.i64 1
  v21 = add.i64 v5, v20
  jmp b1(v15, v19, v21)
b7:
  v22 = add.i64 v4, v3
  ret v22
)";
    let (before, after) = optimized(lir);
    let a1: [u64; 2] = [5, 10];
    let a2: [u64; 2] = [5, 2];
    same_result(&before, &after, "tick_loop", a1, 15);
    same_result(&before, &after, "tick_loop", a2, 2055);
    same_result(&before, &after, "tick_both_use", a1, 15);
    same_result(&before, &after, "tick_both_use", a2, 2055);
    // In both functions, the hot decrement branch skips `b4`'s cancel check and passes `tick1` directly
    // to the loop body, eliminating the `(i64, i32)` join block (`b4`) completely so only the cold
    // preempt path tests the cancel flag.
    for nm in ["tick_loop", "tick_both_use"] {
        let tf = text_of(&after, nm);
        assert(!tf.contains(": i32)"), tf.as_str());
    }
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

// Static `BLOCK_UNLIKELY` inference without frontend hints: marks `Vector::push`'s growth slow path
// (preventing `reserve` from inlining into `push`) and preemption-tick cold arms as `unlikely`, while
// leaving `push`'s callers, allocator wrappers (`my_malloc`), and allocating loops warm.
@test
fn static_cold_block_inference_without_hints() {
    let lir = M"(lir ptr 8
sym @realloc fn global ext
sym @malloc fn global ext
sym @__sc_preempt_check fn global ext
sym @__sc_cancel_tick fn global ext
sym @grow_to fn global
sym @reserve fn global
sym @vec_push fn global noinline
sym @push_caller fn global noinline
sym @tick_no_hint fn global noinline
sym @my_malloc fn global noinline
sym @alloc_loop fn global noinline
fn @grow_to
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = load.ptr v0 align 3
  v3 = iconst.i64 8
  v4 = mul.i64 v1, v3
  v5 = call.ptr @realloc(v2, v4) : (ptr, i64) -> ptr
  v6 = iconst.ptr 0
  v7 = icmp.eq v5, v6
  br v7, b1, b2
b1:
  panic "oom"
b2:
  store v5, v0 align 3
  store v1, v0+16 align 3
  ret
fn @reserve
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = load.i64 v0+8 align 3
  v3 = load.i64 v0+16 align 3
  v4 = sub.i64 v3, v2
  v5 = icmp.ugt v1, v4
  br v5, b1, b5
b1:
  v6 = iconst.i64 1000000000
  v7 = sub.i64 v6, v2
  v8 = icmp.ugt v1, v7
  br v8, b2, b3
b2:
  panic "overflow"
b3:
  v9 = add.i64 v2, v1
  v10 = iconst.i64 500000000
  v11 = icmp.ule v3, v10
  v12 = add.i64 v3, v3
  v13 = select.i64 v11, v12, v6
  v14 = iconst.i64 0
  v15 = icmp.eq v13, v14
  v16 = iconst.i64 8
  v17 = select.i64 v15, v16, v13
  v18 = icmp.ult v17, v9
  v19 = select.i64 v18, v9, v17
  v20 = iconst.i64 7
  v21 = add.i64 v19, v20
  v22 = iconst.i64 -8
  v23 = and.i64 v21, v22
  v24 = icmp.ugt v23, v6
  v25 = select.i64 v24, v6, v23
  v26 = load.ptr v0 align 3
  v27 = iconst.i64 8
  v28 = mul.i64 v25, v27
  v29 = call.ptr @realloc(v26, v28) : (ptr, i64) -> ptr
  v30 = iconst.ptr 0
  v31 = icmp.eq v29, v30
  br v31, b2, b4
b4:
  store v29, v0 align 3
  store v25, v0+16 align 3
  jmp b5
b5:
  ret
fn @vec_push
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = load.i64 v0+8 align 3
  v3 = load.i64 v0+16 align 3
  v4 = icmp.eq v2, v3
  br v4, b1, b2
b1:
  v5 = iconst.i64 1
  call @reserve(v0, v5) : (ptr, i64) -> void
  jmp b2
b2:
  v6 = load.ptr v0 align 3
  v7 = ptradd v6, v2 * 8 inbounds
  store v1, v7 align 3
  v8 = iconst.i64 1
  v9 = add.i64 v2, v8
  store v9, v0+8 align 3
  ret
fn @push_caller
  sig (i8, ptr, i64) -> void
b0(v0: i8, v1: ptr, v2: i64):
  br v0, b1, b2
b1:
  call @vec_push(v1, v2) : (ptr, i64) -> void
  jmp b2
b2:
  ret
fn @tick_no_hint
  sig (i64) -> i32
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.eq v0, v1
  v3 = iconst.i32 0
  br v2, b1, b2(v3)
b1:
  v4 = call.i32 @__sc_preempt_check() : () -> i32
  v5 = call.i32 @__sc_cancel_tick() : () -> i32
  jmp b2(v5)
b2(v6: i32):
  ret v6
fn @my_malloc
  sig (i64) -> ptr
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.eq v0, v1
  br v2, b1, b2
b1:
  v3 = iconst.ptr 0
  ret v3
b2:
  v4 = call.ptr @malloc(v0) : (i64) -> ptr
  ret v4
fn @alloc_loop
  sig (i64) -> ptr
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.ptr 0
  jmp b1(v1, v2)
b1(v3: i64, v4: ptr):
  v5 = icmp.slt v3, v0
  br v5, b2, b3
b2:
  v6 = iconst.i64 16
  v7 = call.ptr @malloc(v6) : (i64) -> ptr
  v8 = iconst.i64 1
  v9 = add.i64 v3, v8
  jmp b1(v9, v7)
b3:
  ret v4
)";
    let after = optimized_only(lir);
    let tp = text_of(&after, "vec_push");
    assert(tp.contains("unlikely"), tp.as_str());
    assert(tp.contains("call @reserve"), tp.as_str());
    let tc = text_of(&after, "push_caller");
    assert(!tc.contains("unlikely"), tc.as_str());
    let tt = text_of(&after, "tick_no_hint");
    assert(tt.contains("unlikely"), tt.as_str());
    let tm = text_of(&after, "my_malloc");
    assert(!tm.contains("unlikely"), tm.as_str());
    let tl = text_of(&after, "alloc_loop");
    assert(!tl.contains("unlikely"), tl.as_str());
}

// Non-optimized incremental builds (`lhold::defs`/`add_defs`) and parallel shard merges (`Package::absorb`)
// must preserve `@cold`, `@used`, and link sections on cross-unit function references so `preserve_most`
// and `sc_wide_ret` match between the defining unit and every caller unit.
@test
fn defs_and_absorb_preserve_cold_abi() {
    let mut def_pk = Package::new(8);
    let cs = def_pk.symbol("cold_ret24", SK_FUNC);
    def_pk.syms.index_mut(cs as usize).unit = 0;
    def_pk.syms.index_mut(cs as usize).cold = true;
    def_pk.syms.index_mut(cs as usize).pkg_internal = true;
    def_pk.syms.index_mut(cs as usize).no_retain = true;
    assert(place::preserve_most(&def_pk, cs, 0), "clean defining unit uses preserve_most");
    assert(!place::sc_wide_ret(&def_pk, cs, 0), "clean defining unit uses sret for 24B return");

    let mut want = Vector::<bool>::new();
    want.push(true);
    let mut recs = Vector::<String>::new();
    lhold::defs(&def_pk, &want, &mut recs);
    assert(lhold::defs_ok(recs.at(0).as_str()), "defs record valid");

    let mut inc_pk = Package::new(8);
    let is = inc_pk.symbol("cold_ret24", SK_FUNC);
    lhold::add_defs(&mut inc_pk, 0, recs.at(0).as_str());
    assert(inc_pk.syms[is as usize].cold, "add_defs restores Sym.cold");
    assert(inc_pk.syms[is as usize].pkg_internal, "add_defs restores Sym.pkg_internal");
    assert(inc_pk.syms[is as usize].no_retain, "add_defs restores Sym.no_retain");
    assert(place::preserve_most(&inc_pk, is, 0), "incremental caller matches preserve_most");
    assert(!place::sc_wide_ret(&inc_pk, is, 0), "incremental caller matches sret ABI");

    // A parallel shard referencing an undefined `@cold`/`@used`/sectioned callee keeps those attrs on absorb.
    let mut shard = Package::new(8);
    let sc = shard.symbol("ref_cold", SK_FUNC);
    shard.syms.index_mut(sc as usize).cold = true;
    let su = shard.symbol("ref_used", SK_FUNC);
    shard.syms.index_mut(su as usize).used = true;
    let ss = shard.symbol("ref_sect", SK_FUNC);
    shard.set_section(ss, "__TEXT,__custom");

    let mut merged = Package::new(8);
    assert(merged.absorb(&shard), "absorb shard");
    let mc = merged.find_symbol("ref_cold");
    let mu = merged.find_symbol("ref_used");
    let ms = merged.find_symbol("ref_sect");
    assert(merged.syms[mc as usize].cold, "absorb preserves Sym.cold on undef ref");
    assert(merged.syms[mu as usize].used, "absorb preserves Sym.used on undef ref");
    assert(merged.syms[ms as usize].sect != NONE, "absorb preserves Sym.sect on undef ref");
    assert_eq(merged.spell(merged.syms[ms as usize].sect), "__TEXT,__custom");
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

// A cold error region that branches to a shared terminal `O_PANIC` block (also reached from warm code,
// as `dead_rep` produces) still outlines via `lopt::outline_cold`: the shared panic block duplicates
// into the cold function while remaining alive in the caller for its warm predecessor.
@test
fn outline_cold_allows_shared_panic_block() {
    let src = M"(lir ptr 8
sym @f fn global
sym @report fn global
fn @f
  sig (i64, i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64):
  v5 = iconst.i64 0
  v6 = icmp.eq v0, v5
  br v6, b5, b1
b1:
  v7 = icmp.ult v0, v1
  br v7, b2, b3
b2:
  ret v0
b3:
  v8 = iconst.i64 7
  v9 = add.i64 v0, v8
  v10 = mul.i64 v9, v1
  v11 = add.i64 v10, v2
  v12 = mul.i64 v11, v3
  v13 = add.i64 v12, v4
  v14 = mul.i64 v13, v8
  v15 = add.i64 v14, v0
  v16 = mul.i64 v15, v1
  v17 = add.i64 v16, v2
  v18 = mul.i64 v17, v3
  v19 = icmp.eq v18, v5
  br v19, b5, b4
b4:
  call @report(v18) : (i64) -> void
  unreachable
b5:
  panic "index out of bounds"
)";
    let mut err = String::new();
    let parsed = lparse::parse(src, &mut err);
    assert(parsed.is_some(), err.as_str());
    let mut pk = parsed.unwrap();
    lopt::outline_cold(&mut pk);
    verified(&pk);
    let c = pk.find_symbol("f.cold0");
    assert(c != NONE && pk.syms[c as usize].cold && pk.syms[c as usize].def != NONE, "cold outlined");
    let mut ftxt = String::new();
    lprint::print_body(&pk, "f", &pk.bodies[pk.syms[pk.find_symbol("f") as usize].def as usize], &mut ftxt);
    assert(ftxt.as_str().contains("call @f.cold0("), ftxt.as_str());
    assert(ftxt.as_str().contains("panic \"index out of bounds\""), ftxt.as_str());
    assert(!ftxt.as_str().contains("call @report"), ftxt.as_str());
    let mut ctxt = String::new();
    lprint::print_body(&pk, "f.cold0", &pk.bodies[pk.syms[c as usize].def as usize], &mut ctxt);
    assert(ctxt.as_str().contains("call @report"), ctxt.as_str());
    assert(ctxt.as_str().contains("panic \"index out of bounds\""), ctxt.as_str());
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

// Regression tests for JoinFact.z0 soundness (`join(0, i <u cap)` when `cap == 0`), wrap-around
// `edge_bound`/`edge_below`, `ptradd.inbounds` null simplification, reflexive equality threading,
// `masked_eq_cmp`, and nested `O_AND` `bit_set` merging.
@test
fn join_zero_soundness_and_opt_folds() {
    let lir = M"(lir ptr 8
sym @join_zero_cap fn global
sym @wrap_select_bound fn global
sym @ptradd_inbounds_null fn global
sym @masked_eq_fold fn global
sym @bit_set_and_merge fn global
sym @scoped_loop_body fn global
sym @scoped_loop_run fn global noinline
sym @scoped_loop_drive fn global
fn @join_zero_cap
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = icmp.ne v1, v2
  br v4, b1(v2, v2), b4
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v0
  br v7, b2, b3
b2:
  v8 = add.i64 v5, v3
  v9 = add.i64 v6, v3
  v10 = icmp.ult v8, v0
  br v10, b1(v8, v9), b3
b3:
  ret v6
b4:
  ret v2
fn @wrap_select_bound
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = icmp.eq v0, v2
  br v4, b5, b1
b1:
  v5 = sub.i64 v0, v3
  v6 = and.i64 v1, v5
  jmp b2(v6, v0)
b2(v7: i64, v8: i64):
  v9 = icmp.ult v7, v0
  br v9, b3, b6
b3:
  v10 = add.i64 v7, v3
  v11 = icmp.uge v10, v0
  v12 = select.i64 v11, v2, v10
  v13 = sub.i64 v8, v3
  v14 = icmp.ne v13, v2
  br v14, b2(v12, v13), b4
b4:
  ret v12
b5:
  ret v2
b6:
  panic "oob"
fn @ptradd_inbounds_null
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = iconst.i64 0
  v2 = iconst.i64 16
  v3 = iconst.i64 7
  v4 = iconst.i64 9
  v5 = iconst.ptr 0
  v6 = icmp.eq v0, v5
  br v6, b2, b1
b1:
  v7 = ptradd v0, v2 * 1 inbounds
  v8 = ptrtoint.i64 v7
  v9 = icmp.eq v8, v1
  br v9, b2, b3
b2:
  ret v3
b3:
  ret v4
fn @masked_eq_fold
  sig (i8, i8) -> i8
b0(v0: i8, v1: i8):
  v2 = iconst.i8 1
  v3 = and.i8 v0, v2
  v4 = and.i8 v1, v2
  v5 = icmp.ne v3, v4
  ret v5
fn @bit_set_and_merge
  sig (i64) -> i8
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = iconst.i64 4
  v3 = iconst.i64 2
  v4 = icmp.uge v0, v1
  v5 = icmp.ule v0, v2
  v6 = and.i8 v4, v5
  v7 = icmp.ne v0, v3
  v8 = and.i8 v6, v7
  ret v8
fn @scoped_loop_body
  sig (ptr, i64) -> void
  ref p0 24 noalias
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 8
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  store v2, v0+16 align 3
  jmp b1(v3)
b1(v5: i64):
  v6 = icmp.ult v5, v1
  br v6, b2, b3
b2:
  v7 = load.i64 v0+16 align 3
  v8 = add.i64 v7, v2
  store v8, v0+16 align 3
  v9 = add.i64 v5, v4
  jmp b1(v9)
b3:
  ret
fn @scoped_loop_run
  sig (ptr, i64) -> void
  ref p0 24 noalias
b0(v0: ptr, v1: i64):
  call @scoped_loop_body(v0, v1) : (ptr, i64) -> void
  ret
fn @scoped_loop_drive
  sig (i64) -> i64
  slot s0 size 24 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 0
  store v2, v1 align 3
  store v2, v1+8 align 3
  store v2, v1+16 align 3
  call @scoped_loop_run(v1, v0) : (ptr, i64) -> void
  v3 = load.i64 v1+16 align 3
  ret v3
)";
    let (before, after) = optimized(lir);
    verified(&after);
    // JoinFact.z0 soundness: `cap == 0` must return 0, not treat `0 <u 0` as true.
    let z_args: []u64 = [0, 1];
    same_result(&before, &after, "join_zero_cap", z_args, 0);
    let nz_args: []u64 = [4, 1];
    same_result(&before, &after, "join_zero_cap", nz_args, 3);
    // Wrap-around select eliminates the redundant `i <u cap` panic check.
    let wt = text_of(&after, "wrap_select_bound");
    assert(!wt.as_str().contains("panic"), wt.as_str());
    let w_args: []u64 = [8, 11];
    same_result(&before, &after, "wrap_select_bound", w_args, 3);
    // `ptradd.inbounds` null check simplifies to base null check and folds after dominating `v0 != 0`.
    let pt = text_of(&after, "ptradd_inbounds_null");
    assert(!pt.as_str().contains("ptradd"), pt.as_str());
    let p0: []u64 = [0];
    same_result(&before, &after, "ptradd_inbounds_null", p0, 7);
    let p1: []u64 = [64];
    same_result(&before, &after, "ptradd_inbounds_null", p1, 9);
    // `masked_eq_fold`: `(x & 1) != (y & 1)` -> `((x ^ y) & 1) != 0`.
    let mt = text_of(&after, "masked_eq_fold");
    assert(mt.as_str().contains("xor.i8"), mt.as_str());
    for pair in [(0u64, 0u64, 0u64), (0, 1, 1), (2, 3, 1), (3, 5, 0)] {
        let a: []u64 = [pair.0, pair.1];
        same_result(&before, &after, "masked_eq_fold", a, pair.2);
    }
    // `bit_set_and_merge`: `(x >= 1 && x <= 4) && x != 2` preserves exact membership.
    for pair in [(0u64, 0u64), (1, 1), (2, 0), (3, 1), (4, 1), (5, 0)] {
        let a: []u64 = [pair.0];
        same_result(&before, &after, "bit_set_and_merge", a, pair.1);
    }
    // `loop_carry` must respect scope alias classes when inlined body stores to a field inside a loop.
    let sl3: []u64 = [3];
    same_result(&before, &after, "scoped_loop_drive", sl3, 32);
}

@test
fn signed_and_unsigned_checked_range_and_sub_self_fold() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @sadd fn global
sym @smul fn global
sym @usub fn global
sym @subself fn global
fn @sadd
  sig (i16, i16) -> i32
b0(v0: i16, v1: i16):
  v2 = sext.i32 v0
  v3 = sext.i32 v1
  v4, v5 = addo.s.i32 v2, v3
  br v5, b1, b2
b1:
  panic "overflow"
b2:
  ret v4
fn @smul
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 255
  v3 = and.i32 v0, v2
  v4 = and.i32 v1, v2
  v5, v6 = mulo.s.i32 v3, v4
  br v6, b1, b2
b1:
  panic "overflow"
b2:
  ret v5
fn @usub
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 100
  v3 = iconst.i32 50
  v4 = icmp.uge v0, v2
  br v4, b1, b4
b1:
  v5 = icmp.ule v1, v3
  br v5, b2, b4
b2:
  v6, v7 = subo.u.i32 v0, v1
  br v7, b3, b5
b3:
  panic "overflow"
b4:
  v8 = iconst.i32 0
  ret v8
b5:
  ret v6
fn @subself
  sig (i64) -> i64
b0(v0: i64):
  v1, v2 = subo.s.i64 v0, v0
  br v2, b1, b2
b1:
  panic "overflow"
b2:
  ret v1
)",
    );
    for name in ["sadd", "smul", "usub", "subself"] {
        let t = text_of(&a, name);
        assert(!t.contains("panic") && !t.contains("addo") && !t.contains("mulo") && !t.contains("subo"), t.as_str());
    }
    let a1: [u64; 2] = [0x8000, 0x8000];
    same_result(&b, &a, "sadd", a1, 0xFFFF0000);
    let a2: [u64; 2] = [0x123456FF, 0x765432FF];
    same_result(&b, &a, "smul", a2, 255 * 255);
    let a3: [u64; 2] = [120, 45];
    same_result(&b, &a, "usub", a3, 75);
    let a4: [u64; 1] = [0x8000000000000000];
    same_result(&b, &a, "subself", a4, 0);
}

@test
fn nonneg_sdiv_srem_ashr_sext_and_disjoint_range_cmp_fold() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @sdiv8 fn global
sym @srem8 fn global
sym @sdiv_neg1 fn global
sym @ashr_nn fn global
sym @sext_nn fn global
sym @disjoint fn global
fn @sdiv8
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 1023
  v2 = and.i32 v0, v1
  v3 = iconst.i32 8
  v4 = sdiv.i32 v2, v3
  ret v4
fn @srem8
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 1023
  v2 = and.i32 v0, v1
  v3 = iconst.i32 8
  v4 = srem.i32 v2, v3
  ret v4
fn @sdiv_neg1
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 255
  v2 = and.i32 v0, v1
  v3 = iconst.i32 4294967295
  v4 = sdiv.i32 v2, v3
  ret v4
fn @ashr_nn
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 255
  v2 = and.i32 v0, v1
  v3 = iconst.i32 3
  v4 = ashr.i32 v2, v3
  ret v4
fn @sext_nn
  sig (i8) -> i64
b0(v0: i8):
  v1 = iconst.i8 127
  v2 = and.i8 v0, v1
  v3 = sext.i64 v2
  ret v3
fn @disjoint
  sig (i32, i32) -> i8
b0(v0: i32, v1: i32):
  v2 = iconst.i32 7
  v3 = and.i32 v0, v2
  v4 = iconst.i32 16
  v5 = or.i32 v1, v4
  v6 = icmp.ult v3, v5
  ret v6
)",
    );
    let td = text_of(&a, "sdiv8");
    assert(!td.contains("sdiv") && td.contains("lshr.i32"), td.as_str());
    let tr = text_of(&a, "srem8");
    assert(!tr.contains("srem") && tr.contains("and.i32"), tr.as_str());
    let tn = text_of(&a, "sdiv_neg1");
    assert(!tn.contains("sdiv") && tn.contains("neg.i32"), tn.as_str());
    let ta = text_of(&a, "ashr_nn");
    assert(!ta.contains("ashr") && ta.contains("lshr.i32"), ta.as_str());
    let ts = text_of(&a, "sext_nn");
    assert(!ts.contains("sext") && ts.contains("zext.i64"), ts.as_str());
    let tc = text_of(&a, "disjoint");
    assert(!tc.contains("icmp"), tc.as_str());
    let x1: [u64; 1] = [999];
    same_result(&b, &a, "sdiv8", x1, 999 / 8);
    same_result(&b, &a, "srem8", x1, 999 % 8);
    same_result(&b, &a, "sdiv_neg1", x1, 0u32.wrapping_sub(999 & 255));
    same_result(&b, &a, "ashr_nn", x1, (999 & 255) >> 3);
    let x2: [u64; 1] = [200];
    same_result(&b, &a, "sext_nn", x2, 200 & 127);
    let x3: [u64; 2] = [5, 0];
    same_result(&b, &a, "disjoint", x3, 1);
}

@test
fn algebraic_bitwise_reassoc_ext_shift_and_mask_cmp_fold() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @ident fn global
sym @reassoc fn global
sym @extchain fn global
sym @ashr_shl fn global
sym @mask_eq fn global
fn @ident
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = neg.i64 v0
  v3 = neg.i64 v2
  v4 = not.i64 v3
  v5 = not.i64 v4
  v6 = xor.i64 v5, v1
  v7 = xor.i64 v6, v1
  v8 = and.i64 v7, v1
  v9 = or.i64 v8, v7
  v10 = and.i64 v9, v4
  v11 = or.i64 v9, v10
  ret v11
fn @reassoc
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 255
  v2 = and.i64 v0, v1
  v3 = iconst.i64 15
  v4 = and.i64 v2, v3
  v5 = iconst.i64 3
  v6 = mul.i64 v4, v5
  v7 = iconst.i64 5
  v8 = mul.i64 v6, v7
  ret v8
fn @extchain
  sig (i8) -> i64
b0(v0: i8):
  v1 = zext.i32 v0
  v2 = sext.i64 v1
  ret v2
fn @ashr_shl
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 4
  v2 = ashr.i64 v0, v1
  v3 = shl.i64 v2, v1
  ret v3
fn @mask_eq
  sig (i64, i64) -> i8
b0(v0: i64, v1: i64):
  v2 = iconst.i64 3
  v3 = and.i64 v0, v2
  v4 = iconst.i64 5
  v5 = icmp.eq v3, v4
  v6 = not.i64 v0
  v7 = not.i64 v1
  v8 = icmp.eq v6, v7
  v9 = or.i8 v5, v8
  ret v9
)",
    );
    let ti = text_of(&a, "ident");
    assert(
        !ti.contains("neg") && !ti.contains("not") && !ti.contains("xor") && !ti.contains("and") && !ti.contains("or"),
        ti.as_str(),
    );
    let tr = text_of(&a, "reassoc");
    assert(tr.contains("iconst.i64 15") && !tr.contains("iconst.i64 255") && !tr.contains("iconst.i64 3"), tr.as_str());
    let te = text_of(&a, "extchain");
    assert(!te.contains("sext") && te.contains("zext.i64 v0"), te.as_str());
    let ts = text_of(&a, "ashr_shl");
    assert(!ts.contains("ashr") && !ts.contains("shl") && ts.contains("and.i64"), ts.as_str());
    let tm = text_of(&a, "mask_eq");
    assert(!tm.contains("not.i64") && !tm.contains("and.i64") && tm.contains("icmp.eq v0, v1"), tm.as_str());
    let xs: [u64; 2] = [0x123456789ABCDEF5, 0x9876543210];
    same_result(&b, &a, "ident", xs, xs[0]);
    same_result(&b, &a, "reassoc", xs[0..1], (xs[0] & 15) * 15);
    let xb: [u64; 1] = [0xF0];
    same_result(&b, &a, "extchain", xb, 0xF0);
    same_result(&b, &a, "ashr_shl", xs[0..1], xs[0] & ~15u64);
    same_result(&b, &a, "mask_eq", xs, 0);
    let eqs: [u64; 2] = [42, 42];
    same_result(&b, &a, "mask_eq", eqs, 1);
}

@test
fn wide_i128_pow2_identities_and_pairs_zero_word_const_shift() {
    let none = lu::Budgets {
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
    let (b, a) = optimized_split(
        M"(lir ptr 8
sym @udiv16 fn global
sym @urem16 fn global
sym @wmul64 fn global
sym @eq0 fn global
fn @udiv16
  sig (i128) -> i128
b0(v0: i128):
  v1 = wconst.i128 0x10, 0x0
  v2 = udiv.i128 v0, v1
  ret v2
fn @urem16
  sig (i128) -> i128
b0(v0: i128):
  v1 = wconst.i128 0x10, 0x0
  v2 = urem.i128 v0, v1
  ret v2
fn @wmul64
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = zext.i128 v0
  v3 = zext.i128 v1
  v4 = mul.i128 v2, v3
  v5 = wconst.i128 0x40, 0x0
  v6 = lshr.i128 v4, v5
  v7 = trunc.i64 v6
  ret v7
fn @eq0
  sig (i128) -> i8
b0(v0: i128):
  v1 = wconst.i128 0x0, 0x0
  v2 = icmp.eq v0, v1
  ret v2
)",
        0,
        false,
        il::SPEED,
        none,
        true,
        false,
    );
    let td = text_of(&a, "udiv16");
    assert(!td.contains("udiv") && !td.contains("select"), td.as_str());
    let tr = text_of(&a, "urem16");
    assert(!tr.contains("urem") && tr.contains("and.i64"), tr.as_str());
    let tm = text_of(&a, "wmul64");
    assert(tm.contains("mulhu.i64") && !tm.contains("select") && !tm.contains("add.i64"), tm.as_str());
    let te = text_of(&a, "eq0");
    assert(te.contains("or.i64") && !te.contains("xor.i64"), te.as_str());
    let p: [u64; 2] = [0xFFFFFFFFFFFFFF00, 0x1000000000000001];
    same_result(&b, &a, "wmul64", p, (p[0] as u128 * p[1] >> 64usize) as u64);
}

@test
fn float_strict_ieee754_fcmp_sqrt_conv_and_fma_fold() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @fident fn global
sym @fcmp_fold fn global
sym @fconv fn global
fn @fident
  sig (f64) -> f64
b0(v0: f64):
  v1 = fconst.f64 0x0
  v2 = fadd.f64 v0, v1
  v3 = fneg.f64 v2
  v4 = fneg.f64 v3
  v5 = fsub.f64 v4, v1
  v6 = fconst.f64 0x3ff0000000000000
  v7 = fdiv.f64 v5, v6
  ret v7
fn @fcmp_fold
  sig (f64, f64) -> i8
b0(v0: f64, v1: f64):
  v2 = fconst.f64 0x7ff0000000000000
  v3 = fcmp.ogt v0, v2
  v4 = fcmp.olt v0, v0
  v5 = fneg.f64 v0
  v6 = fneg.f64 v1
  v7 = fcmp.olt v5, v6
  v8 = or.i8 v3, v4
  v9 = or.i8 v8, v7
  ret v9
fn @fconv
  sig () -> i32
b0:
  v0 = fconst.f64 0x4022000000000000
  v1 = fsqrt.f64 v0
  v2 = fptosi.i32 v1
  ret v2
)",
    );
    let ti = text_of(&a, "fident");
    assert(!ti.contains("fneg") && !ti.contains("fsub") && !ti.contains("fdiv"), ti.as_str());
    let tc = text_of(&a, "fcmp_fold");
    assert(!tc.contains("fneg") && tc.contains("fcmp.olt v1, v0"), tc.as_str());
    let tf = text_of(&a, "fconv");
    assert(!tf.contains("fsqrt") && !tf.contains("fptosi") && tf.contains("iconst.i32 3"), tf.as_str());
    let empty: [u64; 0] = [];
    same_result(&b, &a, "fconv", empty, 3);
    let xs: [u64; 2] = [0x4000000000000000, 0x3FF0000000000000];
    same_result(&b, &a, "fcmp_fold", xs, 1);
    let nans: [u64; 2] = [0x7FF8000000000000, 0x3FF0000000000000];
    same_result(&b, &a, "fcmp_fold", nans, 0);
}

@test
fn switches_subbyte_bitmap_linear_and_covered_range_eliminate() {
    let none = lu::Budgets {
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
    let (b, a) = optimized_split(
        M"(lir ptr 8
sym @bool12 fn global
sym @linear fn global
fn @bool12
  sig (i32) -> i8
b0(v0: i32):
  v1 = iconst.i8 0
  v2 = iconst.i8 1
  switch v0 [0 -> b1(v2), 2 -> b1(v2), 5 -> b1(v2), 9 -> b1(v2), 11 -> b1(v2), 15 -> b1(v2), 20 -> b1(v2), 25 -> b1(v2), 30 -> b1(v2), 35 -> b1(v2), 40 -> b1(v2), 45 -> b1(v2)] else b1(v1)
b1(v3: i8):
  ret v3
fn @linear
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 100
  v3 = iconst.i32 104
  v4 = iconst.i32 108
  v5 = iconst.i32 112
  v6 = iconst.i32 116
  v7 = iconst.i32 120
  v8 = iconst.i32 124
  v9 = iconst.i32 128
  v10 = iconst.i32 132
  switch v0 [10 -> b1(v2), 11 -> b1(v3), 12 -> b1(v4), 13 -> b1(v5), 14 -> b1(v6), 15 -> b1(v7), 16 -> b1(v8), 17 -> b1(v9), 18 -> b1(v10)] else b1(v1)
b1(v11: i32):
  ret v11
)",
        0,
        false,
        il::SPEED,
        none,
        false,
        true,
    );
    let tb = text_of(&a, "bool12");
    assert(!tb.contains("switch") && !tb.contains("br ") && tb.contains("lshr.i64"), tb.as_str());
    let tl = text_of(&a, "linear");
    assert(!tl.contains("switch") && !tl.contains("br ") && tl.contains("shl.i32"), tl.as_str());
    for x in 0..50u64 {
        let xs: [u64; 1] = [x];
        let want_b: u64 = (x == 0 || x == 2 || x == 5 || x == 9 || x == 11 || x == 15 || x == 20 || x == 25 || x == 30 || x == 35 || x == 40 || x == 45) as u64;
        same_result(&b, &a, "bool12", xs, want_b);
        let want_l: u64 = if x >= 10 && x <= 18 {
            100 + 4 * (x - 10)
        } else {
            0
        };
        same_result(&b, &a, "linear", xs, want_l);
    }
}

@test
fn wide_vector_quarter_trunc_and_reduce_minmax() {
    let src = M"(lir ptr 8
sym @qtrunc fn global
sym @rmin fn global
fn @qtrunc
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v16i32 v0 align 4
  v3 = trunc.v16i8 v2
  store v3, v1 align 4
  ret
fn @rmin
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.v8i32 v0 align 4
  v2 = vop.reduce_min.s.i32(v1)
  ret v2
)";
    let mut err = String::new();
    let q = lparse::parse(src, &mut err);
    assert(q.is_some(), err.as_str());
    let mut pk = q.unwrap();
    pk.cpu.vector = 16;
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
    let tq = text_of(&pk, "qtrunc");
    assert(!tq.contains("slot ") && tq.contains("vunzip"), tq.as_str());
    let tm = text_of(&pk, "rmin");
    assert(!tm.contains("slot ") && tm.contains("vop.min.s.v4i32"), tm.as_str());
}

// Regression test: `param_cycles` sets `prepl[p] = v` before the walk visits `v`'s definition; when the
// walk later forwards `v` (`repl[v] = w`), `Opt::val(p)` must follow `prepl -> repl` transitively so uses
// of `p` take `w` instead of keeping a dangling load of a dead-stored slot `v`.
@test
fn param_cycles_follows_forwarded_load_replacement() {
    let lir = M"(lir ptr 8
sym @f fn global
fn @f
  sig (i32, i64) -> i64
  slot s0 size 8 align 3
b0(v0: i32, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i32 31
  v4 = iconst.i32 29
  v5 = iconst.i64 0
  store v1, v2 align 3
  v6 = load.i64 v2 align 3
  v7 = icmp.eq v0, v3
  br v7, b3(v7, v5, v6), b1
b1:
  v8 = icmp.eq v0, v4
  br v8, b2, b3(v8, v5, v6)
b2:
  v9 = icmp.ne v6, v5
  jmp b3(v9, v5, v6)
b3(v10: i8, v11: i64, v12: i64):
  v13 = select.i64 v10, v11, v12
  ret v13
)";
    let (before, after) = optimized(lir);
    verified(&after);
    let tf = text_of(&after, "f");
    assert(!tf.contains("slot "), tf.as_str());
    let a0: []u64 = [20, 2032];
    same_result(&before, &after, "f", a0, 2032);
    let a1: []u64 = [31, 2032];
    same_result(&before, &after, "f", a1, 0);
    let a2: []u64 = [29, 2032];
    same_result(&before, &after, "f", a2, 0);
    let a3: []u64 = [29, 0];
    same_result(&before, &after, "f", a3, 0);
}

@test
fn val_param_cycle_forwarded_load() {
    let lir = M"(lir ptr 8
sym @pick_i64 fn global
sym @param_cycle_forwarded_load fn global
fn @pick_i64
  sig (i8, i64, i64) -> i64
  bool p0
b0(v0: i8, v1: i64, v2: i64):
  br v0, b1(v1), b1(v2)
b1(v3: i64):
  ret v3
fn @param_cycle_forwarded_load
  sig (i8, i64) -> i64
  bool p0
  slot s0 size 8 align 3
b0(v0: i8, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 0
  store v1, v2 align 3
  v4 = load.i64 v2 align 3
  v5 = call.i64 @pick_i64(v0, v3, v4) : (i8, i64, i64) -> i64
  ret v5
)";
    let (before, after) = optimized(lir);
    verified(&after);
    let f_args: []u64 = [0, 2056];
    same_result(&before, &after, "param_cycle_forwarded_load", f_args, 2056);
    let t_args: []u64 = [1, 2056];
    same_result(&before, &after, "param_cycle_forwarded_load", t_args, 0);
}

// Gap 1: critical-path reassociation over integer `min` (compare+select) and bitwise `or` chains
// places the loop-carried self-recurrence leaf last, including across a 1-hop latch block.
@test
fn reassociate_min_and_bitwise_recurrence() {
    let lir = M"(lir ptr 8
sym @min_chain fn global
sym @or_chain fn global
fn @min_chain
  sig (ptr, ptr, i64, i32) -> i32
b0(v0: ptr, v1: ptr, v2: i64, v3: i32):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = iconst.i32 1
  jmp b1(v4, v3)
b1(v7: i64, v8: i32):
  v9 = icmp.ult v7, v2
  br v9, b2, b4
b2:
  v10 = ptradd v0, v7 * 4
  v11 = load.i32 v10 align 2
  v12 = ptradd v1, v7 * 4
  v13 = load.i32 v12 align 2
  v14 = add.i32 v8, v6
  v15 = icmp.ult v14, v11
  v16 = select.i32 v15, v14, v11
  v17 = icmp.ult v16, v13
  v18 = select.i32 v17, v16, v13
  jmp b3
b3:
  v19 = add.i64 v7, v5
  jmp b1(v19, v18)
b4:
  ret v8
fn @or_chain
  sig (ptr, ptr, i64, i64) -> i64
b0(v0: ptr, v1: ptr, v2: i64, v3: i64):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  jmp b1(v4, v3)
b1(v6: i64, v7: i64):
  v8 = icmp.ult v6, v2
  br v8, b2, b3
b2:
  v9 = ptradd v0, v6 * 8
  v10 = load.i64 v9 align 3
  v11 = ptradd v1, v6 * 8
  v12 = load.i64 v11 align 3
  v13 = or.i64 v7, v10
  v14 = or.i64 v13, v12
  v15 = add.i64 v6, v5
  jmp b1(v15, v14)
b3:
  ret v7
)";
    let after = optimized_only(lir);
    verified(&after);
    // In `min_chain`, the independent loads `v11` and `v13` must be compared/min'd before combining
    // with `left + 1`, and in `or_chain` the two loads must be OR'd before OR'ing with the carried param.
    let bm = body_of(&after, "min_chain");
    let mut found_indep_min = false;
    for i in 0..bm.insts.len() {
        let t = bm.insts[i];
        if t.op == O_SELECT && (t.a & (VPARAM | VFLAG)) == 0 {
            let c = bm.insts[t.a as usize];
            if c.op == O_ICMP && (c.a & (VPARAM | VFLAG)) == 0 && (c.b & (VPARAM | VFLAG)) == 0 && bm.insts[c.a as usize].op == O_LOAD && bm.insts[c.b as usize].op == O_LOAD {
                found_indep_min = true;
            }
        }
    }
    assert(found_indep_min, "reassociate groups independent loads in min chain before loop-carried leaf");
    let bo = body_of(&after, "or_chain");
    let mut found_indep_or = false;
    for i in 0..bo.insts.len() {
        let t = bo.insts[i];
        if t.op == O_OR && (t.a & (VPARAM | VFLAG)) == 0 && (t.b & (VPARAM | VFLAG)) == 0 && bo.insts[t.a as usize].op == O_LOAD && bo.insts[t.b as usize].op == O_LOAD {
            found_indep_or = true;
        }
    }
    assert(found_indep_or, "reassociate groups independent loads in bitwise OR chain before loop-carried leaf");
}

// Gap 2: `common_true` must not merge two overflow flag branches (`VFLAG`) with `or` into one branch.
@test
fn common_true_preserves_separate_overflow_flag_branches() {
    let lir = M"(lir ptr 8
sym @trap fn global ext
sym @checked_pair fn global
fn @checked_pair
  sig (i32, i32, i32) -> i32
b0(v0: i32, v1: i32, v2: i32):
  v3, v4 = addo.u.i32 v0, v1
  br v4, b2, b1
b1:
  v5, v6 = addo.u.i32 v3, v2
  br v6, b2, b3
b2: unlikely
  call @trap() : () -> void
  unreachable
b3:
  ret v5
)";
    let (before, after) = optimized(lir);
    verified(&after);
    let tf = text_of(&after, "checked_pair");
    assert(!tf.contains("or.i8"), tf.as_str());
    let a0: []u64 = [10, 20, 30];
    same_result(&before, &after, "checked_pair", a0, 60);
}

// Gap 6: `O_VSEL` mask rules generalize `choose(m, 1, 0)` to two constants (`(-2, -1)`, `(2, 1)`,
// `(k, 0)`, `(-1, k)`) and `choose(m, x + k, x)`.
@test
fn vsel_mask_simplifications() {
    let lir = M"(lir ptr 8
sym @masks fn global
fn @masks
  sig (v4i32, v4i32, v4i32) -> v4i32
b0(v0: v4i32, v1: v4i32, v2: v4i32):
  v3 = vcmp.eq.v4i32 v0, v1
  v4 = iconst.i32 -2
  v5 = iconst.i32 -1
  v6 = iconst.i32 2
  v7 = iconst.i32 1
  v8 = iconst.i32 0
  v9 = iconst.i32 5
  v10 = splat.v4i32 v4
  v11 = splat.v4i32 v5
  v12 = splat.v4i32 v6
  v13 = splat.v4i32 v7
  v14 = splat.v4i32 v8
  v15 = splat.v4i32 v9
  v16 = vsel.v4i32 v3, v10, v11
  v17 = vsel.v4i32 v3, v12, v13
  v18 = vsel.v4i32 v3, v15, v14
  v19 = vsel.v4i32 v3, v11, v15
  v20 = add.v4i32 v2, v13
  v21 = vsel.v4i32 v3, v20, v2
  v22 = add.v4i32 v2, v15
  v23 = vsel.v4i32 v3, v22, v2
  v24 = add.v4i32 v16, v17
  v25 = add.v4i32 v24, v18
  v26 = add.v4i32 v25, v19
  v27 = add.v4i32 v26, v21
  v28 = add.v4i32 v27, v23
  ret v28
)";
    let after = optimized_only(lir);
    verified(&after);
    let tf = text_of(&after, "masks");
    assert(!tf.contains("vsel."), tf.as_str());
}

// Gap 8: `frozen` propagates read-only pointers through non-entry block parameters (enabling LICM
// across writes to a disjoint buffer), and `j - 1 <u j` folds under a `j >= 1` loop bound.
@test
fn frozen_block_param_and_sub_range_fold() {
    let lir = M"(lir ptr 8
sym @trap fn global ext
sym @hoist_and_fold fn global
fn @hoist_and_fold
  sig (ptr, ptr, ptr, i64, i64) -> i64
  ref p0 8 readonly
  ref p1 8 readonly
b0(v0: ptr, v1: ptr, v2: ptr, v3: i64, v4: i64):
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  v7 = icmp.eq v3, v5
  br v7, b1, b2
b1:
  store v6, v2 align 3
  jmp b3(v0)
b2:
  store v5, v2 align 3
  jmp b3(v1)
b3(v8: ptr):
  jmp b4(v6, v5)
b4(v9: i64, v10: i64):
  v11 = load.i64 v8 align 3
  v12 = icmp.ult v9, v4
  br v12, b5, b8(v10)
b5:
  v13 = sub.i64 v9, v6
  v14 = icmp.ult v13, v4
  br v14, b6, b7
b6:
  v15 = ptradd v2, v9 * 8
  store v11, v15 align 3
  v16 = add.i64 v10, v11
  v17 = add.i64 v9, v6
  jmp b4(v17, v16)
b7: unlikely
  call @trap() : () -> void
  unreachable
b8(v18: i64):
  ret v18
)";
    let after = optimized_only(lir);
    verified(&after);
    let tf = text_of(&after, "hoist_and_fold");
    assert(!tf.contains("@trap"), tf.as_str());
    // `load.i64 v8` must be hoisted into preheader `b3` (before loop header `b4`, not in loop latch `b5`).
    let bf = body_of(&after, "hoist_and_fold");
    let mut load_blk: u32 = NONE;
    let mut loop_store_blk: u32 = NONE;
    for k in 0..bf.blocks.len() {
        let bk = bf.blocks[k];
        let mut back_edge = false;
        let term = bf.insts[(bk.start + bk.len - 1) as usize];
        for e in 0..edge_count(term) {
            if bf.edge_target(edge_of(bf, term, e)) <= k as u32 {
                back_edge = true;
            }
        }
        for i in bk.start..bk.start + bk.len {
            if bf.insts[i as usize].op == O_LOAD {
                load_blk = k as u32;
            }
            if back_edge && bf.insts[i as usize].op == O_STORE {
                loop_store_blk = k as u32;
            }
        }
    }
    assert(load_blk != NONE && loop_store_blk != NONE && load_blk < loop_store_blk, tf.as_str());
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

// Associative unsigned `addo.u` tail-recursion elimination converts one branch of `fib(n-1) + fib(n-2)`
// into a loop while preserving overflow traps; signed `addo.s` is not rewritten because reordering
// signed additions can change whether an intermediate sum overflows.
@test
fn gap1_associative_addo_tre() {
    let lir = M"(lir ptr 8
sym @fib_u fn global noinline
sym @fib_s fn global noinline
fn @fib_u
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 2
  v2 = icmp.ult v0, v1
  br v2, b1, b2
b1:
  ret v0
b2:
  v3 = iconst.i32 1
  v4 = sub.i32 v0, v3
  v5 = call.i32 @fib_u(v4) : (i32) -> i32
  v6 = sub.i32 v0, v1
  v7 = call.i32 @fib_u(v6) : (i32) -> i32
  v8, v9 = addo.u.i32 v5, v7
  br v9, b4, b3
b3:
  ret v8
b4: cold
  panic "overflow"
fn @fib_s
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 2
  v2 = icmp.slt v0, v1
  br v2, b1, b2
b1:
  ret v0
b2:
  v3 = iconst.i32 1
  v4 = sub.i32 v0, v3
  v5 = call.i32 @fib_s(v4) : (i32) -> i32
  v6 = sub.i32 v0, v1
  v7 = call.i32 @fib_s(v6) : (i32) -> i32
  v8, v9 = addo.s.i32 v5, v7
  br v9, b4, b3
b3:
  ret v8
b4: cold
  panic "overflow"
)";
    let mut err = String::new();
    let before = lparse::parse(lir, &mut err).unwrap();
    let mut after = lparse::parse(lir, &mut err).unwrap();
    after.tail = true;
    let none = Vector::<bool>::new();
    let no_lu = lu::Budgets {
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
    lrun::optimize(&mut after, &none, lopt::Config { inline: il::SPEED, loops: no_lu });
    verified(&after);
    let tu = text_of(&after, "fib_u");
    let ts = text_of(&after, "fib_s");
    assert(count_of(&tu, "call.i32 @fib_u") == 1, tu.as_str());
    assert(count_of(&ts, "call.i32 @fib_s") == 2, ts.as_str());
    let wants: []u64 = [0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55];
    for i in 0..wants.len() {
        let a: []u64 = [i as u64];
        same_result(&before, &after, "fib_u", a, wants[i]);
        same_result(&before, &after, "fib_s", a, wants[i]);
    }
}

// A branch that decides `x == c` lets `order_decided` fold dominated `icmp.eq`/`icmp.ne` on `x` and `c`.
@test
fn gap5b_order_decided_known_eq() {
    let lir = M"(lir ptr 8
sym @f fn global
fn @f
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = icmp.eq v0, v1
  br v2, b1, b2
b1:
  v3 = icmp.ne v0, v1
  v4 = iconst.i32 10
  v5 = iconst.i32 20
  v6 = select.i32 v3, v4, v5
  ret v6
b2:
  v7 = icmp.eq v0, v1
  v8 = iconst.i32 30
  v9 = iconst.i32 40
  v10 = select.i32 v7, v8, v9
  ret v10
)";
    let (before, after) = optimized(lir);
    verified(&after);
    let tf = text_of(&after, "f");
    assert(count_of(&tf, "icmp.") == 1, tf.as_str());
    let a0: []u64 = [0];
    let a1: []u64 = [7];
    same_result(&before, &after, "f", a0, 20);
    same_result(&before, &after, "f", a1, 40);
}

// Vector min/max identity folds (`vmin.u(x, UMAX)`, `vmax.u(x, 0)`, `vmin.s(x, SMAX)`, `vmax.s(x, SMIN)`),
// `saturating_add(x, 0) -> x`, and DCE of unused `saturating_add`.
@test
fn gap10_vector_min_max_identity_and_dead_sat_add() {
    let lir = M"(lir ptr 8
sym @vec_id fn global
fn @vec_id
  sig (i32) -> i32
b0(v0: i32):
  v1 = splat.v4i32 v0
  v2 = wconst.v4i32 0xffffffffffffffff, 0xffffffffffffffff
  v3 = wconst.v4i32 0x0000000000000000, 0x0000000000000000
  v4 = wconst.v4i32 0x7fffffff7fffffff, 0x7fffffff7fffffff
  v5 = wconst.v4i32 0x8000000080000000, 0x8000000080000000
  v6 = vop.min.v4i32 (v1, v2)
  v7 = vop.max.v4i32 (v6, v3)
  v8 = vop.min.s.v4i32 (v7, v4)
  v9 = vop.max.s.v4i32 (v8, v5)
  v10 = vop.saturating_add.v4i32 (v9, v3)
  v11 = vop.saturating_add.v4i32 (v9, v2)
  v12 = vextract.0.i32 v10
  ret v12
)";
    let (before, after) = optimized(lir);
    verified(&after);
    let tf = text_of(&after, "vec_id");
    assert(count_of(&tf, "vop.min") == 0, tf.as_str());
    assert(count_of(&tf, "vop.max") == 0, tf.as_str());
    assert(count_of(&tf, "saturating_add") == 0, tf.as_str());
    for x in [0u64, 1, 42, 0x7fffffff, 0x80000000, 0xffffffff] {
        let a: []u64 = [x];
        same_result(&before, &after, "vec_id", a, x);
    }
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

// `Opt::reassociate` balances bitwise chains, folds multiple constants before regrouping, recovers and
// preserves arm64 `FOLD_SHOP` shift pairing (never pairing two shifts or a shift with a constant), and
// hides 3-leaf latency behind loads.
@test
fn reassociate_bitwise_folds_constants_preserves_shifts_and_hides_latency() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @or_tree4 fn global
sym @or_fold_consts fn global
sym @or_recover_shift fn global
sym @or_keep_shifts fn global
sym @add_3leaf_load fn global
fn @or_tree4
  sig (i32, i32, i32, i32) -> i32
b0(v0: i32, v1: i32, v2: i32, v3: i32):
  v4 = or.i32 v0, v1
  v5 = or.i32 v4, v2
  v6 = or.i32 v5, v3
  ret v6
fn @or_fold_consts
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 721420288
  v3 = iconst.i32 3221226464
  v4 = or.i32 v0, v2
  v5 = or.i32 v4, v1
  v6 = or.i32 v5, v3
  ret v6
fn @or_recover_shift
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i32 721420288
  v3 = iconst.i32 5
  v4 = shl.i32 v1, v3
  v5 = or.i32 v4, v2
  v6 = or.i32 v5, v0
  ret v6
fn @or_keep_shifts
  sig (i32, i32, i32) -> i32
b0(v0: i32, v1: i32, v2: i32):
  v3 = iconst.i32 721420288
  v4 = iconst.i32 5
  v5 = iconst.i32 16
  v6 = shl.i32 v1, v4
  v7 = shl.i32 v2, v5
  v8 = or.i32 v0, v3
  v9 = or.i32 v8, v6
  v10 = or.i32 v9, v7
  ret v10
fn @add_3leaf_load
  sig (ptr, i64, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64):
  v3 = load.i64 v0 align 3
  v4 = add.i64 v3, v1
  v5 = add.i64 v4, v2
  ret v5
)",
    );
    verified(&a);
    // 4-leaf `or` balances into `(v0 | v1) | (v2 | v3)`: `v2` and `v3` combine directly.
    let t4 = text_of(&a, "or_tree4");
    assert(t4.contains("or.i32 v2, v3") || t4.contains("or.i32 v3, v2"), t4.as_str());
    // Constant folding inside `or` chain: `0x2b000000 | 0xc00003e0 = 0xeb0003e0` (`-352320544` as signed i32).
    let tf = text_of(&a, "or_fold_consts");
    assert(tf.contains("-352320544"), tf.as_str());
    // Shift fold recovery: `v0` pairs with `shl` (`v4`) first, constant (`v2`) stays in second operand of root.
    let tr = text_of(&a, "or_recover_shift");
    assert(tr.contains("or.i32 v0, v4") && tr.contains(", v2"), tr.as_str());
    // Both shifts stay separated from each other and from the constant.
    let tk = text_of(&a, "or_keep_shifts");
    assert(!tk.contains("or.i32 v6, v7") && !tk.contains("or.i32 v7, v6"), tk.as_str());
    assert(!tk.contains("or.i32 v6, v3") && !tk.contains("or.i32 v3, v6"), tk.as_str());
    assert(!tk.contains("or.i32 v7, v3") && !tk.contains("or.i32 v3, v7"), tk.as_str());
    // 3-leaf load latency hiding: `v1` and `v2` add first, independent of `load`.
    let tl = text_of(&a, "add_3leaf_load");
    assert(tl.contains("add.i64 v1, v2") || tl.contains("add.i64 v2, v1"), tl.as_str());
    let q4: []u64 = [0x11, 0x220, 0x3300, 0x44000];
    same_result(&b, &a, "or_tree4", q4, 0x47331);
    let q2: []u64 = [0x15, 0x2a0];
    same_result(&b, &a, "or_fold_consts", q2, 0xeb0003e0u64 | 0x15 | 0x2a0);
    let qr: []u64 = [7, 9];
    same_result(&b, &a, "or_recover_shift", qr, 0x2b000000u64 | 9u64 << 5 | 7);
    let qk: []u64 = [7, 9, 11];
    same_result(&b, &a, "or_keep_shifts", qk, 0x2b000000u64 | 7 | 9u64 << 5 | 11u64 << 16);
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

// Post-opt function merging (`merge_funcs_jobs`):
// - Phase 1 merges identical non-address-taken `local` bodies (`@exact_a` / `@exact_b`) and leaves
//   address-taken duplicates (`@exact_taken`) untouched.
// - Phase 2 merges 3 structurally identical `local` bodies (`@p_a` / `@p_b` / `@p_c`, >= 18 insts)
//   differing in a single entry `iconst.i64` into one parameterized body.
@test
fn merge_funcs_exact_and_one_const_diff_merges_and_preserves_addr_taken() {
    let lir = M"(lir ptr 8
sym @p_c fn local noinline
sym @p_b fn local noinline
sym @p_a fn local noinline
sym @exact_taken fn local noinline
sym @exact_b fn local noinline
sym @exact_a fn local noinline
sym @drive fn global

fn @exact_a
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 7
  v2 = mul.i64 v0, v1
  v3 = iconst.i64 3
  v4 = add.i64 v2, v3
  ret v4

fn @exact_b
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 7
  v2 = mul.i64 v0, v1
  v3 = iconst.i64 3
  v4 = add.i64 v2, v3
  ret v4

fn @exact_taken
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 7
  v2 = mul.i64 v0, v1
  v3 = iconst.i64 3
  v4 = add.i64 v2, v3
  ret v4

fn @p_a
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 11
  v2 = add.i64 v0, v1
  v3 = mul.i64 v2, v0
  v4 = xor.i64 v3, v1
  v5 = add.i64 v4, v2
  v6 = sub.i64 v5, v0
  v7 = mul.i64 v6, v1
  v8 = add.i64 v7, v3
  v9 = xor.i64 v8, v4
  v10 = add.i64 v9, v5
  v11 = sub.i64 v10, v6
  v12 = add.i64 v11, v7
  v13 = xor.i64 v12, v8
  v14 = add.i64 v13, v9
  v15 = sub.i64 v14, v10
  v16 = add.i64 v15, v11
  v17 = xor.i64 v16, v12
  v18 = add.i64 v17, v13
  ret v18

fn @p_b
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 22
  v2 = add.i64 v0, v1
  v3 = mul.i64 v2, v0
  v4 = xor.i64 v3, v1
  v5 = add.i64 v4, v2
  v6 = sub.i64 v5, v0
  v7 = mul.i64 v6, v1
  v8 = add.i64 v7, v3
  v9 = xor.i64 v8, v4
  v10 = add.i64 v9, v5
  v11 = sub.i64 v10, v6
  v12 = add.i64 v11, v7
  v13 = xor.i64 v12, v8
  v14 = add.i64 v13, v9
  v15 = sub.i64 v14, v10
  v16 = add.i64 v15, v11
  v17 = xor.i64 v16, v12
  v18 = add.i64 v17, v13
  ret v18

fn @p_c
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 33
  v2 = add.i64 v0, v1
  v3 = mul.i64 v2, v0
  v4 = xor.i64 v3, v1
  v5 = add.i64 v4, v2
  v6 = sub.i64 v5, v0
  v7 = mul.i64 v6, v1
  v8 = add.i64 v7, v3
  v9 = xor.i64 v8, v4
  v10 = add.i64 v9, v5
  v11 = sub.i64 v10, v6
  v12 = add.i64 v11, v7
  v13 = xor.i64 v12, v8
  v14 = add.i64 v13, v9
  v15 = sub.i64 v14, v10
  v16 = add.i64 v15, v11
  v17 = xor.i64 v16, v12
  v18 = add.i64 v17, v13
  ret v18

fn @drive
  sig (i64) -> i64
b0(v0: i64):
  v1 = call.i64 @exact_a(v0) : (i64) -> i64
  v2 = call.i64 @exact_b(v0) : (i64) -> i64
  v3 = symaddr @exact_taken
  v4 = call.ind.i64 v3(v0) : (i64) -> i64
  v5 = call.i64 @p_a(v0) : (i64) -> i64
  v6 = call.i64 @p_b(v0) : (i64) -> i64
  v7 = call.i64 @p_c(v0) : (i64) -> i64
  v8 = add.i64 v1, v2
  v9 = add.i64 v8, v4
  v10 = add.i64 v9, v5
  v11 = add.i64 v10, v6
  v12 = add.i64 v11, v7
  ret v12
)";
    let mut err = String::new();
    let before = lparse::parse(lir, &mut err).unwrap();
    let mut after = lparse::parse(lir, &mut err).unwrap();
    let held_ref = Vector::<bool>::new();
    lopt::merge_funcs_jobs(&mut after, &held_ref, false, 1);
    verified(&after);
    assert(after.syms[after.find_symbol("exact_a") as usize].def != NONE, "exact_a stays canonical");
    assert(after.syms[after.find_symbol("exact_b") as usize].def == NONE, "exact_b detaches");
    assert(after.syms[after.find_symbol("exact_taken") as usize].def != NONE, "address-taken stays");
    assert(after.syms[after.find_symbol("p_a") as usize].def != NONE, "p_a stays canonical");
    assert(after.syms[after.find_symbol("p_b") as usize].def == NONE, "p_b detaches");
    assert(after.syms[after.find_symbol("p_c") as usize].def == NONE, "p_c detaches");
    let td = text_of(&after, "drive");
    assert(count_of(&td, "@exact_a(") == 2 && !td.contains("@exact_b"), td.as_str());
    assert(count_of(&td, "@p_a(") == 3 && !td.contains("@p_b") && !td.contains("@p_c"), td.as_str());
    let mut e = leval::Eval::new(&before);
    let args: []u64 = [5];
    let want = e.run(before.find_symbol("drive"), args).value;
    same_result(&before, &after, "drive", args, want);
}

// Partial-constant cold call argument outlining (`outline_cold_args`): `>= 3` cold (`BLOCK_RARE`)
// direct calls sharing the same callee and `>= 2` identical constant arguments factor into one
// deterministic cold wrapper `@<caller>.ca.<hash>`, shrinking each cold site to pass only the
// variable arguments. Both `outline_cold_args` and `merge_funcs_jobs` are invariant to `pk.syms`
// index order (worker-count / parallel lowering independence).
@test
fn outline_cold_args_factors_shared_cold_const_args() {
    let lir = M"(lir ptr 8
sym @tag data local
sym @sink fn local noinline
sym @drive fn global
data @tag size 8 align 3

fn @sink
  sig (i64, i64, ptr) -> i64
b0(v0: i64, v1: i64, v2: ptr):
  v3 = load.i64 v2 align 3
  v4 = add.i64 v0, v1
  v5 = add.i64 v4, v3
  ret v5

fn @drive
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = icmp.eq v0, v1
  br v2, b1, b2
b1: cold
  v3 = iconst.i64 42
  v4 = symaddr @tag
  v5 = call.i64 @sink(v0, v3, v4) : (i64, i64, ptr) -> i64
  ret v5
b2:
  v6 = iconst.i64 2
  v7 = icmp.eq v0, v6
  br v7, b3, b4
b3: cold
  v8 = iconst.i64 42
  v9 = symaddr @tag
  v10 = call.i64 @sink(v0, v8, v9) : (i64, i64, ptr) -> i64
  ret v10
b4:
  v11 = iconst.i64 3
  v12 = icmp.eq v0, v11
  br v12, b5, b6
b5: cold
  v13 = iconst.i64 42
  v14 = symaddr @tag
  v15 = call.i64 @sink(v0, v13, v14) : (i64, i64, ptr) -> i64
  ret v15
b6:
  ret v0
)";
    let mut err = String::new();
    let before = lparse::parse(lir, &mut err).unwrap();
    let mut after = lparse::parse(lir, &mut err).unwrap();
    lopt::outline_cold_args(&mut after);
    verified(&after);
    let mut wname = String::new();
    for s in 0..after.syms.len() {
        let nm = after.spell(after.syms[s].name);
        if nm.starts_with("drive.ca.") {
            wname = String::from_str(nm);
            break;
        }
    }
    assert(wname.len() != 0, "cold wrapper created with deterministic caller.ca.<hash> name");
    let td = text_of(&after, "drive");
    let call_pat = format("@{}(", wname.as_str());
    assert(count_of(&td, &call_pat) == 3 && !td.contains("@sink("), td.as_str());
    let tw = text_of(&after, &wname);
    assert(tw.contains("@sink("), tw.as_str());
    // Reversing symbol declaration order must produce the exact same wrapper symbol name and IR.
    let lir_rev = M"(lir ptr 8
sym @drive fn global
sym @sink fn local noinline
sym @tag data local
data @tag size 8 align 3

fn @sink
  sig (i64, i64, ptr) -> i64
b0(v0: i64, v1: i64, v2: ptr):
  v3 = load.i64 v2 align 3
  v4 = add.i64 v0, v1
  v5 = add.i64 v4, v3
  ret v5

fn @drive
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = icmp.eq v0, v1
  br v2, b1, b2
b1: cold
  v3 = iconst.i64 42
  v4 = symaddr @tag
  v5 = call.i64 @sink(v0, v3, v4) : (i64, i64, ptr) -> i64
  ret v5
b2:
  v6 = iconst.i64 2
  v7 = icmp.eq v0, v6
  br v7, b3, b4
b3: cold
  v8 = iconst.i64 42
  v9 = symaddr @tag
  v10 = call.i64 @sink(v0, v8, v9) : (i64, i64, ptr) -> i64
  ret v10
b4:
  v11 = iconst.i64 3
  v12 = icmp.eq v0, v11
  br v12, b5, b6
b5: cold
  v13 = iconst.i64 42
  v14 = symaddr @tag
  v15 = call.i64 @sink(v0, v13, v14) : (i64, i64, ptr) -> i64
  ret v15
b6:
  ret v0
)";
    let mut after_rev = lparse::parse(lir_rev, &mut err).unwrap();
    lopt::outline_cold_args(&mut after_rev);
    verified(&after_rev);
    assert(after_rev.find_symbol(&wname) != NONE, "wrapper name independent of symbol table order");
    assert(text_of(&after_rev, "drive").equals(&td), "caller IR independent of symbol table order");
    assert(text_of(&after_rev, &wname).equals(&tw), "wrapper IR independent of symbol table order");
    for x in 0u64..5u64 {
        let args: []u64 = [x];
        let want = if x >= 1 && x <= 3 {
            x + 42
        } else {
            x
        };
        same_result(&before, &after, "drive", args, want);
    }
}

@test
fn nonzero_add_zext_threads_past_zero_check() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @ext fn global
sym @probe fn global
fn @probe
  sig (i32, i32) -> i64
b0(v0: i32, v1: i32):
  v2 = iconst.i32 0
  v3 = iconst.i64 0
  v4 = iconst.i64 3
  v5 = iconst.i64 2
  v6 = zext.i64 v0
  v7 = add.i64 v6, v4
  v8 = icmp.ne v1, v2
  br v8, b1, b2
b1:
  v9 = add.i64 v7, v5
  jmp b3(v9)
b2:
  v10 = call.i64 @ext(v7) : (i64) -> i64
  jmp b3(v10)
b3(v11: i64):
  v12 = icmp.ne v11, v3
  br v12, b4, b5
b4:
  v13 = add.i64 v11, v4
  ret v13
b5:
  ret v3
)",
    );
    verified(&a);
    let t = text_of(&a, "probe");
    // `b1` (`zext(u32) + 3 + 2`) is provably nonzero and must thread past the `!= 0` check straight to
    // the return-add block, collapsing `b3` into `b2` (5 blocks `b0..b4` instead of 6).
    assert(!t.contains("b5:"), t.as_str());
    assert(t.contains("v11 = icmp.ne v10, v4"), t.as_str());
    let _ = b;
}

@test
fn mul_high_constant_and_identity_folds() {
    let lir = M"(lir ptr 8
sym @f fn global
fn @f
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = mulhu.i64 v0, v1
  v4 = mulhu.i64 v1, v0
  v5 = mulhu.i64 v0, v2
  v6 = mulhs.i64 v0, v1
  v7 = iconst.i64 18446744073709551615
  v8 = mulhu.i64 v7, v7
  v9 = iconst.i64 -2
  v10 = iconst.i64 3
  v11 = mulhs.i64 v9, v10
  v12 = add.i64 v3, v4
  v13 = add.i64 v12, v5
  v14 = add.i64 v13, v6
  v15 = add.i64 v14, v8
  v16 = add.i64 v15, v11
  ret v16
)";
    let (before, after) = optimized(lir);
    let txt = text_of(&after, "f");
    assert(!txt.contains("mulhu"), "mulhu with 0, 1, or constants must fold away");
    assert(!txt.contains("mulhs"), "mulhs with 0 or constants must fold away");
    // u64::MAX * u64::MAX high = u64::MAX - 1 (0xFFFFFFFFFFFFFFFE); (-2i64) * 3i64 high = -1 (0xFFFFFFFFFFFFFFFF)
    // sum = 0xFFFFFFFFFFFFFFFD.
    let xs: []u64 = [0, 1, 42, 0x8000000000000000, 0xFFFFFFFFFFFFFFFF];
    for i in 0..xs.len() {
        let args: []u64 = [xs[i]];
        same_result(&before, &after, "f", args, 0xFFFFFFFFFFFFFFFDu64);
    }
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
fn bounded_addo_eliminates_overflow_via_caller_range_and_inlined_loop() {
    let lir = M"(lir ptr 8
sym @sum_u8 fn local
sym @drive fn global
fn @sum_u8
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i32 0
  jmp b1(v2, v3)
b1(v4: i64, v5: i32):
  v6 = icmp.ult v4, v1
  br v6, b2, b4
b2:
  v7 = ptradd v0, v4 * 1
  v8 = load.i8 v7 align 1
  v9 = zext.i32 v8
  v10, v11 = addo.u.i32 v5, v9
  br v11, b3, b5
b3: cold
  panic "overflow"
b4:
  ret v5
b5:
  v12 = iconst.i64 1
  v13 = add.i64 v4, v12
  jmp b1(v13, v10)
fn @drive
  sig (ptr, i64) -> i32
  range p1 u 0 1000
b0(v0: ptr, v1: i64):
  v2 = call.i32 @sum_u8(v0, v1) : (ptr, i64) -> i32
  ret v2
)";
    let (_, after) = optimized_loops(
        lir,
        0,
        false,
        lu::Budgets {
            peel: 0,
            partial: 2,
            version: 0,
            version_checks: 0,
            unswitch: 0,
            rotate: 0,
            vector: 0,
            interleave: 0,
            fin: 1,
        },
    );
    verified(&after);
    let td = text_of(&after, "drive");
    // Caller range `v1 <= 1000` + `zext.i32(load.i8) <= 255` proves `1000 * 255 <= u32::MAX`,
    // eliminating `addo.u.i32` and the overflow panic inside the inlined loop.
    assert(!td.contains("addo"), td.as_str());
    assert(!td.contains("panic"), td.as_str());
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

// A dominating `(v & k) == c` branch records `k & ~c` as known-zero bits on `v` (`order_facts` -> `note_kzero`),
// folding dominated bit-tests (`v & m`), redundant masks (`v & ~zero_bits`), and impossible equalities (`v == d`).
@test
fn branch_known_zero_folds_dominated_masks_and_eq() {
    let text = M"(lir ptr 8
sym @zero_branch fn global
sym @partial_branch fn global
fn @zero_branch
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 3221225472
  v2 = and.i32 v0, v1
  v3 = iconst.i32 0
  v4 = icmp.eq v2, v3
  br v4, b1, b4
b1:
  v5 = iconst.i32 4294967295
  v6 = icmp.eq v0, v5
  br v6, b2, b3
b2:
  v7 = iconst.i32 99
  ret v7
b3:
  v8 = iconst.i32 2147483648
  v9 = and.i32 v0, v8
  v10 = iconst.i32 2147483647
  v11 = and.i32 v0, v10
  v12 = add.i32 v9, v11
  ret v12
b4:
  v13 = iconst.i32 7
  ret v13
fn @partial_branch
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 3221225472
  v2 = and.i32 v0, v1
  v3 = iconst.i32 1073741824
  v4 = icmp.eq v2, v3
  br v4, b1, b2
b1:
  v5 = iconst.i32 2147483648
  v6 = and.i32 v0, v5
  v7 = iconst.i32 2147483647
  v8 = and.i32 v0, v7
  v9 = add.i32 v6, v8
  ret v9
b2:
  v10 = iconst.i32 11
  ret v10
)";
    let (before, after) = optimized(text);
    let inputs: [u64; 5] = [0u64, 42u64, 0x40000005u64, 0x80000009u64, 0xFFFFFFFFu64];
    let want_zero: [u64; 5] = [0u64, 42u64, 7u64, 7u64, 7u64];
    let want_part: [u64; 5] = [11u64, 11u64, 0x40000005u64, 11u64, 11u64];
    for q in 0..5usize {
        let args: [u64; 1] = [inputs[q]];
        same_result(&before, &after, "zero_branch", args[0..1], want_zero[q]);
        same_result(&before, &after, "partial_branch", args[0..1], want_part[q]);
    }
    let zt = text_of(&after, "zero_branch");
    assert(!zt.contains("4294967295"), zt.as_str());
    assert(!zt.contains("2147483647"), zt.as_str());
    assert(!zt.contains("add.i32"), zt.as_str());
    let pt = text_of(&after, "partial_branch");
    assert(!pt.contains("2147483647"), pt.as_str());
    assert(!pt.contains("add.i32"), pt.as_str());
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

// Variable-vs-variable comparisons implied by dominating branches (including across a diamond and
// through a `zext` in the join block) jump-thread so redundant post-loop exit checks fold away.
@test
fn implied_icmp_threads_loop_exit_comparison() {
    let src = M"(lir ptr 8
sym @scan fn global
fn @scan
  sig (i32, i64, i32) -> i64
b0(v0: i32, v1: i64, v2: i32):
  v3 = zext.i64 v0
  v4 = icmp.ult v3, v1
  br v4, b1, b6
b1:
  v5 = iconst.i32 0
  v6 = icmp.eq v2, v5
  br v6, b2, b3
b2:
  jmp b3
b3:
  v7 = iconst.i32 1
  v8 = icmp.eq v2, v7
  br v8, b4(v0), b5(v0)
b4(v9: i32):
  v10 = iconst.i32 1
  v11 = add.i32 v9, v10
  v12 = zext.i64 v11
  v13 = icmp.ult v12, v1
  br v13, b8, b5(v11)
b5(v14: i32):
  v15 = zext.i64 v14
  v16 = icmp.ult v15, v1
  br v16, b7, b6
b6:
  v17 = iconst.i64 99
  ret v17
b7:
  v18 = zext.i64 v14
  ret v18
b8:
  jmp b5(v11)
)";
    let (before, after) = optimized(src);
    let a0: [u64; 3] = [2u64, 5u64, 0u64];
    let a1: [u64; 3] = [2u64, 5u64, 1u64];
    let a2: [u64; 3] = [4u64, 5u64, 1u64];
    let a3: [u64; 3] = [5u64, 5u64, 0u64];
    same_result(&before, &after, "scan", a0[0..3], 2u64);
    same_result(&before, &after, "scan", a1[0..3], 3u64);
    same_result(&before, &after, "scan", a2[0..3], 99u64);
    same_result(&before, &after, "scan", a3[0..3], 99u64);
    // Only the two original `icmp.ult` checks remain (`b0` and `b4`); the redundant `b5` check threads away.
    let sbody = &after.bodies[after.syms[after.find_symbol("scan") as usize].def as usize];
    let mut n_ult: u32 = 0;
    for i in 0..sbody.insts.len() {
        let t = sbody.insts[i];
        if t.op == O_ICMP && t.aux == C_ULT {
            n_ult += 1;
        }
    }
    assert(n_ult == 2, text_of(&after, "scan").as_str());
}

@test
fn bit_set_folds_two_leaf_adjacent_and_one_bit_diff() {
    let src = M"(lir ptr 8
sym @adj fn global
sym @bit1 fn global
sym @zero1_ne fn global
fn @adj
  sig (i8) -> i8
b0(v0: i8):
  v1 = iconst.i8 23
  v2 = iconst.i8 24
  v3 = icmp.eq v0, v1
  v4 = icmp.eq v0, v2
  v5 = or.i8 v3, v4
  ret v5
fn @bit1
  sig (i8) -> i8
b0(v0: i8):
  v1 = iconst.i8 65
  v2 = iconst.i8 97
  v3 = icmp.eq v0, v1
  v4 = icmp.eq v0, v2
  v5 = or.i8 v3, v4
  ret v5
fn @zero1_ne
  sig (i8) -> i8
b0(v0: i8):
  v1 = iconst.i8 0
  v2 = iconst.i8 1
  v3 = icmp.ne v0, v1
  v4 = icmp.ne v0, v2
  v5 = and.i8 v3, v4
  ret v5
)";
    let (before, after) = optimized(src);
    for x in [0u64, 1, 2, 22, 23, 24, 25, 64, 65, 66, 96, 97, 98, 255] {
        let a: [u64; 1] = [x];
        same_result(
            &before,
            &after,
            "adj",
            a[0..1],
            if x == 23 || x == 24 {
                1
            } else {
                0
            },
        );
        same_result(
            &before,
            &after,
            "bit1",
            a[0..1],
            if x == 65 || x == 97 {
                1
            } else {
                0
            },
        );
        same_result(
            &before,
            &after,
            "zero1_ne",
            a[0..1],
            if x != 0 && x != 1 {
                1
            } else {
                0
            },
        );
    }
    assert(text_of(&after, "adj").as_str().contains("icmp.ule"), text_of(&after, "adj").as_str());
    assert(!text_of(&after, "adj").as_str().contains("or.i8"), text_of(&after, "adj").as_str());
    assert(text_of(&after, "bit1").as_str().contains("or.i8"), text_of(&after, "bit1").as_str());
    assert(text_of(&after, "zero1_ne").as_str().contains("icmp.ugt"), text_of(&after, "zero1_ne").as_str());
    assert(!text_of(&after, "zero1_ne").as_str().contains("and.i8"), text_of(&after, "zero1_ne").as_str());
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

// Vector `exact_reciprocal`, vector `fast_math` (identities, reciprocal division, reassociation, vector
// `SIMD_FMA` contraction), and general non-constant `O_FSUB` FMA contraction (`a*b - c`, `c - a*b`,
// existing `fneg` unwrapping, and multi-use `fmul` preservation).
@test
fn fast_math_and_exact_reciprocal_handle_vectors_and_general_fsub_fma() {
    let src = M"(lir ptr 8
sym @v_exact_div fn global
sym @v_fmath fn global
sym @fsub_scalar fn global
sym @fsub_multi fn global
sym @fsub_vec fn global
sym @drive fn global
fn @v_exact_div
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v4f32 v0 align 2
  v3 = fconst.f32 0x40000000
  v4 = splat.v4f32 v3
  v5 = fdiv.v4f32 v2, v4
  store v5, v1 align 2
  ret
fn @v_fmath
  sig (ptr, ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr, v3: ptr):
  v4 = load.v4f32 v0 align 2
  v5 = load.v4f32 v1 align 2
  v6 = load.v4f32 v2 align 2
  v7 = fconst.f32 0x00000000
  v8 = splat.v4f32 v7
  v9 = fconst.f32 0x3f800000
  v10 = splat.v4f32 v9
  v11 = fconst.f32 0x40400000
  v12 = splat.v4f32 v11
  v13 = fadd.v4f32 v4, v8
  v14 = fmul.v4f32 v13, v10
  v15 = fdiv.v4f32 v14, v12
  v16 = fmul.v4f32 v15, v5
  v17 = fadd.v4f32 v16, v6
  store v17, v3 align 2
  ret
fn @fsub_scalar
  sig (f64, f64, f64) -> f64
b0(v0: f64, v1: f64, v2: f64):
  v3 = fmul.f64 v0, v1
  v4 = fsub.f64 v3, v2
  v5 = fmul.f64 v4, v1
  v6 = fsub.f64 v0, v5
  v7 = fneg.f64 v2
  v8 = fmul.f64 v6, v0
  v9 = fsub.f64 v8, v7
  ret v9
fn @fsub_multi
  sig (f64, f64, f64) -> f64
b0(v0: f64, v1: f64, v2: f64):
  v3 = fmul.f64 v0, v1
  v4 = fsub.f64 v3, v2
  v5 = fadd.f64 v4, v3
  ret v5
fn @fsub_vec
  sig (ptr, ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr, v3: ptr):
  v4 = load.v4f32 v0 align 2
  v5 = load.v4f32 v1 align 2
  v6 = load.v4f32 v2 align 2
  v7 = fmul.v4f32 v4, v5
  v8 = fsub.v4f32 v7, v6
  v9 = fmul.v4f32 v8, v5
  v10 = fsub.v4f32 v4, v9
  store v10, v3 align 2
  ret
fn @drive
  sig (f64, f64, f64) -> i64
  slot s0 size 16 align 4
  slot s1 size 16 align 4
  slot s2 size 16 align 4
  slot s3 size 16 align 4
b0(v0: f64, v1: f64, v2: f64):
  v3 = slotaddr s0
  v4 = slotaddr s1
  v5 = slotaddr s2
  v6 = slotaddr s3
  v7 = fptrunc.f32 v0
  v8 = fptrunc.f32 v1
  v9 = fptrunc.f32 v2
  v10 = splat.v4f32 v7
  v11 = splat.v4f32 v8
  v12 = splat.v4f32 v9
  store v10, v3 align 2
  store v11, v4 align 2
  store v12, v5 align 2
  call @v_exact_div(v3, v6) : (ptr, ptr) -> void
  v13 = load.i32 v6 align 2
  call @fsub_vec(v3, v4, v5, v6) : (ptr, ptr, ptr, ptr) -> void
  v14 = load.i32 v6 align 2
  v15 = call.f64 @fsub_scalar(v0, v1, v2) : (f64, f64, f64) -> f64
  v16 = call.f64 @fsub_multi(v0, v1, v2) : (f64, f64, f64) -> f64
  v17 = fadd.f64 v15, v16
  v18 = bitcast.i64 v17
  v19 = zext.i64 v13
  v20 = zext.i64 v14
  v21 = xor.i64 v18, v19
  v22 = xor.i64 v21, v20
  ret v22
)";
    let (_, exact_a) = optimized_fm(src, 0, false);
    let te = text_of(&exact_a, "v_exact_div");
    assert(te.contains("fmul.v4f32") && !te.contains("fdiv.v4f32"), te.as_str());
    let all = FM_ASSOC | FM_RECIP | FM_FINITE | FM_NSZ | FM_CONTRACT;
    let (before, after) = optimized_fm(src, all, true);
    let tv = text_of(&after, "v_fmath");
    assert(tv.contains("vop.fma.v4f32") && !tv.contains("fdiv.v4f32") && !tv.contains("fadd.v4f32"), tv.as_str());
    let ts = text_of(&after, "fsub_scalar");
    assert(count_of(&ts, "fma.f64") == 3 && !ts.contains("fsub.f64") && count_of(&ts, "fneg.f64") == 2, ts.as_str());
    let tm = text_of(&after, "fsub_multi");
    assert(tm.contains("fmul.f64") && tm.contains("fsub.f64"), tm.as_str());
    let tfv = text_of(&after, "fsub_vec");
    assert(count_of(&tfv, "vop.fma.v4f32") == 2 && !tfv.contains("fsub.v4f32"), tfv.as_str());
    // Exact binary fractions: FMA and separate mul/sub produce bit-identical results.
    let args: [u64; 3] = [0x4004000000000000u64, 0x3ff8000000000000u64, 0x3fe0000000000000u64];
    let mut ev = leval::Eval::new(&before);
    let want = ev.run(before.find_symbol("drive"), args[0..3]).value;
    same_result(&before, &after, "drive", args[0..3], want);
}

@test
fn consumer_aware_mask_lowering_opt() {
    let src = M"(lir ptr 8
sym @m_any fn global
fn @m_any
  sig (ptr, ptr) -> i32
b0(v0: ptr, v1: ptr):
  v2 = load.v16i8 v0 align 0
  v3 = load.v16i8 v1 align 0
  v4 = vop.eq.i16 (v2, v3)
  v5 = iconst.i16 0
  v6 = icmp.ne v4, v5
  v7 = zext.i32 v6
  ret v7

sym @m_all16 fn global
fn @m_all16
  sig (ptr, ptr) -> i32
b0(v0: ptr, v1: ptr):
  v2 = load.v16i8 v0 align 0
  v3 = load.v16i8 v1 align 0
  v4 = vop.eq.i16 (v2, v3)
  v5 = iconst.i16 65535
  v6 = icmp.eq v4, v5
  v7 = zext.i32 v6
  ret v7

sym @m_first16 fn global
fn @m_first16
  sig (ptr, ptr) -> i32
b0(v0: ptr, v1: ptr):
  v2 = load.v16i8 v0 align 0
  v3 = load.v16i8 v1 align 0
  v4 = vop.eq.i16 (v2, v3)
  v5 = iconst.i16 0
  v6 = icmp.eq v4, v5
  br v6, b1, b2
b1:
  v7 = iconst.i32 -1
  ret v7
b2:
  v8 = zext.i64 v4
  v9 = ctz.nz.i64 v8
  v10 = trunc.i32 v9
  ret v10

sym @m_last16 fn global
fn @m_last16
  sig (ptr, ptr) -> i32
b0(v0: ptr, v1: ptr):
  v2 = load.v16i8 v0 align 0
  v3 = load.v16i8 v1 align 0
  v4 = vop.eq.i16 (v2, v3)
  v5 = iconst.i16 0
  v6 = icmp.eq v4, v5
  br v6, b1, b2
b1:
  v7 = iconst.i32 -1
  ret v7
b2:
  v8 = zext.i64 v4
  v9 = clz.i64 v8
  v10 = iconst.i64 63
  v11 = sub.i64 v10, v9
  v12 = trunc.i32 v11
  ret v12

sym @m_bits16 fn global
fn @m_bits16
  sig (ptr, ptr) -> i32
b0(v0: ptr, v1: ptr):
  v2 = load.v16i8 v0 align 0
  v3 = load.v16i8 v1 align 0
  v4 = vop.eq.i16 (v2, v3)
  v5 = zext.i32 v4
  ret v5
)";
    let (_, after) = optimized(src);
    let t_any = text_of(&after, "m_any");
    assert(t_any.contains("vop.reduce_or.i8") && !t_any.contains("vop.eq.i16"), t_any.as_str());
    let t_all = text_of(&after, "m_all16");
    assert(t_all.contains("vop.reduce_and.i8") && !t_all.contains("vop.eq.i16"), t_all.as_str());
    let t_first = text_of(&after, "m_first16");
    assert(
        t_first.contains("lshr.v8i16") && t_first.contains("trunc.v8i8") && !t_first.contains("vop.eq.i16"),
        t_first.as_str(),
    );
    let t_last = text_of(&after, "m_last16");
    assert(
        t_last.contains("lshr.v8i16") && t_last.contains("trunc.v8i8") && !t_last.contains("vop.eq.i16"),
        t_last.as_str(),
    );
    // 16x i8 general bitmask stays vop.eq.i16 (not widened to 32-byte v16i16 sum).
    let t_bits = text_of(&after, "m_bits16");
    assert(t_bits.contains("vop.eq.i16") && !t_bits.contains("sext.v16i16"), t_bits.as_str());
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

// `fold_mask_bitscans` packs `vop.eq` masks feeding `while m != 0 { ctz(m); m &= m - 1; }` loops into
// single-bit-per-nibble `i64` masks (`0x1111111111111111`) when `!pk.cmp_bits`.
@test
fn mask_clear_lsb_loop_folds_to_packed_nibbles() {
    let src = M"(lir ptr 8
sym @ga data global
sym @gb data global
data @ga size 16 align 0 bytes 0102030405060708090a0b0c0d0e0f10
data @gb size 16 align 0 bytes 01000300000600000000000000000010
sym @sum_eq16 fn global
fn @sum_eq16
  sig () -> i64
b0:
  v0 = symaddr @ga
  v1 = symaddr @gb
  v2 = load.v16i8 v0 align 0
  v3 = load.v16i8 v1 align 0
  v4 = vop.eq.i16 (v2, v3)
  v5 = zext.i64 v4
  v6 = iconst.i64 0
  jmp b1(v5, v6)
b1(v7: i64, v8: i64):
  v9 = iconst.i64 0
  v10 = icmp.ne v7, v9
  br v10, b2, b3
b2:
  v11 = ctz.nz.i64 v7
  v12 = add.i64 v8, v11
  v13 = iconst.i64 1
  v14 = sub.i64 v7, v13
  v15 = and.i64 v7, v14
  jmp b1(v15, v12)
b3:
  ret v8
)";
    let mut err = String::new();
    let pb = lparse::parse(src, &mut err).unwrap();
    let mut pa = lparse::parse(src, &mut err).unwrap();
    pa.cmp_bits = false;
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
    let t = text_of(&pa, "sum_eq16");
    assert(!t.contains("vop.eq") && t.contains("1229782938247303441") && t.contains("lshr.i64"), t.as_str());
    let empty: [u64; 0] = [];
    // Matching lanes: 0, 2, 5, 15 -> sum = 22.
    same_result(&pb, &pa, "sum_eq16", empty[0..0], 22);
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

// `fold_mask_bitscans` lowers plain `ctz` (including zero input), `popcnt`, and all-ones comparisons
// (`== 0xFFFF`) alongside bitscans to `SHRN.8B #4` nibble-masks when `!pk.cmp_bits`.
@test
fn mask_nibble_ctz_popcnt_all_ones() {
    let src = M"(lir ptr 8
sym @ga data global
sym @gb data global
sym @gc data global
data @ga size 16 align 0 bytes 0102030405060708090a0b0c0d0e0f10
data @gb size 16 align 0 bytes 01000300000600000000000000000010
data @gc size 16 align 0 bytes 00000000000000000000000000000000
sym @ctz_plain_u16 fn global
fn @ctz_plain_u16
  sig (i64) -> i64
b0(v0: i64):
  v1 = symaddr @ga
  v2 = symaddr @gb
  v3 = symaddr @gc
  v4 = iconst.i64 0
  v5 = icmp.eq v0, v4
  v6 = select.ptr v5, v3, v2
  v7 = load.v16i8 v1 align 0
  v8 = load.v16i8 v6 align 0
  v9 = vop.eq.i16 (v7, v8)
  v10 = ctz.i16 v9
  v11 = zext.i64 v10
  ret v11

sym @ctz_plain_u64 fn global
fn @ctz_plain_u64
  sig (i64) -> i64
b0(v0: i64):
  v1 = symaddr @ga
  v2 = symaddr @gb
  v3 = symaddr @gc
  v4 = iconst.i64 0
  v5 = icmp.eq v0, v4
  v6 = select.ptr v5, v3, v2
  v7 = load.v16i8 v1 align 0
  v8 = load.v16i8 v6 align 0
  v9 = vop.eq.i16 (v7, v8)
  v10 = zext.i64 v9
  v11 = ctz.i64 v10
  ret v11

sym @ctz_and_all fn global
fn @ctz_and_all
  sig (i64) -> i64
b0(v0: i64):
  v1 = symaddr @ga
  v2 = symaddr @gb
  v3 = iconst.i64 0
  v4 = icmp.eq v0, v3
  v5 = select.ptr v4, v1, v2
  v6 = load.v16i8 v1 align 0
  v7 = load.v16i8 v5 align 0
  v8 = vop.eq.i16 (v6, v7)
  v9 = zext.i64 v8
  v10 = iconst.i64 65535
  v11 = icmp.eq v9, v10
  br v11, b1, b2
b1:
  v12 = iconst.i64 100
  ret v12
b2:
  v13 = ctz.i64 v9
  ret v13

sym @popcnt_after_clear fn global
fn @popcnt_after_clear
  sig (i64) -> i64
b0(v0: i64):
  v1 = symaddr @ga
  v2 = symaddr @gb
  v3 = iconst.i64 0
  v4 = icmp.eq v0, v3
  v5 = select.ptr v4, v1, v2
  v6 = load.v16i8 v1 align 0
  v7 = load.v16i8 v5 align 0
  v8 = vop.eq.i16 (v6, v7)
  v9 = zext.i64 v8
  v10 = iconst.i64 1
  v11 = sub.i64 v9, v10
  v12 = and.i64 v9, v11
  v13 = popcnt.i64 v12
  ret v13
)";
    let mut err = String::new();
    let pb = lparse::parse(src, &mut err).unwrap();
    let mut pa = lparse::parse(src, &mut err).unwrap();
    pa.cmp_bits = false;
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
    for nm in ["ctz_plain_u16", "ctz_plain_u64", "ctz_and_all", "popcnt_after_clear"] {
        let t = text_of(&pa, nm);
        assert(!t.contains("vop.eq") && t.contains("lshr.v8i16") && t.contains("trunc.v8i8"), t.as_str());
    }
    let z: [u64; 1] = [0];
    let o: [u64; 1] = [1];
    same_result(&pb, &pa, "ctz_plain_u16", z[0..1], 16);
    same_result(&pb, &pa, "ctz_plain_u16", o[0..1], 0);
    same_result(&pb, &pa, "ctz_plain_u64", z[0..1], 64);
    same_result(&pb, &pa, "ctz_plain_u64", o[0..1], 0);
    same_result(&pb, &pa, "ctz_and_all", z[0..1], 100);
    same_result(&pb, &pa, "ctz_and_all", o[0..1], 0);
    same_result(&pb, &pa, "popcnt_after_clear", z[0..1], 15);
    same_result(&pb, &pa, "popcnt_after_clear", o[0..1], 3);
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

// Full tristate `Tnum` (`known_zero` + `known_one` + carry-aware `tnum_add`) and `StridedCong`
// alignment propagation across `O_AND`/`O_OR`/`O_ICMP` folds and `ptradd` load alignment upgrades.
@test
fn tnum_known_bits_and_strided_align_fold() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @kone_and_or fn global
sym @tnum_add_align fn global
sym @kone_icmp_impossible fn global
sym @strided_slot_align fn global
fn @kone_and_or
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 15
  v2 = and.i64 v0, v1
  v3 = iconst.i64 5
  v4 = icmp.eq v2, v3
  assume v4
  v5 = or.i64 v0, v3
  v6 = and.i64 v5, v3
  v7 = add.i64 v5, v6
  ret v7
fn @tnum_add_align
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 2
  v3 = shl.i64 v0, v2
  v4 = iconst.i64 1
  v5 = or.i64 v3, v4
  v6 = shl.i64 v1, v2
  v7 = iconst.i64 3
  v8 = or.i64 v6, v7
  v9 = add.i64 v5, v8
  v10 = and.i64 v9, v7
  ret v10
fn @kone_icmp_impossible
  sig (i64) -> i8
b0(v0: i64):
  v1 = iconst.i64 8
  v2 = or.i64 v0, v1
  v3 = iconst.i64 7
  v4 = icmp.eq v2, v3
  ret v4
fn @strided_slot_align
  sig (ptr, i64) -> i32
b0(v0: ptr, v1: i64):
  v2 = ptrtoint.i64 v0
  v3 = iconst.i64 15
  v4 = and.i64 v2, v3
  v5 = iconst.i64 0
  v6 = icmp.eq v4, v5
  assume v6
  v7 = iconst.i64 2
  v8 = shl.i64 v1, v7
  v9 = ptradd v0, v8 * 4
  v10 = load.i32 v9 align 0
  ret v10
)",
    );
    verified(&a);
    // `(x & 15) == 5` proves bits 0,2 known-one: `x | 5` folds to `x`, `(x | 5) & 5` folds to `5`.
    let t_ko = text_of(&a, "kone_and_or");
    assert(!t_ko.contains("or.i64"), t_ko.as_str());
    assert(t_ko.contains("add.i64 v0, "), t_ko.as_str());
    // `(4a + 1) + (4b + 3)` has bits 0..1 known-zero via carry-aware `tnum_add`: `sum & 3` folds to `0`.
    let t_add = text_of(&a, "tnum_add_align");
    assert(t_add.contains("ret ") && !t_add.contains("and.i64"), t_add.as_str());
    // `(x | 8) == 7` is impossible because bit 3 is known-one on LHS and 0 on RHS: folds to `0`.
    let t_imp = text_of(&a, "kone_icmp_impossible");
    assert(!t_imp.contains("icmp.eq"), t_imp.as_str());
    // `ptradd(p(align 4), (i << 2) * 4)` has 16-byte alignment (`align 4`) upgraded from `align 0`.
    let t_al = text_of(&a, "strided_slot_align");
    assert(t_al.contains("load.i32") && t_al.contains("align 4"), t_al.as_str());
    // Exact runtime equivalence.
    let a1: []u64 = [0x1235];
    same_result(&b, &a, "kone_and_or", a1, 0x123A);
    let a2: []u64 = [17, 29];
    same_result(&b, &a, "tnum_add_align", a2, 0);
    let a3: []u64 = [7];
    same_result(&b, &a, "kone_icmp_impossible", a3, 0);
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

// `sub(x, zext(trunc(x)))` and `sub(x, and(x, mask))` clear the low bits in one `and` without the
// intermediate `trunc`/`zext`/`sub` dependency chain.
@test
fn sub_zext_trunc_and_mask_folds_to_and() {
    let src = M"(lir ptr 8
sym @clear_lo32 fn global
fn @clear_lo32
  sig (i64) -> i64
b0(v0: i64):
  v1 = trunc.i32 v0
  v2 = zext.i64 v1
  v3 = sub.i64 v0, v2
  ret v3

sym @clear_mask fn global
fn @clear_mask
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 255
  v2 = and.i64 v0, v1
  v3 = sub.i64 v0, v2
  ret v3
)";
    let (before, after) = optimized(src);
    let t1 = text_of(&after, "clear_lo32");
    assert(t1.contains("and.i64") && !t1.contains("sub.i64") && !t1.contains("trunc.i32"), t1.as_str());
    let t2 = text_of(&after, "clear_mask");
    assert(t2.contains("and.i64") && !t2.contains("sub.i64"), t2.as_str());
    let a1: [u64; 1] = [0x123456789abcdef0];
    let a0: [u64; 1] = [0];
    same_result(&before, &after, "clear_lo32", a1[0..1], 0x1234567800000000);
    same_result(&before, &after, "clear_lo32", a0[0..1], 0);
    same_result(&before, &after, "clear_mask", a1[0..1], 0x123456789abcde00);
}

// When `pk.ccmp` is enabled, `merge_exits` clones one cheap integer ALU op (`sub`) from `s` into `k` so
// `cand < ip && (ip - cand) <= w` fuses into one conditional-compare branch (`subs + ccmp`).
@test
fn merge_exits_clones_cheap_alu_for_ccmp() {
    let src = M"(lir ptr 8
sym @probe fn global
fn @probe
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = icmp.ult v0, v1
  br v3, b1, b3
b1:
  v4 = sub.i64 v1, v0
  v5 = icmp.ule v4, v2
  br v5, b2(v4), b3
b2(v6: i64):
  v7 = iconst.i64 1
  v8 = add.i64 v6, v7
  ret v8
b3:
  v9 = iconst.i64 0
  ret v9
)";
    let mut err = String::new();
    let before = lparse::parse(src, &mut err).unwrap();
    let mut with_ccmp = lparse::parse(src, &mut err).unwrap();
    with_ccmp.ccmp = true;
    let mut no_ccmp = lparse::parse(src, &mut err).unwrap();
    no_ccmp.ccmp = false;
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
    lrun::optimize(&mut with_ccmp, &none, lopt::Config { inline: il::SPEED, loops: bu });
    lrun::optimize(&mut no_ccmp, &none, lopt::Config { inline: il::SPEED, loops: bu });
    verified(&with_ccmp);
    verified(&no_ccmp);
    let tc = text_of(&with_ccmp, "probe");
    assert(tc.contains("and.i8"), tc.as_str());
    let tn = text_of(&no_ccmp, "probe");
    assert(!tn.contains("and.i8"), tn.as_str());
    let hit: [u64; 3] = [10, 25, 32];
    let too_far: [u64; 3] = [10, 60, 32];
    let ge: [u64; 3] = [30, 25, 32];
    same_result(&before, &with_ccmp, "probe", hit[0..3], 16);
    same_result(&before, &with_ccmp, "probe", too_far[0..3], 0);
    same_result(&before, &with_ccmp, "probe", ge[0..3], 0);
}

// `outline_cold` clears `preserve_most` (`no_pm`) on outlined regions where the caller never resumes
// (noreturn or immediate trivial return), keeps `preserve_most` on rejoining regions, and skips outlining
// a single-call returning slow path inside a tiny warm wrapper.
@test
fn outline_cold_no_pm_and_tiny_wrapper_guard() {
    let src = M"(lir ptr 8
sym @mix fn global
sym @rejoin fn global
sym @large_ret fn global
sym @tiny_wrap fn global
fn @rejoin
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.ult v0, v1
  br v2, b2(v0), b1
b1: unlikely
  v3 = iconst.i64 7
  v4 = mul.i64 v0, v3
  v5 = call.i64 @mix(v4) : (i64) -> i64
  v6 = add.i64 v5, v1
  v7 = call.i64 @mix(v6) : (i64) -> i64
  v8 = mul.i64 v7, v0
  v9 = call.i64 @mix(v8) : (i64) -> i64
  v10 = xor.i64 v9, v5
  v11 = call.i64 @mix(v10) : (i64) -> i64
  v12 = add.i64 v11, v7
  v13 = call.i64 @mix(v12) : (i64) -> i64
  jmp b2(v13)
b2(v14: i64):
  v15 = add.i64 v14, v1
  ret v15

fn @large_ret
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = add.i64 v0, v1
  v3 = xor.i64 v2, v0
  v4 = add.i64 v3, v1
  v5 = xor.i64 v4, v2
  v6 = add.i64 v5, v3
  v7 = xor.i64 v6, v4
  v8 = add.i64 v7, v5
  v9 = xor.i64 v8, v6
  v10 = add.i64 v9, v7
  v11 = xor.i64 v10, v8
  v12 = add.i64 v11, v9
  v13 = xor.i64 v12, v10
  v14 = add.i64 v13, v11
  v15 = xor.i64 v14, v12
  v16 = add.i64 v15, v13
  v17 = xor.i64 v16, v14
  v18 = add.i64 v17, v15
  v19 = xor.i64 v18, v16
  v20 = add.i64 v19, v17
  v21 = xor.i64 v20, v18
  v22 = add.i64 v21, v19
  v23 = xor.i64 v22, v20
  v24 = add.i64 v23, v21
  v25 = icmp.ult v24, v1
  br v25, b2, b1
b1: unlikely
  v26 = iconst.i64 7
  v27 = mul.i64 v0, v26
  v28 = add.i64 v27, v1
  v29 = xor.i64 v28, v0
  v30 = mul.i64 v29, v26
  v31 = add.i64 v30, v28
  v32 = xor.i64 v31, v1
  v33 = add.i64 v32, v0
  v34 = mul.i64 v33, v26
  v35 = call.i64 @mix(v34) : (i64) -> i64
  v36 = add.i64 v35, v33
  jmp b3
b2:
  ret v24
b3:
  v37 = iconst.i64 0
  ret v37

fn @tiny_wrap
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.ult v0, v1
  br v2, b2, b1
b1: unlikely
  v3 = iconst.i64 7
  v4 = mul.i64 v0, v3
  v5 = add.i64 v4, v1
  v6 = xor.i64 v5, v0
  v7 = mul.i64 v6, v3
  v8 = add.i64 v7, v5
  v9 = xor.i64 v8, v1
  v10 = add.i64 v9, v0
  v11 = mul.i64 v10, v3
  v12 = call.i64 @mix(v11) : (i64) -> i64
  v13 = add.i64 v12, v10
  jmp b2
b2:
  v14 = iconst.i64 0
  ret v14
)";
    let mut err = String::new();
    let mut pk = lparse::parse(src, &mut err).unwrap();
    lopt::outline_cold(&mut pk);
    verified(&pk);
    let rj = pk.find_symbol("rejoin.cold0");
    assert(rj != NONE && pk.syms[rj as usize].cold && !pk.syms[rj as usize].no_pm, "rejoin keeps preserve_most");
    assert(place::preserve_most(&pk, rj, 0), "rejoin.cold0 must use preserve_most");
    let lr = pk.find_symbol("large_ret.cold0");
    assert(lr != NONE && pk.syms[lr as usize].cold && pk.syms[lr as usize].no_pm, "large_ret clears preserve_most");
    assert(!place::preserve_most(&pk, lr, 0), "large_ret.cold0 must skip preserve_most");
    assert(pk.find_symbol("tiny_wrap.cold0") == NONE, "tiny single-call returning wrapper stays inline");
}

// `le_sub_offset` proves `a + d <= n - k2` from `a <= n - k1` with `n >= k1` and `d <= k1 - k2`,
// eliminating redundant inner-loop slice bounds checks.
@test
fn le_sub_offset_elides_inner_bounds_check() {
    let src = M"(lir ptr 8
sym @check_sub fn global
fn @check_sub
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 8
  v4 = icmp.uge v1, v3
  br v4, b1, b4
b1:
  v5 = sub.i64 v1, v3
  v6 = icmp.ule v0, v5
  br v6, b2, b4
b2:
  v7 = iconst.i64 3
  v8 = and.i64 v2, v7
  v9 = add.i64 v0, v8
  v10 = iconst.i64 4
  v11 = sub.i64 v1, v10
  v12 = icmp.ule v9, v11
  br v12, b3, b5
b3:
  ret v9
b4:
  v13 = iconst.i64 0
  ret v13
b5:
  v14 = iconst.i64 999
  ret v14
)";
    let (before, after) = optimized(src);
    let t = text_of(&after, "check_sub");
    assert(!t.contains("999"), t.as_str());
    let a_ok: [u64; 3] = [10, 20, 7];
    let a_out: [u64; 3] = [15, 20, 7];
    let a_small: [u64; 3] = [0, 5, 1];
    same_result(&before, &after, "check_sub", a_ok[0..3], 13);
    same_result(&before, &after, "check_sub", a_out[0..3], 0);
    same_result(&before, &after, "check_sub", a_small[0..3], 0);
}

// Under `Package.hfa_regs = true` (AAPCS64): (1) promoting a 4-`f32` HFA call result and return slot
// keeps four `f32` scalars instead of packing two `i64` words; (2) SLP seeds from the four scalar stores
// into the HFA return pointer (`froots`) for deep memory-loaded trees (`mat4 * vec4`), vectorizing the
// column arithmetic into `v4f32` while leaving the four scalar return stores intact for register return.
@test
fn hfa_f32_promote_and_slp_froots() {
    let src = M"(lir ptr 8
sym @mat4_vec4 fn global noinline
sym @wrap_hfa fn global noinline
sym @drive fn global
fn @mat4_vec4
  layout l0 size 16 align 2 [0 f32, 4 f32, 8 f32, 12 f32]
  sig (ptr, ptr) -> l0
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.f32 v1 align 2
  v4 = load.f32 v1+4 align 2
  v5 = load.f32 v1+8 align 2
  v6 = load.f32 v1+12 align 2
  v7 = load.f32 v0 align 2
  v8 = load.f32 v0+4 align 2
  v9 = load.f32 v0+8 align 2
  v10 = load.f32 v0+12 align 2
  v11 = load.f32 v0+16 align 2
  v12 = load.f32 v0+20 align 2
  v13 = load.f32 v0+24 align 2
  v14 = load.f32 v0+28 align 2
  v15 = load.f32 v0+32 align 2
  v16 = load.f32 v0+36 align 2
  v17 = load.f32 v0+40 align 2
  v18 = load.f32 v0+44 align 2
  v19 = load.f32 v0+48 align 2
  v20 = load.f32 v0+52 align 2
  v21 = load.f32 v0+56 align 2
  v22 = load.f32 v0+60 align 2
  v23 = fmul.f32 v7, v3
  v24 = fmul.f32 v8, v3
  v25 = fmul.f32 v9, v3
  v26 = fmul.f32 v10, v3
  v27 = fmul.f32 v11, v4
  v28 = fmul.f32 v12, v4
  v29 = fmul.f32 v13, v4
  v30 = fmul.f32 v14, v4
  v31 = fadd.f32 v23, v27
  v32 = fadd.f32 v24, v28
  v33 = fadd.f32 v25, v29
  v34 = fadd.f32 v26, v30
  v35 = fmul.f32 v15, v5
  v36 = fmul.f32 v16, v5
  v37 = fmul.f32 v17, v5
  v38 = fmul.f32 v18, v5
  v39 = fadd.f32 v31, v35
  v40 = fadd.f32 v32, v36
  v41 = fadd.f32 v33, v37
  v42 = fadd.f32 v34, v38
  v43 = fmul.f32 v19, v6
  v44 = fmul.f32 v20, v6
  v45 = fmul.f32 v21, v6
  v46 = fmul.f32 v22, v6
  v47 = fadd.f32 v39, v43
  v48 = fadd.f32 v40, v44
  v49 = fadd.f32 v41, v45
  v50 = fadd.f32 v42, v46
  store v47, v2 align 2
  store v48, v2+4 align 2
  store v49, v2+8 align 2
  store v50, v2+12 align 2
  ret
fn @wrap_hfa
  layout l0 size 16 align 2 [0 f32, 4 f32, 8 f32, 12 f32]
  sig (ptr, ptr) -> l0
  slot s0 size 16 align 2
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = slotaddr s0
  call @mat4_vec4(v0, v1, v3) : (ptr, ptr) -> l0
  v4 = load.f32 v3 align 2
  v5 = load.f32 v3+4 align 2
  v6 = load.f32 v3+8 align 2
  v7 = load.f32 v3+12 align 2
  v8 = fconst.f32 0x3f800000
  v9 = fadd.f32 v4, v8
  v10 = fadd.f32 v5, v8
  v11 = fadd.f32 v6, v8
  v12 = fadd.f32 v7, v8
  store v9, v2 align 2
  store v10, v2+4 align 2
  store v11, v2+8 align 2
  store v12, v2+12 align 2
  ret
fn @drive
  layout l0 size 16 align 2 [0 f32, 4 f32, 8 f32, 12 f32]
  sig (i32) -> i32
  slot s0 size 64 align 4
  slot s1 size 16 align 4
  slot s2 size 16 align 4
b0(v0: i32):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = sitofp.f32 v0
  v5 = fconst.f32 0x3f800000
  v6 = fconst.f32 0x40000000
  v7 = fconst.f32 0x0
  store v5, v1 align 2
  store v7, v1+4 align 2
  store v7, v1+8 align 2
  store v7, v1+12 align 2
  store v7, v1+16 align 2
  store v6, v1+20 align 2
  store v7, v1+24 align 2
  store v7, v1+28 align 2
  store v7, v1+32 align 2
  store v7, v1+36 align 2
  store v5, v1+40 align 2
  store v7, v1+44 align 2
  store v7, v1+48 align 2
  store v7, v1+52 align 2
  store v7, v1+56 align 2
  store v6, v1+60 align 2
  store v4, v2 align 2
  store v5, v2+4 align 2
  store v6, v2+8 align 2
  store v4, v2+12 align 2
  call @wrap_hfa(v1, v2, v3) : (ptr, ptr) -> l0
  v8 = load.f32 v3 align 2
  v9 = load.f32 v3+4 align 2
  v10 = load.f32 v3+8 align 2
  v11 = load.f32 v3+12 align 2
  v12 = fadd.f32 v8, v9
  v13 = fadd.f32 v10, v11
  v14 = fadd.f32 v12, v13
  v15 = fptosi.i32 v14
  ret v15
)";
    let mut err = String::new();
    let before = lparse::parse(src, &mut err).unwrap();
    let mut after = lparse::parse(src, &mut err).unwrap();
    after.hfa_regs = true;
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
                vector: 4,
                interleave: 4,
                fin: 0,
            },
        },
    );
    verified(&after);
    let tm = text_of(&after, "mat4_vec4");
    assert(tm.contains("load.v4f32") && tm.contains("fmul.v4f32") && tm.contains("vextract.0.f32"), tm.as_str());
    let tw = text_of(&after, "wrap_hfa");
    assert(!tw.contains("load.i64") && !tw.contains("bitcast"), tw.as_str());
    let x: []u64 = [3];
    // m*v = [3, 2, 2, 6]; wrap_hfa adds 1 to each -> [4, 3, 3, 7] -> sum = 17.
    same_result(&before, &after, "drive", x, 17);
}

@test
fn simd_float_const_fold_and_quiet_extract() {
    // Float vector construction (`vinsert`), `splat` of `fconst`, float vector `fmul`/`fadd`/`fneg`/
    // `vcmp`/`vsel`, and ordered reduction with `-0.0` fold away completely at compile time; on
    // runtime vectors, `quiet()` looks through `vextract` so `-0.0 + extract(a * b, 0)` drops `-0.0`.
    let src = M"(lir ptr 8
sym @const_dot fn global
sym @rt_dot fn global
sym @drive fn global
fn @const_dot
  sig () -> i32
b0:
  v0 = wconst.v4f32 0x0, 0x0
  v1 = fconst.f32 0x3f800000
  v2 = fconst.f32 0x40000000
  v3 = fconst.f32 0x40400000
  v4 = fconst.f32 0x40800000
  v5 = vinsert.0.v4f32 v0, v1
  v6 = vinsert.1.v4f32 v5, v2
  v7 = vinsert.2.v4f32 v6, v3
  v8 = vinsert.3.v4f32 v7, v4
  v9 = fconst.f32 0x41200000
  v10 = splat.v4f32 v9
  v11 = fmul.v4f32 v8, v10
  v12 = vcmp.ogt.v4i32 v11, v8
  v13 = fneg.v4f32 v11
  v14 = vsel.v4f32 v12, v11, v13
  v15 = fconst.f32 0x80000000
  v16 = vextract.0.f32 v14
  v17 = fadd.f32 v15, v16
  v18 = vextract.1.f32 v14
  v19 = fadd.f32 v17, v18
  v20 = vextract.2.f32 v14
  v21 = fadd.f32 v19, v20
  v22 = vextract.3.f32 v14
  v23 = fadd.f32 v21, v22
  v24 = fptosi.i32 v23
  v25 = iconst.i32 100
  v26 = sub.i32 v24, v25
  ret v26
fn @rt_dot
  sig (v4f32, v4f32) -> f32
b0(v0: v4f32, v1: v4f32):
  v2 = fmul.v4f32 v0, v1
  v3 = fconst.f32 0x80000000
  v4 = vextract.0.f32 v2
  v5 = fadd.f32 v3, v4
  v6 = vextract.1.f32 v2
  v7 = fadd.f32 v5, v6
  ret v7
fn @drive
  sig (i64) -> i64
b0(v0: i64):
  v1 = call.i32 @const_dot() : () -> i32
  v2 = sext.i64 v1
  ret v2
)";
    let (before, after) = optimized(src);
    let tc = text_of(&after, "const_dot");
    assert(
        !tc.contains("vinsert") && !tc.contains("fmul") && !tc.contains("vsel") && !tc.contains("fptosi"),
        tc.as_str(),
    );
    let tr = text_of(&after, "rt_dot");
    assert(!tr.contains("0x80000000"), tr.as_str());
    let x: []u64 = [0];
    same_result(&before, &after, "drive", x, 0);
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

@test
fn test_fold_print_bufs_full_and_mixed() {
    let src = M"(lir ptr 8
sym @s_pre data global
data @s_pre size 5 align 0 ro bytes 76616c3d00
sym @s_comma data global
data @s_comma size 2 align 0 ro bytes 2c00
sym @s_end data global
data @s_end size 2 align 0 ro bytes 2100
sym @SugarPrintBuf__push_bytes fn global
sym @SugarPrintBuf__push_byte fn global
sym @SugarPrintBuf__push_i64 fn global
sym @SugarPrintBuf__push_f64 fn global
sym @sugar_pw_finish fn global
sym @sugar_pw_finish_ln fn global
sym @sugar_write_out fn global
sym @const_only fn global
sym @mixed_rt fn global
fn @const_only
  sig () -> void
  slot s0 size 272 align 3
b0:
  v0 = slotaddr s0
  v1 = iconst.i64 0
  v2 = iconst.i8 0
  store v1, v0 align 3
  store v2, v0+264 align 0
  v3 = symaddr @s_pre
  v4 = iconst.i64 4
  call @SugarPrintBuf__push_bytes(v0, v3, v4) : (ptr, ptr, i64) -> void
  v5 = iconst.i64 42
  call @SugarPrintBuf__push_i64(v0, v5) : (ptr, i64) -> void
  v6 = symaddr @s_comma
  v7 = iconst.i64 1
  call @SugarPrintBuf__push_bytes(v0, v6, v7) : (ptr, ptr, i64) -> void
  v8 = fconst.f64 0x4024000000000000
  call @SugarPrintBuf__push_f64(v0, v8) : (ptr, f64) -> void
  call @sugar_pw_finish_ln(v0) : (ptr) -> void
  ret
fn @mixed_rt
  sig (i64) -> void
  slot s0 size 272 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 0
  v3 = iconst.i8 0
  store v2, v1 align 3
  store v3, v1+264 align 0
  v4 = symaddr @s_pre
  v5 = iconst.i64 4
  call @SugarPrintBuf__push_bytes(v1, v4, v5) : (ptr, ptr, i64) -> void
  call @SugarPrintBuf__push_i64(v1, v0) : (ptr, i64) -> void
  v6 = symaddr @s_comma
  v7 = iconst.i64 1
  call @SugarPrintBuf__push_bytes(v1, v6, v7) : (ptr, ptr, i64) -> void
  call @SugarPrintBuf__push_i64(v1, v0) : (ptr, i64) -> void
  v8 = symaddr @s_end
  call @SugarPrintBuf__push_bytes(v1, v8, v7) : (ptr, ptr, i64) -> void
  call @sugar_pw_finish_ln(v1) : (ptr) -> void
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

    // 1. `const_only` collapses to a single `sugar_write_out("val=42,10\n", 10)` with zero stack slots.
    let bc = &after.bodies[after.syms[after.find_symbol("const_only") as usize].def as usize];
    assert_eq(bc.slots.len(), 0);
    let mut write_calls: u32 = 0;
    let mut wrote_len: u64 = 0;
    for i in 0..bc.insts.len() {
        let t = bc.insts[i];
        if t.op == O_CALL {
            let nm = after.spell(after.syms[bc.syms[t.a as usize] as usize].name);
            assert_eq(nm, "sugar_write_out");
            write_calls += 1;
            let lv = bc.insts[bc.pool[(t.c + 1) as usize] as usize];
            wrote_len = lv.b as u64 << 32 | lv.a as u64;
        }
    }
    assert_eq(write_calls, 1u32);
    assert_eq(wrote_len, 10u64);

    // 2. `mixed_rt` lowers mid-line 1-byte `push_bytes(",")` to `push_byte(',')` and merges
    // trailing `"]"` + `sugar_pw_finish_ln` into `"]\n"` + `sugar_pw_finish`.
    let bm = &after.bodies[after.syms[after.find_symbol("mixed_rt") as usize].def as usize];
    let mut has_push_byte = false;
    let mut has_finish = false;
    let mut has_finish_ln = false;
    for i in 0..bm.insts.len() {
        let t = bm.insts[i];
        if t.op == O_CALL {
            let nm = after.spell(after.syms[bm.syms[t.a as usize] as usize].name);
            if nm == "SugarPrintBuf__push_byte" {
                has_push_byte = true;
            } else if nm == "sugar_pw_finish" {
                has_finish = true;
            } else if nm == "sugar_pw_finish_ln" {
                has_finish_ln = true;
            }
        }
    }
    assert(has_push_byte, "1-byte push_bytes should lower to push_byte");
    assert(has_finish && !has_finish_ln, "trailing literal + finish_ln should merge into finish");
}

@test
fn codegen_bloat_fixes_unit() {
    // 1. Constant-interval icmp folding: (x != 0) & (x >=u 7), (x == 0) | (x <u 7),
    // contradictions, tautologies, and equality collapse.
    let icmp_src = M"(lir ptr 8
sym @sub_and fn global
sym @sub_or fn global
sym @contra fn global
sym @eq_collapse fn global
sym @taut fn global
fn @sub_and
  sig (i32) -> i8
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 7
  v3 = icmp.ne v0, v1
  v4 = icmp.uge v0, v2
  v5 = and.i8 v3, v4
  ret v5
fn @sub_or
  sig (i32) -> i8
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = iconst.i32 7
  v3 = icmp.eq v0, v1
  v4 = icmp.ult v0, v2
  v5 = or.i8 v3, v4
  ret v5
fn @contra
  sig (i32) -> i8
b0(v0: i32):
  v1 = iconst.i32 5
  v2 = icmp.ult v0, v1
  v3 = icmp.uge v0, v1
  v4 = and.i8 v2, v3
  ret v4
fn @eq_collapse
  sig (i32) -> i8
b0(v0: i32):
  v1 = iconst.i32 5
  v2 = icmp.sge v0, v1
  v3 = icmp.sle v0, v1
  v4 = and.i8 v2, v3
  ret v4
fn @taut
  sig (i32) -> i8
b0(v0: i32):
  v1 = iconst.i32 0
  v2 = icmp.slt v0, v1
  v3 = icmp.sge v0, v1
  v4 = or.i8 v2, v3
  ret v4
)";
    let (_, ia) = optimized(icmp_src);
    let check_single = |pk: &Package, nm: str, want_op: u8, want_aux: u16| {
        let b = &pk.bodies[pk.syms[pk.find_symbol(nm) as usize].def as usize];
        let mut saw = false;
        for i in 0..b.insts.len() {
            let t = b.insts[i];
            assert(t.op != O_AND && t.op != O_OR, "compound logic op should fold away");
            if t.op == want_op && t.aux == want_aux {
                saw = true;
            }
        }
        assert(saw, "expected folded icmp/const");
    };
    check_single(&ia, "sub_and", O_ICMP, C_UGE);
    check_single(&ia, "sub_or", O_ICMP, C_ULT);
    check_single(&ia, "eq_collapse", O_ICMP, C_EQ);
    let bc = &ia.bodies[ia.syms[ia.find_symbol("contra") as usize].def as usize];
    let rc = bc.insts[(bc.blocks[0].start + bc.blocks[0].len - 1) as usize];
    assert_eq(rc.op, O_RET);
    assert_eq(bc.insts[rc.a as usize].op, O_ICONST);
    assert_eq(bc.insts[rc.a as usize].a, 0u32);
    let bt = &ia.bodies[ia.syms[ia.find_symbol("taut") as usize].def as usize];
    let rt = bt.insts[(bt.blocks[0].start + bt.blocks[0].len - 1) as usize];
    assert_eq(rt.op, O_RET);
    assert_eq(bt.insts[rt.a as usize].op, O_ICONST);
    assert_eq(bt.insts[rt.a as usize].a, 1u32);

    // 2. O_SYS metadata: dead pre-cpuid memset elimination + dominating deterministic cpuid(0, 0) CSE.
    let cpuid_src = M"(lir ptr 8
sym @two_cpuid0 fn global
fn @two_cpuid0
  sig () -> i32
  slot s0 size 16 align 2
  slot s1 size 16 align 2
b0:
  v0 = slotaddr s0
  v1 = iconst.i8 0
  v2 = iconst.i64 16
  v3 = iconst.i32 0
  memset v0, v1, v2
  sys.cpuid v0, v3, v3
  v4 = load.i32 v0 align 2
  v5 = slotaddr s1
  memset v5, v1, v2
  sys.cpuid v5, v3, v3
  v6 = load.i32 v5 align 2
  v7 = add.i32 v4, v6
  ret v7
)";
    let (_, ca) = optimized(cpuid_src);
    let bcp = &ca.bodies[ca.syms[ca.find_symbol("two_cpuid0") as usize].def as usize];
    let mut n_memset: u32 = 0;
    let mut n_cpuid: u32 = 0;
    for i in 0..bcp.insts.len() {
        let t = bcp.insts[i];
        if t.op == O_MEMSET {
            n_memset += 1;
        } else if t.op == O_SYS && t.aux == SYS_CPUID {
            n_cpuid += 1;
        }
    }
    assert_eq(n_memset, 0u32);
    assert_eq(n_cpuid, 1u32);

    // 3. prune_own_internal detaches unreachable own+internal functions in closed units
    // while keeping own+internal callees referenced from non-own (instantiated) callers,
    // and clears detached definitions so internalize_and_prune drops dead non-own callees
    // identically across cold and .tu_cache-replayed builds.
    let prune_src = M"(lir ptr 8
sym @pub_root fn global
sym @priv_dead fn global
sym @priv_used fn global
sym @inst_caller fn global
sym @inst_only_from_dead fn global
fn @pub_root
  sig () -> i32
b0:
  v0 = iconst.i32 7
  ret v0
fn @priv_dead
  sig () -> i32
b0:
  v0 = call.i32 @inst_only_from_dead() : () -> i32
  ret v0
fn @priv_used
  sig () -> i32
b0:
  v0 = iconst.i32 11
  ret v0
fn @inst_caller
  sig () -> i32
b0:
  v0 = call.i32 @priv_used() : () -> i32
  ret v0
fn @inst_only_from_dead
  sig () -> i32
b0:
  v0 = iconst.i32 9
  ret v0
)";
    let mut perr = String::new();
    let mut pk = lparse::parse(prune_src, &mut perr).unwrap();
    pk.unit_open.push(false);
    let sr = pk.find_symbol("pub_root") as usize;
    let sd = pk.find_symbol("priv_dead") as usize;
    let su = pk.find_symbol("priv_used") as usize;
    let si = pk.find_symbol("inst_caller") as usize;
    let sid = pk.find_symbol("inst_only_from_dead") as usize;
    let sd_def = pk.syms[sd].def as usize;
    let sid_def = pk.syms[sid].def as usize;
    pk.syms.index_mut(sr).unit = 0;
    pk.syms.index_mut(sr).own = true;
    pk.syms.index_mut(sd).unit = 0;
    pk.syms.index_mut(sd).own = true;
    pk.syms.index_mut(sd).internal = true;
    pk.syms.index_mut(su).unit = 0;
    pk.syms.index_mut(su).own = true;
    pk.syms.index_mut(su).internal = true;
    pk.syms.index_mut(si).unit = NONE;
    pk.syms.index_mut(si).own = false;
    pk.syms.index_mut(sid).unit = 0;
    pk.syms.index_mut(sid).own = false;
    pk.syms.index_mut(sid).pkg_internal = true;
    let empty_finals = Vector::<Option<Box<Body>>>::new();
    lopt::prune_own_internal(&mut pk, &empty_finals, false);
    assert_eq(pk.syms[sr].unit, 0u32);
    assert_eq(pk.syms[su].unit, 0u32);
    assert_eq(pk.syms[sd].unit, NONE);
    assert_eq(pk.syms[sd].def, NONE);
    assert_eq(pk.syms[sd].linkage, SL_LOCAL);
    assert_eq(pk.bodies[sd_def].insts.len(), 0usize);
    let empty_held_ref = Vector::<bool>::new();
    lopt::internalize_and_prune(&mut pk, &empty_held_ref, false);
    assert_eq(pk.syms[sid].unit, NONE);
    assert_eq(pk.syms[sid].def, NONE);
    assert_eq(pk.syms[sid].linkage, SL_LOCAL);
    assert_eq(pk.bodies[sid_def].insts.len(), 0usize);

    // Also keep own+internal callees referenced only from a root's pre-final inlinable body (`finals`).
    let mut pk_fin = lparse::parse(prune_src, &mut perr).unwrap();
    pk_fin.unit_open.push(false);
    let fr = pk_fin.find_symbol("pub_root") as usize;
    let fd = pk_fin.find_symbol("priv_dead") as usize;
    let fu = pk_fin.find_symbol("priv_used") as usize;
    let fi = pk_fin.find_symbol("inst_caller") as usize;
    pk_fin.syms.index_mut(fr).unit = 0;
    pk_fin.syms.index_mut(fr).own = true;
    pk_fin.syms.index_mut(fd).unit = 0;
    pk_fin.syms.index_mut(fd).own = true;
    pk_fin.syms.index_mut(fd).internal = true;
    pk_fin.syms.index_mut(fu).unit = 0;
    pk_fin.syms.index_mut(fu).own = true;
    pk_fin.syms.index_mut(fu).internal = true;
    pk_fin.syms.index_mut(fi).unit = NONE;
    pk_fin.syms.index_mut(fi).own = false;
    let mut finals = Vector::<Option<Box<Body>>>::new();
    finals.resize_default(pk_fin.bodies.len());
    // Put a body calling `priv_dead` into `finals[pub_root.def]` (simulating an exported inlinable form).
    let mut fin_body = pk_fin.bodies[pk_fin.syms[fi].def as usize].compact();
    fin_body.syms[0] = fd as u32;
    finals.set(pk_fin.syms[fr].def as usize, Some(Box::new(fin_body)));
    lopt::prune_own_internal(&mut pk_fin, &finals, false);
    assert_eq(pk_fin.syms[fd].unit, 0u32);

    // 4. Bounded loop unswitching: 3 invariant branches must not clone a loop into 8 copies.
    let unswitch_src = M"(lir ptr 8
sym @three_guards fn global
fn @three_guards
  sig (ptr, i64, i8, i8, i8) -> i64
b0(v0: ptr, v1: i64, v2: i8, v3: i8, v4: i8):
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  v7 = iconst.i64 8
  v8 = icmp.slt v5, v1
  br v8, b1(v5, v5), b8(v5)
b1(v9: i64, v10: i64):
  v11 = mul.i64 v9, v7
  v12 = ptradd v0, v11 * 1
  v13 = load.i64 v12 align 3
  br v2, b2, b3(v10)
b2:
  v14 = add.i64 v10, v13
  store v14, v12 align 3
  jmp b3(v14)
b3(v15: i64):
  br v3, b4, b5(v15)
b4:
  v16 = xor.i64 v15, v13
  store v16, v12 align 3
  jmp b5(v16)
b5(v17: i64):
  br v4, b6, b7(v17)
b6:
  v18 = sub.i64 v17, v13
  store v18, v12 align 3
  jmp b7(v18)
b7(v19: i64):
  v20 = add.i64 v9, v6
  v21 = icmp.slt v20, v1
  br v21, b1(v20, v19), b8(v19)
b8(v22: i64):
  ret v22
)";
    let (_, ua) = optimized_loops(
        unswitch_src,
        0,
        false,
        lu::Budgets {
            peel: 0,
            partial: 0,
            version: 0,
            version_checks: u32::MAX,
            unswitch: 80,
            rotate: 0,
            vector: 0,
            interleave: 0,
            fin: 0,
        },
    );
    let bu = &ua.bodies[ua.syms[ua.find_symbol("three_guards") as usize].def as usize];
    let mut n_loads: u32 = 0;
    for i in 0..bu.insts.len() {
        if bu.insts[i].op == O_LOAD {
            n_loads += 1;
        }
    }
    assert(n_loads <= 4, "bounded unswitching should cap loop clones at <= 4 copies");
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

@test
fn eval_const_loops_and_string_builders() {
    let no_args: []u64 = [];

    // 1. Bounded constant-loop evaluator: nested insertion sort over a mutable stack slot folds
    // completely, while a trapping loop and a runtime-bounded loop are preserved intact.
    let loop_src = M"(lir ptr 8
sym @sort_slot fn global
sym @trap_loop fn global
sym @rt_loop fn global
sym @edge_ext_const fn global
sym @cond_dirty_pre fn global
fn @sort_slot
  sig () -> i64
  slot s0 size 32 align 3
b0:
  v0 = slotaddr s0
  v1 = iconst.i64 30
  v2 = iconst.i64 10
  v3 = iconst.i64 40
  v4 = iconst.i64 20
  v5 = iconst.i64 1
  v6 = iconst.i64 4
  v7 = iconst.i64 0
  store v1, v0 align 3
  store v2, v0+8 align 3
  store v3, v0+16 align 3
  store v4, v0+24 align 3
  jmp b1(v5)
b1(v8: i64):
  v9 = ptradd v0, v8 * 8 inbounds nonnull
  v10 = load.i64 v9 align 3
  jmp b2(v8)
b2(v11: i64):
  v12 = sub.i64 v11, v5
  v13 = ptradd v0, v11 * 8
  v14 = load.i64 v13-8 align 3
  v15 = icmp.sgt v14, v10
  br v15, b3, b5
b3:
  store v14, v13 align 3
  v16 = icmp.ne v12, v7
  br v16, b2(v12), b4(v12)
b4(v17: i64):
  v18 = ptradd v0, v17 * 8 inbounds nonnull
  store v10, v18 align 3
  v19 = add.i64 v8, v5
  v20 = icmp.ult v19, v6
  br v20, b1(v19), b6
b5:
  jmp b4(v11)
b6:
  v21 = load.i64 v0 align 3
  v22 = load.i64 v0+8 align 3
  v23 = load.i64 v0+16 align 3
  v24 = load.i64 v0+24 align 3
  v25 = iconst.i64 1000
  v26 = iconst.i64 100
  v27 = iconst.i64 10
  v28 = mul.i64 v21, v25
  v29 = mul.i64 v22, v26
  v30 = mul.i64 v23, v27
  v31 = add.i64 v28, v29
  v32 = add.i64 v31, v30
  v33 = add.i64 v32, v24
  ret v33
fn @trap_loop
  sig () -> i64
b0:
  v0 = iconst.i64 2
  v1 = iconst.i64 1
  v2 = iconst.i64 0
  v3 = iconst.i64 100
  jmp b1(v0, v2)
b1(v4: i64, v5: i64):
  v6 = sdiv.i64 v3, v4
  v7 = add.i64 v5, v6
  v8 = sub.i64 v4, v1
  v9 = icmp.sge v8, v2
  br v9, b1(v8, v7), b2(v7)
b2(v10: i64):
  ret v10
fn @rt_loop
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  jmp b1(v1, v1)
b1(v3: i64, v4: i64):
  v5 = icmp.ult v3, v0
  br v5, b2, b3(v4)
b2:
  v6 = add.i64 v4, v3
  v7 = add.i64 v3, v2
  jmp b1(v7, v6)
b3(v8: i64):
  ret v8
fn @edge_ext_const
  sig () -> i64
  slot s0 size 2 align 0
b0:
  v0 = slotaddr s0
  v1 = iconst.i8 1
  v2 = iconst.i64 0
  v3 = iconst.i64 2
  v4 = iconst.i64 3
  v5 = iconst.i64 1
  store v1, v0 align 0
  store v1, v0+1 align 0
  jmp b1(v2)
b1(v6: i64):
  v7 = icmp.ult v6, v3
  br v7, b3(v2, v1), b2
b2:
  v8 = load.i16 v0 align 0
  v9 = zext.i64 v8
  ret v9
b3(v10: i64, v11: i8):
  v12 = icmp.ult v10, v4
  br v12, b5, b4
b4:
  v13 = ptradd v0, v10 * 1
  v14 = ptradd v0, v6 * 1
  store v11, v14 align 0
  v15 = add.i64 v6, v5
  jmp b1(v15)
b5:
  v16 = add.i64 v10, v5
  jmp b3(v16, v11)
fn @cond_dirty_pre
  sig (i64) -> i64
  slot s0 size 8 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 7
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 4
  store v2, v1 align 3
  v6 = icmp.ne v0, v3
  br v6, b1(v3), b2
b1(v7: i64):
  v8 = load.i64 v1 align 3
  v9 = add.i64 v8, v4
  store v9, v1 align 3
  v10 = add.i64 v7, v4
  v11 = icmp.ult v10, v5
  br v11, b1(v10), b2
b2:
  v12 = load.i64 v1 align 3
  ret v12
)";
    let (lb, la) = optimized(loop_src);
    let st = text_of(&la, "sort_slot");
    assert_eq(count_of(&st, "br "), 0u32);
    assert_eq(count_of(&st, "slot s"), 0u32);
    same_result(&lb, &la, "sort_slot", no_args, 12340);
    let tt = text_of(&la, "trap_loop");
    assert(tt.contains("div.i64") && tt.contains("br "), tt.as_str());
    let rt_args: [u64; 1] = [5];
    same_result(&lb, &la, "rt_loop", rt_args, 10);
    let eet = text_of(&la, "edge_ext_const");
    assert_eq(count_of(&eet, "br "), 0u32);
    same_result(&lb, &la, "edge_ext_const", no_args, 257);
    let zero_arg: [u64; 1] = [0];
    let one_arg: [u64; 1] = [1];
    same_result(&lb, &la, "cond_dirty_pre", zero_arg, 7);
    same_result(&lb, &la, "cond_dirty_pre", one_arg, 11);

    // 2. Compile-time String builder folding (Mode A rodata + sugar_write_out_ln -> sugar_write_out,
    // Mode B SSO prefix before runtime push, and clear()-before-len() safety).
    let str_src = M"(lir ptr 8
sym @sugar_fmt_byte_in fn global
sym @String__push_i64 fn global
sym @sugar_write_out fn global
sym @sugar_write_out_ln fn global
sym @sc_lk_free_sized fn global
sym @use_str fn global
sym @nums data local
data @nums size 32 align 3 ro bytes 0a0000000000000014000000000000001e000000000000002800000000000000
sym @str_loop_ro fn global
sym @str_mode_b fn global
sym @str_clear_safe fn global
fn @str_loop_ro
  sig () -> i32
  slot s0 size 24 align 3
b0:
  v0 = slotaddr s0
  v1 = iconst.i64 3828591
  v2 = iconst.i64 0
  v3 = iconst.i64 216172782113783808
  store v1, v0 align 3
  store v2, v0+8 align 3
  store v3, v0+16 align 3
  v4 = iconst.i8 32
  v5 = iconst.i64 1
  v6 = iconst.i64 4
  v7 = symaddr @nums
  jmp b1(v2)
b1(v8: i64):
  call @sugar_fmt_byte_in(v0, v4) : (ptr, i8) -> void
  v9 = ptradd v7, v8 * 8 inbounds nonnull
  v10 = load.i64 v9 align 3
  call @String__push_i64(v0, v10) : (ptr, i64) -> void
  v11 = add.i64 v8, v5
  v12 = icmp.ult v11, v6
  br v12, b1(v11), b2
b2:
  v13 = iconst.i8 -128
  v14 = iconst.i64 -9223372036854775808
  v15 = load.i8 v0+23 align 0
  v16 = load.ptr v0 align 3
  v17 = icmp.uge v15, v13
  v18 = select.ptr v17, v16, v0
  v19 = load.i64 v0+8 align 3
  v20 = zext.i64 v15
  v21 = select.i64 v17, v19, v20
  call @sugar_write_out_ln(v18, v21) : (ptr, i64) -> void
  v22 = load.i8 v0+23 align 0
  v23 = icmp.uge v22, v13
  br v23, b3, b4
b3: unlikely
  v24 = load.i64 v0+16 align 3
  v25 = xor.i64 v24, v14
  v26 = load.ptr v0 align 3
  call @sc_lk_free_sized(v26, v25) : (ptr, i64) -> void
  jmp b4
b4:
  v27 = iconst.i32 0
  ret v27
fn @str_mode_b
  sig (i64) -> i32
  slot s0 size 24 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 15734
  v3 = iconst.i64 0
  v4 = iconst.i64 144115188075855872
  store v2, v1 align 3
  store v3, v1+8 align 3
  store v4, v1+16 align 3
  v5 = iconst.i8 44
  v6 = iconst.i64 1
  v7 = iconst.i64 2
  jmp b1(v3)
b1(v8: i64):
  call @String__push_i64(v1, v8) : (ptr, i64) -> void
  call @sugar_fmt_byte_in(v1, v5) : (ptr, i8) -> void
  v9 = add.i64 v8, v6
  v10 = icmp.ult v9, v7
  br v10, b1(v9), b2
b2:
  call @String__push_i64(v1, v0) : (ptr, i64) -> void
  call @use_str(v1) : (ptr) -> void
  v11 = iconst.i32 0
  ret v11
fn @str_clear_safe
  sig () -> i64
  slot s0 size 24 align 3
b0:
  v0 = slotaddr s0
  v1 = iconst.i64 6513249
  v2 = iconst.i64 0
  v3 = iconst.i64 216172782113783808
  v4 = iconst.i8 0
  v5 = iconst.i8 -128
  store v1, v0 align 3
  store v2, v0+8 align 3
  store v3, v0+16 align 3
  store v4, v0+23 align 0
  v6 = load.i8 v0+23 align 0
  v7 = icmp.uge v6, v5
  v8 = load.i64 v0+8 align 3
  v9 = zext.i64 v6
  v10 = select.i64 v7, v8, v9
  ret v10
)";
    let (sb, sa) = optimized(str_src);
    let rot = text_of(&sa, "str_loop_ro");
    assert_eq(count_of(&rot, "br "), 0u32);
    assert_eq(count_of(&rot, "select"), 0u32);
    assert_eq(count_of(&rot, "slot s"), 0u32);
    assert_eq(count_of(&rot, "String__push_i64"), 0u32);
    assert_eq(count_of(&rot, "sugar_fmt_byte_in"), 0u32);
    assert_eq(count_of(&rot, "sc_lk_free_sized"), 0u32);
    assert(rot.contains("@sugar_write_out("), rot.as_str());
    assert(!rot.contains("@sugar_write_out_ln("), rot.as_str());
    assert(rot.contains("iconst.i64 16"), rot.as_str());

    let mbt = text_of(&sa, "str_mode_b");
    assert_eq(count_of(&mbt, "br "), 0u32);
    assert_eq(count_of(&mbt, "sugar_fmt_byte_in"), 0u32);
    assert_eq(count_of(&mbt, "String__push_i64"), 1u32);

    same_result(&sb, &sa, "str_clear_safe", no_args, 0);
}

// Signed relational facts (`srel`) and exact 2's-complement unit-offset implications (`x < y ==>
// x + 1 <= y`, `y < x ==> y <= x - 1`) fold redundant comparisons across all signed/unsigned widths
// without requiring non-negativity, while preserving boundary behavior when `x == y` or at `SMAX`.
@test
fn srel_signed_and_unit_offset_deduction() {
    let src = M"(lir ptr 8
sym @mark fn global noinline
sym @s_inc_le fn global
sym @s_dec_ge fn global
sym @s_le_ne_lt fn global
sym @s_le_no_fold fn global
sym @u_dec_ge fn global
fn @mark
  sig () -> void
b0:
  ret
fn @s_inc_le
  sig (i8, i8) -> i32
b0(v0: i8, v1: i8):
  v2 = icmp.slt v0, v1
  br v2, b1, b2
b1:
  call @mark() : () -> void
  v3 = iconst.i8 1
  v4 = add.i8 v0, v3
  v5 = icmp.sle v4, v1
  v6 = zext.i32 v5
  ret v6
b2:
  v7 = iconst.i32 0
  ret v7
fn @s_dec_ge
  sig (i64, i64) -> i32
b0(v0: i64, v1: i64):
  v2 = icmp.slt v1, v0
  br v2, b1, b2
b1:
  call @mark() : () -> void
  v3 = iconst.i64 1
  v4 = sub.i64 v0, v3
  v5 = icmp.sge v4, v1
  v6 = zext.i32 v5
  ret v6
b2:
  v7 = iconst.i32 0
  ret v7
fn @s_le_ne_lt
  sig (i64, i64) -> i32
b0(v0: i64, v1: i64):
  v2 = icmp.sle v0, v1
  br v2, b1, b3
b1:
  call @mark() : () -> void
  v3 = icmp.ne v0, v1
  br v3, b2, b3
b2:
  call @mark() : () -> void
  v4 = icmp.slt v0, v1
  v5 = zext.i32 v4
  ret v5
b3:
  v6 = iconst.i32 0
  ret v6
fn @s_le_no_fold
  sig (i8, i8) -> i32
b0(v0: i8, v1: i8):
  v2 = icmp.sle v0, v1
  br v2, b1, b2
b1:
  call @mark() : () -> void
  v3 = iconst.i8 1
  v4 = add.i8 v0, v3
  v5 = icmp.sle v4, v1
  v6 = zext.i32 v5
  ret v6
b2:
  v7 = iconst.i32 2
  ret v7
fn @u_dec_ge
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = icmp.ult v1, v0
  br v2, b1, b2
b1:
  call @mark() : () -> void
  v3 = iconst.i32 1
  v4 = sub.i32 v0, v3
  v5 = icmp.uge v4, v1
  v6 = zext.i32 v5
  ret v6
b2:
  v7 = iconst.i32 0
  ret v7
)";
    let (sb, sa) = optimized(src);

    let t1 = text_of(&sa, "s_inc_le");
    assert(!t1.contains("icmp.sle"), t1.as_str());
    same_result(&sb, &sa, "s_inc_le", [0x80u64, 0x9Cu64], 1); // -128 < -100
    same_result(&sb, &sa, "s_inc_le", [0xFEu64, 0xFFu64], 1); // -2 < -1
    same_result(&sb, &sa, "s_inc_le", [0x7Fu64, 0x7Fu64], 0); // 127 < 127 false

    let t2 = text_of(&sa, "s_dec_ge");
    assert(!t2.contains("icmp.sge"), t2.as_str());
    same_result(&sb, &sa, "s_dec_ge", [(-5i64) as u64, (-10i64) as u64], 1);
    same_result(&sb, &sa, "s_dec_ge", [(-10i64) as u64, (-10i64) as u64], 0);

    let t3 = text_of(&sa, "s_le_ne_lt");
    assert(!t3.contains("icmp.slt"), t3.as_str());
    same_result(&sb, &sa, "s_le_ne_lt", [(-100i64) as u64, (-1i64) as u64], 1);
    same_result(&sb, &sa, "s_le_ne_lt", [(-100i64) as u64, (-100i64) as u64], 0);

    // Soundness: `x <=s y` must NOT fold `(x + 1) <=s y` (fails at x == y == 5 and wraps at 127).
    same_result(&sb, &sa, "s_le_no_fold", [5u64, 5u64], 0);
    same_result(&sb, &sa, "s_le_no_fold", [0x7Fu64, 0x7Fu64], 1); // 127 + 1 wraps to -128 <= 127
    same_result(&sb, &sa, "s_le_no_fold", [4u64, 5u64], 1);

    let t5 = text_of(&sa, "u_dec_ge");
    assert(!t5.contains("icmp.uge"), t5.as_str());
    same_result(&sb, &sa, "u_dec_ge", [10u64, 5u64], 1);
    same_result(&sb, &sa, "u_dec_ge", [0u64, 0u64], 0);
}

// Basic-block-local adjacent constant print coalescing: merges consecutive same-stream constant
// `sugar_write_out`/`sugar_write_err`/`puts` calls across pure speculable ops while respecting
// stream boundaries, calls, trapping ops, loads, basic-block edges, size cap, and shared large data.
@test
fn test_coalesce_const_prints() {
    let src = M"(lir ptr 8
sym @s_a data local
data @s_a size 5 align 0 ro bytes 61310a0000
sym @s_b data local
data @s_b size 5 align 0 ro bytes 62320a0000
sym @s_c data local
data @s_c size 5 align 0 ro bytes 63330a0000
sym @s_e1 data local
data @s_e1 size 4 align 0 ro bytes 65310a00
sym @s_e2 data local
data @s_e2 size 4 align 0 ro bytes 65320a00
sym @s_p1 data local
data @s_p1 size 3 align 0 ro bytes 686900
sym @s_p2 data local
data @s_p2 size 4 align 0 ro bytes 62796500
sym @s_big1 data local
data @s_big1 size 2048 align 0 ro bytes 41
sym @s_big2 data local
data @s_big2 size 2048 align 0 ro bytes 42
sym @s_shared data local
data @s_shared size 300 align 0 ro bytes 53
sym @sugar_write_out fn global
sym @sugar_write_err fn global
sym @SugarPrintBuf__push_bytes fn global
sym @sugar_pw_finish_ln fn global
sym @puts fn global ext
sym @may_panic fn global
sym @use_ptr fn global
sym @merge_out_pure fn global
sym @stream_split fn global
sym @call_barrier fn global
sym @trap_and_load_barriers fn global
sym @puts_merge fn global
sym @puts_used_ret fn global
sym @puts_plus_out fn global
sym @size_cap fn global
sym @shared_large_no_dup fn global
sym @buf_then_coalesce fn global
sym @cross_block_no_merge fn global
fn @merge_out_pure
  sig (i64) -> i64
b0(v0: i64):
  v1 = symaddr @s_a
  v2 = iconst.i64 3
  call @sugar_write_out(v1, v2) : (ptr, i64) -> void
  v3 = iconst.i64 7
  v4 = add.i64 v0, v3
  v5 = symaddr @s_b
  call @sugar_write_out(v5, v2) : (ptr, i64) -> void
  v6 = symaddr @s_c
  call @sugar_write_out(v6, v2) : (ptr, i64) -> void
  ret v4
fn @stream_split
  sig () -> void
b0:
  v0 = symaddr @s_a
  v1 = symaddr @s_b
  v2 = symaddr @s_e1
  v3 = symaddr @s_e2
  v4 = symaddr @s_c
  v5 = iconst.i64 3
  call @sugar_write_out(v0, v5) : (ptr, i64) -> void
  call @sugar_write_out(v1, v5) : (ptr, i64) -> void
  call @sugar_write_err(v2, v5) : (ptr, i64) -> void
  call @sugar_write_err(v3, v5) : (ptr, i64) -> void
  call @sugar_write_out(v4, v5) : (ptr, i64) -> void
  ret
fn @call_barrier
  sig () -> void
b0:
  v0 = symaddr @s_a
  v1 = symaddr @s_b
  v2 = iconst.i64 3
  call @sugar_write_out(v0, v2) : (ptr, i64) -> void
  call @may_panic() : () -> void
  call @sugar_write_out(v1, v2) : (ptr, i64) -> void
  ret
fn @trap_and_load_barriers
  sig (i64, ptr) -> i64
b0(v0: i64, v1: ptr):
  v2 = symaddr @s_a
  v3 = symaddr @s_b
  v4 = symaddr @s_c
  v5 = iconst.i64 3
  call @sugar_write_out(v2, v5) : (ptr, i64) -> void
  v6 = sdiv.i64 v5, v0
  call @sugar_write_out(v3, v5) : (ptr, i64) -> void
  v7 = load.i64 v1 align 3
  call @sugar_write_out(v4, v5) : (ptr, i64) -> void
  v8 = add.i64 v6, v7
  ret v8
fn @puts_merge
  sig () -> void
b0:
  v0 = symaddr @s_p1
  v1 = symaddr @s_p2
  v2 = call.i32 @puts(v0) : (ptr) -> i32
  v3 = call.i32 @puts(v1) : (ptr) -> i32
  ret
fn @puts_used_ret
  sig () -> i32
b0:
  v0 = symaddr @s_p1
  v1 = symaddr @s_p2
  v2 = call.i32 @puts(v0) : (ptr) -> i32
  v3 = call.i32 @puts(v1) : (ptr) -> i32
  v4 = add.i32 v2, v3
  ret v4
fn @puts_plus_out
  sig () -> void
b0:
  v0 = symaddr @s_p1
  v1 = symaddr @s_b
  v2 = iconst.i64 3
  v3 = call.i32 @puts(v0) : (ptr) -> i32
  call @sugar_write_out(v1, v2) : (ptr, i64) -> void
  ret
fn @size_cap
  sig () -> void
b0:
  v0 = symaddr @s_big1
  v1 = symaddr @s_big2
  v2 = symaddr @s_a
  v3 = iconst.i64 2048
  v4 = iconst.i64 3
  call @sugar_write_out(v0, v3) : (ptr, i64) -> void
  call @sugar_write_out(v1, v3) : (ptr, i64) -> void
  call @sugar_write_out(v2, v4) : (ptr, i64) -> void
  ret
fn @shared_large_no_dup
  sig () -> void
b0:
  v0 = symaddr @s_a
  v1 = iconst.i64 3
  v2 = symaddr @s_shared
  v3 = iconst.i64 300
  call @sugar_write_out(v0, v1) : (ptr, i64) -> void
  call @sugar_write_out(v2, v3) : (ptr, i64) -> void
  call @use_ptr(v2) : (ptr) -> void
  ret
fn @buf_then_coalesce
  sig () -> void
  slot s0 size 272 align 3
  slot s1 size 272 align 3
b0:
  v0 = slotaddr s0
  v1 = slotaddr s1
  v2 = iconst.i64 0
  v3 = iconst.i8 0
  v4 = symaddr @s_p1
  v5 = iconst.i64 2
  v6 = symaddr @s_p2
  v7 = iconst.i64 3
  store v2, v0 align 3
  store v3, v0+264 align 0
  call @SugarPrintBuf__push_bytes(v0, v4, v5) : (ptr, ptr, i64) -> void
  call @sugar_pw_finish_ln(v0) : (ptr) -> void
  store v2, v1 align 3
  store v3, v1+264 align 0
  call @SugarPrintBuf__push_bytes(v1, v6, v7) : (ptr, ptr, i64) -> void
  call @sugar_pw_finish_ln(v1) : (ptr) -> void
  ret
fn @cross_block_no_merge
  sig (i32) -> void
b0(v0: i32):
  v1 = symaddr @s_a
  v2 = iconst.i64 3
  call @sugar_write_out(v1, v2) : (ptr, i64) -> void
  v3 = iconst.i32 0
  v4 = icmp.ne v0, v3
  br v4, b1, b2
b1:
  v5 = symaddr @s_b
  call @sugar_write_out(v5, v2) : (ptr, i64) -> void
  ret
b2:
  ret
)";
    let pa = optimized_only(src);

    // 1. Three adjacent stdout prints across pure add collapse to 1 call of 9 bytes ("a1\nb2\nc3\n").
    let t_merge = text_of(&pa, "merge_out_pure");
    assert_eq(count_of(&t_merge, "call @sugar_write_out("), 1u32);
    assert(t_merge.contains("iconst.i64 9"), t_merge.as_str());
    let bm = &pa.bodies[pa.syms[pa.find_symbol("merge_out_pure") as usize].def as usize];
    let mut got_merged = false;
    for i in 0..bm.insts.len() {
        let t = bm.insts[i];
        if t.op == O_CALL {
            let pa_v = bm.pool[t.c as usize];
            let ds = bm.syms[bm.insts[pa_v as usize].a as usize];
            let dd = pa.data[pa.syms[ds as usize].def as usize];
            let bs = pa.data_bytes(&dd);
            assert_eq(bs.len(), 10usize);
            assert_eq(bs[0], 'a' as u8);
            assert_eq(bs[3], 'b' as u8);
            assert_eq(bs[6], 'c' as u8);
            assert_eq(bs[8], 10u8);
            assert_eq(bs[9], 0u8);
            got_merged = true;
        }
    }
    assert(got_merged, "expected single merged sugar_write_out call");

    // 2. Streams never merge: out(6) -> err(6) -> out(3).
    let t_split = text_of(&pa, "stream_split");
    assert_eq(count_of(&t_split, "call @sugar_write_out("), 2u32);
    assert_eq(count_of(&t_split, "call @sugar_write_err("), 1u32);
    assert(t_split.contains("iconst.i64 6"), t_split.as_str());
    assert(t_split.contains("iconst.i64 3"), t_split.as_str());

    // 3. Intervening call prevents coalescing.
    let t_cb = text_of(&pa, "call_barrier");
    assert_eq(count_of(&t_cb, "call @sugar_write_out("), 2u32);

    // 4. Intervening sdiv (may trap) and load (may fault) prevent coalescing.
    let t_tl = text_of(&pa, "trap_and_load_barriers");
    assert_eq(count_of(&t_tl, "call @sugar_write_out("), 3u32);

    // 5. Unused-return puts calls coalesce into a single puts("hi\nbye").
    let t_pm = text_of(&pa, "puts_merge");
    assert_eq(count_of(&t_pm, "call.i32 @puts("), 1u32);
    let bp = &pa.bodies[pa.syms[pa.find_symbol("puts_merge") as usize].def as usize];
    let mut got_puts = false;
    for i in 0..bp.insts.len() {
        let t = bp.insts[i];
        if t.op == O_CALL {
            let pa_v = bp.pool[t.c as usize];
            let ds = bp.syms[bp.insts[pa_v as usize].a as usize];
            let dd = pa.data[pa.syms[ds as usize].def as usize];
            let bs = pa.data_bytes(&dd);
            assert_eq(bs.len(), 7usize);
            assert_eq(bs[0], 'h' as u8);
            assert_eq(bs[2], 10u8);
            assert_eq(bs[3], 'b' as u8);
            assert_eq(bs[6], 0u8);
            got_puts = true;
        }
    }
    assert(got_puts, "expected single merged puts call");

    // 6. Used return values on puts prevent coalescing.
    let t_pu = text_of(&pa, "puts_used_ret");
    assert_eq(count_of(&t_pu, "call.i32 @puts("), 2u32);

    // 7. Unused puts + sugar_write_out coalesce into one sugar_write_out("hi\nb2\n", 6).
    let t_po = text_of(&pa, "puts_plus_out");
    assert_eq(count_of(&t_po, "call.i32 @puts("), 0u32);
    assert_eq(count_of(&t_po, "call @sugar_write_out("), 1u32);
    assert(t_po.contains("iconst.i64 6"), t_po.as_str());

    // 8. Coalescing respects the 4096-byte cap: 2048 + 2048 merge into 4096, trailing 3 stays separate.
    let t_cap = text_of(&pa, "size_cap");
    assert_eq(count_of(&t_cap, "call @sugar_write_out("), 2u32);
    assert(t_cap.contains("iconst.i64 4096"), t_cap.as_str());
    assert(t_cap.contains("iconst.i64 3"), t_cap.as_str());

    // 9. Shared large (> 256 B) literal is not duplicated into adjacent print.
    let t_sh = text_of(&pa, "shared_large_no_dup");
    assert_eq(count_of(&t_sh, "call @sugar_write_out("), 2u32);

    // 10. Two SugarPrintBuf constant lifecycles fold to sugar_write_out and coalesce into one 7-byte call with 0 slots.
    let t_bc = text_of(&pa, "buf_then_coalesce");
    assert_eq(count_of(&t_bc, "call @sugar_write_out("), 1u32);
    assert(t_bc.contains("iconst.i64 7"), t_bc.as_str());
    let bbc = &pa.bodies[pa.syms[pa.find_symbol("buf_then_coalesce") as usize].def as usize];
    assert_eq(bbc.slots.len(), 0usize);

    // 11. Basic-block-local: prints across distinct blocks stay separate.
    let t_xb = text_of(&pa, "cross_block_no_merge");
    assert_eq(count_of(&t_xb, "call @sugar_write_out("), 2u32);
}

const fn find_substr(hay: str, needle: str, from: usize) Option<usize> {
    if needle.len() == 0 || from + needle.len() > hay.len() {
        return None;
    }
    let mut i = from;
    while i + needle.len() <= hay.len() {
        let mut eq = true;
        for j in 0..needle.len() {
            if hay.byte_at(i + j) != needle.byte_at(j) {
                eq = false;
                break;
            }
        }
        if eq {
            return Some(i);
        }
        i += 1;
    }
    return None;
}

fn asm_section_of<'a>(out: str<'a>, name: str) str<'a> {
    let asm_at = find_substr(out, "=== Assembly ", 0).unwrap();
    let mut lbl = String::from(name);
    lbl.push(':');
    lbl.push('\n');
    let ls = lbl.as_str();
    let mut start = out.len();
    let mut i = asm_at;
    while i + ls.len() <= out.len() {
        if (i == 0 || out.byte_at(i - 1) == b'\n') && find_substr(out.slice(i, i + ls.len()), ls, 0).is_some() {
            start = i;
            break;
        }
        i += 1;
    }
    assert(start < out.len(), name);
    let mut end = out.len();
    let mut k = start + ls.len();
    while k < out.len() {
        if out.byte_at(k - 1) == b'\n' && out.byte_at(k) != b' ' && out.byte_at(k) != b'\n' && out.byte_at(k) != b'\r' {
            end = k;
            break;
        }
        k += 1;
    }
    return out.slice(start, end);
}

// Blocks dominated by `unlikely(...)` / `!likely(...)` branches inside hot loops (including
// nested loops and inline multi-branch slow fallbacks) sink to the cold tail of the function
// after the hot return epilogue on AArch64, never interleaved between hot loop blocks.
@test
fn a64_unlikely_cold_blocks_sink_to_cold_tail() {
    let src = M"(@noinline
fn slow_work(x: u64, y: u64) u64 {
    return x.wrapping_mul(6364136223846793005u64).wrapping_add(y ^ 1442695040888963407u64);
}

@noinline
@export("hot_nested_unlikely")
fn hot_nested_unlikely(a: []u64, b: []u64) u64 {
    let mut sum: u64 = 0;
    let mut i: usize = 0;
    while i < a.len() {
        let mut x = a[i];
        if unlikely((x & 0xFFFFu64) == 0xBEEFu64) {
            let mut k: usize = 0;
            while k < b.len() {
                x = slow_work(x, b[k]);
                k += 1;
            }
            sum = sum.wrapping_add(x ^ 12345u64);
        }
        let mut j: usize = 0;
        while j < b.len() {
            let v = b[j];
            if unlikely((v & 0xFFFFu64) == 0xBABEu64) {
                let z = slow_work(v, x);
                sum = sum.wrapping_add(slow_work(z, v ^ 3u64));
            }
            sum = sum.wrapping_add(x.wrapping_mul(v));
            j += 1;
        }
        i += 1;
    }
    return sum;
}

@noinline
@export("ondemand_inline_fallback")
fn ondemand_inline_fallback(data: []u64, extra: []u64) u64 {
    let mut sum: u64 = 0;
    let mut i: usize = 0;
    while i < data.len() {
        let mut a = data[i];
        let mut b: u64 = 0;
        let mut c: u64 = 0;
        if likely((a & 1) == 0) {
            b = a.wrapping_add(1);
            if likely((a & 2) == 0) {
                c = a.wrapping_add(2);
                if likely((a & 4) == 0) {
                    sum = sum.wrapping_add(a ^ b ^ c);
                    i += 1;
                    continue;
                }
            }
            let mut k: usize = 0;
            while k < extra.len() {
                b = slow_work(b, extra[k]);
                c = slow_work(c, extra[k] ^ 7u64);
                k += 1;
            }
        } else {
            let mut k: usize = 0;
            while k < extra.len() {
                a = slow_work(a, extra[k] ^ 13u64);
                k += 1;
            }
        }
        sum = sum.wrapping_add(a ^ b ^ c);
        i += 1;
    }
    return sum;
}

fn main() i32 {
    let a: [u64; 3] = [8, 0x1_BEEFu64, 16];
    let b: [u64; 3] = [2, 0x2_BABEu64, 4];
    let r1 = hot_nested_unlikely(&a[0..3], &b[0..3]);
    let mut exp1: u64 = 0;
    for i in 0..3usize {
        let mut x = a[i];
        if (x & 0xFFFFu64) == 0xBEEFu64 {
            for k in 0..3usize {
                x = slow_work(x, b[k]);
            }
            exp1 = exp1.wrapping_add(x ^ 12345u64);
        }
        for j in 0..3usize {
            let v = b[j];
            if (v & 0xFFFFu64) == 0xBABEu64 {
                let z = slow_work(v, x);
                exp1 = exp1.wrapping_add(slow_work(z, v ^ 3u64));
            }
            exp1 = exp1.wrapping_add(x.wrapping_mul(v));
        }
    }
    if r1 != exp1 {
        return 1;
    }

    let d: [u64; 4] = [0, 8, 2, 1];
    let e: [u64; 2] = [11, 22];
    let r2 = ondemand_inline_fallback(&d[0..4], &e[0..2]);
    let mut exp2: u64 = 0;
    for i in 0..4usize {
        let mut av = d[i];
        let mut bv: u64 = 0;
        let mut cv: u64 = 0;
        if (av & 1) == 0 {
            bv = av.wrapping_add(1);
            if (av & 2) == 0 {
                cv = av.wrapping_add(2);
                if (av & 4) == 0 {
                    exp2 = exp2.wrapping_add(av ^ bv ^ cv);
                    continue;
                }
            }
            for k in 0..2usize {
                bv = slow_work(bv, e[k]);
                cv = slow_work(cv, e[k] ^ 7u64);
            }
        } else {
            for k in 0..2usize {
                av = slow_work(av, e[k] ^ 13u64);
            }
        }
        exp2 = exp2.wrapping_add(av ^ bv ^ cv);
    }
    if r2 != exp2 {
        return 2;
    }
    return 0;
}
)";
    let p = cli::proj_new();
    p.mkfile("main.spc", src);

    // 1. Verify runtime correctness across both hot and cold paths at -O3.
    let br = p.native_build("--profile=release", "main.spc");
    assert(br.ok(), br.text());
    assert_eq(p.run_bin(), 0);

    // 2. Inspect AArch64 disassembly: all cold `slow_work` calls must appear after the hot `ret`.
    let ri = cli::superc_in(p.dir(), "inspect -O3 --opt-lir --asm --target=macos --arch=aarch64 main.spc");
    assert(ri.ok(), ri.text());
    let out = ri.text();

    let a_nest = asm_section_of(out, "hot_nested_unlikely");
    let first_bl_nest = find_substr(a_nest, "bl ", 0).unwrap();
    // Locate the hot epilogue `ret` (after the first hot loop `madd` instruction).
    let madd_at = find_substr(a_nest, "madd ", 0).unwrap();
    let hot_ret_nest = find_substr(a_nest, "  ret\n", madd_at).unwrap();
    assert(first_bl_nest > hot_ret_nest, a_nest);

    let a_od = asm_section_of(out, "ondemand_inline_fallback");
    let first_bl_od = find_substr(a_od, "bl ", 0).unwrap();
    let hot_ret_od = find_substr(a_od, "  ret\n", 0).unwrap();
    assert(first_bl_od > hot_ret_od, a_od);
}
