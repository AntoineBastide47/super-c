// LIR optimizer tests for pipeline passes, cold splitting, and ABI preservation.
import tests::codegen::lir_opt_test::helpers as *;
import lir::ir as *;
import lir::print as lprint;
import lir::parse as lparse;
import lir::eval as leval;
import lir::opt as lopt;
import lir::run as lrun;
import lir::hold as lhold;
import lir::inline as il;
import lir::loops as lu;
import tests::harness as h;
import target::table as tgt;
import target::native as nat;
import codegen::place as place;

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
sym @s_touch fn global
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
fn @s_touch
  sig (i64, i64) -> i64
  slot s0 size 8 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  store v1, v2+0 align 3
  v3 = icmp.ult v0, v1
  br v3, b2, b1
b1: unlikely
  v4 = load.i64 v2+0 align 3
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
    for name in ["g", "h", "s"] {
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
    assert(pk.find_symbol("s_touch.cold0") == NONE, "a cold region that addresses an outer slot keeps its region");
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
  v2 = iconst.i64 1
  v3 = add.i64 v1, v2
  ret v3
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

// `Opt::sink_cold_ptradds` sinking a hot `ptradd` into a 1-instruction `unlikely` block (`bk.len == 1`,
// such as a `jmp` preheader) must insert at the start of the block rather than before the terminator slot
// that `rebuild_with` skips; otherwise the sunk value is dropped and becomes `none` in the terminator.
@test
fn sink_cold_ptradds_keeps_single_terminator_rare_block_valid() {
    let text = M"(lir ptr 8
sym @f fn global
fn @f
  sig (ptr, i64, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64):
  v3 = ptradd v0, v1 * 1
  v4 = iconst.i64 0
  v5 = icmp.ult v1, v2
  br v5, b1, b3
b1: unlikely
  jmp b2(v3, v4)
b2(v6: ptr, v7: i64):
  v8 = load.i8 v6 align 0
  v9 = zext.i64 v8
  v10 = add.i64 v7, v9
  v11 = iconst.i64 1
  v12 = ptradd v6, v11 * 1
  v13 = icmp.ult v10, v2
  br v13, b2(v12, v10), b3
b3:
  ret v4
)";
    let (sb, sa) = optimized(text);
    verified(&sa);
    let body = text_of(&sa, "f");
    assert(!body.contains("none"), body.as_str());
    let _ = sb;
}

// `Run::reuse` counts the original non-duplicate optimization jobs (`0..old_held`); `materialize_tiers`
// must keep `Run.held` at `old_held` so appending tier clones does not index past `Run.dup` or inflate `nj`.
@test
fn reuse_counts_original_jobs_after_materializing_tier_clones() {
    let text = M"(lir ptr 8
sym @add8 fn global noinline
fn @add8
  sig (ptr, ptr, ptr) -> void
  ref p0 32 noalias
  ref p1 32 readonly
  ref p2 32 readonly
b0(v0: ptr, v1: ptr, v2: ptr):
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
  v15 = load.i32 v1+16 align 2
  v16 = load.i32 v2+16 align 2
  v17 = add.i32 v15, v16
  store v17, v0+16 align 2
  v18 = load.i32 v1+20 align 2
  v19 = load.i32 v2+20 align 2
  v20 = add.i32 v18, v19
  store v20, v0+20 align 2
  v21 = load.i32 v1+24 align 2
  v22 = load.i32 v2+24 align 2
  v23 = add.i32 v21, v22
  store v23, v0+24 align 2
  v24 = load.i32 v1+28 align 2
  v25 = load.i32 v2+28 align 2
  v26 = add.i32 v24, v25
  store v26, v0+28 align 2
  ret
)";
    let mut err = String::new();
    let mut pk = lparse::parse(text, &mut err).unwrap();
    pk.vops = VOPS_ALL;
    let mut hi_cpu = pk.cpu;
    hi_cpu.vector = 32;
    hi_cpu.own = true;
    pk.simd_tiers.push(SimdTier { cpu: hi_cpu, cmp_eq: false });
    let none = Vector::<bool>::new();
    let bu = lu::Budgets {
        peel: 0,
        partial: 0,
        version: 0,
        version_checks: u32::MAX,
        unswitch: 0,
        rotate: 0,
        vector: 32,
        interleave: 2,
        fin: 0,
    };
    let mut r = lrun::Run::new(&mut pk, &none, lopt::Config { inline: il::SPEED, loops: bu, jobs: 1 });
    for k in 0..r.order.len() {
        r.job(r.order[k]);
    }
    r.finish(&mut pk);
    assert(pk.bodies.len() > 1, "tier clone materialized");
    let (nj, nr) = r.reuse();
    assert_eq(nj, 1u32);
    assert_eq(nr, 0u32);
}
