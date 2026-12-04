// The LIR evaluator against CTFE on the suite's own tests: `super-c test` under `SC_LIR` and
// `SC_LIR_EVAL` emits the tests a filter selects, runs each under CTFE and under the evaluator, and
// fails when the two end differently. The math tests' LIR also reads back from its text form.
import tests::cli_harness as cli;
import lir::ir as *;
import lir::verify as verify;
import lir::print as lprint;
import lir::parse as lparse;

// The evaluator check over the tests whose name holds `filter`, built in scratch project `p` (the LIR
// text into `<p>/pkg.lir` when `text`; `opt`: 0 unoptimized, 1 optimized, 2 both in one build; without
// contract proofs, `-fno-prove`, when `!prove`). Verifies every `lir: ctfe:` tally line emitted.
fn eval_check(p: &cli::Proj, filter: str, text: bool, opt: i32, prove: bool) Vector<u64> {
    let mut env = String::from_str(
        if opt == 2 {
            "SC_LIR=1 SC_LIR_EVAL=both SC_LIR_STATS=1 SC_LIR_OPT=1"
        } else if opt == 1 {
            "SC_LIR=1 SC_LIR_EVAL=1 SC_LIR_STATS=1 SC_LIR_OPT=1"
        } else {
            "SC_LIR=1 SC_LIR_EVAL=1 SC_LIR_STATS=1 SC_LIR_OPT=0"
        },
    );
    if text {
        env.format_into(" SC_LIR_TEXT={}/pkg.lir", p.dir());
    }
    let mut cmd = format(
        "\"{}\" test --quiet --jobs=1{} --filter={} --out-dir={}/out",
        cli::superc_path(),
        pick(prove, "", " -fno-prove"),
        filter,
        p.dir(),
    );
    let mut log = format("{}/log", p.dir());
    let rc = cli::run_with(cmd.cstr(), null, log.cstr(), null, &env);
    let out = cli::read_text(&log);
    assert(rc == 0, out.as_str());
    // The tally line(s): `lir: ctfe: <n> tests: ..` (two lines when `opt == 2`: before and after `lir::opt`).
    let mut seen: i32 = 0;
    let mut last = Vector::<u64>::new();
    for l in out.as_str().lines() {
        if !(l.starts_with("lir: ctfe: ") && l.len() > 11 && l.byte_at(11) >= b'0' && l.byte_at(11) <= b'9') {
            continue;
        }
        seen += 1;
        let mut nums = Vector::<u64>::new();
        let mut cur: u64 = 0;
        let mut digits = false;
        for i in 0..l.len() {
            let c = l.byte_at(i);
            if c >= b'0' && c <= b'9' {
                cur = cur * 10 + (c - b'0') as u64;
                digits = true;
            } else if digits {
                nums.push(cur);
                cur = 0;
                digits = false;
            }
        }
        assert(nums.len() == 7, l);
        assert(nums[2] == 0 && nums[4] == 0, l);
        // At least three quarters of the tests run under the evaluator: compared with CTFE, or checked
        // against their expectation.
        assert(nums[1] != 0 && (nums[1] + nums[3]) * 4 >= 3 * nums[0], l);
        last = nums;
    }
    let want = pick(opt == 2, 2, 1);
    assert(seen == want, out.as_str());
    return last;
}

// Both unoptimized and optimized LIR of all math tests agree with CTFE in one build (`SC_LIR_EVAL=both`).
@test(timeout = 300)
fn the_evaluator_agrees_with_ctfe_on_the_math_tests() {
    // The wasm guest starts no process.
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    let _ = eval_check(&p, "tests::math::", false, 2, false);
}

// The math LIR text round-trips (`print -> parse -> verify -> print`) both unoptimized and optimized.
fn read_back(p: &cli::Proj, opt: i32) {
    let _ = eval_check(p, "tests::math::math_extra_test::", true, opt, false);
    let text = cli::read_text(format("{}/pkg.lir", p.dir()).as_str());
    let mut err = String::new();
    let q = lparse::parse(&text, &mut err);
    assert(q.is_some(), err.as_str());
    let pk = q.unwrap();
    let mut v = verify::Verifier::new();
    for i in 0..pk.syms.len() {
        let s = pk.syms[i];
        if s.def != NONE && s.kind == SK_FUNC {
            let b = &pk.bodies[s.def as usize];
            assert(v.check(&pk, pk.spell(s.name), b) && v.check_calls(&pk, pk.spell(s.name), b), v.err.as_str());
        }
    }
    let mut t2 = String::new();
    lprint::print_package(&pk, &mut t2);
    assert(t2.as_str() == text.as_str(), "print, parse and print give the same text");
}

@test(timeout = 300)
fn the_evaluator_agrees_with_ctfe_on_the_std_tests() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    // Without the proofs: the std crypto proofs take most of a build and change no test's result.
    let _ = eval_check(&p, "tests::stdlib::", false, 0, false);
}

// The LIR text of both unoptimized and optimized math code parses, verifies, and prints back identically.
@test(timeout = 300)
fn the_math_lir_text_round_trips() {
    if cli::on_wasm() {
        return;
    }
    let p0 = cli::proj_new();
    read_back(&p0, 0);
    let p1 = cli::proj_new();
    read_back(&p1, 1);
}

const LIR_HEADS: str = M"(// A closure a generic function takes is called directly: its type names its body, so the call needs no
// function pointer, and the optimizer may inline it; a capturing closure takes its environment first.
fn apply<F: fn(i64) i64>(f: F, x: i64) i64 {
    return f(x);
}

fn main_0() i32 {
    let k: i64 = 3;
    let r = apply(|x: i64| x + k, 4) + apply(|x: i64| x * 2, 5);
    return (r - 17) as i32;
}
// The lowering marks a parameter's referent read-only (`readonly`) for a `&T` of a struct whose members
// hold no `UnsafeCell` and for a `str` (`inner readonly`, its bytes); not for a `&T` whose `T` holds a
// cell, which changes through the shared reference.
import std::mem::cell;

struct Pair {
    pub a: u64,
    pub b: [u32; 4],
}

struct Counter {
    pub n: cell::Cell<u32>,
}

@noinline
fn pair_sum(p: &Pair) u64 {
    return p.a + p.b[1] as u64;
}

@noinline
fn text_len(s: str) usize {
    return s.len();
}

@noinline
fn counted(c: &Counter) u32 {
    c.n.set(c.n.get() + 1);
    return c.n.get();
}

fn main_1() i32 {
    let p = Pair { a: 2, b: [0, 3, 0, 0] };
    let c = Counter { n: cell::Cell::<u32>::new(4) };
    return (pair_sum(&p) as u32 + text_len("ab") as u32 + counted(&c) - 12) as i32;
}
// The lowering lists a reference parameter's `@owned` pointer fields (`owned p<k> <offset>`), those of
// the structs its referent holds by value too; for a `&T`, only those whose buffer holds no cell.
import std::mem::cell;

struct Inner {
    @owned pub p: *mut u64,
    pub n: usize,
}

struct Outer {
    pub tag: u64,
    pub i: Inner,
    @owned pub q: *const u32,
}

struct Cells {
    @owned pub c: *mut cell::Cell<u32>,
}

@noinline
fn take(o: &mut Outer) u64 {
    return o.tag;
}

@noinline
fn look(o: &Outer) u64 {
    return o.tag + o.i.n as u64;
}

@noinline
fn cells(c: &Cells) u32 {
    return unsafe (*c.c).get();
}

fn main_2() i32 {
    let mut x: u64 = 1;
    let y: u32 = 2;
    let mut o = Outer { tag: 3, i: Inner { p: &mut x, n: 0 }, q: &y };
    let mut z = cell::Cell::<u32>::new(4);
    let c = Cells { c: &mut z };
    return (take(&mut o) + look(&o) + cells(&c) as u64 - 10) as i32;
}
// The ranges the parameters hold for the call: a pattern type's (a const parameter folded), a proved
// `requires`'s, none for an `@export` (C passes any value); a field of a pattern type loads bounded.
@noinline
fn ranged<const N: usize>(i: usize is 1..N, s: i8 is -5..=5) usize {
    return i + s.unsigned_abs() as usize;
}

@noinline
fn bounded(x: u32) u32
    requires x < 100, x >= 2
{
    return x;
}

@export("lir_heads_exported")
fn exported(x: u32) u32
    requires x < 100
{
    return x;
}

struct Holds {
    k: u16 is 3..=40,
}

@noinline
fn read_k(h: &Holds) u16 {
    return h.k;
}

fn main_3() i32 {
    let h = Holds { k: 4 };
    return (ranged::<8>(2, -1) + bounded(3) as usize + exported(4) as usize + read_k(&h) as usize - 14) as i32;
}

// A branch hint marks the side it makes rare `unlikely`: the code after a likely early return or a
// likely `continue` (a block that only jumps on keeps the mark), the side a negated hint makes rare, a
// rare edge into a block the other side enters too (a block of the edge's own), a rare way out of a
// loop that has another. Not a loop's one way out: every return passes through it.
@noinline
fn tripled(x: i64) i64 {
    return x * 3;
}

@noinline
fn hint_return(x: i64) i64 {
    if likely(x > 0) {
        return 1;
    }
    return tripled(x) + tripled(x + 1);
}

@noinline
fn hint_not(x: i64) i64 {
    if !likely(x > 0) {
        return tripled(x) + tripled(x + 1);
    }
    return 1;
}

@noinline
fn hint_edge(x: i64) i64 {
    let mut r: i64 = 1;
    if likely(x > 0) {
        r = tripled(x);
    }
    return r * 5;
}

@noinline
fn hint_exit(x: i64) i64 {
    let mut i = x;
    let mut s: i64 = 0;
    while likely(i > 0) {
        s = s + tripled(i);
        i = i - 1;
    }
    return tripled(s) + tripled(i);
}

@noinline
fn hint_continue(x: i64) i64 {
    let mut s: i64 = 0;
    for i in 0..x {
        if likely(i != 7) {
            continue;
        }
        s = s + tripled(i);
    }
    return s;
}

@noinline
fn hint_leave(x: i64) i64 {
    let mut s: i64 = 0;
    for i in 0..x {
        if unlikely(i == 21) {
            return tripled(s) + tripled(i);
        }
        s = s + i;
    }
    return s;
}

fn main_4() i32 {
    return (hint_return(3) + hint_not(3) + hint_edge(3) + hint_exit(3) + hint_continue(9) + hint_leave(9) - 158) as i32;
}

// A `bool` result is 0 or 1: the signature of the function and of each call of it says so (`i8.b`).
@noinline
fn is_big(x: i64) bool {
    return x > 100;
}

fn main_5() i32 {
    if !is_big(7) {
        return 0;
    }
    return 1;
}

fn main() i32 {
    return main_0() + main_1() + main_2() + main_3() + main_4() + main_5();
}
)";

// The program above, built once with its LIR text written (`SC_LIR_TEXT`), unoptimized.
@test(timeout = 300)
fn the_lowered_lir_names_its_facts() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("main.spc", LIR_HEADS);
    let env = format("SC_LIR=1 SC_LIR_OPT=0 SC_LIR_TEXT={}/pkg.lir", p.dir());
    let r = p.compile_flags_env("", "main.spc", &env);
    assert(r.ok(), "the program builds");
    let text = cli::read_text(format("{}/pkg.lir", p.dir()).as_str());
    let m0 = body_of(&text, "main__main_0");
    assert(!m0.contains("call.ind") && m0.contains("closure_s"), m0.as_str());
    let ap_at = text.as_str().find("fn @main__apply__main__closure_s");
    assert(ap_at >= 0, "specialized apply body is emitted");
    let ap_rest = text.as_str().slice(ap_at as usize, text.len());
    let ap_end = ap_rest.find("\nfn @");
    let ap = pick(ap_end < 0, ap_rest, ap_rest.slice(0, ap_end as usize));
    assert(!ap.contains("call.ind") && ap.contains("@main__closure_s"), ap);
    assert(head_of(&text, "main__pair_sum").contains("ref p0 24 readonly"), text.as_str());
    assert(head_of(&text, "main__text_len").contains("ref p0 1 inner readonly"), text.as_str());
    assert(!head_of(&text, "main__counted").contains("readonly"), text.as_str());
    let take = head_of(&text, "main__take");
    let look = head_of(&text, "main__look");
    assert(lines_with(&take, "owned p0 ") == 2 && take.contains("noalias"), text.as_str());
    assert(lines_with(&look, "owned p0 ") == 2 && look.contains("readonly"), text.as_str());
    assert(!head_of(&text, "main__cells").contains("owned"), text.as_str());
    let rg = head_of(&text, "main__ranged__8");
    assert(rg.contains("range p0 u 1 7") && rg.contains("range p1 s -5 5"), rg.as_str());
    assert(head_of(&text, "main__bounded").contains("range p0 u 2 99"), text.as_str());
    assert(!head_of(&text, "lir_heads_exported").contains("range"), text.as_str());
    let rk = text.as_str().find("fn @main__read_k\n");
    assert(rk >= 0 && text.as_str().slice(rk as usize, text.len()).find(" range 40 ") >= 0, text.as_str());
    assert_eq(rare_blocks(&text, "main__hint_return"), 1);
    assert_eq(rare_blocks(&text, "main__hint_not"), 1);
    let edge = body_of(&text, "main__hint_edge");
    assert(lines_with(&edge, ": unlikely") == 1 && edge.contains(": unlikely\n  jmp "), edge.as_str());
    assert_eq(rare_blocks(&text, "main__hint_exit"), 0);
    assert_eq(rare_blocks(&text, "main__hint_continue"), 1);
    assert_eq(rare_blocks(&text, "main__hint_leave"), 1);
    assert(head_of(&text, "main__is_big").contains("sig (i64) -> i8.b"), text.as_str());
    assert(
        body_of(&text, "main__main_5").contains("@main__is_big(") && body_of(&text, "main__main_5").contains(
            ": (i64) -> i8.b",
        ),
        text.as_str(),
    );
}

// `simd::interleave_low` and `interleave_high` lower to the zips each backend has as one instruction
// (`vziplo`, `vziphi`), and a `bitcast` between vectors of one size to the plain `bitcast`; a shuffle of
// another index list stays a `shuffle`.
@test(timeout = 300)
fn interleaves_and_vector_bitcasts_lower_to_their_instructions() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::simd;

@noinline
fn zips(a: simd::Simd<u8, 16>, b: simd::Simd<u8, 16>) simd::Simd<u32, 4> {
    let lo = simd::interleave_low(a, b).bitcast::<u16, 8>();
    let hi = simd::interleave_high(a, b).bitcast::<u16, 8>();
    return simd::interleave_high(lo, hi).bitcast::<u32, 4>();
}

@noinline
fn other(a: simd::Simd<u32, 4>, b: simd::Simd<u32, 4>) simd::Simd<u32, 4> {
    return simd::shuffle(a, b, [1, 4, 2, 7]);
}

fn main() i32 {
    let r = zips(simd::Simd::<u8, 16>::splat(1), simd::Simd::<u8, 16>::splat(2));
    let s = other(simd::Simd::<u32, 4>::splat(3), simd::Simd::<u32, 4>::splat(4));
    return (r[0] != 0x02010201 || s[1] != 4) as i32;
}
)",
    );
    let env = format("SC_LIR=1 SC_LIR_OPT=0 SC_LIR_TEXT={}/pkg.lir", p.dir());
    let r = p.compile_flags_env("", "main.spc", &env);
    assert(r.ok(), "the program builds");
    let text = cli::read_text(format("{}/pkg.lir", p.dir()).as_str());
    let z = body_of(&text, "main__zips");
    assert(
        z.contains("vziplo.v16i8") && z.contains("vziphi.v16i8") && z.contains("vziphi.v8i16") && z.contains(
            "bitcast.v4i32",
        ) && !z.contains("vop."),
        z.as_str(),
    );
    assert(body_of(&text, "main__other").contains("vop.shuffle.v4i32"), text.as_str());
}

// Language semantics lowered into LIR facts: TBAA tags for `bool` (9) and 1-byte enums (10), `Map`
// `owns_array` fields in `Body.owned`, enum parameter ranges, `ptr.n` nonnull returns, compound
// `requires` ranges and prover-verified div/shift/overflow panic elision, and niche `None` without
// `memset`.
@test(timeout = 300)
fn semantic_guarantees_lower_into_lir_facts() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(enum Kind { A, B, C, D }
struct Pair { flag: bool, kind: Kind, val: u64 }
@noinline fn tbaa_rw(p: &mut Pair) u64 {
    p.flag = true;
    p.kind = C;
    return p.flag as u64 + p.kind as u64;
}
@noinline fn map_owned(m: &mut Map<u64, u64>) usize { return m.len(); }
@noinline fn ref_ret(x: &u64) &u64 { return x; }
@noinline fn enum_arg(k: Kind) u64 { return k as u64; }
@noinline fn proved_arith(x: u64, y: u64, s: u64) u64
    requires y != 0 && s < 32 && x < 100
{
    return (x / y) ^ (x << s);
}
@noinline fn niche_none(_x: &u64) Option<&u64> { return None; }
fn main() i32 {
    let mut pr = Pair { flag: false, kind: A, val: 1 };
    let mut m = Map::<u64, u64>::new();
    let x: u64 = 7;
    let r = ref_ret(&x);
    let o = niche_none(&x);
    let mut s = tbaa_rw(&mut pr) + map_owned(&mut m) as u64 + *r + enum_arg(B) + proved_arith(10, 2, 3);
    if o.is_some() { s += 1; }
    return (s == 0) as i32;
}
)",
    );
    let env = format("SC_LIR=1 SC_LIR_OPT=0 SC_LIR_TEXT={}/pkg.lir", p.dir());
    let r = p.compile_flags_env("--profile=release", "main.spc", &env);
    assert(r.ok(), "the program builds");
    let text = cli::read_text(format("{}/pkg.lir", p.dir()).as_str());
    let tb = body_of(&text, "tbaa_rw");
    assert(tb.contains("tbaa 9") && tb.contains("tbaa 10"), tb.as_str());
    let mo = head_of(&text, "map_owned");
    assert(lines_with(&mo, "owned p0 ") == 3, mo.as_str());
    assert(head_of(&text, "ref_ret").contains("-> ptr.n"), text.as_str());
    assert(head_of(&text, "enum_arg").contains("range p0 u 0 3"), text.as_str());
    let pa_h = head_of(&text, "proved_arith");
    assert(pa_h.contains("range p0 u 0 99") && pa_h.contains("range p2 u 0 31"), pa_h.as_str());
    let pa_b = body_of(&text, "proved_arith");
    assert(!pa_b.contains("panic"), pa_b.as_str());
    let nn = body_of(&text, "niche_none");
    assert(!nn.contains("memset"), nn.as_str());
}

// The blocks of function `name` in LIR text `text` that have the `unlikely` mark.
fn rare_blocks(text: &String, name: str) u32 {
    let body = body_of(text, name);
    return lines_with(&body, ": unlikely");
}

// The lines of function `name` in LIR text `text`.
fn body_of(text: &String, name: str) String {
    let t = text.as_str();
    let h = format("fn @{}\n", name);
    let at = t.find(&h);
    assert(at >= 0, h.as_str());
    let rest = t.slice(at as usize + h.len(), t.len());
    let end = rest.find("\nfn @");
    if end < 0 {
        return String::from_str(rest);
    }
    return String::from_str(rest.slice(0, end as usize));
}

// The lines of function `name` in LIR text `text` before its entry block.
fn head_of(text: &String, name: str) String {
    let t = text.as_str();
    let h = format("fn @{}\n", name);
    let at = t.find(&h);
    assert(at >= 0, h.as_str());
    let rest = t.slice(at as usize, t.len());
    let end = rest.find("\nb0(");
    assert(end >= 0, rest);
    return String::from_str(rest.slice(0, end as usize));
}

// The lines of `text` that hold `pat`.
const fn lines_with(text: str, pat: str) u32 {
    let mut n: u32 = 0;
    for l in text.lines() {
        n += l.contains(pat) as u32;
    }
    return n;
}
