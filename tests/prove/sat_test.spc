// The SAT refutations of the contract prover: the solver (src/prove/sat.spc) and its LRAT proofs, the
// checker (`Lrat`, src/prove/kernel.spc) that accepts each valid proof and rejects it with one part
// changed, the bits of terms (src/prove/blast.spc) against values computed by hand, and the kernel's
// lemmas and case-split check.
import ast::ast as *;
import prove::terms as *;
import prove::blast as *;
import prove::sat as *;
import prove::kernel as *;
import prove::solver as sv0;

// Variable `v`'s literal, negated when `neg`.
const fn lit(v: u32, neg: bool) u32 {
    return v << 1 | neg as u32;
}

fn clause(c: &mut Cnf, ls: &Vector<u32>) {
    c.extend_clause(ls);
}

fn clause2(c: &mut Cnf, a: u32, b: u32) {
    c.push_clause(a, b, NONE);
}

fn clause3(c: &mut Cnf, a: u32, b: u32, d: u32) {
    c.push_clause(a, b, d);
}

// Variables 1 (x) and 2 (y), every clause over both: clauses 2 to 5 after the true unit (clause 1).
fn all_four() Cnf {
    let mut c = Cnf::new();
    c.nv = 3;
    clause2(&mut c, lit(1, false), lit(2, false));
    clause2(&mut c, lit(1, true), lit(2, false));
    clause2(&mut c, lit(1, false), lit(2, true));
    clause2(&mut c, lit(1, true), lit(2, true));
    return c;
}

// `y` from clauses 2 and 3, then the empty clause from `y` and clauses 4 and 5; `which` changes one part.
fn handwritten(which: u32) bool {
    let c = all_four();
    let mut p = Vector::<u32>::new();
    let w: [u32; 12] = [6, 1, lit(2, false), 2, 2, 3, 7, 0, 3, 6, 4, 5];
    for j in 0..12 {
        p.push(w[j]);
    }
    if which == 1 {
        // A hint left out: `x` alone does not refute `not y`.
        let _ = p.remove(5);
        p.set(3, 1);
    } else if which == 2 {
        p.set(0, 7);
    } else if which == 3 {
        // A hint that is not unit: clause 4 before `y` has two free literals.
        p.set(9, 4);
        p.set(10, 6);
    } else if which == 4 {
        p.set(9, 7);
    } else if which == 5 {
        p.truncate(6);
    } else if which == 6 {
        // The first step claims `x`, which its hints do not give.
        p.set(2, lit(1, false));
    }
    let mut lr = Lrat::new();
    return lr.check(&c, &p);
}

@test
fn lrat_proofs() {
    assert(handwritten(0), "a valid proof");
    assert(!handwritten(1), "a hint left out");
    assert(!handwritten(2), "a step's id out of order");
    assert(!handwritten(3), "hints out of order");
    assert(!handwritten(4), "a hint naming a later clause");
    assert(!handwritten(5), "no empty clause");
    assert(!handwritten(6), "a clause its hints do not imply");
}

// Pigeon `p` in hole `h` of `holes`: variable `1 + p * holes + h`.
fn pigeons(n: u32, holes: u32) Cnf {
    let mut c = Cnf::new();
    c.nv = 1 + n * holes;
    for p in 0..n {
        let mut ls = Vector::<u32>::new();
        for h in 0..holes {
            ls.push(lit(1 + p * holes + h, false));
        }
        clause(&mut c, &ls);
    }
    for h in 0..holes {
        for p in 0..n {
            for q in p + 1..n {
                clause2(&mut c, lit(1 + p * holes + h, true), lit(1 + q * holes + h, true));
            }
        }
    }
    return c;
}

@test
fn sat_answers_with_checked_proofs() {
    let mut s = Sat::new();
    let mut lr = Lrat::new();
    let php = pigeons(5, 4);
    assert_eq(s.solve(&php, 1000000), SAT_REFUTED);
    assert(lr.check(&php, &s.proof), "five pigeons in four holes: the solver's proof");
    let n = s.proof.len();
    s.proof.truncate(n - 1);
    assert(!lr.check(&php, &s.proof), "the proof without the conflict's hint");
    let c = all_four();
    assert_eq(s.solve(&c, 1000), SAT_REFUTED);
    assert(lr.check(&c, &s.proof), "every clause over two variables");
    // A unit and its negation among the first clauses: the proof's ids still follow every clause.
    let mut e = Cnf::new();
    e.nv = 4;
    e.push_unit(lit(1, false));
    e.push_unit(lit(1, true));
    clause2(&mut e, lit(2, false), lit(3, false));
    assert_eq(s.solve(&e, 1000), SAT_REFUTED);
    assert(lr.check(&e, &s.proof), "a refutation while the clauses load");
    // `x or y`, `not x`, `not y or z`: the only model.
    let mut m = Cnf::new();
    m.nv = 4;
    clause2(&mut m, lit(1, false), lit(2, false));
    m.push_unit(lit(1, true));
    clause2(&mut m, lit(2, true), lit(3, false));
    assert_eq(s.solve(&m, 1000), SAT_MODEL);
    assert(!s.holds(1) && s.holds(2) && s.holds(3), "the model of a satisfiable CNF");
    let hard = pigeons(9, 8);
    assert_eq(s.solve(&hard, 100), SAT_ABORT);
}

// Whether the literals `lits` have a model in their bits (0), none by a proof the kernel accepts (1),
// or neither (2).
fn bits_answer(tm: &Terms, lits: &Vector<u64>) u32 {
    let mut kn = Kernel::new();
    let mut s = Sat::new();
    if !kn.blast(tm, lits) {
        return 2;
    }
    let r = s.solve(&kn.bits().cnf, 4000000);
    if r == SAT_MODEL {
        return 0;
    }
    if r == SAT_REFUTED && kn.blast_lemma(&s.proof) {
        return 1;
    }
    return 2;
}

// `t == v` has a model and `t != v` none: the bits give `t` the value `v` (of `t`'s type).
fn value_is(tm: &mut Terms, t: u32, v: i64) bool {
    let x = tm.at(t);
    let c = tm.int(wide(v), x.w, x.sg);
    let e = tm.cmp(T_EQ, t, c);
    let mut yes = Vector::<u64>::new();
    yes.push(tlit(e, SEL_ATOM, true));
    let mut no = Vector::<u64>::new();
    no.push(tlit(e, SEL_ATOM, false));
    return bits_answer(tm, &yes) == 0 && bits_answer(tm, &no) == 1;
}

// `t == 0` and `t != 0` both have models: the bits leave `t` free.
fn free(tm: &mut Terms, t: u32) bool {
    let x = tm.at(t);
    let z = tm.int(Num::zero(), x.w, x.sg);
    let e = tm.cmp(T_EQ, t, z);
    let mut yes = Vector::<u64>::new();
    yes.push(tlit(e, SEL_ATOM, true));
    let mut no = Vector::<u64>::new();
    no.push(tlit(e, SEL_ATOM, false));
    return bits_answer(tm, &yes) == 0 && bits_answer(tm, &no) == 0;
}

// Whether `a op b` of type (`w`, `sg`) has the value `v` in its bits (`free`: no value).
fn binary_is(op: u8, a: i64, b: i64, w: u16, sg: bool, v: i64) bool {
    let mut tm = Terms::new();
    let x = tm.int(wide(a), w, sg);
    let y = tm.int(wide(b), w, sg);
    let t = if op == T_ORD {
        tm.ord(x, y, w, sg)
    } else {
        tm.arith(op, x, y, w, sg)
    };
    return value_is(&mut tm, t, v);
}

fn binary_free(op: u8, a: i64, b: i64, w: u16, sg: bool) bool {
    let mut tm = Terms::new();
    let x = tm.int(wide(a), w, sg);
    let y = tm.int(wide(b), w, sg);
    let t = tm.arith(op, x, y, w, sg);
    return free(&mut tm, t);
}

// Whether `op a` of type (`w`, `sg`), `a` of type (`aw`, `asg`), has the value `v`.
fn unary_is(op: u8, a: i64, aw: u16, asg: bool, w: u16, sg: bool, v: i64) bool {
    let mut tm = Terms::new();
    let x = tm.int(wide(a), aw, asg);
    let t = tm.unary(op, x, w, sg);
    return value_is(&mut tm, t, v);
}

@test
fn bits_of_operations() {
    assert(binary_is(T_SHR, -7, 1, 32, true, -4), "a signed shift right floors");
    assert(binary_is(T_SHR, 0x80000000, 31, 32, false, 1), "an unsigned shift right fills with zeros");
    assert(binary_is(T_SHL, 0x81, 1, 8, false, 2), "a shift left keeps the low bits");
    assert(binary_is(T_DIV, -7, 2, 32, true, -3), "a division truncates toward zero");
    assert(binary_is(T_REM, -7, 2, 32, true, -1), "a remainder has the dividend's sign");
    assert(binary_is(T_REM, 7, -2, 32, true, 1), "a remainder by a negative divisor");
    assert(binary_is(T_BAND, -1, 5, 8, true, 5), "an and of a negative value");
    assert(binary_is(T_BXOR, 0x0F, 0xFF, 8, false, 0xF0), "an exclusive or");
    assert(binary_is(T_ORD, 3, 5, 32, true, -1), "the order of 3 and 5");
    assert(unary_is(T_BNOT, 0x0F, 8, false, 8, false, 0xF0), "a not of an unsigned value");
    assert(unary_is(T_CAST, 300, 32, false, 8, false, 44), "a narrowing cast keeps the low bits");
    assert(unary_is(T_CAST, 200, 32, false, 8, true, -56), "a cast to a signed type reads the top bit as the sign");
    assert(binary_free(T_SHL, 1, 40, 32, false), "a count past the width is not defined");
    assert(binary_free(T_DIV, 5, 0, 32, false), "a division by zero is not defined");
    assert(binary_free(T_DIV, -2147483648, -1, 32, true), "a quotient outside its type is not defined");
    // A product of unknowns is exact: `x * y` of two `u32` passes 2^32.
    let mut tm = Terms::new();
    let x = tm.var(32, false);
    let y = tm.var(32, false);
    let p = tm.arith(T_MUL, x, y, 32, false);
    let big = tm.int(wide(4294967296), 32, false);
    let lt = tm.cmp(T_LT, big, p);
    let mut ls = Vector::<u64>::new();
    ls.push(tlit(lt, SEL_ATOM, true));
    assert_eq(bits_answer(&tm, &ls), 0);
}

@test
fn bit_lemmas_and_the_case_split() {
    let mut tm = Terms::new();
    let x = tm.var(32, false);
    let y = tm.var(32, false);
    let xy = tm.arith(T_BXOR, x, y, 32, false);
    let back = tm.arith(T_BXOR, xy, y, 32, false);
    let goal = tm.cmp(T_EQ, back, x);
    let none = Vector::<u32>::new();
    let mut kn = Kernel::new();
    let mut s = Sat::new();
    kn.begin();
    assert(kn.seal(&tm, &none, goal), "the skeleton of `not (x ^ y ^ y == x)`");
    assert_eq(s.solve(kn.skeleton(), 1000), SAT_MODEL);
    // Each order of the disequality is a lemma by its bits; then the split covers every case.
    let sels: [u64; 2] = [SEL_LT, SEL_GT];
    for j in 0..2 {
        let mut ls = Vector::<u64>::new();
        ls.push(tlit(goal, sels[j], true));
        assert(kn.blast(&tm, &ls), "the bits of one order");
        assert_eq(s.solve(&kn.bits().cnf, 4000000), SAT_REFUTED);
        if j == 0 {
            let n = s.proof.len();
            let mut cut = s.proof.clone();
            cut.truncate(n - 1);
            assert(!kn.blast_lemma(&cut), "a bit lemma whose proof lost a hint");
        }
        assert(kn.blast_lemma(&s.proof), "a bit lemma");
    }
    assert(kn.seal(&tm, &none, goal), "the skeleton and both lemmas");
    assert_eq(s.solve(kn.skeleton(), 1000), SAT_REFUTED);
    let p = s.proof.clone();
    assert(kn.covered(&p), "the lemmas cover the skeleton");
    // A proof of another CNF does not cover this one.
    let c = all_four();
    assert_eq(s.solve(&c, 1000), SAT_REFUTED);
    let q = s.proof.clone();
    assert(!kn.covered(&q), "the proof of another CNF");
    // A theory lemma: `a < b` and `not (a <= b)` sum to `2 <= 0`.
    let a = tm.var(32, true);
    let b = tm.var(32, true);
    let lt = tm.cmp(T_LT, a, b);
    let le = tm.cmp(T_LE, a, b);
    let mut hyps = Vector::<u32>::new();
    hyps.push(lt);
    kn.begin();
    let mut ls = Vector::<u64>::new();
    ls.push(tlit(lt, SEL_ATOM, true));
    ls.push(tlit(le, SEL_ATOM, false));
    let mut pf = Proof::new();
    pf.mults.push(Mult { m: Num::one(), r: RowRef { i: 0, kind: RW_IN } });
    pf.mults.push(Mult { m: Num::one(), r: RowRef { i: 1, kind: RW_IN } });
    pf.nodes.push(TreeNode { v: Num::zero(), atom: NONE, left: NONE, right: NONE, ms: 0, mn: 2, kind: N_LEAF });
    pf.trees.push(Tree { root: 0, ha: NONE, hb: NONE, upto: 0 });
    pf.end = X_LA;
    pf.p = 0;
    let mut half = Vector::<u64>::new();
    half.push(ls[0]);
    let hb = kn.state(&tm, &half).unwrap();
    assert(!kn.lemma(&tm, hb, &pf), "a lemma whose proof names a row its literals do not state");
    assert(kn.seal(&tm, &hyps, le), "the skeleton of `a < b` and `not (a <= b)`");
    assert_eq(s.solve(kn.skeleton(), 1000), SAT_MODEL);
    let lb = kn.state(&tm, &ls).unwrap();
    assert(kn.lemma(&tm, lb, &pf), "a theory lemma");
    assert(kn.seal(&tm, &hyps, le), "the skeleton and the lemma");
    assert_eq(s.solve(kn.skeleton(), 1000), SAT_REFUTED);
    let r = s.proof.clone();
    assert(kn.covered(&r), "the theory lemma covers the skeleton");
}

// ---- floats: the circuits against the host's IEEE 754 arithmetic --------------------------------

// Zeros, the least and greatest subnormals, the least normal, values near 1, halves of rounding cases,
// the greatest finite value, infinities and NaNs.
const F32_EDGES: [u32; 22] = [
    0,
    0x80000000,
    1,
    0x80000001,
    0x007FFFFF,
    0x00800000,
    0x3F800000,
    0xBF800000,
    0x3F800001,
    0x3FFFFFFF,
    0x40000000,
    0x40400000,
    0x3F000000,
    0x4B800000,
    0x4B800001,
    0xCB7FFFFF,
    0x7F7FFFFF,
    0xFF7FFFFF,
    0x7F800000,
    0xFF800000,
    0x7FC00000,
    0x33800000,
];
const F64_EDGES: [u64; 18] = [
    0,
    0x8000000000000000,
    1,
    0x000FFFFFFFFFFFFF,
    0x0010000000000000,
    0x3FF0000000000000,
    0xBFF0000000000000,
    0x3FF0000000000001,
    0x4000000000000000,
    0x3FE0000000000000,
    0x4340000000000001,
    0x7FEFFFFFFFFFFFFF,
    0xFFEFFFFFFFFFFFFF,
    0x7FF0000000000000,
    0xFFF0000000000000,
    0x7FF8000000000000,
    0x3CA0000000000000,
    0x47EFFFFFE0000000,
];

struct Rng {
    s: u64,
}

extend Rng {
    const fn next(self: &mut Rng) u64 {
        self.s = self.s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        return self.s ^ self.s >> 29;
    }
}

const fn fmask(w: u16) (u64, u64) {
    return if w == 32 {
        (0x7F800000u64, 0x007FFFFFu64)
    } else {
        (0x7FF0000000000000u64, 0x000FFFFFFFFFFFFFu64)
    };
}

const fn is_nan_bits(v: u64, w: u16) bool {
    let (e, f) = fmask(w);
    return (v & e) == e && (v & f) != 0;
}

// Whether the bits give term `t` (an integer of type (w, sg), or a float of width w when `fl`) the value
// `v` (two's complement), or any NaN where `v` is a float's NaN: the bits refute every other value.
fn bits_give(tm: &mut Terms, t: u32, w: u16, sg: bool, fl: bool, v: u64) bool {
    let e = if fl && is_nan_bits(v, w) {
        let (em, fm) = fmask(w);
        let ek = tm.int(u64_val(em), w, false);
        let fk = tm.int(u64_val(fm), w, false);
        let z = tm.int(Num::zero(), w, false);
        let te = tm.arith(T_BAND, t, ek, w, false);
        let tf = tm.arith(T_BAND, t, fk, w, false);
        let c1 = tm.cmp(T_EQ, te, ek);
        let c2 = tm.cmp(T_NE, tf, z);
        tm.and(c1, c2)
    } else {
        let k = if sg {
            wide(v as i64)
        } else {
            u64_val(v)
        };
        let c = tm.int(k, w, sg);
        tm.cmp(T_EQ, t, c)
    };
    let mut ls = Vector::<u64>::new();
    ls.push(tlit(e, SEL_ATOM, false));
    let mut yes = Vector::<u64>::new();
    yes.push(tlit(e, SEL_ATOM, true));
    return bits_answer(tm, &ls) == 1 && bits_answer(tm, &yes) == 0;
}

// Operation `op` of floats of width `w` over constant encodings `xs`, made past the folding so the
// circuit computes it; into integer type (`rw`, `rsg`) for T_FTOI, width `rw` for T_FCVT.
fn fterm(tm: &mut Terms, op: u8, w: u16, xs: []u64, rw: u16, rsg: bool) u32 {
    let mut ks = Vector::<u32>::new();
    for j in 0..xs.len() {
        ks.push(tm.int(u64_val(xs[j]), w, false));
    }
    let fd = hfd(w);
    if op == T_FFMA {
        let a = tm.args.len() as u32;
        tm.args.extend_copy(&ks);
        return tm.make_k(op, a, 3, w, false, u64_val(fd));
    }
    if op == T_FTOI {
        return tm.make_k(op, ks[0], 0, rw, rsg, u64_val(fd));
    }
    if op == T_FCVT {
        return tm.make_k(op, ks[0], 0, rw, rsg, u64_val(hfd(rw) | fd << 32));
    }
    if op == T_FSQRT {
        return tm.make_k(op, ks[0], 0, w, false, u64_val(fd));
    }
    return tm.make_k(op, ks[0], ks[1], w, false, u64_val(fd));
}

// The format code of the built-in float of width `w`.
const fn hfd(w: u16) u64 {
    return pick(w == 32, FD32, FD64);
}

// The host's result of `op` over encodings `xs` of width `w`.
const fn host(op: u8, w: u16, xs: []u64) u64 {
    if w == 32 {
        let x = f32::from_bits(xs[0] as u32);
        let y = f32::from_bits(xs[pick(xs.len() > 1, 1usize, 0)] as u32);
        let z = f32::from_bits(xs[pick(xs.len() > 2, 2usize, 0)] as u32);
        let r = if op == T_FADD {
            x + y
        } else if op == T_FMUL {
            x * y
        } else if op == T_FDIV {
            x / y
        } else if op == T_FSQRT {
            x.sqrt()
        } else if op == T_FREM {
            x % y
        } else {
            x.mul_add(y, z)
        };
        return r.to_bits();
    }
    let x = f64::from_bits(xs[0]);
    let y = f64::from_bits(xs[pick(xs.len() > 1, 1usize, 0)]);
    let z = f64::from_bits(xs[pick(xs.len() > 2, 2usize, 0)]);
    let r = if op == T_FADD {
        x + y
    } else if op == T_FMUL {
        x * y
    } else if op == T_FDIV {
        x / y
    } else if op == T_FSQRT {
        x.sqrt()
    } else if op == T_FREM {
        x % y
    } else {
        x.mul_add(y, z)
    };
    return r.to_bits();
}

// Operation `op` of width `w` over `xs` gives the host's result; a failure names the operands.
fn check_op(op: u8, w: u16, xs: []u64) {
    let mut tm = Terms::new();
    let t = fterm(&mut tm, op, w, xs, w, false);
    let v = host(op, w, xs);
    if !bits_give(&mut tm, t, w, false, true, v) {
        let mut msg = format("float op {} of width {} over", op, w);
        for j in 0..xs.len() {
            msg.format_into(" {:x}", xs[j]);
        }
        msg.format_into(": host {:x}", v);
        assert(false, msg.as_str());
    }
}

// A value of width `w`: an edge, or random bits, or near `a` (same exponent, so sums cancel).
const fn pick_value(r: &mut Rng, w: u16, a: u64) u64 {
    let x = r.next();
    let k = x % 4;
    if k == 0 {
        return if w == 32 {
            F32_EDGES[(x >> 8) as usize % 22usize]
        } else {
            F64_EDGES[(x >> 8) as usize % 18usize]
        };
    }
    let (em, fm) = fmask(w);
    if k == 1 {
        return a ^ fsign(w) ^ x >> 20 & fm >> 6;
    }
    // Random bits; or (k 3) an exponent within that of 1 and its neighbors', whose sums keep their bits.
    let v = r.next() & pick(w == 32, 0xFFFFFFFFu64, u64::MAX);
    let near = pick(w == 32, 0x3F800000u64, 0x3FF0000000000000u64);
    return pick(k == 2, v, v & ~em | near);
}

// Edge value `i` of width `w`.
const fn edge(w: u16, i: usize) u64 {
    return if w == 32 {
        F32_EDGES[i]
    } else {
        F64_EDGES[i]
    };
}

// `f` rounded to an integral value, halves to even.
const fn round_even(f: f64) f64 {
    let r = f.round();
    return pick((f - f.trunc()).abs() == 0.5, 2.0 * (f / 2.0).round(), r);
}

@test
fn float_circuits_match_the_host() {
    for wi in 0..2 {
        let w: u16 = pick(wi == 0, 32u16, 64u16);
        let n = pick(w == 32, 22usize, 18usize);
        for i in 0..n {
            check_op(T_FSQRT, w, [edge(w, i)]);
            for j in 0..n {
                if w == 32 {
                    check_op(T_FREM, w, [edge(w, i), edge(w, j)]);
                }
                check_op(T_FADD, w, [edge(w, i), edge(w, j)]);
                check_op(T_FMUL, w, [edge(w, i), edge(w, j)]);
                check_op(T_FDIV, w, [edge(w, i), edge(w, j)]);
            }
        }
        let mut r = Rng { s: 0x5EED + w as u64 };
        for _k in 0..pick(w == 32, 80, 40) {
            let a = pick_value(&mut r, w, 0);
            let b = pick_value(&mut r, w, a);
            let c = pick_value(&mut r, w, a);
            check_op(T_FADD, w, [a, b]);
            check_op(T_FMUL, w, [a, b]);
            check_op(T_FDIV, w, [a, b]);
            check_op(T_FSQRT, w, [a]);
            if w == 32 {
                check_op(T_FREM, w, [a, b]);
            }
            check_op(T_FFMA, w, [a, b, c]);
            check_op(T_FFMA, w, [a, c, b]);
        }
    }
}

// Float `x` of width `w` as integer type (`tw`, `tsg`) by the host's `as`, two's complement.
const fn host_ftoi(w: u16, x0: u64, tw: u16, tsg: bool) u64 {
    let x = pick(w == 32, f32::from_bits(x0 as u32), f64::from_bits(x0));
    return if tw == 8 && !tsg {
        x as u8
    } else if tw == 16 {
        (x as i16) as u64
    } else if tw == 32 {
        (x as i32) as u64
    } else if tsg {
        (x as i64) as u64
    } else {
        x as u64
    };
}

// Integer `v` of type (`iw`, `isg`) as a float of width `w` by the host's `as`.
const fn host_itof(v: u64, iw: u16, isg: bool, w: u16) u64 {
    let s = if iw == 32 && isg {
        (v as i32) as i64
    } else {
        v as i64
    };
    if w == 32 {
        return pick(isg, s as f32, v as f32).to_bits();
    }
    return pick(isg, s as f64, v as f64).to_bits();
}

const fn host_cmp(op: u8, w: u16, a: u64, b: u64) bool {
    let (x, y) = if w == 32 {
        (f32::from_bits(a as u32) as f64, f32::from_bits(b as u32) as f64)
    } else {
        (f64::from_bits(a), f64::from_bits(b))
    };
    return if op == T_FLT {
        x < y
    } else if op == T_FLE {
        x <= y
    } else {
        x == y
    };
}

@test
fn float_conversions_and_comparisons_match_the_host() {
    let tws: [u16; 5] = [8, 16, 32, 64, 64];
    let tsgs: [bool; 5] = [false, true, true, true, false];
    let mut r = Rng { s: 0xF10A7 };
    for wi in 0..2 {
        let w: u16 = pick(wi == 0, 32u16, 64u16);
        let n = pick(w == 32, 22usize, 18usize);
        for k in 0..n + 30 {
            let a = if k < n {
                edge(w, k)
            } else {
                pick_value(&mut r, w, 0)
            };
            for j in 0..5 {
                let mut tm = Terms::new();
                let t = fterm(&mut tm, T_FTOI, w, [a], tws[j], tsgs[j]);
                let v = host_ftoi(w, a, tws[j], tsgs[j]);
                if !bits_give(&mut tm, t, tws[j], tsgs[j], false, v) {
                    assert(false, format("{:x} of width {} as ({}, {}): host {:x}", a, w, tws[j], tsgs[j], v).as_str());
                }
            }
            let mut tm = Terms::new();
            let ow: u16 = 96 - w;
            let t = fterm(&mut tm, T_FCVT, w, [a], ow, false);
            let v: u64 = if w == 32 {
                (f32::from_bits(a as u32) as f64).to_bits()
            } else {
                (f64::from_bits(a) as f32).to_bits()
            };
            if !bits_give(&mut tm, t, ow, false, true, v) {
                assert(false, format("{:x} of width {} converted: host {:x}", a, w, v).as_str());
            }
            for j in 0..n {
                let b = edge(w, j);
                for op in T_FLT..T_FEQ + 1 {
                    let mut tc = Terms::new();
                    let x = tc.int(u64_val(a), w, false);
                    let y = tc.int(u64_val(b), w, false);
                    let c = tc.make_k(op, x, y, W_BOOL, false, u64_val(hfd(w)));
                    let want = host_cmp(op, w, a, b);
                    let mut ls = Vector::<u64>::new();
                    ls.push(tlit(c, SEL_ATOM, !want));
                    let mut ls_sat = Vector::<u64>::new();
                    ls_sat.push(tlit(c, SEL_ATOM, want));
                    if bits_answer(&tc, &ls) != 1 || bits_answer(&tc, &ls_sat) != 0 {
                        assert(false, format("comparison {} of {:x} and {:x} of width {}", op, a, b, w).as_str());
                    }
                }
            }
            // Rounding to integral values, by each mode.
            for md in 0..5u16 {
                let mut tr = Terms::new();
                let x = tr.int(u64_val(a), w, false);
                let t = tr.make_k(T_FRINT, x, 0, w, false, u64_val(hfd(w) | md as u64 << 32));
                let f = pick(w == 32, f32::from_bits(a as u32), f64::from_bits(a));
                let g = if md == FR_ROUND {
                    f.round()
                } else if md == FR_FLOOR {
                    f.floor()
                } else if md == FR_CEIL {
                    f.ceil()
                } else if md == FR_TRUNC {
                    f.trunc()
                } else {
                    round_even(f)
                };
                let hv: u64 = pick(w == 32, (g as f32).to_bits(), g.to_bits());
                if !bits_give(&mut tr, t, w, false, true, hv) {
                    assert(false, format("{:x} of width {} rounded by mode {}: host {:x}", a, w, md, hv).as_str());
                }
            }
        }
        // Halves and values near them, which each mode rounds its own way.
        for k in 0..64 {
            let v = (k as f64 - 32.0) * 0.25 + pick(k % 5 == 0, 1e-9, 0.0);
            for md in 0..5u16 {
                let a = pick(w == 32, (v as f32).to_bits(), v.to_bits());
                let mut tr = Terms::new();
                let x = tr.int(u64_val(a), w, false);
                let t = tr.make_k(T_FRINT, x, 0, w, false, u64_val(hfd(w) | md as u64 << 32));
                let f = pick(w == 32, f32::from_bits(a as u32), f64::from_bits(a));
                let g = if md == FR_ROUND {
                    f.round()
                } else if md == FR_FLOOR {
                    f.floor()
                } else if md == FR_CEIL {
                    f.ceil()
                } else if md == FR_TRUNC {
                    f.trunc()
                } else {
                    round_even(f)
                };
                let hv: u64 = pick(w == 32, (g as f32).to_bits(), g.to_bits());
                if !bits_give(&mut tr, t, w, false, true, hv) {
                    assert(false, format("{} of width {} rounded by mode {}: host {:x}", v, w, md, hv).as_str());
                }
            }
        }
        // Integers into floats: i32, i64 and u64 values, small, rounded and at the ends.
        for k in 0..80 {
            let v0 = r.next();
            let v = pick(k % 3 == 0, v0 >> (v0 & 63), pick(k % 3 == 1, v0 | 0x8000000000000000u64, v0));
            let iws: [u16; 3] = [32, 64, 64];
            let isgs: [bool; 3] = [true, true, false];
            for j in 0..3 {
                let x = pick(iws[j] == 32, v & 0xFFFFFFFF, v);
                let mut tm = Terms::new();
                let kx = if isgs[j] {
                    wide(pick(iws[j] == 32, (x as u32) as i32, x as i64))
                } else {
                    u64_val(x)
                };
                let it = tm.int(kx, iws[j], isgs[j]);
                let t = tm.make_k(T_ITOF, it, 0, w, false, u64_val(hfd(w)));
                let hv = host_itof(x, iws[j], isgs[j], w);
                if !bits_give(&mut tm, t, w, false, true, hv) {
                    assert(false, format("{:x} of ({}, {}) as width {}: host {:x}", x, iws[j], isgs[j], w, hv).as_str());
                }
            }
        }
    }
}

// The circuits over unknown operands (their clauses, not their folding): each operand an unknown equal
// to a value.
@test
fn float_circuits_over_unknowns() {
    let cases: [(u8, u16, u64, u64, u64); 9] = [
        (T_FADD, 32, 0x3F800001, 0xBF800000, 0),
        (T_FADD, 32, 0x00000003, 0x80000001, 0),
        (T_FMUL, 32, 0x3FC00000, 0x7F000000, 0),
        (T_FMUL, 32, 0x00800001, 0x3F000000, 0),
        (T_FDIV, 32, 0x3F800000, 0x40400000, 0),
        (T_FSQRT, 32, 0x40000000, 0, 0),
        (T_FFMA, 32, 0x3F800001, 0x3F7FFFFF, 0xBF800000),
        (T_FADD, 64, 0x3FF0000000000001, 0xBFF0000000000000, 0),
        (T_FDIV, 64, 0x3FF0000000000000, 0x4008000000000000, 0),
    ];
    for i in 0..9 {
        let (op, w, a, b, c) = cases[i];
        let xs: [u64; 3] = [a, b, c];
        let mut tm = Terms::new();
        let mut ls = Vector::<u64>::new();
        let mut vs = Vector::<u32>::new();
        let n = pick(op == T_FSQRT, 1usize, pick(op == T_FFMA, 3usize, 2usize));
        for j in 0..n {
            let x = tm.var(w, false);
            let k = tm.int(u64_val(xs[j]), w, false);
            let e = tm.cmp(T_EQ, x, k);
            ls.push(tlit(e, SEL_ATOM, true));
            vs.push(x);
        }
        let t = if op == T_FFMA {
            tm.ffma(&vs, w, hfd(w))
        } else if op == T_FSQRT {
            tm.fconv(T_FSQRT, vs[0], w, false, hfd(w))
        } else {
            tm.farith(op, vs[0], vs[1], w, hfd(w))
        };
        let v = host(op, w, [a, b, c]);
        let k = tm.int(u64_val(v), w, false);
        let e = tm.cmp(T_EQ, t, k);
        ls.push(tlit(e, SEL_ATOM, false));
        assert_eq(bits_answer(&tm, &ls), 1);
        // And the value has a model: the hypotheses do not contradict.
        let _ = ls.pop();
        ls.push(tlit(e, SEL_ATOM, true));
        assert_eq(bits_answer(&tm, &ls), 0);
    }
}

// ---- `Float<E, F, FAMILY>` against std's implementation ------------------------------------------------

// The format code of `Float<E, F, FAMILY>`.
const fn soft_fd(f: usize, fo: bool) u64 {
    return f as u64 | pick(fo, FD_FINITE, 0u64);
}

// Whether encoding `v` of width `w`, format `fd`, is a NaN.
const fn soft_nan(v: u64, w: u16, fd: u64) bool {
    let m = fd & 0xFFFF;
    let mg = (1u64 << (w - 1) as u64) - 1;
    let ef = mg >> m << m;
    let a = v & mg;
    return pick((fd & FD_FINITE) != 0, a == mg, (a & ef) == ef && (a & ~ef) != 0);
}

// Whether the bits give float term `t` (width `w`, format `fd`) the encoding `v`, or any NaN for a NaN `v`:
// they refute every other value, and the facts of the operations (`Blaster::float_lemmas`) leave it.
fn soft_give(tm: &mut Terms, t: u32, w: u16, fd: u64, v: u64) bool {
    let e = soft_is(tm, t, w, fd, v);
    let mut ls = Vector::<u64>::new();
    ls.push(tlit(e, SEL_ATOM, false));
    let mut yes = Vector::<u64>::new();
    yes.push(tlit(e, SEL_ATOM, true));
    return bits_answer(tm, &ls) == 1 && bits_answer(tm, &yes) == 0;
}

// The formula that float term `t` (width `w`, format `fd`) is `v`, or a NaN for a NaN `v`.
fn soft_is(tm: &mut Terms, t: u32, w: u16, fd: u64, v: u64) u32 {
    let e = if soft_nan(v, w, fd) {
        let m = fd & 0xFFFF;
        let mg = (1u64 << (w - 1) as u64) - 1;
        let ef = mg >> m << m;
        let mk = tm.int(u64_val(mg), w, false);
        let a = tm.arith(T_BAND, t, mk, w, false);
        if (fd & FD_FINITE) != 0 {
            tm.cmp(T_EQ, a, mk)
        } else {
            let ek = tm.int(u64_val(ef), w, false);
            tm.cmp(T_LT, ek, a)
        }
    } else {
        let c = tm.int(u64_val(v), w, false);
        tm.cmp(T_EQ, t, c)
    };
    return e;
}

// Float operation `op` of format (`w`, `fd`) over constant encodings `xs`, past the folding; `md` the
// rounding mode of T_FRINT.
fn soft_term(tm: &mut Terms, op: u8, w: u16, fd: u64, xs: []u64, md: u16) u32 {
    let mut ks = Vector::<u32>::new();
    for j in 0..xs.len() {
        ks.push(tm.int(u64_val(xs[j]), w, false));
    }
    let k = u64_val(fd | pick(op == T_FRINT, md as u64 << 32, 0u64));
    if op == T_FFMA {
        let a = tm.args.len() as u32;
        tm.args.extend_copy(&ks);
        return tm.make_k(op, a, 3, w, false, k);
    }
    return tm.make_k(
        op,
        ks[0],
        pick(xs.len() > 1, ks[pick(xs.len() > 1, 1usize, 0)], 0u32),
        pick(op >= T_FLT && op <= T_FEQ, W_BOOL, w),
        false,
        k,
    );
}

// std's `Float<E, F, FAMILY>` of encoding `v`.
const fn sf<const E: usize, const F: usize, const FAM: FloatFamily>(v: u64) Float<E, F, FAM> {
    return Float::<E, F, FAM>::from_raw(UInt::<{1 + E + F}>::from_u64(v));
}

// std's result of float operation `op` (mode `md` for T_FRINT) over encodings `xs`: its encoding, or (a
// comparison) 0 or 1.
fn soft_host<const E: usize, const F: usize, const FAM: FloatFamily>(op: u8, xs: []u64, md: u16) u64 {
    let x = sf::<E, F, FAM>(xs[0]);
    let y = sf::<E, F, FAM>(xs[pick(xs.len() > 1, 1usize, 0)]);
    let z = sf::<E, F, FAM>(xs[pick(xs.len() > 2, 2usize, 0)]);
    if op == T_FLT || op == T_FLE || op == T_FEQ {
        return pick(op == T_FLT, x.ieee_lt(&y), pick(op == T_FLE, x.ieee_le(&y), x.ieee_eq(&y))) as u64;
    }
    let r = if op == T_FADD {
        x.add(&y)
    } else if op == T_FMUL {
        x.mul(&y)
    } else if op == T_FDIV {
        x.div(&y)
    } else if op == T_FREM {
        x.rem(&y)
    } else if op == T_FSQRT {
        x.sqrt()
    } else if op == T_FFMA {
        x.fma(&y, &z)
    } else if md == FR_TRUNC {
        x.trunc()
    } else if md == FR_FLOOR {
        x.floor()
    } else if md == FR_CEIL {
        x.ceil()
    } else if md == FR_ROUND {
        x.round()
    } else {
        x.round_ties_even()
    };
    return r.to_raw().to_u64();
}

// The circuit of `op` over `xs` gives std's result; a failure names the format, the operation and the
// operands.
fn soft_case<const E: usize, const F: usize, const FAM: FloatFamily>(fo: bool, op: u8, xs: []u64, md: u16) {
    let w = (1 + E + F) as u16;
    let fd = soft_fd(F, fo);
    let mut tm = Terms::new();
    let t = soft_term(&mut tm, op, w, fd, xs, md);
    let v = soft_host::<E, F, FAM>(op, xs, md);
    let ok = if op >= T_FLT && op <= T_FEQ {
        let mut ls = Vector::<u64>::new();
        ls.push(tlit(t, SEL_ATOM, v == 0));
        let mut ls_sat = Vector::<u64>::new();
        ls_sat.push(tlit(t, SEL_ATOM, v != 0));
        bits_answer(&tm, &ls) == 1 && bits_answer(&tm, &ls_sat) == 0
    } else {
        soft_give(&mut tm, t, w, fd, v)
    };
    if !ok {
        let mut msg = format("Float<{}, {}> (finite only {}) op {} mode {} over", E, F, fo, op, md);
        for j in 0..xs.len() {
            msg.format_into(" {:x}", xs[j]);
        }
        msg.format_into(": std {:x}", v);
        assert(false, msg.as_str());
    }
}

// Key bit patterns of `Float<E, F, FAM>` (zeros, subnormals, normal bounds, 1.0, inf/NaN) so
// representative pair matrices hit every IEEE corner without testing all 4096 pairs.
fn soft_edges(e: usize, f: usize, fo: bool) Vector<u64> {
    let w = 1 + e + f;
    let sign = 1u64 << (w - 1) as u64;
    let emax = (1u64 << e as u64) - 1;
    let fmax = (1u64 << f as u64) - 1;
    let bias = (1u64 << (e - 1) as u64) - 1;
    let mut v = Vector::<u64>::new();
    let mag: [u64; 8] = [
        0,
        1,
        fmax,
        1u64 << f as u64,
        bias << f as u64,
        emax - 1 << f as u64 | fmax,
        emax << f as u64,
        emax << f as u64 | 1u64 << (f - 1) as u64,
    ];
    let limit = pick(fo, 6usize, 8usize);
    for i in 0..limit {
        v.push(mag[i]);
        v.push(mag[i] | sign);
    }
    if fo {
        v.push(emax << f as u64 | fmax);
    }
    return v;
}

// Each operation of `Float<E, F, FAM>`: edge-product pairs plus `n` random ones, besides unary cases.
fn soft_ops<const E: usize, const F: usize, const FAM: FloatFamily>(fo: bool, edges: bool, n: usize, seed: u64) {
    let w = 1 + E + F;
    let mask = pick(w == 64, u64::MAX, (1u64 << w as u64) - 1);
    let mut r = Rng { s: seed };
    let unary = pick(w <= 8, 1usize << w, n);
    for i in 0..unary {
        let a = pick(w <= 8, i as u64, r.next() & mask);
        soft_case::<E, F, FAM>(fo, T_FSQRT, [a], 0);
        for md in 0..5u16 {
            soft_case::<E, F, FAM>(fo, T_FRINT, [a], md);
        }
    }
    let ops: [u8; 8] = [T_FADD, T_FMUL, T_FDIV, T_FREM, T_FLT, T_FLE, T_FEQ, T_FFMA];
    if edges {
        let es = soft_edges(E, F, fo);
        for i in 0..es.len() {
            for j in 0..es.len() {
                let c = es[(i + j) % es.len()];
                for k in 0..8 {
                    soft_case::<E, F, FAM>(fo, ops[k], [es[i], es[j], c], 0);
                }
            }
        }
    }
    for _i in 0..n {
        let a = r.next() & mask;
        let b = r.next() & mask;
        let c = r.next() & mask;
        for j in 0..8 {
            soft_case::<E, F, FAM>(fo, ops[j], [a, b, c], 0);
        }
    }
}

@test
fn soft_float_circuits_match_std() {
    soft_ops::<3, 2, IEEE>(false, true, 250, 2);
    soft_ops::<2, 3, IEEE>(false, false, 150, 1);
    soft_ops::<4, 3, FINITE_ONLY>(true, true, 150, 3);
    soft_ops::<4, 3, IEEE>(false, false, 150, 4);
    soft_ops::<5, 2, IEEE>(false, false, 150, 5);
    soft_ops::<5, 10, IEEE>(false, false, 100, 6);
    soft_ops::<8, 7, IEEE>(false, false, 100, 7);
}

// `Float<E, F, FAM>` encoding `a` converted to `Float<E2, F2, FAM2>` (std's `convert`), to and from `f32`,
// and from the 16-bit integer of its low bits, against the circuits.
fn soft_cvt<
    const E: usize,
    const F: usize,
    const FAM: FloatFamily,
    const E2: usize,
    const F2: usize,
    const FAM2: FloatFamily
>(fo: bool, fo2: bool, a: u64) {
    let w = (1 + E + F) as u16;
    let w2 = (1 + E2 + F2) as u16;
    let fd = soft_fd(F, fo);
    let fd2 = soft_fd(F2, fo2);
    let x = sf::<E, F, FAM>(a);
    let v = a | a << 16 | a << 32;
    let fv = f32::from_bits(v as u32);
    let iv = ((v as u16) as i16) as i64;
    let ix = Int::<16>::from_i64(iv);
    let cases: [(u8, u16, u64, u16, u64, u64, u64, bool); 4] = [
        (T_FCVT, w, fd, w2, fd2, a, Float::<E2, F2, FAM2>::convert(&x).to_raw().to_u64(), false),
        (T_FCVT, w, fd, 32, FD32, a, f32_bits(x.to_f32()) as u64, false),
        (T_FCVT, 32, FD32, w, fd, v & 0xFFFFFFFF, Float::<E, F, FAM>::from_f32(fv).to_raw().to_u64(), false),
        (T_ITOF, 16, 0, w, fd, iv as u64, Float::<E, F, FAM>::from_int(&ix).to_raw().to_u64(), true),
    ];
    for i in 0..4 {
        let (op, sw, sfd, rw, rfd, src, want, int) = cases[i];
        let mut tm = Terms::new();
        let s = if int {
            tm.int(wide(src as i64), sw, true)
        } else {
            tm.int(u64_val(src), sw, false)
        };
        let k = pick(op == T_FCVT, rfd | sfd << 32, rfd);
        let t = tm.make_k(op, s, 0, rw, false, u64_val(k));
        if !soft_give(&mut tm, t, rw, rfd, want) {
            assert(
                false,
                format("Float<{}, {}> ({}) case {} of {:x} into width {}: std {:x}", E, F, fo, i, src, rw, want).as_str(),
            );
        }
    }
}

// Each encoding of a format of up to 10 bits, else `n` random ones, converted to another format.
fn soft_cvts<
    const E: usize,
    const F: usize,
    const FAM: FloatFamily,
    const E2: usize,
    const F2: usize,
    const FAM2: FloatFamily
>(fo: bool, fo2: bool, n: usize, seed: u64) {
    let w = 1 + E + F;
    let mut r = Rng { s: seed };
    let m = pick(w <= 10, 1usize << w, n);
    for i in 0..m {
        let a = pick(w <= 10, i as u64, r.next() & (1u64 << w as u64) - 1);
        soft_cvt::<E, F, FAM, E2, F2, FAM2>(fo, fo2, a);
    }
}

@test
fn soft_float_conversions_match_std() {
    soft_cvts::<2, 3, IEEE, 3, 4, IEEE>(false, false, 0, 1);
    soft_cvts::<3, 4, IEEE, 2, 3, IEEE>(false, false, 0, 2);
    soft_cvts::<4, 3, FINITE_ONLY, 5, 2, IEEE>(true, false, 0, 3);
    soft_cvts::<5, 2, IEEE, 4, 3, FINITE_ONLY>(false, true, 0, 4);
    soft_cvts::<4, 3, IEEE, 4, 3, FINITE_ONLY>(false, true, 0, 5);
    soft_cvts::<5, 10, IEEE, 8, 7, IEEE>(false, false, 300, 6);
    soft_cvts::<8, 7, IEEE, 5, 10, IEEE>(false, false, 300, 7);
}

// Two operations `op` of `Float<E, F, FAM>` (mode `md` for T_FRINT, T_FKEY the total order key) over
// encodings `xs` and `ys` in one encoding, each its std value: the facts of a pair
// (`Blaster::pair_lemmas`) leave the true values.
fn soft_pair<const E: usize, const F: usize, const FAM: FloatFamily>(fo: bool, op: u8, md: u16, xs: []u64, ys: []u64) {
    let w = (1 + E + F) as u16;
    let fd = soft_fd(F, fo);
    let mut tm = Terms::new();
    let mut ls = Vector::<u64>::new();
    for (vs, j) in [(xs, 0u32), (ys, 1u32)] {
        let (t, rw, v) = if op == T_FKEY {
            let k = tm.int(u64_val(vs[0]), w, false);
            let t = tm.make_k(op, k, 0, w, false, u64_val(fd));
            (t, w, Terms::key_of(u64_val(vs[0]), w).limb(0))
        } else {
            (soft_term(&mut tm, op, w, fd, vs, md), w, soft_host::<E, F, FAM>(op, vs, md))
        };
        let e = if op == T_FKEY {
            let c = tm.int(u64_val(v), rw, false);
            tm.cmp(T_EQ, t, c)
        } else {
            soft_is(&mut tm, t, rw, fd, v)
        };
        ls.push(tlit(e, SEL_ATOM, true));
        let _ = j;
    }
    if bits_answer(&tm, &ls) != 0 {
        assert(
            false,
            format(
                "Float<{}, {}> ({}) pair of op {} mode {} over {:x} {:x} and {:x} {:x}",
                E,
                F,
                fo,
                op,
                md,
                xs[0],
                xs[1],
                ys[0],
                ys[1],
            ).as_str(),
        );
    }
}

// `n` random pairs of each operation, a shared operand in half of them.
fn soft_pairs<const E: usize, const F: usize, const FAM: FloatFamily>(fo: bool, n: usize, seed: u64) {
    let w = 1 + E + F;
    let mask = (1u64 << w as u64) - 1;
    let mut r = Rng { s: seed };
    let ops: [u8; 6] = [T_FADD, T_FMUL, T_FDIV, T_FSQRT, T_FRINT, T_FKEY];
    for _i in 0..n {
        let a = r.next() & mask;
        let b = r.next() & mask;
        let c = r.next() & mask;
        let d = r.next() & mask;
        let shared = (r.next() & 1) == 0;
        let (c1, d1) = pick(shared, (a, d), (c, d));
        for j in 0..6 {
            let md = pick(ops[j] == T_FRINT, (r.next() % 5) as u16, 0u16);
            if ops[j] == T_FSQRT || ops[j] == T_FRINT || ops[j] == T_FKEY {
                soft_pair::<E, F, FAM>(fo, ops[j], md, [a, b], [c, d]);
            } else {
                soft_pair::<E, F, FAM>(fo, ops[j], md, [a, b], [c1, d1]);
                soft_pair::<E, F, FAM>(fo, ops[j], md, [a, b], [d1, c1]);
            }
        }
    }
}

@test
fn float_facts_keep_the_true_values() {
    soft_pairs::<3, 2, IEEE>(false, 200, 11);
    soft_pairs::<4, 3, FINITE_ONLY>(true, 150, 12);
    soft_pairs::<5, 10, IEEE>(false, 80, 13);
    soft_pairs::<8, 23, IEEE>(false, 50, 14);

    // Positive UNSAT refutations proving `Blaster::pair_lemmas` actually enforce monotonicity:
    // if `pair_lemmas` emitted no clauses, these symbolic assertions would stay SAT and fail.
    let fd = hfd(32);
    let mut tm = Terms::new();
    let a = tm.var(32, false);
    let b = tm.var(32, false);
    let c = tm.var(32, false);
    let d = tm.var(32, false);
    let t = tm.farith(T_FADD, a, b, 32, fd);
    let u = tm.farith(T_FADD, c, d, 32, fd);
    let mut ls = Vector::<u64>::new();
    ls.push(tlit(tm.fcmp(T_FLE, a, c, fd), SEL_ATOM, true));
    ls.push(tlit(tm.fcmp(T_FLE, b, d, fd), SEL_ATOM, true));
    ls.push(tlit(tm.fcmp(T_FEQ, t, t, fd), SEL_ATOM, true));
    ls.push(tlit(tm.fcmp(T_FEQ, u, u, fd), SEL_ATOM, true));
    let tu_le = tm.fcmp(T_FLE, t, u, fd);
    ls.push(tlit(tu_le, SEL_ATOM, false));
    assert_eq(bits_answer(&tm, &ls), 1);
    ls.set(4, tlit(tu_le, SEL_ATOM, true));
    assert_eq(bits_answer(&tm, &ls), 0);

    let mut ts = Terms::new();
    let sx = ts.var(32, false);
    let sy = ts.var(32, false);
    let st = ts.fconv(T_FSQRT, sx, 32, false, fd);
    let su = ts.fconv(T_FSQRT, sy, 32, false, fd);
    let mut sls = Vector::<u64>::new();
    sls.push(tlit(ts.fcmp(T_FLE, sx, sy, fd), SEL_ATOM, true));
    sls.push(tlit(ts.fcmp(T_FEQ, st, st, fd), SEL_ATOM, true));
    sls.push(tlit(ts.fcmp(T_FEQ, su, su, fd), SEL_ATOM, true));
    let sle = ts.fcmp(T_FLE, st, su, fd);
    sls.push(tlit(sle, SEL_ATOM, false));
    assert_eq(bits_answer(&ts, &sls), 1);
    sls.set(3, tlit(sle, SEL_ATOM, true));
    assert_eq(bits_answer(&ts, &sls), 0);
}

// Operands in boxes the encoding compares them with, at a point inside: the bounds the facts give the
// result (`Blaster::box_lemmas`) leave its true value.
fn box_case(w: u16, op: u8, lo: [u64; 2], hi: [u64; 2], pt: [u64; 2]) {
    let fd = hfd(w);
    let mut tm = Terms::new();
    let mut ls = Vector::<u64>::new();
    let mut vs = Vector::<u32>::new();
    for j in 0..2 {
        let v = tm.var(w, false);
        let l = tm.int(u64_val(lo[j]), w, false);
        let h = tm.int(u64_val(hi[j]), w, false);
        let p = tm.int(u64_val(pt[j]), w, false);
        ls.push(tlit(tm.fcmp(T_FLE, l, v, fd), SEL_ATOM, true));
        ls.push(tlit(tm.fcmp(T_FLE, v, h, fd), SEL_ATOM, true));
        ls.push(tlit(tm.cmp(T_EQ, v, p), SEL_ATOM, true));
        vs.push(v);
    }
    let t = if op == T_FSQRT {
        tm.fconv(T_FSQRT, vs[0], w, false, fd)
    } else if op == T_FADD + 100 {
        let nb = tm.fneg(vs[1], w);
        tm.farith(T_FADD, vs[0], nb, w, fd)
    } else {
        tm.farith(op, vs[0], vs[1], w, fd)
    };
    let v = if op == T_FADD + 100 {
        host(T_FADD, w, [pt[0], pt[1] ^ fsign(w)])
    } else {
        host(op, w, [pt[0], pt[1]])
    };
    let e = soft_is(&mut tm, t, w, fd, v);
    ls.push(tlit(e, SEL_ATOM, true));
    if bits_answer(&tm, &ls) != 0 {
        assert(
            false,
            format(
                "op {} of width {} over [{:x}, {:x}] [{:x}, {:x}] at {:x} {:x}",
                op,
                w,
                lo[0],
                hi[0],
                lo[1],
                hi[1],
                pt[0],
                pt[1],
            ).as_str(),
        );
    }
}

@test
fn float_bounds_keep_the_true_values() {
    let mut r = Rng { s: 0xB0C5 };
    for wi in 0..2 {
        let w: u16 = pick(wi == 0, 32u16, 64u16);
        let ops: [u8; 5] = [T_FADD, T_FMUL, T_FDIV, T_FSQRT, T_FADD + 100];
        for _k in 0..pick(w == 32, 20, 10) {
            // Three values of an operand, sorted: its box and a point inside.
            let mut lo: [u64; 2] = [0, 0];
            let mut hi: [u64; 2] = [0, 0];
            let mut pt: [u64; 2] = [0, 0];
            for j in 0..2 {
                let mut xs: [f64; 3] = [0.0; 3];
                for q in 0..3 {
                    let v = pick_value(&mut r, w, 0);
                    let f = pick(w == 32, f32::from_bits(v as u32), f64::from_bits(v));
                    xs[q] = pick(f.is_nan(), (r.next() % 9) as f64 - 4.0, f);
                }
                for q in 0..2 {
                    for s in 0..2 - q {
                        if xs[s + 1] < xs[s] {
                            let tmp = xs[s];
                            xs[s] = xs[s + 1];
                            xs[s + 1] = tmp;
                        }
                    }
                }
                lo[j] = pick(w == 32, (xs[0] as f32).to_bits(), xs[0].to_bits());
                pt[j] = pick(w == 32, (xs[1] as f32).to_bits(), xs[1].to_bits());
                hi[j] = pick(w == 32, (xs[2] as f32).to_bits(), xs[2].to_bits());
            }
            for i in 0..5 {
                box_case(w, ops[i], lo, hi, pt);
            }
        }
    }

    // Positive UNSAT refutations proving `Blaster::box_lemmas` actually bound symbolic results:
    // if `box_lemmas` emitted no clauses, out-of-box claims would stay SAT and fail.
    let fd = hfd(32);
    let mut tm = Terms::new();
    let x = tm.var(32, false);
    let y = tm.var(32, false);
    let k1 = tm.int(u64_val(0x3F800000), 32, false); // 1.0
    let k2 = tm.int(u64_val(0x40000000), 32, false); // 2.0
    let k3 = tm.int(u64_val(0x40400000), 32, false); // 3.0
    let k4 = tm.int(u64_val(0x40800000), 32, false); // 4.0
    let k6 = tm.int(u64_val(0x40C00000), 32, false); // 6.0
    let sum = tm.farith(T_FADD, x, y, 32, fd);
    let mut ls = Vector::<u64>::new();
    ls.push(tlit(tm.fcmp(T_FLE, k1, x, fd), SEL_ATOM, true));
    ls.push(tlit(tm.fcmp(T_FLE, x, k2, fd), SEL_ATOM, true));
    ls.push(tlit(tm.fcmp(T_FLE, k3, y, fd), SEL_ATOM, true));
    ls.push(tlit(tm.fcmp(T_FLE, y, k4, fd), SEL_ATOM, true));
    let le6 = tm.fcmp(T_FLE, sum, k6, fd);
    ls.push(tlit(le6, SEL_ATOM, false));
    assert_eq(bits_answer(&tm, &ls), 1);
    ls.set(4, tlit(le6, SEL_ATOM, true));
    ls.push(tlit(tm.cmp(T_EQ, x, k1), SEL_ATOM, true));
    ls.push(tlit(tm.cmp(T_EQ, y, k3), SEL_ATOM, true));
    assert_eq(bits_answer(&tm, &ls), 0);

    let mut ts = Terms::new();
    let z = ts.var(32, false);
    let s2 = ts.int(u64_val(0x40000000), 32, false); // 2.0
    let s3 = ts.int(u64_val(0x40400000), 32, false); // 3.0
    let s4 = ts.int(u64_val(0x40800000), 32, false); // 4.0
    let s9 = ts.int(u64_val(0x41100000), 32, false); // 9.0
    let sq = ts.fconv(T_FSQRT, z, 32, false, fd);
    let mut sls = Vector::<u64>::new();
    sls.push(tlit(ts.fcmp(T_FLE, s4, z, fd), SEL_ATOM, true));
    sls.push(tlit(ts.fcmp(T_FLE, z, s9, fd), SEL_ATOM, true));
    let sq_le3 = ts.fcmp(T_FLE, sq, s3, fd);
    sls.push(tlit(sq_le3, SEL_ATOM, false));
    assert_eq(bits_answer(&ts, &sls), 1);
    sls.set(2, tlit(ts.fcmp(T_FLE, s2, sq, fd), SEL_ATOM, false));
    assert_eq(bits_answer(&ts, &sls), 1);
    sls.set(2, tlit(sq_le3, SEL_ATOM, true));
    sls.push(tlit(ts.fcmp(T_FLE, s2, sq, fd), SEL_ATOM, true));
    sls.push(tlit(ts.cmp(T_EQ, z, s4), SEL_ATOM, true));
    assert_eq(bits_answer(&ts, &sls), 0);
}

// `c` where `ok` holds, else an unknown boolean: `(ok && c) || (!ok && u)`.
fn known_if(tm: &mut Terms, ok: u32, c: u32) u32 {
    let u = tm.var(W_BOOL, false);
    let k = tm.and(ok, c);
    let nok = tm.not(ok);
    let o = tm.and(nok, u);
    return tm.or(k, o);
}

// An `f32` comparison `op` of `a` and `b` that is unknown where one is NaN.
fn ordered(tm: &mut Terms, op: u8, a: u32, b: u32) u32 {
    let fd = hfd(32);
    let c = tm.fcmp(op, a, b, fd);
    let na = tm.fcmp(T_FEQ, a, a, fd);
    let nb = tm.fcmp(T_FEQ, b, b, fd);
    let ok = tm.and(na, nb);
    return known_if(tm, ok, c);
}

// A comparison of a choice splits into comparisons of its values, under an unknown boolean that roots no
// cone: `x / 2` or `x * 0.5` for `x` in [0, 1] is at most 0.5 and not NaN. A boolean cast to an integer
// is 1 where it holds.
@test
fn choices_compare_by_their_values() {
    let mut tm = Terms::new();
    let fd = hfd(32);
    let x = tm.var(32, false);
    let zero = tm.int(u64_val(0), 32, false);
    let one = tm.int(u64_val(0x3F800000), 32, false);
    let half = tm.int(u64_val(0x3F000000), 32, false);
    let two = tm.int(u64_val(0x40000000), 32, false);
    let mut hy = Vector::<u32>::new();
    hy.push(tm.fcmp(T_FLE, zero, x, fd));
    hy.push(tm.fcmp(T_FLE, x, one, fd));
    let b = tm.var(W_BOOL, false);
    let e = tm.farith(T_FDIV, x, two, 32, fd);
    let alt = tm.farith(T_FMUL, x, half, 32, fd);
    let r = tm.choose(b, e, alt, 32);
    let le = tm.fcmp(T_FLE, r, half, fd);
    let num = tm.fcmp(T_FEQ, r, r, fd);
    let more = tm.fcmp(T_FLT, half, r, fd);
    for (g, holds) in [(le, true), (num, true), (more, false)] {
        let mut sv = sv0::Solver::new();
        assert(sv.implies(&tm, &hy, g, true) == holds, "a comparison of a choice");
    }
    let lt = tm.fcmp(T_FLT, x, half, fd);
    let c1 = tm.unary(T_CAST, lt, 32, false);
    let k1 = tm.int(u64_val(1), 32, false);
    let is1 = tm.cmp(T_EQ, c1, k1);
    let mut ls = Vector::<u64>::new();
    ls.push(tlit(lt, SEL_ATOM, true));
    ls.push(tlit(is1, SEL_ATOM, false));
    assert(bits_answer(&tm, &ls) == 1, "a true boolean as an integer is 1");
    ls.set(0, tlit(lt, SEL_ATOM, false));
    ls.set(1, tlit(is1, SEL_ATOM, true));
    assert(bits_answer(&tm, &ls) == 1, "a false boolean as an integer is 0");
}

// A boolean call (a spec function's) is an atom of its own: its `a` indexes the argument pool, which may
// be longer than the term table.
@test
fn boolean_calls_are_atoms_to_the_theories() {
    let mut tm = Terms::new();
    let x = tm.var(32, false);
    let k = tm.int(u64_val(7), 32, false);
    let lt = tm.cmp(T_LT, x, k);
    let mut xs = Vector::<u32>::new();
    for _i in 0..256 {
        xs.push(x);
    }
    let _wide = tm.call(1, &xs, 32, false);
    xs.clear();
    xs.push(x);
    let c = tm.call(2, &xs, W_BOOL, false);
    assert(tm.at(c).a as usize >= tm.ts.len(), "the call's arguments lie past the terms");
    let g = tm.or(c, lt);
    let mut hy = Vector::<u32>::new();
    hy.push(tm.not(c));
    let mut sv = sv0::Solver::new();
    assert(!sv.implies(&tm, &hy, g, true), "x < 7 does not follow");
    let k3 = tm.int(u64_val(3), 32, false);
    hy.push(tm.cmp(T_LT, x, k3));
    let mut sv2 = sv0::Solver::new();
    assert(sv2.implies(&tm, &hy, g, true), "x < 3 gives x < 7");
}

// The skeleton may take the side of a hypothesis that the theories refute apart from the goal ("`top` is
// NaN" against `top.is_finite()`): the literals outside the goal's cone refute it, and `r` in (0, top)
// with `top` below 1000 then fits a `u32`.
@test
fn literals_apart_from_the_goal_refute_a_side() {
    let mut tm = Terms::new();
    let fd = hfd(32);
    let r = tm.var(32, false);
    let top = tm.var(32, false);
    let zero = tm.int(u64_val(0), 32, false);
    let k1000 = tm.int(u64_val(0x447A0000), 32, false);
    let inf = tm.int(u64_val(0x7F800000), 32, false);
    let p32 = tm.int(u64_val(0x4F800000), 32, false);
    let m1 = tm.int(u64_val(0xBF800000), 32, false);
    let mut hy = Vector::<u32>::new();
    let mag = tm.fabs(top, 32);
    hy.push(tm.fcmp(T_FLT, mag, inf, fd));
    hy.push(ordered(&mut tm, T_FLE, zero, top));
    hy.push(ordered(&mut tm, T_FLT, top, k1000));
    hy.push(tm.fcmp(T_FEQ, r, r, fd));
    let ge = ordered(&mut tm, T_FLE, top, r);
    hy.push(tm.not(ge));
    hy.push(ordered(&mut tm, T_FLT, zero, r));
    let nn = tm.fcmp(T_FEQ, r, r, fd);
    let below = tm.fcmp(T_FLT, r, p32, fd);
    let above = tm.fcmp(T_FLT, m1, r, fd);
    let g0 = tm.and(nn, below);
    let g = tm.and(g0, above);
    let mut sv = sv0::Solver::new();
    assert(sv.implies(&tm, &hy, g, true), "r fits");
    let k100 = tm.int(u64_val(0x42C80000), 32, false);
    let small = tm.fcmp(T_FLT, r, k100, fd);
    let mut sv2 = sv0::Solver::new();
    assert(!sv2.implies(&tm, &hy, small, true), "r may be 100 or more");
}

// The value of encoding `c` of the format with 3 exponent and 2 fraction bits, in 256ths; NONE64 for an
// infinity or NaN.
const fn small_val(c: u64) i64 {
    let mag = c & 0x1F;
    let e = mag >> 2;
    if e == 7 {
        return i64::MAX;
    }
    let f = (mag & 3) as i64;
    // Subnormal: f * 2^-4; normal: (4 + f) * 2^(e - 5).
    let v = if e == 0 {
        f * 16
    } else {
        4 + f << (e + 3) as i64
    };
    return pick(c >> 5 != 0, -v, v);
}

// `v` (in 256ths) rounded to nearest, ties to even, in the format of `small_val`: its encoding.
const fn small_round(v: i64) u64 {
    let neg = v < 0;
    let a = pick(neg, -v, v);
    // The largest finite value is 14 (3584); from 15 (half its gap past it) on, infinity.
    if a >= 3840 {
        return pick(neg, 0x3Cu64, 0x1Cu64);
    }
    let mut best: u64 = 0;
    let mut bd = i64::MAX;
    for c in 0..28u64 {
        let d = a - small_val(c);
        let ad = pick(d < 0, -d, d);
        if ad < bd || ad == bd && (c & 1) == 0 {
            bd = ad;
            best = c;
        }
    }
    return best | pick(neg, 0x20u64, 0);
}

// T_FMID is the least (greatest) rounded sum `p' + o` over the reals `p'` that round to `p`, for every
// finite `p` and `o` of a 6-bit format, against every real in 256ths: odd `p` (whose bounds round away)
// and ties included.
@test
fn midpoint_sums_bound_every_rounding() {
    let w: u16 = 6;
    let fd: u64 = 2;
    let mut lo = Vector::<i64>::new();
    let mut hi = Vector::<i64>::new();
    for _k in 0..64 * 64 {
        lo.push(i64::MAX);
        hi.push(i64::MIN);
    }
    for o in 0..64u64 {
        if small_val(o) == i64::MAX {
            continue;
        }
        for q in -3839..3840i64 {
            let p = small_round(q);
            let r = small_val(small_round(q + small_val(o)));
            let r2 = pick(r == i64::MAX, pick(q + small_val(o) < 0, i64::MIN + 1, i64::MAX - 1), r);
            let k = (p * 64 + o) as usize;
            if r2 < lo[k] {
                lo.set(k, r2);
            }
            if r2 > hi[k] {
                hi.set(k, r2);
            }
        }
    }
    let mut tm = Terms::new();
    for p in 0..64u64 {
        if small_val(p) == i64::MAX {
            continue;
        }
        for o in 0..64u64 {
            if small_val(o) == i64::MAX || (o & 0x1F) % 3 != 0 && (p & 0x1F) % 2 == 0 {
                continue;
            }
            let k = (p * 64 + o) as usize;
            let kp = tm.int(u64_val(p), w, false);
            let ko = tm.int(u64_val(o), w, false);
            for up in [false, true] {
                let t = tm.make_k(T_FMID, kp, ko, w, false, u64_val(fd | up as u64 << 32));
                let want = pick(up, hi[k], lo[k]);
                // The rounded value: an infinity past the largest finite value.
                let wc = if want == i64::MAX - 1 {
                    0x1Cu64
                } else if want == i64::MIN + 1 {
                    0x3Cu64
                } else {
                    small_round(want)
                };
                let wk = tm.int(u64_val(wc), w, false);
                let eq = tm.fcmp(T_FEQ, t, wk, fd);
                let mut ls = Vector::<u64>::new();
                ls.push(tlit(eq, SEL_ATOM, false));
                let mut ls_sat = Vector::<u64>::new();
                ls_sat.push(tlit(eq, SEL_ATOM, true));
                let msg = format("p {} o {} up {}: {}", p, o, up, wc);
                assert(bits_answer(&tm, &ls) == 1 && bits_answer(&tm, &ls_sat) == 0, msg.as_str());
            }
        }
    }
}

const fn check_sat_model(cnf: &Cnf, sat: &Sat) bool {
    let ends = cnf.ends_slice();
    let lits = cnf.lits_slice();
    let mut s: usize = 0;
    for j in 0..cnf.ends_len {
        let e = ends[j] as usize;
        let mut ok = false;
        for i in s..e {
            let l = lits[i];
            let v = sat.holds(l >> 1);
            if (l & 1) == 0 && v || (l & 1) != 0 && !v {
                ok = true;
                break;
            }
        }
        if !ok {
            return false;
        }
        s = e;
    }
    return true;
}

fn rand_k_sat(seed: u64, nv: u32, nc: u32, k: u32) Cnf {
    let mut rng = Rng { s: seed };
    let mut c = Cnf::new();
    c.nv = nv + 1;
    let mut ls = Vector::<u32>::new();
    for _ci in 0..nc {
        ls.clear();
        for _j in 0..k {
            let mut v = (rng.next() % nv as u64) as u32 + 1;
            let mut tries: u32 = 0;
            while tries < 16 {
                let mut dup = false;
                for m in 0..ls.len() {
                    if ls[m] >> 1 == v {
                        dup = true;
                        break;
                    }
                }
                if !dup {
                    break;
                }
                v = (rng.next() % nv as u64) as u32 + 1;
                tries += 1;
            }
            let neg = (rng.next() & 1) != 0;
            ls.push(lit(v, neg));
        }
        clause(&mut c, &ls);
    }
    return c;
}

fn long_watch_cnf(seed: u64, nv: u32, nc: u32, min_k: u32, max_k: u32) Cnf {
    let mut rng = Rng { s: seed };
    let mut c = Cnf::new();
    c.nv = nv + 1;
    let mut ls = Vector::<u32>::new();
    let span = (max_k - min_k + 1) as u64;
    for _ci in 0..nc {
        ls.clear();
        let k = min_k + (rng.next() % span) as u32;
        for _j in 0..k {
            let v = (rng.next() % nv as u64) as u32 + 1;
            let neg = (rng.next() & 1) != 0;
            ls.push(lit(v, neg));
        }
        clause(&mut c, &ls);
    }
    return c;
}

// Crafted CNF where literal `not x1` has > 40 watched clauses (lengths 2..16), some satisfied,
// some moving, and a conflict mid-list, forcing conflict compaction + backtrack + re-propagation.
fn mid_list_conflict_cnf() Cnf {
    let mut c = Cnf::new();
    c.nv = 40;
    let mut ls = Vector::<u32>::new();
    // Satisfied clauses watching `not x1` (blocker `x2` which is unit true) and moving clauses.
    c.push_unit(lit(2, false));
    for k in 0u32..24 {
        ls.clear();
        ls.push(lit(1, true));
        ls.push(lit(2, false));
        for j in 0u32..6 {
            ls.push(lit(3 + (k + j) % 20, (j & 1) != 0));
        }
        clause(&mut c, &ls);
    }
    // Moving long clauses (length 12) watching `not x1` and `not x2`.
    for k in 0u32..10 {
        ls.clear();
        ls.push(lit(1, true));
        ls.push(lit(2, true));
        for j in 0u32..10 {
            ls.push(lit(10 + (k + j) % 25, (k + j & 1) != 0));
        }
        clause(&mut c, &ls);
    }
    // Binary conflict when `x1` is true and `x2` is true: `not x1 or not x2`.
    clause2(&mut c, lit(1, true), lit(2, true));
    // Trailing clauses after the conflict in `not x1`'s watch list that must not be dropped.
    for k in 0u32..16 {
        ls.clear();
        ls.push(lit(1, true));
        ls.push(lit(3 + k % 8, false));
        for j in 0u32..8 {
            ls.push(lit(12 + (k + j) % 20, false));
        }
        clause(&mut c, &ls);
    }
    // Force x1 = true via a chain of clauses, making the whole formula UNSAT.
    clause2(&mut c, lit(1, false), lit(3, false));
    clause2(&mut c, lit(1, false), lit(3, true));
    return c;
}

@test
fn sat_watch_compaction_and_long_clauses() {
    let mut s = Sat::new();
    let mut lr = Lrat::new();

    // 1. Mid-list conflict compaction on long watch lists (> 40 entries, lengths 2..12).
    let ml = mid_list_conflict_cnf();
    assert_eq(s.solve(&ml, 1000000), SAT_REFUTED);
    assert(lr.check(&ml, &s.proof), "mid-list conflict CNF proof");

    // 2. PHP(6, 5) verified with LRAT.
    let php6 = pigeons(6, 5);
    assert_eq(s.solve(&php6, 4000000), SAT_REFUTED);
    assert(lr.check(&php6, &s.proof), "PHP(6, 5) proof");

    // 3. Reuse Sat across shrinking and growing variable counts + random 3-SAT & long clauses.
    let sizes: [u32; 4] = [60, 12, 80, 20];
    for idx in 0usize..4 {
        let nv = sizes[idx];
        let c = rand_k_sat(1001 + idx as u64 * 97, nv, nv * 4 + nv / 4, 3);
        let r = s.solve(&c, 2000000);
        assert(r != SAT_ABORT, "random 3-SAT finishes");
        if r == SAT_MODEL {
            assert(check_sat_model(&c, &s), "random 3-SAT model");
        } else {
            assert(lr.check(&c, &s.proof), "random 3-SAT proof");
        }
    }

    // 4. Long clauses (length 8..16) with high watch degree, reusing the same Sat.
    for seed in 0u64..6 {
        let c = long_watch_cnf(777 + seed * 31, 24, 360, 8, 16);
        let r = s.solve(&c, 2000000);
        assert(r != SAT_ABORT, "long-clause CNF finishes");
        if r == SAT_MODEL {
            assert(check_sat_model(&c, &s), "long-clause model");
        } else {
            assert(lr.check(&c, &s.proof), "long-clause proof");
        }
    }
}

@test
fn top_level_eq_and_ne_encoding() {
    // Leaf fixed to constant folds downstream arithmetic with zero fresh variables.
    {
        let mut tm = Terms::new();
        let x = tm.var(32, false);
        let k5 = tm.int(wide(5), 32, false);
        let k7 = tm.int(wide(7), 32, false);
        let k35 = tm.int(wide(35), 32, false);
        let eq_x = tm.cmp(T_EQ, x, k5);
        let prod = tm.arith(T_MUL, x, k7, 32, false);
        let eq_p = tm.cmp(T_EQ, prod, k35);
        let mut ls = Vector::<u64>::new();
        ls.push(tlit(eq_x, SEL_ATOM, true));
        ls.push(tlit(eq_p, SEL_ATOM, true));
        let mut kn = Kernel::new();
        assert(kn.blast(&tm, &ls), "blast x == 5 && x * 7 == 35");
        assert_eq(kn.bits().cnf.nv, 1u32);
        let mut s = Sat::new();
        assert_eq(s.solve(&kn.bits().cnf, 10000), SAT_MODEL);
        // Negated `x != 5` also fixes `x` to 5; `x * 7 != 35` then refutes in 0 steps with LRAT.
        let ne_x = tm.cmp(T_NE, k5, x);
        let mut ls2 = Vector::<u64>::new();
        ls2.push(tlit(ne_x, SEL_ATOM, false));
        ls2.push(tlit(eq_p, SEL_ATOM, false));
        assert(kn.blast(&tm, &ls2), "blast !(5 != x) && x * 7 != 35");
        assert_eq(kn.bits().cnf.nv, 1u32);
        assert_eq(s.solve(&kn.bits().cnf, 10000), SAT_REFUTED);
        assert_eq(s.steps, 0u32);
        assert(kn.blast_lemma(&s.proof), "LRAT accepts folded refutation");
    }
    // Boundary values fit; out-of-range constants and conflicting equalities refute in 0 steps.
    {
        let mut tm = Terms::new();
        let u = tm.var(8, false);
        let i = tm.var(8, true);
        let u255 = tm.int(wide(255), 32, false);
        let u300 = tm.int(wide(300), 32, false);
        let m1 = tm.int(wide(-1), 32, true);
        let m128 = tm.int(wide(-128), 32, true);
        let m129 = tm.int(wide(-129), 32, true);
        let p128 = tm.int(wide(128), 32, true);
        let k1 = tm.int(wide(1), 8, false);
        let k2 = tm.int(wide(2), 8, false);
        // Valid boundaries: u8 == 255 and i8 == -128.
        for eq_ok in [tm.cmp(T_EQ, u, u255), tm.cmp(T_EQ, i, m128)] {
            let mut ls = Vector::<u64>::new();
            ls.push(tlit(eq_ok, SEL_ATOM, true));
            let mut kn = Kernel::new();
            assert(kn.blast(&tm, &ls), "in-range constant equality");
            assert_eq(kn.bits().cnf.nv, 1u32);
            let mut s = Sat::new();
            assert_eq(s.solve(&kn.bits().cnf, 1000), SAT_MODEL);
        }
        // Out-of-range: u8 == 300, u8 == -1, i8 == 128, i8 == -129.
        for eq_bad in [tm.cmp(T_EQ, u, u300), tm.cmp(T_EQ, u, m1), tm.cmp(T_EQ, i, p128), tm.cmp(T_EQ, i, m129)] {
            let mut ls = Vector::<u64>::new();
            ls.push(tlit(eq_bad, SEL_ATOM, true));
            let mut kn = Kernel::new();
            assert(kn.blast(&tm, &ls), "out-of-range constant equality");
            let mut s = Sat::new();
            assert_eq(s.solve(&kn.bits().cnf, 1000), SAT_REFUTED);
            assert_eq(s.steps, 0u32);
            assert(kn.blast_lemma(&s.proof), "LRAT accepts out-of-range refutation");
        }
        // Conflicting equalities: u == 1 && u == 2, and chained u == v && u == 1 && v == 2.
        let v = tm.var(8, false);
        let mut conf = Vector::<u64>::new();
        conf.push(tlit(tm.cmp(T_EQ, u, k1), SEL_ATOM, true));
        conf.push(tlit(tm.cmp(T_EQ, u, k2), SEL_ATOM, true));
        let mut kn = Kernel::new();
        assert(kn.blast(&tm, &conf), "conflicting equalities");
        let mut s = Sat::new();
        assert_eq(s.solve(&kn.bits().cnf, 1000), SAT_REFUTED);
        assert_eq(s.steps, 0u32);
        assert(kn.blast_lemma(&s.proof), "LRAT accepts conflicting equalities");
        let mut chain = Vector::<u64>::new();
        chain.push(tlit(tm.cmp(T_EQ, u, v), SEL_ATOM, true));
        chain.push(tlit(tm.cmp(T_EQ, u, k1), SEL_ATOM, true));
        chain.push(tlit(tm.cmp(T_EQ, v, k2), SEL_ATOM, true));
        assert(kn.blast(&tm, &chain), "chained conflicting equalities");
        assert_eq(s.solve(&kn.bits().cnf, 1000), SAT_REFUTED);
        assert_eq(s.steps, 0u32);
        assert(kn.blast_lemma(&s.proof), "LRAT accepts chained conflict");
        // u8 != 300 is a tautology (SAT), u != u is UNSAT in 0 steps.
        let mut taut = Vector::<u64>::new();
        taut.push(tlit(tm.cmp(T_NE, u, u300), SEL_ATOM, true));
        assert(kn.blast(&tm, &taut), "u8 != 300 tautology");
        assert_eq(kn.bits().cnf.ends_len, 1usize);
        assert_eq(s.solve(&kn.bits().cnf, 1000), SAT_MODEL);
        let mut self_ne = Vector::<u64>::new();
        self_ne.push(tlit(tm.cmp(T_NE, u, u), SEL_ATOM, true));
        assert(kn.blast(&tm, &self_ne), "u != u");
        assert_eq(s.solve(&kn.bits().cnf, 1000), SAT_REFUTED);
        assert_eq(s.steps, 0u32);
        assert(kn.blast_lemma(&s.proof), "LRAT accepts u != u");
    }
    // Direct single-clause inequality `x != c` on 64-bit unsigned: 0 auxiliary vars, 1 clause.
    {
        let mut tm = Terms::new();
        let x = tm.var(64, false);
        let y = tm.var(64, false);
        let kc = tm.int(u64_val(0x0123456789ABCDEF), 64, false);
        let mut ls = Vector::<u64>::new();
        ls.push(tlit(tm.cmp(T_NE, x, kc), SEL_ATOM, true));
        let mut kn = Kernel::new();
        assert(kn.blast(&tm, &ls), "64-bit x != c");
        // 1 constant var + 64 leaf vars, 2 clauses: [L_TRUE] and the single 64-lit inequality clause.
        assert_eq(kn.bits().cnf.nv, 65u32);
        assert_eq(kn.bits().cnf.ends_len, 2usize);
        let mut s = Sat::new();
        assert_eq(s.solve(&kn.bits().cnf, 1000), SAT_MODEL);
        // `x == y && x != y` aliases same-type leaves and refutes in 0 steps with LRAT.
        let mut both = Vector::<u64>::new();
        both.push(tlit(tm.cmp(T_EQ, x, y), SEL_ATOM, true));
        both.push(tlit(tm.cmp(T_NE, x, y), SEL_ATOM, true));
        assert(kn.blast(&tm, &both), "x == y && x != y");
        assert_eq(kn.bits().cnf.nv, 65u32);
        assert_eq(kn.bits().cnf.ends_len, 2usize);
        assert_eq(s.solve(&kn.bits().cnf, 100000), SAT_REFUTED);
        assert_eq(s.steps, 0u32);
        assert(kn.blast_lemma(&s.proof), "LRAT accepts x == y && x != y");
    }
    // Non-leaf equality `(x ^ y) == c` emits direct unit clauses instead of an `eqv` chain.
    {
        let mut tm = Terms::new();
        let x = tm.var(16, false);
        let y = tm.var(16, false);
        let xy = tm.arith(T_BXOR, x, y, 16, false);
        let k1 = tm.int(wide(0x5A5A), 16, false);
        let k2 = tm.int(wide(0x5A5B), 16, false);
        let mut ls = Vector::<u64>::new();
        ls.push(tlit(tm.cmp(T_EQ, xy, k1), SEL_ATOM, true));
        assert_eq(bits_answer(&tm, &ls), 0u32);
        ls.push(tlit(tm.cmp(T_EQ, xy, k2), SEL_ATOM, true));
        assert_eq(bits_answer(&tm, &ls), 1u32);
    }
}

@test
fn simd_simulation_finds_models_in_zero_steps() {
    // Direct Blaster::simulate finds SAT models for bitwise/arithmetic circuits and rejects UNSAT.
    {
        let mut tm = Terms::new();
        let x = tm.var(32, false);
        let y = tm.var(32, false);
        let p = tm.arith(T_MUL, x, y, 32, false);
        let k1000 = tm.int(wide(1000), 32, false);
        let gt = tm.cmp(T_LT, k1000, p);
        let mut ls = Vector::<u64>::new();
        ls.push(tlit(gt, SEL_ATOM, true));
        let mut kn = Kernel::new();
        assert(kn.blast(&tm, &ls), "blast x * y > 1000");
        let mut val = Vector::<u64x2>::new();
        let mut model = Vector::<bool>::new();
        assert(kn.bits().simulate(&mut val, &mut model), "SIMD simulation finds model for x * y > 1000");
        // Verify the decoded leaf values really satisfy `x * y > 1000`.
        let mut bits = Vector::<u32>::new();
        let mut vals: [u64; 2] = [0, 0];
        for j in 0..2usize {
            kn.bits().leaf_bits(kn.bits().leaves[j], &mut bits);
            let mut acc: u64 = 0;
            for i in 0..32usize {
                let l = bits[i];
                let b = l == L_TRUE || l != L_FALSE && model[(l >> 1) as usize] == ((l & 1) == 0);
                if b {
                    acc |= 1u64 << i as u64;
                }
            }
            vals[j] = acc;
        }
        assert(vals[0] * vals[1] > 1000, "simulated model satisfies x * y > 1000");
        // UNSAT query: `x ^ y ^ y != x` must return false from simulate and refute via CDCL + LRAT.
        let xy = tm.arith(T_BXOR, x, y, 32, false);
        let back = tm.arith(T_BXOR, xy, y, 32, false);
        let mut unsat_ls = Vector::<u64>::new();
        unsat_ls.push(tlit(tm.cmp(T_NE, back, x), SEL_ATOM, true));
        assert(kn.blast(&tm, &unsat_ls), "blast x ^ y ^ y != x");
        assert(!kn.bits().simulate(&mut val, &mut model), "simulation rejects UNSAT query");
        let mut s = Sat::new();
        assert_eq(s.solve(&kn.bits().cnf, 4000000), SAT_REFUTED);
        assert(kn.blast_lemma(&s.proof), "LRAT accepts UNSAT refutation");
    }
    // End-to-end Solver::implies: counterexample found with 0 CDCL steps and exact model extracted.
    {
        let mut tm = Terms::new();
        let x = tm.var(32, false);
        let y = tm.var(32, false);
        let k42 = tm.int(wide(42), 32, false);
        let k1000 = tm.int(wide(1000), 32, false);
        let p = tm.arith(T_MUL, x, y, 32, false);
        let mut hy = Vector::<u32>::new();
        hy.push(tm.cmp(T_EQ, x, k42));
        let goal = tm.cmp(T_LE, p, k1000);
        let mut sv = sv0::Solver::new();
        assert(!sv.implies(&tm, &hy, goal, true), "42 * y <= 1000 is falsifiable");
        let mut got_x = false;
        let mut xv = Num::zero();
        let mut yv = Num::zero();
        let mut got_y = false;
        for j in 0..sv.model.len() {
            if sv.model[j] == x {
                got_x = true;
                xv = sv.mval[j];
            }
            if sv.model[j] == y {
                got_y = true;
                yv = sv.mval[j];
            }
        }
        assert(got_x && xv == wide(42), "fixed leaf x = 42 preserved in model");
        assert(got_y && xv * yv > wide(1000), "counterexample y satisfies 42 * y > 1000");
    }
    // Float simulation: `y >= 0 && finite(x) && finite(y) && !(x + y > x)` finds a model in 0 steps.
    {
        let mut tm = Terms::new();
        let fd = hfd(32);
        let x = tm.var(32, false);
        let y = tm.var(32, false);
        let zero = tm.int(u64_val(0), 32, false);
        let inf = tm.int(u64_val(0x7F800000), 32, false);
        let sum = tm.farith(T_FADD, x, y, 32, fd);
        let mut ls = Vector::<u64>::new();
        ls.push(tlit(tm.fcmp(T_FLE, zero, y, fd), SEL_ATOM, true));
        ls.push(tlit(tm.fcmp(T_FLT, tm.fabs(x, 32), inf, fd), SEL_ATOM, true));
        ls.push(tlit(tm.fcmp(T_FLT, tm.fabs(y, 32), inf, fd), SEL_ATOM, true));
        ls.push(tlit(tm.fcmp(T_FLT, x, sum, fd), SEL_ATOM, false));
        let mut kn = Kernel::new();
        assert(kn.blast(&tm, &ls), "blast f32 add counterexample");
        let mut val = Vector::<u64x2>::new();
        let mut model = Vector::<bool>::new();
        assert(kn.bits().simulate(&mut val, &mut model), "SIMD simulation finds f32 counterexample");
    }
}

fn add_xor3(c: &mut Cnf, edges: [u32; 3], chg: u32) {
    for mask in 0..8u32 {
        let par = mask & 1 ^ mask >> 1 & 1 ^ mask >> 2 & 1;
        if par != chg {
            clause3(
                c,
                lit(edges[0], (mask & 1) != 0),
                lit(edges[1], (mask >> 1 & 1) != 0),
                lit(edges[2], (mask >> 2 & 1) != 0),
            );
        }
    }
}

// 3-regular Tseitin formula on a prism of `2 * k` vertices (`3 * k` edge vars), odd charge when `unsat`.
fn tseitin_prism(k: u32, unsat: bool) Cnf {
    let mut c = Cnf::new();
    // Edge variables: 1..=k top ring, k+1..=2k bottom ring, 2k+1..=3k rungs.
    c.nv = 1 + 3 * k;
    for i in 0..k {
        let prev = if i == 0 {
            k - 1
        } else {
            i - 1
        };
        add_xor3(&mut c, [1 + prev, 1 + i, 1 + 2 * k + i], pick(unsat && i == 0, 1u32, 0u32));
        add_xor3(&mut c, [1 + k + prev, 1 + k + i, 1 + 2 * k + i], 0);
    }
    return c;
}

// Failed-literal gadget over variables `x..x+4`: `x -> a`, `a -> b`, `(x & b) -> d`, `(a & d) -> false`.
fn add_failed_lit_gadget(c: &mut Cnf, x: u32) {
    let a = x + 1;
    let b = x + 2;
    let d = x + 3;
    clause2(c, lit(x, true), lit(a, false));
    clause2(c, lit(a, true), lit(b, false));
    clause3(c, lit(x, true), lit(b, true), lit(d, false));
    clause2(c, lit(a, true), lit(d, true));
}

// A formula with `nc >= 200` clauses where a hard PHP(holes+1, holes) sits on low variable indices
// (so `cursor` searches PHP first), while failed-literal gadgets on higher variable indices prove
// every literal of a killer clause false at level 0.
fn failed_lit_cnf(chain: u32, holes: u32) Cnf {
    let mut c = pigeons(holes + 1, holes);
    let base_fl = c.nv;
    c.nv = base_fl + 4 * chain;
    for i in 0..chain {
        add_failed_lit_gadget(&mut c, base_fl + 4 * i);
    }
    let mut kill = Vector::<u32>::new();
    for i in 0..chain {
        kill.push(lit(base_fl + 4 * i, false));
    }
    clause(&mut c, &kill);
    return c;
}

// A satisfiable CNF (`nc >= 200`) with failed-literal chains whose forced negations propagate
// level-0 units `y_i` without refuting the formula.
fn failed_lit_sat_cnf(chain: u32) Cnf {
    let mut c = Cnf::new();
    // Each gadget uses 5 variables: x (failed literal -> false), a, b, d, y (forced true by `x | y`).
    c.nv = 1 + 5 * chain;
    for i in 0..chain {
        let x = 1 + 5 * i;
        add_failed_lit_gadget(&mut c, x);
        clause2(&mut c, lit(x, false), lit(x + 4, false));
    }
    return c;
}

@test
fn sat_lbd_reduce_db_preserves_lrat_and_models() {
    let mut s = Sat::new();
    let mut lr = Lrat::new();

    // Pigeonhole instances: PHP(8,7) exceeds the reduce_db conflict threshold multiple times.
    for (n, h) in [(6u32, 5u32), (7u32, 6u32), (8u32, 7u32)] {
        let php = pigeons(n, h);
        assert_eq(s.solve(&php, 10000000), SAT_REFUTED);
        assert(lr.check(&php, &s.proof), "pigeonhole LRAT proof after clause reduction");
    }

    // Tseitin prism UNSAT and SAT.
    let ts_u = tseitin_prism(20, true);
    assert_eq(s.solve(&ts_u, 4000000), SAT_REFUTED);
    assert(lr.check(&ts_u, &s.proof), "tseitin UNSAT LRAT proof");
    let ts_s = tseitin_prism(30, false);
    assert_eq(s.solve(&ts_s, 4000000), SAT_MODEL);
    assert(check_sat_model(&ts_s, &s), "tseitin SAT model");

    // Bit-blasted identity `(x & y) + (x | y) == x + y` at 32 and 64 bits (triggers reduce_db).
    for w in [32u16, 64u16] {
        let mut tm = Terms::new();
        let x = tm.var(w, false);
        let y = tm.var(w, false);
        let a = tm.arith(T_BAND, x, y, w, false);
        let o = tm.arith(T_BOR, x, y, w, false);
        let lhs = tm.arith(T_ADD, a, o, w, false);
        let rhs = tm.arith(T_ADD, x, y, w, false);
        let eq = tm.cmp(T_EQ, lhs, rhs);
        let mut ls = Vector::<u64>::new();
        ls.push(tlit(eq, SEL_ATOM, false));
        let mut kn = Kernel::new();
        assert(kn.blast(&tm, &ls), "blast (x & y) + (x | y) != x + y");
        assert_eq(s.solve(&kn.bits().cnf, 10000000), SAT_REFUTED);
        assert(kn.blast_lemma(&s.proof), "kernel accepts LRAT proof after clause reduction");
    }

    // Random 3-SAT near threshold: check both UNSAT proofs and SAT models.
    let mut got_unsat = false;
    let mut got_sat = false;
    for seed in 1..9u64 {
        let f = rand_k_sat(seed * 1009 + 17, 75, 322, 3);
        let r = s.solve(&f, 4000000);
        if r == SAT_REFUTED {
            assert(lr.check(&f, &s.proof), "random 3-SAT UNSAT LRAT proof");
            got_unsat = true;
        } else {
            assert_eq(r, SAT_MODEL);
            assert(check_sat_model(&f, &s), "random 3-SAT SAT model");
            got_sat = true;
        }
    }
    assert(got_unsat && got_sat, "random 3-SAT batch covers both UNSAT and SAT");
}

@test
fn sat_root_probing_derives_checked_proofs() {
    let mut s = Sat::new();
    let mut lr = Lrat::new();

    // Failed-literal gadgets refute at level 0 without searching the embedded PHP(7,6).
    let fl = failed_lit_cnf(20, 6);
    assert_eq(s.solve(&fl, 1000000), SAT_REFUTED);
    assert(lr.check(&fl, &s.proof), "failed-literal probing produces a valid LRAT proof");
    assert(s.steps < 1000, "root probing refutes without searching PHP");

    // Satisfiable formula where root probing derives level-0 units and preserves `level_of`/`holds`.
    let fl_sat = failed_lit_sat_cnf(45);
    assert(fl_sat.ends_len >= 200, "meets probing clause threshold");
    assert_eq(s.solve(&fl_sat, 1000000), SAT_MODEL);
    assert(check_sat_model(&fl_sat, &s), "failed-literal probing preserves SAT model validity");
    for i in 0..45u32 {
        let x = 1 + 5 * i;
        let y = x + 4;
        assert(!s.holds(x) && s.level_of(x) == 0, "failed literal is false at level 0");
        assert(s.holds(y) && s.level_of(y) == 0, "consequence of failed literal is true at level 0");
    }
}

@test
fn sat_hybrid_lrat_and_online_replay() {
    let mut s = Sat::new();
    let mut lr = Lrat::new();

    // Buffered path (`<= PROOF_SPILL`): UNSAT and SAT via `solve_checked`.
    let php6 = pigeons(6, 5);
    lr.begin(&php6);
    assert_eq(s.solve_checked(&mut lr, 1000000, true), SAT_REFUTED);
    assert(lr.proved(), "hybrid buffered LRAT proves PHP(6,5)");

    let ts_s = tseitin_prism(24, false);
    lr.begin(&ts_s);
    assert_eq(s.solve_checked(&mut lr, 1000000, true), SAT_MODEL);
    assert(!lr.proved(), "SAT result does not mark LRAT proved");
    assert(check_sat_model(&ts_s, &s), "solve_checked preserves SAT model");

    // Online replay path (exact spill mechanism): solve into `s.proof`, then replay via `replay_buf`.
    let php8 = pigeons(8, 7);
    assert_eq(s.solve(&php8, 10000000), SAT_REFUTED);
    lr.begin(&php8);
    assert(lr.replay_buf(&s.proof), "online replay_buf verifies PHP(8,7)");
    assert(lr.proved(), "online replay_buf derives empty clause");
}

@test
fn blast_divide_fast_paths_and_width_trim() {
    // Power-of-2 constant unsigned division/remainder: `x / 8 == x >> 3` and `x % 8 == x & 7` at 64 bits.
    for sh in [0u64, 1u64, 3u64, 7u64, 16u64] {
        let d = 1u64 << sh;
        let mut tm = Terms::new();
        let x = tm.var(64, false);
        let dk = tm.int(u64_val(d), 64, false);
        let sk = tm.int(u64_val(sh), 64, false);
        let mk = tm.int(u64_val(d - 1), 64, false);
        let q = tm.arith(T_DIV, x, dk, 64, false);
        let r = tm.arith(T_REM, x, dk, 64, false);
        let qs = tm.arith(T_SHR, x, sk, 64, false);
        let rm = tm.arith(T_BAND, x, mk, 64, false);
        let eq_q = tm.cmp(T_EQ, q, qs);
        let eq_r = tm.cmp(T_EQ, r, rm);
        let mut ls_q = Vector::<u64>::new();
        ls_q.push(tlit(eq_q, SEL_ATOM, false));
        assert_eq(bits_answer(&tm, &ls_q), 1);
        let mut ls_r = Vector::<u64>::new();
        ls_r.push(tlit(eq_r, SEL_ATOM, false));
        assert_eq(bits_answer(&tm, &ls_r), 1);
    }

    // Narrow-width operands inside 64-bit unsigned division: `(x & 0xFF) / ((y & 7) | 1)` matches exact
    // values and preserves `q * d + r == a` and `r < d`.
    let mut tm = Terms::new();
    let x = tm.var(64, false);
    let y = tm.var(64, false);
    let a = tm.arith(T_BAND, x, tm.int(u64_val(0xFF), 64, false), 64, false);
    let b0 = tm.arith(T_BAND, y, tm.int(u64_val(7), 64, false), 64, false);
    let b = tm.arith(T_BOR, b0, tm.int(u64_val(1), 64, false), 64, false);
    let q = tm.arith(T_DIV, a, b, 64, false);
    let r = tm.arith(T_REM, a, b, 64, false);
    let qb = tm.arith(T_MUL, q, b, 64, false);
    let recon = tm.arith(T_ADD, qb, r, 64, false);
    let eq = tm.cmp(T_EQ, recon, a);
    let lt = tm.cmp(T_LT, r, b);
    let mut ls1 = Vector::<u64>::new();
    ls1.push(tlit(eq, SEL_ATOM, false));
    assert_eq(bits_answer(&tm, &ls1), 1);
    let mut ls2 = Vector::<u64>::new();
    ls2.push(tlit(lt, SEL_ATOM, false));
    assert_eq(bits_answer(&tm, &ls2), 1);

    // Signed division by power-of-2 constant (including negative dividend truncation toward zero).
    let mut ts = Terms::new();
    let sx = ts.var(32, true);
    let s8 = ts.int(wide(8), 32, true);
    let sq = ts.arith(T_DIV, sx, s8, 32, true);
    let sr = ts.arith(T_REM, sx, s8, 32, true);
    let neg7 = ts.int(wide(-7), 32, true);
    let zero = ts.int(wide(0), 32, true);
    let eq_x = ts.cmp(T_EQ, sx, neg7);
    let eq_q = ts.cmp(T_EQ, sq, zero);
    let eq_r = ts.cmp(T_EQ, sr, neg7);
    let mut lss1 = Vector::<u64>::new();
    lss1.push(tlit(eq_x, SEL_ATOM, true));
    lss1.push(tlit(eq_q, SEL_ATOM, false));
    assert_eq(bits_answer(&ts, &lss1), 1);
    let mut lss2 = Vector::<u64>::new();
    lss2.push(tlit(eq_x, SEL_ATOM, true));
    lss2.push(tlit(eq_r, SEL_ATOM, false));
    assert_eq(bits_answer(&ts, &lss2), 1);
}
