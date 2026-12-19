// The certificate checker of the contract prover (src/prove/kernel.spc): it accepts each kind of valid
// proof, and rejects the same proof with one part changed.
import ast::ast as *;
import prove::terms as *;
import prove::kernel as *;

// The builders' `which` for the valid proof; another value changes one part of it.
const VALID: u32 = 0;

fn row(st: &mut Stated, terms: &Vector<LinTerm>, k: i64) {
    let start = st.pool.len() as u32;
    st.pool.extend_copy(terms);
    st.rows.push(Row { k: wide(k), start: start, len: terms.len() as u32 });
}

// The row `c * x + k <= 0`.
fn row1(st: &mut Stated, c: i64, x: u32, k: i64) {
    let mut v = Vector::<LinTerm>::new();
    v.push(LinTerm { c: wide(c), atom: x });
    row(st, &v, k);
}

fn mult(m: i64, i: u32, kind: u8) Mult {
    return Mult { m: wide(m), r: RowRef { i: i, kind: kind } };
}

fn leaf(pf: &mut Proof, ms: &Vector<Mult>) u32 {
    let start = pf.mults.len() as u32;
    pf.mults.extend_copy(ms);
    pf.nodes.push(
        TreeNode { v: Num::zero(), atom: NONE, left: NONE, right: NONE, ms: start, mn: ms.len() as u32, kind: N_LEAF },
    );
    return (pf.nodes.len() - 1) as u32;
}

fn leaf2(pf: &mut Proof, a: Mult, b: Mult) u32 {
    let mut ms = Vector::<Mult>::new();
    ms.push(a);
    ms.push(b);
    return leaf(pf, &ms);
}

// End the proof with a tree over the facts [0, upto).
fn end_tree(pf: &mut Proof, root: u32, upto: u32) {
    pf.trees.push(Tree { root: root, ha: NONE, hb: NONE, upto: upto });
    pf.end = X_LA;
    pf.p = (pf.trees.len() - 1) as u32;
}

fn accepts(tm: &Terms, st: &Stated, pf: &Proof) bool {
    let mut k = Kernel::new();
    return k.check(tm, st, pf);
}

// `x <= 1` and `x >= 2`: their sum is `1 <= 0`.
fn farkas(which: u32) bool {
    let mut tm = Terms::new();
    let x = tm.var(32, false);
    let mut st = Stated::new();
    row1(&mut st, 1, x, -1);
    row1(&mut st, -1, x, 2);
    let mut pf = Proof::new();
    let n = leaf2(
        &mut pf,
        mult(pick(which == 1, 2i64, 1), pick(which == 2, 5u32, 0), RW_IN),
        mult(pick(which == 3, -1i64, pick(which == 4, 0i64, 1)), 1, RW_IN),
    );
    if which == 5 {
        // `x <= 1` and `x >= 1` sum to `0 <= 0`, not a positive contradiction.
        st.rows.clear();
        st.pool.clear();
        row1(&mut st, 1, x, -1);
        row1(&mut st, -1, x, 1);
    }
    if which == 6 {
        // Satisfiable `x <= 1` and `x <= 2`: a negative multiplier `-1` would cancel `x` and yield `1 <= 0`.
        st.rows.clear();
        st.pool.clear();
        row1(&mut st, 1, x, -1);
        row1(&mut st, 1, x, -2);
        pf.clear();
        let n6 = leaf2(&mut pf, mult(1, 0, RW_IN), mult(-1, 1, RW_IN));
        end_tree(&mut pf, n6, 0);
        return accepts(&tm, &st, &pf);
    }
    if which == 7 {
        // Satisfiable `2*x <= 0` and `-x <= 0` (`x = 0`): even CG tightening must keep `x + 0 <= 0`, not `x + 1 <= 0`.
        st.rows.clear();
        st.pool.clear();
        row1(&mut st, 2, x, 0);
        row1(&mut st, -1, x, 0);
    }
    end_tree(&mut pf, n, 0);
    return accepts(&tm, &st, &pf);
}

@test
fn farkas_leaves() {
    assert(farkas(VALID), "a sum of rows that is a constant above 0");
    assert(!farkas(1), "a multiplier that leaves an atom");
    assert(!farkas(2), "a row the branch does not have");
    assert(!farkas(3), "a negative multiplier");
    assert(!farkas(4), "a zero multiplier");
    assert(!farkas(5), "a sum of rows that is 0 <= 0");
    assert(!farkas(6), "a negative multiplier that cancels an atom to yield 1 <= 0");
    assert(!farkas(7), "even CG tightening must not over-round 2*x <= 0 past x = 0");
}

// The rows of `farkas`, refuted below a split of `x` at 1: each leaf takes its own side's bound.
fn split(which: u32) bool {
    let mut tm = Terms::new();
    let x = tm.var(8, false);
    let flag = tm.var(W_BOOL, false);
    let mut st = Stated::new();
    row1(&mut st, 1, x, -1);
    row1(&mut st, -1, x, 2);
    let mut pf = Proof::new();
    pf.nodes.push(
        TreeNode { v: wide(1), atom: pick(which == 3, flag, x), left: 1, right: 2, ms: 0, mn: 0, kind: N_SPLIT },
    );
    // Left, `x <= 1`, with `x >= 2`; right, `x >= 2`, with `x <= 1`.
    let _ = leaf2(&mut pf, mult(1, 0, RW_SPLIT_LO), mult(1, 1, RW_IN));
    // The left side's bound sums to a constant with `x >= 2` too, but it does not hold on the right.
    if which == 1 {
        let _ = leaf2(&mut pf, mult(1, 0, RW_SPLIT_LO), mult(1, 1, RW_IN));
    } else {
        let _ = leaf2(&mut pf, mult(1, 0, RW_SPLIT_HI), mult(1, 0, RW_IN));
    }
    if which == 2 || which == 4 {
        let mut root = pf.nodes[0];
        if which == 2 {
            root.left = 0;
        } else {
            root.right = 0;
        }
        pf.nodes.set(0, root);
    }
    end_tree(&mut pf, 0, 0);
    return accepts(&tm, &st, &pf);
}

@test
fn split_trees() {
    assert(split(VALID), "each side refuted with its own bound");
    assert(!split(1), "a bound of the other side");
    assert(!split(2), "a left child before its parent");
    assert(!split(3), "a split of a boolean");
    assert(!split(4), "a right child before its parent");
}

// `y >= 3`, `y <= 3` and `x * y >= 3 * x + 1`: splits of `y` at 2 and 3 leave the middle leaf `y` 3 only,
// where the product is `3 * x` (`RW_FIX_LE`) and the last row sums with it to `1 <= 0`.
fn fixed_product(which: u32) bool {
    let mut tm = Terms::new();
    let x = tm.var(8, false);
    let y = tm.var(8, false);
    let p = tm.arith(T_MUL, x, y, 16, false);
    let o = pick(tm.at(p).b == y, 1u32, 0);
    let mut st = Stated::new();
    row1(&mut st, -1, y, 3);
    row1(&mut st, 1, y, -3);
    let mut v = Vector::<LinTerm>::new();
    let ge = which == 4 || which == 5;
    v.push(LinTerm { c: wide(pick(ge, 1i64, -1)), atom: p });
    v.push(LinTerm { c: wide(pick(ge, -3i64, 3)), atom: x });
    row(&mut st, &v, 1);
    let mut pf = Proof::new();
    pf.nodes.push(TreeNode { v: wide(2), atom: y, left: 1, right: 2, ms: 0, mn: 0, kind: N_SPLIT });
    let _ = leaf2(&mut pf, mult(1, 0, RW_SPLIT_LO), mult(1, 0, RW_IN));
    // At 4 the left side leaves `y` 3 or 4.
    pf.nodes.push(
        TreeNode { v: wide(pick(which == 1, 4i64, 3)), atom: y, left: 3, right: 4, ms: 0, mn: 0, kind: N_SPLIT },
    );
    let fi = if which == 2 {
        p << 1 | 1 - o
    } else if which == 3 {
        x << 1 | 1
    } else {
        p << 1 | o
    };
    let kind = if which == 4 {
        RW_FIX_GE
    } else {
        RW_FIX_LE
    };
    let _ = leaf2(&mut pf, mult(1, fi, kind), mult(1, 2, RW_IN));
    let _ = leaf2(&mut pf, mult(1, 2, RW_SPLIT_HI), mult(1, 1, RW_IN));
    end_tree(&mut pf, 0, 0);
    return accepts(&tm, &st, &pf);
}

@test
fn products_of_fixed_operands() {
    assert(fixed_product(VALID), "the product as 3 times the other operand where the splits fix `y`");
    assert(!fixed_product(1), "an operand the splits leave two values");
    assert(!fixed_product(2), "the operand the splits do not fix");
    assert(!fixed_product(3), "a term that is not a product");
    assert(fixed_product(4), "RW_FIX_GE: `x * y >= 3 * x` refutes `x * y <= 3 * x - 1`");
    assert(!fixed_product(5), "RW_FIX_LE in place of RW_FIX_GE does not cancel");
}

// `a <= c`, `b >= 0` and `a * b >= c * b + 1`: the product of the first two rows is `a * b - c * b <= 0`
// (`RW_PROD`), which sums with the last to `1 <= 0`.
fn row_product(which: u32) bool {
    let mut tm = Terms::new();
    let a = tm.var(8, false);
    let b = tm.var(8, false);
    let c = tm.var(8, false);
    let p1 = tm.arith(T_MUL, a, b, 16, false);
    let p2 = tm.arith(T_MUL, c, b, 16, false);
    let mut st = Stated::new();
    let mut v = Vector::<LinTerm>::new();
    v.push(LinTerm { c: wide(1), atom: a });
    v.push(LinTerm { c: wide(-1), atom: c });
    row(&mut st, &v, 0);
    row1(&mut st, -1, b, 0);
    v.clear();
    v.push(LinTerm { c: wide(-1), atom: p1 });
    v.push(LinTerm { c: wide(1), atom: p2 });
    row(&mut st, &v, 1);
    let mut pf = Proof::new();
    pf.monos.push(p1);
    if which != 1 {
        pf.monos.push(p2);
    }
    let first = RowRef { i: 0, kind: pick(which == 2, RW_HYP, RW_IN) };
    pf.prods.push(Prod { a: first, b: RowRef { i: 1, kind: RW_IN }, ms: 0, mn: pf.monos.len() as u32 });
    let n = leaf2(&mut pf, mult(1, pick(which == 3, 1u32, 0), RW_PROD), mult(1, 2, RW_IN));
    end_tree(&mut pf, n, 0);
    return accepts(&tm, &st, &pf);
}

@test
fn products_of_rows() {
    assert(row_product(VALID), "the product of `a <= c` and `b >= 0`");
    assert(!row_product(1), "a product of two atoms that is no product atom of the pool");
    assert(!row_product(2), "a factor that holds on part of the branch only");
    assert(!row_product(3), "a product the proof does not hold");
}

// `x == y` and `f(x) < f(y)`: the congruence `f(x) == f(y)` as rows refutes the branch.
fn congruence(which: u32) bool {
    let mut tm = Terms::new();
    let x = tm.var(32, false);
    let y = tm.var(32, false);
    let z = tm.var(32, false);
    let mut xs = Vector::<u32>::new();
    xs.push(x);
    let fx = tm.call(7, &xs, 32, false);
    xs.clear();
    xs.push(y);
    let fy = tm.call(pick(which == 1, 8u64, 7), &xs, 32, false);
    let mut st = Stated::new();
    st.eqs.push(pick(which == 2, z, x) as u64 << 32 | y as u64);
    // f(x) - f(y) + 1 <= 0
    let mut v = Vector::<LinTerm>::new();
    v.push(LinTerm { c: Num::one(), atom: fx });
    v.push(LinTerm { c: wide(-1), atom: fy });
    row(&mut st, &v, 1);
    let mut pf = Proof::new();
    pf.facts.push(Fact { a: x, b: y, p: 0, q: NONE, kind: F_IN });
    pf.cargs.push(0);
    pf.facts.push(Fact { a: fx, b: fy, p: 0, q: 1, kind: F_CONG });
    // f(x) - f(y) + 1 <= 0 and f(y) - f(x) <= 0.
    let n = leaf2(&mut pf, mult(1, 0, RW_IN), mult(1, 1, RW_EQ_GE));
    end_tree(&mut pf, n, pick(which == 3, 1u32, 2));
    return accepts(&tm, &st, &pf);
}

// `x * y == z * w` by congruence, operands joined in order (`which` 0, with the facts `x == z`, `y == w`), in
// the other order of a commuting operation (4: `x == w`, `y == z`), or with no fact (5, and 6 for a
// quotient, which does not commute), against `x * y < z * w`.
fn commuted(which: u32) bool {
    let mut tm = Terms::new();
    let x = tm.var(32, false);
    let y = tm.var(32, false);
    let z = tm.var(32, false);
    let w = tm.var(32, false);
    let op = pick(which == 6, T_DIV, T_MUL);
    let m1 = tm.arith(op, x, y, 64, false);
    let m2 = tm.arith(op, z, w, 64, false);
    let mut st = Stated::new();
    let joined = which == VALID || which == 4;
    if joined {
        st.eqs.push(x as u64 << 32 | pick(which == 4, w, z) as u64);
        st.eqs.push(y as u64 << 32 | pick(which == 4, z, w) as u64);
    }
    // m1 - m2 + 1 <= 0
    let mut v = Vector::<LinTerm>::new();
    v.push(LinTerm { c: Num::one(), atom: m1 });
    v.push(LinTerm { c: wide(-1), atom: m2 });
    row(&mut st, &v, 1);
    let mut pf = Proof::new();
    if joined {
        pf.facts.push(Fact { a: x, b: pick(which == 4, w, z), p: 0, q: NONE, kind: F_IN });
        pf.facts.push(Fact { a: y, b: pick(which == 4, z, w), p: 1, q: NONE, kind: F_IN });
        pf.cargs.push(0);
        pf.cargs.push(1);
    } else {
        pf.cargs.push(NONE);
        pf.cargs.push(NONE);
    }
    pf.facts.push(Fact { a: m1, b: m2, p: 0, q: 2, kind: F_CONG });
    let f = (pf.facts.len() - 1) as u32;
    let n = leaf2(&mut pf, mult(1, 0, RW_IN), mult(1, f, RW_EQ_GE));
    end_tree(&mut pf, n, f + 1);
    return accepts(&tm, &st, &pf);
}

@test
fn congruence_facts() {
    assert(congruence(VALID), "a call over equal arguments");
    assert(!congruence(1), "calls of two functions");
    assert(!congruence(2), "an equality the branch does not state");
    assert(!congruence(3), "a tree that reads a fact past its prefix");
    assert(commuted(VALID), "a product over equal operands");
    assert(commuted(4), "a product over equal operands in the other order");
    assert(!commuted(5), "two products whose operands no fact joins");
    assert(!commuted(6), "two quotients whose operands no fact joins");
}

// `x <= y` and `y <= x` imply `x == y` (two trees, one per direction), so `f(x) == f(y)`, against
// `f(x) < f(y)`.
fn implied(which: u32) bool {
    let mut tm = Terms::new();
    let x = tm.var(32, false);
    let y = tm.var(32, false);
    let mut xs = Vector::<u32>::new();
    xs.push(x);
    let fx = tm.call(7, &xs, 32, false);
    xs.clear();
    xs.push(y);
    let fy = tm.call(7, &xs, 32, false);
    let mut st = Stated::new();
    let mut v = Vector::<LinTerm>::new();
    v.push(LinTerm { c: Num::one(), atom: x });
    v.push(LinTerm { c: wide(-1), atom: y });
    row(&mut st, &v, 0); // x - y <= 0
    v.clear();
    v.push(LinTerm { c: wide(-1), atom: x });
    v.push(LinTerm { c: Num::one(), atom: y });
    row(&mut st, &v, 0); // y - x <= 0
    v.clear();
    v.push(LinTerm { c: Num::one(), atom: fx });
    v.push(LinTerm { c: wide(-1), atom: fy });
    row(&mut st, &v, 1); // f(x) - f(y) + 1 <= 0
    let mut pf = Proof::new();
    // x < y, x - y + 1 <= 0, with y - x <= 0; y < x with x - y <= 0.
    let n1 = leaf2(&mut pf, mult(1, NONE, RW_HYP), mult(1, 1, RW_IN));
    pf.trees.push(Tree { root: n1, ha: x, hb: y, upto: 0 });
    let n2 = leaf2(&mut pf, mult(1, NONE, RW_HYP), mult(1, 0, RW_IN));
    pf.trees.push(Tree { root: n2, ha: pick(which == 1, x, y), hb: pick(which == 1, y, x), upto: 0 });
    pf.facts.push(Fact { a: x, b: y, p: 0, q: 1, kind: F_ARITH });
    pf.cargs.push(0);
    pf.facts.push(Fact { a: fx, b: fy, p: 0, q: 1, kind: F_CONG });
    let n = leaf2(&mut pf, mult(1, 2, RW_IN), mult(1, 1, RW_EQ_GE));
    end_tree(&mut pf, n, 2);
    return accepts(&tm, &st, &pf);
}

@test
fn implied_equalities() {
    assert(implied(VALID), "both directions refuted");
    assert(!implied(1), "one direction twice");
}

// `x == 2 * y + 1` and `x == 2 * z`: each cut, the sum of one row of each equality divided by 2, and
// the two cuts sum to `1 <= 0`.
fn cuts(which: u32) bool {
    let mut tm = Terms::new();
    let x = tm.var(32, false);
    let y = tm.var(32, false);
    let z = tm.var(32, false);
    let mut st = Stated::new();
    let mut v = Vector::<LinTerm>::new();
    v.push(LinTerm { c: Num::one(), atom: x });
    v.push(LinTerm { c: wide(-2), atom: y });
    row(&mut st, &v, -1); // x - 2y - 1 <= 0
    v.clear();
    v.push(LinTerm { c: wide(-1), atom: x });
    v.push(LinTerm { c: wide(2), atom: y });
    row(&mut st, &v, 1); // -x + 2y + 1 <= 0
    v.clear();
    v.push(LinTerm { c: Num::one(), atom: x });
    v.push(LinTerm { c: wide(-2), atom: z });
    row(&mut st, &v, 0); // x - 2z <= 0
    v.clear();
    v.push(LinTerm { c: wide(-1), atom: x });
    v.push(LinTerm { c: wide(2), atom: z });
    row(&mut st, &v, 0); // -x + 2z <= 0
    let mut pf = Proof::new();
    // 2y - 2z + 1 <= 0, so y - z + 1 <= 0; -2y + 2z - 1 <= 0, so -y + z <= 0.
    pf.mults.push(mult(1, 2, RW_IN));
    pf.mults.push(mult(pick(which == 1, -1i64, 1), 1, RW_IN));
    pf.cuts.push(Cut { ms: 0, mn: 2, upto: 0 });
    pf.mults.push(mult(1, 3, RW_IN));
    pf.mults.push(mult(1, pick(which == 2, 1u32, 0), pick(which == 2, RW_CUT, RW_IN)));
    pf.cuts.push(Cut { ms: 2, mn: 2, upto: 0 });
    let n = leaf2(&mut pf, mult(1, 0, RW_CUT), mult(1, 1, RW_CUT));
    end_tree(&mut pf, n, 0);
    return accepts(&tm, &st, &pf);
}

@test
fn chvatal_gomory_cuts() {
    assert(cuts(VALID), "two cuts of an odd and an even value");
    assert(!cuts(1), "a cut with a negative multiplier");
    assert(!cuts(2), "a cut that names itself");
}

// Ends on an equality the branch states false: a disequality, opposite literals, two constants.
fn ends(which: u32) bool {
    let mut tm = Terms::new();
    let p = tm.var(W_OTHER, false);
    let q = tm.var(W_OTHER, false);
    let b1 = tm.var(W_BOOL, false);
    let b2 = tm.var(W_BOOL, false);
    let one = tm.int(wide(1), 32, false);
    let two = tm.int(wide(pick(which == 4, 1i64, 2)), 32, false);
    let mut st = Stated::new();
    st.eqs.push(p as u64 << 32 | q as u64);
    st.eqs.push(b1 as u64 << 32 | b2 as u64);
    st.eqs.push(one as u64 << 32 | two as u64);
    st.neqs.push(q as u64 << 32 | p as u64);
    st.lits.push(b1 as u64 << 1 | 1);
    st.lits.push(b2 as u64 << 1 | pick(which == 5, 1u64, 0));
    let mut pf = Proof::new();
    let k = if which <= 1 {
        0u32
    } else if which <= 2 || which == 5 {
        1
    } else {
        2
    };
    let (a, b) = if k == 0 {
        (p, q)
    } else if k == 1 {
        (b1, b2)
    } else {
        (one, two)
    };
    pf.facts.push(Fact { a: a, b: b, p: k, q: NONE, kind: F_IN });
    pf.end = if k == 0 {
        X_NEQ
    } else if k == 1 {
        X_LITS
    } else {
        X_CONST
    };
    pf.p = 0;
    pf.q = pick(which == 1, 1u32, 0);
    return accepts(&tm, &st, &pf);
}

@test
fn conflict_ends() {
    assert(ends(VALID), "an equality the branch states false");
    assert(!ends(1), "a disequality the branch does not have");
    assert(ends(2), "a positive and a negative literal joined");
    assert(!ends(5), "two positive literals joined");
    assert(ends(3), "two different constants joined");
    assert(!ends(4), "a constant joined to itself");
}

// A refutation's skeleton holds the formulas its first `seal` named: a later call with others is refused,
// and a new refutation (`begin`) takes them.
@test
fn seal_keeps_its_formulas() {
    let mut tm = Terms::new();
    let p = tm.var(W_BOOL, false);
    let q = tm.var(W_BOOL, false);
    let mut hs = Vector::<u32>::new();
    hs.push(p);
    let none = Vector::<u32>::new();
    let mut kn = Kernel::new();
    kn.begin();
    assert(kn.seal(&tm, &hs, p), "the first call");
    assert(kn.seal(&tm, &hs, p), "a call with the same formulas");
    assert(!kn.seal(&tm, &none, q), "a call with other formulas");
    kn.begin();
    assert(kn.seal(&tm, &none, q), "a new refutation");
}

// `RW_LO` (`lo - x <= 0`) and `RW_HI` (`x - hi <= 0`) for an unsigned 8-bit atom (`0 <= x <= 255`).
fn type_bound(which: u32) bool {
    let mut tm = Terms::new();
    let x = tm.var(8, false);
    let flag = tm.var(W_BOOL, false);
    let mut st = Stated::new();
    let hi = which == 1 || which == 3;
    if hi {
        // `x >= 256` (`-x + 256 <= 0`), refuted by `RW_HI` (`x - 255 <= 0`).
        row1(&mut st, -1, x, pick(which == 3, 255i64, 256));
    } else {
        // `x <= -1` (`x + 1 <= 0`), refuted by `RW_LO` (`-x <= 0`).
        row1(&mut st, 1, x, 1);
    }
    let mut pf = Proof::new();
    let atom = pick(which == 2, flag, x);
    let kind = if hi {
        RW_HI
    } else {
        RW_LO
    };
    let n = leaf2(&mut pf, mult(1, atom, kind), mult(1, 0, RW_IN));
    end_tree(&mut pf, n, 0);
    return accepts(&tm, &st, &pf);
}

@test
fn atom_type_bounds() {
    assert(type_bound(VALID), "RW_LO refutes `u8 <= -1`");
    assert(type_bound(1), "RW_HI refutes `u8 >= 256`");
    assert(!type_bound(2), "RW_LO rejects a boolean atom");
    assert(!type_bound(3), "RW_HI does not refute `u8 >= 255`");
}

// `RW_EQ_LE` (`a - b <= 0` from fact `a == b`) refutes `a >= b + 1` (`-a + b + 1 <= 0`).
fn eq_le_row(which: u32) bool {
    let mut tm = Terms::new();
    let x = tm.var(32, false);
    let y = tm.var(32, false);
    let mut st = Stated::new();
    st.eqs.push(x as u64 << 32 | y as u64);
    let mut v = Vector::<LinTerm>::new();
    v.push(LinTerm { c: wide(-1), atom: x });
    v.push(LinTerm { c: Num::one(), atom: y });
    row(&mut st, &v, 1);
    let mut pf = Proof::new();
    pf.facts.push(Fact { a: x, b: y, p: 0, q: NONE, kind: F_IN });
    let kind = if which == 1 {
        RW_EQ_GE
    } else {
        RW_EQ_LE
    };
    let n = leaf2(&mut pf, mult(1, 0, RW_IN), mult(1, 0, kind));
    end_tree(&mut pf, n, 1);
    return accepts(&tm, &st, &pf);
}

// `F_TRANS` joins `x == y` and `y == z` into `x == z`, refuted against `z != x`.
fn trans_fact(which: u32) bool {
    let mut tm = Terms::new();
    let x = tm.var(W_OTHER, false);
    let y = tm.var(W_OTHER, false);
    let z = tm.var(W_OTHER, false);
    let w = tm.var(W_OTHER, false);
    let mut st = Stated::new();
    st.eqs.push(x as u64 << 32 | y as u64);
    st.eqs.push(pick(which == 1, w, y) as u64 << 32 | z as u64);
    st.neqs.push(z as u64 << 32 | x as u64);
    let mut pf = Proof::new();
    pf.facts.push(Fact { a: x, b: y, p: 0, q: NONE, kind: F_IN });
    pf.facts.push(Fact { a: pick(which == 1, w, y), b: z, p: 1, q: NONE, kind: F_IN });
    pf.facts.push(Fact { a: x, b: z, p: pick(which == 2, 2u32, 0), q: 1, kind: F_TRANS });
    pf.end = X_NEQ;
    pf.p = 2;
    pf.q = 0;
    return accepts(&tm, &st, &pf);
}

// `F_LIT` turns a stated boolean literal into `b == true` / `b == false`; joined with `b1 == b2` by
// `F_TRANS` it yields `true == false` (`X_CONST`).
fn lit_fact(which: u32) bool {
    let mut tm = Terms::new();
    let b1 = tm.var(W_BOOL, false);
    let b2 = tm.var(W_BOOL, false);
    let t = tm.boolean(true);
    let f = tm.boolean(false);
    let mut st = Stated::new();
    st.eqs.push(b1 as u64 << 32 | b2 as u64);
    st.lits.push(b1 as u64 << 1 | 1);
    st.lits.push(b2 as u64 << 1 | 0);
    let mut pf = Proof::new();
    pf.facts.push(Fact { a: b1, b: pick(which == 1, f, t), p: pick(which == 2, 5u32, 0), q: NONE, kind: F_LIT });
    pf.facts.push(Fact { a: b2, b: f, p: 1, q: NONE, kind: F_LIT });
    pf.facts.push(Fact { a: b1, b: b2, p: 0, q: NONE, kind: F_IN });
    pf.facts.push(Fact { a: t, b: b2, p: 0, q: 2, kind: F_TRANS });
    pf.facts.push(Fact { a: t, b: f, p: 3, q: 1, kind: F_TRANS });
    pf.end = X_CONST;
    pf.p = 4;
    pf.q = 0;
    return accepts(&tm, &st, &pf);
}

@test
fn eq_le_trans_and_lit_rules() {
    assert(eq_le_row(VALID), "RW_EQ_LE cancels `-x + y + 1 <= 0`");
    assert(!eq_le_row(1), "RW_EQ_GE has the opposite sign");
    assert(trans_fact(VALID), "F_TRANS joins `x == y` and `y == z`");
    assert(!trans_fact(1), "F_TRANS rejects facts with no shared term");
    assert(!trans_fact(2), "F_TRANS rejects self/forward fact reference");
    assert(lit_fact(VALID), "F_LIT joins boolean literals with their constants");
    assert(!lit_fact(1), "F_LIT rejects wrong boolean polarity");
    assert(!lit_fact(2), "F_LIT rejects out-of-range literal index");
}

@test
fn num_to_i128_opt_inline_and_big_boundaries() {
    let _tm = Terms::new();
    let i128_min = (1u128 << 127) as i128;
    let i128_max = ((1u128 << 127) - 1) as i128;
    let inline_cases: []i64 = [0, 1, -1, 42, -42, (1i64 << 62) - 1, -(1i64 << 62)];
    for i in 0..inline_cases.len() {
        let v = inline_cases[i];
        assert_eq(Num::from_i64(v).to_i128_opt(), Some(v));
    }
    assert_eq(Num::from_i64(i64::MAX).to_i128_opt(), Some(i64::MAX));
    assert_eq(Num::from_i64(i64::MIN).to_i128_opt(), Some(i64::MIN));
    let n_max = Num::from_u128_limbs(u64::MAX, 0x7FFFFFFFFFFFFFFFu64);
    assert_eq(n_max.to_i128_opt(), Some(i128_max));
    let n_min_pos = Num::from_u128_limbs(0, 0x8000000000000000u64).to_big();
    let n_min = Num::from_big(BigInt::zero().checked_sub(&n_min_pos).unwrap());
    assert_eq(n_min.to_i128_opt(), Some(i128_min));
    let one_big = BigInt::one();
    let above = n_max.to_big().checked_add(&one_big).unwrap();
    let below = n_min.to_big().checked_sub(&one_big).unwrap();
    assert_eq(Num::from_big(above).to_i128_opt(), None);
    assert_eq(Num::from_big(below).to_i128_opt(), None);
}
