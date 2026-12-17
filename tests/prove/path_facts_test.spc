// Incremental path e-graph (`PathFacts`) and unit-conjunction `Solver::implies` unit tests:
// congruence closure, undo-trail prefix rewind, interval/difference bounds, `W_NAT` non-negativity,
// i64/i128 overflow edge cases, linear definitions, and NaN/soundness rejection.
import prove::terms as *;
import prove::path_facts as *;
import prove::solver as sv0;

fn call1(tm: &mut Terms, key: u64, a: u32) u32 {
    let mut xs = Vector::<u32>::new();
    xs.push(a);
    return tm.call(key, &xs, W_INT, true);
}

@test
fn path_facts_congruence_and_rewind() {
    let mut tm = Terms::new();
    let a = tm.var(W_INT, true);
    let b = tm.var(W_INT, true);
    let c = tm.var(W_INT, true);
    let fa = call1(&mut tm, 101, a);
    let fb = call1(&mut tm, 101, b);
    let fc = call1(&mut tm, 101, c);
    let gfa = call1(&mut tm, 202, fa);
    let gfb = call1(&mut tm, 202, fb);
    let gfc = call1(&mut tm, 202, fc);

    let eq_ab = tm.cmp(T_EQ, a, b);
    let eq_bc = tm.cmp(T_EQ, b, c);
    let eq_fa_fb = tm.cmp(T_EQ, fa, fb);
    let eq_gfa_gfb = tm.cmp(T_EQ, gfa, gfb);
    let eq_gfa_gfc = tm.cmp(T_EQ, gfa, gfc);
    let eq_a_c = tm.cmp(T_EQ, a, c);

    let mut pf = PathFacts::new();
    let mut pc = Vector::<u32>::new();
    pc.push(eq_ab);
    pf.sync(&tm, &pc);

    assert(pf.same(a, b), "a == b merged");
    assert(!pf.same(a, c), "a != c before b == c");
    assert(pf.entails(&tm, eq_fa_fb), "congruence derives f(a) == f(b)");
    assert(pf.entails(&tm, eq_gfa_gfb), "nested congruence derives g(f(a)) == g(f(b))");
    assert(!pf.entails(&tm, eq_gfa_gfc), "g(f(a)) != g(f(c)) before b == c");

    // Extend path with `b == c` -> transitive merge + congruence.
    pc.push(eq_bc);
    pf.sync(&tm, &pc);
    assert(pf.same(a, c), "transitivity derives a == c");
    assert(pf.entails(&tm, eq_gfa_gfc), "transitivity + congruence derives g(f(a)) == g(f(c))");

    // Rewind `b == c` (longest-common-prefix undo) and verify no leaked equality or congruence.
    pc.pop();
    pf.sync(&tm, &pc);
    assert(pf.same(a, b), "prefix fact a == b preserved after rewind");
    assert(!pf.same(a, c), "a == c undone after rewind");
    assert(!pf.entails(&tm, eq_a_c), "entails(a == c) false after rewind");
    assert(!pf.entails(&tm, eq_gfa_gfc), "g(f(a)) == g(f(c)) undone after rewind");
    assert(pf.entails(&tm, eq_gfa_gfb), "g(f(a)) == g(f(b)) preserved after rewind");
}

@test
fn path_facts_bounds_diff_and_nat() {
    let mut tm = Terms::new();
    let x = tm.var(W_INT, true);
    let y = tm.var(W_INT, true);
    let z = tm.var(W_INT, true);
    let n = tm.var(W_NAT, false);
    let zero = tm.int(wide(0), W_INT, true);
    let one = tm.int(wide(1), W_INT, true);
    let three = tm.int(wide(3), W_INT, true);
    let four = tm.int(wide(4), W_INT, true);
    let six = tm.int(wide(6), W_INT, true);
    let seven = tm.int(wide(7), W_INT, true);

    let x_ge_0 = tm.cmp(T_LE, zero, x);
    let x_ne_0 = tm.cmp(T_NE, x, zero);
    let x_ge_1 = tm.cmp(T_LE, one, x);
    let x_ge_2 = tm.cmp(T_LE, tm.int(wide(2), W_INT, true), x);
    let x_sub_y = tm.arith(T_SUB, x, y, W_INT, true);
    let y_sub_z = tm.arith(T_SUB, y, z, W_INT, true);
    let x_sub_z = tm.arith(T_SUB, x, z, W_INT, true);
    let d1 = tm.cmp(T_LE, x_sub_y, three);
    let d2 = tm.cmp(T_LE, y_sub_z, four);
    let goal_le7 = tm.cmp(T_LE, x_sub_z, seven);
    let goal_le6 = tm.cmp(T_LE, x_sub_z, six);
    let nat_plus1 = tm.arith(T_ADD, one, n, W_INT, true);
    let nat_pos = tm.cmp(T_LE, one, nat_plus1);
    let nat_eq0 = tm.cmp(T_EQ, nat_plus1, zero);

    let mut pf = PathFacts::new();
    let mut pc = Vector::<u32>::new();
    pc.push(x_ge_0);
    pc.push(x_ne_0);
    pc.push(d1);
    pc.push(d2);
    pf.sync(&tm, &pc);

    assert(pf.entails(&tm, x_ge_1), "x >= 0 && x != 0 tightens to x >= 1");
    assert(!pf.entails(&tm, x_ge_2), "x >= 0 && x != 0 does not entail x >= 2");
    assert(pf.entails(&tm, goal_le7), "difference BFS derives x - z <= 7");
    assert(!pf.entails(&tm, goal_le6), "difference BFS rejects x - z <= 6");
    assert(pf.entails(&tm, nat_pos), "W_NAT implies 1 + n >= 1");
    assert(pf.refutes(&tm, nat_eq0), "W_NAT refutes 1 + n == 0");

    // Extreme i64 bounds must not overflow or falsely entail contradiction.
    let big_max = tm.int(wide(i64::MAX), W_INT, true);
    let big_min = tm.int(wide(i64::MIN), W_INT, true);
    let u = tm.var(W_INT, true);
    let v = tm.var(W_INT, true);
    let mut pc2 = Vector::<u32>::new();
    pc2.push(tm.cmp(T_LE, u, big_max));
    pc2.push(tm.cmp(T_LE, big_min, v));
    pc2.push(tm.cmp(T_NE, u, big_max));
    pf.sync(&tm, &pc2);
    assert(!pf.unsat, "extreme i64 bounds remain satisfiable");
    let u_le_v = tm.cmp(T_LE, u, v);
    assert(!pf.entails(&tm, u_le_v), "u <= MAX - 1 and v >= MIN does not entail u <= v");
}

@test
fn path_facts_lin_def_and_unsat_rewind() {
    let mut tm = Terms::new();
    let x = tm.var(W_INT, true);
    let y = tm.var(W_INT, true);
    let z = tm.var(W_INT, true);
    let one = tm.int(wide(1), W_INT, true);
    let two = tm.int(wide(2), W_INT, true);
    let two_x = tm.arith(T_MUL, two, x, W_INT, true);
    let two_x_p1 = tm.arith(T_ADD, two_x, one, W_INT, true);
    let y_m1 = tm.arith(T_SUB, y, one, W_INT, true);

    let eq1 = tm.cmp(T_EQ, y, two_x_p1);
    let eq2 = tm.cmp(T_EQ, z, y_m1);
    let goal_ok = tm.cmp(T_EQ, z, two_x);
    let goal_bad = tm.cmp(T_EQ, z, two_x_p1);

    let mut pf = PathFacts::new();
    let mut pc = Vector::<u32>::new();
    pc.push(eq1);
    pc.push(eq2);
    pf.sync(&tm, &pc);

    assert(!pf.unsat, "linear defs are consistent");
    assert(pf.entails(&tm, goal_ok), "lin_def rewrites z == y - 1 == 2 * x");
    assert(!pf.entails(&tm, goal_bad), "lin_def rejects z == 2 * x + 1");

    // Push contradiction, verify `unsat`, then pop and verify `unsat` clears.
    pc.push(tm.cmp(T_NE, z, two_x));
    pf.sync(&tm, &pc);
    assert(pf.unsat, "contradictory disequality marks path unsat");

    pc.pop();
    pf.sync(&tm, &pc);
    assert(!pf.unsat, "rewinding contradiction restores sat state");
    assert(!pf.entails(&tm, goal_bad), "false goal rejected again after unsat rewind");
}

@test
fn path_facts_float_nan_and_unit_lits_soundness() {
    let mut tm = Terms::new();
    // IEEE-754 f32 reflexivity (`x == x` via `T_FEQ`) is false for NaN and must be rejected.
    let fx = tm.var(32, false);
    let feq_xx = tm.fcmp(T_FEQ, fx, fx, FD32);

    let mut pf = PathFacts::new();
    let pc = Vector::<u32>::new();
    pf.sync(&tm, &pc);
    assert(!pf.entails(&tm, feq_xx), "PathFacts never claims T_FEQ(x, x) for NaN-able float");

    // Unit-conjunction Solver::implies fast path: valid linear + congruence + single int_neq,
    // and rejection of invalid claims and float reflexivity.
    let mut sv = sv0::Solver::new();
    let a = tm.var(W_INT, true);
    let b = tm.var(W_INT, true);
    let c = tm.var(W_INT, true);
    let fa = call1(&mut tm, 303, a);
    let fb = call1(&mut tm, 303, b);
    let one = tm.int(wide(1), W_INT, true);
    let a_p1 = tm.arith(T_ADD, a, one, W_INT, true);
    let b_p1 = tm.arith(T_ADD, b, one, W_INT, true);

    let mut hyps = Vector::<u32>::new();
    hyps.push(tm.cmp(T_EQ, a, b));
    hyps.push(tm.cmp(T_LE, b, c));
    let g_cong = tm.cmp(T_EQ, fa, fb);
    let g_lin = tm.cmp(T_EQ, a_p1, b_p1);
    let g_le = tm.cmp(T_LE, a, c);
    let g_lt = tm.cmp(T_LT, a, c);
    assert(sv.implies(&tm, &hyps, g_cong, false), "unit_lits proves congruence equality");
    assert(sv.implies(&tm, &hyps, g_lin, false), "unit_lits proves linear equality");
    assert(sv.implies(&tm, &hyps, g_le, false), "unit_lits proves transitive bound");
    assert(!sv.implies(&tm, &hyps, g_lt, false), "unit_lits rejects strict bound");
    assert(!sv.implies(&tm, &hyps, feq_xx, true), "unit_lits rejects NaN float reflexivity");
}

@test
fn path_facts_descent_helpers_and_terms_reset_fast() {
    let mut tm = Terms::new();
    let x = tm.var(W_INT, true);
    let y = tm.var(W_INT, true);
    let z = tm.var(W_INT, true);
    let w = tm.var(W_INT, true);
    let zero = tm.int(wide(0), W_INT, true);
    let two = tm.int(wide(2), W_INT, true);
    let three = tm.int(wide(3), W_INT, true);
    let five = tm.int(wide(5), W_INT, true);

    let mut pf = PathFacts::new();
    let mut pc = Vector::<u32>::new();
    pc.push(tm.cmp(T_LE, three, x));
    pc.push(tm.cmp(T_LE, zero, y));
    pc.push(tm.cmp(T_LE, y, two));
    pc.push(tm.cmp(T_LE, zero, z));
    pc.push(tm.cmp(T_LE, z, three));
    pc.push(tm.cmp(T_LE, five, w));
    pf.sync(&tm, &pc);

    assert(pf.entails_ge_const(&tm, x, 3), "x >= 3 entails_ge_const(3)");
    assert(pf.entails_ge_const(&tm, x, 0), "x >= 3 entails_ge_const(0)");
    assert(!pf.entails_ge_const(&tm, x, 4), "x >= 3 does not entail_ge_const(4)");

    // Multi-child linear sum (3 terms: y + z - w <= 0 since y <= 2, z <= 3, w >= 5).
    let yz = tm.arith(T_ADD, y, z, W_INT, true);
    let yz_le_w = tm.cmp(T_LE, yz, w);
    let yz_lt_w = tm.cmp(T_LT, yz, w);
    assert(pf.entails(&tm, yz_le_w), "entails_lin_le proves y + z <= w");
    assert(!pf.entails(&tm, yz_lt_w), "entails_lin_le rejects strict y + z < w");

    // Verify `Terms::reset_fast` clears interning cleanly without stale term hits.
    tm.reset_fast();
    let x2 = tm.var(W_INT, true);
    let y2 = tm.var(W_INT, true);
    let eq2 = tm.cmp(T_EQ, x2, y2);
    assert(x2 != y2, "fresh vars after reset_fast remain distinct");
    let pc2 = Vector::<u32>::new();
    pf.reset();
    pf.sync(&tm, &pc2);
    assert(!pf.entails(&tm, eq2), "reset_fast does not retain stale facts");
}

@test
fn incremental_sat_and_diff_i64_escalation() {
    let mut tm = Terms::new();
    let mut sv = sv0::Solver::new();

    let a = tm.var(W_INT, true);
    let b = tm.var(W_INT, true);
    let c = tm.var(W_INT, true);
    let p = tm.var(1, false);
    let q = tm.var(1, false);
    let zero = tm.int(wide(0), W_INT, true);
    let one = tm.int(wide(1), W_INT, true);

    // Non-unit disjunctive queries exercising incremental SAT (`seal_inc` + `solve_inc` + `covered_inc`):
    // Start with `p || q` and `p ==> a <= b`, `q ==> a <= b`, then switch goals and extend `hyps`.
    let a_le_b = tm.cmp(T_LE, a, b);
    let b_le_c = tm.cmp(T_LE, b, c);
    let a_le_c = tm.cmp(T_LE, a, c);
    let a_lt_c = tm.cmp(T_LT, a, c);
    let p_or_q = tm.or(p, q);
    let np_or_ab = tm.or(tm.not(p), a_le_b);
    let nq_or_ab = tm.or(tm.not(q), a_le_b);

    let mut hyps = Vector::<u32>::new();
    hyps.push(p_or_q);
    hyps.push(np_or_ab);
    hyps.push(nq_or_ab);
    assert(sv.implies(&tm, &hyps, a_le_b, false), "incremental SAT proves disjunctive a <= b");
    assert(!sv.implies(&tm, &hyps, a_le_c, false), "incremental SAT rejects unproved a <= c on same hyps");

    // Monotonically extend `hyps` with `b <= c`: reuses incremental SAT session + learned clauses.
    hyps.push(b_le_c);
    assert(sv.implies(&tm, &hyps, a_le_c, false), "incremental SAT proves a <= c after extending hyps");
    assert(!sv.implies(&tm, &hyps, a_lt_c, false), "incremental SAT rejects strict a < c after extending hyps");

    // Difference-logic i64 cycle (negative cycle) AND overflow escalation to full Num/Q Simplex.
    let mut dhyps = Vector::<u32>::new();
    dhyps.push(tm.cmp(T_LT, a, b));
    dhyps.push(tm.cmp(T_LT, b, c));
    dhyps.push(tm.cmp(T_LT, c, a));
    let goal_false = tm.cmp(T_EQ, zero, one);
    assert(sv.implies(&tm, &dhyps, goal_false, false), "diff_i64 certifies 3-cycle a < b < c < a");

    // Overflow escalation: constants beyond `i64` inline range (`i64::MAX`) must escalate cleanly
    // to full `Num`/`Q` Simplex without panicking or losing soundness.
    let x = tm.var(W_INT, true);
    let y = tm.var(W_INT, true);
    let big = tm.int(wide(i64::MAX), W_INT, true);
    let x_sub_y = tm.arith(T_SUB, x, y, W_INT, true);
    let y_sub_x = tm.arith(T_SUB, y, x, W_INT, true);
    let mut big_hyps = Vector::<u32>::new();
    big_hyps.push(tm.cmp(T_LE, x_sub_y, big));
    big_hyps.push(tm.cmp(T_LE, y_sub_x, big));
    assert(!sv.implies(&tm, &big_hyps, goal_false, false), "big i64 difference bounds remain satisfiable");
    let big_m1 = tm.int(wide(i64::MAX) + wide(1), W_INT, true);
    big_hyps.push(tm.cmp(T_LE, big_m1, x_sub_y));
    assert(sv.implies(&tm, &big_hyps, goal_false, false), "big difference contradiction escalates cleanly to Num/Q");
}
