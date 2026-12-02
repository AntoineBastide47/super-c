// Core IR loan-analysis precision tests: each case states what it checks; safety
// rejection, location-sensitive precision, two-phase behavior, or solver scaling, and runs the
// full move/loan pipeline on a lowered body. Snippets typecheck WITHOUT the production borrow pass,
// so rejection cases exercise this analysis alone; the reference solver must agree wherever it runs.
import driver_shim as shim;
import module::loader as loader;
import ast::ast as *;
import resolver::resolver as res;
import typechecker::typechecker as tc;
import ir::interp as iri;
import ir::lower as irl;
import ir::verify as irv;
import borrowck::move_paths as bmp;
import borrowck::facts as bfx;
import borrowck::dataflow as bdf;
import borrowck::loans as bln;
import borrowck::flow_ir as bfi;

fn t_resolve(p: &mut loader::Package, i: usize) bool {
    let pkg = p as *const loader::Package;
    let m = &mut p.modules[i];
    let src = m.source.as_str().ptr() as *const char;
    let len = m.source.len();
    let mut r = res::Resolver::new(
        unsafe &mut *(m.ast.get_mut() as *mut Ast),
        unsafe str::from_raw(src as *const u8, len),
        pkg,
    );
    r.resolve();
    let had = r.has_errors();
    if had {
        r.log_errors();
    }
    return !had;
}

// Type checking only: the production borrow pass stays off so rejection snippets still lower.
fn t_typecheck(p: &mut loader::Package, i: usize) bool {
    let pkg = p as *mut loader::Package;
    let m = &mut p.modules[i];
    let src = m.source.as_str().ptr() as *const char;
    let len = m.source.len();
    let mut t = tc::TypeChecker::new(m.ast.get_mut(), unsafe str::from_raw(src as *const u8, len), pkg);
    t.check();
    let had = t.has_errors();
    if had {
        t.log_errors();
    }
    return !had;
}

fn typed_package(src: str) loader::Package {
    let mut p = loader::package_from_source(src, "std", unsafe shim::sc_host_platform());
    assert(p.ok, "snippet parses");
    let pkg = (&mut p) as *mut loader::Package;
    let mut cirv = iri::interp_new(pkg);
    p.cir = &mut cirv;
    let n = p.modules.len();
    let mut ok = true;
    for i in 0..n {
        ok = t_resolve(&mut p, i) && ok;
    }
    assert(ok, "snippet resolves");
    for i in 0..n {
        ok = t_typecheck(&mut p, i) && ok;
    }
    assert(ok, "snippet typechecks");
    p.cir = null;
    return p;
}

fn find_fn(p: &loader::Package, name: str) NodeId {
    let u = p.modules.len() - 1;
    let a = unsafe &*p.module_ast_const(u as ModuleId);
    let src = p.modules.at(u).source.as_str();
    let items = a.at_const(a.root).as_data.program.items;
    for i in 0..items.len {
        let nid = unsafe a.list(items)[i as usize];
        if a.at_const(nid).kind != NodeKind::NODE_FUNCTION {
            continue;
        }
        let sp = a.at_const(a.ext(nid).function.name).as_data.name.text;
        if src.slice(sp.start as usize, sp.end as usize) == name {
            return nid;
        }
    }
    return NODE_NONE;
}

struct BorrowOut {
    pub moves: u32, // distinct move/init error sites
    pub conflicts: u32,
    pub escapes: u32,
}

// Lower `name`, run the full pipeline, and count DISTINCT error sites (loops and defers replay
// statements, so raw error records repeat).
fn analyze(p: &loader::Package, name: str) BorrowOut {
    let node = find_fn(p, name);
    assert(node != NODE_NONE, "function found");
    let u = (p.modules.len() - 1) as ModuleId;
    let mut lw = irl::Lowerer::new(p, u, node);
    assert(lw.lower_fn(node), "body lowers");
    let tp = unsafe (&*p.module_ast_const(u)).type_bound();
    assert(irv::verify(&lw.body, tp, p).len() == 0, "body verifies");
    let mut ow = bfx::Owner::new(p);
    let forest = bmp::MoveForest::build(&lw.body);
    let bfacts = ow.generate(&lw.body, &forest);
    let cfg = bdf::build_cfg(&lw.body);
    let lv = bdf::solve_liveness(&bfacts, &cfg);
    let mv = bdf::solve_moves(&lw.body, &forest, &bfacts, &cfg);
    let sv = bln::solve(&lw.body, &bfacts, &cfg, &lv);
    let mut out = BorrowOut { moves: 0, conflicts: 0, escapes: 0 };
    let mut seen = Vector::<u64>::new();
    for e in 0..mv.errs.len() {
        let er = *mv.errs.at(e);
        let key = er.kind as u64 << 32 | er.span.start as u64;
        let mut dup = false;
        for k in 0..seen.len() {
            if seen[k] == key {
                dup = true;
            }
        }
        if !dup {
            seen.push(key);
            out.moves += 1;
        }
    }
    for e in 0..sv.errs.len() {
        let er = *sv.errs.at(e);
        let key = 0x8000000000000000u64 | er.kind as u64 << 32 | er.span.start as u64;
        let mut dup = false;
        for k in 0..seen.len() {
            if seen[k] == key {
                dup = true;
            }
        }
        if dup {
            continue;
        }
        seen.push(key);
        if er.kind == bln::BE_CONFLICT {
            out.conflicts += 1;
        } else {
            assert(er.kind == bln::BE_ESCAPE, "solver error kinds are conflict or escape");
            out.escapes += 1;
        }
    }
    return out;
}

// The typed-IR feature bits of `name` (the loan-skip predicate's only input besides the signature).
fn features_of(p: &loader::Package, name: str) u32 {
    let node = find_fn(p, name);
    assert(node != NODE_NONE, "function found");
    let u = (p.modules.len() - 1) as ModuleId;
    let mut lw = irl::Lowerer::new(p, u, node);
    assert(lw.lower_fn(node), "body lowers");
    let mut ow = bfx::Owner::new(p);
    return bfi::body_features(&mut ow, &lw.body);
}

const fn clean(o: &BorrowOut) bool {
    return o.moves == 0 && o.conflicts == 0 && o.escapes == 0;
}

// The optimized and reference solvers must produce identical required-point sets per loan, in the
// row representation the optimized solver picks.
fn ref_agrees(p: &loader::Package, name: str) bool {
    let node = find_fn(p, name);
    let u = (p.modules.len() - 1) as ModuleId;
    let mut lw = irl::Lowerer::new(p, u, node);
    assert(lw.lower_fn(node), "body lowers");
    let mut ow = bfx::Owner::new(p);
    let forest = bmp::MoveForest::build(&lw.body);
    let bfacts = ow.generate(&lw.body, &forest);
    let cfg = bdf::build_cfg(&lw.body);
    let lv = bdf::solve_liveness(&bfacts, &cfg);
    let rr = bln::solve_reference(&lw.body, &bfacts, &cfg, &lv);
    let mut sv = bln::solve(&lw.body, &bfacts, &cfg, &lv);
    let mut same = true;
    for li in 0..bfacts.loans.len() {
        let row = sv.required(li as u32);
        for p in 0..bfacts.npoints {
            let want = (*rr.required.at((li as u32 * rr.pwords + p / 64) as usize) >> (p & 63) as u64 & 1u64) != 0;
            if sv.req_at(row, p) != want {
                same = false;
            }
        }
    }
    return same;
}

const CORE_CASES_SRC: str = M"(struct S { pub v: Vector<u8> }
struct P { pub a: String, pub b: String }
struct Pi { pub a: i32, pub b: i32 }
struct W { pub v: i32 }
fn take(s: String) { s.free(); }
fn takep(p: P) { let _ = p; }
fn c_use_after_move() i32 { let s = String::new(); take(s); let n = s.len(); return n as i32; }
fn c_raw_ptr_free(g: *mut S) { let s = String::new(); g.free(); let mut ga = Global {}; unsafe ga.dealloc(g, sizeof(S), alignof(S)); let _ = s.len(); }
fn c_cond_move(c: bool) usize { let s = String::new(); if c { take(s); } return s.len(); }
fn c_loop_move(n: i32) { let s = String::new(); let mut i = 0; while i < n { take(s); i += 1; } }
fn c_partial_move() i32 { let p = P { a: String::new(), b: String::new() }; take(p.a); takep(p); return 0; }
fn c_cond_uninit(c: bool) i32 { let x: i32; if c { x = 1; } return x; }
fn c_overlap_mut() i32 { let mut x = 1; let a = &mut x; let b = &mut x; *a = 2; *b = 3; return x; }
fn c_shared_write() i32 { let mut x = 1; let r = &x; x = 2; return *r; }
fn c_branch_kill(c: bool) i32 { let mut x = 1; let mut y = 2; let mut r = &x; if c { return *r; } r = &y; x = 3; return *r + x; }
fn c_loop_reassign(n: i32) i32 { let mut x = 1; let y = 2; let mut r = &y; let mut acc = 0; let mut i = 0; while i < n { x += 1; r = &x; acc += *r; i += 1; } return acc; }
fn c_same_field_mut() i32 { let mut p = Pi { a: 1, b: 2 }; let ra = &mut p.a; let rb = &mut p.a; *ra = 3; *rb = 4; return p.a; }
fn c_reborrow_ok() i32 { let mut x = 1; let r = &mut x; let r2 = &mut *r; *r2 = 5; *r = 6; return x; }
fn c_reborrow_bad() i32 { let mut x = 1; let r = &mut x; let r2 = &mut *r; *r = 6; *r2 = 5; return x; }
fn c_local_escape() &i32 { let x = 1; return &x; }
fn c_arg_passthrough(w: &W) &i32 { return &w.v; }
fn c_closure_ok() i32 { let mut x = 1; let c = || { x += 1; }; c(); x += 2; return x; }
fn c_closure_conflict() i32 { let mut x = 1; let c = || { x += 1; }; x += 2; c(); return x; }
fn main() i32 { return 0; }
)";

@test
fn move_and_loan_precision() {
    let p = typed_package(CORE_CASES_SRC);
    assert_eq(analyze(&p, "c_use_after_move").moves, 1);
    let r_raw = analyze(&p, "c_raw_ptr_free");
    assert(clean(&r_raw), "freeing through a raw pointer does not consume it");
    assert_eq(analyze(&p, "c_cond_move").moves, 1);
    assert(analyze(&p, "c_loop_move").moves != 0, "loop move reported");
    assert_eq(analyze(&p, "c_partial_move").moves, 1);
    assert_eq(analyze(&p, "c_cond_uninit").moves, 1);
    assert_eq(analyze(&p, "c_overlap_mut").conflicts, 1);
    assert_eq(analyze(&p, "c_shared_write").conflicts, 1);
    let r_bk = analyze(&p, "c_branch_kill");
    assert(clean(&r_bk), "replaced reference frees the source");
    let r_lr = analyze(&p, "c_loop_reassign");
    assert(clean(&r_lr), "per-iteration reference is clean");
    assert_eq(analyze(&p, "c_same_field_mut").conflicts, 1);
    let r_rb = analyze(&p, "c_reborrow_ok");
    assert(clean(&r_rb), "sequential reborrow accepted");
    assert_eq(analyze(&p, "c_reborrow_bad").conflicts, 1);
    assert_eq(analyze(&p, "c_local_escape").escapes, 1);
    let r_ap = analyze(&p, "c_arg_passthrough");
    assert(clean(&r_ap), "argument reborrow returns");
    let r_co = analyze(&p, "c_closure_ok");
    assert(clean(&r_co), "closure mutable capture released after last call");
    assert_eq(analyze(&p, "c_closure_conflict").conflicts, 1);
}

@test
fn many_loans_scale() {
    // Solver scaling: enough live loans to spill the one-word loan set, both clean and with a
    // conflict planted on loan #68 (word 1 of the bitset).
    let mut src = String::from_str("fn ok_70() i32 { let mut acc = 0;\n");
    for i in 0..70 {
        src.format_into("let x{} = {}; let r{} = &x{};\n", i, i, i, i);
    }
    for i in 0..70 {
        src.format_into("acc += *r{};\n", i);
    }
    src.push_str("return acc; }\nfn bad_70() i32 { let mut acc = 0;\n");
    for i in 0..70 {
        src.format_into("let mut x{} = {}; let r{} = &x{};\n", i, i, i, i);
    }
    src.push_str("x68 = 99;\n");
    for i in 0..70 {
        src.format_into("acc += *r{};\n", i);
    }
    src.push_str("return acc; }\nfn main() i32 { return 0; }\n");
    let p = typed_package(&src);
    let r_ok70 = analyze(&p, "ok_70");
    assert(clean(&r_ok70), "dense loan set accepted");
    assert_eq(analyze(&p, "bad_70").conflicts, 1);
}

@test
fn reference_solver_agrees() {
    // Implementation fidelity: diamonds, loops, kills, reborrows, and two-phase shapes produce
    // identical required-point sets in both solvers.
    let p = typed_package(
        "fn f(c: bool, n: i32) i32 { let mut x = 1; let mut y = 2; let mut r = &x; if c { r = &y; } let mut acc = 0; let mut i = 0; while i < n { acc += *r; r = &x; i += 1; } let m = &mut x; *m = 4; return acc + x; }\nfn g() i32 { let mut v = Vector::<usize>::new(); v.push(v.len()); let mut x = 5; let r = &mut x; let r2 = &mut *r; *r2 = 6; return x; }\nfn main() i32 { return f(true, 2) + g(); }",
    );
    assert(ref_agrees(&p, "f"), "required sets agree");
    assert(ref_agrees(&p, "g"), "reborrow and two-phase shapes agree");
}

// Solve `name` with sparse and with dense rows: the two must agree (`Solver::assert_agrees`).
// Returns the error count and whether the default row choice is sparse.
fn rows_agree(p: &loader::Package, name: str) (usize, bool) {
    let node = find_fn(p, name);
    let u = (p.modules.len() - 1) as ModuleId;
    let mut lw = irl::Lowerer::new(p, u, node);
    assert(lw.lower_fn(node), "body lowers");
    let mut ow = bfx::Owner::new(p);
    let forest = bmp::MoveForest::build(&lw.body);
    let bfacts = ow.generate(&lw.body, &forest);
    let cfg = bdf::build_cfg(&lw.body);
    let lv = bdf::solve_liveness(&bfacts, &cfg);
    let mut sp = bln::Solver::empty();
    sp.build_rows(&lw.body, &bfacts, &cfg, &lv, true);
    let mut dn = bln::Solver::empty();
    dn.build_rows(&lw.body, &bfacts, &cfg, &lv, false);
    sp.assert_agrees(&mut dn);
    let dflt = bln::solve(&lw.body, &bfacts, &cfg, &lv);
    return (sp.errs.len(), dflt.sparse);
}

@test
fn sparse_rows_agree_with_dense() {
    // Implementation fidelity: interval and point-list rows find the same errors, required points,
    // live points and in-scope bits as the dense bitsets, on small shapes and on a body large
    // enough that the default takes the sparse rows.
    let p = typed_package(
        "fn f(c: bool, n: i32) i32 { let mut x = 1; let mut y = 2; let mut r = &x; if c { r = &y; } let mut acc = 0; let mut i = 0; while i < n { acc += *r; r = &x; i += 1; } let m = &mut x; *m = 4; return acc + x; }\nfn g() i32 { let mut v = Vector::<usize>::new(); v.push(v.len()); let e = v.at(0); v.push(2); let mut x = 5; let r = &mut x; let r2 = &mut *r; *r2 = 6; return x + *e as i32; }\nfn h() &i32 { let x = 1; return &x; }\nfn main() i32 { return f(true, 2) + g() + *h(); }",
    );
    let (fe, _) = rows_agree(&p, "f");
    assert(fe == 0, "the loop shape is accepted");
    let (ge, _) = rows_agree(&p, "g");
    assert(ge != 0, "the push while an element is borrowed is rejected");
    let (he, _) = rows_agree(&p, "h");
    assert(he != 0, "the local escape is rejected");
    let mut src = String::from_str("fn main() i32 { let mut a = 1; let mut s = 0; let c = s == 0;\n");
    for k in 0..400 {
        src.push_str(format("let r{} = &a; if c {{ s += 1; }} a = a + 1; s = s + *r{};\n", k, k).as_str());
    }
    src.push_str("return s; }\n");
    let q = typed_package(&src);
    let (le, lsparse) = rows_agree(&q, "main");
    assert(lsparse, "the long body takes the sparse rows");
    assert(le == 400, "every write under a live borrow is rejected");
}

@test
fn out_of_order_accesses_solve_in_point_order() {
    // Implementation fidelity: the fact walk records some accesses of a loop that borrows an element
    // and can `break` out of point order. The liveness replay sorts them by point (a stable counting
    // sort, linear in records and points): the sparse, dense and reference rows agree, the loops are
    // accepted and the conflict after them is found.
    let lp = "for k in 0..src.len() { if dst.len() >= 8 { break; } let d = src.index_mut(k); dst.push(D { start: d.start, msg: replace(&mut d.msg, String::new()) }); }\n";
    let mut src = String::from_str("struct D { pub start: u32, pub msg: String }\n");
    src.push_str("fn f(dst: &mut Vector<D>, src: &mut Vector<D>) {\n");
    for _k in 0..200 {
        src.push_str(lp);
    }
    src.push_str("}\nfn g(src: &mut Vector<D>) { let mut v = Vector::<D>::new(); let dst = &mut v;\n");
    src.push_str(lp);
    src.push_str("let e = v.index_mut(0); let n = v.len(); e.start = n as u32; }\n");
    src.push_str(
        "fn main() i32 { let mut a = Vector::<D>::new(); let mut b = Vector::<D>::new(); f(&mut a, &mut b); g(&mut b); return 0; }\n",
    );
    let p = typed_package(&src);
    let u = (p.modules.len() - 1) as ModuleId;
    for (name, expect_late, expect_err) in [("f", true, false), ("g", false, true)] {
        let node = find_fn(&p, name);
        let mut lw = irl::Lowerer::new(&p, u, node);
        assert(lw.lower_fn(node), "body lowers");
        let mut ow = bfx::Owner::new(&p);
        let forest = bmp::MoveForest::build(&lw.body);
        let bfacts = ow.generate(&lw.body, &forest);
        if expect_late {
            let mut late: u32 = 0;
            let mut hi: u32 = 0;
            for i in 0..bfacts.accesses.len() {
                let pt = bfacts.accesses.at(i).point;
                if pt < hi {
                    late += 1;
                }
                hi = hi.max(pt);
            }
            assert(late >= 200, "each loop records an access out of point order");
        }
        let cfg = bdf::build_cfg(&lw.body);
        let lv = bdf::solve_liveness(&bfacts, &cfg);
        let mut sp = bln::Solver::empty();
        sp.build_rows(&lw.body, &bfacts, &cfg, &lv, true);
        let mut dn = bln::Solver::empty();
        dn.build_rows(&lw.body, &bfacts, &cfg, &lv, false);
        sp.assert_agrees(&mut dn);
        let mut dflt = bln::solve(&lw.body, &bfacts, &cfg, &lv);
        let rr = bln::solve_reference(&lw.body, &bfacts, &cfg, &lv);
        for li in 0..bfacts.loans.len() {
            let row = dflt.required(li as u32);
            for pt in 0..bfacts.npoints {
                let want = (*rr.required.at((li as u32 * rr.pwords + pt / 64) as usize) >> (pt & 63) as u64 & 1u64) != 0;
                assert(dflt.req_at(row, pt) == want, "required sets agree");
            }
        }
        if expect_err {
            assert(sp.errs.len() != 0, "the use of the vector while an element is borrowed is rejected");
        } else {
            assert(sp.errs.len() == 0, "the loops are accepted");
            assert(dflt.sparse, "the long body takes the sparse rows");
        }
    }
}

@test
fn entry_point_has_no_loan_in_scope() {
    // Implementation fidelity: the replay before a block's first point applies none of the block's
    // facts, so a loan issued later in the entry block is not in scope at point 0, and it is in
    // scope right after its issue.
    let p = typed_package("fn main() i32 { let mut x = 1; let r = &mut x; *r = 2; return x; }");
    let node = find_fn(&p, "main");
    let u = (p.modules.len() - 1) as ModuleId;
    let mut lw = irl::Lowerer::new(&p, u, node);
    assert(lw.lower_fn(node), "body lowers");
    let mut ow = bfx::Owner::new(&p);
    let forest = bmp::MoveForest::build(&lw.body);
    let bfacts = ow.generate(&lw.body, &forest);
    let cfg = bdf::build_cfg(&lw.body);
    let lv = bdf::solve_liveness(&bfacts, &cfg);
    let mut sp = bln::Solver::empty();
    sp.build_rows(&lw.body, &bfacts, &cfg, &lv, true);
    assert(bfacts.loans.len() != 0, "the body borrows");
    for li in 0..bfacts.loans.len() {
        let ip = bfacts.loans.at(li).issued_at;
        assert(ip > 0 && sp.point_block[ip as usize] == 0, "the loan issues inside the entry block");
        assert(!sp.in_scope(li as u32, 0), "nothing is in scope before the entry block's first point");
        assert(!sp.in_scope(li as u32, ip), "a loan is not in scope before its own issue");
        assert(sp.in_scope(li as u32, ip + 1), "a loan is in scope after its issue");
    }
}

const FEATURES_SRC: str = M"(fn f_plain(a: i32, b: i32) i32 { let c = a + b; return c * 2; }
fn f_param(r: &i32) i32 { return *r + 1; }
fn f_ref() i32 { let x = 1; let r = &x; return *r; }
fn name() str { return "abc"; }
fn f_carrier() usize { let s = name(); return s.len(); }
fn f_generic<T>(x: T) T { let y = x; return y; }
fn f_owned() usize { let s = String::new(); let n = s.len(); return n; }
fn f_uninit(c: bool) i32 { let x: i32; if c { x = 1; } else { x = 2; } return x; }
fn f_closure() i32 { let x = 1; let c = || x + 1; return c(); }
fn main() i32 { return 0; }
)";

@test
fn body_feature_bits() {
    let p = typed_package(FEATURES_SRC);

    // No carrier, no borrow op, no owned local, no split init: every stage may skip.
    let f0 = features_of(&p, "f_plain");
    assert(f0 == 0, "no feature bit set");
    assert(bfi::loan_skip(f0), "loan skip allowed");
    assert(bfi::stage_skip(f0), "stage skip allowed");

    // A reference parameter sets both carrier and borrowed-param; only loan skip is withheld.
    let f1 = features_of(&p, "f_param");
    assert((f1 & bfi::FT_BORROWED_PARAM) != 0, "borrowed param bit");
    assert((f1 & bfi::FT_CARRIER) != 0, "carrier bit");
    assert((f1 & bfi::FT_BORROW_OP) == 0, "no borrow op in the body");
    assert(!bfi::loan_skip(f1), "loan skip withheld");

    // `&x` is a borrow operation whatever the local types say.
    let f2 = features_of(&p, "f_ref");
    assert((f2 & bfi::FT_BORROW_OP) != 0, "borrow op bit");
    assert(!bfi::loan_skip(f2), "loan skip withheld");

    // A view obtained from a call holds the loan skip via carrier bit alone.
    let f3 = features_of(&p, "f_carrier");
    assert((f3 & bfi::FT_BORROWED_PARAM) == 0, "no borrowed parameter");
    assert((f3 & bfi::FT_BORROW_OP) == 0, "no borrow op");
    assert((f3 & bfi::FT_CARRIER) != 0, "carrier bit");
    assert(!bfi::loan_skip(f3), "the carrier withholds the loan skip");

    // An unresolved type parameter withholds the loan skip even with no other bit set.
    let f4 = features_of(&p, "f_generic");
    assert((f4 & bfi::FT_GENERIC) != 0, "generic bit");
    assert(!bfi::loan_skip(f4), "loan skip withheld");
    assert(bfi::loan_skip(f4 & ~bfi::FT_GENERIC), "the generic bit is the only holder");

    // No reference anywhere, but an owning local: loans may skip, move stages may not.
    let f5 = features_of(&p, "f_owned");
    assert((f5 & bfi::FT_OWNED) != 0, "owned bit");
    assert(bfi::loan_skip(f5), "loan skip allowed");
    assert(!bfi::stage_skip(f5), "stage skip withheld");

    // A declaration initialized later needs init dataflow even with plain types.
    let f6 = features_of(&p, "f_uninit");
    assert((f6 & bfi::FT_UNINIT) != 0, "uninit bit");
    assert(bfi::loan_skip(f6), "loan skip allowed");
    assert(!bfi::stage_skip(f6), "stage skip withheld");

    // A closure value can hold captured borrows: it withholds the loan skip.
    let f7 = features_of(&p, "f_closure");
    assert((f7 & bfi::FT_BORROW_OP) != 0, "borrow op bit");
    assert(!bfi::loan_skip(f7), "loan skip withheld");
}
