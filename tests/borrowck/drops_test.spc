// Drop-elaboration cases: partial moves, early returns, loops, match arms, and
// conditional destruction produce the right schedule against the move/init dataflow, the
// rewritten bodies stay verifiable Core IR with explicit drop terminators, the borrow pass keeps
// bodies elaborated, and the validation verifier rejects a body whose drops were tampered with.
import driver_shim as shim;
import driver::emit as demit;
import borrowck::flow_ir as bfi;
import module::loader as loader;
import ast::ast as *;
import resolver::resolver as res;
import typechecker::typechecker as tc;
import ir::interp as iri;
import ir::core as irc;
import ir::lower as irl;
import ir::verify as irv;
import ir::drops as ird;
import borrowck::move_paths as bmp;
import borrowck::facts as bfx;
import borrowck::dataflow as bdf;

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

struct DropCounts {
    pub uncond: u32,
    pub cond: u32,
    pub fields: u32,
    pub over: u32,
    pub overc: u32,
}

// Elaborate `name`, assert the rewritten body still verifies, and return schedule counts.
fn schedule(p: &loader::Package, name: str) DropCounts {
    let node = find_fn(p, name);
    assert(node != NODE_NONE, "function found");
    let u = (p.modules.len() - 1) as ModuleId;
    let mut lw = irl::Lowerer::new(p, u, node);
    assert(lw.lower_fn(node), "body lowers");
    let mut ow = bfx::Owner::new(p);
    let forest = bmp::MoveForest::build(&lw.body);
    let bfacts = ow.generate(&lw.body, &forest);
    let cfg = bdf::build_cfg(&lw.body);
    let mv = bdf::solve_moves(&lw.body, &forest, &bfacts, &cfg);
    let mut ecx = ird::ElabCtx::empty();
    ird::elaborate_into(&mut ow, &lw.body, &forest, &bfacts, &mv, &mut ecx);
    let sched = &ecx.sched;
    let mut c = DropCounts { uncond: 0, cond: 0, fields: 0, over: 0, overc: 0 };
    for d in 0..sched.drops.len() {
        let k = sched.drops.at(d).kind;
        if k == ird::DK_UNCOND {
            c.uncond += 1;
        } else if k == ird::DK_COND {
            c.cond += 1;
        } else if k == ird::DK_OVER {
            c.over += 1;
        } else if k == ird::DK_OVERC {
            c.overc += 1;
        } else {
            c.fields += 1;
        }
    }
    ird::insert_drops(&mut lw.body, &mut ecx, &forest);
    let tp = unsafe (&*p.module_ast_const(u)).type_bound();
    assert(irv::verify(&lw.body, tp, p).len() == 0, "rewritten body verifies");
    // Explicit drop terminators exist for every whole-value entry.
    let mut drops_in_ir: u32 = 0;
    for b in 0..lw.body.blocks.len() {
        if lw.body.blocks.at(b).term.kind == irc::TM_DROP {
            drops_in_ir += 1;
        }
    }
    // Whole-value, overwrite AND still-owned-field entries all rewrite to explicit terminators.
    assert(drops_in_ir == c.uncond + c.cond + c.over + c.overc + c.fields, "one Drop terminator per schedule entry");
    return c;
}

const SCHED_SRC: str = M"(struct P { pub a: String, pub b: String }
struct T(String, String);
fn take(s: String) { s.free(); }
fn mk_opt(c: bool) Option<String> {
    if c { return Option::<String>::Some(String::new()); }
    return Option::<String>::None;
}
fn f_simple() i32 { let s = String::new(); let n = s.len(); return n as i32; }
fn f_moved() i32 { let s = String::new(); take(s); return 0; }
fn f_cond(c: bool) { let s = String::new(); if c { take(s); } }
fn f_loop(n: i32) i32 {
    let s = String::new();
    let mut i = 0;
    while i < n {
        let t = String::new();
        if i == 3 { return s.len() as i32 + t.len() as i32; }
        i += 1;
    }
    return s.len() as i32;
}
fn f_part() i32 {
    let p = P { a: String::new(), b: String::new() };
    take(p.a);
    return 0;
}
fn f_tpart() i32 {
    let t = T(String::new(), String::new());
    take(t.0);
    return 0;
}
fn f_match() i32 {
    switch mk_opt(true) {
        Some(s) => { let n = s.len(); let _ = n; },
        None => {},
    }
    return 0;
}
fn f_eat(s: String) i32 { return s.len() as i32; }
fn f_over(t: String) usize {
    let mut s = String::new();
    let _ = s.len();
    s = t;
    return s.len();
}
fn f_over_ref(r: &mut String, t: String) {
    *r = t;
}
fn f_over_cond(c: bool, t: String) usize {
    let mut s = String::new();
    if c {
        take(s);
    }
    s = t;
    return s.len();
}
fn main() i32 { return f_simple() + f_moved() + f_loop(0) + f_part() + f_tpart() + f_match() + f_eat(String::new()); }
)";

@test
fn drop_schedules() {
    let p = typed_package(SCHED_SRC);
    let c1 = schedule(&p, "f_simple");
    assert(c1.uncond == 1 && c1.cond == 0 && c1.over + c1.overc == 0, "one unconditional drop");

    let c2 = schedule(&p, "f_moved");
    assert(c2.uncond == 0 && c2.cond == 0, "a moved value is not dropped");

    let c3 = schedule(&p, "f_cond");
    assert(c3.cond == 1, "a maybe-moved value gets one flag-guarded drop");

    // `s` and `t` at the early return, `t` at each iteration's end, `s` at the fall-off exit.
    let c4 = schedule(&p, "f_loop");
    assert_eq(c4.uncond, 4);
    assert_eq(c4.cond, 0);

    // After a field moves out, only the still-owned sibling drops (per-field entries).
    let c5 = schedule(&p, "f_part");
    assert(c5.fields == 1, "exactly the unmoved field drops");
    assert(c5.uncond == 0 && c5.cond == 0, "no whole-value drop after a partial move");

    // Tuple member move path resolves positionally through `tuple_child`.
    let c6 = schedule(&p, "f_tpart");
    assert(c6.fields == 1, "exactly the unmoved tuple member drops");
    assert(c6.uncond == 0 && c6.cond == 0, "no whole-value drop after a partial tuple move");

    // One drop per path: `s` at the end of `Some`, and the scrutinee in `None`.
    let c7 = schedule(&p, "f_match");
    assert_eq(c7.uncond, 2);
    assert_eq(c7.cond, 0);
    assert_eq(c7.fields, 0);

    let c8 = schedule(&p, "f_eat");
    assert(c8.uncond == 1, "an owning by-value parameter drops at the exit");

    // Overwriting a definitely-initialized local or reference target schedules an unconditional overwrite
    // drop (`DK_OVER`); overwriting a conditionally-moved local schedules a guarded one (`DK_OVERC`).
    let c9 = schedule(&p, "f_over");
    assert_eq(c9.over, 1);
    assert_eq(c9.overc, 0);
    assert_eq(c9.uncond, 1);
    let c10 = schedule(&p, "f_over_ref");
    assert_eq(c10.over, 1);
    assert_eq(c10.overc, 0);
    assert_eq(c10.uncond, 0);
    let c11 = schedule(&p, "f_over_cond");
    assert_eq(c11.over, 0);
    assert_eq(c11.overc, 1);
    assert_eq(c11.uncond, 1);
}

const F_COND: str = "fn take(s: String) { s.free(); }\nfn f(c: bool) { let s = String::new(); if c { take(s); } }\nfn main() i32 { f(true); return 0; }";

// Lower and elaborate `name` of `p`; the rewritten body is returned in `lw`.
fn elaborated(p: &loader::Package, name: str, lw: &mut irl::Lowerer) {
    let node = find_fn(p, name);
    assert(node != NODE_NONE, "function found");
    assert(lw.lower_fn(node), "body lowers");
    let mut ow = bfx::Owner::new(p);
    let forest = bmp::MoveForest::build(&lw.body);
    let bfacts = ow.generate(&lw.body, &forest);
    let cfg = bdf::build_cfg(&lw.body);
    let mv = bdf::solve_moves(&lw.body, &forest, &bfacts, &cfg);
    let mut ecx = ird::ElabCtx::empty();
    ird::elaborate_into(&mut ow, &lw.body, &forest, &bfacts, &mv, &mut ecx);
    ird::insert_drops(&mut lw.body, &mut ecx, &forest);
}

// A temporary of the right operand of `||` holds a value only when that operand runs: its flag is
// false at entry and set by the call that writes it, so the guarded drop never frees an unwritten
// value.
@test
fn conditional_temporary_flag_starts_clear() {
    let p = typed_package(
        "fn mk() String { return String::new(); }\nfn f_or(c: bool) bool { return c || mk().len() > 1; }\nfn f_and(c: bool) bool { return c && mk().len() > 1; }\nfn main() i32 { return (f_or(true) && f_and(false)) as i32; }",
    );
    let u = (p.modules.len() - 1) as ModuleId;
    for name in ["f_or", "f_and"] {
        let mut lw = irl::Lowerer::new(&p, u, NODE_NONE);
        elaborated(&p, name, &mut lw);
        let b = &lw.body;
        let mut fl: u32 = 0xFFFFFFFF;
        for bi in 0..b.blocks.len() {
            let t = b.blocks.at(bi).term;
            if t.kind == irc::TM_DROP && t.args_len == 1 {
                fl = t.args_start;
            }
        }
        assert(fl != 0xFFFFFFFF, "the temporary gets a guarded drop");
        let entry = *b.blocks.at(b.entry as usize);
        let mut init: i64 = -1;
        for si in 0..entry.stmt_len {
            let st = *b.statements.at((entry.stmt_start + si) as usize);
            if init < 0 && st.kind == irc::ST_ASSIGN && b.places.at(st.place as usize).base == fl {
                let rv = *b.rvalues.at(st.rvalue as usize);
                init = b.constants.at(b.operands.at(rv.a as usize).data as usize).val;
            }
        }
        assert(init == 0, "the flag is clear at entry");
    }
}

const TAMPER_SRC: str = M"(struct P { pub a: String, pub b: String }
struct P3 { pub a: String, pub b: String, pub c: String }
fn take(s: String) { s.free(); }
fn f_cond(c: bool) { let s = String::new(); if c { take(s); } }
fn f_moved() i32 { { let s = String::new(); take(s); } return 0; }
fn f_part() { let p = P { a: String::new(), b: String::new() }; take(p.a); }
fn f_part3() { let p = P3 { a: String::new(), b: String::new(), c: String::new() }; take(p.a); }
fn f_simple() i32 { let s = String::new(); let n = s.len(); return n as i32; }
fn main() i32 { return f_moved() + f_simple(); }
)";

@test
fn verifier_rejects_tampered_drops() {
    // Exercises all 8 error codes of `ird::verify_drops` over real elaborated bodies.
    let p = typed_package(TAMPER_SRC);
    let u = (p.modules.len() - 1) as ModuleId;
    let mut ow = bfx::Owner::new(&p);

    // 1 & 2: drop-of-unowned and dead-without-drop on `f_cond`.
    {
        let mut lw = irl::Lowerer::new(&p, u, NODE_NONE);
        elaborated(&p, "f_cond", &mut lw);
        assert_eq(ird::verify_drops(&mut ow, &lw.body), "");
        let mut gb: usize = 0xFFFFFFFF;
        for b in 0..lw.body.blocks.len() {
            let t = lw.body.blocks.at(b).term;
            if t.kind == irc::TM_DROP && t.args_len == 1 {
                gb = b;
            }
        }
        assert(gb != 0xFFFFFFFF, "the maybe-moved local gets a guarded drop");
        let keep = lw.body.blocks.at(gb).term;
        let mut t1 = keep;
        t1.args_len = 0;
        lw.body.blocks[gb].term = t1;
        assert_eq(ird::verify_drops(&mut ow, &lw.body), "drop-of-unowned");
        let mut t2 = keep;
        t2.kind = irc::TM_GOTO;
        lw.body.blocks[gb].term = t2;
        assert_eq(ird::verify_drops(&mut ow, &lw.body), "dead-without-drop");
        lw.body.blocks[gb].term = keep;
        assert_eq(ird::verify_drops(&mut ow, &lw.body), "");
    }

    // 3: guarded-drop-of-unowned on `f_moved` (guarded drop on a definitely-moved local).
    {
        let mut lw = irl::Lowerer::new(&p, u, NODE_NONE);
        elaborated(&p, "f_moved", &mut lw);
        assert_eq(ird::verify_drops(&mut ow, &lw.body), "");
        let mut db: usize = 0xFFFFFFFF;
        let mut sl: u32 = 0;
        for b in 0..lw.body.blocks.len() {
            let blk = *lw.body.blocks.at(b);
            for si in 0..blk.stmt_len {
                let st = *lw.body.statements.at((blk.stmt_start + si) as usize);
                if st.kind == irc::ST_STORAGE_DEAD {
                    let ld = *lw.body.locals.at(st.a as usize);
                    if ld.decl != NODE_NONE && ow.owns(lw.body.owner, lw.body.module, ld.ty) {
                        db = b;
                        sl = st.a;
                    }
                }
            }
        }
        assert(db != 0xFFFFFFFF, "moved local storage-dead block found");
        let ty = lw.body.locals.at(sl as usize).ty;
        lw.body.places.push(irc::Place { base: sl, proj_start: 0, proj_len: 0, ty: ty });
        let pl = (lw.body.places.len() - 1) as u32;
        let next = lw.body.add_block();
        lw.body.blocks[next as usize].term.kind = irc::TM_RETURN;
        lw.body.blocks[next as usize].sealed = true;
        lw.body.blocks[db].term.kind = irc::TM_DROP;
        lw.body.blocks[db].term.a = pl;
        lw.body.blocks[db].term.args_len = 1;
        lw.body.blocks[db].term.t0 = next;
        assert_eq(ird::verify_drops(&mut ow, &lw.body), "guarded-drop-of-unowned");
    }

    // 4, 5, 6: field-drop-of-unowned, guarded-field-drop-of-unowned, and guarded-drop-of-partial on `f_part`.
    {
        let mut lw = irl::Lowerer::new(&p, u, NODE_NONE);
        elaborated(&p, "f_part", &mut lw);
        assert_eq(ird::verify_drops(&mut ow, &lw.body), "");
        let mut db: usize = 0xFFFFFFFF;
        for b in 0..lw.body.blocks.len() {
            if lw.body.blocks.at(b).term.kind == irc::TM_DROP {
                db = b;
            }
        }
        assert(db != 0xFFFFFFFF, "partial move field drop found");
        let keep = lw.body.blocks.at(db).term;
        let p_local = lw.body.places.at(keep.a as usize).base;
        let mut moved_field: u32 = 0xFFFFFFFF;
        for pi in 0..lw.body.places.len() {
            let pl = *lw.body.places.at(pi);
            if pl.base == p_local && pl.proj_len == 1 && pi as u32 != keep.a {
                moved_field = pi as u32;
                break;
            }
        }
        assert(moved_field != 0xFFFFFFFF, "moved-out field place found");
        let mut tf = keep;
        tf.a = moved_field;
        tf.args_len = 0;
        lw.body.blocks[db].term = tf;
        assert_eq(ird::verify_drops(&mut ow, &lw.body), "field-drop-of-unowned");
        tf.args_len = 1;
        lw.body.blocks[db].term = tf;
        assert_eq(ird::verify_drops(&mut ow, &lw.body), "guarded-field-drop-of-unowned");
        let pty = lw.body.locals.at(p_local as usize).ty;
        lw.body.places.push(irc::Place { base: p_local, proj_start: 0, proj_len: 0, ty: pty });
        let mut tw = keep;
        tw.a = (lw.body.places.len() - 1) as u32;
        tw.args_len = 1;
        lw.body.blocks[db].term = tw;
        assert_eq(ird::verify_drops(&mut ow, &lw.body), "guarded-drop-of-partial");
        lw.body.blocks[db].term = keep;
        assert_eq(ird::verify_drops(&mut ow, &lw.body), "");
    }

    // 7: dead-with-unreleased-value on `f_part3` (drop chain stops after p.b, leaving p.c unreleased).
    {
        let mut lw = irl::Lowerer::new(&p, u, NODE_NONE);
        elaborated(&p, "f_part3", &mut lw);
        assert_eq(ird::verify_drops(&mut ow, &lw.body), "");
        let mut b2: usize = 0xFFFFFFFF;
        for b in 0..lw.body.blocks.len() {
            let t = lw.body.blocks.at(b).term;
            if t.kind == irc::TM_DROP {
                let nxt = t.t0 as usize;
                if nxt < lw.body.blocks.len() && lw.body.blocks.at(nxt).term.kind == irc::TM_DROP {
                    b2 = nxt;
                    break;
                }
            }
        }
        assert(b2 != 0xFFFFFFFF, "two-field drop chain found");
        lw.body.blocks[b2].term.kind = irc::TM_GOTO;
        assert_eq(ird::verify_drops(&mut ow, &lw.body), "dead-with-unreleased-value");
    }

    // 8: return-with-live-value on `f_simple` (erase storage-dead and drop before return).
    {
        let mut lw = irl::Lowerer::new(&p, u, NODE_NONE);
        elaborated(&p, "f_simple", &mut lw);
        assert_eq(ird::verify_drops(&mut ow, &lw.body), "");
        let mut db: usize = 0xFFFFFFFF;
        for b in 0..lw.body.blocks.len() {
            if lw.body.blocks.at(b).term.kind == irc::TM_DROP {
                db = b;
            }
        }
        assert(db != 0xFFFFFFFF, "unconditional drop found");
        let blk = *lw.body.blocks.at(db);
        let dead_idx = (blk.stmt_start + blk.stmt_len - 1) as usize;
        assert(lw.body.statements.at(dead_idx).kind == irc::ST_STORAGE_DEAD, "drop follows storage-dead");
        lw.body.blocks[db].stmt_len -= 1;
        lw.body.blocks[db].term.kind = irc::TM_GOTO;
        assert_eq(ird::verify_drops(&mut ow, &lw.body), "return-with-live-value");
    }
}

@test
fn borrow_pass_keeps_elaborated_bodies() {
    // The production borrow pass (validation mode) hands the keep an elaborated body: the
    // guarded drop is in place and the inliner's size verdict was taken before the rewrite.
    let mut p = typed_package(F_COND);
    let u = (p.modules.len() - 1) as ModuleId;
    let mut keep = irl::Keep::new();
    demit::publish_checkpoint(&mut p, &mut keep);
    let pkg = (&mut p) as *mut loader::Package;
    let m = &mut p.modules[u as usize];
    let src = m.source.as_str().ptr() as *const char;
    let len = m.source.len();
    let mut t = tc::TypeChecker::new(m.ast.get_mut(), unsafe str::from_raw(src as *const u8, len), pkg);
    let mut ow = bfx::Owner::new(pkg);
    let mut ctx = bfi::BorrowCtx::new();
    ctx.keep = &mut keep;
    ctx.validate = true;
    t.borrowck(&mut ow, &mut ctx);
    assert(!t.has_errors(), "the snippet borrow-checks");
    let node = find_fn(unsafe &*pkg, "f");
    let ki = keep.view(u, node);
    assert(ki >= 0, "the body is kept");
    let kb = &keep.kept.at(ki as usize).body;
    assert(kb.elaborated && kb.inline_size_ok, "kept elaborated, small before the rewrite");
    let mut guarded: u32 = 0;
    for b in 0..kb.blocks.len() {
        let tm = kb.blocks.at(b).term;
        if tm.kind == irc::TM_DROP && tm.args_len == 1 {
            guarded += 1;
        }
    }
    assert(guarded == 1, "the kept body carries the flag-guarded drop");
}

struct TrackDrop {
    pub tag: i32,
    pub log: *mut i32,
}
extend TrackDrop as Free {
    pub fn free(self: &mut Self) {
        unsafe *self.log += self.tag;
    }
}
const fn consume_track(v: TrackDrop) {
    let _ = v.tag;
}
const fn cond_overwrite(take_first: bool, log: *mut i32) {
    let mut x = TrackDrop { tag: 10, log: log };
    if take_first {
        consume_track(x);
    }
    x = TrackDrop { tag: 100, log: log };
}

@test
fn conditional_overwrite_drops_without_leak_or_double_free() {
    let mut sum_keep: i32 = 0;
    cond_overwrite(false, &mut sum_keep);
    assert_eq(sum_keep, 110);

    let mut sum_move: i32 = 0;
    cond_overwrite(true, &mut sum_move);
    assert_eq(sum_move, 110);

    // Same pattern with heap-owning Strings (checked by SC_LEAK_CHECK=fatal).
    for take_first in [false, true] {
        let mut s = String::from_str("first heap string");
        if take_first {
            let moved = s;
            assert_eq(moved.len(), 17usize);
        }
        s = String::from_str("second heap string");
        assert_eq(s.len(), 18usize);
    }
}

const FLAG_OPT_SRC: str = M"(fn take(s: String) { s.free(); }
fn f_cut_replace(r: &mut String, v: String) String {
    let old = unsafe *r;
    *r = v;
    return old;
}
fn f_cut_multi(r: &mut String, a: String, b: String, c: String) String {
    *r = a;
    let old = unsafe *r;
    *r = b;
    *r = c;
    return old;
}
fn f_cut_cond(cond: bool, r: &mut String, a: String, b: String) String {
    let old = unsafe *r;
    if cond {
        *r = a;
    }
    *r = b;
    return old;
}
fn f_over_cond_dse(c: bool, t: String) usize {
    let mut s = String::new();
    if c {
        take(s);
    }
    s = t;
    return s.len();
}
fn f_dead_block(r: &mut String, v: String) {
    return;
    *r = v;
}
fn main() i32 { return 0; }
)";

@test
fn static_drop_flags_and_dead_flag_writes_are_eliminated() {
    let p = typed_package(FLAG_OPT_SRC);
    let u = (p.modules.len() - 1) as ModuleId;
    let mut ow = bfx::Owner::new(&p);

    // 1. `let old = unsafe *r; *r = v;`: flag is provably false at `*r = v`, so the overwrite drop
    //    and its drop flag are eliminated completely.
    let c1 = schedule(&p, "f_cut_replace");
    assert_eq(c1.over, 0);
    assert_eq(c1.overc, 0);
    assert_eq(c1.cond, 0);

    // 2. `*r = a; let old = unsafe *r; *r = b; *r = c;`:
    //    - `*r = a`: flag provably true -> promoted to unconditional `DK_OVER`.
    //    - `*r = b`: flag provably false -> eliminated.
    //    - `*r = c`: flag provably true (re-armed by `*r = b`) -> promoted to unconditional `DK_OVER`.
    //    Zero drop flags remain in the entire function.
    let c2 = schedule(&p, "f_cut_multi");
    assert_eq(c2.over, 2);
    assert_eq(c2.overc, 0);
    assert_eq(c2.cond, 0);

    // 3. Conditional re-init after cut-move: `*r = a` is eliminated (flag false); `*r = b` stays
    //    guarded (`DK_OVERC`) because flag is true on the `if` branch and false on the fallthrough.
    let c3 = schedule(&p, "f_cut_cond");
    assert_eq(c3.over, 0);
    assert_eq(c3.overc, 1);

    // 4. Unreachable block overwrite schedules nothing.
    let c4 = schedule(&p, "f_dead_block");
    assert_eq(c4.over, 0);
    assert_eq(c4.overc, 0);
    assert_eq(c4.cond, 0);

    // 5. Backward flag liveness + intra-block coalescing on `f_over_cond_dse`:
    //    only 2 flag writes survive (one `true` in entry, one `false` in the move arm);
    //    entry init, storage-live clear, and post-drop `s = t` flag store are all eliminated.
    let mut lw = irl::Lowerer::new(&p, u, NODE_NONE);
    elaborated(&p, "f_over_cond_dse", &mut lw);
    assert_eq(ird::verify_drops(&mut ow, &lw.body), "");
    let b = &lw.body;
    let mut fl: u32 = 0xFFFFFFFF;
    for bi in 0..b.blocks.len() {
        let t = b.blocks.at(bi).term;
        if t.kind == irc::TM_DROP && t.args_len == 1 {
            fl = t.args_start;
        }
    }
    assert(fl != 0xFFFFFFFF, "the conditional overwrite keeps its guard flag");
    let mut writes: u32 = 0;
    for si in 0..b.statements.len() {
        let st = *b.statements.at(si);
        if st.kind == irc::ST_ASSIGN && b.places.at(st.place as usize).base == fl {
            writes += 1;
        }
    }
    assert_eq(writes, 2);
}

const fn cond_multi_overwrite(c1: bool, c2: bool, log: *mut i32) {
    let mut x = TrackDrop { tag: 1, log: log };
    if c1 {
        consume_track(x);
    }
    x = TrackDrop { tag: 10, log: log };
    if c2 {
        consume_track(x);
    }
    x = TrackDrop { tag: 100, log: log };
    let _ = x.tag;
}

const fn short_circuit_track(c: bool, log: *mut i32) bool {
    return c || TrackDrop { tag: 7, log: log }.tag > 0;
}

@test
fn optimized_flag_writes_preserve_exact_raii_runtime() {
    for c1 in [false, true] {
        for c2 in [false, true] {
            let mut sum: i32 = 0;
            cond_multi_overwrite(c1, c2, &mut sum);
            assert_eq(sum, 111);
        }
    }
    let mut sum_t: i32 = 0;
    assert(short_circuit_track(true, &mut sum_t));
    assert_eq(sum_t, 0);
    let mut sum_f: i32 = 0;
    assert(short_circuit_track(false, &mut sum_f));
    assert_eq(sum_f, 7);
}
