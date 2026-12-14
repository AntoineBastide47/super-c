// Core IR expected-output tests: focused snippets lower to verified bodies whose
// deterministic print form is asserted structurally, plus direct coverage of the typed-facts
// boundary accessors. These are compiler-structure tests, not generated-program substitutes.
import driver_shim as shim;
import driver::emit as demit;
import module::loader as loader;
import ast::ast as *;
import ast::facts as facts;
import resolver::resolver as res;
import typechecker::typechecker as tc;
import borrowck::borrowck as bck;
import ir::core as ir;
import ir::interp as iri;
import ir::lower as irl;
import ir::print as irp;
import ir::verify as irv;
import ir::facts as fx;
import ir::tailcall as irt;
import borrowck::facts as bfx;
import lexer::token as tok;
import tests::harness as h;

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

// Borrow-check one module of the fully typed package (its own stage, like the driver: the Core IR
// path reads callee facts that can live in any module).
fn t_borrowck(p: &mut loader::Package, i: usize) bool {
    let pkg = p as *mut loader::Package;
    let m = &mut p.modules[i];
    let src = m.source.as_str().ptr() as *const char;
    let len = m.source.len();
    let mut t = tc::TypeChecker::new(m.ast.get_mut(), unsafe str::from_raw(src as *const u8, len), pkg);
    t.borrowck_solo();
    let had = t.has_errors();
    if had {
        t.log_errors();
    }
    return !had;
}

// Resolve + typecheck `src` against the std prelude; asserts the snippet is error-free.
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
    demit::publish_checkpoint(&mut p, null);
    for i in 0..n {
        ok = t_borrowck(&mut p, i) && ok;
    }
    assert(ok, "snippet borrow-checks");
    p.cir = null;
    return p;
}

// The user module's top-level function named `name` (the snippet is always the last module).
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

// Lower + verify `name`, returning the deterministic print form.
fn lowered(p: &loader::Package, name: str) String {
    let node = find_fn(p, name);
    assert(node != NODE_NONE, "function found");
    let u = (p.modules.len() - 1) as ModuleId;
    let mut lw = irl::Lowerer::new(p, u, node);
    let ok = lw.lower_fn(node);
    assert(ok, "body lowers");
    let tp = unsafe (&*p.module_ast_const(u)).type_bound();
    assert(irv::verify(&lw.body, tp, p).len() == 0, "body verifies");
    return irp::print_body(&lw.body);
}

const fn has(s: &String, needle: str) bool {
    return s.contains(needle);
}

@test
fn lowering_control_flow_and_defer() {
    let p = typed_package(
        M"(enum E { A, B(i32), C }
fn effect(x: i32) i32 { return x; }
const fn g(a: i32) i32 { let v = if a != 0 && 10 / a > 1 { a } else { 0 }; return v; }
static_assert(g(3) == 3 && g(0) == 0 && g(6) == 0 && g(-1) == 0);
const fn h() i32 { let mut s = 0; for i in 0..10 { if i == 3 { continue; } if i == 7 { break; } s += i; } return s; }
static_assert(h() == 0 + 1 + 2 + 4 + 5 + 6);
const fn m(e: E) i32 { return switch e { A | C => 0, B(x) => x, }; }
static_assert(m(E::A) == 0 && m(E::B(5)) == 5 && m(E::C) == 0);
fn d() i32 { defer { let _ = effect(1); } return effect(2); }
const fn order() i32 { let mut x = 1; defer { x = 5; } return x; }
static_assert(order() == 1);
fn main() i32 { let _ = g(3) + h() + m(E::A) + d(); return 0; }
)",
    );
    // The constant evaluator runs this lowering: `g(0)` divides by zero unless `&&` skips its right side.
    let og = lowered(&p, "g");
    assert(has(&og, "switch("), "conditions lower to switches");
    assert(has(&og, "goto bb"), "join edges are explicit gotos");
    let oh = lowered(&p, "h");
    assert(has(&oh, "switch("), "loop condition switch");
    assert(has(&oh, "goto bb"), "back edge");
    let om = lowered(&p, "m");
    assert(has(&om, "discr "), "variant tests read the discriminant");
    assert(has(&om, "unreachable"), "exhaustive fallthrough is unreachable");
    let od = lowered(&p, "d");
    // The return value's call comes first, then the deferred call, then the return.
    let value = od.find("(const 2)");
    let deferred = od.find("(const 1)");
    assert(value >= 0 && deferred > value, "the deferred call runs after the return value is computed");
    assert(od.as_str().slice(deferred, od.len()).contains("return"), "and before the return");
}

@test
fn typed_facts_boundary() {
    let src = "@platform(windows)\nfn plat() i32 { return 1; }\n@platform(!windows)\nfn plat() i32 { return 1; }\nfn take<'a>(r: &'a i32) &'a i32 { return r; }\nfn idg<T>(x: T) T { return x; }\nfn main() i32 {\n    let v = Vector::<i32>::new();\n    let n = v.len();\n    let mut c = 0;\n    let mut bump = || { c += 1; };\n    bump();\n    let x = 5;\n    let r = take(&x);\n    let _ = *r + n as i32 + plat() + idg::<i32>(2);\n    return 0;\n}";
    let p = typed_package(src);
    let u = (p.modules.len() - 1) as ModuleId;
    let f = facts::TypedFacts::of(p.module_ast_const(u));
    let a = unsafe &*p.module_ast_const(u);
    // Instance + node types: the Vector::<i32> value is an interned instance type.
    let mut saw_inst = false;
    let mut closure = NODE_NONE;
    for n in 0..a.nnodes() {
        let nid = a.nth_id(n);
        let k = a.at_const(nid).kind;
        if k == NodeKind::NODE_CLOSURE {
            closure = nid;
        }
        let t = f.node_type(nid);
        if t != TYPE_NONE && f.ty(t).kind == TypeKind::TYPE_INSTANCE {
            let it = f.instance(f.ty(t).as_data.inst);
            if it.decl != NODE_NONE {
                saw_inst = true;
            }
        }
    }
    assert(saw_inst, "instance accessor reaches the interned instance");
    assert(closure != NODE_NONE, "closure found");
    assert(f.ext(closure).closure.mut_caps != 0, "mutated capture recorded in the mask");
    assert(f.captures(closure).len != 0, "capture list recorded");
    // Generic args recorded at the specialized use site.
    let mut saw_args = false;
    for n in 0..a.nnodes() {
        if f.type_args(a.nth_id(n)) != null {
            saw_args = true;
        }
    }
    assert(saw_args, "generic arguments recorded at a use site");
}

// A feature-dense body drives the printer across its rvalue and terminator variants: references,
// casts, an aggregate literal, a repeat array, a length read, an enum discriminant switch, a dyn
// coercion, and a closure. The exact text is not pinned (that is other tests' job); this asserts the
// printer emits a marker for each construct so every print branch runs.
@test
fn printer_covers_rvalue_variants() {
    let p = typed_package(
        M"(interface Shape2 { fn area(self: &Self) i32; }
struct Sq { pub s: i32 }
extend Sq as Shape2 { fn area(self: &Sq) i32 { return self.s * self.s; } }
enum E { A, B, C }
fn pick(e: E) i32 {
    return switch e {
        A => 1,
        B => 2,
        C => 3,
    };
}
fn dense(n: i32) i32 {
    let sq = Sq { s: n };
    let r = &sq;
    let d: &dyn Shape2 = &sq;
    let a: [i32; 3] = [n; 3];
    let sl: []i32 = a[0..3];
    let mut acc = sl.len() as i32;
    acc = acc + r.s + d.area() + pick(E::B) + (n as i64 as i32);
    let f = |x: i32| x + acc;
    return f(1);
}
fn main() i32 { let _ = dense(2); let _ = pick(E::A); return 0; })",
    );
    let out = lowered(&p, "dense");
    assert(has(&out, "body"), "the body header prints");
    assert(has(&out, "cast "), "a cast rvalue prints");
    assert(has(&out, "agg"), "an aggregate rvalue prints");
    assert(has(&out, "repeat("), "a repeat rvalue prints");
    assert(has(&out, "len "), "a length rvalue prints");
    assert(has(&out, "dyn "), "a dyn coercion prints");
    assert(has(&out, "closure n"), "a closure rvalue prints");
    // The discriminant read and switch terminator live in `pick`.
    let po = lowered(&p, "pick");
    assert(has(&po, "discr ") && has(&po, "switch("), "both discriminant read and switch print");
}

fn question_error_path_frees_owned_locals(b: &mut h::ExitBatch) {
    // The error path of `?` returns through the storage deaths, so the owning local and the
    // by-value argument are freed there as on every other exit.
    b.add(
        "question error path frees",
        "fn half(n: i32) Result<i32, i32> { if n % 2 == 0 { return Result::<i32, i32>::Ok(n / 2); } return Result::<i32, i32>::Err(n); }\nfn f(n: i32, arg: String) Result<i32, i32> { let s = String::from_str(\"0123456789012345678901234567890123456789\"); let v = half(n)?; return Result::<i32, i32>::Ok(v + s.len() as i32 + arg.len() as i32); }\nfn main() i32 { let a = f(3, String::from_str(\"abcdefghijklmnopqrstuvwxyz0123456789\")); let b = f(4, String::from_str(\"abcdefghijklmnopqrstuvwxyz0123456789\")); let mut r = 0; switch a { Ok(_) => { r = 1; }, Err(e) => { r = e - 3; } } switch b { Ok(v) => { r = r + v - 78; }, Err(_) => { r = 1; } } return r; }\n",
        0,
    );
}

fn closure_frees_by_value_params(b: &mut h::ExitBatch) {
    // An expression-bodied closure holds an inferred return slot ahead of its parameters: the
    // parameter's storage death must name the parameter, not the return slot.
    b.add(
        "closure parameter freed",
        "fn apply<F: fn(String) usize>(f: F) usize { return f(String::from_str(\"0123456789012345678901234567890123456789\")); }\nfn main() i32 { let f = |s: String| s.len(); let n = f(String::from_str(\"0123456789012345678901234567890123456789\")); let m = apply(|s: String| s.len()); return (n + m) as i32 - 80; }\n",
        0,
    );
}

fn temporary_receivers_and_places_are_freed(b: &mut h::ExitBatch) {
    // A value that lowers into a temporary (a `format` result, an `if` or `switch` value, a struct
    // literal) and is then used as a method receiver or a place owns that value: it is freed once.
    b.add(
        "temporary receivers freed",
        "struct P { pub s: String }\nextend P { fn eat(self: P) usize { return self.s.len(); } }\nfn mk() String { return String::from_str(\"0123456789012345678901234567890123456789\"); }\nfn main() i32 { let mut t: usize = 0; let mut s = String::new(); for i in 0..2 { t += format(\"0123456789012345678901234567890123456789{}\", i).len(); s.push_str(format(\"0123456789012345678901234567890123456789{}\", i).as_str()); t += (if i > 0 { mk() } else { mk() }).len(); t += (switch i { 0 => mk(), _ => mk() }).len(); t += (if i > 0 { P { s: mk() } } else { P { s: mk() } }).s.len(); t += (if i > 0 { P { s: mk() } } else { P { s: mk() } }).eat(); let r = &P { s: mk() }; t += r.s.len(); } return (t + s.len()) as i32 - 564; }\n",
        0,
    );
}

fn deeply_nested_owner_frees(b: &mut h::ExitBatch) {
    // A String twenty plain structs deep is freed with its outermost owner.
    let mut src = String::from_str("struct S0 { pub s: String }\n");
    for i in 1..20 {
        src.push_str("struct S");
        src.push_u64(i as u64);
        src.push_str(" { pub x: S");
        src.push_u64(i as u64 - 1);
        src.push_str(" }\n");
    }
    src.push_str("fn main() i32 { let v = ");
    for i in 0..19 {
        src.push_str("S");
        src.push_u64(19 - i as u64);
        src.push_str(" { x: ");
    }
    src.push_str("S0 { s: String::from_str(\"0123456789012345678901234567890123456789\") }");
    for _i in 0..19 {
        src.push_str(" }");
    }
    src.push_str("; return v.x.x.x.x.x.x.x.x.x.x.x.x.x.x.x.x.x.x.x.s.len() as i32 - 40; }\n");
    b.add("nested owner freed", &src, 0);
}

fn wide_shared_member_type_compiles(b: &mut h::ExitBatch) {
    // Each level holds two members of the level below, so a walk over member types that judges a
    // shared type again at each use takes 2^29 steps; one judgement per type keeps it linear.
    let mut src = String::from_str("struct L0 {}\n");
    for i in 1..30 {
        src.push_str("struct L");
        src.push_u64(i as u64);
        src.push_str(" { pub a: L");
        src.push_u64(i as u64 - 1);
        src.push_str(", pub b: L");
        src.push_u64(i as u64 - 1);
        src.push_str(" }\n");
    }
    src.push_str("struct Top { pub w: L29, pub s: String }\n");
    src.push_str("fn main() i32 { let o = Option::<Top>::None; return if o.is_none() { 0 } else { 1 }; }\n");
    b.add("wide shared member type", &src, 0);
}

fn long_else_if_chains_compile(b: &mut h::ExitBatch) {
    // 1000-arm `else if` chains render flat, inside and outside a loop: arms that fall through read
    // `} else if (..) {`, and arms that return continue the chain unwrapped even when each test
    // needs statements first (the inlined call).
    let mut src = String::from_str(
        "fn g(x: i32) i32 { return x * 3; }\nfn fall(x: i32) i32 {\n    let mut y = -1;\n    if x == 0 { y = 0; }",
    );
    for i in 1..1000 {
        src.push_str(" else if x == ");
        src.push_u64(i as u64);
        src.push_str(" { y = ");
        src.push_u64((i * 2) as u64);
        src.push_str("; }");
    }
    src.push_str("\n    return y;\n}\nfn ret(x: i32) i32 {\n    if g(x) == 0 { return 0; }");
    for i in 1..1000 {
        src.push_str(" else if g(x) == ");
        src.push_u64((i * 3) as u64);
        src.push_str(" { return ");
        src.push_u64(i as u64);
        src.push_str("; }");
    }
    src.push_str(
        "\n    return -1;\n}\nfn inloop(n: i32) i32 {\n    let mut s = 0;\n    for x in 0..n {\n        if x == 0 { s += 1; }",
    );
    for i in 1..1000 {
        src.push_str(" else if x == ");
        src.push_u64(i as u64);
        src.push_str(" { s += 1; if s > 5000 { break; } }");
    }
    src.push_str(" else { s += 2; }\n    }\n    return s;\n}\n");
    src.push_str(
        "fn main() i32 {\n    if fall(999) != 1998 || fall(1000) != -1 { return 1; }\n    if ret(999) != 999 || ret(1000) != -1 { return 2; }\n    return inloop(1002) - 1004;\n}\n",
    );
    b.add("the 1000-arm chains build", &src, 0);
}

fn long_sum_compiles(b: &mut h::ExitBatch) {
    // A 300-term sum folds into chains of bounded length, so the C renders within its nesting limit.
    let mut src = String::from_str("fn f(x: i32) i32 { return x");
    for _i in 1..300 {
        src.push_str(" + x");
    }
    src.push_str("; }\nfn main() i32 { return f(1) - 300; }\n");
    b.add("the 300-term sum builds", &src, 0);
}

fn comparison_operands_are_read_not_moved(b: &mut h::ExitBatch) {
    // `==` and `assert_eq` read owned operands: a compared binding stays usable and is freed by
    // its owner, and a temporary operand is freed by its scope. An aggregate call result compared
    // by `assert_eq` stays a named temporary (the comparison takes its address).
    b.add(
        "comparison operands freed",
        "struct P { pub x: i32 }\nextend P as Eq { pub fn eq(self: &P, o: &P) bool { return self.x == o.x; } }\n@noinline\nfn mp(x: i32) P { return P { x: x }; }\nfn mk() String { return String::from_str(\"0123456789012345678901234567890123456789\"); }\nfn main() i32 { assert_eq(mp(1), mp(1)); let a = mk(); let b = mk(); let e1 = a == b; let e2 = mk() == mk(); let e3 = format(\"{}0123456789012345678901234567890123456789\", 1) != mk(); assert_eq(mk(), mk()); assert(mk() == b); let c = a; return if e1 && e2 && e3 && c.len() == 40 { 0 } else { 1 }; }\n",
        0,
    );
}

fn compound_bit_assignments_evaluate(b: &mut h::ExitBatch) {
    // `|=`, `^=`, `<<=` and `>>=` apply their base operator at compile time and at run time.
    b.add(
        "compound bit assignments",
        "const fn mix(x: u32) u32 { let mut v = x; v |= 8; v ^= 3; v <<= 2; v >>= 1; return v; }\nconst K: u32 = mix(1);\nstatic_assert(K == 20, \"compound bit ops fold\");\nfn main() i32 { let mut v: u32 = 1; v |= 8; v ^= 3; v <<= 2; v >>= 1; return (K + v) as i32 - 40; }\n",
        0,
    );
}

fn inclusive_range_ends_at_type_max(b: &mut h::ExitBatch) {
    // An inclusive end at the element type's maximum ends the loop: the increment past the
    // last element never runs (it would wrap for unsigned types and trap for signed ones). A
    // wrapped counter leaves through the break with a wrong count instead of looping forever.
    b.add(
        "inclusive range at the type maximum",
        "fn main() i32 { let mut n = 0; let lo: u8 = 250; let hi: u8 = 255; for i in lo..=hi { n += 1; if i < lo { break; } } let a: i8 = 125; let b: i8 = 127; let r = a..=b; for j in r { n += 1; let _ = j; } let e: i8 = 3; let x = 0i8..e; for k in x { n += 1; let _ = k; } return n - 12; }\n",
        0,
    );
}

fn inlined_repeat_keeps_its_count(b: &mut h::ExitBatch) {
    // The inliner rebases the repeat count operand with the callee's operands: a stale count
    // reads a caller operand (here the constant 2) and fills too few elements.
    b.add(
        "inlined repeat count",
        "pub fn fill(v: i32) [i32; 3] { return [v; 3]; }\nfn main() i32 { let x: i32 = 1; let y: i32 = 2; let a = fill(7); return a[0] + a[1] + a[2] + x + y - 24; }\n",
        0,
    );
}

fn large_alignment_layout_is_stable(b: &mut h::ExitBatch) {
    // A cached layout answer equals the first one for an alignment of 256 or more.
    b.add(
        "large alignment layout",
        "@align(512)\nstruct Big { pub x: u8 }\nconst A: usize = sizeof(Big);\nconst B: usize = sizeof(Big);\nconst C: usize = alignof(Big);\nfn main() i32 { return (A + B + C) as i32 - 1536; }\n",
        0,
    );
}

// The memory and atomic externs of the snippet, called with their arity and a pointer first argument.
const INTR_SRC: str = "extern \"C\" {\n    fn memcpy(dst: *mut void, src: *const void, n: usize) *mut void;\n    fn memmove(dst: *mut void, src: *const void, n: usize) *mut void;\n    fn memset(dst: *mut void, value: i32, n: usize) *mut void;\n    fn memcmp(a: *const void, b: *const void, n: usize) i32;\n    fn __sc_atomic_load_u32(p: *const u32, mo: i32) u32;\n    fn __sc_atomic_add_u32(p: *mut u32, v: u32, mo: i32) u32;\n    fn __sc_atomic_fence(mo: i32);\n}\nfn f(d: *mut u8, s: *const u8, c: *mut u32) u32 {\n    unsafe memcpy(d, s, 4);\n    unsafe memmove(d, s, 4);\n    unsafe memset(d, 0, 4);\n    let _ = unsafe memcmp(d, s, 4);\n    unsafe __sc_atomic_fence(4);\n    let _ = unsafe __sc_atomic_add_u32(c, 1, 0);\n    return unsafe __sc_atomic_load_u32(c, 2);\n}\nfn main() i32 { return 0; }\n";

@test
fn intrinsic_calls_are_tagged_and_verified() {
    let p = typed_package(INTR_SRC);
    let out = lowered(&p, "f");
    assert(has(&out, ") intrinsic memcpy -> bb"), "memcpy is tagged after the call");
    assert(has(&out, "intrinsic memmove"), "memmove is tagged");
    assert(has(&out, "intrinsic memset"), "memset is tagged");
    assert(has(&out, "intrinsic fence"), "the fence is tagged");
    assert(has(&out, "intrinsic atomic_rmw"), "the fetch-add is tagged");
    assert(has(&out, "intrinsic atomic_load"), "the load is tagged");
    assert(!has(&out, "intrinsic none"), "memcmp is no intrinsic");
    assert(ir::ci_of_name("__sc_atomic_cas_u64") == ir::CI_ATOMIC_CAS, "compare-exchange kind");
    assert(ir::ci_of_name("__sc_atomic_store_bool") == ir::CI_ATOMIC_STORE, "store kind");
    assert(ir::ci_of_name("memcmp") == ir::CI_NONE, "memcmp has no kind");
    assert(ir::ci_arity(ir::CI_ATOMIC_CAS) == 6, "compare-exchange arity");

    let node = find_fn(&p, "f");
    let u = (p.modules.len() - 1) as ModuleId;
    let mut lw = irl::Lowerer::new(&p, u, node);
    assert(lw.lower_fn(node), "body lowers");
    let tp = unsafe (&*p.module_ast_const(u)).type_bound();
    assert_eq(irv::verify(&lw.body, tp, &p), "");
    let mut bi: usize = 0;
    while lw.body.block(bi as u32).term.intr != ir::CI_MEMCPY {
        bi += 1;
    }
    // Another arity.
    let mut tm = lw.body.block(bi as u32).term;
    tm.args_len = 2;
    lw.body.set_term(bi as u32, tm);
    assert_eq(irv::verify(&lw.body, tp, &p), "intrinsic-arity");
    tm.args_len = 3;
    // An unresolved call.
    let callee = tm.callee;
    tm.callee = DefId { module: 0, node: NODE_NONE };
    tm.a = lw.body.oper_arg(tm.args_start as usize);
    lw.body.set_term(bi as u32, tm);
    assert_eq(irv::verify(&lw.body, tp, &p), "intrinsic-unresolved");
    tm.callee = callee;
    tm.a = ir::IR_NONE;
    lw.body.set_term(bi as u32, tm);
    // A tag on another terminator kind.
    let last = lw.body.blocks_len() - 1;
    let mut lt = lw.body.block(last as u32).term;
    lt.intr = ir::CI_FENCE;
    lw.body.set_term(last as u32, lt);
    assert_eq(irv::verify(&lw.body, tp, &p), "intrinsic-not-call");
}

// Fast unit test over synthetic CoreBody records covering structural verifier error codes without
// loading `std`.
fn minimal_body(ut: TypeId) ir::CoreBody {
    let sp = tok::Span { start: 0, end: 0 };
    let none = DefId { module: 0, node: NODE_NONE };
    let mut b = ir::CoreBody::new(DefId { module: 0, node: 0 }, 0);
    let mut bt = b.unseal();
    let _ = bt.add_local(ir::LocalDecl::anon(ut, ir::LS_RET, sp));
    b.returns = 1;
    bt.places.push(ir::Place { base: 0, proj_start: 0, proj_len: 0, ty: ut });
    bt.constants.push(ir::Constant { kind: ir::CK_INT, ty: ut, val: 0, raw: sp, item: none });
    bt.operands.push(ir::Operand { kind: ir::OP_CONST, data: 0, ty: ut });
    bt.rvalues.push(ir::Rvalue { kind: ir::RV_USE, a: 0, b: 0, c: 0, target: ut, item: none });
    bt.statements.push(ir::Statement { kind: ir::ST_ASSIGN, place: 0, rvalue: 0, a: 0, span: sp });
    let blk = bt.add_block();
    bt.blocks[blk as usize].stmt_len = 1;
    bt.blocks[blk as usize].term.kind = ir::TM_RETURN;
    bt.blocks[blk as usize].sealed = true;
    b.seal(bt);
    return b;
}

@test
fn verifier_rejects_structural_violations() {
    let ut = Ast::builtin(BuiltinType::BT_I32);
    let tp = ut as usize + 16;
    let sp = tok::Span { start: 0, end: 0 };
    let none = DefId { module: 0, node: NODE_NONE };

    // Empty body.
    let empty = ir::CoreBody::new(DefId { module: 0, node: 0 }, 0);
    assert_eq(irv::verify(&empty, tp, null), "no-blocks");

    // Baseline verifies cleanly.
    let mut b = minimal_body(ut);
    assert_eq(irv::verify(&b, tp, null), "");

    b.entry = 5;
    assert_eq(irv::verify(&b, tp, null), "entry-out-of-range");
    b.entry = 0;

    // Semantic violations checked on sealed CoreBody by `irv::verify`.
    let mut bt = b.unseal();
    bt.locals[0].ty = tp as TypeId;
    b.seal(bt);
    assert_eq(irv::verify(&b, tp, null), "local-type-out-of-range");
    bt = b.unseal();
    bt.locals[0].ty = ut;

    // Structural index violations checked on unsealed CoreTables by `irv::verify_tables` (and enforced by `CoreArena::seal`).
    bt.places[0].base = 9;
    assert_eq(irv::verify_tables(&bt), "place-base-out-of-range");
    bt.places[0].base = 0;

    bt.places[0].proj_len = 1;
    assert_eq(irv::verify_tables(&bt), "place-proj-out-of-range");
    bt.places[0].proj_len = 0;

    bt.projections.push(ir::Projection { kind: ir::PJ_INDEX_OP, data: 9, ty: ut });
    assert_eq(irv::verify_tables(&bt), "proj-index-operand");
    bt.projections[0].data = 0;
    bt.projections[0].ty = tp as TypeId;
    b.seal(bt);
    assert_eq(irv::verify(&b, tp, null), "proj-type-out-of-range");
    bt = b.unseal();
    bt.projections.clear();

    bt.operands[0].kind = ir::OP_COPY;
    bt.operands[0].data = 9;
    assert_eq(irv::verify_tables(&bt), "operand-place-out-of-range");
    bt.operands[0].kind = ir::OP_CONST;
    assert_eq(irv::verify_tables(&bt), "operand-const-out-of-range");
    bt.operands[0].data = 0;

    bt.rvalues[0].a = 9;
    assert_eq(irv::verify_tables(&bt), "rvalue-operand-out-of-range");
    bt.rvalues[0].a = 0;
    bt.rvalues[0].kind = ir::RV_CAST;
    bt.rvalues[0].b = ir::CAST_UNCHECKED + 1;
    b.seal(bt);
    assert_eq(irv::verify(&b, tp, null), "cast-kind");
    bt = b.unseal();
    bt.rvalues[0].b = 0;
    bt.rvalues[0].kind = ir::RV_REF;
    bt.rvalues[0].a = 9;
    assert_eq(irv::verify_tables(&bt), "rvalue-place-out-of-range");
    bt.rvalues[0].a = 0;
    bt.rvalues[0].kind = 250;
    b.seal(bt);
    assert_eq(irv::verify(&b, tp, null), "rvalue-kind");
    bt = b.unseal();
    bt.rvalues[0].kind = ir::RV_USE;
    bt.rvalues[0].target = tp as TypeId;
    b.seal(bt);
    assert_eq(irv::verify(&b, tp, null), "rvalue-type-out-of-range");
    bt = b.unseal();
    bt.rvalues[0].target = ut;

    bt.statements[0].place = 9;
    assert_eq(irv::verify_tables(&bt), "stmt-place-out-of-range");
    bt.statements[0].place = 0;
    bt.statements[0].rvalue = 9;
    assert_eq(irv::verify_tables(&bt), "stmt-rvalue-out-of-range");
    bt.statements[0].rvalue = 0;
    bt.statements.push(ir::Statement { kind: ir::ST_STORAGE_LIVE, place: 0, rvalue: 0, a: 9, span: sp });
    assert_eq(irv::verify_tables(&bt), "storage-local-out-of-range");
    let _ = bt.statements.pop();

    bt.blocks[0].sealed = false;
    b.seal(bt);
    assert_eq(irv::verify(&b, tp, null), "unsealed-block");
    bt = b.unseal();
    bt.blocks[0].sealed = true;

    bt.blocks[0].stmt_len = 9;
    assert_eq(irv::verify_tables(&bt), "block-stmts-out-of-range");
    bt.blocks[0].stmt_len = 1;

    bt.blocks[0].term.kind = ir::TM_GOTO;
    bt.blocks[0].term.t0 = 9;
    assert_eq(irv::verify_tables(&bt), "successor-out-of-range");

    bt.blocks[0].term.kind = ir::TM_SWITCH;
    bt.blocks[0].term.a = 9;
    bt.blocks[0].term.t0 = 0;
    assert_eq(irv::verify_tables(&bt), "switch-operand");
    bt.blocks[0].term.a = 0;
    bt.blocks[0].term.t0 = 9;
    assert_eq(irv::verify_tables(&bt), "switch-otherwise");
    bt.blocks[0].term.t0 = 0;
    bt.switch_pool.push(9u64);
    bt.blocks[0].term.sw_start = 0;
    bt.blocks[0].term.sw_len = 1;
    assert_eq(irv::verify_tables(&bt), "switch-target");
    bt.blocks[0].term.sw_len = 0;
    bt.switch_pool.clear();

    bt.blocks[0].term.kind = ir::TM_CALL;
    bt.blocks[0].term.t0 = 9;
    bt.blocks[0].term.callee = none;
    bt.blocks[0].term.a = ir::IR_NONE;
    assert_eq(irv::verify_tables(&bt), "call-successor");
    bt.blocks[0].term.t0 = 0;
    b.seal(bt);
    assert_eq(irv::verify(&b, tp, null), "call-unresolved");
    bt = b.unseal();
    bt.blocks[0].term.a = 9;
    assert_eq(irv::verify_tables(&bt), "call-callee-operand");
    bt.blocks[0].term.a = 0;
    bt.blocks[0].term.args_len = 2;
    assert_eq(irv::verify_tables(&bt), "call-args-out-of-range");
    bt.blocks[0].term.args_len = 0;
    bt.blocks[0].term.dests_len = 2;
    assert_eq(irv::verify_tables(&bt), "call-dests-out-of-range");
    bt.dest_pool.push(9);
    bt.blocks[0].term.dests_len = 1;
    assert_eq(irv::verify_tables(&bt), "call-dest-place");
    bt.blocks[0].term.dests_len = 0;
    bt.dest_pool.clear();

    bt.blocks[0].term.kind = 250;
    b.seal(bt);
    assert_eq(irv::verify(&b, tp, null), "terminator-kind");
    bt = b.unseal();
    bt.blocks[0].term.kind = ir::TM_RETURN;

    bt.locals[0].storage = ir::LS_TEMP;
    b.seal(bt);
    assert_eq(irv::verify(&b, tp, null), "return-slot-layout");
    bt = b.unseal();
    bt.locals[0].storage = ir::LS_RET;

    // Strengthened checks: operand/statement kind, drop place, assert operand, call arg operand.
    bt.operands[0].kind = 99;
    assert_eq(irv::verify_tables(&bt), "operand-kind");
    bt.operands[0].kind = ir::OP_CONST;
    bt.statements[0].kind = 99;
    assert_eq(irv::verify_tables(&bt), "stmt-kind");
    bt.statements[0].kind = ir::ST_ASSIGN;
    bt.blocks[0].term.kind = ir::TM_DROP;
    bt.blocks[0].term.t0 = 0;
    bt.blocks[0].term.a = 9;
    assert_eq(irv::verify_tables(&bt), "drop-place-out-of-range");
    bt.blocks[0].term.kind = ir::TM_ASSERT;
    bt.blocks[0].term.a = 9;
    assert_eq(irv::verify_tables(&bt), "assert-operand");
    bt.blocks[0].term.kind = ir::TM_CALL;
    bt.blocks[0].term.t0 = 0;
    bt.blocks[0].term.a = 0;
    bt.oper_pool.push(9);
    bt.blocks[0].term.args_start = 0;
    bt.blocks[0].term.args_len = 1;
    assert_eq(irv::verify_tables(&bt), "call-arg-operand");
    bt.blocks[0].term.args_len = 0;
    bt.oper_pool.clear();
    bt.blocks[0].term.kind = ir::TM_RETURN;

    b.seal(bt);
    assert_eq(irv::verify(&b, tp, null), "");
}

@test
fn printer_shows_omitted_aggregate_members() {
    // A designated array literal leaves the members it does not name out of the operand pool.
    let ut = Ast::builtin(BuiltinType::BT_I32);
    let sp = tok::Span { start: 0, end: 0 };
    let none = DefId { module: 0, node: NODE_NONE };
    let mut b = ir::CoreBody::new(DefId { module: 0, node: 0 }, 0);
    let mut bt = b.unseal();
    let l = bt.add_local(ir::LocalDecl::anon(ut, ir::LS_TEMP, sp));
    bt.places.push(ir::Place { base: l, proj_start: 0, proj_len: 0, ty: ut });
    bt.constants.push(ir::Constant { kind: ir::CK_INT, ty: ut, val: 7, raw: sp, item: none });
    bt.operands.push(ir::Operand { kind: ir::OP_CONST, data: 0, ty: ut });
    bt.oper_pool.push(0);
    bt.oper_pool.push(ir::IR_NONE);
    bt.rvalues.push(ir::Rvalue { kind: ir::RV_AGGREGATE, a: 0, b: 2, c: ir::AGG_ARRAY, target: ut, item: none });
    bt.statements.push(ir::Statement { kind: ir::ST_ASSIGN, place: 0, rvalue: 0, a: 0, span: sp });
    let blk = bt.add_block();
    bt.blocks[blk as usize].stmt_len = 1;
    bt.blocks[blk as usize].term.kind = ir::TM_RETURN;
    bt.blocks[blk as usize].sealed = true;
    b.seal(bt);
    let out = irp::print_body(&b);
    assert(has(&out, "[const 7, _]"), "an omitted member prints as `_`");
}

fn memory_intrinsics_evaluate_at_compile_time(b: &mut h::ExitBatch) {
    // memmove copies overlapping bytes of an array in both directions; memset and memcpy fill and
    // copy a heap buffer. The constants and the run-time calls agree.
    b.add(
        "memory intrinsics in constants",
        "import string;\nconst fn moved(right: bool) u32 {\n    let mut a: [u8; 6] = [1, 2, 3, 4, 5, 6];\n    let p = &mut a as *mut [u8; 6] as *mut u8;\n    if right {\n        unsafe string::memmove(unsafe (p + 1), p, 4);\n    } else {\n        unsafe string::memmove(p, unsafe (p + 1), 4);\n    }\n    let mut r: u32 = 0;\n    for x in a {\n        r = r * 10 + x as u32;\n    }\n    return r;\n}\nconst fn filled() u32 {\n    let mut a = Vector::<u8>::new();\n    let mut b = Vector::<u8>::new();\n    for i in 1..5 {\n        a.push(i as u8);\n        b.push(0);\n    }\n    let q = b.as_mut_ptr();\n    unsafe string::memset(q, 7, 2);\n    unsafe string::memcpy(unsafe (q + 2), a.as_ptr(), 2);\n    let mut r: u32 = 0;\n    for x in b.iter() {\n        r = r * 10 + *x as u32;\n    }\n    return r;\n}\nconst R: u32 = moved(true);\nconst L: u32 = moved(false);\nconst F: u32 = filled();\nstatic_assert(R == 112346, \"memmove to a higher address\");\nstatic_assert(L == 234556, \"memmove to a lower address\");\nstatic_assert(F == 7712, \"memset then memcpy\");\nfn main(argv: Vector<str>) i32 {\n    let right = argv.len() == 1;\n    if moved(right) != R || moved(!right) != L || filled() != F {\n        return 1;\n    }\n    return 0;\n}\n",
        0,
    );
}

// A `const fn` of an extend over a lifetime parameter runs at compile time: the receiver's instance
// binds the extend's type parameters past the lifetime (`for x in v.iter()` reaches `VecIter`'s `next`).
fn const_fn_of_an_extend_with_a_lifetime_evaluates(b: &mut h::ExitBatch) {
    b.add(
        "an extend with a lifetime parameter in a constant",
        M"(pub struct C<'a, T> {
    pub n: usize,
    pub p: *const T,
}
extend<'a, T> C<'a, T> {
    pub const fn get(self: &C<'a, T>) usize {
        return self.n;
    }
}
const fn f() usize {
    let c = C::<u8> { n: 3, p: null };
    let mut v = Vector::<usize>::new();
    v.push(4);
    v.push(5);
    let mut t = c.get();
    for x in v.iter() {
        t = t * 10 + *x;
    }
    return t;
}
const F: usize = f();
static_assert(F == 345, "the extend's method folds");
fn main() i32 {
    return (f() != F) as i32;
}
)",
        0,
    );
}

const SIMD_SRC: str = "fn f(s: []i32, d: []mut i32, p: *mut i32) Simd<i32, 4> {\n    let v = load::<i32, 4>(s, 0);\n    store(d, 0, v);\n    let w = unsafe load_unaligned::<i32, 4>(p);\n    unsafe store_unaligned(p, w);\n    let m = v.less_than(w);\n    return m.choose(v.min(w), w) + v;\n}\n";

// The statements of `b` whose rvalue is an RV_SIMD, in order.
fn simd_stmts(b: &ir::CoreBody) Vector<usize> {
    let mut v = Vector::<usize>::new();
    for i in 0..b.stmts_len() {
        let st = b.stmt(i as u32);
        if st.kind == ir::ST_ASSIGN && b.rvalue(st.rvalue).kind == ir::RV_SIMD {
            v.push(i);
        }
    }
    return v;
}

@test
fn vector_memory_codes_effects_and_verifier() {
    let p = typed_package(SIMD_SRC);
    let out = lowered(&p, "f");
    assert(has(&out, "simd.load["), "the slice load prints");
    assert(has(&out, "bounds.group("), "a group check comes first");
    let node = find_fn(&p, "f");
    let u = (p.modules.len() - 1) as ModuleId;
    let mut lw = irl::Lowerer::new(&p, u, node);
    assert(lw.lower_fn(node), "body lowers");
    let b = &lw.body;
    let mut seen: u32 = 0;
    let ss = simd_stmts(b);
    for k in 0..ss.len() {
        let st = b.stmt(ss[k] as u32);
        let rv = b.rvalue(st.rvalue);
        let e = fx::stmt_effect(b, &st);
        if rv.c == ir::SIMD_STORE || rv.c == ir::SIMD_STORE_RAW {
            // A store writes through its slice or pointer, operand 0.
            assert(e.kind == fx::EF_PTR && e.a == b.oper_arg(rv.a as usize), "a store writes through operand 0");
            seen += 1;
        } else {
            // A load, like every other code, only writes its result.
            assert(e.kind == fx::EF_WRITE && e.a == st.place, "a load or a lane operation writes its result");
            seen += pick(rv.c == ir::SIMD_LOAD || rv.c == ir::SIMD_LOAD_RAW, 1u32, 0u32);
        }
    }
    assert_eq(seen, 4);

    let tp = unsafe (&*p.module_ast_const(u)).type_bound();
    assert_eq(irv::verify(&lw.body, tp, &p), "");
    let mut cmp: usize = 0;
    let mut load: usize = 0;
    let mut min: usize = 0;
    let mut rawl: usize = 0;
    for k in 0..ss.len() {
        let r = lw.body.stmt(ss[k] as u32).rvalue as usize;
        let c = lw.body.rvalue(r as u32).c;
        if c == ir::SIMD_CMP_LT {
            cmp = r;
        } else if c == ir::SIMD_LOAD {
            load = r;
        } else if c == ir::SIMD_MIN {
            min = r;
        } else if c == ir::SIMD_LOAD_RAW {
            rawl = r;
        }
    }
    let good = lw.body.rvalue(cmp as u32);
    // An unknown code, and another operand count.
    lw.body.set_rv_c(cmp as u32, ir::SIMD_CODES as u8);
    assert_eq(irv::verify(&lw.body, tp, &p), "simd-code-or-arity");
    lw.body.set_rv_c(cmp as u32, ir::SIMD_IS_NAN);
    assert_eq(irv::verify(&lw.body, tp, &p), "simd-code-or-arity");
    // A float-only code on integer lanes.
    lw.body.set_rv_c(cmp as u32, ir::SIMD_COPYSIGN);
    assert_eq(irv::verify(&lw.body, tp, &p), "simd-lane-class");
    // A comparison whose result is not the mask of its lanes.
    let mut bad_cmp = good;
    bad_cmp.target = lw.body.operand(lw.body.oper_arg(good.a as usize)).ty;
    lw.body.set_rv(cmp as u32, bad_cmp);
    assert_eq(irv::verify(&lw.body, tp, &p), "simd-operand-types");
    lw.body.set_rv(cmp as u32, good);
    // A slice load whose start skipped its group check.
    let lv = lw.body.rvalue(load as u32);
    let start = lw.body.oper_arg((lv.a + 1) as usize);
    let raw = lw.body.oper_arg(lv.a as usize);
    let mut bt = lw.body.unseal();
    bt.oper_pool[(lv.a + 1) as usize] = raw;
    lw.body.seal(bt);
    assert_eq(irv::verify(&lw.body, tp, &p), "vector-access-not-checked");
    bt = lw.body.unseal();
    bt.oper_pool[(lv.a + 1) as usize] = start;
    lw.body.seal(bt);
    assert_eq(irv::verify(&lw.body, tp, &p), "");
    // A start checked by a plain element check, not the access's group check.
    for i in 0..lw.body.rvalues_len() {
        let mut r = lw.body.rvalue(i as u32);
        if r.kind == ir::RV_INTRINSIC && r.c == ir::IN_BOUNDS_GROUP && r.item.node == ir::CHECK_VEC {
            r.item.node = 0;
            lw.body.set_rv(i as u32, r);
            assert_eq(irv::verify(&lw.body, tp, &p), "vector-access-not-checked");
            r.item.node = ir::CHECK_VEC;
            lw.body.set_rv(i as u32, r);
        }
    }
    // A slice load of a raw pointer.
    let raw_op = lw.body.oper_arg(lw.body.rvalue(rawl as u32).a as usize);
    bt = lw.body.unseal();
    bt.oper_pool[lv.a as usize] = raw_op;
    lw.body.seal(bt);
    assert_eq(irv::verify(&lw.body, tp, &p), "simd-operand-types");
    bt = lw.body.unseal();
    bt.oper_pool[lv.a as usize] = raw;
    lw.body.seal(bt);
    // A low half with as many lanes as its operand.
    let mut mr = lw.body.rvalue(min as u32);
    mr.c = ir::SIMD_LOW_HALF;
    mr.b = 1;
    lw.body.set_rv(min as u32, mr);
    assert_eq(irv::verify(&lw.body, tp, &p), "simd-operand-types");
}

const MASKED_SRC: str = "fn f(s: []i32, d: []mut i32, p: *mut i32, v: Simd<i32, 4>, m: Mask<4>) Simd<i32, 4> {\n    let a = load_or(s, 1, v);\n    let b = load_masked(s, 2, m, a);\n    store_masked(d, 0, m, b);\n    let n = compress_store(d, 1, m, b);\n    let q: [*mut i32; 4] = [p; 4];\n    let r: [*const i32; 4] = [p; 4];\n    let c = unsafe gather_ptr(r, m, b);\n    unsafe scatter_ptr(q, m, c);\n    let e = unsafe load_masked_ptr(p, m, c);\n    unsafe store_masked_ptr(p, m, e);\n    let w = swizzle(e, [3, 1]);\n    return shuffle(w, w, [3, 0, 2, 1]) + Simd::<i32, 4>::splat(n as i32);\n}\n";

// Function `name` of the module whose path ends with `path`, or NODE_NONE.
fn find_in(p: &loader::Package, path: str, name: str) DefId {
    for u in 0..p.modules.len() {
        if !p.modules.at(u).path.as_str().ends_with(path) {
            continue;
        }
        let a = unsafe &*p.module_ast_const(u as ModuleId);
        let src = p.modules.at(u).source.as_str();
        let items = a.at_const(a.root).as_data.program.items;
        for i in 0..items.len {
            let nid = unsafe a.list(items)[i as usize];
            if a.at_const(nid).kind == NodeKind::NODE_FUNCTION {
                let sp = a.at_const(a.ext(nid).function.name).as_data.name.text;
                if src.slice(sp.start as usize, sp.end as usize) == name {
                    return DefId { module: u as ModuleId, node: nid };
                }
            }
        }
    }
    return DefId { module: 0, node: NODE_NONE };
}

// The masked, gather and compressing forms write through operand 0 (an element per active lane at a
// lane-dependent address: `SM_WRITE_LANES`), their loads only write their results (`SM_READ_LANES`),
// and the rearranging codes have no memory effect; the index lists print.
@test
fn masked_memory_codes_effects_and_index_lists() {
    let mut p = typed_package(MASKED_SRC);
    // The lowering evaluates the index lists.
    let mut cirv = iri::interp_new(&mut p);
    p.cir = &mut cirv;
    let out = lowered(&p, "f");
    assert(has(&out, "simd.swizzle[") && has(&out, "][3, 1]") && has(&out, "][3, 0, 2, 1]"), "the index lists print");
    let mut seen: u32 = 0;
    let fs: [DefId; 3] = [
        find_in(&p, &p.modules.at(p.modules.len() - 1).path, "f"),
        find_in(&p, "simd", "gather"),
        find_in(&p, "simd", "scatter"),
    ];
    for d in fs {
        assert(d.node != NODE_NONE, "the function is found");
        let mut lw = irl::Lowerer::new(&p, d.module, d.node);
        assert(lw.lower_fn(d.node), "body lowers");
        let b = &lw.body;
        let ss = simd_stmts(b);
        for k in 0..ss.len() {
            let st = b.stmt(ss[k] as u32);
            let rv = b.rvalue(st.rvalue);
            let e = fx::stmt_effect(b, &st);
            let fx9 = ir::simd_op(rv.c).effect;
            if ir::simd_writes(rv.c) {
                assert(e.kind == fx::EF_PTR && e.a == b.oper_arg(rv.a as usize), "a store writes through operand 0");
                assert(fx9 == ir::SM_WRITE_LANES, "a masked store writes per lane");
                seen += 1;
            } else {
                assert(e.kind == fx::EF_WRITE && e.a == st.place, "a load or a lane operation writes its result");
                assert(fx9 == pick(rv.c >= ir::SIMD_LOAD_OR, ir::SM_READ_LANES, ir::SM_NONE), "the effect column");
                seen += pick(rv.c >= ir::SIMD_LOAD_OR, 1u32, 0u32);
            }
        }
    }
    // f: load_or, load_masked, gather_ptr, load_masked_ptr; store_masked, compress_store, scatter_ptr,
    // store_masked_ptr; and the std wrappers' gather and scatter.
    assert_eq(seen, 10);

    let node = find_fn(&p, "f");
    let u = (p.modules.len() - 1) as ModuleId;
    let mut lw = irl::Lowerer::new(&p, u, node);
    assert(lw.lower_fn(node), "body lowers");
    let tp = unsafe (&*p.module_ast_const(u)).type_bound();
    assert_eq(irv::verify(&lw.body, tp, &p), "");
    let ss = simd_stmts(&lw.body);
    for k in 0..ss.len() {
        let r = lw.body.stmt(ss[k] as u32).rvalue as usize;
        let mut rv = lw.body.rvalue(r as u32);
        if rv.c != ir::SIMD_SWIZZLE && rv.c != ir::SIMD_SHUFFLE {
            continue;
        }
        let at = rv.item.node as usize;
        let w = lw.body.simd_aux[at + 1];
        // A lane past the operands: 4 for one vector of 4 lanes, 8 for two.
        lw.body.simd_aux[at + 1] = w & 0xFFFFFF00 | 4 * rv.b;
        assert_eq(irv::verify(&lw.body, tp, &p), "simd-operand-types");
        lw.body.simd_aux[at + 1] = w;
        // A list of another length than the result's lanes.
        lw.body.simd_aux[at] = lw.body.simd_aux[at] + 1;
        assert_eq(irv::verify(&lw.body, tp, &p), "simd-operand-types");
        lw.body.simd_aux[at] = lw.body.simd_aux[at] - 1;
        // No list in a body that does not re-lower per instance.
        rv.item.node = ir::IR_NONE;
        lw.body.set_rv(r as u32, rv);
        assert_eq(irv::verify(&lw.body, tp, &p), "simd-operand-types");
        rv.item.node = at as u32;
        lw.body.set_rv(r as u32, rv);
    }
    assert_eq(irv::verify(&lw.body, tp, &p), "");
}

// A call of a foreign function with a memory annotation: the query returns the range through the
// pointer argument (a constant count, or the annotation's expression over the parameters), and the
// effect is a pure read, a write through that argument, or for a lane access an unknown call.
@test
fn memory_annotations_reach_the_effect_query() {
    let p = typed_package(
        "extern \"C\" {\n    @reads(src, 16)\n    fn rd(src: *const void) i32;\n    @writes(dst, n * 4)\n    fn wr(n: usize, dst: *mut void);\n    @lane_access\n    fn ln(p: *mut void);\n    fn plain(p: *mut void);\n    @reads(src, 8)\n    @writes(dst, 8)\n    fn cp(dst: *mut void, src: *const void);\n}\nfn f(a: *mut i32) i32 {\n    let x = unsafe rd(a as *const void);\n    unsafe wr(3, a as *mut void);\n    unsafe ln(a as *mut void);\n    unsafe plain(a as *mut void);\n    unsafe cp(a as *mut void, a as *const void);\n    return x;\n}\n",
    );
    let node = find_fn(&p, "f");
    let u = (p.modules.len() - 1) as ModuleId;
    let mut lw = irl::Lowerer::new(&p, u, node);
    assert(lw.lower_fn(node), "body lowers");
    let b = &lw.body;
    let mut kinds = Vector::<u8>::new();
    for i in 0..b.blocks_len() {
        let t = b.block(i as u32).term;
        if t.kind != ir::TM_CALL {
            continue;
        }
        let ma = fx::call_access(&p, b, &t);
        let e = fx::term_effect(&p, b, &t);
        kinds.push(ma.kind);
        if ma.kind == fx::MA_READ {
            assert(
                ma.arg == b.oper_arg(t.args_start as usize) && ma.bytes == 16 && ma.bytes_node == NODE_NONE,
                "16 bytes from src",
            );
            assert(e.kind == fx::EF_NONE, "a read writes nothing");
        } else if ma.kind == fx::MA_WRITE {
            // `wr` writes n * 4 bytes through its second argument; `cp` reads and writes, and its
            // write through the first states the effect.
            let k: u32 = pick(kinds.len() == 2, 1u32, 0u32);
            assert(
                ma.arg == b.oper_arg((t.args_start + k) as usize) && (k == 0 || ma.bytes_node != NODE_NONE),
                "the written range",
            );
            assert(e.kind == fx::EF_PTR && e.a == ma.arg, "a write through dst");
        } else {
            assert(e.kind == fx::EF_CALL, "a lane access or no annotation: an unknown call");
        }
    }
    assert(
        kinds.len() == 5 && kinds[0] == fx::MA_READ && kinds[1] == fx::MA_WRITE && kinds[2] == fx::MA_LANES && kinds[3] == fx::MA_NONE && kinds[4] == fx::MA_WRITE,
        "one call each, in order",
    );
}

// ---- self tail calls (`ir::tailcall`) -----------------------------------------------------------------

// The pass over one lowered body: the call to itself becomes stores into the parameters and a jump
// to the start, the body still verifies, and a swap of two parameters copies the one an earlier
// store overwrites. A call whose result the function uses stays a call, with its reason.
@test
fn self_tail_calls_become_parameter_stores_and_a_jump() {
    let p = typed_package(
        "fn sw(a: i64, b: i64, n: i64) i64 {\n    if n == 0 {\n        return a;\n    }\n    return sw(b, a, n - 1);\n}\nfn add(n: i64) i64 {\n    if n == 0 {\n        return 0;\n    }\n    return 1 + add(n - 1);\n}\nfn main() i32 {\n    return (sw(1, 2, 3) + add(2)) as i32;\n}\n",
    );
    let u = (p.modules.len() - 1) as ModuleId;
    let tp = unsafe (&*p.module_ast_const(u)).type_bound();
    let mut ow = bfx::Owner::new(&p);
    let mut misses = Vector::<irt::TailMiss>::new();
    let node = find_fn(&p, "sw");
    let mut lw = irl::Lowerer::new(&p, u, node);
    assert(lw.lower_fn(node), "body lowers");
    let nl = lw.body.locals_len();
    assert_eq(irt::convert(&mut lw.body, &mut ow, &mut misses), 1);
    assert_eq(misses.len(), 0);
    assert(irv::verify(&lw.body, tp, &p).len() == 0, "the converted body verifies");
    for b in 0..lw.body.blocks_len() {
        assert(lw.body.block(b as u32).term.kind != ir::TM_CALL, "no call is left");
    }
    // `a` is read for `b` after the store into `a`: one copy.
    assert_eq(lw.body.locals_len(), nl + 1);
    let node2 = find_fn(&p, "add");
    let mut lw2 = irl::Lowerer::new(&p, u, node2);
    assert(lw2.lower_fn(node2), "body lowers");
    assert_eq(irt::convert(&mut lw2.body, &mut ow, &mut misses), 0);
    assert_eq(misses.len(), 1);
    assert_eq(misses[0].reason, irt::TR_NOT_TAIL);
}

// Each function recurses ten million times: no default stack holds that many frames, so it returns
// only because its calls to itself became jumps. The forms: an accumulator, a swap of two parameters,
// a `&mut self` method, a `&mut` collection, owned values moved back and swapped, a generic value, a
// value `switch`, two `&mut` parameters swapped, a fixed array (the caller's stays as it was), a
// receiver read through a reference to the parameter, a widened argument, swapped `[]mut` views, a
// function as a function pointer, two results moved member by member and the tail of a slice (a
// million calls).
const TAIL_DEEP: str = M"(struct Counter {
    pub c: i64,
}
extend Counter {
    @noinline
    @tail_recurse
    fn go(self: &mut Counter, n: i64) {
        if n == 0 {
            return;
        }
        self.c += 1;
        self.go(n - 1);
    }
}
struct P {
    pub x: i64,
}
extend P {
    @tail_recurse
    fn walk(self: P, n: i64) i64 {
        if n == 0 {
            return self.x;
        }
        let r = &self;
        return r.walk(n - 1);
    }
}
enum E {
    A(i64),
    B,
}
@noinline
@tail_recurse
fn count(n: i64, acc: i64) i64 {
    if n == 0 {
        return acc;
    }
    return count(n - 1, acc + 1);
}
@tail_recurse
fn swap(a: i64, b: i64, n: i64) i64 {
    if n == 0 {
        return a * 10 + b;
    }
    return swap(b, a, n - 1);
}
@noinline
@tail_recurse
fn fill(v: &mut Vector<i64>, n: i64) {
    if n == 0 {
        return;
    }
    v.push(n);
    fill(v, n - 1);
}
@tail_recurse
fn grow(acc: String, n: i64) String {
    if n == 0 {
        return acc;
    }
    let mut a = acc;
    a.push_str("x");
    return grow(a, n - 1);
}
@noinline
@tail_recurse
fn sw(a: String, b: String, n: i64) String {
    if n == 0 {
        return a;
    }
    return sw(b, a, n - 1);
}
@tail_recurse
fn ident<T>(x: T, n: i64) T {
    if n == 0 {
        return x;
    }
    return ident(x, n - 1);
}
@tail_recurse
fn pick(e: E, n: i64) i64 {
    return switch e {
        A(k) => if n == 0 {
            k
        } else {
            pick(E::A(k + 1), n - 1)
        },
        B => 0,
    };
}
@tail_recurse
fn bump(a: &mut i64, b: &mut i64, n: i64) {
    if n == 0 {
        return;
    }
    *a += 1;
    bump(b, a, n - 1);
}
@tail_recurse
fn arr(a: [i64; 3], n: i64) i64 {
    if n == 0 {
        return a[0] * 100 + a[1] * 10 + a[2];
    }
    return arr([a[2], a[0], a[1]], n - 1);
}
@tail_recurse
fn widen(x: i64, n: i64) i64 {
    if n == 0 {
        return x;
    }
    let s: i32 = 5;
    return widen(s, n - 1);
}
@tail_recurse
fn views(a: []mut i64, b: []mut i64, n: i64) {
    if n == 0 {
        return;
    }
    a[0] += 1;
    views(b, a, n - 1);
}
@tail_recurse
fn two(n: i64, a: i64) (i64, i64) {
    if n == 0 {
        return (a, a + 1);
    }
    let (x, y) = two(n - 1, a + 1);
    return (x, y);
}
@tail_recurse
fn sum(s: []i64, acc: i64) i64 {
    if s.len() == 0 {
        return acc;
    }
    return sum(s[1..], acc + s[0]);
}
fn inc(x: i64) i64 {
    return x + 1;
}
@tail_recurse
fn iter(f: fn(i64) i64, x: i64, n: i64) i64 {
    if n == 0 {
        return x;
    }
    return iter(inc, f(x), n - 1);
}
fn main() i32 {
    let big: i64 = 400000;
    let mut c = Counter { c: 0 };
    c.go(big);
    let mut v = Vector::<i64>::new();
    fill(&mut v, big);
    let s = grow(String::from_str(""), big);
    let t = sw(String::from_str("a"), String::from_str("b"), big + 1);
    let mut x = 0i64;
    let mut y = 0i64;
    bump(&mut x, &mut y, big + 1);
    let a: [i64; 3] = [1, 2, 3];
    let mut p: [i64; 1] = [0];
    let mut q: [i64; 1] = [0];
    views(p, q, big + 1);
    let mut w = Vector::<i64>::new();
    for i in 0..300000 {
        w.push(i % 3);
    }
    let (ta, tb) = two(big, 0);
    let ok = ta == big && tb == big + 1 && count(big, 0) == big && swap(1, 2, big + 1) == 21 && c.c == big && v.len() as i64 == big && s.len() as i64 == big && t.as_str() == "b" && ident(7i64, big) == 7 && pick(E::A(0), big) == big && x == big / 2 + 1 && y == big / 2 && arr(a, big + 1) == 231 && a[0] == 1 && P { x: 4 }.walk(big) == 4 && widen(1, big) == 5 && p[0] == big / 2 + 1 && q[0] == big / 2 && iter(inc, 0, big) == big && sum(w[0..w.len()], 0) == 300000;
    return pick(E::B, 0) as i32 + if ok {
        0
    } else {
        1
    };
}
)";

@test
fn self_tail_calls_run_in_one_frame_in_every_profile() {
    // The emitted C calls none of the functions from its own body.
    let c = h::compile_c_user(TAIL_DEEP);
    assert(c.ok(), "the program compiles");
    let code = unsafe str::from_cstr(c.code);
    // `count` is also a prelude function's name: the user's takes the escape `_`.
    assert(!h::c_fn(code, "int64_t count_(").contains("count_("), "count loops");
    assert(!h::c_fn(code, "void fill(").contains("fill("), "fill loops");
    assert(!h::c_fn(code, "String sw(").contains("sw("), "sw loops");
    assert(!h::c_fn(code, "void Counter__go(").contains("Counter__go("), "the method loops");
    for prof in ["--profile=debug", "--profile=release"] {
        let b = h::diff_build(TAIL_DEEP, [prof]);
        assert(b.built, prof);
        let r = h::diff_run(&b, "");
        if r.exit != 0 {
            eprintln("{}: exit {}: {}", prof, r.exit, r.err.as_str());
        }
        assert(r.exit == 0, prof);
    }
}

// One program per reason a call to itself stays a call: under `@tail_recurse` each is an error that
// names it.
@test
fn tail_recurse_rejects_a_call_not_in_tail_position() {
    h::expect_err_msg(
        "result used",
        "@tail_recurse\nfn f(n: i64) i64 {\n    if n == 0 {\n        return 0;\n    }\n    return 1 + f(n - 1);\n}\nfn main() i32 {\n    return f(3) as i32;\n}\n",
        "cannot become a jump: it is not in tail position",
    );
}

@test
fn tail_recurse_rejects_results_returned_in_another_order() {
    h::expect_err_msg(
        "swapped results",
        "@tail_recurse\nfn f(n: i64, a: i64) (i64, i64) {\n    if n == 0 {\n        return (a, 0);\n    }\n    let (x, y) = f(n - 1, a);\n    return (y, x);\n}\nfn main() i32 {\n    let (a, b) = f(3, 1);\n    return (a + b) as i32;\n}\n",
        "cannot become a jump: it is not in tail position",
    );
}

@test
fn tail_recurse_rejects_a_drop_after_the_call() {
    h::expect_err_msg(
        "drop",
        "@tail_recurse\nfn f(n: i64) i64 {\n    let s = String::from_str(\"x\");\n    if n == 0 {\n        return s.len() as i64;\n    }\n    return f(n - 1);\n}\nfn main() i32 {\n    return f(3) as i32;\n}\n",
        "cannot become a jump: 's' is dropped after it returns",
    );
}

@test
fn tail_recurse_rejects_a_defer_after_the_call() {
    h::expect_err_msg(
        "defer",
        "fn effect(x: i64) i64 {\n    return x;\n}\n@tail_recurse\nfn f(n: i64) i64 {\n    defer {\n        let _ = effect(1);\n    }\n    if n == 0 {\n        return 0;\n    }\n    return f(n - 1);\n}\nfn main() i32 {\n    return f(3) as i32;\n}\n",
        "cannot become a jump: a 'defer' block runs after it returns",
    );
}

@test
fn tail_recurse_rejects_code_after_the_call() {
    h::expect_err_msg(
        "code after",
        "fn effect(x: i64) i64 {\n    return x;\n}\n@tail_recurse\nfn f(n: i64) {\n    if n == 0 {\n        return;\n    }\n    f(n - 1);\n    let _ = effect(n);\n}\nfn main() i32 {\n    f(3);\n    return 0;\n}\n",
        "cannot become a jump: code runs after it returns",
    );
}

@test
fn tail_recurse_rejects_another_instance() {
    h::expect_err_msg(
        "generic arguments",
        "@tail_recurse\nfn f<T>(x: T, n: i64) i64 {\n    if n == 0 {\n        return 0;\n    }\n    return f::<i64>(n, n - 1);\n}\nfn main() i32 {\n    return f::<u8>(1, 3) as i32;\n}\n",
        "cannot become a jump: it may call another instance of the function",
    );
}

@test
fn tail_recurse_rejects_an_argument_of_another_type() {
    h::expect_err_msg(
        "receiver of another instance",
        "struct W<T> {\n    pub v: T,\n}\nextend<T> W<T> {\n    @tail_recurse\n    fn depth(self: &W<T>, n: i64) i64 {\n        if n == 0 {\n            return 0;\n        }\n        let o = W::<i64> { v: 1 };\n        return o.depth(n - 1);\n    }\n}\nfn main() i32 {\n    let w = W::<u8> { v: 1 };\n    return w.depth(2) as i32;\n}\n",
        "cannot become a jump: the argument for parameter 'self' has another type than the parameter",
    );
}

@test
fn tail_recurse_rejects_a_borrow_of_the_frame() {
    h::expect_err_msg(
        "borrow",
        "@tail_recurse\nfn f(p: &i64, n: i64) i64 {\n    let x = n;\n    if n == 0 {\n        return *p;\n    }\n    return f(&x, n - 1);\n}\nfn main() i32 {\n    let a = 1i64;\n    return f(&a, 3) as i32;\n}\n",
        "cannot become a jump: the argument for parameter 'p' may hold a borrow of 'x', which the next iteration overwrites",
    );
}

@test
fn tail_recurse_rejects_a_raw_address_of_the_frame() {
    h::expect_err_msg(
        "raw address",
        "@tail_recurse\nfn f(n: i64) i64 {\n    let x = n;\n    let p = &x as *const i64;\n    if n == 0 {\n        return unsafe *p;\n    }\n    return f(n - 1);\n}\nfn main() i32 {\n    return f(3) as i32;\n}\n",
        "cannot become a jump: the function takes a raw address of 'x'",
    );
}

@test
fn tail_recurse_rejects_a_cancellation_check_after_the_call() {
    // The program imports std::parallel, which the in-process compile does not load: a build.
    h::expect_build_err(
        "cancellation",
        "import std::parallel::runtime as rt;\nimport std::parallel::sync as sync;\nimport std::time as time;\n@tail_recurse\nfn spin(n: i64) i64 {\n    if n == 0 {\n        return 0;\n    }\n    time::sleep(time::Duration::from_nanos(1));\n    return spin(n - 1);\n}\nfn main() i32 {\n    let wg = sync::WaitGroup::new();\n    wg.add(1);\n    let w = wg.clone();\n    launch || {\n        let _ = spin(3);\n        w.done();\n    };\n    let _ = rt::request_cancel(rt::current_key(), rt::CR_USER);\n    wg.wait();\n    rt::shutdown();\n    return 0;\n}\n",
        "cannot become a jump: it can accept a task cancellation",
    );
}

@test
fn tail_recurse_rejects_a_call_from_a_closure() {
    h::expect_err_msg(
        "closure",
        "@tail_recurse\nfn f(n: i64) i64 {\n    let g = || f(n - 1);\n    if n == 0 {\n        return 0;\n    }\n    return g();\n}\nfn main() i32 {\n    return f(2) as i32;\n}\n",
        "cannot become a jump: the call is inside a closure",
    );
}

@test
fn tail_recurse_requires_a_call_to_itself() {
    h::expect_err_msg(
        "no call",
        "@tail_recurse\nfn f(n: i64) i64 {\n    return n;\n}\nfn main() i32 {\n    return f(0) as i32;\n}\n",
        "'@tail_recurse' function 'f' never calls itself",
    );
}

@test
fn tail_recurse_applies_to_a_function_with_a_body() {
    h::expect_err_msg(
        "extern",
        "extern \"C\" {\n    @tail_recurse\n    fn abs(x: i32) i32;\n}\nfn main() i32 {\n    return unsafe abs(0);\n}\n",
        "'@tail_recurse' may only be applied to a function with a body",
    );
}

// A call whose argument diverges never runs: it is neither converted nor an error.
@test
fn tail_recurse_ignores_a_call_that_never_runs() {
    let c = h::compile_c_user(
        "@tail_recurse\nfn f(x: i64, n: i64) i64 {\n    if n == 0 {\n        return x;\n    }\n    if n == 1 {\n        return f(panic(\"stop\"), n - 1);\n    }\n    return f(x, n - 1);\n}\nfn main() i32 {\n    return f(0, 3) as i32;\n}\n",
    );
    assert(c.ok(), "no error");
    assert(!h::c_fn(unsafe str::from_cstr(c.code), "int64_t f(").contains(" f("), "live self-call becomes a loop");
}

@test
fn tail_call_rejects_missing_tail_call() {
    h::expect_err_msg(
        "no tail call",
        "@tail_call\nfn f(n: i64) i64 {\n    return n;\n}\nfn main() i32 {\n    return f(0) as i32;\n}\n",
        "'@tail_call' function 'f' has no tail call",
    );
}

@test
fn tail_call_rejects_drop_after_call() {
    h::expect_err_msg(
        "drop after tail call",
        "fn g(n: i64) i64 {\n    return n;\n}\n@tail_call\nfn f(n: i64) i64 {\n    let s = String::from_str(\"hi\");\n    let _ = s.len();\n    return g(n);\n}\nfn main() i32 {\n    return f(0) as i32;\n}\n",
        "'@tail_call': this tail call cannot become a jump: 's' is dropped after it returns",
    );
}

@test
fn tail_call_rejects_defer_after_call() {
    h::expect_err_msg(
        "defer after tail call",
        "fn effect(x: i64) i64 {\n    return x;\n}\nfn g(n: i64) i64 {\n    return n;\n}\n@tail_call\nfn f(n: i64) i64 {\n    defer {\n        let _ = effect(1);\n    }\n    return g(n);\n}\nfn main() i32 {\n    return f(0) as i32;\n}\n",
        "'@tail_call': this tail call cannot become a jump: a 'defer' block runs after it returns",
    );
}

@test
fn tail_call_rejects_borrow_of_frame() {
    h::expect_err_msg(
        "borrow of frame",
        "fn g(p: &i64, n: i64) i64 {\n    return *p + n;\n}\n@tail_call\nfn f(p: &i64, n: i64) i64 {\n    let x = n;\n    if n == 0 {\n        return *p;\n    }\n    return g(&x, n - 1);\n}\nfn main() i32 {\n    let a = 1i64;\n    return f(&a, 3) as i32;\n}\n",
        "'@tail_call': this tail call cannot become a jump: argument 1 may hold a borrow of 'x', which the call's frame teardown invalidates",
    );
}

@test
fn tail_call_rejects_raw_address_of_frame() {
    h::expect_err_msg(
        "raw address of frame",
        "fn g(n: i64) i64 {\n    return n;\n}\n@tail_call\nfn f(n: i64) i64 {\n    let x = n;\n    let p = &x as *const i64;\n    if n == 0 {\n        return unsafe *p;\n    }\n    return g(n - 1);\n}\nfn main() i32 {\n    return f(3) as i32;\n}\n",
        "'@tail_call': this tail call cannot become a jump: the function takes a raw address of 'x', which could be read after the call",
    );
}

@test
fn tail_call_rejects_variadic_function() {
    h::expect_err_msg(
        "variadic tail_call",
        "fn g(n: i32) i32 {\n    return n;\n}\n@tail_call\nfn f(n: i32, ...) i32 {\n    return g(n);\n}\nfn main() i32 {\n    return f(0, 1);\n}\n",
        "'@tail_call': this tail call cannot become a jump: variadic functions and calls cannot be tail calls",
    );
}

@test
fn tail_call_applies_to_a_function_with_a_body() {
    h::expect_err_msg(
        "extern tail_call",
        "extern \"C\" {\n    @tail_call\n    fn abs(x: i32) i32;\n}\nfn main() i32 {\n    return unsafe abs(0);\n}\n",
        "'@tail_call' may only be applied to a function with a body",
    );
}

@test
fn tail_call_indirect_filters_cancellation_by_fn_signature() {
    // A cancelling fn value of arity 0 must not block an indirect @tail_call of arity 2.
    let ok = h::diff_build(
        M"(import std::parallel::runtime as rt;
import std::parallel::sync as sync;
import std::time as time;
fn cancel0() i32 {
    time::sleep(time::Duration::from_nanos(1));
    return 0;
}
fn run0(f: fn() i32) i32 {
    return f();
}
fn done2(a: i32, b: i32) i32 {
    return a + b;
}
@tail_call
fn step2(f: fn(i32, i32) i32, a: i32, b: i32) i32 {
    return f(a, b);
}
fn main() i32 {
    let wg = sync::WaitGroup::new();
    wg.add(1);
    let w = wg.clone();
    launch || {
        let _ = run0(cancel0);
        let _ = step2(done2, 1, 2);
        w.done();
    };
    let _ = rt::request_cancel(rt::current_key(), rt::CR_USER);
    wg.wait();
    rt::shutdown();
    return 0;
}
)",
        [],
    );
    if !ok.built {
        eprintln("tail_call_indirect_filters_cancellation_by_fn_signature: {}", ok.diag.as_str());
    }
    assert(ok.built, "unrelated-arity cancelling fn value does not block indirect @tail_call");
    // A cancelling fn value of matching arity and non-void return still carries a cancellation check.
    h::expect_build_err(
        "matching-arity cancelling fn value blocks indirect @tail_call",
        M"(import std::parallel::runtime as rt;
import std::parallel::sync as sync;
import std::time as time;
fn cancel2(a: i32, b: i32) i32 {
    time::sleep(time::Duration::from_nanos(1));
    return a + b;
}
@tail_call
fn step2(f: fn(i32, i32) i32, a: i32, b: i32) i32 {
    return f(a, b);
}
fn main() i32 {
    let wg = sync::WaitGroup::new();
    wg.add(1);
    let w = wg.clone();
    launch || {
        let _ = step2(cancel2, 1, 2);
        w.done();
    };
    let _ = rt::request_cancel(rt::current_key(), rt::CR_USER);
    wg.wait();
    rt::shutdown();
    return 0;
}
)",
        "cannot become a jump: it can accept a task cancellation",
    );
}

@test
fn tail_call_c_backend_emits_musttail_for_matching_signatures() {
    let c = h::compile_c_user(
        M"(struct Tab {
    ops: [OpFn; 2],
}
type OpFn = fn(u64, *const Tab) u32;
fn op_halt(n: u64, _t: *const Tab) u32 {
    return n as u32;
}
fn bump(x: u64) u64 {
    return x + 1;
}
@noinline
fn mismatch(a: u64, b: u64) u32 {
    return (a + b) as u32;
}
@tail_call
fn op_step(n: u64, t: *const Tab) u32 {
    let f = unsafe (*t).ops[(n != 0) as usize];
    return f(n - 1, t);
}
@tail_call
fn even(n: u64) u32 {
    if n == 0 {
        return 1;
    }
    let _ = bump(n);
    return odd(n - 1);
}
@tail_call
fn odd(n: u64) u32 {
    if n == 0 {
        return 0;
    }
    return even(n - 1);
}
@tail_call
fn cross_sig(n: u64) u32 {
    return mismatch(n, 1);
}
fn main() i32 {
    let t = Tab { ops: [op_halt, op_step] };
    return (op_step(1, &t) + even(2) + cross_sig(1)) as i32;
}
)",
    );
    assert(c.ok(), "valid @tail_call functions emit C");
    let code = unsafe str::from_cstr(c.code);
    assert(
        h::c_fn(code, "uint32_t op_step(").contains("SC_MUSTTAIL return f("),
        "indirect matching signature emits SC_MUSTTAIL",
    );
    assert(
        h::c_fn(code, "uint32_t even(").contains("SC_MUSTTAIL return odd("),
        "direct mutual tail call emits SC_MUSTTAIL",
    );
    assert(
        h::c_fn(code, "uint32_t odd(").contains("SC_MUSTTAIL return even("),
        "reverse mutual tail call emits SC_MUSTTAIL",
    );
    let cs = h::c_fn(code, "uint32_t cross_sig(");
    assert(cs.contains("return mismatch(") && !cs.contains("SC_MUSTTAIL"), "mismatched signature omits SC_MUSTTAIL");
}

// A `never` value exists nowhere: the code that reads one is unreachable, so every position it can
// take (an argument, a `let` initializer, a struct or array member, either operand of an arithmetic,
// comparison or logical operator, a returned value, a method receiver through a binding) builds and
// runs to the panic. The program takes the form to run from its argument count; with none it
// exits 0.
const NEVER_FORMS: str = M"(struct P {
    pub a: String,
    pub b: i64,
}
extend P {
    fn get(self: &P) i64 {
        return self.b;
    }
}
fn g(x: i64, n: i64) i64 {
    return x + n;
}
@noreturn
fn stop() {
    panic("stop");
}
fn form(n: i64) i64 {
    if n == 1 {
        return g(stop(), n - 1);
    }
    if n == 2 {
        let s: String = stop();
        return s.len() as i64;
    }
    if n == 3 {
        let p = P { a: stop(), b: 1 };
        return p.b;
    }
    if n == 4 {
        let a: [i64; 2] = [stop(), 2];
        return a[1];
    }
    if n == 5 {
        return n + stop();
    }
    if n == 6 {
        return stop() * n;
    }
    if n == 7 && n < stop() {
        return 1;
    }
    if n == 8 && stop() {
        return 1;
    }
    if n == 9 {
        let s: String = string(n);
        return s.len() as i64;
    }
    if n == 10 {
        let p: &P = stop();
        return p.get();
    }
    return 0;
}
fn string(n: i64) String {
    if n == 9 {
        return stop();
    }
    return String::from_str("r");
}
fn main(args: Vector<str>) i32 {
    return form(args.len() as i64 - 1) as i32;
}
)";

// One build, one run per form: each form reaches its panic, and with no argument the program exits 0.
@test
fn a_never_value_builds_in_every_position() {
    let b = h::diff_build(NEVER_FORMS, []);
    if !b.built {
        eprintln("{}", b.diag.as_str());
    }
    assert(b.built, "the forms build");
    let forms: []str = [
        "argument",
        "let initializer",
        "struct member",
        "array element",
        "right operand",
        "left operand",
        "comparison operand",
        "logical operand",
        "returned value",
        "method receiver",
    ];
    let none = h::diff_run(&b, "");
    assert_eq(none.exit, 0);
    let mut args = String::new();
    for i in 0..forms.len() {
        args.push_str(" x");
        let r = h::diff_run(&b, &args);
        let ok = r.exit != 0 && r.err.contains("panic: stop");
        if !ok {
            eprintln("{}: exit {}: {}", forms[i], r.exit, r.err.as_str());
        }
        assert(ok, forms[i]);
    }
}

// A constant whose evaluation lowers a body that calls a method of an extend checked later in the
// same cycle must read the same call shape as the run-time code: the argument `bump(&mut x)` runs
// before `x` is borrowed for `self`, so `m` sees 11, not 1.
fn const_eval_keeps_call_shape_of_a_later_method(b: &mut h::ExitBatch) {
    b.add(
        "const equals run time",
        "const X: i32 = h();\nfn h() i32 {\n    let mut x: i32 = 1;\n    return x.m(bump(&mut x));\n}\nconst G: i32 = X + 1;\nextend i32 {\n    pub fn m(self: &Self, b: i32) i32 {\n        if b == 7 {\n            return G;\n        }\n        return *self + b;\n    }\n}\nfn bump(x: &mut i32) i32 {\n    *x += 10;\n    return 0;\n}\nfn main() i32 {\n    return (X != h()) as i32;\n}\n",
        0,
    );
}

fn tail_call_mutual_and_indirect_run_in_constant_stack(b: &mut h::ExitBatch) {
    b.add(
        "mutual, expression-branch, and indirect threaded dispatch run in constant stack",
        M"(struct Vm {
    steps: u64,
}
type OpFn = fn(*mut Vm, *const u64, *mut u64, *const Tab) u32;
struct Tab {
    ops: [OpFn; 3],
}
fn op_halt(_vm: *mut Vm, _ip: *const u64, regs: *mut u64, _tab: *const Tab) u32 {
    return (unsafe regs[0]) as u32;
}
@tail_call
fn op_add(vm: *mut Vm, ip: *const u64, regs: *mut u64, tab: *const Tab) u32 {
    let ins = unsafe *ip;
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let s2 = (ins >> 24 & 0xFF) as usize;
    unsafe {
        regs[dst] = regs[s1].wrapping_add(regs[s2]);
    }
    let nip = unsafe { ip + 1 };
    let nop = (unsafe *nip & 0xFF) as usize;
    let f = unsafe (*tab).ops[nop];
    return f(vm, nip, regs, tab);
}
@tail_call
fn op_dec_jnz(vm: *mut Vm, ip: *const u64, regs: *mut u64, tab: *const Tab) u32 {
    let ins = unsafe *ip;
    let reg = (ins >> 8 & 0xFF) as usize;
    let off = (ins >> 32) as i32;
    let v = (unsafe regs[reg]).wrapping_sub(1);
    unsafe {
        regs[reg] = v;
    }
    let nip = if v != 0 {
        unsafe { ip + off as isize }
    } else {
        unsafe { ip + 1 }
    };
    let nop = (unsafe *nip & 0xFF) as usize;
    let f = unsafe (*tab).ops[nop];
    return f(vm, nip, regs, tab);
}
@tail_call
fn even(n: u64) u32 {
    if n == 0 {
        return 1;
    }
    return odd(n - 1);
}
@tail_call
fn odd(n: u64) u32 {
    if n == 0 {
        return 0;
    }
    return even(n - 1);
}
@tail_call
fn branch_a(n: u64) u32 {
    if n == 0 {
        return 1;
    }
    return if (n & 1) == 0 { branch_b(n - 1) } else { branch_c(n - 1) };
}
@tail_call
fn branch_b(n: u64) u32 {
    return branch_a(n);
}
@tail_call
fn branch_c(n: u64) u32 {
    return branch_a(n);
}
fn main() i32 {
    let tab = Tab { ops: [op_halt, op_add, op_dec_jnz] };
    let code: [u64; 3] = [
        1u64 | 0u64 << 8 | 0u64 << 16 | 1u64 << 24,
        2u64 | 2u64 << 8 | (-1i32 as u32 as u64) << 32,
        0u64,
    ];
    let mut regs: [u64; 4] = [0, 3, 500000, 0];
    let mut vm = Vm { steps: 0 };
    let r = op_add(&mut vm, &code[0], &mut regs[0], &tab);
    let m = even(500000);
    let e = branch_a(500000);
    return (r != 1500000 || m != 1 || e != 1) as i32;
}
)",
        0,
    );
}

@test
fn exit_cases_00() {
    let mut b = h::ExitBatch::new();
    question_error_path_frees_owned_locals(&mut b);
    closure_frees_by_value_params(&mut b);
    temporary_receivers_and_places_are_freed(&mut b);
    deeply_nested_owner_frees(&mut b);
    wide_shared_member_type_compiles(&mut b);
    long_else_if_chains_compile(&mut b);
    long_sum_compiles(&mut b);
    comparison_operands_are_read_not_moved(&mut b);
    compound_bit_assignments_evaluate(&mut b);
    inclusive_range_ends_at_type_max(&mut b);
    inlined_repeat_keeps_its_count(&mut b);
    large_alignment_layout_is_stable(&mut b);
    memory_intrinsics_evaluate_at_compile_time(&mut b);
    const_fn_of_an_extend_with_a_lifetime_evaluates(&mut b);
    const_eval_keeps_call_shape_of_a_later_method(&mut b);
    tail_call_mutual_and_indirect_run_in_constant_stack(&mut b);
    b.run();
}
