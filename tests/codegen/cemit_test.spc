// Streaming-backend cases: subset functions emit as strict C11, the result compiles
// with a real C compiler under -Werror, RUNS, and returns the same values the language semantics
// require: the behavioral half of the exit gate on the current subset. Determinism: two serial
// emissions must be byte-identical.
import driver_shim as shim;
import module::loader as loader;
import ast::ast as *;
import resolver::resolver as res;
import typechecker::typechecker as tc;
import ir::interp as iri;
import ir::lower as irl;
import ir::verify as irv;
import emit::cemit as cb;
import driver::util as dutil;
import tests::cli_harness as cli;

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

// Emit `names` as one TU; assert every body lowers, verifies, and emits.
fn emit_tu(p: &loader::Package, names: *const str, n: usize, em: &mut cb::CEmit) {
    em.out.clear();
    em.out.push_str("#include \"super_rt.h\"\n");
    let u = (p.modules.len() - 1) as ModuleId;
    // Prototypes first so call order never matters.
    let mut bodies = Vector::<irl::Lowerer>::new();
    for i in 0..n {
        let node = find_fn(p, unsafe names[i]);
        assert(node != NODE_NONE, "function found");
        let mut lw = irl::Lowerer::new(p, u, node);
        assert(lw.lower_fn(node), "body lowers");
        let tp = unsafe (&*p.module_ast_const(u)).type_bound();
        assert(irv::verify(&lw.body, tp, p).len() == 0, "body verifies");
        bodies.push(lw);
    }
    for i in 0..bodies.len() {
        let node = bodies.at(i).body.owner.node;
        let mut sym = String::new();
        let tgt = em.mg.method_target(u, node);
        assert(em.mg.fn_sym(u, node, tgt, &mut sym), "symbol renders");
        let ok = em.emit_fn(&bodies.at(i).body, &sym);
        assert(ok, "body emits");
    }
}

// Write the buffer + a `main` returning `expect_expr` into a scratch project, compile strict C11, run,
// return exit code.
fn compile_run(em: &cb::CEmit, main_body: str) i32 {
    let p = cli::proj_new();
    let root = p.dir();
    let mut src = String::from_str(&em.out);
    // The probe is the whole program: it holds the external definitions of super_rt.h's inline helpers.
    src.push_str("SC_RT_EXTERNS\n");
    // The runtime traps the inline helpers of super_rt.h call (std/rt/base.spc in a program).
    src.push_str(
        "_Noreturn void __sc_panic(const char *__m) { fputs(__m, stderr); abort(); }\n_Noreturn void __sc_panic_str(const uint8_t *__p, size_t __n) { fwrite(__p, 1, __n, stderr); abort(); }\n_Noreturn void __sc_trap_order(void) { abort(); }\n",
    );
    src.push_str(main_body);
    p.mkfile("probe.c", &src);
    // The runtime header the emitted code includes (arithmetic helpers, the traps' prototypes).
    let rt = format("{}/rt", root);
    assert(dutil::write_super_rt(&rt, false) >= 0, "runtime header written");
    // -pedantic-errors: the emitted output is portable C11, no GNU extensions (ZST storage is
    // elided, so even zero-sized types spell portably).
    let mut cmd = format(
        "\"{}\" -std=c11 -pedantic-errors -Wall -Werror -funsigned-char -ffp-contract=off -I{} -o {}/probe {}/probe.c",
        unsafe str::from_cstr(cli::cc_name()),
        rt.as_str(),
        root,
        root,
    );
    assert(cli::run_quiet(cmd.cstr()) == 0, "strict C11 compile");
    let mut bin = format("{}/probe", root);
    return cli::run_with(bin.cstr(), null, null, null, "");
}

@test
fn arithmetic_and_branches_behave() {
    if !cli::has_cc() {
        return; // the C compiler builds it
    }
    let p = typed_package(
        "pub fn collatz_steps(n0: u64) u64 { let mut n = n0; let mut steps: u64 = 0; while n != 1 { if n % 2 == 0 { n = n / 2; } else { n = 3 * n + 1; } steps += 1; } return steps; }\npub fn mix(a: i32, b: i32) i32 { let mut acc = a * 3 - b; acc = acc ^ (b << 2); if acc < 0 { acc = -acc; } return acc % 251; }\nfn main() i32 { return 0; }",
    );
    let mut em = cb::CEmit::new(&p);
    let names: [str; 2] = ["collatz_steps", "mix"];
    emit_tu(&p, &names[0], 2, &mut em);
    let mut m1 = String::new();
    m1.push_str("int main(void) {\n");
    // collatz(27) = 111; mix(45, 17) = ((45*3-17) ^ (17<<2)) then abs, % 251.
    m1.push_str("  if (collatz_steps(27ULL) != 111ULL) return 1;\n");
    m1.push_str("  int32_t acc = 45 * 3 - 17; acc = acc ^ (17 << 2); if (acc < 0) acc = -acc;\n");
    m1.push_str("  if (mix(45, 17) != acc % 251) return 2;\n  return 0;\n}\n");
    let rc = compile_run(&em, &m1);
    assert(rc == 0, "emitted C behaves");
}

@test
fn calls_and_recursion_behave() {
    if !cli::has_cc() {
        return; // the C compiler builds it
    }
    let p = typed_package(
        "pub fn gcd(a: u64, b: u64) u64 { if b == 0 { return a; } return gcd(b, a % b); }\npub fn lcm(a: u64, b: u64) u64 { return a / gcd(a, b) * b; }\nfn main() i32 { return 0; }",
    );
    let mut em = cb::CEmit::new(&p);
    let names: [str; 2] = ["gcd", "lcm"];
    emit_tu(&p, &names[0], 2, &mut em);
    let mut m1 = String::new();
    m1.push_str(
        "int main(void) {\n  if (gcd(1071ULL, 462ULL) != 21ULL) return 1;\n  if (lcm(21ULL, 6ULL) != 42ULL) return 2;\n  return 0;\n}\n",
    );
    let rc = compile_run(&em, &m1);
    assert(rc == 0, "emitted calls behave");
}

// Whether the value after `field` in `c` is a declared temporary (`_` and a digit).
fn is_temp(c: str, field: str) bool {
    let k = c.find(field);
    assert(k >= 0, field);
    let at = k as usize + field.len();
    return c.byte_at(at) == b'_' && c.byte_at(at + 1) >= b'0' && c.byte_at(at + 1) <= b'9';
}

// A single-use temporary folds into its read only within the inline look-ahead bound: the first
// of 300 field values stays a declared temporary, the last folds into the struct literal.
@test
fn far_read_stays_declared() {
    let mut src = String::from_str("pub struct W { ");
    for i in 0u64..300 {
        src.push_str("pub f");
        src.push_u64(i);
        src.push_str(": i64, ");
    }
    src.push_str("}\npub fn wide(y: i64) i64 { let w = W { ");
    for i in 0u64..300 {
        src.push_str("f");
        src.push_u64(i);
        src.push_str(": y + ");
        src.push_u64(i);
        src.push_str(", ");
    }
    src.push_str("}; return w.f0 + w.f299; }\nfn main() i32 { return 0; }");
    let p = typed_package(&src);
    let mut em = cb::CEmit::new(&p);
    let names: [str; 1] = ["wide"];
    emit_tu(&p, &names[0], 1, &mut em);
    assert(is_temp(&em.out, ".f0 = "), "the far-read field value stays a declared temporary");
    assert(!is_temp(&em.out, ".f299 = "), "the near-read field value folds");
}

// The emitted assert location counts the line ends the diagnostics count: `\n`, `\r\n`, and a lone `\r`.
@test
fn assert_line_counts_every_line_end() {
    let p = typed_package(
        "pub fn f(a: i32) i32 {\r\n    let b = a + 1;\r    let c = b * 2;\n    assert(c > 0, \"pos\");\r    return c;\r}\rfn main() i32 { return 0; }",
    );
    let mut em = cb::CEmit::new(&p);
    let names: [str; 1] = ["f"];
    emit_tu(&p, &names[0], 1, &mut em);
    assert(em.out.contains("<harness>:4\\n"), "the assert reports line 4");
}
