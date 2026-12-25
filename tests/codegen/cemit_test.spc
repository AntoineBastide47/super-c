// Streaming-backend cases: subset functions emit as strict C11, the result compiles
// with a real C compiler under -Werror, RUNS, and returns the same values the language semantics
// require: the behavioral half of the exit gate on the current subset. Determinism: two serial
// emissions must be byte-identical.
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
import tests::harness as h;

// Emit `names` as one TU; assert every body lowers, verifies, and emits.
fn emit_tu(p: &loader::Package, names: *const str, n: usize, em: &mut cb::CEmit) {
    em.out.clear();
    em.out.push_str("#include \"super_rt.h\"\n");
    let u = (p.modules.len() - 1) as ModuleId;
    // Prototypes first so call order never matters.
    let mut bodies = Vector::<irl::Lowerer>::new();
    for i in 0..n {
        let node = h::find_fn(p, unsafe names[i]);
        assert(node != NODE_NONE, "function found");
        let mut lw = irl::Lowerer::new(p, u, node);
        assert(lw.lower_fn(node), "body lowers");
        let tp = p.module_ast_const(u).type_bound();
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
    let p = h::typed_package(&src);
    let mut em = cb::CEmit::new(&p);
    let names: [str; 1] = ["wide"];
    emit_tu(&p, &names[0], 1, &mut em);
    assert(is_temp(&em.out, ".f0 = "), "the far-read field value stays a declared temporary");
    assert(!is_temp(&em.out, ".f299 = "), "the near-read field value folds");
}

// The emitted assert location counts the line ends the diagnostics count: `\n`, `\r\n`, and a lone `\r`.
@test
fn assert_line_counts_every_line_end() {
    let p = h::typed_package(
        "pub fn f(a: i32) i32 {\r\n    let b = a + 1;\r    let c = b * 2;\n    assert(c > 0, \"pos\");\r    return c;\r}\rfn main() i32 { return 0; }",
    );
    let mut em = cb::CEmit::new(&p);
    let names: [str; 1] = ["f"];
    emit_tu(&p, &names[0], 1, &mut em);
    assert(em.out.contains("<harness>:4\\n"), "the assert reports line 4");
}
