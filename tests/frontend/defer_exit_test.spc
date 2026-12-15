// Tests for exit-aware scoped teardown (`defer(ok)` and `defer(err)`) on Result and Option
// functions, including `?` propagation, explicit `return Ok`/`Err`/`Some`/`None`, dynamic returns,
// LIFO ordering with unconditional `defer`, owning values, error diagnostics, and formatting.
import tests::harness as h;
import fmt::builder as fbld;

@test
fn defer_ok_and_err_run() {
    let mut b = h::ExitBatch::new();
    b.add(
        "defer(ok), defer(err), and plain defer on Result, Option, ?, and dynamic return",
        M"(fn fail_if(bad: bool) Result<i32, i32> {
    if bad { return Err(9); }
    return Ok(10);
}

fn work_res(bad: bool, log: &mut String) Result<i32, i32> {
    defer log.push_str("A");
    defer(ok) log.push_str("O");
    defer(err) log.push_str("E");
    let v = fail_if(bad)?;
    return Ok(v + 1);
}

fn work_dynamic(res: Result<i32, i32>, log: &mut String) Result<i32, i32> {
    defer { log.push_str("1"); }
    defer(ok) { log.push_str("2"); }
    defer(err) { log.push_str("3"); }
    return res;
}

fn work_opt(x: Option<i32>, log: &mut String) Option<i32> {
    defer log.push_str("X");
    defer(ok) log.push_str("S");
    defer(err) log.push_str("N");
    let v = x?;
    return Some(v * 2);
}

fn block_exit(log: &mut String) Result<i32, i32> {
    {
        defer log.push_str("b");
        defer(ok) log.push_str("k");
        defer(err) log.push_str("r");
    }
    return Err(1);
}

fn main() i32 {
    let mut s = String::new();
    let r1 = work_res(false, &mut s);
    if r1.is_err() || s.as_str() != "OA" { return 1; }

    s.clear();
    let r2 = work_res(true, &mut s);
    if r2.is_ok() || s.as_str() != "EA" { return 2; }

    s.clear();
    let _ = work_dynamic(Ok(1), &mut s);
    if s.as_str() != "21" { return 3; }

    s.clear();
    let _ = work_dynamic(Err(2), &mut s);
    if s.as_str() != "31" { return 4; }

    s.clear();
    let o1 = work_opt(Some(5), &mut s);
    if o1.is_none() || s.as_str() != "SX" { return 5; }

    s.clear();
    let o2 = work_opt(None, &mut s);
    if o2.is_some() || s.as_str() != "NX" { return 6; }

    s.clear();
    let _ = block_exit(&mut s);
    if s.as_str() != "kb" { return 7; }
    return 0;
}
)",
        0,
    );
    b.run();
}

@test
fn defer_exit_errors() {
    h::expect_err_msg(
        "defer(err) rejected in non-Result/Option function",
        M"(fn plain() i32 {
    defer(err) { let _ = 1; }
    return 0;
}
fn main() i32 { return plain(); }
)",
        "require a function returning 'Result' or 'Option'",
    );
    h::expect_err_msg(
        "defer(ok) rejected in void function",
        M"(fn plain() {
    defer(ok) { let _ = 1; }
}
fn main() i32 { plain(); return 0; }
)",
        "require a function returning 'Result' or 'Option'",
    );
    h::expect_err_msg(
        "invalid defer mode rejected",
        M"(fn f() Result<i32, i32> {
    defer(maybe) { let _ = 1; }
    return Ok(0);
}
fn main() i32 { return 0; }
)",
        "expected 'ok' or 'err'",
    );
}

@test
fn fmt_preserves_defer_ok_and_err() {
    let src = "fn f(x: Result<i32, i32>) Result<i32, i32> {\n    defer cleanup();\n    defer(ok) commit();\n    defer(err) {\n        rollback();\n    }\n    return x;\n}\n";
    let pa = h::parse_ast_for_fmt(src);
    assert_eq(pa.errors, 0);
    let mut out = String::new();
    fbld::format_program(&pa.ast, src, 120, &mut out);
    assert_eq(out.as_str(), src);
}
