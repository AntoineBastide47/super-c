// Tests for comment-, whitespace-, and local/parameter-rename-invariant AST canonical hashing
// (`tuc::canon_ast_fn_hash`, `tuc::canon_ast_module_hash`) and signature early cutoff (`tuc::shapes`,
// `tuc::dep_hash`, `tuc::body_hash`).
import ast::ast as *;
import driver::tuc as tuc;
import tests::harness as h;

fn fn_hashes(src: str, include_body: bool) (u64, u64) {
    let ca = h::compile_ast(src, h::STAGE_RESOLVE);
    assert_eq(ca.errors, 0);
    let fid = h::nth_kind(&ca.ast, NodeKind::NODE_FUNCTION, 0);
    assert(fid != NODE_NONE, "found first function");
    let fh = tuc::canon_ast_fn_hash(&ca.ast, src, fid, include_body);
    let mh = tuc::canon_ast_module_hash(&ca.ast, src);
    return (fh, mh);
}

@test
fn canon_hash_ignores_comments_whitespace_and_local_renames() {
    let base = M"(/// Compute scaled sum.
fn compute(x: i32, y: i32) i32
    requires x >= 0
    ensures |res| res >= y
{
    let mut acc = x + y;
    // accumulate loop
    for i in 0..4 {
        acc += i;
    }
    return acc;
}
)";
    let reformatted_and_renamed = M"(/* completely different comment */
fn compute(   first_arg:   i32,   second_arg: i32  )   i32
    requires first_arg >= 0
    ensures |out_val| out_val >= second_arg
{
    // another comment here
    let mut total_sum = first_arg + second_arg;
    for step_idx in 0..4 {
        total_sum += step_idx;
    }
    return total_sum;
}
)";
    let (fh1, mh1) = fn_hashes(base, true);
    let (fh2, mh2) = fn_hashes(reformatted_and_renamed, true);
    assert_eq(fh1, fh2);
    assert_eq(mh1, mh2);

    // Signature-only hash matches as well.
    let (sh1, _) = fn_hashes(base, false);
    let (sh2, _) = fn_hashes(reformatted_and_renamed, false);
    assert_eq(sh1, sh2);
}

@test
fn canon_hash_detects_semantic_changes() {
    let base = M"(fn diff(a: i32, b: i32) i32 {
    let t = a - b;
    return t + 1;
}
)";
    let swapped = M"(fn diff(a: i32, b: i32) i32 {
    let t = b - a;
    return t + 1;
}
)";
    let diff_lit = M"(fn diff(a: i32, b: i32) i32 {
    let t = a - b;
    return t + 2;
}
)";
    let diff_op = M"(fn diff(a: i32, b: i32) i32 {
    let t = a + b;
    return t + 1;
}
)";
    let (fb, mb) = fn_hashes(base, true);
    let (fs, ms) = fn_hashes(swapped, true);
    let (fl, ml) = fn_hashes(diff_lit, true);
    let (fo, mo) = fn_hashes(diff_op, true);
    assert(fb != fs && mb != ms, "swapping locals changes hash");
    assert(fb != fl && mb != ml, "changing literal changes hash");
    assert(fb != fo && mb != mo, "changing operator changes hash");
}

@test
fn signature_early_cutoff_on_body_edit() {
    let v1 = M"(pub fn helper(n: i32) i32
    requires n > 0
{
    let a = n * 2;
    return a + 1;
}
)";
    let v2 = M"(// edited doc comment and completely different body
pub fn helper(count: i32) i32
    requires count > 0
{
    let mut acc = 0;
    for k in 0..count {
        acc += k * 3 + 7;
    }
    return acc;
}
)";
    let v3_sig_changed = M"(pub fn helper(n: i32) i32
    requires n >= 0
{
    let a = n * 2;
    return a + 1;
}
)";
    let (sig1, mod1) = fn_hashes(v1, false);
    let (sig2, mod2) = fn_hashes(v2, false);
    let (sig3, _) = fn_hashes(v3_sig_changed, false);
    assert_eq(sig1, sig2);
    assert(mod1 != mod2, "whole-module hash changes when body changes");
    assert(sig1 != sig3, "contract change invalidates signature hash");

    // Verify tuc::dep_hash (non-inlined) also achieves early cutoff across body edits.
    let mut ca1 = h::compile_ast(v1, h::STAGE_RESOLVE);
    let mut ca2 = h::compile_ast(v2, h::STAGE_RESOLVE);
    let u1 = ca1.pkg.modules.len() - 1;
    let u2 = ca2.pkg.modules.len() - 1;
    let f1 = h::nth_kind(&ca1.ast, NodeKind::NODE_FUNCTION, 0);
    let f2 = h::nth_kind(&ca2.ast, NodeKind::NODE_FUNCTION, 0);
    let a1 = replace(&mut ca1.ast, Ast::new(0));
    let a2 = replace(&mut ca2.ast, Ast::new(0));
    let _ = replace(ca1.pkg.modules[u1].ast.get_mut(), a1);
    let _ = replace(ca2.pkg.modules[u2].ast.get_mut(), a2);
    ca1.pkg.modules[u1].has_ast = true;
    ca2.pkg.modules[u2].has_ast = true;
    let sh1 = tuc::shapes(&ca1.pkg, "/tmp");
    let sh2 = tuc::shapes(&ca2.pkg, "/tmp");
    let d1 = tuc::dep_hash(&ca1.pkg, &sh1, DefId { module: u1 as ModuleId, node: f1 });
    let d2 = tuc::dep_hash(&ca2.pkg, &sh2, DefId { module: u2 as ModuleId, node: f2 });
    assert_eq(d1, d2);
    assert(
        tuc::body_hash(&ca1.pkg, u1 as u64 << 32 | f1 as u64) != tuc::body_hash(&ca2.pkg, u2 as u64 << 32 | f2 as u64),
    );
}
