// Tests for slice/array destructuring patterns (`[]`, `[x]`, `[a, b, ..]`, `[first, ..mid, last]`),
// slice/array exhaustiveness, `matches(val, pat [if guard])`, and formatter preservation.
import tests::harness as h;
import fmt::builder as fbld;

@test
fn slice_patterns_and_matches_run() {
    let mut b = h::ExitBatch::new();
    b.add(
        "slice patterns (exact, prefix, suffix, middle rest) and exhaustive switch",
        M"(fn classify(xs: []i32) i32 {
    return switch xs {
        [] => 0,
        [x] => x,
        [a, b] => a * 10 + b,
        [first, ..mid, last] => first * 100 + mid.len() as i32 * 10 + last,
    };
}
fn main() i32 {
    let a0: [i32; 0] = [];
    if classify(a0) != 0 { return 1; }
    let a1: [i32; 1] = [7];
    if classify(a1) != 7 { return 2; }
    let a2: [i32; 2] = [3, 4];
    if classify(a2) != 34 { return 3; }
    let a5: [i32; 5] = [2, 9, 8, 7, 5];
    if classify(a5) != 235 { return 4; }
    let mut tail_sum: i32 = 0;
    switch a5[0..] {
        [1, ..] => { return 5; },
        [2, ..rest] => {
            for i in 0..rest.len() {
                tail_sum += rest[i];
            }
        },
        [..] => { return 6; },
    }
    if tail_sum != 29 { return 7; }
    return 0;
}
)",
        0,
    );
    b.add(
        "fixed array patterns and nested patterns with exhaustiveness",
        M"(fn bool_pair(pair: [bool; 2]) i32 {
    return switch pair {
        [true, true] => 3,
        [true, false] => 2,
        [false, true] => 1,
        [false, false] => 0,
    };
}
fn ends(arr: [i32; 4]) i32 {
    return switch arr {
        [a, ..mid, b] => a + b + mid[0] + mid[1],
    };
}
fn main() i32 {
    if bool_pair([true, false]) != 2 { return 1; }
    if bool_pair([false, false]) != 0 { return 2; }
    if ends([1, 2, 3, 4]) != 10 { return 3; }
    return 0;
}
)",
        0,
    );
    b.add(
        "matches(val, pat) and matches(val, pat if guard)",
        M"(enum Tok {
    Num(i32),
    Ident,
    Eof,
}
fn main() i32 {
    let t = Tok::Num(42);
    if !matches(t, Tok::Num(v) if v > 10) { return 1; }
    if matches(t, Tok::Num(v) if v < 10) { return 2; }
    if matches(t, Tok::Ident | Tok::Eof) { return 3; }
    let xs: [i32; 3] = [1, 2, 3];
    if !matches(xs[0..], [1, .., 3]) { return 4; }
    if matches(xs[0..], [2, ..]) { return 5; }
    if !matches(t, _) { return 6; }
    return 0;
}
)",
        0,
    );
    b.run();
}

@test
fn slice_pattern_errors() {
    h::expect_err_msg(
        "at most one .. in slice pattern",
        M"(fn f(xs: []i32) i32 {
    return switch xs {
        [.., ..] => 1,
        _ => 0,
    };
}
fn main() i32 { return 0; }
)",
        "at most one '..'",
    );
    h::expect_err_msg(
        "non-exhaustive slice switch missing length 1",
        M"(fn f(xs: []i32) i32 {
    return switch xs {
        [] => 0,
        [a, b, ..] => a + b,
    };
}
fn main() i32 { return 0; }
)",
        "not exhaustive",
    );
    h::expect_err_msg(
        "wrong fixed array pattern length",
        M"(fn f(a: [i32; 3]) i32 {
    return switch a {
        [x, y] => x + y,
    };
}
fn main() i32 { return 0; }
)",
        "array pattern has 2 elements, expected 3",
    );
    h::expect_err_msg(
        "slice pattern on non-slice type",
        M"(fn f(x: i32) i32 {
    return switch x {
        [a] => a,
        _ => 0,
    };
}
fn main() i32 { return 0; }
)",
        "SeqIndex",
    );
}

@test
fn fmt_preserves_slice_patterns_and_matches() {
    let src = "fn f(xs: []i32) bool {\n    let ok = matches(xs, [1, ..mid, 9] if mid.len() > 0);\n    return switch xs {\n        [] => false,\n        [x] => x == 0,\n        [first, ..rest] => ok && first == rest[0],\n    };\n}\n";
    let pa = h::parse_ast_for_fmt(src);
    assert_eq(pa.errors, 0);
    let mut out = String::new();
    fbld::format_program(&pa.ast, src, 120, &mut out);
    assert_eq(out.as_str(), src);
}
