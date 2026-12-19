// High-signal Rust pattern matching, exhaustiveness, guard, enum validity, and type soundness
// invariants (modeled on Rust #27282, #42987, #48832, #56379, #61188, #78123).
import tests::harness as h;

fn assert_ok(label: str, src: str) {
    let c = h::compile(src, h::STAGE_TYPECHECK);
    if !c.ok() {
        eprintln("{}: stage {}: {}", label, c.stage, str::from_cbuf(c.first));
    }
    assert(c.ok(), label);
}

fn check_err(fails: &mut i32, label: str, src: str, needle: str) {
    let c = h::compile(src, h::STAGE_TYPECHECK);
    let first = str::from_cbuf(c.first);
    if c.ok() || !c.msg_has(needle) {
        eprintln("FAIL {}: stage {}: {} (want '{}')", label, c.stage, first, needle);
        *fails += 1;
    }
}

// Group 1: Match/switch guard soundness (Rust #27282) and ref-pattern ownership (10 cases).
@test
fn rust_soundness_match_guards() {
    let mut fails = 0;

    // 1. Rust #27282: guard mutating the matched enum scrutinee while arm binds a ref to payload.
    check_err(
        &mut fails,
        "Rust #27282: guard cannot mutate matched scrutinee while payload borrowed",
        M"(fn main() i32 {
    let mut x: Option<Box<i32>> = Some(Box::new(5));
    return switch &x {
        Some(b) if { x = None; true } => **b,
        _ => 0,
    };
})",
        "borrowed",
    );

    // 2. Guard mutating outer variable borrowed by scrutinee.
    check_err(
        &mut fails,
        "guard cannot mutate variable borrowed by scrutinee",
        M"(fn main() i32 {
    let mut v = 10;
    let r = &v;
    return switch r {
        n if { v = 20; *n > 0 } => *n,
        _ => 0,
    };
})",
        "borrowed",
    );

    // 3. Guarded arm does not count toward exhaustiveness (even `if true`).
    check_err(
        &mut fails,
        "guarded arm does not cover variant",
        "enum E { A, B }\nfn f(e: E) i32 { return switch e { A if true => 1, B => 2 }; }\nfn main() i32 { return f(E::A); }\n",
        "not exhaustive",
    );

    // 4. Guarded wildcard does not cover remaining variants.
    check_err(
        &mut fails,
        "guarded wildcard is non-exhaustive",
        "fn f(x: i32) i32 { return switch x { _ if x > 0 => 1 }; }\nfn main() i32 { return f(1); }\n",
        "not exhaustive",
    );

    // 5. Moving a Free payload out of &E in switch arm is rejected.
    check_err(
        &mut fails,
        "cannot move Free payload out of &E in switch",
        M"(fn sink(s: String) i32 { return s.len() as i32; }
fn bad(e: &Option<String>) i32 {
    return switch e {
        Some(s) => sink(*s),
        None => 0,
    };
}
fn main() i32 { let o = Some(String::from_str("hi")); return bad(&o); })",
        "cannot move a Free value out of a dereference",
    );

    // 6. Moving a Free payload out of &mut E in switch arm is rejected.
    check_err(
        &mut fails,
        "cannot move Free payload out of &mut E in switch",
        M"(fn sink(s: String) i32 { return s.len() as i32; }
fn bad(e: &mut Option<String>) i32 {
    return switch e {
        Some(s) => sink(*s),
        None => 0,
    };
}
fn main() i32 { let mut o = Some(String::from_str("hi")); return bad(&mut o); })",
        "cannot move a Free value out of a dereference",
    );

    // 7. Or-pattern binding missing on one alternative rejected.
    check_err(
        &mut fails,
        "or-pattern binding missing in alternative",
        "enum E { A(i32), B }\nfn f(e: E) i32 { return switch e { A(x) | B => x }; }\nfn main() i32 { return f(E::B); }\n",
        "binding",
    );

    // 8. Or-pattern with payload bindings rejected.
    check_err(
        &mut fails,
        "or-pattern binding rejected",
        "enum E { A(i32), B(bool) }\nfn f(e: E) i32 { return switch e { A(x) | B(x) => 1 }; }\nfn main() i32 { return f(E::A(1)); }\n",
        "or-pattern",
    );

    // 9. Qualified variant pattern naming wrong enum rejected.
    check_err(
        &mut fails,
        "qualified variant from wrong enum",
        "enum E { A }\nenum F { A }\nfn f(e: E) i32 { return switch e { F::A => 1 }; }\nfn main() i32 { return f(E::A); }\n",
        "does not name a variant of the matched type",
    );

    // 10. Guard cannot move Free scrutinee and also use it in arm body.
    check_err(
        &mut fails,
        "guard moving Free value cannot reuse in arm",
        M"(fn take(s: String) bool { return s.len() > 0; }
fn main() i32 {
    let s = String::from_str("hi");
    return switch 1 {
        1 if take(s) => s.len() as i32,
        _ => 0,
    };
})",
        "use of moved value",
    );

    assert(fails == 0, "match guard soundness");
}

// Group 2: Exhaustiveness, integer ranges, nested & slice patterns (valid + reject, 18 cases).
@test
fn rust_soundness_exhaustiveness() {
    // Valid exhaustive cases bundled in one compile (cases 11-18).
    assert_ok(
        "exhaustive switch valid cases",
        M"(enum Color { R, G, B }
struct Flag { pub on: bool, pub c: Color }

// 11. Full i8 range split at 0.
fn cover_i8(x: i8) i32 {
    return switch x {
        i8::MIN..=-1 => -1,
        0..=i8::MAX => 1,
    };
}

// 12. Full u8 range split across 3 subranges.
fn cover_u8(x: u8) i32 {
    return switch x {
        0..=99 => 1,
        100..=199 => 2,
        200..=255 => 3,
    };
}

// 13. Full i64 range split at 0.
fn cover_i64(x: i64) i32 {
    return switch x {
        i64::MIN..=-1 => -1,
        0..=i64::MAX => 1,
    };
}

// 14. Full bool tuple exhaustiveness.
fn cover_tuple(t: (bool, bool)) i32 {
    return switch t {
        (true, true) => 1,
        (true, false) => 2,
        (false, true) => 3,
        (false, false) => 4,
    };
}

// 15. Nested Option<Option<bool>> split across all 4 leaves.
fn cover_nested_opt(o: Option<Option<bool>>) i32 {
    return switch o {
        Some(Some(true)) => 1,
        Some(Some(false)) => 2,
        Some(None) => 3,
        None => 4,
    };
}

// 16. Struct with bool + enum fields split exhaustively.
fn cover_struct(f: Flag) i32 {
    return switch f {
        Flag { on: true, c: Color::R } => 1,
        Flag { on: true, c: Color::G } => 2,
        Flag { on: true, c: Color::B } => 3,
        Flag { on: false, c: _ } => 4,
    };
}

// 17. Slice pattern exhaustiveness: [], [x], [x, y, ..].
fn cover_slice(s: []i32) i32 {
    return switch s {
        [] => 0,
        [x] => x,
        [x, y, ..] => x + y,
    };
}

// 18. Fixed array pattern [a, b] covers [i32; 2].
fn cover_arr(a: [i32; 2]) i32 {
    return switch a {
        [x, y] => x + y,
    };
}

fn main() i32 {
    let a: [i32; 2] = [1, 2];
    return cover_i8(0) + cover_u8(150) + cover_i64(-1) + cover_tuple((true, false))
        + cover_nested_opt(None) + cover_struct(Flag { on: true, c: Color::R })
        + cover_slice(a) + cover_arr(a);
}
)",
    );

    let mut fails = 0;

    // 19. Off-by-one u8 range missing 127.
    check_err(
        &mut fails,
        "u8 range gap at 127 is non-exhaustive",
        "fn f(x: u8) i32 { return switch x { 0..127 => 1, 128..=255 => 2 }; }\nfn main() i32 { return f(0); }\n",
        "not exhaustive",
    );

    // 20. Off-by-one i8 range missing i8::MIN (-128).
    check_err(
        &mut fails,
        "i8 range missing -128 is non-exhaustive",
        "fn f(x: i8) i32 { return switch x { -127..=127 => 1 }; }\nfn main() i32 { return f(0); }\n",
        "not exhaustive",
    );

    // 21. Half-open u8 range 0..255 misses 255.
    check_err(
        &mut fails,
        "u8 half-open 0..255 misses 255",
        "fn f(x: u8) i32 { return switch x { 0..255 => 1 }; }\nfn main() i32 { return f(0); }\n",
        "not exhaustive",
    );

    // 22. Tuple missing (false, false).
    check_err(
        &mut fails,
        "bool tuple missing (false, false)",
        "fn f(t: (bool, bool)) i32 { return switch t { (true, true) => 1, (true, false) => 2, (false, true) => 3 }; }\nfn main() i32 { return f((true, true)); }\n",
        "not exhaustive",
    );

    // 23. Nested Option<Option<bool>> missing Some(None).
    check_err(
        &mut fails,
        "nested Option missing Some(None)",
        "fn f(o: Option<Option<bool>>) i32 { return switch o { Some(Some(true)) => 1, Some(Some(false)) => 2, None => 3 }; }\nfn main() i32 { return f(None); }\n",
        "not exhaustive",
    );

    // 24. Slice pattern missing empty slice [].
    check_err(
        &mut fails,
        "slice pattern missing empty []",
        "fn f(s: []i32) i32 { return switch s { [x] => x, [x, y, ..] => x + y }; }\nfn main() i32 { return 0; }\n",
        "not exhaustive",
    );

    // 25. Slice pattern missing 1-element slice [x].
    check_err(
        &mut fails,
        "slice pattern missing [x]",
        "fn f(s: []i32) i32 { return switch s { [] => 0, [x, y, ..] => x + y }; }\nfn main() i32 { return 0; }\n",
        "not exhaustive",
    );

    // 26. Fixed array pattern wrong length rejected.
    check_err(
        &mut fails,
        "array pattern length mismatch",
        "fn f(a: [i32; 2]) i32 { return switch a { [x, y, z] => x + y + z }; }\nfn main() i32 { return 0; }\n",
        "array pattern has 3 elements",
    );

    // 27. Duplicate enum discriminant rejected.
    check_err(
        &mut fails,
        "duplicate enum discriminant rejected",
        "enum Bad { A = 5, B = 5 }\nfn main() i32 { return 0; }\n",
        "discriminant",
    );

    // 28. Enum discriminant outside i32 range rejected.
    check_err(
        &mut fails,
        "enum discriminant outside i32 rejected",
        "enum Bad { A = 3000000000 }\nfn main() i32 { return 0; }\n",
        "i32",
    );

    assert(fails == 0, "exhaustiveness soundness");
}

// Group 3: Return-path, never (!), numeric/literal, pointer, and union-safety rules (20 cases).
@test
fn rust_soundness_type_and_control_rules() {
    // Valid never & loop return paths (cases 29-31).
    assert_ok(
        "never and guaranteed loop return paths",
        M"(// 29. panic() / never coerces to any branch type.
fn never_branch(c: bool) i32 {
    let x: i32 = if c { 7 } else { panic("bad") };
    return x;
}

// 30. Infinite loop without break proves return.
fn loop_proves_return(n: i32) i32 {
    let mut i = n;
    loop {
        if i <= 0 { return 1; }
        i -= 1;
    }
}

// 31. never inside switch arm joins with concrete sibling arm.
fn never_switch(o: Option<i32>) i32 {
    return switch o {
        Some(v) => v,
        None => panic("empty"),
    };
}

fn main() i32 { return never_branch(true) + loop_proves_return(2) + never_switch(Some(3)); }
)",
    );

    let mut fails = 0;

    // 32. Missing return path in non-void function.
    check_err(
        &mut fails,
        "missing return path",
        "fn f(c: bool) i32 { if c { return 1; } }\nfn main() i32 { return f(true); }\n",
        "without returning a value",
    );

    // 33. while true does not prove return (can be zero iterations statically).
    check_err(
        &mut fails,
        "while true does not prove return",
        "fn f() i32 { while true { return 1; } }\nfn main() i32 { return f(); }\n",
        "without returning a value",
    );

    // 34. loop with break does not prove return.
    check_err(
        &mut fails,
        "loop with break does not prove return",
        "fn f(c: bool) i32 { loop { if c { break; } return 1; } }\nfn main() i32 { return f(false); }\n",
        "without returning a value",
    );

    // 35. Int-float mixed arithmetic rejected.
    check_err(&mut fails, "int + float rejected", "fn main() i32 { let _ = 1 + 2.0; return 0; }\n", "mismatched types");

    // 36. Integer literal assigned to float rejected.
    check_err(
        &mut fails,
        "int literal assigned to f32 rejected",
        "fn main() i32 { let f: f32 = 1; return f as i32; }\n",
        "mismatched types",
    );

    // 37. Unary minus on unsigned type rejected.
    check_err(
        &mut fails,
        "unary minus on u32 rejected",
        "fn main() i32 { let x: u32 = -1; return x as i32; }\n",
        "cannot apply unary operator '-'",
    );

    // 38. Unary minus on suffixed unsigned 0u32 rejected.
    check_err(
        &mut fails,
        "unary minus on 0u32 rejected",
        "fn main() i32 { let x = -0u32; return x as i32; }\n",
        "cannot apply unary operator '-'",
    );

    // 39. Out-of-range i32 literal rejected.
    check_err(
        &mut fails,
        "0x80000000 out of range for i32",
        "fn main() i32 { let x: i32 = 0x80000000; return x; }\n",
        "out of range",
    );

    // 40. Out-of-range u8 literal rejected.
    check_err(
        &mut fails,
        "256 out of range for u8",
        "fn main() i32 { let x: u8 = 256; return x as i32; }\n",
        "out of range",
    );

    // 41. Out-of-range float literal for f32 (subnormal underflow to 0) rejected.
    check_err(
        &mut fails,
        "1e-50 out of range for f32",
        "fn main() i32 { let x: f32 = 1e-50; return x as i32; }\n",
        "out of range",
    );

    // 42. Single-step reference-to-different-pointer cast rejected.
    check_err(
        &mut fails,
        "ref cast changing pointee type rejected",
        "fn main() i32 { let x: i32 = 1; let p = (&x) as *const u8; return (p != null) as i32; }\n",
        "casts only to a pointer to 'i32'",
    );

    // 43. Auto-deref through raw pointer rejected.
    check_err(
        &mut fails,
        "raw pointer auto-deref rejected",
        "struct S { pub v: i32 }\nfn f(p: *const S) i32 { return p.v; }\nfn main() i32 { return 0; }\n",
        "raw pointer",
    );

    // 44. Reading bool field of union outside unsafe rejected.
    check_err(
        &mut fails,
        "union read of bool requires unsafe",
        M"(union U { pub b: u8, pub flag: bool }
fn main() i32 {
    let u = U { b: 2 };
    return u.flag as i32;
})",
        "unsafe",
    );

    // 45. Reading enum field of union outside unsafe rejected.
    check_err(
        &mut fails,
        "union read of enum requires unsafe",
        M"(enum E { A = 0, B = 1 }
union U { pub n: i32, pub e: E }
fn main() i32 {
    let u = U { n: 99 };
    return switch u.e { A => 0, B => 1 };
})",
        "unsafe",
    );

    // 46. Reading &i32 field of union outside unsafe rejected.
    check_err(
        &mut fails,
        "union read of ref requires unsafe",
        M"(union U<'a> { pub n: usize, pub r: &'a i32 }
fn main() i32 {
    let u = U { n: 0 };
    return *u.r;
})",
        "unsafe",
    );

    // 47. Duplicate field in struct literal rejected.
    check_err(
        &mut fails,
        "duplicate field in struct literal",
        "struct S { pub a: i32, pub b: i32 }\nfn main() i32 { let s = S { a: 1, a: 2, b: 3 }; return s.a; }\n",
        "initialized twice",
    );

    // 48. Pattern type u32 is 1.. rejects 0 literal.
    check_err(
        &mut fails,
        "pattern type u32 is 1.. rejects 0",
        "fn nz(x: u32 is 1..) u32 { return x; }\nfn main() i32 { return nz(0) as i32; }\n",
        "does not match",
    );

    assert(fails == 0, "type and control soundness");
}

// Group 4: Runtime switch-guard fallthrough, or-patterns, and safe enum cast traps (cases 49-51).
@test
fn rust_soundness_pattern_runtime() {
    let mut b = h::ExitBatch::new();

    // 49. Switch guard fallthrough, non-binding or-pattern with guard, and sparse enum cast.
    b.add(
        "guard fallthrough, or-pattern guard, and sparse enum cast",
        M"(enum Val { A(i32), B(i32), None }
fn classify(v: Val) i32 {
    return switch v {
        A(x) if x > 10 => x * 2,
        B(x) if x > 10 => x * 2,
        A(x) => x + 1,
        B(x) => x - 1,
        None => 0,
    };
}
fn bucket(n: i32) i32 {
    return switch n {
        1 | 2 | 3 if n != 2 => 10,
        2 => 20,
        _ => 30,
    };
}
enum Sparse { One = 1, Ten = 10, Hundred = 100 }
fn to_sparse(n: i32) Sparse { return n as Sparse; }
fn main() i32 {
    if classify(Val::A(20)) != 40 { return 1; }
    if classify(Val::B(15)) != 30 { return 2; }
    if classify(Val::A(5)) != 6 { return 3; }
    if classify(Val::B(5)) != 4 { return 4; }
    if classify(Val::None) != 0 { return 5; }
    if bucket(1) != 10 || bucket(2) != 20 || bucket(3) != 10 || bucket(9) != 30 { return 7; }
    let s1 = to_sparse(1);
    let s2 = to_sparse(10);
    let s3 = to_sparse(100);
    if (s1 as i32) + (s2 as i32) + (s3 as i32) != 111 { return 6; }
    return 0;
}
)",
        0,
    );

    // 50. Safe int-to-enum cast with out-of-range discriminant traps at runtime.
    b.add_trap(
        "safe int-to-enum cast traps on invalid consecutive discriminant",
        M"(enum Color { Red = 0, Green = 1, Blue = 2 }
@noinline
fn conv(n: i32) Color { return n as Color; }
fn main() i32 {
    let c = conv(3);
    return c as i32;
}
)",
        "assertion failed",
    );

    // 51. Safe int-to-enum cast with gap value in sparse enum traps at runtime.
    b.add_trap(
        "safe int-to-enum cast traps on gap in sparse discriminants",
        M"(enum Sparse { One = 1, Ten = 10, Hundred = 100 }
@noinline
fn conv(n: i32) Sparse { return n as Sparse; }
fn main() i32 {
    let s = conv(5);
    return s as i32;
}
)",
        "assertion failed",
    );

    b.run();
}
