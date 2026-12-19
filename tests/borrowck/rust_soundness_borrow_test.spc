// High-signal Rust borrow-checker, NLL, aliasing, move, and mutability soundness invariants.
// Valid cases in each group share one multi-function compile; each invalid case pins its
// rejecting stage and diagnostic substring.
import tests::harness as h;

const PAIR: str = "struct Pair { pub a: i32, pub b: i32 }\n";
const OWN_PAIR: str = "struct Own { pub id: i32 }\nextend Own as Free { fn free(self: &mut Own) {} }\nstruct OwnPair { pub x: Own, pub y: Own }\nfn sink(o: Own) i32 { return o.id; }\nfn mk(n: i32) Own { return Own { id: n }; }\n";

fn assert_ok(label: str, src: str) {
    let c = h::compile(src, h::STAGE_TYPECHECK);
    if !c.ok() {
        eprintln("{}: stage {}: {}", label, c.stage, str::from_cbuf(c.first));
    }
    assert(c.ok(), label);
}

fn assert_borrow_err(label: str, src: str, needle: str) {
    let c = h::compile(src, h::STAGE_TYPECHECK);
    let first = str::from_cbuf(c.first);
    if c.ok() || c.stage != h::STAGE_BORROWCK || !c.msg_has(needle) {
        eprintln("{}: stage {} (want borrowck): {} (want '{}')", label, c.stage, first, needle);
    }
    assert(!c.ok() && c.stage == h::STAGE_BORROWCK && c.msg_has(needle), label);
}

fn assert_tc_err(label: str, src: str, needle: str) {
    let c = h::compile(src, h::STAGE_TYPECHECK);
    let first = str::from_cbuf(c.first);
    if c.ok() || c.stage != h::STAGE_TYPECHECK || !c.msg_has(needle) {
        eprintln("{}: stage {} (want typecheck): {} (want '{}')", label, c.stage, first, needle);
    }
    assert(!c.ok() && c.stage == h::STAGE_TYPECHECK && c.msg_has(needle), label);
}

fn assert_any_err(label: str, src: str, needle: str) {
    let c = h::compile(src, h::STAGE_TYPECHECK);
    let first = str::from_cbuf(c.first);
    if c.ok() || !c.msg_has(needle) {
        eprintln("{}: stage {}: {} (want '{}')", label, c.stage, first, needle);
    }
    assert(!c.ok() && c.msg_has(needle), label);
}

// Group 1: NLL and flow-sensitive borrow lifetimes (valid cases bundled in one compile).
@test
fn rust_soundness_nll_valid() {
    assert_ok(
        "NLL valid cases",
        M"(struct Pair { pub a: i32, pub b: i32 }

// 1. Shared borrow ends at last use before mutation.
fn nll_shared_last_use() i32 {
    let mut x = 1;
    let r = &x;
    let v = *r;
    x = 2;
    return v + x;
}

// 2. Mutable borrow ends at last use before shared borrow.
fn nll_mut_last_use() i32 {
    let mut x = 1;
    let r = &mut x;
    *r = 5;
    let s = &x;
    return *s;
}

// 3. Disjoint branches: borrow in then-branch does not block mutation in else-branch.
fn nll_disjoint_branches(c: bool) i32 {
    let mut x = 1;
    if c {
        let r = &x;
        return *r;
    } else {
        x = 9;
        return x;
    }
}

// 4. Polonius problem case #2: borrow used in one branch, mutated in the other.
fn nll_polonius_case2(c: bool) i32 {
    let mut x = 1;
    let r = &mut x;
    if c {
        *r = 7;
        return *r;
    } else {
        x = 9;
        return x;
    }
}

// 5. Reborrow inside a loop ends before next iteration.
fn nll_loop_scoped_reborrow() i32 {
    let mut x = 0;
    for _ in 0..5 {
        let r = &mut x;
        *r += 1;
    }
    return x;
}

// 6. Reassigning a shared reference releases the old borrow.
fn nll_reassign_shared_ref() i32 {
    let mut x = 1;
    let y = 2;
    let mut r = &x;
    let a = *r;
    r = &y;
    x = 10;
    return a + x + *r;
}

// 7. Reassigning a mutable reference releases the old borrow.
fn nll_reassign_mut_ref() i32 {
    let mut x = 1;
    let mut y = 2;
    let mut r = &mut x;
    *r = 3;
    r = &mut y;
    x = 10;
    *r = 20;
    return x + y;
}

// 8. Dead borrow immediately discarded does not block mutation.
fn nll_dead_borrow() i32 {
    let mut x = 1;
    let _ = &mut x;
    let _r = &x;
    x = 5;
    return x;
}

// 9. Inner-scope shadowing does not mutate the borrowed original binding.
fn nll_shadow_keeps_original() i32 {
    let x = 1;
    let r = &x;
    let y = {
        let x = 2;
        x
    };
    return *r + y;
}

// 9b. Unconditional overwrite of ref inside loop makes old borrow dead across backedge.
fn nll_loop_dead_ref_overwrite() i32 {
    let mut x = 1;
    let y = 2;
    let mut r = &y;
    for _ in 0..3 {
        x += 1;
        r = &x;
    }
    return *r;
}

// 10. Borrow used only before break does not block mutation after loop.
fn nll_borrow_before_break() i32 {
    let mut x = 1;
    let mut out = 0;
    for _ in 0..3 {
        let r = &x;
        out = *r;
        break;
    }
    x = 7;
    return out + x;
}

// 11. Conditional borrow that returns early in one branch; fallthrough mutates.
fn nll_early_return_borrow(c: bool) i32 {
    let mut x = 1;
    let r = &x;
    if c {
        return *r;
    }
    x = 42;
    return x;
}

fn main() i32 {
    return nll_shared_last_use() + nll_mut_last_use() + nll_disjoint_branches(true)
        + nll_polonius_case2(false) + nll_loop_scoped_reborrow() + nll_reassign_shared_ref()
        + nll_reassign_mut_ref() + nll_dead_borrow() + nll_shadow_keeps_original()
        + nll_loop_dead_ref_overwrite() + nll_borrow_before_break() + nll_early_return_borrow(false);
}
)",
    );
}

// Group 2: NLL and loop backedge rejection cases (Rust #47680, #50202, #51191, #54302).
@test
fn rust_soundness_nll_reject() {
    // 12. Borrow created in branch escapes to join point and blocks mutation.
    assert_borrow_err(
        "borrow escapes branch to join",
        M"(fn main() i32 {
    let mut x = 1;
    let y = 2;
    let r = if true { &x } else { &y };
    x = 5;
    return *r;
})",
        "cannot assign to this value while it is borrowed",
    );

    // 13. Conditional reassignment still possibly borrows x.
    assert_borrow_err(
        "conditional ref reassignment keeps old borrow",
        M"(fn f(c: bool) i32 {
    let mut x = 1;
    let y = 2;
    let mut r = &x;
    if c { r = &y; }
    x = 5;
    return *r;
}
fn main() i32 { return f(true); })",
        "cannot assign to this value while it is borrowed",
    );

    // 14. Loop backedge: borrow created before loop, mutated inside loop, used in loop.
    assert_borrow_err(
        "loop backedge invalidates outer borrow",
        M"(fn main() i32 {
    let mut x = 1;
    let r = &x;
    let mut s = 0;
    for _ in 0..3 {
        s += *r;
        x += 1;
    }
    return s;
})",
        "cannot assign to this value while it is borrowed",
    );

    // 15. Loop backedge: outer ref conditionally borrows x, then x is mutated on next iteration while r is live.
    assert_borrow_err(
        "loop escaping borrow conflicts on next iteration",
        M"(fn main() i32 {
    let mut x = 1;
    let y = 2;
    let mut r = &y;
    for i in 0..3 {
        x += 1;
        if i == 0 { r = &x; }
    }
    return *r;
})",
        "cannot assign to this value while it is borrowed",
    );

    // 16. Loop backedge: outer Option conditionally holds &mut x from iter 0 while iter 1 borrows &mut x again.
    assert_borrow_err(
        "loop stores &mut into outer Option then re-borrows next iteration",
        M"(fn main() i32 {
    let mut x = 1;
    let mut slot: Option<&mut i32> = None;
    for i in 0..2 {
        let r = &mut x;
        *r += 1;
        if i == 0 { slot = Some(r); }
    }
    return switch slot { Some(p) => *p, None => 0 };
})",
        "while it is",
    );

    // 17. Mutating through loop condition while borrowed in outer scope.
    assert_borrow_err(
        "while condition mutation conflicts with live borrow",
        M"(fn main() i32 {
    let mut x = 0;
    let r = &x;
    while x < 3 {
        x += 1;
    }
    return *r;
})",
        "cannot assign to this value while it is borrowed",
    );

    // 18. Borrow survives across continue to next iteration.
    assert_borrow_err(
        "borrow live across continue conflicts with mutation",
        M"(fn main() i32 {
    let mut x = 1;
    let r = &x;
    let mut sum = 0;
    for i in 0..4 {
        if i == 1 {
            x = 9;
            continue;
        }
        sum += *r;
    }
    return sum;
})",
        "cannot assign to this value while it is borrowed",
    );
}

// Group 3: Aliasing, reborrows, slices, containers, and method calls (valid cases bundled).
@test
fn rust_soundness_aliasing_valid() {
    assert_ok(
        "aliasing and reborrow valid cases",
        M"(struct Pair { pub a: i32, pub b: i32 }
struct Inner { pub v: i32 }
extend Inner {
    fn bump(self: &mut Self, dst: &mut i32) {
        self.v += 1;
        *dst += self.v;
    }
}
struct Outer { pub inn: Inner, pub acc: i32 }
extend Outer {
    fn step(self: &mut Self) {
        self.inn.bump(&mut self.acc);
    }
}

fn swap(a: &mut i32, b: &mut i32) {
    let t = *a;
    *a = *b;
    *b = t;
}

// 19. Disjoint field mutable borrows in one call.
fn disjoint_field_swap() i32 {
    let mut p = Pair { a: 1, b: 2 };
    swap(&mut p.a, &mut p.b);
    return p.a * 10 + p.b;
}

// 20. Reborrow ends before parent &mut is used again.
fn reborrow_scoped() i32 {
    let mut x = 1;
    let r1 = &mut x;
    {
        let r2 = &mut *r1;
        *r2 = 5;
    }
    *r1 += 1;
    return *r1;
}

// 21. Multiple shared reborrows from one &mut are valid while parent &mut is untouched.
fn multi_shared_reborrow() i32 {
    let mut x = 3;
    let r = &mut x;
    let a = &*r;
    let b = &*r;
    let s = *a + *b;
    *r = s;
    return *r;
}

// 22. Method call on field passing disjoint field of same struct.
fn disjoint_method_field() i32 {
    let mut o = Outer { inn: Inner { v: 1 }, acc: 10 };
    o.step();
    return o.acc;
}

// 23. Box deref disjoint field borrows through explicit reborrow.
fn box_disjoint_fields() i32 {
    let mut b = Box::<Pair>::new(Pair { a: 3, b: 4 });
    let p = &mut *b;
    swap(&mut p.a, &mut p.b);
    return p.a - p.b;
}

// 24. Reference converted to raw pointers in one call ends borrow immediately.
fn raw_ptr_from_array_elements() i32 {
    let mut a: [i32; 2] = [1, 2];
    let p0: *mut i32 = &mut a[0];
    let p1: *mut i32 = &mut a[1];
    return unsafe (*p0 + *p1);
}

// 25. Nested non-aliasing method calls (two-phase style: inner call ends before outer mut).
fn two_phase_len_into_push() i32 {
    let mut v = Vector::<i32>::new();
    v.push(v.len() as i32);
    return v.len() as i32;
}

fn main() i32 {
    return disjoint_field_swap() + reborrow_scoped() + multi_shared_reborrow()
        + disjoint_method_field() + box_disjoint_fields() + raw_ptr_from_array_elements()
        + two_phase_len_into_push();
}
)",
    );
}

// Group 4: Aliasing, reborrows, slices, and container invalidation rejections.
@test
fn rust_soundness_aliasing_reject() {
    // 26. Passing &mut x twice to one call.
    assert_borrow_err(
        "two &mut to same local in call",
        M"(fn f(a: &mut i32, b: &mut i32) { *a = *b; }
fn main() i32 { let mut x = 1; f(&mut x, &mut x); return x; })",
        "cannot borrow this value as mutable while it is already borrowed as mutable",
    );

    // 27. Passing &x and &mut x to one call.
    assert_borrow_err(
        "shared then mut of same local in call",
        M"(fn f(a: &i32, b: &mut i32) { *b = *a; }
fn main() i32 { let mut x = 1; f(&x, &mut x); return x; })",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );

    // 28. Passing &mut x and &x to one call.
    assert_borrow_err(
        "mut then shared of same local in call",
        M"(fn f(a: &mut i32, b: &i32) { *a = *b; }
fn main() i32 { let mut x = 1; f(&mut x, &x); return x; })",
        "cannot borrow this value as",
    );

    // 29. Passing same &mut variable twice to one call.
    assert_borrow_err(
        "same &mut var twice in call",
        M"(fn f(a: &mut i32, b: &mut i32) { *a += *b; }
fn g(r: &mut i32) { f(r, r); }
fn main() i32 { let mut x = 1; g(&mut x); return x; })",
        "cannot borrow this value as mutable while it is already borrowed as mutable",
    );

    // 30. Passing same &mut variable as &mut and & in one call.
    assert_borrow_err(
        "same &mut var as mut and shared in call",
        M"(fn f(a: &mut i32, b: &i32) { *a += *b; }
fn g(r: &mut i32) { f(r, r); }
fn main() i32 { let mut x = 1; g(&mut x); return x; })",
        "cannot borrow this value as immutable while it is already borrowed as mutable",
    );

    // 31. Reborrow chain aliasing: using parent &mut while child &mut *r is live.
    assert_borrow_err(
        "parent &mut used while child reborrow live",
        M"(fn main() i32 {
    let mut x = 1;
    let r1 = &mut x;
    let r2 = &mut *r1;
    *r1 = 2;
    *r2 = 3;
    return x;
})",
        "cannot assign to this value while it is borrowed",
    );

    // 32. Shared reborrow from &mut blocks writing through parent &mut.
    assert_borrow_err(
        "shared reborrow from &mut blocks parent write",
        M"(fn main() i32 {
    let mut x = 1;
    let r1 = &mut x;
    let r2 = &*r1;
    *r1 = 2;
    return *r2;
})",
        "cannot assign to this value while it is borrowed",
    );

    // 33. Passing same []mut T slice twice to one call.
    assert_borrow_err(
        "same []mut slice passed twice",
        M"(fn f(a: []mut i32, b: []mut i32) { a[0] = b[0]; }
fn g(s: []mut i32) { f(s, s); }
fn main() i32 { let mut a: [i32; 2] = [1, 2]; g(a); return a[0]; })",
        "cannot borrow this value as mutable while it is already borrowed as mutable",
    );

    // 34. Passing same []mut T slice as []mut T and []T.
    assert_borrow_err(
        "same []mut slice as mut and shared",
        M"(fn f(a: []mut i32, b: []i32) { a[0] = b[0]; }
fn g(s: []mut i32) { f(s, s); }
fn main() i32 { let mut a: [i32; 2] = [1, 2]; g(a); return a[0]; })",
        "cannot borrow this value as",
    );

    // 35. Sub-slice reborrow keeps parent []mut slice borrowed.
    assert_borrow_err(
        "sub-slice reborrow blocks parent slice write",
        M"(fn g(s: []mut i32) i32 {
    let sub = s[0..2];
    s[0] = 9;
    return sub[0];
}
fn main() i32 { let mut a: [i32; 3] = [1, 2, 3]; return g(a); })",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );

    // 36. Borrowing String as both &mut self and str arg in push_str.
    assert_borrow_err(
        "self-aliasing s.push_str(s.as_str())",
        M"(fn main() i32 {
    let mut s = String::from_str("hi");
    s.push_str(s.as_str());
    return s.len() as i32;
})",
        "cannot borrow this value as",
    );

    // 37. Container invalidation: push while &elem is live (Rust iterator invalidation).
    assert_borrow_err(
        "vector push while element reference live",
        M"(fn main() i32 {
    let mut v = Vector::<i32>::new();
    v.push(1);
    let r = v.at(0);
    v.push(2);
    return *r;
})",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );

    // 38. Container invalidation: len() while index_mut() ref is live.
    assert_borrow_err(
        "vector len while index_mut reference live",
        M"(fn main() i32 {
    let mut v = Vector::<i32>::new();
    v.push(1);
    let r = v.index_mut(0);
    let n = v.len();
    *r = n as i32;
    return *r;
})",
        "cannot use this value while it is mutably borrowed",
    );

    // 39. Reborrow stored into struct field keeps source &mut locked.
    assert_borrow_err(
        "reborrow stored in struct keeps &mut locked",
        M"(struct W<'a> { pub r: &'a mut i32 }
fn h(a: &mut i32, b: &mut i32) { *a = *b; }
fn f(r: &mut i32) {
    let w = W { r: r };
    h(r, w.r);
}
fn main() i32 { let mut x = 1; f(&mut x); return x; })",
        "cannot use this value while it is mutably borrowed",
    );

    // 40. Reborrow stored into tuple keeps source &mut locked.
    assert_borrow_err(
        "reborrow stored in tuple keeps &mut locked",
        M"(fn h(a: &mut i32, b: &mut i32) { *a = *b; }
fn f(r: &mut i32) {
    let t = (r, 1);
    h(r, t.0);
}
fn main() i32 { let mut x = 1; f(&mut x); return x; })",
        "cannot use this value while it is mutably borrowed",
    );

    // 41. Reborrow stored into Option keeps source &mut locked.
    assert_borrow_err(
        "reborrow stored in Option keeps &mut locked",
        M"(fn f(r: &mut i32) i32 {
    let o: Option<&mut i32> = Some(r);
    *r = 2;
    return switch o { Some(p) => *p, None => 0 };
}
fn main() i32 { let mut x = 1; return f(&mut x); })",
        "cannot assign to this value while it is borrowed",
    );

    // 42. Self-aliasing method call (*r).m(r).
    assert_borrow_err(
        "self-aliasing (*r).m(r)",
        M"(struct S { pub v: i32 }
extend S { fn m(self: &mut Self, o: &S) { self.v += o.v; } }
fn f(r: &mut S) { (*r).m(r); }
fn main() i32 { let mut s = S { v: 1 }; f(&mut s); return s.v; })",
        "cannot borrow this value as",
    );

    // 43. Box whole + field overlapping borrows.
    assert_borrow_err(
        "Box whole &mut overlaps &b.a",
        M"(struct Pair { pub a: i32, pub b: i32 }
fn main() i32 {
    let mut b = Box::<Pair>::new(Pair { a: 1, b: 2 });
    let r1 = &mut *b;
    let r2 = &b.a;
    r1.a = 9;
    return *r2;
})",
        "cannot borrow this value as immutable while it is already borrowed as mutable",
    );

    // 44. Overlapping nested field borrow: &mut p and &p.a.
    assert_borrow_err(
        "whole struct &mut overlaps field &",
        format(
            "{}fn main() i32 {{\n    let mut p = Pair {{ a: 1, b: 2 }};\n    let r1 = &mut p;\n    let r2 = &p.a;\n    r1.b = 3;\n    return *r2;\n}}\n",
            PAIR,
        ).as_str(),
        "cannot borrow this value as immutable while it is already borrowed as mutable",
    );
}

// Group 5: Move, partial move, reinitialization, and deref move (valid cases bundled).
@test
fn rust_soundness_moves_valid() {
    assert_ok(
        "move and reinit valid cases",
        M"(struct Own { pub id: i32 }
extend Own as Free { fn free(self: &mut Own) {} }
struct OwnPair { pub x: Own, pub y: Own }
fn sink(o: Own) i32 { return o.id; }
fn mk(n: i32) Own { return Own { id: n }; }

// 45. Move in both branches + reinit in both branches allows post-if use.
fn move_and_reinit_both(c: bool) i32 {
    let mut o = mk(1);
    let mut acc = 0;
    if c {
        acc = sink(o);
        o = mk(2);
    } else {
        acc = sink(o);
        o = mk(3);
    }
    return acc + o.id;
}

// 46. Move in one branch + reinit in same branch allows post-if use.
fn move_and_reinit_one(c: bool) i32 {
    let mut o = mk(1);
    if c {
        let _ = sink(o);
        o = mk(4);
    }
    return o.id;
}

// 47. Move inside loop with reinit before next iteration.
fn loop_move_and_reinit() i32 {
    let mut o = mk(0);
    let mut s = 0;
    for i in 0..3 {
        s += sink(o);
        o = mk(i + 1);
    }
    return s + o.id;
}

// 48. Move inside loop immediately followed by break.
fn loop_move_then_break() i32 {
    let o = mk(7);
    let mut r = 0;
    for _ in 0..3 {
        r = sink(o);
        break;
    }
    return r;
}

// 49. Tuple destructuring moves both owning parts cleanly.
fn tuple_destructure_moves_both() i32 {
    let t = (mk(1), mk(2));
    let (a, b) = t;
    return sink(a) + sink(b);
}

// 50. Switch destructuring of derived-Free struct moves both fields cleanly.
fn switch_destructure_derived_free() i32 {
    let p = OwnPair { x: mk(1), y: mk(2) };
    return switch p {
        OwnPair { x, y } => sink(x) + sink(y),
    };
}

// 51. Replacing a field of a Free struct frees old and installs new cleanly.
fn replace_field_of_free_struct() i32 {
    let mut p = OwnPair { x: mk(1), y: mk(2) };
    let ry = &p.y;
    p.x = mk(5);
    return p.x.id + ry.id;
}

fn main() i32 {
    return move_and_reinit_both(true) + move_and_reinit_one(true)
        + loop_move_and_reinit() + loop_move_then_break()
        + tuple_destructure_moves_both() + switch_destructure_derived_free()
        + replace_field_of_free_struct();
}
)",
    );
}

// Group 6: Move, partial move, and move-out-of-ref rejections.
@test
fn rust_soundness_moves_reject() {
    // 51b. Moving *s out of &String directly into a call argument (no owned local in caller).
    assert_borrow_err(
        "move *s out of &String directly into call arg",
        M"(fn sink(s: String) i32 { return s.len() as i32; }
fn bad(s: &String) i32 { return sink(*s); }
fn main() i32 { let s = String::from_str("hi"); return bad(&s); })",
        "cannot move a Free value out of a dereference",
    );

    // 51c. Moving *s out of &mut String directly into a call argument.
    assert_borrow_err(
        "move *s out of &mut String directly into call arg",
        M"(fn sink(s: String) i32 { return s.len() as i32; }
fn bad(s: &mut String) i32 { return sink(*s); }
fn main() i32 { let mut s = String::from_str("hi"); return bad(&mut s); })",
        "cannot move a Free value out of a dereference",
    );

    // 52. Use after move of Free struct.
    assert_borrow_err(
        "use after move",
        format("{}fn main() i32 {{ let o = mk(1); let _ = sink(o); return o.id; }}\n", OWN_PAIR).as_str(),
        "use of moved value",
    );

    // 53. Double move in one call.
    assert_borrow_err(
        "double move in call",
        format(
            "{}fn take2(a: Own, b: Own) i32 {{ return a.id + b.id; }}\nfn main() i32 {{ let o = mk(1); return take2(o, o); }}\n",
            OWN_PAIR,
        ).as_str(),
        "use of moved value",
    );

    // 54. Conditional move without reinit.
    assert_borrow_err(
        "conditional move used after if",
        format(
            "{}fn f(c: bool) i32 {{ let o = mk(1); if c {{ let _ = sink(o); }} return o.id; }}\nfn main() i32 {{ return f(true); }}\n",
            OWN_PAIR,
        ).as_str(),
        "use of moved value",
    );

    // 55. Move inside loop without reinit fails on backedge.
    assert_borrow_err(
        "move inside loop without reinit",
        format(
            "{}fn main() i32 {{ let o = mk(1); let mut s = 0; for _ in 0..2 {{ s += sink(o); }} return s; }}\n",
            OWN_PAIR,
        ).as_str(),
        "use of moved value",
    );

    // 56. Moving a field out of a Free struct is rejected (use whole move or replace).
    assert_borrow_err(
        "field move out of Free struct rejected",
        format(
            "{}fn take_pair(p: OwnPair) i32 {{ return p.x.id + p.y.id; }}\nfn main() i32 {{ let p = OwnPair {{ x: mk(1), y: mk(2) }}; let _ = sink(p.x); return take_pair(p); }}\n",
            OWN_PAIR,
        ).as_str(),
        "cannot move a field out of a value implementing Free",
    );

    // 57. Moving a field out of a Free struct while whole struct is borrowed.
    assert_borrow_err(
        "partial move while whole struct borrowed",
        format(
            "{}fn main() i32 {{ let p = OwnPair {{ x: mk(1), y: mk(2) }}; let r = &p; let a = sink(p.x); return a + r.y.id; }}\n",
            OWN_PAIR,
        ).as_str(),
        "cannot move",
    );

    // 58. Move while immutably borrowed.
    assert_borrow_err(
        "move while immutably borrowed",
        format("{}fn main() i32 {{ let o = mk(1); let r = &o; let a = sink(o); return a + r.id; }}\n", OWN_PAIR).as_str(),
        "cannot move this value while it is borrowed",
    );

    // 59. Move while mutably borrowed.
    assert_borrow_err(
        "move while mutably borrowed",
        format(
            "{}fn main() i32 {{ let mut o = mk(1); let r = &mut o; let a = sink(o); r.id = 2; return a; }}\n",
            OWN_PAIR,
        ).as_str(),
        "cannot move this value while it is borrowed",
    );

    // 60. Move Free value out of &mut deref (would double-free).
    assert_borrow_err(
        "move Free out of &mut deref",
        format(
            "{}fn steal(r: &mut Own) Own {{ return *r; }}\nfn main() i32 {{ let mut o = mk(1); return steal(&mut o).id; }}\n",
            OWN_PAIR,
        ).as_str(),
        "cannot move a Free value out of a dereference",
    );

    // 61. Move Free value out of & deref.
    assert_borrow_err(
        "move Free out of & deref",
        format(
            "{}fn steal(r: &Own) Own {{ return *r; }}\nfn main() i32 {{ let o = mk(1); return steal(&o).id; }}\n",
            OWN_PAIR,
        ).as_str(),
        "cannot move a Free value out of a dereference",
    );

    // 62. Move Free value out of slice/array element index.
    assert_any_err(
        "move Free out of slice index",
        format("{}fn steal(s: []Own) Own {{ return s[0]; }}\nfn main() i32 {{ return 0; }}\n", OWN_PAIR).as_str(),
        "cannot move",
    );

    // 63. Call by-value self method through &mut Own reference.
    assert_any_err(
        "by-value self method on &mut Free",
        format(
            "{}extend Own {{ fn consume(self: Own) i32 {{ return self.id; }} }}\nfn f(r: &mut Own) i32 {{ return r.consume(); }}\nfn main() i32 {{ let mut o = mk(1); return f(&mut o); }}\n",
            OWN_PAIR,
        ).as_str(),
        "cannot move a Free value out of a reference",
    );
}

// Group 7: Initialization, mutability, and closure capture soundness (valid + reject).
@test
fn rust_soundness_init_mut_closures() {
    // Valid split init, conditional init in both branches, and non-conflicting closure capture.
    h::expect_ok(
        "init and closure valid cases",
        M"(// 64. Split init of immutable binding.
fn split_init() i32 {
    let x: i32;
    x = 7;
    return x;
}

// 65. Conditional init in both branches.
fn cond_init_both(c: bool) i32 {
    let x: i32;
    if c { x = 1; } else { x = 2; }
    return x;
}

// 66. Closure capture ends after last call, allowing outer mutation.
fn closure_borrow_ends() i32 {
    let mut x = 1;
    let f = || x + 1;
    let a = f();
    x = 10;
    return a + x;
}

fn main() i32 {
    return split_init() + cond_init_both(true) + closure_borrow_ends();
}
)",
    );

    // 67. Use of uninitialized local.
    assert_borrow_err(
        "use of uninitialized local",
        "fn main() i32 { let x: i32; return x; }\n",
        "possibly uninitialized",
    );

    // 68. &x of uninitialized local.
    assert_borrow_err(
        "shared borrow of uninitialized local",
        "fn main() i32 { let x: i32; let r = &x; return *r; }\n",
        "possibly uninitialized",
    );

    // 69. &mut x of uninitialized local (no out-parameters).
    assert_borrow_err(
        "mut borrow of uninitialized local",
        "fn main() i32 { let mut x: i32; let r = &mut x; *r = 1; return x; }\n",
        "possibly uninitialized",
    );

    // 70. Conditional init in only one branch.
    assert_borrow_err(
        "conditional init only one branch",
        "fn f(c: bool) i32 { let x: i32; if c { x = 1; } return x; }\nfn main() i32 { return f(true); }\n",
        "possibly uninitialized",
    );

    // 71. Assign twice to immutable binding.
    assert_any_err(
        "assign twice to immutable binding",
        "fn main() i32 { let x: i32; x = 1; x = 2; return x; }\n",
        "immutable",
    );

    // 72. Assign to immutable binding inside loop.
    assert_any_err(
        "assign immutable inside loop",
        "fn main() i32 { let x: i32; for i in 0..2 { x = i; } return x; }\n",
        "immutable",
    );

    // 73. &mut of immutable binding.
    assert_tc_err(
        "mut borrow of immutable binding",
        "fn main() i32 { let x = 1; let r = &mut x; return *r; }\n",
        "immutable",
    );

    // 74. Mutating through immutable Box<T>.
    assert_any_err(
        "mutate through immutable Box",
        "fn main() i32 { let b = Box::<i32>::new(1); *b = 2; return *b; }\n",
        "cannot assign to this expression",
    );

    // 75. Writing through shared reference &i32.
    assert_any_err(
        "assign through shared reference",
        "fn f(r: &i32) { *r = 5; }\nfn main() i32 { let x = 1; f(&x); return x; }\n",
        "cannot assign to this expression",
    );

    // 76. Closure mutably captures x while outer reads x.
    assert_borrow_err(
        "closure mut capture conflicts with outer read",
        M"(fn main() i32 {
    let mut x = 1;
    let f = || { x += 1; return x; };
    let y = x;
    return y + f();
})",
        "cannot use this value while it is mutably borrowed",
    );

    // 77. Closure borrowing String via ref conflicts with outer mutation.
    assert_borrow_err(
        "closure borrow of String conflicts with outer write",
        M"(fn main() i32 {
    let mut s = String::from_str("hi");
    let rs = &s;
    let f = || rs.len() as i32;
    s.push_str("!");
    return f();
})",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );

    // 77b. Standalone closure moves Free value so outer use is rejected.
    assert_borrow_err(
        "closure moves Free value blocking outer mutation",
        M"(fn main() i32 {
    let mut s = String::from_str("hi");
    let f = || s.len() as i32;
    s.push_str("!");
    return f();
})",
        "use of moved value",
    );

    // 78. Closure captures already moved value.
    assert_borrow_err(
        "closure captures moved value",
        format("{}fn main() i32 {{ let o = mk(1); let _ = sink(o); let f = || o.id; return f(); }}\n", OWN_PAIR).as_str(),
        "moved value",
    );

    // 79. Moving captured value out of a closure body.
    assert_borrow_err(
        "moving captured value out of closure",
        format("{}fn main() i32 {{ let o = mk(1); let f = || sink(o); return f() + f(); }}\n", OWN_PAIR).as_str(),
        "cannot move a captured value out of a closure",
    );
}
