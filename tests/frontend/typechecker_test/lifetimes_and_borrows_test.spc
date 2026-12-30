// Lifetime regions, elision, outlives bounds, borrows, two-phase borrows,
// closure captures, aliasing, interior mutability, and move tests.
import tests::frontend::typechecker_test::helpers as *;
import tests::harness as h;
import tests::cli_harness as cli;

// Region-aware return (lifetimes Release B). `addr_escape` only sees a reference taken DIRECTLY of a
// local (`return &x`); these escape indirectly: through a local's owned heap cell, or buried in an
// aggregate, and were ASan-confirmed dangling reads before this check existed.
@test
fn return_region_escapes() {
    // bug9: the reference points into the local Box's heap cell, freed when the Box drops at return.
    h::expect_err_msg(
        "returning a borrow into a local Box's cell is rejected",
        "fn f<'a>() &'a i32 {\n    let b = Box::<i32>::new(9);\n    return b.get();\n}\n",
        "returning a reference borrowed from a local",
    );
    // bug1: the borrow is buried in a returned struct (unannotated form).
    h::expect_err_msg(
        "returning a struct holding &local is rejected",
        "struct R<'a> { pub p: &'a i32 }\nfn f<'a>() R<'a> {\n    let x = 1;\n    return R { p: &x };\n}\n",
        "returning a value borrowing from a local",
    );
    // ...and the same with an explicit lifetime param.
    h::expect_err_msg(
        "returning a lifetime-annotated struct holding &local is rejected",
        "struct R<'a> { pub p: &'a i32 }\nfn f<'a>() R<'a> {\n    let x = 1;\n    return R::<'a> { p: &x };\n}\n",
        "returning a value borrowing from a local",
    );
    // Borrows of PARAMETERS still return fine: the caller owns the referent.
    h::expect_ok(
        "returning a borrow of a parameter stays legal",
        "fn pass(x: &i32) &i32 {\n    return x;\n}\nstruct W { pub v: i32 }\nfn field(w: &W) &i32 {\n    return &w.v;\n}\nfn main() i32 {\n    let a = 7;\n    let w = W { v: 1 };\n    return *pass(&a) + *field(&w) - 8;\n}\n",
    );
    h::expect_err_msg(
        "returning a binding under Option<&T> to a local is rejected",
        "enum J { S(String), Num(f64) }\nfn bad(p: &J) str {\n    let _ = p;\n    let j = J::S(String::from_str(\"x\"));\n    let o = Option::<&J>::Some(&j);\n    if let Some(S(s)) = o {\n        return s.as_str();\n    }\n    return \"\";\n}\nfn main() i32 { let q = J::Num(1.0); return bad(&q).len() as i32; }\n",
        "returning a value borrowing from a local",
    );
    // An OWNED value computed from a local borrow is fine: nothing borrowed leaves.
    h::expect_ok(
        "returning an owned value read through a local borrow stays legal",
        "fn f() i32 {\n    let b = Box::<i32>::new(9);\n    return *b.get();\n}\n",
    );
    // Returning 'b storage as 'a needs a declared `'b: 'a` relation in the signature.
    h::expect_err_msg(
        "returning an undeclared placeholder flow is rejected",
        "fn f<'a, 'b>(x: &'a i32, y: &'b i32) &'a i32 {\n    let _ = x;\n    return y;\n}\nfn main() i32 {\n    let a = 1;\n    let b = 2;\n    return *f(&a, &b);\n}\n",
        "not declared to outlive the return type's lifetime",
    );
    h::expect_ok(
        "a declared outlives bound legalizes the same flow",
        "fn f<'a, 'b: 'a>(x: &'a i32, y: &'b i32) &'a i32 {\n    let _ = x;\n    return y;\n}\nfn main() i32 {\n    let a = 1;\n    let b = 2;\n    return *f(&a, &b);\n}\n",
    );
}

// Borrows laundered through an aggregate (lifetimes Release B). Storing a borrow into a struct used
// to DROP it from the live-borrow set (the let-store released every non-reference binding), so the
// referent could then be moved, freed, or reallocated with the stored reference left dangling. A
// binding whose type carries a borrow now RETAINS it, and the existing move/conflict scans catch it.
@test
fn laundered_borrow_retained() {
    // bug8: &b stored in a struct field, then b moved into a fn that frees it.
    h::expect_err_msg(
        "moving a value borrowed through a struct field is rejected",
        "struct K<'a> { pub r: &'a Box<i32> }\nfn eat(b: Box<i32>) i32 {\n    return *b.get();\n}\nfn main() i32 {\n    let b = Box::<i32>::new(5);\n    let k = K { r: &b };\n    let t = eat(b);\n    return t + *k.r.get();\n}\n",
        "cannot move this value while it is borrowed",
    );
    // bug2: a Vector element borrow stored in a struct, then a push that reallocates.
    h::expect_err_msg(
        "mutating a container borrowed through a struct field is rejected",
        "struct H<'a> { pub p: &'a i32 }\nfn main() i32 {\n    let mut v = Vector::<i32>::new();\n    v.push(5);\n    let h = H { p: v.at(0) };\n    v.push(6);\n    return *h.p;\n}\n",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
    // A struct holding no borrow keeps the old (unrestricted) behaviour.
    h::expect_ok(
        "an owning struct does not retain a borrow",
        "struct O { pub v: i32 }\nfn eat(b: Box<i32>) i32 {\n    return *b.get();\n}\nfn main() i32 {\n    let b = Box::<i32>::new(5);\n    let o = O { v: 1 };\n    return eat(b) + o.v - 6;\n}\n",
    );
    // The borrow ends with its holder: a fresh mutation after the holder's last use is still fine.
    h::expect_ok(
        "a container is mutable again once the borrowing holder is dead",
        "struct H<'a> { pub p: &'a i32 }\nfn main() i32 {\n    let mut v = Vector::<i32>::new();\n    v.push(5);\n    let r = *H { p: v.at(0) }.p;\n    v.push(6);\n    return r - 5;\n}\n",
    );
}

// A method whose RESULT carries a borrow (not only a bare `&T`) borrows its receiver. The declared
// return node cannot tell us this: `Map::get` is declared `Option<T>` and is only `Option<&V>` after
// substitution at the call site, so the check runs on the RESOLVED type.
@test
fn borrow_carrying_result_borrows_receiver() {
    // bug10: a &V into the bucket array held across a rehash.
    h::expect_err_msg(
        "inserting while a Map value borrow is live is rejected",
        "fn main() i32 {\n    let mut m = Map::<i32, i64>::new();\n    m.insert(1, 5);\n    let r = m.get(&1).unwrap();\n    m.insert(2, 6);\n    return *r as i32;\n}\n",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
    // The Option itself counts: the borrow is inside the generic argument.
    h::expect_err_msg(
        "holding Option<&V> across an insert is rejected",
        "fn main() i32 {\n    let mut m = Map::<i32, i64>::new();\n    m.insert(1, 5);\n    let o = m.get(&1);\n    m.insert(2, 6);\n    return switch o { Some(x) => *x as i32, None => 0, };\n}\n",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
    // A result that owns (no borrow inside) leaves the receiver free.
    h::expect_ok(
        "an owning result does not pin the receiver",
        "fn main() i32 {\n    let mut m = Map::<i32, i64>::new();\n    m.insert(1, 5);\n    let n = m.len();\n    m.insert(2, 6);\n    return (n + m.len()) as i32 - 3;\n}\n",
    );
}

// A borrow taken through an `Index` conformance is a borrow OF the container: `v[i]` is a sub-place
// of `v` (place_decompose does not bail on a non-array indexed base), so `&v[i]` pins `v` exactly
// like the `v.at(i)` method form.
@test
fn index_conformance_borrows_container() {
    h::expect_err_msg(
        "&v[0] pins the Vector against &mut",
        "fn main() i32 {\n    let mut v = Vector::<i64>::new();\n    v.push(1);\n    let r = &v[0];\n    let m = &mut v;\n    m.push(2);\n    return *r as i32;\n}\n",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
    h::expect_err_msg(
        "&a[0] pins an Array against &mut",
        "fn main() i32 {\n    let mut a = Array::<i64, 4>::filled(&1i64);\n    let r = &a[0];\n    let m = &mut a;\n    m[1] = 9;\n    return *r as i32;\n}\n",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
    // A plain copy out of the element leaves the container free.
    h::expect_ok(
        "v[0] read by value does not pin the Vector",
        "fn main() i32 {\n    let mut v = Vector::<i64>::new();\n    v.push(1);\n    let x = v[0];\n    v.push(2);\n    return (x + v[1]) as i32 - 3;\n}\n",
    );
}

// Two arguments of one call cannot reach the same storage when one of them is mutable: a `&mut`
// parameter is C `restrict`, so the alias would be undefined behavior in the emitted C.
@test
fn one_call_arguments_do_not_alias_mutably() {
    let pre = "fn h(a: &mut i32, b: &mut i32) i32 { *a = 1; *b = 2; return *a; }\nfn h2(a: &mut i32, b: &i32) i32 { *a = 1; return *b; }\nfn f(a: []mut i32, b: []mut i32) { a.set(0, 1); b.set(0, 2); }\nfn g<T>(a: T, b: T) {}\nstruct S<'a> { pub a: &'a mut i32, pub b: &'a mut i32 }\nstruct B { pub x: i32 }\nextend B { fn m(self: &B, o: &mut B) i32 { o.x = 1; return self.x; } }\n";
    let mut cases = Vector::<(str, str, str)>::new();
    cases.push(
        (
            "one &mut passed twice",
            "let r = &mut v; return h(r, r);",
            "as mutable while it is already borrowed as mutable"
        ),
    );
    cases.push(
        (
            "&mut and & of one reference",
            "let r = &mut v; return h2(r, r);",
            "as immutable while it is already borrowed as mutable"
        ),
    );
    cases.push(
        (
            "one &mut field passed twice",
            "let s = S { a: &mut v, b: &mut w }; return h(s.a, s.a);",
            "as mutable while it is already borrowed as mutable"
        ),
    );
    cases.push(
        (
            "one []mut view passed twice",
            "let s: []mut i32 = x; f(s, s); return 0;",
            "as mutable while it is already borrowed as mutable"
        ),
    );
    cases.push(
        (
            "one &mut passed twice to a generic",
            "let r = &mut v; g(r, r); return 0;",
            "as mutable while it is already borrowed as mutable"
        ),
    );
    cases.push(
        (
            "one &mut passed twice to a fn value",
            "let fp = h; let r = &mut v; return fp(r, r);",
            "as mutable while it is already borrowed as mutable"
        ),
    );
    cases.push(
        (
            "a &mut and the receiver it reaches",
            "let r = &mut b; return (*r).m(r);",
            "as mutable while it is already borrowed as immutable"
        ),
    );
    for i in 0..cases.len() {
        let c = cases[i];
        let mut src = String::from_str(pre);
        src.push_str(
            "fn main() i32 {\n    let mut v: i32 = 0;\n    let mut w: i32 = 0;\n    let mut x: [i32; 4] = [0; 4];\n    let mut b = B { x: 0 };\n    ",
        );
        src.push_str(c.1);
        src.push_str("\n}\n");
        h::expect_err_msg(c.0, &src, c.2);
    }
    let mut oks = Vector::<(str, str)>::new();
    oks.push(("two &mut fields", "let s = S { a: &mut v, b: &mut w }; return h(s.a, s.b) - 1;"));
    oks.push(("&mut and a raw pointer of it", "let r = &mut v; return h2(r, &w) + unsafe *(r as *mut i32) - 1;"));
    oks.push(("one & passed twice", "let r = &v; return h2(&mut w, r) + *r;"));
    oks.push(("one &mut in two calls", "let r = &mut v; let _ = h(r, &mut w); return h(r, &mut w) - 1;"));
    for i in 0..oks.len() {
        let c = oks[i];
        let mut src = String::from_str(pre);
        src.push_str(
            "fn main() i32 {\n    let mut v: i32 = 0;\n    let mut w: i32 = 0;\n    let mut x: [i32; 4] = [0; 4];\n    let mut b = B { x: 0 };\n    ",
        );
        src.push_str(c.1);
        src.push_str("\n}\n");
        h::expect_ok(c.0, &src);
    }
}

// `[]mut T` is exclusive like Rust's `&mut [T]`: a plain copy moves it, a call argument reborrows it,
// and a `&mut` or `[]mut T` stored into a field, a literal or a closure reborrows its referent for as
// long as the holder lives. It is not `Copy`, and building or rewriting a view from raw parts needs
// `unsafe`.
@test
fn mut_views_and_refs_stay_exclusive() {
    let pre = "fn h(a: &mut i32, b: &mut i32) i32 { *a = 1; *b = 2; return *a; }\nfn f(a: []mut i32, b: []mut i32) { a.set(0, 1); b.set(0, 2); }\nfn g(a: []mut i32) { a.set(0, 7); }\nfn hc<F: fn()>(a: &mut i32, c: F) i32 { *a = 1; c(); return *a; }\nfn cp<T: Copy>(t: T) T { return t; }\nstruct S<'a> { pub a: &'a mut i32 }\nstruct V<'a> { pub s: []'a mut i32 }\n";
    let head = "fn main() i32 {\n    let mut v: i32 = 0;\n    let mut x: [i32; 4] = [0; 4];\n    ";
    let mut errs = Vector::<(str, str, str)>::new();
    errs.push(
        ("a copied []mut view moves", "let s: []mut i32 = x; let t = s; f(s, t); return 0;", "use of moved value"),
    );
    errs.push(
        (
            "a &mut in a struct literal stays borrowed",
            "let r = &mut v; let w = S { a: r }; return h(r, w.a);",
            "cannot use this value while it is mutably borrowed"
        ),
    );
    errs.push(
        (
            "a &mut in a tuple stays borrowed",
            "let r = &mut v; let t = (r, 1); return h(r, t.0);",
            "cannot use this value while it is mutably borrowed"
        ),
    );
    errs.push(
        (
            "a []mut view in a field stays borrowed",
            "let s: []mut i32 = x; let w = V { s: s }; f(s, w.s); return 0;",
            "cannot use this value while it is mutably borrowed"
        ),
    );
    errs.push(
        (
            "a closure capturing a &mut holds it",
            "let r = &mut v; return hc(r, || { *r = 5; });",
            "cannot use this value while it is mutably borrowed"
        ),
    );
    errs.push(
        (
            "a closure returning a captured []mut holds it",
            "let s: []mut i32 = x; let c = || s; let t = c(); f(s, t); return 0;",
            "cannot use this value while it is mutably borrowed"
        ),
    );
    errs.push(
        ("a []mut view is not Copy", "let s: []mut i32 = x; g(cp(s)); return 0;", "does not satisfy bound 'Copy'"),
    );
    errs.push(
        (
            "a view literal needs unsafe",
            "let p = &mut x[0] as *mut i32; g(SliceMut::<i32> { ptr: p, len: 4 }); return 0;",
            "building a slice view from raw parts requires an 'unsafe' block"
        ),
    );
    errs.push(
        (
            "a view's len write needs unsafe",
            "let mut s: []mut i32 = x; s.len = 9; return 0;",
            "writing a field of a slice view requires an 'unsafe' block"
        ),
    );
    errs.push(
        (
            "a view's &mut len needs unsafe",
            "let mut s: []mut i32 = x; let l = &mut s.len; *l = 9; return 0;",
            "writing a field of a slice view requires an 'unsafe' block"
        ),
    );
    for i in 0..errs.len() {
        let c = errs[i];
        let mut src = String::from_str(pre);
        src.push_str(head);
        src.push_str(c.1);
        src.push_str("\n}\n");
        h::expect_err_msg(c.0, &src, c.2);
    }
    let mut oks = Vector::<(str, str)>::new();
    oks.push(("a []mut view passed twice in turn", "let s: []mut i32 = x; g(s); g(s); return x[0] - 7;"));
    oks.push(
        (
            "a &mut usable once its holder is dead",
            "let r = &mut v; { let w = S { a: r }; *w.a = 3; } *r = 4; return *r - 4;"
        ),
    );
    oks.push(
        (
            "a []mut view usable once the closure is dead",
            "let s: []mut i32 = x; let c = || { s.set(1, 3); }; c(); s.set(2, 1); return x[1] + x[2] - 4;"
        ),
    );
    oks.push(
        (
            "an unsafe view literal",
            "let p = &mut x[0] as *mut i32; g(unsafe SliceMut::<i32> { ptr: p, len: 4 }); return x[0] - 7;"
        ),
    );
    oks.push(("an unsafe len write", "let mut s: []mut i32 = x; unsafe s.len = 2; return s.len as i32 - 2;"));
    oks.push(("a view's len is Copy", "let s: []mut i32 = x; return cp(s.len) as i32 - 4;"));
    for i in 0..oks.len() {
        let c = oks[i];
        let mut src = String::from_str(pre);
        src.push_str(head);
        src.push_str(c.1);
        src.push_str("\n}\n");
        h::expect_ok(c.0, &src);
    }
}

// A std function that turns a raw pointer into a view or reads through one is `unsafe fn`: the caller
// promises what it cannot check.
@test
fn raw_pointer_constructors_need_unsafe() {
    let head = "fn main() i32 {\n    let a: [u8; 2] = [104, 105];\n    let p = &a[0] as *const u8;\n    ";
    let mut errs = Vector::<(str, str)>::new();
    errs.push(("str::from_raw", "let s = str::from_raw(p, 2);\n    return s.len() as i32;"));
    errs.push(("str::from_cstr", "let s = str::from_cstr(p as *const char);\n    return s.len() as i32;"));
    errs.push(("String::from_cstr", "let s = String::from_cstr(p as *const char);\n    return s.len() as i32;"));
    for i in 0..errs.len() {
        let mut src = String::from_str(head);
        src.push_str(errs[i].1);
        src.push_str("\n}\n");
        h::expect_err_msg(errs[i].0, &src, "calling an unsafe function requires an 'unsafe' block");
    }
    let mut ok = String::from_str(head);
    ok.push_str("let s = unsafe str::from_raw(p, 2);\n    return s.len() as i32 - 2;\n}\n");
    h::expect_ok("an unsafe str::from_raw", &ok);
}

// Two-phase borrows: a method call's `&mut self` receiver does not conflict with a shared borrow
// produced while evaluating that same call's arguments (the borrow is spent computing the arg value,
// and the `&mut` only truly activates when the call runs). Matches Rust. The IN-LOOP forms are the
// ones that were rejected before, because borrow liveness bails inside loops.
@test
fn two_phase_borrows() {
    h::expect_ok(
        "v.push(v.len()) is accepted",
        "fn main() i32 {\n    let mut v = Vector::<i32>::new();\n    v.push(10);\n    v.push(v.len() as i32);\n    return *v.at(1);\n}\n",
    );
    h::expect_ok(
        "the two-phase pattern is accepted inside a loop",
        "fn main() i32 {\n    let mut v = Vector::<i32>::new();\n    for i in 0..3 {\n        v.push(v.len() as i32 + i);\n    }\n    return *v.at(2);\n}\n",
    );
    // The reservation is only for the call's OWN arguments: a borrow held across a separate later
    // mutation still conflicts.
    h::expect_err_msg(
        "a borrow held across a later mutation still conflicts",
        "fn main() i32 {\n    let mut v = Vector::<i32>::new();\n    v.push(1);\n    let r = v.at(0);\n    v.push(2);\n    return *r;\n}\n",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
}

// Two-phase borrows through field paths: a Copy value read out of a shared borrow of the receiver's
// place ends that borrow before the call's `&mut` autoref claims the place. A borrow the callee
// receives, or one used after the call, still conflicts.
@test
fn two_phase_field_receivers() {
    let decl = "struct In { pub v: u32 }\nstruct A { pub xs: Vector<In>, pub n: u32 }\nextend A {\n    fn get(self: &A, i: usize) &In { return self.xs.at(i); }\n    fn put(self: &mut A, v: u32) { self.n = v; }\n    fn put2(self: &mut A, r: &In) { self.n = r.v; }\n}\nstruct M { pub a: A }\nstruct X { pub y: A }\nstruct N { pub x: X }\nfn main() i32 { return 0; }\n";
    h::expect_ok(
        "m.a.put(m.a.get(0).v) is accepted",
        format("{}fn f(m: &mut M) {{ m.a.put(m.a.get(0).v); }}\n", decl).as_str(),
    );
    h::expect_ok(
        "n.x.y.put(n.x.y.get(0).v) is accepted",
        format("{}fn f(n: &mut N) {{ n.x.y.put(n.x.y.get(0).v); }}\n", decl).as_str(),
    );
    h::expect_ok(
        "a local receiver takes the same form",
        format("{}fn f(a: A) u32 {{ let mut b = a; b.put(b.get(0).v); return b.n; }}\n", decl).as_str(),
    );
    h::expect_err_msg(
        "a shared borrow passed to the &mut call still conflicts",
        format("{}fn f(m: &mut M) {{ m.a.put2(m.a.get(0)); }}\n", decl).as_str(),
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
    h::expect_err_msg(
        "a shared borrow used after the call still conflicts",
        format("{}fn f(m: &mut M) u32 {{ let r = m.a.get(0); m.a.put(r.v); return r.v; }}\n", decl).as_str(),
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
}

// A `&mut` handed to a reference parameter reborrows its pointee: a result the signature ties to it
// holds a loan on `*a`, so a later `&mut` claim of `*a` or a write through `a` conflicts while that
// result is live. An explicit two-phase `&mut` argument claims its place at the call, so a shared
// borrow the call also receives conflicts. Copy reads, reborrows passed onward, and results the
// signature does not tie stay legal.
@test
fn reborrows_through_reference_arguments() {
    let decl = "struct In { pub v: u32 }\nstruct A { pub xs: Vector<In>, pub n: u32 }\nextend A {\n    fn get(self: &A, i: usize) &In { return self.xs.at(i); }\n    fn put(self: &mut A, v: u32) { self.xs.clear(); self.n = v; }\n    fn put2(self: &mut A, r: &In) { self.n = r.v; }\n    fn root<'p>(self: &A, p: &'p In) &'p In { return p; }\n}\nstruct M { pub a: A }\nfn h(a: &mut A) { a.n = 1; }\nfn main() i32 { return 0; }\n";
    let mutb = "cannot borrow this value as mutable while it is already borrowed as immutable";
    h::expect_err_msg(
        "a result borrowed through a &mut parameter conflicts with a later &mut call",
        format("{}fn f(a: &mut A) u32 {{ let r = a.get(0); a.put(5); return r.v; }}\n", decl).as_str(),
        mutb,
    );
    h::expect_err_msg(
        "a shared reborrow passed to a &mut call on the same reference conflicts",
        format("{}fn f(a: &mut A) {{ a.put2(a.get(0)); }}\n", decl).as_str(),
        mutb,
    );
    h::expect_err_msg(
        "a write through the reference conflicts with a live reborrow",
        format("{}fn f(a: &mut A) u32 {{ let r = a.get(0); a.n = 5; return r.v; }}\n", decl).as_str(),
        "cannot assign to this value while it is borrowed",
    );
    h::expect_err_msg(
        "a &mut local holding a reference behaves the same",
        format("{}fn f(x: A) u32 {{ let mut y = x; let b = &mut y; let r = b.get(0); b.put(5); return r.v; }}\n", decl).as_str(),
        mutb,
    );
    h::expect_err_msg(
        "passing the reference onward as &mut conflicts with a live reborrow",
        format("{}fn f(a: &mut A) u32 {{ let r = a.get(0); h(a); return r.v; }}\n", decl).as_str(),
        mutb,
    );
    h::expect_err_msg(
        "an explicit two-phase &mut argument conflicts with a shared borrow the call receives",
        format("{}fn f(m: M) u32 {{ let mut k = m; (&mut k.a).put2(k.a.get(0)); return k.a.n; }}\n", decl).as_str(),
        mutb,
    );
    h::expect_ok(
        "a Copy value read before the &mut call ends the reborrow",
        format("{}fn f(a: &mut A) {{ let r = a.get(0); let v = r.v; a.put(v); a.put(a.get(0).v); }}\n", decl).as_str(),
    );
    h::expect_ok(
        "reborrows passed onward and returned stay legal",
        format("{}fn f(a: &mut A) &In {{ h(a); a.put(1); return a.get(0); }}\n", decl).as_str(),
    );
    h::expect_ok(
        "v.push(v.len()) through a &mut parameter is accepted",
        "fn f(v: &mut Vector<i32>) { v.push(v.len() as i32); }\nfn main() i32 { return 0; }\n",
    );
    h::expect_ok(
        "an explicit two-phase &mut argument with a Copy read is accepted",
        format("{}fn f(m: M) u32 {{ let mut k = m; (&mut k.a).put(k.a.get(0).v); return k.a.n; }}\n", decl).as_str(),
    );
    h::expect_ok(
        "a result the signature ties to another argument does not borrow the receiver",
        format("{}fn f(a: &mut A, p: &In) u32 {{ let r = a.root(p); a.put(5); return r.v; }}\n", decl).as_str(),
    );
    h::expect_ok(
        "overwriting the reference ends its reborrow",
        format(
            "{}fn f(a: &mut A, b: &mut A) u32 {{ let mut p = a; let r = p.get(0); p = b; p.put(1); return r.v; }}\n",
            decl,
        ).as_str(),
    );
}

// A method returning a reference with an elided lifetime borrows its receiver, whatever other
// borrows the receiver's type holds: the result pins the autoref'd place (a local, a field reached
// through `&mut self`, or the pointee of a `&mut` argument). A value copied out of the result keeps
// only what lies behind the reference, so it survives a later mutation of the receiver, and a
// result the signature ties to the receiver's own lifetime (`str<'a>`) pins nothing.
@test
fn carrying_receiver_results_pin_the_receiver() {
    let decl = "struct B<'a> { pub xs: Vector<i32>, pub name: str<'a> }\nextend<'a> B<'a> {\n    fn get(self: &Self, i: usize) &i32 { return self.xs.at(i); }\n    fn put(self: &mut Self, v: i32) { self.xs.clear(); self.xs.push(v); }\n    fn nm(self: &B<'a>) str<'a> { return self.name; }\n}\nstruct S<'a> { pub b: B<'a>, pub n: i32 }\n";
    let mutb = "cannot borrow this value as mutable while it is already borrowed as immutable";
    h::expect_err_msg(
        "a result held across a mutation of a local carrying receiver is rejected",
        format(
            "{}fn main() i32 {{ let mut b = B {{ xs: Vector::<i32>::new(), name: \"n\" }}; b.xs.push(7); let r = b.get(0); b.put(5); return *r; }}\n",
            decl,
        ).as_str(),
        mutb,
    );
    h::expect_err_msg(
        "the same through a &mut parameter is rejected",
        format(
            "{}fn f(b: &mut B) i32 {{ let r = b.get(0); b.put(5); return *r; }}\nfn main() i32 {{ return 0; }}\n",
            decl,
        ).as_str(),
        mutb,
    );
    h::expect_err_msg(
        "the same on a field reached through &mut self is rejected",
        format(
            "{}extend<'a> S<'a> {{ fn go(self: &mut Self) i32 {{ let r = self.b.get(0); self.b.put(5); return *r; }} }}\nfn main() i32 {{ return 0; }}\n",
            decl,
        ).as_str(),
        mutb,
    );
    h::expect_err_msg(
        "an element reference of a Vector<str> held across a push is rejected",
        "fn main() i32 { let mut v = Vector::<str>::new(); v.push(\"a\"); let r = v.at(0); v.push(\"x\"); return r.len() as i32; }\n",
        mutb,
    );
    h::expect_err_msg(
        "an Option<&str> from a Map held across an insert is rejected",
        "fn main() i32 { let mut m = Map::<i32, str>::new(); m.insert(1, \"a\"); let o = m.get(&1); m.insert(2, \"q\"); return switch o { Some(s) => s.len() as i32, None => 0, }; }\n",
        mutb,
    );
    h::expect_ok(
        "a result dead before the mutation is accepted",
        format(
            "{}fn f(b: &mut B, s: &mut S) i32 {{ let r = b.get(0); let v = *r; b.put(v); b.put(*b.get(0)); let w = *s.b.get(0); s.b.put(w); return *b.get(0); }}\nfn main() i32 {{ return 0; }}\n",
            decl,
        ).as_str(),
    );
    h::expect_ok(
        "a result tied to the receiver's own lifetime does not pin it",
        format(
            "{}fn f(b: &mut B) usize {{ let n = b.nm(); b.put(1); return n.len(); }}\nfn main() i32 {{ return 0; }}\n",
            decl,
        ).as_str(),
    );
    h::expect_ok(
        "values copied out of pinned element references survive later pushes",
        "fn main() i32 { let mut v = Vector::<str>::new(); v.push(\"abc\"); let x = *v.at(0); v.push(\"b\"); let y = v[0]; v.push(\"c\"); let old = replace(v.index_mut(0), \"d\"); v.push(\"e\"); let p = v.pop().unwrap(); v.push(\"f\"); let mut m = Map::<i32, str>::new(); m.insert(1, \"abc\"); let z = *m.get(&1).unwrap(); m.insert(2, \"q\"); return (x.len() + y.len() + old.len() + p.len() + z.len()) as i32 - 13; }\n",
    );
}

// Elision rule 2 counts every input lifetime position: a lone view parameter (`s: str`) feeds an
// elided return, so the result borrows what the argument borrows.
@test
fn single_view_input_feeds_an_elided_return() {
    let decl = "fn trim2(s: str) str { return s.trim(); }\n";
    h::expect_err_msg(
        "the result held across a mutation of the viewed String is rejected",
        format(
            "{}fn main() i32 {{ let mut o = String::from_str(\"  a long enough string to live on the heap  \"); let t = trim2(o.as_str()); o.push_byte(b'z'); return t.len() as i32; }}\n",
            decl,
        ).as_str(),
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
    h::expect_ok(
        "the result dead before the mutation is accepted",
        format(
            "{}fn main() i32 {{ let mut o = String::from_str(\"  ab  \"); let n = trim2(o.as_str()).len(); o.push_byte(b'z'); return n as i32 - 2; }}\n",
            decl,
        ).as_str(),
    );
}

// What a value read from behind a reference holds is what the referent holds: the reference's own
// loans stay behind, the referent's borrows travel with the copy. A `&mut` claim of a whole local
// (an autoref or `&mut x`) keeps what the local stores alive; only a store replaces it.
@test
fn copies_through_references_keep_the_referent_borrows() {
    let asg = "cannot assign to this value while it is borrowed";
    h::expect_err_msg(
        "a reference copied out of a Vector<&i32> element keeps the loan",
        "fn main() i32 { let mut a = 1; let mut v = Vector::<&i32>::new(); v.push(&a); let x = *v.at(0); a = 2; return *x; }\n",
        asg,
    );
    h::expect_err_msg(
        "a reference copied out of a &&i32 keeps the loan",
        "fn main() i32 { let mut a = 1; let ra = &a; let t = &ra; let x = *t; a = 2; return *x; }\n",
        asg,
    );
    h::expect_err_msg(
        "a reference returned by a generic accessor keeps the loan",
        "fn first<T>(v: &Vector<T>) &T { return v.at(0); }\nfn main() i32 { let mut a = 1; let mut v = Vector::<&i32>::new(); v.push(&a); let x = *first(&v); a = 2; return *x; }\n",
        asg,
    );
    h::expect_err_msg(
        "an element replaced out of a Vector<&i32> keeps the loan",
        "fn main() i32 { let mut a = 1; let b = 3; let mut v = Vector::<&i32>::new(); v.push(&a); let old = replace(v.index_mut(0), &b); a = 2; return *old; }\n",
        asg,
    );
    h::expect_err_msg(
        "an element popped out of a Vector<&i32> keeps the loan",
        "fn main() i32 { let mut a = 1; let mut v = Vector::<&i32>::new(); v.push(&a); let p = v.pop().unwrap(); a = 2; return *p; }\n",
        asg,
    );
    h::expect_err_msg(
        "a later push keeps the earlier stored borrow",
        "fn main() i32 { let mut a = 1; let b = 5; let mut v = Vector::<&i32>::new(); v.push(&a); v.push(&b); a = 2; return **v.at(0); }\n",
        asg,
    );
    h::expect_err_msg(
        "a &mut of the container keeps the earlier stored borrow",
        "fn main() i32 { let mut a = 1; let b = 5; let mut v = Vector::<&i32>::new(); v.push(&a); let r = &mut v; r.push(&b); a = 2; return **v.at(0); }\n",
        asg,
    );
}

// Destroying a value reads its borrows only through an explicit `Free`: a derived destructor frees
// owned members and never reads a reference, so a borrow held by such a value ends at its last use.
@test
fn only_explicit_free_observes_stored_borrows() {
    h::expect_ok(
        "a derived destructor does not keep a &mut String alive",
        "struct M<'a> { pub out: &'a mut String, pub v: Vector<i32> }\nfn main() i32 { let mut s = String::new(); let mut m = M { out: &mut s, v: Vector::<i32>::new() }; m.v.push(1); m.out.push_byte(b'a'); let n = s.len(); return n as i32 - 1; }\n",
    );
    h::expect_err_msg(
        "an explicit Free keeps it alive to the scope end",
        "struct L<'a> { pub out: &'a mut String }\nextend<'a> L<'a> as Free { fn free(self: &mut Self) { self.out.push_byte(b'x'); } }\nfn main() i32 { let mut s = String::new(); let l = L { out: &mut s }; let n = s.len(); return n as i32; }\n",
        "cannot use this value while it is mutably borrowed",
    );
    h::expect_err_msg(
        "so does a member with an explicit Free",
        "struct L<'a> { pub out: &'a mut String }\nextend<'a> L<'a> as Free { fn free(self: &mut Self) { self.out.push_byte(b'x'); } }\nstruct W<'a> { pub l: L<'a>, pub k: i32 }\nfn main() i32 { let mut s = String::new(); let w = W { l: L { out: &mut s }, k: 1 }; let n = s.len(); return n as i32 + w.k; }\n",
        "cannot use this value while it is mutably borrowed",
    );
}

// A borrow bound in a switch arm ends at its last use: a `&mut` claim later in the arm is legal
// once the binding is dead, even when blocks after the arm are numbered past the claim.
@test
fn switch_arm_borrows_end_at_last_use() {
    let decl = "@derive(Copy)\nstruct V { pub k: i32 }\nstruct H { pub m: Map<u64, V>, pub n: i32 }\nextend H {\n    fn use_v(self: &mut Self, v: V) i32 { self.n = v.k; return self.n; }\n    fn go(self: &mut Self) i32 {\n        switch self.m.get(&1u64) {\n            Some(v) => {\n                let c = self.use_v(*v);\n                if c != 0 || self.n == 1 {\n                    return c;\n                }\n            },\n            None => {},\n        }\n        return 0;\n    }\n}\n";
    h::expect_ok("through &mut self", format("{}fn main() i32 {{ return 0; }}\n", decl).as_str());
    h::expect_ok(
        "on a local owner",
        format(
            "{}fn main() i32 {{\n    let mut h = H {{ m: Map::<u64, V>::new(), n: 0 }};\n    h.m.insert(1, V {{ k: 3 }});\n    switch h.m.get(&1u64) {{\n        Some(v) => {{\n            let c = h.use_v(*v);\n            if c != 0 || h.n == 1 {{\n                return c - 3;\n            }}\n        }},\n        None => {{}},\n    }}\n    return 1;\n}}\n",
            decl,
        ).as_str(),
    );
    h::expect_err_msg(
        "a binding used after the claim is rejected",
        format(
            "{}fn main() i32 {{\n    let mut h = H {{ m: Map::<u64, V>::new(), n: 0 }};\n    h.m.insert(1, V {{ k: 3 }});\n    switch h.m.get(&1u64) {{\n        Some(v) => {{\n            let c = h.use_v(*v);\n            if c != v.k || h.n == 1 {{\n                return c - 3;\n            }}\n        }},\n        None => {{}},\n    }}\n    return 1;\n}}\n",
            decl,
        ).as_str(),
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
}

// bug7: a `str` view held across a mutation of its backing String. `str` carries a lifetime param
// (erased before monomorphization) purely so the borrow checker knows a `str` VALUE borrows: so
// `s.as_str()` pins `s` and a later `push`/`push_byte` that could reallocate the buffer conflicts.
// This was ASan-confirmed heap-use-after-free before the lifetime landed.
@test
fn str_view_pins_its_string() {
    h::expect_err_msg(
        "mutating a String while a view of it is live is rejected",
        "fn main() i32 {\n    let mut s = String::from_str(\"long enough to be heap allocated for sure yes\");\n    let view = s.as_str();\n    s.push_byte(b'z');\n    return view.len() as i32;\n}\n",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
    // Using the view first, then mutating, is fine (the borrow has ended).
    h::expect_ok(
        "mutating a String after the view's last use is fine",
        "fn main() i32 {\n    let mut s = String::from_str(\"hello\");\n    let n = s.as_str().len();\n    s.push_byte(b'z');\n    return (n + s.len()) as i32 - 11;\n}\n",
    );
    // A `str` reborrows: sub-viewing does not create a fresh borrow of the intermediate local.
    h::expect_ok(
        "str sub-views reborrow rather than borrow the local",
        "fn takes(s: str) usize {\n    let t = s.trim();\n    return t.len();\n}\nfn main() i32 {\n    return takes(\"  hi  \") as i32 - 2;\n}\n",
    );
}

// bug6: a borrow stored into a container that outlives its referent. The Rust argument-boundary
// rule: `Vector<&'a T>::push(value: T)` and the container's elements are the SAME `T`, so passing a
// too-short `&local` for `value` violates outlives: no "does it store" flag needed. The pushed
// borrow is tied to the container's binding; the existing scope-exit check reports the escape.
@test
fn stored_borrow_outlives_container() {
    h::expect_err_msg(
        "pushing a shorter-lived borrow into an outer Vector<&T> is rejected",
        "fn main() i32 {\n    let mut refs = Vector::<&i32>::new();\n    {\n        let local = 91;\n        refs.push(&local);\n    }\n    let e = *refs.at(0);\n    return *e;\n}\n",
        "borrowed value does not live long enough",
    );
    // Pushing borrows that outlive the container is fine.
    h::expect_ok(
        "pushing borrows that outlive the Vector is accepted",
        "fn main() i32 {\n    let a = 10;\n    let b = 20;\n    let mut refs = Vector::<&i32>::new();\n    refs.push(&a);\n    refs.push(&b);\n    return **refs.at(0) + **refs.at(1) - 30;\n}\n",
    );
    // A container of plain values is unaffected (the element is copied in, not borrowed).
    h::expect_ok(
        "a Vector of values is not region-constrained",
        "fn main() i32 {\n    let mut v = Vector::<i32>::new();\n    {\n        let x = 5;\n        v.push(x);\n    }\n    return *v.at(0) - 5;\n}\n",
    );
}

// Uniform region propagation (adversarial round 2): the region tie was wired into a few syntactic
// sites, so borrow-carriers reaching a scope boundary another way escaped. These three are closed at
// the checker level: deep (memoized) carries-borrow, carried-borrow return scan, and a place tie on
// assignment.
@test
fn region_propagation_uniform() {
    // A container whose element NESTS a reference (not a direct &T arg): the deep gate now sees it.
    h::expect_err_msg(
        "pushing a struct-holding-&local into an outer Vector<W> is rejected",
        "struct W<'a> { pub r: &'a i32 }\nfn main() i32 {\n    let mut v = Vector::<W>::new();\n    {\n        let local = 77;\n        v.push(W { r: &local });\n    }\n    return *v.at(0).r;\n}\n",
        "borrowed value does not live long enough",
    );
    // Hoisting a return-of-borrow into a local does not bypass the return check.
    h::expect_err_msg(
        "returning a pre-bound struct holding &local is rejected",
        "struct R<'a> { pub p: &'a i32 }\nfn f<'a>() R<'a> {\n    let x = 1;\n    let r = R { p: &x };\n    return r;\n}\n",
        "returning a value borrowing from a local",
    );
    h::expect_err_msg(
        "returning a pre-populated Vector<&local> is rejected",
        "fn f<'a>() Vector<&'a i32> {\n    let x = 5;\n    let mut v = Vector::<&'a i32>::new();\n    v.push(&x);\n    return v;\n}\n",
        "returning a value borrowing from a local",
    );
    // Assigning a short borrow to a reference-typed field of a longer-lived struct is rejected.
    h::expect_err_msg(
        "assigning &inner to an outer struct's reference field is rejected",
        "struct S<'a> { pub r: &'a i32 }\nfn main() i32 {\n    let anchor = 1;\n    let mut s = S { r: &anchor };\n    {\n        let inner = 555;\n        s.r = &inner;\n    }\n    return *s.r;\n}\n",
        "borrowed value does not live long enough",
    );
    // Controls: long-lived borrows through the same paths still compile.
    h::expect_ok(
        "returning a struct holding a param borrow is fine",
        "struct R<'a> { pub p: &'a i32 }\nfn wrap(a: &i32) R {\n    let r = R { p: a };\n    return r;\n}\nfn main() i32 {\n    let v = 9;\n    return *wrap(&v).p - 9;\n}\n",
    );
    h::expect_ok(
        "assigning long-lived borrows to a field is fine",
        "struct S<'a> { pub r: &'a i32 }\nfn main() i32 {\n    let a = 1;\n    let b = 2;\n    let mut s = S { r: &a };\n    s.r = &b;\n    return *s.r - 2;\n}\n",
    );
}

// A generic type with BOTH a lifetime param and a type param (`P<'a, T>`) must resolve `T` in
// method bodies. The type-path arg loop was not skipping the erased lifetime argument, so the type
// param bound to the lifetime slot and every `T` came out as `?`. (Found while giving view types a
// lifetime; the same bug blocks `Slice<'a, T>`.)
@test
fn generic_with_lifetime_and_type_param() {
    h::expect_ok(
        "a <'a, T> type resolves T in its methods, fields, and returns",
        "struct P<'a, T> { pub v: T }\nextend<'a, T> P<'a, T> {\n    pub fn get(self: &P<'a, T>) &T { return &self.v; }\n    pub fn raw(self: &P<'a, T>) *const T { return &self.v; }\n}\nfn main() i32 {\n    let x = 42;\n    let p = P::<i32> { v: x };\n    return *p.get() - 42;\n}\n",
    );
}

// View types (`Slice<'a, T>`, `VecIter<'a, T>`) carry a lifetime exactly like `str`, so a `[]T` slice or
// an iterator borrows its container and the container cannot be reallocated while the view is live.
// nbug2 (`v[0..2]` held across a push) dispatches index_range inline, so check_index mints the
// receiver borrow itself; nbug4 (`v.iter()` held across a push) rides the check_call result-borrow hook.
@test
fn view_types_pin_their_container() {
    h::expect_err_msg(
        "a []T slice held across a reallocating push is rejected (nbug2)",
        "fn main() i32 {\n    let mut v = Vector::<i32>::new();\n    v.push(1);\n    v.push(2);\n    let s: []i32 = v[0..2];\n    for i in 0..5000 {\n        v.push(i);\n    }\n    return *s.get(1);\n}\n",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
    h::expect_err_msg(
        "a VecIter held across a reallocating push is rejected (nbug4)",
        "fn main() i32 {\n    let mut v = Vector::<i32>::new();\n    v.push(1);\n    let mut it = v.iter();\n    for i in 0..5000 {\n        v.push(i);\n    }\n    return switch it.next() {\n        Some(x) => *x,\n        None => -1,\n    };\n}\n",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
    // A struct's `index_range` view borrows the struct as its call does; its bounds are `usize`, and an
    // open end needs a `len` method.
    let iv = "struct V { pub e: [i32; 3] }\nextend V as Index<i32, []i32> {\n    pub fn index(self: &V, i: usize) &i32 { return &unsafe self.e[i]; }\n    pub fn index_range(self: &V, r: Range<usize>) []i32 { return unsafe Slice::<i32> { ptr: (&self.e[0] as *const i32) + r.start, len: r.end - r.start }; }\n}\n";
    h::expect_err_msg(
        "a struct's index_range view held across a mutation is rejected",
        format(
            "{}fn main() i32 {{\n    let mut v = V {{ e: [1, 2, 3] }};\n    let s = v[0..2];\n    v.e = [4, 5, 6];\n    return s[0];\n}}\n",
            iv,
        ).as_str(),
        "cannot assign to this value while it is borrowed",
    );
    h::expect_err_msg(
        "a struct's range index bound is a usize",
        format(
            "{}fn main() i32 {{\n    let v = V {{ e: [1, 2, 3] }};\n    let i: i32 = 1;\n    return v[i..2][0];\n}}\n",
            iv,
        ).as_str(),
        "mismatched types: expected 'usize', found 'i32'",
    );
    h::expect_err_msg(
        "an open-ended range index needs len",
        format("{}fn main() i32 {{\n    let v = V {{ e: [1, 2, 3] }};\n    return v[1..][0];\n}}\n", iv).as_str(),
        "an open-ended range index needs a 'len' method returning 'usize' on 'V'",
    );
    // Controls: a view used and finished before any mutation is fine (the borrow has ended).
    h::expect_ok(
        "using a slice, then mutating, is fine",
        "fn main() i32 {\n    let mut v = Vector::<i32>::new();\n    v.push(1);\n    v.push(2);\n    let n = *v[0..2].get(1);\n    v.push(n);\n    return v.len() as i32 - 3;\n}\n",
    );
    h::expect_ok(
        "immutable iteration is fine",
        "fn main() i32 {\n    let mut v = Vector::<i32>::new();\n    v.push(1);\n    v.push(2);\n    let mut s = 0;\n    for x in v.iter() {\n        s = s + *x;\n    }\n    return s - 3;\n}\n",
    );
}

// nbug3: a closure captures its free variables by COPY into an environment that is ERASED to `dyn fn`,
// so the captured borrow cannot be recovered from the stored type. check_closure re-exposes each
// captured borrow; the store site (assignment / return / container push) ties it to the destination's
// region so a closure outliving its captured referent fails scope exit.
@test
fn closure_capture_regions() {
    h::expect_err_msg(
        "a closure capturing &local, assigned to an outer slot, is rejected",
        "fn main() i32 {\n    let seed = 1;\n    let mut slot: Box<dyn fn() i32> = || seed;\n    {\n        let local = 271;\n        let r = &local;\n        slot = || *r;\n    }\n    return slot();\n}\n",
        "borrowed value does not live long enough",
    );
    h::expect_err_msg(
        "returning a closure capturing a &local is rejected",
        "fn make() Box<dyn fn() i32> {\n    let local = 5;\n    let r = &local;\n    return || *r;\n}\n",
        "returning a value borrowing from a local",
    );
    h::expect_err_msg(
        "pushing a closure capturing a &local into an outer container is rejected",
        "fn main() i32 {\n    let mut store = Vector::<Box<dyn fn() i32>>::new();\n    {\n        let local = 9;\n        let r = &local;\n        store.push(|| *r);\n    }\n    return 0;\n}\n",
        "borrowed value does not live long enough",
    );
    // Controls: closures that do not outlive their captures still compile.
    h::expect_ok(
        "a closure capturing a ref in the same scope is fine",
        "fn main() i32 {\n    let a = 10;\n    let ra = &a;\n    let g: Box<dyn fn() i32> = || *ra;\n    return g() - 10;\n}\n",
    );
    h::expect_ok(
        "reassigning a closure capturing a ref that outlives the slot is fine",
        "fn main() i32 {\n    let outer = 40;\n    let ro = &outer;\n    let mut s: Box<dyn fn() i32> = || 0;\n    {\n        s = || *ro;\n    }\n    return s() - 40;\n}\n",
    );
    h::expect_ok(
        "a closure capturing by value into an outer slot is fine",
        "fn main() i32 {\n    let mut slot: Box<dyn fn() i32> = || 0;\n    {\n        let local = 30;\n        slot = || local;\n    }\n    return slot() - 30;\n}\n",
    );
    // A MUTATED capture (implicit &mut of a local) that escapes is rejected like an explicit &local:
    // the env holds a pointer to the local, which dies at the end of the block.
    h::expect_err_msg(
        "a closure mutating a local, pushed into an outer container, is rejected",
        "fn main() i32 {\n    let mut store = Vector::<Box<dyn fn() i32>>::new();\n    {\n        let mut n = 9;\n        store.push(fn() i32 { n += 1; return n; });\n    }\n    return 0;\n}\n",
        "borrowed value does not live long enough",
    );
    h::expect_err_msg(
        "returning a closure that mutates a local is rejected",
        "fn make() Box<dyn fn(i32) i32> {\n    let mut n = 0;\n    return fn(d: i32) i32 { n += d; return n; };\n}\nfn main() i32 { return 0; }\n",
        "returning a value borrowing from a local",
    );
    // Control: a mutated capture consumed in the same scope (never stored) is fine.
    h::expect_ok(
        "a closure mutating a local, consumed in place, is fine",
        "fn call<F: fn() i32>(f: F) i32 { return f(); }\nfn main() i32 {\n    let mut n = 5;\n    let r = call(fn() i32 { n += 1; return n; });\n    return r - 6;\n}\n",
    );
}

// A borrowed `dyn` (`&'a dyn I`) has a lifetime position like a reference: call sites honour its
// `'static`, named and elided lifetimes, and a struct field of that type must name its lifetime.
@test
fn borrowed_dyn_lifetimes() {
    h::expect_err_msg(
        "a borrowed dyn passed as a &'static dyn parameter is rejected",
        "interface Get { fn get(self: &Self) i32; }\nstruct K { pub v: i32 }\nextend K as Get { pub fn get(self: &K) i32 { return self.v; } }\nfn keep(f: &'static dyn Get, out: &mut Vector<&'static dyn Get>) { out.push(f); }\nfn main() i32 {\n    let mut v = Vector::<&'static dyn Get>::new();\n    { let k = K { v: 5 }; keep(&k, &mut v); }\n    return (*v.at(0)).get();\n}\n",
        "this value must satisfy 'static",
    );
    h::expect_err_msg(
        "a borrowed closure passed as a &'static dyn fn parameter is rejected",
        "fn keep(f: &'static dyn fn() i32, out: &mut Vector<&'static dyn fn() i32>) { out.push(f); }\nfn main() i32 {\n    let mut v = Vector::<&'static dyn fn() i32>::new();\n    { let x = 5; let c = move || x; keep(&c, &mut v); }\n    return (*v.at(0))();\n}\n",
        "this value must satisfy 'static",
    );
    h::expect_err_msg(
        "a &'a dyn argument stored under the same 'a is tied to its container",
        "interface Get { fn get(self: &Self) i32; }\nstruct K { pub v: i32 }\nextend K as Get { pub fn get(self: &K) i32 { return self.v; } }\nfn keep<'a>(f: &'a dyn Get, out: &mut Vector<&'a dyn Get>) { out.push(f); }\nfn main() i32 {\n    let mut v = Vector::<&dyn Get>::new();\n    { let k = K { v: 5 }; keep(&k, &mut v); }\n    return (*v.at(0)).get();\n}\n",
        "borrowed value does not live long enough",
    );
    h::expect_err_msg(
        "an elided &dyn return borrows from its &dyn input",
        "interface Get { fn get(self: &Self) i32; }\nstruct K { pub v: i32 }\nextend K as Get { pub fn get(self: &K) i32 { return self.v; } }\nfn pass(f: &dyn Get) &dyn Get { return f; }\nfn main() i32 {\n    let r: &dyn Get;\n    { let k = K { v: 5 }; r = pass(&k); }\n    return r.get();\n}\n",
        "borrowed value does not live long enough",
    );
    h::expect_err_msg(
        "a named &'a dyn return borrows from the input that names 'a",
        "interface Get { fn get(self: &Self) i32; }\nstruct K { pub v: i32 }\nextend K as Get { pub fn get(self: &K) i32 { return self.v; } }\nfn pick<'a>(x: &'a dyn Get, y: &dyn Get) &'a dyn Get { return x; }\nfn main() i32 {\n    let a = K { v: 1 };\n    let r: &dyn Get;\n    { let k = K { v: 5 }; r = pick(&k, &a); }\n    return r.get();\n}\n",
        "borrowed value does not live long enough",
    );
    h::expect_err_msg(
        "a container of &'static dyn holds only 'static borrows",
        "interface Get { fn get(self: &Self) i32; }\nstruct K { pub v: i32 }\nextend K as Get { pub fn get(self: &K) i32 { return self.v; } }\nfn keep(f: Vector<&'static dyn Get>, out: &mut Vector<&'static dyn Get>) { let mut g = f; out.push(*g.at(0)); }\nfn main() i32 {\n    let mut v = Vector::<&'static dyn Get>::new();\n    { let k = K { v: 5 }; let mut w = Vector::<&dyn Get>::new(); w.push(&k); keep(w, &mut v); }\n    return (*v.at(0)).get();\n}\n",
        "this value must satisfy 'static",
    );
    h::expect_err_msg(
        "a &'a dyn stored into a struct field of lifetime 'a is tied to the struct",
        "interface Get { fn get(self: &Self) i32; }\nstruct K { pub v: i32 }\nextend K as Get { pub fn get(self: &K) i32 { return self.v; } }\nstruct H<'a> { pub f: &'a dyn Get }\nfn put<'a>(h: &mut H<'a>, g: &'a dyn Get) { h.f = g; }\nfn main() i32 {\n    let k0 = K { v: 1 };\n    let mut h = H { f: &k0 };\n    { let k = K { v: 5 }; put(&mut h, &k); }\n    return h.f.get();\n}\n",
        "borrowed value does not live long enough",
    );
    h::expect_err_msg(
        "a struct field of type &dyn must name a lifetime",
        "interface Get { fn get(self: &Self) i32; }\nstruct K { pub v: i32 }\nextend K as Get { pub fn get(self: &K) i32 { return self.v; } }\nstruct H { pub f: &dyn Get }\nfn main() i32 {\n    let h: H;\n    { let k = K { v: 5 }; h = H { f: &k }; }\n    return h.f.get();\n}\n",
        "missing lifetime specifier",
    );
    h::expect_err_msg(
        "a borrowed runtime fn pointer cannot erase to &dyn fn",
        "fn one() i32 { return 1; }\nfn main() i32 { let p: fn() i32 = one; let d: &dyn fn() i32 = &p; return d(); }\n",
        "cannot erase to 'dyn fn'",
    );
    h::expect_ok(
        "borrowed dyn lifetimes that hold are accepted",
        "interface Get { fn get(self: &Self) i32; }\nstruct K { pub v: i32 }\nextend K as Get { pub fn get(self: &K) i32 { return self.v; } }\nstruct H<'a> { pub f: &'a dyn Get }\nfn shorter<'a>(h: H<'static>, x: &'a i32) H<'a> { return h; }\nfn ret<'a>(f: &'a dyn Get) &'a dyn Get { return f; }\nfn first<'a>(f: &'a dyn Get, g: &dyn Get) &'a dyn Get { return f; }\nconst KK: K = K { v: 3 };\nfn main() i32 {\n    let h = shorter(H { f: &KK }, &1);\n    let k = K { v: 4 };\n    let k2 = K { v: 5 };\n    let r: &dyn Get;\n    { let k3 = K { v: 6 }; r = first(&k, &k3); }\n    return h.f.get() + ret(&k2).get() + r.get();\n}\n",
    );
}

// Adversarial round 3. A view REBORROW (a sub-slice `s[0..2]`, a `str` sub-view `sv.trim()`) must
// INHERIT the receiver's borrow of the real container, not drop it: otherwise the sub-view outlives
// the container borrow and dangles once the intermediate view's own borrow ends. Both were
// ASan-confirmed (heap-use-after-free) before this.
@test
fn view_reborrow_inherits_container() {
    h::expect_err_msg(
        "a sub-slice held across the parent Vector's realloc is rejected",
        "fn main() i32 {\n    let mut v = Vector::<i32>::new();\n    v.push(1);\n    v.push(2);\n    v.push(3);\n    let s: []i32 = v[0..3];\n    let sub: []i32 = s[0..2];\n    for i in 0..5000 {\n        v.push(i);\n    }\n    return *sub.get(1);\n}\n",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
    h::expect_err_msg(
        "a str sub-view held across the backing String's mutation is rejected",
        "fn main() i32 {\n    let mut s = String::from_str(\"long enough to be heap allocated for sure yes ok\");\n    let sv = s.as_str();\n    let t = sv.trim();\n    s.push_byte(b'z');\n    return t.len() as i32;\n}\n",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
    // Control: a sub-slice finished before the mutation is fine.
    h::expect_ok(
        "a sub-slice used before mutating is fine",
        "fn main() i32 {\n    let mut v = Vector::<i32>::new();\n    v.push(1);\n    v.push(2);\n    v.push(3);\n    let s: []i32 = v[0..3];\n    let n = *s[0..2].get(1);\n    v.push(n);\n    return v.len() as i32 - 4;\n}\n",
    );
}

// Adversarial round 3, Family B. A borrow passed for a bare value parameter `x: T` that another
// parameter STORES through (`&mut T` or `&mut C<..T..>`) must outlive that storage's referent: the
// argument-boundary variance rule across a PLAIN FUNCTION boundary (bug6 covered only a method
// receiver). All three were ASan-confirmed (stack-use-after-scope) before this. Sound without any
// annotation because the two parameters share the callee type variable.
@test
fn stored_borrow_through_function() {
    h::expect_err_msg(
        "a &local stored into an outer Vector via a generic fn is rejected",
        "fn push_into<T>(v: &mut Vector<T>, x: T) { v.push(x); }\nfn main() i32 {\n    let mut outer = Vector::<&i32>::new();\n    {\n        let local = 5;\n        push_into(&mut outer, &local);\n    }\n    return **outer.at(0);\n}\n",
        "borrowed value does not live long enough",
    );
    h::expect_err_msg(
        "a &local stored into an outer struct field via a generic fn is rejected",
        "struct Cell<T> { pub val: T }\nfn set<T>(c: &mut Cell<T>, x: T) { c.val = x; }\nfn main() i32 {\n    let anchor = 1;\n    let mut c = Cell::<&i32> { val: &anchor };\n    {\n        let inner = 9;\n        set(&mut c, &inner);\n    }\n    return *c.val;\n}\n",
        "borrowed value does not live long enough",
    );
    h::expect_err_msg(
        "a &local stored through a &mut T slot via a generic fn is rejected",
        "fn stash<T>(dst: &mut T, src: T) { *dst = src; }\nfn main() i32 {\n    let anchor = 1;\n    let mut slot: &i32 = &anchor;\n    {\n        let inner = 9;\n        stash(&mut slot, &inner);\n    }\n    return *slot;\n}\n",
        "borrowed value does not live long enough",
    );
    // Controls: values that outlive the container, and reads, must still compile.
    h::expect_ok(
        "storing borrows that outlive the container through a generic fn is fine",
        "fn push_into<T>(v: &mut Vector<T>, x: T) { v.push(x); }\nfn main() i32 {\n    let a = 10;\n    let b = 20;\n    let mut refs = Vector::<&i32>::new();\n    push_into(&mut refs, &a);\n    push_into(&mut refs, &b);\n    return **refs.at(0) + **refs.at(1) - 30;\n}\n",
    );
    h::expect_ok(
        "a generic fn that only reads its container does not over-reject",
        "fn firstof<T>(v: &Vector<T>) usize { return v.len(); }\nfn main() i32 {\n    let x = 5;\n    let mut v = Vector::<&i32>::new();\n    v.push(&x);\n    {\n        let y = 9;\n        let n = firstof(&v);\n    }\n    return **v.at(0) - 5;\n}\n",
    );
    h::expect_ok(
        "owned values through a generic store are unconstrained",
        "fn push_into<T>(v: &mut Vector<T>, x: T) { v.push(x); }\nfn main() i32 {\n    let mut nums = Vector::<i32>::new();\n    {\n        let x = 5;\n        push_into(&mut nums, x);\n    }\n    return *nums.at(0) - 5;\n}\n",
    );
}

// fn_sig_regions / lifetime elision. A borrow stored into CALLER-VISIBLE data (reachable through a
// `&`/`&mut` parameter) escapes the callee, so it is sound only when the signature DECLARES that the
// stored value outlives the destination. Elision gives each unannotated reference its own independent
// lifetime, so an unannotated cross-parameter store is unprovable and rejected (Rust's rule): the
// region tie cannot catch these because a parameter does not die inside its own body. Writing the
// shared `<'a>` makes them compile, and the call site then enforces it. All the rejected forms below
// were ASan-confirmed (stack-use-after-scope) before this.
@test
fn fn_sig_region_store_escape() {
    // Concrete store into a parameter's reference FIELD: unannotated, so the lifetimes are unrelated.
    h::expect_err_msg(
        "storing a param borrow into a param struct's ref field needs a declared lifetime",
        "struct Slot<'a> { pub r: &'a i32 }\nfn put(s: &mut Slot, x: &i32) { s.r = x; }\nfn main() i32 {\n    let anchor = 1;\n    let mut s = Slot { r: &anchor };\n    {\n        let inner = 9;\n        put(&mut s, &inner);\n    }\n    return *s.r;\n}\n",
        "stored into caller-visible data",
    );
    // Same, through a store CALL rather than an assignment (`v.push(x)` on a parameter container).
    h::expect_err_msg(
        "pushing a param borrow into a param container needs a declared lifetime",
        "fn f(v: &mut Vector<&i32>, x: &i32) { v.push(x); }\nfn main() i32 {\n    let mut vec = Vector::<&i32>::new();\n    {\n        let short = 9;\n        f(&mut vec, &short);\n    }\n    return **vec.at(0);\n}\n",
        "stored into caller-visible data",
    );
    // Annotating the shared lifetime makes the definition legal ...
    h::expect_ok(
        "a declared shared lifetime permits the store",
        "struct Slot<'a> { pub r: &'a i32 }\nfn put<'a>(s: &mut Slot<'a>, x: &'a i32) { s.r = x; }\nfn main() i32 {\n    let a = 5;\n    let mut sl = Slot::<i32> { r: &a };\n    let b = 7;\n    put(&mut sl, &b);\n    return *sl.r - 7;\n}\n",
    );
    h::expect_ok(
        "a declared shared lifetime permits the container store",
        "fn g<'a>(v: &mut Vector<&'a i32>, x: &'a i32) { v.push(x); }\nfn main() i32 {\n    let a = 5;\n    let b = 7;\n    let mut vec = Vector::<&i32>::new();\n    g(&mut vec, &a);\n    g(&mut vec, &b);\n    return **vec.at(0) - 5;\n}\n",
    );
    // ... and the CALL SITE then enforces what the signature declared: a shorter argument is rejected.
    h::expect_err_msg(
        "an annotated API rejects an argument shorter than the container",
        "struct Slot<'a> { pub r: &'a i32 }\nfn put<'a>(s: &mut Slot<'a>, x: &'a i32) { s.r = x; }\nfn main() i32 {\n    let anchor = 1;\n    let mut sl = Slot::<i32> { r: &anchor };\n    {\n        let inner = 9;\n        put(&mut sl, &inner);\n    }\n    return *sl.r;\n}\n",
        "borrowed value does not live long enough",
    );
    // A reborrow of the parameter's own data has exactly the destination's lifetime: always fine.
    h::expect_ok(
        "a store of the container's own data is always fine",
        "struct Slot<'a> { pub r: &'a i32 }\nfn keep<'a>(s: &mut Slot<'a>) { let r = s.r; s.r = r; }\nfn main() i32 {\n    let anchor = 1;\n    let mut sl = Slot { r: &anchor };\n    keep(&mut sl);\n    return *sl.r - 1;\n}\n",
    );
}

// Re-assigning a local whose type CARRIES a borrow without being a bare reference. `let` retains such
// a borrow and the place tie covers a field/index LHS, but a plain identifier LHS matched neither, so
// the stored borrow was released at the end of the statement and its referent could die freely. Both
// forms below were ASan-confirmed (stack-use-after-scope).
//
// Making that tie work required fixing how a borrow's ROOT is chosen: a root that is itself a
// reference binding does not own the data, so leaving its scope destroys the reference, not the
// referent. Without that, borrowing through a `&T` bound from caller-owned data (the pattern all over
// the LSP JSON code) was reported as a dangling store.
@test
fn carrier_rebind_regions() {
    h::expect_err_msg(
        "assigning a struct holding a short borrow into a longer-lived local is rejected",
        "struct Ref<'a> { pub p: &'a i32 }\nfn main() i32 {\n    let anchor = 1;\n    let mut slot = Ref::<i32> { p: &anchor };\n    {\n        let inner = 9;\n        slot = Ref::<i32> { p: &inner };\n    }\n    return *slot.p;\n}\n",
        "borrowed value does not live long enough",
    );
    h::expect_err_msg(
        "assigning a borrow-carrying call result into a longer-lived local is rejected",
        "struct Ref<'a> { pub p: &'a i32 }\nfn wrap(x: &i32) Ref<i32> { return Ref::<i32> { p: x }; }\nfn main() i32 {\n    let mut out = Ref::<i32> { p: &0 };\n    {\n        let inner = 9;\n        out = wrap(&inner);\n    }\n    return *out.p;\n}\n",
        "borrowed value does not live long enough",
    );
    // Borrowing THROUGH a reference into caller-owned data: the reference dies at the arm, the data
    // does not. This is the shape the LSP JSON walker uses everywhere.
    h::expect_ok(
        "a view obtained through a reference to caller-owned data outlives that reference",
        "struct J { pub s: String }\nextend J {\n    pub fn value_str(self: &Self, key: str) str { return self.s.as_str(); }\n    pub fn value(self: &Self, key: str) Option<&J> { return Option::<&J>::None; }\n}\nfn f(req: &J) i32 {\n    let mut uri = \"\";\n    switch req.value(\"params\") {\n        Some(td) => {\n            uri = td.value_str(\"uri\");\n        },\n        None => {},\n    }\n    return uri.len() as i32;\n}\n",
    );
    h::expect_ok(
        "re-assigning with a borrow that outlives the local is fine",
        "struct Ref<'a> { pub p: &'a i32 }\nfn main() i32 {\n    let a = 1;\n    let b = 2;\n    let mut slot = Ref::<i32> { p: &a };\n    slot = Ref::<i32> { p: &b };\n    return *slot.p - 2;\n}\n",
    );
}

// A store slot reached through NESTED aggregates resolves its lifetime by mapping each aggregate's
// lifetime params through its instantiation at every hop, so `o.inner.r` with
// `o: &mut Outer<'a>` and `struct Outer<'a> { inner: Inner<'a> }` resolves to `'a`. Only a single hop
// resolved before, so every nested store was rejected however it was annotated.
@test
fn nested_slot_lifetime() {
    h::expect_ok(
        "a nested field chain resolves its slot lifetime through each instantiation",
        "struct Inner<'a> { pub r: &'a i32 }\nstruct Outer<'a> { pub inner: Inner<'a> }\nfn put<'a>(o: &mut Outer<'a>, x: &'a i32) { o.inner.r = x; }\nfn main() i32 {\n    let a = 1;\n    let mut o = Outer::<i32> { inner: Inner::<i32> { r: &a } };\n    put(&mut o, &a);\n    return *o.inner.r - 1;\n}\n",
    );
    h::expect_err_msg(
        "a nested store with unrelated lifetimes is still rejected",
        "struct Inner<'a> { pub r: &'a i32 }\nstruct Outer<'a> { pub inner: Inner<'a> }\nfn put<'a, 'b>(o: &mut Outer<'a>, x: &'b i32) { o.inner.r = x; }\nfn main() i32 {\n    let a = 1;\n    let mut o = Outer::<i32> { inner: Inner::<i32> { r: &a } };\n    put(&mut o, &a);\n    return *o.inner.r - 1;\n}\n",
        "stored into caller-visible data",
    );
    h::expect_err_msg(
        "a type holding a borrowing type must name its lifetime too",
        "struct Inner<'a> { pub r: &'a i32 }\nstruct Outer { pub inner: Inner }\nfn main() i32 {\n    return 0;\n}\n",
        "missing lifetime specifier",
    );
}

// A value parameter shares a region with a storage parameter whenever it mentions that lifetime
// ANYWHERE, not only as the annotation on an outermost reference. `src: Ref<'a>` borrows exactly as
// much as `&'a i32` does, and a local passed for it already HOLDS its borrows (bound at its `let`), so
// the container must adopt those rather than only the call's transient ones. ASan-confirmed before.
@test
fn aggregate_value_arg_regions() {
    h::expect_err_msg(
        "storing a short-lived aggregate through a longer-lived &mut is rejected",
        "struct Ref<'a> { pub p: &'a i32 }\nfn store<'a>(dst: &mut Ref<'a>, src: Ref<'a>) { *dst = src; }\nfn main() i32 {\n    let anchor = 1;\n    let mut long = Ref { p: &anchor };\n    {\n        let short = 9;\n        let s = Ref { p: &short };\n        store(&mut long, s);\n    }\n    return *long.p;\n}\n",
        "borrowed value does not live long enough",
    );
    h::expect_ok(
        "storing an aggregate that outlives the destination is fine",
        "struct Ref<'a> { pub p: &'a i32 }\nfn store<'a>(dst: &mut Ref<'a>, src: Ref<'a>) { *dst = src; }\nfn main() i32 {\n    let a = 1;\n    let b = 2;\n    let mut long = Ref { p: &a };\n    let s = Ref { p: &b };\n    store(&mut long, s);\n    return *long.p - 2;\n}\n",
    );
}

// Lifetime elision, Rust's three rules. Rule 1 is structural (every elided input position is its own
// lifetime). Rules 2 and 3 say which lifetime an elided OUTPUT takes: with exactly one input position
// it takes that one, and a `self` receiver wins over everything. When neither applies the output's
// region is unconstrained (a caller cannot tell what it borrows) so it must be written.
@test
fn lifetime_elision() {
    h::expect_err_msg(
        "two borrowing inputs cannot determine the output lifetime",
        "fn pick(a: &i32, b: &i32) &i32 { return a; }\nfn main() i32 {\n    return 0;\n}\n",
        "which input it borrows from cannot be inferred",
    );
    h::expect_ok(
        "rule 2: a single input lifetime is given to the output",
        "fn first(a: &i32) &i32 { return a; }\nfn main() i32 {\n    let x = 1;\n    return *first(&x) - 1;\n}\n",
    );
    h::expect_ok(
        "rule 3: a self receiver gives the output its lifetime",
        "struct B { pub v: i32 }\nextend B { pub fn get(self: &Self, k: &i32) &i32 { return &self.v; } }\nfn main() i32 {\n    let b = B { v: 7 };\n    let k = 1;\n    return *b.get(&k) - 7;\n}\n",
    );
    h::expect_ok(
        "naming the lifetime explicitly resolves the ambiguity",
        "fn pick<'a>(a: &'a i32, b: &i32) &'a i32 { return a; }\nfn main() i32 {\n    let x = 1;\n    let y = 2;\n    return *pick(&x, &y) - 1;\n}\n",
    );
    h::expect_ok(
        "a borrow of a global is 'static",
        "const G: i32 = 7;\nfn ok() &'static i32 { return &G; }\nfn main() i32 {\n    return *ok() - 7;\n}\n",
    );
}

// A returned slice borrows like `&T`: the same elision rules, with `[]'a T` naming its lifetime.
@test
fn slice_lifetime_elision() {
    let msg = "error: missing lifetime specifier: this return type borrows, but which input it borrows from cannot be inferred\n--> <harness>:";
    h::expect_err_msg(
        "two borrowing inputs cannot determine a slice output",
        "struct V { pub b: Vector<u8> }\nfn pick(a: &V, b: &V) []u8 { let _ = b; return a.b[0..1]; }\nfn main() i32 {\n    return 0;\n}\n",
        format("{}2:23", msg).as_str(),
    );
    h::expect_err_msg(
        "two slice inputs cannot determine a slice output",
        "fn pick(a: []u8, b: []u8) []u8 { let _ = b; return a; }\nfn main() i32 {\n    return 0;\n}\n",
        format("{}1:27", msg).as_str(),
    );
    h::expect_err_msg(
        "a slice output with no input lifetime must be named",
        "const A: [u8; 2] = [1, 2];\nfn all() []u8 { return A; }\nfn main() i32 {\n    return 0;\n}\n",
        format("{}2:10", msg).as_str(),
    );
    h::expect_err_msg(
        "a slice inside a returned aggregate elides like a reference",
        "fn pick(a: &i32, b: &i32) Option<[]u8> { let _ = a; let _ = b; return Option::<[]u8>::None; }\nfn main() i32 {\n    return 0;\n}\n",
        format("{}1:27", msg).as_str(),
    );
    h::expect_ok(
        "rule 2: a single input lifetime is given to the slice output",
        "fn tail(a: []u8) []u8 { return a[1..]; }\nfn main() i32 {\n    let v: [u8; 2] = [1, 2];\n    return tail(v)[0] as i32 - 2;\n}\n",
    );
    h::expect_ok(
        "rule 3: a self receiver gives the slice output its lifetime",
        "struct V { pub b: Vector<u8> }\nextend V { pub fn head(self: &Self, k: &i32) []u8 { let _ = k; return self.b[0..0]; } }\nfn main() i32 {\n    let v = V { b: Vector::<u8>::new() };\n    let k = 1;\n    return v.head(&k).len() as i32;\n}\n",
    );
    h::expect_ok(
        "naming the slice lifetime resolves the ambiguity",
        "fn pick<'a>(a: []'a u8, b: []u8) []'a u8 { let _ = b; return a; }\nfn main() i32 {\n    let x: [u8; 1] = [3];\n    let y: [u8; 1] = [4];\n    return pick(x, y)[0] as i32 - 3;\n}\n",
    );
    h::expect_ok(
        "a 'static slice needs no input",
        "const A: [str<'static>; 2] = [\"a\", \"b\"];\nfn all() []'static str<'static> { return A; }\nfn main() i32 {\n    return all().len() as i32 - 2;\n}\n",
    );
    h::expect_err_msg(
        "a named slice output does not borrow from an unrelated input",
        "fn pick<'a, 'b>(a: []'a u8, b: []'b u8) []'a u8 { let _ = a; return b; }\nfn main() i32 {\n    return 0;\n}\n",
        "lifetime mismatch: the returned value's lifetime is not declared to outlive the return type's lifetime",
    );
    h::expect_err_msg(
        "the result keeps only the named input borrowed",
        "fn pick<'a>(a: []'a u8, b: []u8) []'a u8 { let _ = b; return a; }\nfn main() i32 {\n    let mut x = Vector::<u8>::new();\n    let mut y = Vector::<u8>::new();\n    x.push(1);\n    y.push(2);\n    let t = pick(x[0..1], y[0..1]);\n    y.push(3);\n    x.push(4);\n    return t[0] as i32;\n}\n",
        "error: cannot borrow this value as mutable while it is already borrowed as immutable\n--> <harness>:9:5",
    );
}

// `'static` is the universal region: it outlives every other, needs no signature entry, and nothing
// else outlives it. Rust's rule, and the prerequisite for `T: 'static` bounds meaning anything.
@test
fn static_region() {
    h::expect_ok(
        "'static outlives a signature lifetime",
        "struct Slot<'a> { pub r: &'a i32 }\nfn put<'a>(s: &mut Slot<'a>, x: &'static i32) { s.r = x; }\nfn main() i32 {\n    let a = 1;\n    let s = Slot { r: &a };\n    return *s.r - 1;\n}\n",
    );
    h::expect_err_msg(
        "a signature lifetime does not outlive 'static",
        "struct Slot { pub r: &'static i32 }\nfn put<'a>(s: &mut Slot, x: &'a i32) { s.r = x; }\nconst K: i32 = 1;\nfn main() i32 {\n    let s = Slot { r: &K };\n    return *s.r - 1;\n}\n",
        "this argument's lifetime is not declared to outlive 'static",
    );
}

// `T: 'a` bounds were parsed and IGNORED, so a callee could rely on a guarantee the caller never had
// to meet. The checkable case is `T: 'static`: the argument's type must then carry no borrow, since
// nothing borrowed from a local outlives the program.
@test
fn type_outlives_bounds() {
    h::expect_err_msg(
        "passing a borrow for a T declared ': 'static' is rejected (where clause)",
        "fn keep<T>(x: T) where T: 'static { }\nfn main() i32 {\n    let a = 1;\n    keep(&a);\n    return 0;\n}\n",
        "must satisfy 'static",
    );
    h::expect_err_msg(
        "passing a borrow for a T declared ': 'static' is rejected (inline bound)",
        "fn keep<T: 'static>(x: T) { }\nfn main() i32 {\n    let a = 1;\n    keep(&a);\n    return 0;\n}\n",
        "must satisfy 'static",
    );
    h::expect_ok(
        "an owned value satisfies 'static",
        "fn keep<T>(x: T) where T: 'static { }\nfn main() i32 {\n    keep(5);\n    return 0;\n}\n",
    );
}

// A reference stored in an aggregate must NAME a lifetime the aggregate declares (or `'static`):
// Rust's "missing lifetime specifier". Without it the field's region is unrelated to anything the type
// says, so no caller can reason about how long the aggregate may be kept.
@test
fn field_lifetime_required() {
    h::expect_err_msg(
        "a reference field with no lifetime is rejected",
        "struct S { pub r: &i32 }\nfn main() i32 {\n    let a = 1;\n    let s = S { r: &a };\n    return *s.r - 1;\n}\n",
        "missing lifetime specifier",
    );
    h::expect_ok(
        "naming a declared lifetime is accepted",
        "struct S<'a> { pub r: &'a i32 }\nfn main() i32 {\n    let a = 1;\n    let s = S { r: &a };\n    return *s.r - 1;\n}\n",
    );
    h::expect_ok(
        "borrowing for 'static is accepted",
        "struct S { pub r: &'static i32 }\nfn main() i32 {\n    return 0;\n}\n",
    );
    h::expect_err_msg(
        "a reference nested in a generic argument also needs a lifetime",
        "struct S { pub v: Vector<&i32> }\nfn main() i32 {\n    return 0;\n}\n",
        "missing lifetime specifier",
    );
    // A field whose TYPE borrows (`str`, a view, any lifetime-carrying aggregate) must name the
    // lifetime it borrows for, exactly as a bare reference must: otherwise a type could hold a view of
    // data with no declared relationship to its own lifetime.
    h::expect_err_msg(
        "a view-typed field with no lifetime is rejected",
        "struct Holder { pub s: str }\nfn main() i32 {\n    return 0;\n}\n",
        "missing lifetime specifier",
    );
    h::expect_ok(
        "naming the view's lifetime is accepted",
        "struct Holder<'a> { pub s: str<'a> }\nfn main() i32 {\n    return 0;\n}\n",
    );
}

// Every lifetime position of a field names a lifetime its type declares (or `'static`): a slice like
// a reference, positions inside tuples, and the lifetime arguments of a borrowing aggregate.
@test
fn field_lifetime_positions() {
    h::expect_err_msg(
        "a slice field with no lifetime is rejected",
        "struct A { pub s: []u8 }\nfn main() i32 {\n    return 0;\n}\n",
        "error: missing lifetime specifier: a slice stored in a type must name a lifetime the type declares\n--> <harness>:1:19",
    );
    h::expect_err_msg(
        "a reference inside a tuple field needs a lifetime",
        "struct A { pub t: (i32, &u8) }\nfn main() i32 {\n    return 0;\n}\n",
        "error: missing lifetime specifier: a reference stored in a type must name a lifetime the type declares\n--> <harness>:1:25",
    );
    h::expect_err_msg(
        "a borrowing aggregate field cannot name an undeclared lifetime",
        "struct A { pub s: Slice<'b, u8> }\nfn main() i32 {\n    return 0;\n}\n",
        "error: use of undeclared lifetime name `'b`\n--> <harness>:1:25",
    );
}

// A lifetime name must be declared by an enclosing item (the function, its extend or interface, the
// type or alias) or by a `for<..>` bound; `'static` and `'_` always resolve.
@test
fn undeclared_lifetime_rejected() {
    h::expect_err_msg(
        "a function parameter and result",
        "fn f(a: &'b u8) &'b u8 { return a; }\nfn main() i32 {\n    return 0;\n}\n",
        "error: use of undeclared lifetime name `'b`\n--> <harness>:1:10",
    );
    h::expect_err_msg(
        "a method naming neither its own nor its extend's lifetimes",
        "struct S<'a> { pub r: &'a u8 }\nextend<'a> S<'a> {\n    fn f(self: &Self, x: &'d u8) &'a u8 { let _ = x; return self.r; }\n}\nfn main() i32 {\n    return 0;\n}\n",
        "error: use of undeclared lifetime name `'d`\n--> <harness>:3:27",
    );
    h::expect_err_msg(
        "an extend header",
        "struct S<'a> { pub r: &'a u8 }\nextend S<'e> {}\nfn main() i32 {\n    return 0;\n}\n",
        "error: use of undeclared lifetime name `'e`\n--> <harness>:2:10",
    );
    h::expect_err_msg(
        "a type alias",
        "type T = &'g u8;\nfn main() i32 {\n    return 0;\n}\n",
        "error: use of undeclared lifetime name `'g`\n--> <harness>:1:11",
    );
    h::expect_err_msg(
        "a where clause bound",
        "fn w<U>(u: U) where U: 'h { let _ = u; }\nfn main() i32 {\n    return 0;\n}\n",
        "error: use of undeclared lifetime name `'h`\n--> <harness>:1:24",
    );
    h::expect_err_msg(
        "a lifetime param's outlives bound",
        "fn f<'x: 'z>(a: &'x u8) { let _ = a; }\nfn main() i32 {\n    return 0;\n}\n",
        "error: use of undeclared lifetime name `'z`\n--> <harness>:1:10",
    );
    h::expect_err_msg(
        "a closure parameter annotation",
        "fn main() i32 {\n    let c = |p: &'k u8| *p;\n    let _ = c;\n    return 0;\n}\n",
        "error: use of undeclared lifetime name `'k`\n--> <harness>:2:18",
    );
    h::expect_ok(
        "declared, extend, `for<..>`, 'static and '_ lifetimes resolve",
        "struct S<'a> { pub r: &'a u8 }\nextend<'a> S<'a> {\n    fn get(self: &Self) &'a u8 { return self.r; }\n    fn m<'c>(self: &Self, x: &'c u8) &'c u8 { let _ = self; return x; }\n}\nfn st(x: &'static u8) &'static u8 { return x; }\nfn un(x: &'_ u8) &'_ u8 { return x; }\nfn hr<F>(f: F) where F: for<'q> fn(&'q u8) &'q u8 { let _ = f; }\nfn lb<'x, 'y: 'x>(a: &'x u8, b: &'y u8) { let _ = a; let _ = b; }\nconst K: u8 = 2;\nfn main() i32 {\n    let v: u8 = 1;\n    let s = S { r: &v };\n    let _ = s.get();\n    let _ = s.m(&v);\n    let _ = st(&K);\n    let _ = un(&v);\n    return 0;\n}\n",
    );
}

// Elision walks every aggregate argument position, tuples included, on both sides of a signature;
// `Self` names the lifetimes its extend declares, so it is never an elided position.
@test
fn tuple_lifetime_elision() {
    h::expect_err_msg(
        "a reference inside a returned tuple elides like a bare one",
        "fn f(a: &i32, b: &i32) Option<(i32, &i32)> { let _ = a; let _ = b; return Option::None; }\nfn main() i32 {\n    return 0;\n}\n",
        "error: missing lifetime specifier: this return type borrows, but which input it borrows from cannot be inferred\n--> <harness>:1:24",
    );
}

const ANONYMOUS_LIFETIME_IS_ELIDED_MISSING: str = "error: missing lifetime specifier: this return type borrows, but which input it borrows from cannot be inferred\n--> <harness>:";

// `'_` is an elided lifetime at every occurrence: a fresh region in an input, the elided output in the
// result (the elision rules decide it), and nothing ties two `'_` positions together.
@test
fn anonymous_lifetime_is_elided() {
    h::expect_err_msg(
        "two '_ inputs cannot determine a '_ output",
        "fn pick(a: &'_ u8, b: &'_ u8) &'_ u8 { let _ = b; return a; }\nfn main() i32 {\n    return 0;\n}\n",
        format("{}1:31", ANONYMOUS_LIFETIME_IS_ELIDED_MISSING).as_str(),
    );
    h::expect_err_msg(
        "two elided inputs cannot determine an aggregate's '_ argument",
        "struct R<'a> { pub r: &'a i32 }\nfn mk(x: &i32, y: &i32) R<'_> { let _ = y; return R { r: x }; }\nfn main() i32 {\n    return 0;\n}\n",
        format("{}2:25", ANONYMOUS_LIFETIME_IS_ELIDED_MISSING).as_str(),
    );
    h::expect_err_msg(
        "a '_ output of a self method is the receiver's region, not another '_ input's",
        "struct S { pub v: u8 }\nextend S { fn bad(self: &'_ S, b: &'_ u8) &'_ u8 { let _ = self; return b; } }\nfn main() i32 {\n    return 0;\n}\n",
        "error: lifetime mismatch: the returned value's lifetime is not declared to outlive the return type's lifetime\n--> <harness>:2:73",
    );
    h::expect_err_msg(
        "a '_ output borrows its single input at the call site",
        "fn one(a: &'_ mut u8) &'_ u8 { return a; }\nfn main() i32 {\n    let mut x = 1u8;\n    let r = one(&mut x);\n    x = 2;\n    return *r as i32;\n}\n",
        "error: cannot assign to this value while it is borrowed\n--> <harness>:5:5",
    );
}

const RETURN_LIFETIME_ELIDED_INPUTS_MSG: str = "error: lifetime mismatch: the returned value's lifetime is not declared to outlive the return type's lifetime\n--> <harness>:";

// An elided input lifetime is its own anonymous region: only `'static` outlives it, and it outlives no
// named lifetime and no other input's region. An elided output is the elision source's region.
@test
fn return_lifetime_elided_inputs() {
    h::expect_err_msg(
        "an elided reference input is not the named output lifetime",
        "fn bad<'a>(a: &'a u8, b: &u8) &'a u8 { let _ = a; return b; }\nfn main() i32 {\n    return 0;\n}\n",
        format("{}1:58", RETURN_LIFETIME_ELIDED_INPUTS_MSG).as_str(),
    );
    h::expect_err_msg(
        "an elided slice input is not the named output lifetime",
        "fn bad<'a>(a: []'a u8, b: []u8) []'a u8 { let _ = a; return b; }\nfn main() i32 {\n    return 0;\n}\n",
        format("{}1:61", RETURN_LIFETIME_ELIDED_INPUTS_MSG).as_str(),
    );
    h::expect_err_msg(
        "an elided lifetime argument is not the named output lifetime",
        "fn bad<'a>(a: str<'a>, b: str) str<'a> { let _ = a; return b; }\nfn main() i32 {\n    return 0;\n}\n",
        format("{}1:60", RETURN_LIFETIME_ELIDED_INPUTS_MSG).as_str(),
    );
    h::expect_err_msg(
        "an elided output takes the receiver's lifetime, not another input's",
        "struct S { pub v: u8 }\nextend S { pub fn get(self: &Self, b: &u8) &u8 { return b; } }\nfn main() i32 {\n    return 0;\n}\n",
        format("{}2:57", RETURN_LIFETIME_ELIDED_INPUTS_MSG).as_str(),
    );
}

const CALL_UNIVERSAL_REGIONS_MSG: str = "error: borrowed value does not live long enough: it is stored into caller-visible data whose lifetime it is not declared to outlive\n--> <harness>:";

// A call relates the caller's own parameter lifetimes (universal regions) through the callee's
// signature: a lifetime the callee's `&mut` storage pointee names is exactly the caller's lifetime at
// that position, and every argument stored under it must outlive that lifetime.
@test
fn call_universal_regions() {
    h::expect_err_msg(
        "an elided argument lifetime does not outlive the storage's",
        "fn put<'y>(v: &mut Vector<&'y i32>, e: &'y i32) { v.push(e); }\nfn fill<'x>(w: &mut Vector<&'x i32>, a: &i32) { put(w, a); }\nfn main() i32 {\n    return 0;\n}\n",
        format("{}2:56", CALL_UNIVERSAL_REGIONS_MSG).as_str(),
    );
    h::expect_err_msg(
        "an unrelated named argument lifetime does not outlive the storage's",
        "fn put<'y>(v: &mut Vector<&'y i32>, e: &'y i32) { v.push(e); }\nfn fill<'x, 'z>(w: &mut Vector<&'x i32>, a: &'z i32) { put(w, a); }\nfn main() i32 {\n    return 0;\n}\n",
        format("{}2:63", CALL_UNIVERSAL_REGIONS_MSG).as_str(),
    );
    h::expect_err_msg(
        "the stored lifetime is matched by position, not by the argument's outer reference",
        "fn put<'y>(v: &mut Vector<&'y i32>, e: &&'y i32) { v.push(*e); }\nfn fill<'x>(w: &mut Vector<&'x i32>, a: &&i32) { put(w, a); }\nfn main() i32 {\n    return 0;\n}\n",
        format("{}2:57", CALL_UNIVERSAL_REGIONS_MSG).as_str(),
    );
}

const UNIVERSAL_REGION_FLOW_STORE: str = "error: borrowed value does not live long enough: it is stored into caller-visible data whose lifetime it is not declared to outlive\n--> <harness>:";
const UNIVERSAL_REGION_FLOW_RET: str = "error: lifetime mismatch: the returned value's lifetime is not declared to outlive the return type's lifetime\n--> <harness>:";

// A parameter's regions flow through the body like NLL's outlives constraints (through local copies,
// field reads, reborrows and reassignments) into the return slots and the storage the parameters
// reach. Each arrival must outlive the slot's region by the declared bounds, the bounds the
// signature's references imply, or `'static`. A field read takes the regions the field's declared
// type names, so a two-lifetime aggregate keeps its lifetimes apart.
@test
fn universal_region_flow() {
    h::expect_err_msg(
        "a parameter's field stored under an unrelated lifetime",
        "struct H<'z> { pub r: &'z i32 }\nfn put<'y>(v: &mut Vector<&'y i32>, e: &'y i32) { v.push(e); }\nfn fill<'x, 'z>(w: &mut Vector<&'x i32>, s: &H<'z>) {\n    put(w, s.r);\n}\nfn main() i32 {\n    return 0;\n}\n",
        format("{}4:5", UNIVERSAL_REGION_FLOW_STORE).as_str(),
    );
    h::expect_err_msg(
        "a local copy of a parameter stored under an unrelated lifetime",
        "fn put<'y>(v: &mut Vector<&'y i32>, e: &'y i32) { v.push(e); }\nfn fill<'x, 'z>(w: &mut Vector<&'x i32>, a: &'z i32) {\n    let b = a;\n    put(w, b);\n}\nfn main() i32 {\n    return 0;\n}\n",
        format("{}4:5", UNIVERSAL_REGION_FLOW_STORE).as_str(),
    );
    h::expect_err_msg(
        "a local copy of a parameter returned under an unrelated lifetime",
        "fn f<'a, 'b>(a: &'a i32, b: &'b i32) &'a i32 {\n    let _ = a;\n    let c = b;\n    return c;\n}\nfn main() i32 {\n    return 0;\n}\n",
        format("{}4:5", UNIVERSAL_REGION_FLOW_RET).as_str(),
    );
    h::expect_err_msg(
        "a parameter's field returned under an unrelated lifetime",
        "struct H<'z> { pub r: &'z i32 }\nfn f<'a, 'z>(a: &'a i32, s: &H<'z>) &'a i32 {\n    let _ = a;\n    return s.r;\n}\nfn main() i32 {\n    return 0;\n}\n",
        format("{}4:5", UNIVERSAL_REGION_FLOW_RET).as_str(),
    );
    h::expect_err_msg(
        "a reassigned local holds both values' regions",
        "fn f<'a, 'b>(a: &'a i32, b: &'b i32) &'a i32 {\n    let mut r = a;\n    r = b;\n    return r;\n}\nfn main() i32 {\n    return 0;\n}\n",
        format("{}4:5", UNIVERSAL_REGION_FLOW_RET).as_str(),
    );
    h::expect_err_msg(
        "an assignment through a reborrow of a parameter",
        "struct Slot<'c> { pub r: &'c i32 }\nfn put<'a, 'c>(s: &mut Slot<'c>, x: &'a i32) {\n    let t = &mut *s;\n    t.r = x;\n}\nfn main() i32 {\n    return 0;\n}\n",
        format("{}4:5", UNIVERSAL_REGION_FLOW_STORE).as_str(),
    );
    h::expect_err_msg(
        "the other field of a two-lifetime parameter",
        "struct P<'a, 'b> { pub x: &'a i32, pub y: &'b i32 }\nfn second<'a, 'b>(p: P<'a, 'b>) &'a i32 {\n    return p.y;\n}\nfn main() i32 {\n    return 0;\n}\n",
        format("{}3:5", UNIVERSAL_REGION_FLOW_RET).as_str(),
    );
    h::expect_err_msg(
        "an assignment into the other field of a two-lifetime parameter",
        "struct P<'a, 'b> { pub x: &'a i32, pub y: &'b i32 }\nfn put<'a, 'b>(p: &mut P<'a, 'b>, v: &'b i32) {\n    p.x = v;\n}\nfn main() i32 {\n    return 0;\n}\n",
        format("{}3:5", UNIVERSAL_REGION_FLOW_STORE).as_str(),
    );
}

// A parameter naming `'static` keeps its argument's borrows for the whole program: a borrow of frame
// storage, or a region the caller does not declare `'static`, is rejected; a constant's or a static's
// borrow is accepted.
@test
fn static_parameter_borrows() {
    h::expect_err_msg(
        "a local's borrow passed as `&'static`",
        "fn keep(r: &'static u8) { let _ = r; }\nfn main() i32 {\n    let x = 1u8;\n    keep(&x);\n    return 0;\n}\n",
        "error: borrowed value does not live long enough: this value must satisfy 'static\n--> <harness>:4:10",
    );
    h::expect_err_msg(
        "a parameter's region passed as `&'static`",
        "fn keep(r: &'static u8) { let _ = r; }\nfn pass<'a>(r: &'a u8) {\n    keep(r);\n}\nfn main() i32 {\n    return 0;\n}\n",
        "error: lifetime mismatch: this argument's lifetime is not declared to outlive 'static\n--> <harness>:3:5",
    );
    h::expect_err_msg(
        "a local's borrow behind a `'static` position",
        "fn keep(v: &Vector<&'static u8>) { let _ = v; }\nfn main() i32 {\n    let a = 1u8;\n    let mut v = Vector::<&u8>::new();\n    v.push(&a);\n    keep(&v);\n    return 0;\n}\n",
        "error: borrowed value does not live long enough: this value must satisfy 'static\n--> <harness>:5:12",
    );
}

// A loan is in scope at a block's first point only through the block's entry row: a write there
// conflicts with the previous iteration's loan when it is still wanted, not when the body re-points
// the reference first, and a loan the entry block issues later is not in scope before its issue.
@test
fn loan_scope_at_block_entry() {
    h::expect_err_msg(
        "a write at the loop body's first point under the previous iteration's loan",
        "fn main() i32 {\n    let mut x = 1;\n    let mut y = 2;\n    let mut r = &mut y;\n    let mut i = 0;\n    while i < 3 {\n        x += 1;\n        *r += 1;\n        r = &mut x;\n        i += 1;\n    }\n    return x;\n}\n",
        "error: cannot assign to this value while it is borrowed\n--> <harness>:7:9",
    );
    h::expect_err_msg(
        "a write after the entry block's loan",
        "fn f(p: &mut i32) i32 {\n    let r = &*p;\n    *p = 1;\n    return *r;\n}\nfn main() i32 {\n    let mut x = 0;\n    return f(&mut x) - 1;\n}\n",
        "error: cannot assign to this value while it is borrowed\n--> <harness>:3:5",
    );
}

// An array coerced to a slice view is borrowed by the view like `&a` (`&mut a` for `[]mut`): the array
// must outlive the view and may not be written, moved or viewed mutably while the view lives. A
// literal's array lives to the end of its block. A view never moves the array.
@test
fn array_slice_view_borrows() {
    h::expect_err_msg(
        "a view of an array that dies before the view",
        "fn main() i32 {\n    let s: []u8;\n    {\n        let x = [7u8, 9];\n        s = x;\n    }\n    return s[0] as i32;\n}\n",
        "error: borrowed value does not live long enough: it is destroyed at the end of this block while a reference to it is still stored\n--> <harness>:5:13",
    );
    h::expect_err_msg(
        "a write to a viewed array",
        "fn main() i32 {\n    let mut a = [1u8, 2];\n    let s: []u8 = a;\n    a[0] = 5;\n    return s[0] as i32;\n}\n",
        "error: cannot assign to this value while it is borrowed\n--> <harness>:4:5",
    );
    h::expect_err_msg(
        "a move of a viewed array",
        "fn main() i32 {\n    let v = [String::from(\"a\")];\n    let s: []String = v;\n    let w = v;\n    return (s.len() + w[0].len()) as i32;\n}\n",
        "error: cannot move this value while it is borrowed\n--> <harness>:4:5",
    );
    h::expect_err_msg(
        "a view of a literal that dies with its block",
        "fn main() i32 {\n    let s: []u8;\n    {\n        let a = 5u8;\n        s = [a, 9u8];\n    }\n    return s[0] as i32;\n}\n",
        "error: borrowed value does not live long enough: it is destroyed at the end of this block while a reference to it is still stored\n--> <harness>:5:13",
    );
    h::expect_err_msg(
        "a returned view of a local literal",
        "fn f() []'static u8 {\n    return [1u8, 2];\n}\nfn main() i32 {\n    return f()[0] as i32;\n}\n",
        "error: returning a value borrowing from a local, which does not outlive the call\n--> <harness>:2:12",
    );
    h::expect_err_msg(
        "a shared view while a mutable view lives",
        "fn main() i32 {\n    let mut a = [1u8, 2];\n    let m: []mut u8 = a;\n    let s: []u8 = a;\n    m[0] = 3;\n    return s[0] as i32;\n}\n",
        "error: cannot borrow this value as immutable while it is already borrowed as mutable\n--> <harness>:4:19",
    );
    h::expect_err_msg(
        "a view stored in a struct that outlives the array",
        "struct W<'a> { pub d: []'a u8 }\nfn main() i32 {\n    let w: W;\n    {\n        let a = [4u8];\n        w = W { d: a };\n    }\n    return w.d[0] as i32;\n}\n",
        "error: borrowed value does not live long enough: it is destroyed at the end of this block while a reference to it is still stored\n--> <harness>:6:20",
    );
}

// The occurrences of `needle` in `s`.
const fn occurrences(s: str, needle: str) usize {
    let mut n: usize = 0;
    let mut at: usize = 0;
    while at < s.len() {
        let k = s.slice(at, s.len()).find(needle);
        if k < 0 {
            break;
        }
        n += 1;
        at += k as usize + needle.len();
    }
    return n;
}

// In the C of the function that `def` opens in `code`, the lowering keeps the storage of the arm
// temporaries outside the arms: `arrays` arrays and `literals` struct literals (declarations that
// start with `lit`, none when it is empty) declare before the first branch, and no arm declares
// one. The C block of an arm ends with the arm: a declaration there would leave the views dangling.
fn expect_arm_storage(label: str, code: str, def: str, arrays: usize, lit: str, literals: usize) {
    let f = h::c_fn(code, def);
    let at = f.find("if (");
    assert(at >= 0, label);
    let head = f.slice(0, at as usize);
    let body = f.slice(at as usize, f.len());
    let lits = lit.len() == 0 || occurrences(head, lit) == literals && !body.contains(lit);
    let ok = occurrences(head, "];\n") == arrays && !body.contains("] = {") && lits;
    if !ok {
        eprintln("{}: {}", label, f);
    }
    assert(ok, label);
}

// The value of an `if` or `switch` arm that borrows a temporary of the arm (an array viewed as a
// slice, the operand of `&`) keeps it to the end of the block around the expression, as the temporary
// of the same value written in place of the expression would live; a local of the arm dies with the
// arm. Lowering: each arm temporary declares outside the arm, and its drop follows the last read
// through the value. The programs run in `arm_value_programs`.
@test
fn arm_values_borrow_temporaries() {
    h::expect_err_msg(
        "a view of an arm's local",
        "fn first(xs: []u8) u8 { return xs[0]; }\nfn main() i32 {\n    let k = 1;\n    return first(if k > 0 {\n        let a = [7u8];\n        a\n    } else {\n        [8u8]\n    }) as i32;\n}\n",
        "error: borrowed value does not live long enough: it is destroyed at the end of this block while a reference to it is still stored\n--> <harness>:6:9",
    );
    let v = h::compile_c_user(ARM_VIEWS);
    assert(v.ok(), "the views compile");
    let vc = unsafe str::from_cstr(v.code);
    expect_arm_storage("each arm's array", vc, "int32_t __sc_user_main(Vector__str args) {\n", 6, "", 0);
    let o = h::compile_c_user(ARM_OWNED);
    assert(o.ok(), "the owning arms compile");
    let oc = unsafe str::from_cstr(o.code);
    expect_arm_storage("the owning arrays and struct literals", oc, "size_t early(size_t k) {\n", 2, "  Named _", 2);
    expect_arm_storage("the switch arms' arrays", oc, "int32_t __sc_user_main(Vector__str args) {\n", 3, "", 0);
    let e = h::c_fn(oc, "size_t early(size_t k) {\n");
    let read_s = e.find("lens(s)");
    let read_r = e.find("name_len(");
    assert(read_s >= 0 && e.find("String__free(") > read_s, "the arrays drop after the read through `s`");
    assert(read_r >= 0 && e.find("Named__free__d(") > read_r, "the struct literals drop after the read through `r`");
}

// A `&'static` receiver taken by implicit autoref borrows the receiver for the whole program: a local
// is rejected, a constant or a `&'static` reference is accepted.
@test
fn static_receiver_autoref() {
    h::expect_err_msg(
        "a local's implicit autoref for a `&'static` receiver",
        "struct S { pub v: i32 }\nextend S {\n    pub fn k(self: &'static Self) i32 { return self.v; }\n}\nfn main() i32 {\n    let s = S { v: 3 };\n    return s.k();\n}\n",
        "error: borrowed value does not live long enough: this value must satisfy 'static\n--> <harness>:7:12",
    );
}

// A body local of a struct or tuple type keeps its members' regions apart, and a value built or copied
// member by member reaches a struct slot member by member. A member written twice holds both values'
// regions (a local's type has one region per position, as in Rust).
@test
fn local_member_regions() {
    h::expect_err_msg(
        "the other member of a local tuple",
        "fn f<'a, 'b>(a: &'a i32, b: &'b i32) &'a i32 {\n    let t = (a, b);\n    return t.1;\n}\nfn main() i32 {\n    return 0;\n}\n",
        "error: lifetime mismatch: the returned value's lifetime is not declared to outlive the return type's lifetime\n--> <harness>:3:5",
    );
    h::expect_err_msg(
        "the other binding of a destructured tuple",
        "fn f<'a, 'b>(a: &'a i32, b: &'b i32) &'a i32 {\n    let (_x, y) = (a, b);\n    return y;\n}\nfn main() i32 {\n    return 0;\n}\n",
        "error: lifetime mismatch: the returned value's lifetime is not declared to outlive the return type's lifetime\n--> <harness>:3:5",
    );
    h::expect_err_msg(
        "a local struct with swapped members returned",
        "struct P<'a, 'b> { pub x: &'a i32, pub y: &'b i32 }\nfn f<'a, 'b>(a: &'a i32, b: &'b i32) P<'a, 'b> {\n    let p = P { x: b, y: a };\n    return p;\n}\nfn main() i32 {\n    return 0;\n}\n",
        "error: lifetime mismatch: the returned value's lifetime is not declared to outlive the return type's lifetime\n--> <harness>:4:5",
    );
    h::expect_err_msg(
        "a local struct with swapped members stored through a parameter",
        "struct P<'a, 'b> { pub x: &'a i32, pub y: &'b i32 }\nfn f<'a, 'b>(p: &mut P<'a, 'b>, a: &'a i32, b: &'b i32) {\n    let q = P { x: b, y: a };\n    *p = q;\n}\nfn main() i32 {\n    return 0;\n}\n",
        "error: borrowed value does not live long enough: it is stored into caller-visible data whose lifetime it is not declared to outlive\n--> <harness>:4:5",
    );
    h::expect_err_msg(
        "a member written with another region",
        "fn f<'a, 'b>(a: &'a i32, b: &'b i32) &'a i32 {\n    let mut t = (a, a);\n    t.0 = b;\n    return t.0;\n}\nfn main() i32 {\n    return 0;\n}\n",
        "error: lifetime mismatch: the returned value's lifetime is not declared to outlive the return type's lifetime\n--> <harness>:4:5",
    );
    h::expect_err_msg(
        "the other member of a copied local struct",
        "struct P<'a, 'b> { pub x: &'a i32, pub y: &'b i32 }\nfn f<'a, 'b>(a: &'a i32, b: &'b i32) &'b i32 {\n    let p = P { x: a, y: b };\n    let q = p;\n    return q.x;\n}\nfn main() i32 {\n    return 0;\n}\n",
        "error: lifetime mismatch: the returned value's lifetime is not declared to outlive the return type's lifetime\n--> <harness>:5:5",
    );
}

// A call reads `Self` in the callee's signature as its extend's target type, lifetimes included: a
// `Self` result, a `&mut Self` store target and a `Self` argument tie to the extend's lifetimes. An
// element read from a slice parameter has the element type's lifetimes.
@test
fn self_in_callee_signature() {
    h::expect_err_msg(
        "a `Self` result borrowing a dead local",
        "struct W<'a> { pub r: &'a i32 }\nextend<'a> W<'a> {\n    pub fn new(r: &'a i32) Self { return W { r: r }; }\n    pub fn put(self: &mut Self, x: &'a i32) { self.r = x; }\n    pub fn get(self: &Self) &'a i32 { return self.r; }\n    pub fn same(self: &Self, o: Self) Self { let _ = self; return o; }\n}\nfn main() i32 {\n    let w: W;\n    {\n        let x = 5;\n        w = W::new(&x);\n    }\n    return *w.r;\n}\n",
        "error: borrowed value does not live long enough: it is destroyed at the end of this block while a reference to it is still stored\n--> <harness>:12:20",
    );
    h::expect_err_msg(
        "a store through `&mut Self` of a dead local's borrow",
        "struct W<'a> { pub r: &'a i32 }\nextend<'a> W<'a> {\n    pub fn new(r: &'a i32) Self { return W { r: r }; }\n    pub fn put(self: &mut Self, x: &'a i32) { self.r = x; }\n    pub fn get(self: &Self) &'a i32 { return self.r; }\n    pub fn same(self: &Self, o: Self) Self { let _ = self; return o; }\n}\nfn main() i32 {\n    let y = 1;\n    let mut w = W::new(&y);\n    {\n        let x = 5;\n        w.put(&x);\n    }\n    return *w.get();\n}\n",
        "error: borrowed value does not live long enough: it is destroyed at the end of this block while a reference to it is still stored\n--> <harness>:13:15",
    );
    h::expect_err_msg(
        "a `Self` argument returned as `Self`",
        "struct W<'a> { pub r: &'a i32 }\nextend<'a> W<'a> {\n    pub fn new(r: &'a i32) Self { return W { r: r }; }\n    pub fn put(self: &mut Self, x: &'a i32) { self.r = x; }\n    pub fn get(self: &Self) &'a i32 { return self.r; }\n    pub fn same(self: &Self, o: Self) Self { let _ = self; return o; }\n}\nfn main() i32 {\n    let y = 1;\n    let w = W::new(&y);\n    let v: W;\n    {\n        let x = 5;\n        v = w.same(W::new(&x));\n    }\n    return *v.r;\n}\n",
        "error: borrowed value does not live long enough: it is destroyed at the end of this block while a reference to it is still stored\n--> <harness>:14:27",
    );
    h::expect_err_msg(
        "a slice element whose lifetime is elided stored through `&mut Self`",
        "struct Pool<'a> { pub v: Vector<str<'a>> }\nextend<'a> Pool<'a> {\n    pub fn txt(self: &mut Self, s: str<'a>) { self.v.push(s); }\n}\nfn f<'a>(p: &mut Pool<'a>, args: []str) {\n    p.txt(args[0]);\n}\nfn main() i32 {\n    return 0;\n}\n",
        "error: borrowed value does not live long enough: it is stored into caller-visible data whose lifetime it is not declared to outlive\n--> <harness>:6:5",
    );
}

// The region solver's outlives closure. Declared outlives edges (`<'a: 'b>` bounds and `where 'a: 'b`)
// are seeded into a constraint graph and queried TRANSITIVELY, so `'a: 'b, 'b: 'c` proves `'a: 'c`.
// The previous one-hop scan rejected that. A signature with no edge at all must still be rejected.
@test
fn region_outlives_transitive() {
    h::expect_ok(
        "transitive outlives ('a: 'b, 'b: 'c) permits a store at 'c",
        "struct Slot<'c> { pub r: &'c i32 }\nfn put<'a, 'b, 'c>(s: &mut Slot<'c>, x: &'a i32) where 'a: 'b, 'b: 'c { s.r = x; }\nfn main() i32 {\n    let a = 1;\n    let mut s = Slot::<i32> { r: &a };\n    put(&mut s, &a);\n    return *s.r - 1;\n}\n",
    );
    h::expect_ok(
        "a direct 'a: 'c edge permits the store",
        "struct Slot<'c> { pub r: &'c i32 }\nfn put<'a, 'c>(s: &mut Slot<'c>, x: &'a i32) where 'a: 'c { s.r = x; }\nfn main() i32 {\n    let a = 1;\n    let mut s = Slot::<i32> { r: &a };\n    put(&mut s, &a);\n    return *s.r - 1;\n}\n",
    );
    h::expect_err_msg(
        "no declared relationship between the lifetimes is still rejected",
        "struct Slot<'c> { pub r: &'c i32 }\nfn put<'a, 'c>(s: &mut Slot<'c>, x: &'a i32) { s.r = x; }\nfn main() i32 {\n    let a = 1;\n    let mut s = Slot::<i32> { r: &a };\n    put(&mut s, &a);\n    return *s.r - 1;\n}\n",
        "stored into caller-visible data",
    );
}

// A call follows the outlives bounds the callee declares (`'b: 'a`) as it follows a shared lifetime
// name, and the bounds its parameter types imply (`S<'x>` of `struct S<'a: 'static>` makes 'x 'static):
// a store, a returned borrow, or a `'static` requirement the bound licenses binds the caller too.
@test
fn call_site_outlives_bounds() {
    h::expect_err_msg(
        "a 'b: 'a store through a &mut argument",
        "fn put<'a, 'b: 'a>(x: &mut &'a i32, y: &'b i32) { *x = y; }\nconst K: i32 = 0;\nfn main() i32 {\n    let mut out: &i32 = &K;\n    {\n        let l = Box::<i32>::new(52);\n        put(&mut out, &*l);\n    }\n    return *out;\n}\n",
        "destroyed at the end of this block while a reference to it is still stored",
    );
    h::expect_err_msg(
        "a 'b: 'a return",
        "fn pass<'a, 'b: 'a>(x: &'b i32) &'a i32 { return x; }\nfn main() i32 {\n    let r: &i32;\n    {\n        let l = Box::<i32>::new(52);\n        r = pass(&*l);\n    }\n    return *r;\n}\n",
        "destroyed at the end of this block while a reference to it is still stored",
    );
    h::expect_err_msg(
        "a tie through a tuple parameter",
        "fn put<'a>(x: &mut &'a i32, y: (&'a i32, i32)) { *x = y.0; }\nconst K: i32 = 0;\nfn main() i32 {\n    let mut out: &i32 = &K;\n    {\n        let l = Box::<i32>::new(52);\n        put(&mut out, (&*l, 1));\n    }\n    return *out;\n}\n",
        "destroyed at the end of this block while a reference to it is still stored",
    );
    h::expect_err_msg(
        "a lifetime parameter bounded by 'static",
        "fn keep<'a: 'static>(x: &'a i32) { let _ = x; }\nfn main() i32 {\n    let l = Box::<i32>::new(52);\n    keep(&*l);\n    return 0;\n}\n",
        "this value must satisfy 'static",
    );
    h::expect_err_msg(
        "'static implied by a parameter's struct type",
        "struct S<'a: 'static> { pub r: &'a i32 }\nfn set<'x>(s: &mut S<'x>, v: &'x i32) { s.r = v; }\nconst K: i32 = 0;\nfn main() i32 {\n    let mut s = S { r: &K };\n    let l = Box::<i32>::new(52);\n    set(&mut s, &*l);\n    return *s.r;\n}\n",
        "this value must satisfy 'static",
    );
    h::expect_ok(
        "a 'b: 'a store whose argument outlives the target",
        "fn put<'a, 'b: 'a>(x: &mut &'a i32, y: &'b i32) { *x = y; }\nconst K: i32 = 0;\nfn main() i32 {\n    let l = Box::<i32>::new(52);\n    let mut out: &i32 = &K;\n    put(&mut out, &*l);\n    return *out - 52;\n}\n",
    );
}

// A struct's own bounds bind every value of it (rust-lang/rust#164250). `T: 'static` makes an argument
// that holds a borrow ill-formed, as for a function's argument. A member whose type names `'static`, or
// a lifetime the struct bounds by it, takes only `'static` borrows, at construction and at any later
// store. A member naming a lifetime the struct declares to outlive another (`'b: 'a`) may be stored on
// through the struct's references (its `Free` may do so), so it must outlive what they reach.
@test
fn struct_outlives_bounds() {
    h::expect_err_msg(
        "a borrow for T: 'static",
        "struct Q<T: 'static> { pub v: T }\nfn main() i32 {\n    let a = 1;\n    let q = Q::<&i32> { v: &a };\n    return *q.v - 1;\n}\n",
        "does not satisfy bound ''static'",
    );
    h::expect_err_msg(
        "a borrow for T: 'static, inferred by a tuple-struct constructor",
        "struct Q<T: 'static>(Option<T>);\nfn main() i32 {\n    let l = 1;\n    let q = Q(Option::<&i32>::Some(&l));\n    let _ = q;\n    return 0;\n}\n",
        "does not satisfy bound ''static'",
    );
    h::expect_err_msg(
        "an unbounded type parameter for T: 'static",
        "struct Q<T: 'static> { pub v: T }\nfn wrap<U>(u: U) Q<U> { return Q { v: u }; }\nfn main() i32 {\n    return wrap(1).v - 1;\n}\n",
        "does not satisfy bound ''static'",
    );
    h::expect_ok(
        "owned values and 'static-bounded parameters for T: 'static",
        "struct Q<T: 'static> { pub v: T }\nfn wrap<U: 'static>(u: U) Q<U> { return Q { v: u }; }\nfn main() i32 {\n    let q = Q { v: 5 };\n    return q.v + wrap(1).v - 6;\n}\n",
    );
    h::expect_err_msg(
        "a later store into a member of a 'a: 'static struct",
        "struct Q<'a: 'static>(Option<&'a String>);\nfn main() i32 {\n    let l = String::from_str(\"abc\");\n    let mut q = Q(Option::<&String>::None);\n    q.0 = Option::<&String>::Some(&l);\n    return 0;\n}\n",
        "this value must satisfy 'static",
    );
    // A member that nests a parameter (`[T; N]`, `[V<T, R>; C]`) takes the instance's argument: with a
    // Copy argument the aggregate is Copy in a generic body too.
    h::expect_ok(
        "an aggregate whose members nest a Copy argument is Copy in a generic body",
        "struct V<T, const N: usize> { pub v: [T; N] }\nstruct M<T, const C: usize, const R: usize> { pub c: [V<T, R>; C] }\nfn f<T: Copy, const N: usize>(t: T) [V<T, N>; 2] {\n    return [V::<T, N> { v: [t; N] }; 2];\n}\nfn g<T: Copy>(m: M<T, 2, 3>) [M<T, 2, 3>; 2] {\n    let k = m;\n    return [m, k];\n}\nfn main() i32 {\n    return f::<i32, 3>(1)[1].v[2] - 1;\n}\n",
    );
    h::expect_err_msg(
        "an aggregate whose member nests an owning argument still owns",
        "struct V<T, const N: usize> { pub v: [T; N] }\nfn f<T, const N: usize>(t: V<T, N>) [V<T, N>; 2] {\n    return [t; 2];\n}\nfn main() i32 {\n    return 0;\n}\n",
        "an array repeat needs a value that can be copied; this one owns resources",
    );
    h::expect_err_msg(
        "a local borrow in a 'static field",
        "struct S { pub r: &'static i32 }\nfn main() i32 {\n    let a = 1;\n    let s = S { r: &a };\n    return *s.r - 1;\n}\n",
        "this value must satisfy 'static",
    );
    h::expect_err_msg(
        "a 'b: 'a member stored later, then on through the struct's reference",
        "struct M<'a, 'b: 'a, 'c>(&'c mut str<'a>, str<'b>);\nextend<'a, 'b: 'a, 'c> M<'a, 'b, 'c> as Free {\n    fn free(self: &mut Self) { *self.0 = self.1; }\n}\nfn main() i32 {\n    let mut out = \"rarw\";\n    {\n        let l = String::from_str(\"some cool string\");\n        let mut q = M(&mut out, \"\");\n        q.1 = l.as_str();\n    }\n    return out.len() as i32;\n}\n",
        "destroyed at the end of this block while a reference to it is still stored",
    );
    h::expect_err_msg(
        "a 'b: 'a member given at construction",
        "struct M<'a, 'b: 'a, 'c>(&'c mut str<'a>, str<'b>);\nextend<'a, 'b: 'a, 'c> M<'a, 'b, 'c> as Free {\n    fn free(self: &mut Self) { *self.0 = self.1; }\n}\nfn main() i32 {\n    let mut out = \"rarw\";\n    {\n        let l = String::from_str(\"some cool string\");\n        let q = M(&mut out, l.as_str());\n    }\n    return out.len() as i32;\n}\n",
        "destroyed at the end of this block while a reference to it is still stored",
    );
    h::expect_ok(
        "a 'b: 'a member that outlives the target",
        "struct M<'a, 'b: 'a, 'c>(&'c mut str<'a>, str<'b>);\nextend<'a, 'b: 'a, 'c> M<'a, 'b, 'c> as Free {\n    fn free(self: &mut Self) { *self.0 = self.1; }\n}\nfn main() i32 {\n    let l = String::from_str(\"some cool string\");\n    let mut out = \"rarw\";\n    {\n        let q = M(&mut out, l.as_str());\n    }\n    return out.len() as i32 - 16;\n}\n",
    );
    h::expect_err_msg(
        "a store through a member's &mut without the bound",
        "struct M<'a, 'b, 'c>(&'c mut str<'a>, str<'b>);\nextend<'a, 'b, 'c> M<'a, 'b, 'c> as Free {\n    fn free(self: &mut Self) { *self.0 = self.1; }\n}\nfn main() i32 {\n    return 0;\n}\n",
        "stored into caller-visible data",
    );
    h::expect_err_msg(
        "a store through a named field's &mut",
        "struct P<'a, 'b> { pub x: &'a mut &'a i32, pub y: &'b i32 }\nfn h<'a, 'b>(p: &mut P<'a, 'b>) { *p.x = p.y; }\nfn main() i32 {\n    return 0;\n}\n",
        "stored into caller-visible data",
    );
}

// A function type's lifetimes are part of it, as in Rust: a function value converts to a function
// type only when each lifetime it needs (`'static`, or one shared by several positions) is one the
// type gives those positions, and a call through the type follows them: a `'static` position takes
// only `'static` borrows, an argument sharing a lifetime with what a `&mut` argument points at is
// stored there, and the result borrows from the arguments its lifetime names. A lifetime fixed
// outside the type (the enclosing item's) is stored through the callee value; a closure parameter's
// lifetimes work the same way, and an unannotated closure parameter goes into no capture.
@test
fn function_type_lifetimes() {
    h::expect_err_msg(
        "a type path's lifetime argument naming 'static in a function type",
        "struct P<'a> { pub r: &'a i32 }\nfn keep(p: P<'static>) i32 { return *p.r; }\nfn main() i32 { let f: fn(P<'static>) i32 = keep; let x = 5; return f(P { r: &x }); }\n",
        "this value must satisfy 'static",
    );
    h::expect_err_msg(
        "a type path's lifetime argument tying positions in a function type",
        "struct P<'a> { pub r: &'a i32 }\nfn put<'a>(x: &'a i32, out: &mut P<'a>) { out.r = x; }\nconst G: i32 = 1;\nfn main() i32 {\n    let f: for<'a> fn(&'a i32, &mut P<'a>) = put;\n    let mut o = P { r: &G };\n    { let x = 5; f(&x, &mut o); }\n    return *o.r;\n}\n",
        "borrowed value does not live long enough",
    );
    h::expect_ok(
        "a type path's lifetime argument naming the result's lifetime",
        "struct P<'a> { pub r: &'a i32 }\nfn get<'a>(p: P<'a>) &'a i32 { return p.r; }\nfn main() i32 { let f: for<'a> fn(P<'a>) &'a i32 = get; let x = 5; return *f(P { r: &x }); }\n",
    );
    h::expect_err_msg(
        "an elided str result borrows from the str argument",
        "fn first(s: str) str { return s.slice(0, 1); }\nfn main() i32 {\n    let f: fn(str) str = first;\n    let r: str;\n    { let o = String::from_str(\"hello\"); r = f(o.as_str()); }\n    return r.len() as i32;\n}\n",
        "borrowed value does not live long enough",
    );
    h::expect_err_msg(
        "an alias's lifetime argument in a function type",
        "type R<'a> = &'a i32;\nfn keep(x: &'static i32) i32 { return *x; }\nfn main() i32 { let f: fn(R<'static>) i32 = keep; let x = 5; return f(&x); }\n",
        "this value must satisfy 'static",
    );
    h::expect_ok(
        "an alias's type argument in a function type",
        "type Pair<T> = (T, T);\nfn take<'a>(p: (&'a i32, &'a i32)) &'a i32 { return p.0; }\nfn main() i32 { let f: for<'a> fn(Pair<&'a i32>) &'a i32 = take; let x = 5; return *f((&x, &x)); }\n",
    );
    h::expect_err_msg(
        "a call through a type fixing the enclosing lifetime with a local",
        "fn put<'a>(f: fn(&'a i32), x: &'a i32) { let l = 1; f(&l); }\nfn main() i32 { return 0; }\n",
        "stored into caller-visible data",
    );
    h::expect_ok(
        "a call through a type fixing the enclosing lifetime with that lifetime",
        "fn rd(x: &i32) { let _ = *x; }\nfn put<'a>(f: fn(&'a i32), x: &'a i32) { f(x); }\nfn main() i32 { let x = 1; put(rd, &x); return 0; }\n",
    );
    h::expect_err_msg(
        "a call through a type fixing the enclosing lifetime with another lifetime",
        "fn put<'a, 'b>(f: fn(&'a i32), x: &'b i32) { f(x); }\nfn main() i32 { return 0; }\n",
        "stored into caller-visible data",
    );
    h::expect_err_msg(
        "a call through a copy of a value fixing the enclosing lifetime",
        "fn put<'a>(f: fn(&'a i32), x: &'a i32) { let g = f; let l = 1; g(&l); }\nfn main() i32 { return 0; }\n",
        "stored into caller-visible data",
    );
    h::expect_err_msg(
        "a call through a field fixing its struct's lifetime with a local",
        "struct S<'a> { pub f: fn(&'a i32) }\nfn call<'a>(s: &S<'a>) { let l = 2; (s.f)(&l); }\nfn main() i32 { return 0; }\n",
        "stored into caller-visible data",
    );
    h::expect_err_msg(
        "a call through a local annotated with the enclosing lifetime",
        "fn rd(x: &i32) { let _ = *x; }\nfn put<'a>(x: &'a i32) { let g: fn(&'a i32) = rd; let l = 1; g(&l); g(x); }\nfn main() i32 { return 0; }\n",
        "stored into caller-visible data",
    );
    h::expect_err_msg(
        "a closure parameter naming 'static takes only 'static borrows",
        "fn main() i32 { let c = |x: &'static i32| *x; let l = 1; return c(&l); }\n",
        "this value must satisfy 'static",
    );
    h::expect_ok(
        "a closure parameter naming 'static",
        "const G: i32 = 4;\nfn main() i32 { let c = |x: &'static i32| *x; return c(&G); }\n",
    );
    h::expect_ok(
        "a closure parameter naming the enclosing lifetime stored into a capture",
        "fn run<'a>(v: &mut Vector<&'a i32>, x: &'a i32) {\n    let mut c = |y: &'a i32| { v.push(y); };\n    c(x);\n}\nfn main() i32 { let x = 3; let mut v = Vector::<&i32>::new(); run(&mut v, &x); return *v[0] - 3; }\n",
    );
    h::expect_err_msg(
        "a call of a closure storing its argument into a capture with a local",
        "fn run<'a>(v: &mut Vector<&'a i32>) {\n    let mut c = |y: &'a i32| { v.push(y); };\n    let l = 1;\n    c(&l);\n}\nfn main() i32 { return 0; }\n",
        "stored into caller-visible data",
    );
    h::expect_ok(
        "a closure tying two parameters to the enclosing lifetime",
        "fn run<'a>(x: &'a i32, o: &mut &'a i32) {\n    let c = |p: &'a i32, out: &mut &'a i32| { *out = p; };\n    c(x, o);\n}\nfn main() i32 { let x = 1; let y = 2; let mut o = &y; run(&x, &mut o); return *o - 1; }\n",
    );
    h::expect_err_msg(
        "a call of a closure tying two parameters with a local",
        "fn run<'a>(o: &mut &'a i32) {\n    let c = |p: &'a i32, out: &mut &'a i32| { *out = p; };\n    let l = 1;\n    c(&l, o);\n}\nfn main() i32 { return 0; }\n",
        "stored into caller-visible data",
    );
    h::expect_err_msg(
        "a closure storing an annotated parameter into an unrelated one",
        "fn run<'a>(x: &'a i32) {\n    let c = |p: &'a i32, out: &mut &i32| { *out = p; };\n    let _ = c;\n}\nfn main() i32 { return 0; }\n",
        "a closure argument is stored where it must outlive the closure",
    );
    h::expect_err_msg(
        "a closure fixing the enclosing lifetime as a dyn fn that does not",
        "fn run<'a>(x: &'a i32) {\n    let c = |y: &'a i32| { let _ = y; };\n    let d: &dyn fn(&i32) = &c;\n}\nfn main() i32 { return 0; }\n",
        "the lifetimes of this closure do not fit",
    );
    h::expect_ok(
        "a closure fixing the enclosing lifetime as a dyn fn that does",
        "fn run<'a>(x: &'a i32) {\n    let c = |y: &'a i32| { let _ = y; };\n    let d: &dyn fn(&'a i32) = &c;\n    d(x);\n}\nfn main() i32 { let x = 1; run(&x); return 0; }\n",
    );
    h::expect_ok(
        "a for<'a> function type ties its positions",
        "const G: i32 = 1;\nfn leak<'a>(x: &'a i32, out: &mut &'a i32) { *out = x; }\nstruct S { pub f: for<'a> fn(&'a i32, &mut &'a i32) }\nfn main() i32 {\n    let s = S { f: leak };\n    let mut o: &i32 = &G;\n    let x = 2;\n    (s.f)(&x, &mut o);\n    return *o;\n}\n",
    );
    h::expect_err_msg(
        "a call through a for<'a> tying type stores the argument",
        "const G: i32 = 1;\nfn leak<'a>(x: &'a i32, out: &mut &'a i32) { *out = x; }\nfn main() i32 {\n    let f: for<'a> fn(&'a i32, &mut &'a i32) = leak;\n    let mut o: &i32 = &G;\n    { let x = 5; f(&x, &mut o); }\n    return *o;\n}\n",
        "borrowed value does not live long enough",
    );
    h::expect_ok(
        "a for<'a> type equal to the elided one",
        "fn id(x: &i32) &i32 { return x; }\nfn main() i32 { let f: for<'a> fn(&'a i32) &'a i32 = id; let x = 3; return *f(&x); }\n",
    );
    h::expect_err_msg(
        "a function needing 'static as a type taking any lifetime",
        "fn keep(s: &'static i32) { let _ = s; }\nfn main() i32 {\n    let f: fn(&i32) = keep;\n    let _ = f;\n    return 0;\n}\n",
        "the lifetimes of function 'keep' do not fit 'fn(&i32)'",
    );
    h::expect_err_msg(
        "a store between parameters as a type that does not tie them",
        "fn put<'a>(x: &mut &'a i32, y: &'a i32) { *x = y; }\nfn main() i32 {\n    let f: fn(&mut &i32, &i32) = put;\n    let _ = f;\n    return 0;\n}\n",
        "the lifetimes of function 'put' do not fit",
    );
    h::expect_err_msg(
        "a generic store between parameters as a type that does not tie them",
        "fn put<T>(x: &mut T, y: T) { *x = y; }\nfn main() i32 {\n    let f: fn(&mut &i32, &i32) = put::<&i32>;\n    let _ = f;\n    return 0;\n}\n",
        "do not fit 'fn(&mut &i32, &i32)'",
    );
    h::expect_ok(
        "a type parameter bound to a value without borrows",
        "fn put<T>(x: &mut T, y: T) { *x = y; }\nfn main() i32 {\n    let f: fn(&mut i32, i32) = put::<i32>;\n    let mut a = 0;\n    f(&mut a, 3);\n    return a - 3;\n}\n",
    );
    h::expect_ok(
        "a function needing 'static as a type naming 'static",
        "const G: i32 = 4;\nfn rd(x: &'static i32) i32 { return *x; }\nfn main() i32 { let f: fn(&'static i32) i32 = rd; return f(&G); }\n",
    );
    h::expect_err_msg(
        "a call through a 'static parameter type with a local",
        "fn rd(x: &'static i32) i32 { return *x; }\nfn main() i32 { let f: fn(&'static i32) i32 = rd; let x = 5; return f(&x); }\n",
        "this value must satisfy 'static",
    );
    h::expect_err_msg(
        "a 'static parameter type widened to any lifetime",
        "fn wrap(f: fn(&'static i32) i32) fn(&i32) i32 { return f; }\nfn rd(x: &i32) i32 { return *x; }\nfn main() i32 { let x = 5; return wrap(rd)(&x); }\n",
        "the lifetimes of 'fn(&'static i32) i32' do not fit 'fn(&i32) i32'",
    );
    h::expect_ok(
        "a type taking any lifetime narrowed to 'static",
        "const G: i32 = 3;\nfn narrow(f: fn(&i32) i32) fn(&'static i32) i32 { return f; }\nfn rd(x: &i32) i32 { return *x; }\nfn main() i32 { return narrow(rd)(&G); }\n",
    );
    h::expect_ok(
        "a store between parameters as a type that ties them",
        "const G: i32 = 1;\nfn leak<'a>(x: &'a i32, out: &mut &'a i32) { *out = x; }\nfn put<'a>(f: fn(&'a i32, &mut &'a i32), x: &'a i32, o: &mut &'a i32) { f(x, o); }\nfn main() i32 { let mut o: &i32 = &G; let x = 2; put(leak, &x, &mut o); return *o; }\n",
    );
    h::expect_err_msg(
        "a call through a tying type stores the argument",
        "const G: i32 = 1;\nfn leak<'a>(x: &'a i32, out: &mut &'a i32) { *out = x; }\nfn run<'a>(g: &'a i32) i32 {\n    let f: fn(&'a i32, &mut &'a i32) = leak;\n    let mut o: &i32 = &G;\n    { let x = 5; f(&x, &mut o); }\n    return *o;\n}\nfn main() i32 { let g = 1; return run(&g); }\n",
        "borrowed value does not live long enough",
    );
    h::expect_ok(
        "a result tied to one named parameter borrows from it alone",
        "fn first<'a>(x: &'a i32, y: &i32) &'a i32 { return x; }\nfn use_it<'a>(f: fn(&'a i32, &i32) &'a i32, x: &'a i32) &'a i32 { let y = 1; return f(x, &y); }\nfn main() i32 { let x = 8; return *use_it(first, &x); }\n",
    );
    h::expect_err_msg(
        "a result from another parameter than the type names",
        "fn second<'b>(x: &i32, y: &'b i32) &'b i32 { return y; }\nfn run<'a>(g: &'a i32) i32 { let f: fn(&'a i32, &i32) &'a i32 = second; return 0; }\nfn main() i32 { let g = 1; return run(&g); }\n",
        "the lifetimes of function 'second' do not fit",
    );
    h::expect_err_msg(
        "an elided result with two inputs",
        "fn main() i32 { let f: Option<fn(&i32, &i32) &i32> = Option::None; return 0; }\n",
        "missing lifetime specifier: this function type's result borrows",
    );
    h::expect_err_msg(
        "an elided result with no input",
        "fn main() i32 { let f: Option<fn() &i32> = Option::None; return 0; }\n",
        "missing lifetime specifier: this function type's result borrows",
    );
    h::expect_ok(
        "a 'static result",
        "const G: i32 = 6;\nfn g() &'static i32 { return &G; }\nfn main() i32 { let f: fn() &'static i32 = g; let r: &'static i32 = f(); return *r; }\n",
    );
    h::expect_ok(
        "a generic function value keeps its 'static parameter",
        "const G: i32 = 2;\nfn rd<T>(x: &'static T) T where T: Copy { return *x; }\nfn main() i32 { let f = rd::<i32>; return f(&G); }\n",
    );
    h::expect_err_msg(
        "a call through a generic function value needing 'static",
        "fn rd<T>(x: &'static T) T where T: Copy { return *x; }\nfn main() i32 { let f = rd::<i32>; let x = 1; return f(&x); }\n",
        "this value must satisfy 'static",
    );
    h::expect_err_msg(
        "a call through a local holding a function needing 'static",
        "fn rd(x: &'static i32) i32 { return *x; }\nfn main() i32 { let g = rd; let x = 1; return g(&x); }\n",
        "this value must satisfy 'static",
    );
    h::expect_err_msg(
        "a call through a generic tying type stores the argument",
        "fn push<T>(v: &mut Vector<T>, x: T) { v.push(x); }\nfn run<'a>(g: &'a i32) i32 {\n    let f: fn(&mut Vector<&'a i32>, &'a i32) = push::<&i32>;\n    let mut v = Vector::<&i32>::new();\n    { let x = 3; f(&mut v, &x); }\n    return **v.at(0);\n}\nfn main() i32 { let g = 1; return run(&g); }\n",
        "borrowed value does not live long enough",
    );
    h::expect_err_msg(
        "a call through a 'static dyn fn parameter with a local",
        "fn main() i32 {\n    let c = |x: &i32| *x;\n    let d: &dyn fn(&'static i32) i32 = &c;\n    let y = 5;\n    return d(&y);\n}\n",
        "this value must satisfy 'static",
    );
    h::expect_ok(
        "a generic bound naming 'static takes a function needing it",
        "const G: i32 = 3;\nfn call<F: fn(&'static i32) i32>(f: F) i32 { return f(&G); }\nfn rd(x: &'static i32) i32 { return *x; }\nfn main() i32 { return call(rd); }\n",
    );
    h::expect_err_msg(
        "a call through a generic bound naming 'static with a local",
        "fn call<F: fn(&'static i32) i32>(f: F) i32 { let x = 1; return f(&x); }\nfn main() i32 { return 0; }\n",
        "this value must satisfy 'static",
    );
    h::expect_err_msg(
        "a closure argument stored into a capture",
        "const K: i32 = 0;\nfn main() i32 {\n    let mut out: &i32 = &K;\n    let mut c = |x: &i32| { out = x; };\n    let l = 5;\n    c(&l);\n    return *out;\n}\n",
        "a closure argument is stored where it must outlive the closure",
    );
    h::expect_ok(
        "a closure reading its argument into a capture's value",
        "fn main() i32 {\n    let a = 5;\n    let mut sum = 0;\n    let mut d = |x: &i32| { sum += *x; };\n    d(&a);\n    return sum - 5;\n}\n",
    );
    h::expect_ok(
        "calls through references to dyn fn values and function pointers",
        "fn one() i32 { return 1; }\nfn main() i32 {\n    let mut v = Vector::<Box<dyn fn() i32>>::new();\n    let k = 4;\n    let b: Box<dyn fn() i32> = move || k;\n    v.push(b);\n    let p: fn() i32 = one;\n    let rp = &p;\n    let rrp = &rp;\n    let c = || 2;\n    let d: &dyn fn() i32 = &c;\n    let rd = &d;\n    return v.at(0)() + rp() + rrp() + rd() - 8;\n}\n",
    );
    h::expect_err_msg(
        "a capturing closure as a function pointer",
        "fn main() i32 { let x = 5; let r = &x; let f: fn() i32 = || *r; return f(); }\n",
        "a capturing closure is not a function pointer 'fn() i32'",
    );
    h::expect_err_msg(
        "a closure returning a reference to its capture",
        "fn main() i32 {\n    let r: &i32;\n    { let x = 5; let c = || &x; r = c(); }\n    return *r;\n}\n",
        "returning a pointer/reference to a closure capture",
    );
    h::expect_err_msg(
        "a borrowed function pointer erased to &dyn fn",
        "fn one() i32 { return 1; }\nfn main() i32 { let p: fn() i32 = one; let d: &dyn fn() i32 = &p; return d(); }\n",
        "a runtime 'fn(..)' pointer cannot erase to 'dyn fn'",
    );
    h::expect_ok(
        "a covariant struct's lifetime in a function type",
        "struct P<'a> { pub v: &'a i32 }\nfn tk<'a>(p: P<'a>, x: &'a i32) i32 { return *p.v + *x; }\nfn main() i32 { let g: fn(P, &i32) i32 = tk; let x = 1; return g(P { v: &x }, &x) - 2; }\n",
    );
    h::expect_err_msg(
        "a struct invariant through a *mut field in a function type",
        "struct C<'a> { pub p: *mut &'a i32 }\nfn tk<'a>(c: C<'a>, x: &'a i32) { unsafe { *c.p = x; } }\nfn main() i32 { let g: fn(C, &i32) = tk; return 0; }\n",
        "the lifetimes of function 'tk' do not fit 'fn(C, &i32)'",
    );
    h::expect_err_msg(
        "a contravariant struct's lifetime in a function type",
        "struct K<'a> { pub f: fn(&'a i32) }\nfn tk<'a>(k: K<'a>, x: &'a i32) { (k.f)(x); }\nfn main() i32 { let g: fn(K, &i32) = tk; return 0; }\n",
        "the lifetimes of function 'tk' do not fit 'fn(K, &i32)'",
    );
    h::expect_err_msg(
        "a type path's lifetime argument in a rendered function type",
        "struct P<'a> { pub v: &'a i32 }\nfn tk(p: P, x: &i32) { let _ = *x; let _ = p; }\nfn main() i32 { let f: fn(P<'static>, &i32) = tk; let g: fn(P, &i32) = f; return 0; }\n",
        "the lifetimes of 'fn(P<'static>, &i32)' do not fit 'fn(P, &i32)'",
    );
    h::expect_err_msg(
        "a function type naming the enclosing lifetime in a message",
        "fn conv<'a>(f: fn(&'a i32)) fn(&i32) { return f; }\nfn main() i32 { return 0; }\n",
        "the lifetimes of 'fn(&'a i32)' do not fit 'fn(&i32)'",
    );
    h::expect_ok(
        "a function type with nine lifetimes from outside it, called",
        "fn take<'a, 'b, 'c, 'd, 'e, 'f, 'g, 'h, 'i>(f: fn(&'a i32, &'b i32, &'c i32, &'d i32, &'e i32, &'f i32, &'g i32, &'h i32, &'i i32), pa: &'a i32, pb: &'b i32, pc: &'c i32, pd: &'d i32, pe: &'e i32, pf: &'f i32, pg: &'g i32, ph: &'h i32, pi: &'i i32) {\n    f(pa, pb, pc, pd, pe, pf, pg, ph, pi);\n}\nfn main() i32 { return 0; }\n",
    );
    h::expect_err_msg(
        "a function type with nine lifetimes from outside it, called with a local",
        "fn take<'a, 'b, 'c, 'd, 'e, 'f, 'g, 'h, 'i>(f: fn(&'a i32, &'b i32, &'c i32, &'d i32, &'e i32, &'f i32, &'g i32, &'h i32, &'i i32), pa: &'a i32, pb: &'b i32, pc: &'c i32, pd: &'d i32, pe: &'e i32, pf: &'f i32, pg: &'g i32, ph: &'h i32, pi: &'i i32) {\n    let l = 1;\n    f(pa, pb, pc, pd, pe, pf, pg, &l, pi);\n}\nfn main() i32 { return 0; }\n",
        "borrowed value does not live long enough",
    );
    h::expect_err_msg(
        "a function type with sixteen positions keeps each result's lifetime",
        "fn pick<'a, 'b, 'c, 'd, 'e, 'f, 'g, 'h>(pa: &'a i32, pb: &'b i32, pc: &'c i32, pd: &'d i32, pe: &'e i32, pf: &'f i32, pg: &'g i32, ph: &'h i32, qa: &'a i32, qb: &'b i32, qc: &'c i32, qd: &'d i32, qe: &'e i32, qf: &'f i32, qg: &'g i32, qh: &'h i32) &'h i32 { return qh; }\nfn main() i32 {\n    let f: for<'a, 'b, 'c, 'd, 'e, 'f, 'g, 'h> fn(&'a i32, &'b i32, &'c i32, &'d i32, &'e i32, &'f i32, &'g i32, &'h i32, &'a i32, &'b i32, &'c i32, &'d i32, &'e i32, &'f i32, &'g i32, &'h i32) &'h i32 = pick;\n    let x = 7;\n    let r: &i32;\n    {\n        let y = 1;\n        r = f(&y, &y, &y, &y, &y, &y, &y, &x, &y, &y, &y, &y, &y, &y, &y, &y);\n    }\n    return *r - 7;\n}\n",
        "borrowed value does not live long enough",
    );
    h::expect_err_msg(
        "a function with nine lifetimes converted to a type that relates them otherwise",
        "fn pick<'a, 'b, 'c, 'd, 'e, 'f, 'g, 'h, 'i>(pa: &'a i32, pb: &'b i32, pc: &'c i32, pd: &'d i32, pe: &'e i32, pf: &'f i32, pg: &'g i32, ph: &'h i32, pi: &'i i32) &'a i32 { return pa; }\nfn main() i32 {\n    let f: for<'a, 'b, 'c, 'd, 'e, 'f, 'g, 'h, 'i> fn(&'a i32, &'b i32, &'c i32, &'d i32, &'e i32, &'f i32, &'g i32, &'h i32, &'i i32) &'i i32 = pick;\n    return 0;\n}\n",
        "the lifetimes of function 'pick' do not fit",
    );
    h::expect_err_msg(
        "a function value tying two lifetimes fixed outside the type it converts to",
        "fn ret_a<'x>(a: &'x i32, b: &i32) &'x i32 { return a; }\nfn run<'a, 'b>(g: fn(fn(&'a i32, &'b i32) &'b i32)) { g(ret_a); }\nfn main() i32 { return 0; }\n",
        "the lifetimes of function 'ret_a' do not fit",
    );
    h::expect_ok(
        "a function value tying two lifetimes fixed outside the type, as the declaration relates them",
        "fn ret_a<'x>(a: &'x i32, b: &i32) &'x i32 { return a; }\nfn run<'a: 'b, 'b>(g: fn(fn(&'a i32, &'b i32) &'b i32)) { g(ret_a); }\nfn id<'x>(a: &'x i32) &'x i32 { return a; }\nfn ok<'a, 'b>(pa: &'a i32) where 'a: 'b { let f: fn(&'a i32) &'b i32 = id; let _ = f(pa); }\nfn ret<'a: 'b, 'b>() fn(&'a i32) &'b i32 { return id; }\nfn main() i32 { return 0; }\n",
    );
    h::expect_ok(
        "a function value tying two lifetimes the written context names and the declaration relates",
        "fn id<'x>(a: &'x i32) &'x i32 { return a; }\nstruct S<'a, 'b> { pub f: fn(&'a i32) &'b i32 }\nstruct W<'p, 'q> { pub s: S<'p, 'q> }\nstruct G<T> { pub g: T }\nstruct H<T> { pub t: T }\nextend<T> H<T> {\n    pub fn put(self: &mut H<T>, x: T) { self.t = x; }\n}\nenum E<'a, 'b> { V(fn(&'a i32) &'b i32), N }\nfn ok1<'a: 'b, 'b>() S<'a, 'b> { return S { f: id }; }\nfn ok2<'a: 'b, 'b>() W<'a, 'b> { return W { s: S { f: id } }; }\nfn ok3<'a: 'b, 'b>() Option<fn(&'a i32) &'b i32> { return Option::<fn(&'a i32) &'b i32>::Some(id); }\nfn ok4<'a: 'b, 'b>() E<'a, 'b> { return E::V(id); }\nfn ok5<'a: 'b, 'b>() { let t: (fn(&'a i32) &'b i32, i32) = (id, 1); let _ = t; }\nfn ok6<'a: 'b, 'b>() [fn(&'a i32) &'b i32; 2] { return [id, id]; }\nfn ok7<'a: 'b, 'b>(s: &mut S<'a, 'b>) { s.f = id; }\nfn ok8<'a: 'b, 'b>() { let s = S::<'a, 'b> { f: id }; let _ = s; }\nfn ok9<'a: 'b, 'b>() G<fn(&'a i32) &'b i32> { return G { g: id }; }\nfn ok10<'a: 'b, 'b>(h: &mut H<fn(&'a i32) &'b i32>) { h.put(id); }\nfn ok11<'a: 'b, 'b>(v: &mut Vector<fn(&'a i32) &'b i32>) { v.push(id); }\nfn ok12<'a: 'b, 'b>() Box<S<'a, 'b>> { return Box::new(S { f: id }); }\nfn ok13<'a: 'b, 'b>(o: &mut Option<fn(&'a i32) &'b i32>) { *o = Option::<fn(&'a i32) &'b i32>::Some(id); }\nfn main() i32 { return 0; }\n",
    );
    h::expect_err_msg(
        "a struct literal's field tying two lifetimes its function does not relate",
        "fn id<'x>(a: &'x i32) &'x i32 { return a; }\nstruct S<'a, 'b> { pub f: fn(&'a i32) &'b i32 }\nfn bad<'a, 'b>() S<'a, 'b> { return S { f: id }; }\nfn main() i32 { return 0; }\n",
        "the lifetimes of function 'id' do not fit",
    );
    h::expect_err_msg(
        "a variant's payload tying two lifetimes its function does not relate",
        "fn id<'x>(a: &'x i32) &'x i32 { return a; }\nenum E<'a, 'b> { V(fn(&'a i32) &'b i32), N }\nfn bad<'a, 'b>() E<'a, 'b> { return E::V(id); }\nfn main() i32 { return 0; }\n",
        "the lifetimes of function 'id' do not fit",
    );
    h::expect_err_msg(
        "a field assignment tying two lifetimes its function does not relate",
        "fn id<'x>(a: &'x i32) &'x i32 { return a; }\nstruct S<'a, 'b> { pub f: fn(&'a i32) &'b i32 }\nfn bad<'a, 'b>(s: &mut S<'a, 'b>) { s.f = id; }\nfn main() i32 { return 0; }\n",
        "the lifetimes of function 'id' do not fit",
    );
    h::expect_err_msg(
        "a generic method's argument tying two lifetimes its function does not relate",
        "fn id<'x>(a: &'x i32) &'x i32 { return a; }\nfn bad<'a, 'b>(v: &mut Vector<fn(&'a i32) &'b i32>) { v.push(id); }\nfn main() i32 { return 0; }\n",
        "the lifetimes of function 'id' do not fit",
    );
    h::expect_err_msg(
        "a field of an elided instance tying two of its lifetimes",
        "fn id<'x>(a: &'x i32) &'x i32 { return a; }\nstruct S<'a, 'b> { pub f: fn(&'a i32) &'b i32 }\nfn bad(s: &mut S) { s.f = id; }\nfn main() i32 { return 0; }\n",
        "the lifetimes of function 'id' do not fit",
    );
    h::expect_ok(
        "an unannotated local's literal takes the lifetimes its later uses' written types give",
        "fn id<'x>(a: &'x i32) &'x i32 { return a; }\nstruct S<'a, 'b> { pub f: fn(&'a i32) &'b i32 }\nstruct W<'p, 'q> { pub s: S<'p, 'q> }\nfn ok1<'a: 'b, 'b>() S<'a, 'b> { let s = S { f: id }; return s; }\nfn ok2<'a: 'b, 'b>() fn(&'a i32) &'b i32 { let s = S { f: id }; return s.f; }\nfn ok3<'a: 'b, 'b>() fn(&'a i32) &'b i32 { let s = S { f: id }; let g = s.f; return g; }\nfn ok4<'a: 'b, 'b>() W<'a, 'b> { let w = W { s: S { f: id } }; return w; }\nfn ok5<'a, 'b>(x: &'a i32) i32 { let s = S { f: id }; return *(s.f)(x); }\nfn ok6<'a, 'b>(g: fn(&'a i32) &'b i32) fn(&'a i32) &'b i32 { let s = S { f: g }; return s.f; }\nfn ok7<'a: 'b, 'b>(t: &mut S<'a, 'b>) { let s = S { f: id }; *t = s; }\nfn main() i32 { return 0; }\n",
    );
    h::expect_ok(
        "a function value returned with its lifetimes swapped, as the declaration relates them",
        "fn swap<'p, 'q: 'p>(f: fn(&'p i32) &'q i32) fn(&'q i32) &'p i32 { return f; }\nfn main() i32 { return 0; }\n",
    );
    h::expect_err_msg(
        "an unannotated local's literal returned as a type its function does not relate",
        "fn id<'x>(a: &'x i32) &'x i32 { return a; }\nstruct S<'a, 'b> { pub f: fn(&'a i32) &'b i32 }\nfn bad<'a, 'b>() S<'a, 'b> { let s = S { f: id }; return s; }\nfn main() i32 { return 0; }\n",
        "mismatched types",
    );
    h::expect_err_msg(
        "an unannotated local's field returned as a type its function does not relate",
        "fn id<'x>(a: &'x i32) &'x i32 { return a; }\nstruct S<'a, 'b> { pub f: fn(&'a i32) &'b i32 }\nfn bad<'a, 'b>() fn(&'a i32) &'b i32 { let s = S { f: id }; let g = s.f; return g; }\nfn main() i32 { return 0; }\n",
        "do not fit 'fn(&'a i32) &'b i32'",
    );
    h::expect_err_msg(
        "an unannotated local swapping the lifetimes of the function it holds",
        "struct S<'a, 'b> { pub f: fn(&'a i32) &'b i32 }\nfn bad<'p, 'q>(g: fn(&'p i32) &'q i32) S<'q, 'p> { let s = S { f: g }; return s; }\nfn main() i32 { return 0; }\n",
        "mismatched types",
    );
    h::expect_err_msg(
        "an unannotated local stored where no written type names its lifetimes",
        "fn id<'x>(a: &'x i32) &'x i32 { return a; }\nstruct S<'a, 'b> { pub f: fn(&'a i32) &'b i32 }\nfn bad(t: &mut S) { let s = S { f: id }; *t = s; }\nfn main() i32 { return 0; }\n",
        "mismatched types",
    );
    h::expect_err_msg(
        "a function value returned with its lifetimes swapped",
        "fn swap<'p, 'q>(f: fn(&'p i32) &'q i32) fn(&'q i32) &'p i32 { return f; }\nfn main() i32 { return 0; }\n",
        "the lifetimes of 'fn(&'p i32) &'q i32' do not fit 'fn(&'q i32) &'p i32'",
    );
    h::expect_err_msg(
        "a field's function value returned with its lifetimes swapped",
        "struct S<'p, 'q> { pub f: fn(&'p i32) &'q i32 }\nfn swap<'p, 'q>(s: S<'p, 'q>) fn(&'q i32) &'p i32 { return s.f; }\nfn main() i32 { return 0; }\n",
        "do not fit 'fn(&'q i32) &'p i32'",
    );
    h::expect_err_msg(
        "a boxed function value returned with its lifetimes swapped",
        "fn swap<'p, 'q>(f: Box<dyn fn(&'p i32) &'q i32>) Box<dyn fn(&'q i32) &'p i32> { return f; }\nfn main() i32 { return 0; }\n",
        "mismatched types",
    );
    h::expect_err_msg(
        "a long type in a message is not cut",
        "fn pick<'a, 'b, 'c, 'd, 'e, 'f, 'g, 'h, 'i>(pa: &'a i32, pb: &'b i32, pc: &'c i32, pd: &'d i32, pe: &'e i32, pf: &'f i32, pg: &'g i32, ph: &'h i32, pi: &'i i32) &'a i32 { return pa; }\nfn main() i32 {\n    let b: Box<dyn for<'a, 'b, 'c, 'd, 'e, 'f, 'g, 'h, 'i> fn(&'a i32, &'b i32, &'c i32, &'d i32, &'e i32, &'f i32, &'g i32, &'h i32, &'i i32) &'i i32> = Box::new(pick);\n    return 0;\n}\n",
        "&'h i32, &'i i32) &'a i32, Global>'",
    );
    h::expect_err_msg(
        "a let's function type tying two lifetimes its function does not relate",
        "fn id<'x>(a: &'x i32) &'x i32 { return a; }\nfn bad<'a, 'b>(pa: &'a i32) { let f: fn(&'a i32) &'b i32 = id; }\nfn main() i32 { return 0; }\n",
        "the lifetimes of function 'id' do not fit 'fn(&'a i32) &'b i32'",
    );
    h::expect_err_msg(
        "a returned function tying two lifetimes its function does not relate",
        "fn id<'x>(a: &'x i32) &'x i32 { return a; }\nfn bad<'a, 'b>() fn(&'a i32) &'b i32 { return id; }\nfn main() i32 { return 0; }\n",
        "the lifetimes of function 'id' do not fit 'fn(&'a i32) &'b i32'",
    );
    h::expect_err_msg(
        "an assigned function tying two lifetimes its function does not relate",
        "fn id<'x>(a: &'x i32) &'x i32 { return a; }\nfn bad<'a, 'b>(g: fn(&'a i32) &'b i32) { let mut f: fn(&'a i32) &'b i32 = g; f = id; }\nfn main() i32 { return 0; }\n",
        "the lifetimes of function 'id' do not fit 'fn(&'a i32) &'b i32'",
    );
    h::expect_err_msg(
        "a local of a function's own type given a function whose result borrows another parameter",
        "fn first<'a>(a: &'a i32, b: &i32, c: &i32) &'a i32 { return a; }\nfn last<'p>(a: &i32, b: &i32, p: &'p i32) &'p i32 { return p; }\nfn main() i32 {\n    let x = 5;\n    let mut f = first;\n    f = last;\n    let r: &i32;\n    {\n        let y = 6;\n        r = f(&x, &x, &y);\n    }\n    return *r;\n}\n",
        "mismatched types",
    );
    h::expect_ok(
        "a called closure naming eight lifetimes from outside it",
        "fn put<'a, 'b, 'c, 'd, 'e, 'f, 'g, 'h>(a: &'a i32, b: &'b i32, c: &'c i32, d: &'d i32, e: &'e i32, f: &'f i32, g: &'g i32, h: &'h i32) i32 {\n    let k = |p: &'a i32, q: &'b i32, r: &'c i32, s: &'d i32, t: &'e i32, u: &'f i32, v: &'g i32, w: &'h i32| *p + *q + *r + *s + *t + *u + *v + *w;\n    return k(a, b, c, d, e, f, g, h);\n}\nfn main() i32 { let x = 1; return put(&x, &x, &x, &x, &x, &x, &x, &x) - 8; }\n",
    );
    h::expect_ok(
        "a nested function type taking the value's lifetime gets a more general one",
        "fn tk<'a>(x: &'a i32, b: Box<dyn fn(&'a i32)>) &'a i32 { b(x); return x; }\nconst G: i32 = 4;\nfn main() i32 {\n    let g: fn(&'static i32, Box<dyn fn(&i32)>) &i32 = tk;\n    let b: Box<dyn fn(&i32)> = |x: &i32| { let _ = *x; };\n    return *g(&G, b) - 4;\n}\n",
    );
    h::expect_err_msg(
        "a nested function type narrower than the value's",
        "fn tk<'a>(x: &'a i32, b: Box<dyn fn(&'a i32)>) &'a i32 { b(x); return x; }\nfn main() i32 { let g: fn(&i32, Box<dyn fn(&'static i32)>) &i32 = tk; return 0; }\n",
        "the lifetimes of function 'tk' do not fit",
    );
    h::expect_err_msg(
        "a higher-ranked parameter given a narrower function",
        "fn ap(f: fn(&i32), x: &i32) { f(x); }\nfn main() i32 { let g: fn(fn(&'static i32), &'static i32) = ap; return 0; }\n",
        "the lifetimes of function 'ap' do not fit",
    );
    h::expect_ok(
        "a parameter taking a narrower function given a higher-ranked one",
        "const G: i32 = 2;\nfn ap2(f: fn(&'static i32)) { f(&G); }\nfn rd(x: &i32) { let _ = *x; }\nfn main() i32 { let g: fn(fn(&i32)) = ap2; g(rd); return 0; }\n",
    );
    h::expect_ok(
        "a higher-ranked result used as a narrower one",
        "fn rd(x: &i32) i32 { return *x; }\nfn mk() fn(&i32) i32 { return rd; }\nconst G: i32 = 3;\nfn main() i32 { let g: fn() fn(&'static i32) i32 = mk; return g()(&G) - 3; }\n",
    );
    h::expect_err_msg(
        "a narrower result used as a higher-ranked one",
        "fn rs(x: &'static i32) i32 { return *x; }\nfn mk2() fn(&'static i32) i32 { return rs; }\nfn main() i32 { let g: fn() fn(&i32) i32 = mk2; return 0; }\n",
        "the lifetimes of function 'mk2' do not fit",
    );
    h::expect_err_msg(
        "a nested function type substitution fixes",
        "struct H<T> { pub f: fn(T, fn(T)) }\nfn tk(x: &i32, g: fn(&i32)) { g(x); }\nfn main() i32 { let h = H::<&i32> { f: tk }; return 0; }\n",
        "do not fit 'fn(&'1 i32, fn(&'1 i32))'",
    );
    h::expect_ok(
        "a call choosing the callee's lifetime as 'static for a function argument",
        "fn st(x: &'static i32) { let _ = *x; }\nfn put<'a>(f: fn(&'a i32), x: &'a i32) { f(x); }\nconst G: i32 = 1;\nfn main() i32 { put(st, &G); return 0; }\n",
    );
    h::expect_err_msg(
        "a call whose function argument makes the callee's lifetime 'static",
        "fn st(x: &'static i32) { let _ = *x; }\nfn put<'a>(f: fn(&'a i32), x: &'a i32) { f(x); }\nfn main() i32 { let l = 1; put(st, &l); return 0; }\n",
        "this value must satisfy 'static",
    );
    h::expect_err_msg(
        "a call whose function argument makes a type parameter's lifetime 'static",
        "fn st(x: &'static i32) { let _ = *x; }\nfn app<T>(f: fn(T), x: T) { f(x); }\nfn main() i32 { let l = 1; app(st, &l); return 0; }\n",
        "this value must satisfy 'static",
    );
    h::expect_err_msg(
        "a call whose function argument ties two of the callee's lifetimes",
        "fn tie<'x>(a: &'x i32, out: &mut Vector<&'x i32>) { out.push(a); }\nfn run<'a, 'b>(f: fn(&'a i32, &mut Vector<&'b i32>), x: &'a i32, v: &mut Vector<&'b i32>) { f(x, v); }\nfn main() i32 {\n    let mut v = Vector::<&i32>::new();\n    { let l = 1; run(tie, &l, &mut v); }\n    let n = v.len() as i32;\n    v.free();\n    return n;\n}\n",
        "borrowed value does not live long enough",
    );
    h::expect_ok(
        "a call through a function value choosing its lifetime for a function argument",
        "fn keep<'a>(f: fn(&'a i32), x: &'a i32) { f(x); }\nconst G: i32 = 3;\nfn st(x: &'static i32) { let _ = *x; }\nfn main() i32 { let k: for<'a> fn(fn(&'a i32), &'a i32) = keep; k(st, &G); return 0; }\n",
    );
    h::expect_err_msg(
        "a call through a function value whose function argument makes its lifetime 'static",
        "fn keep<'a>(f: fn(&'a i32), x: &'a i32) { f(x); }\nfn st(x: &'static i32) { let _ = *x; }\nfn main() i32 { let k: for<'a> fn(fn(&'a i32), &'a i32) = keep; let l = 1; k(st, &l); return 0; }\n",
        "this value must satisfy 'static",
    );
    h::expect_err_msg(
        "a field's function type named with its base's lifetime argument",
        "struct S<'a> { pub f: fn(&'a i32) }\nfn conv<'x>(s: &S<'x>) fn(&i32) { return s.f; }\nfn main() i32 { return 0; }\n",
        "the lifetimes of 'fn(&'x i32)' do not fit 'fn(&i32)'",
    );
    h::expect_err_msg(
        "a local's function type named through its initializer",
        "fn conv<'a>(f: fn(&'a i32)) fn(&i32) { let g = f; return g; }\nfn main() i32 { return 0; }\n",
        "the lifetimes of 'fn(&'a i32)' do not fit 'fn(&i32)'",
    );
    h::expect_err_msg(
        "a call through a function type substitution made wide, with lifetimes it does not relate",
        "struct H<T> { pub f: fn(T, T) }\nstruct E<'a, 'b, 'c, 'd, 'e, 'f, 'g, 'h> { pub a: &'a i32, pub b: &'b i32, pub c: &'c i32, pub d: &'d i32, pub e: &'e i32, pub f: &'f i32, pub g: &'g i32, pub h: &'h i32 }\nfn call(h: &H<E>, e: E) { (h.f)(e, e); }\nfn main() i32 { return 0; }\n",
        "borrowed value does not live long enough",
    );
    h::expect_ok(
        "a call through a function type substitution made wide",
        "struct H<T> { pub f: fn(T, T) }\nstruct E<'a, 'b, 'c, 'd, 'e, 'f, 'g, 'h> { pub a: &'a i32, pub b: &'b i32, pub c: &'c i32, pub d: &'d i32, pub e: &'e i32, pub f: &'f i32, pub g: &'g i32, pub h: &'h i32 }\nfn call<'a, 'b, 'c, 'd, 'e, 'f, 'g, 'h>(h: &H<E<'a, 'b, 'c, 'd, 'e, 'f, 'g, 'h>>, e: E<'a, 'b, 'c, 'd, 'e, 'f, 'g, 'h>) { (h.f)(e, e); }\nfn main() i32 { return 0; }\n",
    );
    h::expect_ok(
        "a closure call stores each argument only into the captures its body stores it into",
        "fn put<'a, 'h>(a: &'a i32, h: &'h i32, out: &mut Vector<&'h i32>, log: &mut Vector<&'a i32>) {\n    let mut k = |w: &'h i32, p: &'a i32| {\n        out.push(w);\n        log.push(p);\n    };\n    k(h, a);\n}\nfn main() i32 { return 0; }\n",
    );
    h::expect_err_msg(
        "a closure argument at one enclosing lifetime stored into a capture at another",
        "fn put<'a, 'h>(a: &'a i32, h: &'h i32, out: &mut Vector<&'h i32>) {\n    let mut k = |w: &'h i32, p: &'a i32| { out.push(p); };\n    k(h, a);\n}\nfn main() i32 { return 0; }\n",
        "stored into caller-visible data",
    );
    h::expect_err_msg(
        "a closure owning the capture its argument is stored into holds the argument",
        "fn f<'h>(h: &'h mut i32, g: &'h i32) i32 {\n    let mut v: Vector<&'h i32> = Vector::new();\n    let mut k = |w: &'h i32| { v.push(w); };\n    k(&*h);\n    *h = 6;\n    k(g);\n    return 0;\n}\nfn main() i32 { return 0; }\n",
        "cannot assign to this value while it is borrowed",
    );
    h::expect_err_msg(
        "a local's function type naming a lifetime no parameter's own reference names",
        "fn sink(x: &i32) { let _ = *x; }\nfn put<'h>(out: &mut Vector<&'h i32>) {\n    let g: fn(&'h i32) = sink;\n    let y = 1;\n    g(&y);\n}\nfn main() i32 { return 0; }\n",
        "borrowed value does not live long enough",
    );
}

// The repeat count is part of the type, so it has to be constant (or a const-generic form each instance
// folds), and every slot holds its own copy, which only a Copy value can provide.
@test
fn array_repeat_requirements() {
    h::expect_ok(
        "a const-foldable count is accepted",
        "const N: usize = 4;\nfn main() i32 {\n    let a: [u8; 4] = [7u8; N];\n    return a[0] as i32 - 7;\n}\n",
    );
    h::expect_err_msg(
        "a runtime count is rejected",
        "extern \"C\" { fn rand() i32; }\nfn main() i32 {\n    let n = unsafe rand() as usize;\n    let a = [1u8; n];\n    return a[0] as i32;\n}\n",
        "must be a constant expression",
    );
    h::expect_err_msg(
        "repeating a value that owns resources is rejected",
        "fn main() i32 {\n    let a = [String::from_str(\"x\"); 2];\n    return a[0].len() as i32;\n}\n",
        "owns resources",
    );
    // A const-generic count may exceed one in some instance, so the value must be Copy in every one.
    h::expect_ok(
        "a const-generic count over a Copy value is accepted",
        "fn f<T: Copy, const N: usize>(v: T) [T; N] {\n    return [v; N];\n}\nfn g<const N: usize>() [[u8; N]; 2] {\n    return [[0u8; N]; 2];\n}\nfn main() i32 {\n    return 0;\n}\n",
    );
    h::expect_err_msg(
        "a const-generic count over an owning type parameter is rejected",
        "fn f<T, const N: usize>(v: T) [T; N] {\n    return [v; N];\n}\nfn main() i32 {\n    return 0;\n}\n",
        "an array repeat needs a value that can be copied; this one owns resources",
    );
    h::expect_err_msg(
        "a repeated exclusive reference is rejected",
        "fn main() i32 {\n    let mut x = 1;\n    let a = [&mut x; 2];\n    return 0;\n}\n",
        "an array repeat needs a value that can be copied; '&mut i32' is not 'Copy'",
    );
    h::expect_err_msg(
        "a runtime count in a generic body is still rejected",
        "fn f<const N: usize>(n: usize) [u8; N] {\n    return [0u8; n];\n}\nfn main() i32 {\n    return 0;\n}\n",
        "an array repeat count must be a constant expression",
    );
}

// A pattern binding is bound afresh every time its arm is entered, so a move recorded on a PREVIOUS binding
// says nothing about this one. The loop-body walk runs twice on purpose (to catch conflicts that only show
// up across the back edge), and without that reset the second pass saw the first pass's move and rejected
// the arm's own use: while the identical code outside a loop, or with a `let` binding, was accepted.
@test
fn arm_binding_rebinds_each_iteration() {
    h::expect_ok(
        "an arm binding moved into a closure is fine on the next iteration",
        "fn apply<F: fn move() i64>(f: F) i64 { return f(); }\nfn main() i32 {\n    let mut total: i64 = 0;\n    for _i in 0..3 {\n        let mut v = Vector::<i64>::new();\n        v.push(7);\n        switch Option::<Vector<i64>>::Some(v) {\n            Some(got) => { total = total + apply(fn() i64 { return *got.at(0); }); },\n            None => {},\n        }\n    }\n    return (total - 21) as i32;\n}\n",
    );
    // The reset is per BINDING, not a licence to use one twice: a second capture in the same arm is still
    // a use after move.
    h::expect_err_msg(
        "capturing the same arm binding twice is still rejected",
        "fn apply<F: fn move() i64>(f: F) i64 { return f(); }\nfn main() i32 {\n    let mut total: i64 = 0;\n    for _i in 0..2 {\n        let mut v = Vector::<i64>::new();\n        v.push(1);\n        switch Option::<Vector<i64>>::Some(v) {\n            Some(got) => {\n                total = total + apply(fn() i64 { return *got.at(0); });\n                total = total + apply(fn() i64 { return *got.at(0); });\n            },\n            None => {},\n        }\n    }\n    return total as i32;\n}\n",
        "use of moved value",
    );
}

// Loop precision. A `borrow_dead_after` that bails unconditionally inside ANY loop ("never dead")
// rejects a borrow that genuinely ended before a later mutation in the same iteration. Source-
// order last-use is valid for a binding CONFINED to the loop body: it is re-created every iteration
// and dies at the end of each one, so no use of it can execute after a given point via the back edge.
// A longer-lived binding stays conservatively live, because a use earlier in the source can execute
// after the mutation on the next iteration.
@test
fn loop_borrow_precision() {
    // Confined to the loop body and dead before the mutation -> accepted (was rejected). The inner
    // block is what keeps the borrow in play: borrow_nll_drop only drops borrows of the CURRENT scope.
    h::expect_ok(
        "a loop-local borrow that ends before a later mutation is accepted",
        "fn main() i32 {\n    let mut v = Vector::<i32>::new();\n    v.push(1);\n    for i in 0..3 {\n        let r = v.at(0);\n        {\n            let n = *r;\n            v.push(n);\n        }\n    }\n    return v.len() as i32 - 4;\n}\n",
    );
    // Still live across the mutation -> rejected.
    h::expect_err_msg(
        "a loop-local borrow still live across the mutation is rejected",
        "fn main() i32 {\n    let mut v = Vector::<i32>::new();\n    v.push(1);\n    for i in 0..3 {\n        let r = v.at(0);\n        {\n            v.push(2);\n            let n = *r;\n        }\n    }\n    return 0;\n}\n",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
    // Declared OUTSIDE the loop: the use executes again after the mutation via the back edge, so it
    // must stay conservatively live even though the use precedes the mutation in source order.
    h::expect_err_msg(
        "a borrow declared outside the loop stays live across the back edge",
        "fn main() i32 {\n    let mut v = Vector::<i32>::new();\n    v.push(1);\n    let r = v.at(0);\n    for i in 0..3 {\n        let n = *r;\n        v.push(2);\n    }\n    return 0;\n}\n",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
}

// An unbounded type parameter OWNS (Rust's default): a generic body may use a `T` value once, and only a
// `Copy` bound, inline, in a `where` clause or through a bound's superinterface, lets it copy. `Copy` is
// derived from the type's shape; a written conformance must agree with the derivation.
@test
fn copy_marker() {
    h::expect_err_msg(
        "copying an unbounded T twice is a use of a moved value",
        "fn twice<T>(x: T) T { let a = x; let b = x; return a; }\nfn main() i32 { return twice(3) - 3; }\n",
        "use of moved value",
    );
    h::expect_err_msg(
        "an unbounded T is not copied out of a reference",
        "fn get<T>(r: &T) T { return *r; }\nfn main() i32 { let x = 3; return get(&x) - 3; }\n",
        "cannot move a value of a type parameter out of a dereference",
    );
    h::expect_err_msg(
        "an owning type cannot declare Copy",
        "extend String as Copy {}\nfn main() i32 { return 0; }\n",
        "'Copy' cannot be declared for 'String<Global>': it owns memory",
    );
    h::expect_err_msg(
        "an aggregate with a non-Copy member cannot declare Copy",
        "struct R<'a> { pub r: &'a mut i32 }\nextend<'a> R<'a> as Copy {}\nfn main() i32 { return 0; }\n",
        "a member is not 'Copy'",
    );
    h::expect_err_msg(
        "a T: Copy generic rejects an owning argument",
        "fn dup<T: Copy>(x: T) T { return x; }\nfn main() i32 { let s = dup(String::from_str(\"x\")); return 0; }\n",
        "does not satisfy bound 'Copy'",
    );
    h::expect_err_msg(
        "&mut T is not Copy",
        "fn dup<T: Copy>(x: T) {}\nfn main() i32 { let mut v = 1; dup(&mut v); return 0; }\n",
        "does not satisfy bound 'Copy'",
    );
    h::expect_err_msg(
        "a T: Copy generic rejects an unbounded parameter",
        "fn dup<T: Copy>(x: T) T { return x; }\nfn pass<U>(x: U) U { return dup(x); }\nfn main() i32 { return pass(1) - 1; }\n",
        "does not satisfy bound 'Copy'",
    );
    h::expect_ok(
        "a T: Copy body copies freely, and a plain struct of scalars derives Copy",
        "struct P { pub x: i32, pub y: f64 }\nfn twice<T: Copy>(x: T) T { let a = x; let b = x; return b; }\nfn main() i32 { let p = twice(P { x: 1, y: 2.0 }); return twice(3) - 3 + p.x - 1; }\n",
    );
    h::expect_ok(
        "a written Copy that restates the derivation is accepted; shared references are Copy",
        "struct Q { pub x: i32, pub r: *const i32 }\nextend Q as Copy {}\nfn dup<T: Copy>(x: T) T { let a = x; return x; }\nfn main() i32 { let v = 2; let q = dup(Q { x: 1, r: &v }); return *dup(&v) - q.x - 1; }\n",
    );
    h::expect_ok(
        "a bound whose superinterface is Copy makes T copyable",
        "interface Handle: Copy {}\n@derive(Handle)\nstruct H { pub id: i32 }\nfn two<T: Handle>(h: T) T { let a = h; let b = h; return a; }\nfn main() i32 { return two(H { id: 4 }).id - 4; }\n",
    );
    h::expect_ok(
        "a where-clause Copy bound makes T copyable",
        "fn twice<T>(x: T) T where T: Copy { let a = x; return x; }\nfn main() i32 { return twice(3) - 3; }\n",
    );
    h::expect_ok(
        "a method's where-clause Copy bound on its extend's T makes T copyable there, closures included",
        "struct P<T> { pub a: T, pub b: T }\nextend<T> P<T> {\n    fn keep(self: &mut Self, v: T) { self.a = v; }\n    fn pad(self: &mut Self, v: T) where T: Copy { let f = || { let c = v; }; f(); self.a = v; self.b = v; }\n}\nfn main() i32 { let mut p = P::<i32> { a: 0, b: 0 }; p.pad(3); return p.a + p.b - 6; }\n",
    );
    h::expect_err_msg(
        "a where-clause Copy bound on the extend's T holds only in its own method",
        "struct P<T> { pub a: T, pub b: T }\nextend<T> P<T> {\n    fn pad(self: &mut Self, v: T) where T: Copy { self.a = v; self.b = v; }\n    fn two(self: &mut Self, v: T) { self.a = v; self.b = v; }\n}\nfn main() i32 { return 0; }\n",
        "use of moved value",
    );
}

// `&mut T` is INVARIANT in T: a callee may write either referent's contents into the other (`swap`),
// so two `&mut T` arguments for the same callee type variable must have equal lifetimes. Passing a
// long-lived and a short-lived reference lets the long one end up holding the short one's referent
// (ASan stack-use-after-scope). The swap itself is valid and must keep compiling.
@test
fn mut_ref_invariance() {
    h::expect_err_msg(
        "swapping references of different lifetimes through &mut T is rejected",
        "fn swap2<T: Copy>(a: &mut T, b: &mut T) { let t = *a; *a = *b; *b = t; }\nfn main() i32 {\n    let outer = 1;\n    let mut held: &i32 = &outer;\n    {\n        let inner = 9;\n        let mut tmp: &i32 = &inner;\n        swap2(&mut held, &mut tmp);\n    }\n    return *held;\n}\n",
        "borrowed value does not live long enough",
    );
    h::expect_ok(
        "swapping plain values through &mut T is fine",
        "fn swap2<T: Copy>(a: &mut T, b: &mut T) { let t = *a; *a = *b; *b = t; }\nfn main() i32 {\n    let mut x = 1;\n    let mut y = 2;\n    swap2(&mut x, &mut y);\n    return x - 2;\n}\n",
    );
    h::expect_ok(
        "swapping references of the same lifetime is fine",
        "fn swap2<T: Copy>(a: &mut T, b: &mut T) { let t = *a; *a = *b; *b = t; }\nfn main() i32 {\n    let p = 1;\n    let q = 2;\n    let mut m: &i32 = &p;\n    let mut n: &i32 = &q;\n    swap2(&mut m, &mut n);\n    return *m - 2;\n}\n",
    );
    // Invariance is a property of `&mut` itself, not of the pointee being a bare type variable: the
    // regions inside `Cell<T>` must match too. This was a hole (ASan stack-use-after-scope) while the
    // check only recognised `&mut T`.
    h::expect_err_msg(
        "swapping &mut Cell<T> of different lifetimes is rejected",
        "struct Cell<T> { pub v: T }\nfn swapcell<T: Copy>(a: &mut Cell<T>, b: &mut Cell<T>) { let t = a.v; a.v = b.v; b.v = t; }\nfn main() i32 {\n    let outer = 1;\n    let mut held = Cell::<&i32> { v: &outer };\n    {\n        let inner = 9;\n        let mut tmp = Cell::<&i32> { v: &inner };\n        swapcell(&mut held, &mut tmp);\n    }\n    return *held.v;\n}\n",
        "borrowed value does not live long enough",
    );
    h::expect_ok(
        "swapping &mut Cell<T> of the same lifetime is fine",
        "struct Cell<T> { pub v: T }\nfn swapcell<T: Copy>(a: &mut Cell<T>, b: &mut Cell<T>) { let t = a.v; a.v = b.v; b.v = t; }\nfn main() i32 {\n    let p = 1;\n    let q = 2;\n    let mut m = Cell::<&i32> { v: &p };\n    let mut n = Cell::<&i32> { v: &q };\n    swapcell(&mut m, &mut n);\n    return *m.v - 2;\n}\n",
    );
    h::expect_ok(
        "swapping &mut Cell<T> of plain values is unconstrained",
        "struct Cell<T> { pub v: T }\nfn swapcell<T: Copy>(a: &mut Cell<T>, b: &mut Cell<T>) { let t = a.v; a.v = b.v; b.v = t; }\nfn main() i32 {\n    let mut m = Cell::<i32> { v: 1 };\n    let mut n = Cell::<i32> { v: 2 };\n    swapcell(&mut m, &mut n);\n    return m.v - 2;\n}\n",
    );
}

// Moves the batch's ownership rules reject: a `?` payload or a `for` element taken from storage the
// code does not own, a Free element moved out of an array by index, and a binding moved while a
// closure borrows it. A bound failure names the closure's full type, return type included.
@test
fn ownership_of_question_for_and_closure_captures() {
    h::expect_err_msg(
        "? through a reference moves a Free payload",
        "fn f(r: &Option<String>) Option<usize> {\n    let s = (*r)?;\n    return Option::<usize>::Some(s.len());\n}\nfn main() i32 { return 0; }\n",
        "cannot move a Free value out of a dereference",
    );
    h::expect_err_msg(
        "for by value over a slice of Free elements",
        "fn f(v: &Vector<String>) usize {\n    let mut n: usize = 0;\n    for s in v[0..1] { n += s.len(); }\n    return n;\n}\nfn main() i32 { return 0; }\n",
        "cannot move a Free value out of a dereference",
    );
    h::expect_err_msg(
        "for by value over a borrowed array of Free elements",
        "fn f(r: &[String; 2]) usize {\n    let mut n: usize = 0;\n    for s in *r { n += s.len(); }\n    return n;\n}\nfn main() i32 { return 0; }\n",
        "cannot move a field out of a reference",
    );
    h::expect_err_msg(
        "a Free element moved out of an array by index",
        "fn main() i32 {\n    let arr = [String::from_str(\"a\"), String::from_str(\"b\")];\n    let x = arr[0];\n    return x.len() as i32;\n}\n",
        "cannot move a field out of a value implementing Free",
    );
    h::expect_err_msg(
        "a closure bound failure names the return type",
        "fn apply<F: fn(i32)>(f: F) { f(1); }\nfn main() i32 {\n    let t: i32 = 1;\n    apply(|x: i32| t + x);\n    return 0;\n}\n",
        "type 'fn(i32) i32' does not satisfy bound 'fn(i32)'",
    );
    h::expect_err_msg(
        "a fn bound failure spells the bound under the call's substitutions",
        "fn keep<T, P: fn(&T) bool>(t: T, p: P) bool { return p(&t); }\nfn main() i32 {\n    let v = 1;\n    let _ = keep(&v, |x: &i32| *x == 1);\n    return 0;\n}\n",
        "type 'fn(&i32) bool' does not satisfy bound 'fn(&&i32) bool'",
    );
    h::expect_err_msg(
        "a binding moved while a closure borrows it",
        "fn keep<F: fn(&String) bool>(v: &mut Vector<String>, f: F) { v.retain(f); }\nfn main() i32 {\n    let mut v = Vector::<String>::new();\n    let key = String::from_str(\"keep\");\n    let f = |s: &String| s.as_str() == key.as_str();\n    let k2 = key;\n    keep(&mut v, f);\n    return k2.len() as i32;\n}\n",
        "cannot move this value while it is borrowed",
    );
}

// A constant index proven within an array's known length is safe at every nesting level: an
// unannotated nested literal takes its inner length from its elements, and an index through a
// reference to an array follows the array's rules. A constant index past the length is an error.
@test
fn nested_constant_indexes_are_safe() {
    h::expect_ok(
        "constant indexes into unannotated nested literals",
        "fn main() i32 {\n    let x: i32 = 4;\n    let g = [[1, 2], [3, x]];\n    let k = [[[x, 1], [2, x]], [[3, 4], [x, 7]]];\n    return g[1][1] + k[1][0][1] - 8;\n}\n",
    );
    h::expect_ok(
        "indexes through references to arrays",
        "fn rd(r: &[[i32; 2]; 3]) i32 { return r[2][1]; }\nfn wr(r: &mut [i32; 3]) { r[1] = 9; }\nfn main() i32 {\n    let m = [[1, 2], [3, 4], [5, 6]];\n    let mut a = [1, 2, 3];\n    wr(&mut a);\n    return rd(&m) + a[1] - 15;\n}\n",
    );
    h::expect_err_msg(
        "a constant inner index past the inner length",
        "fn main() i32 {\n    let g = [[1, 2], [3, 4]];\n    return g[1][2];\n}\n",
        "index 2 is out of bounds for an array of length 2",
    );
    h::expect_err_msg(
        "a nested literal whose elements differ in length",
        "fn main() i32 {\n    let g = [[1, 2], [3, 4, 5]];\n    return g[0][0];\n}\n",
        "array literal element has length 3, but the first element has length 2",
    );
    h::expect_err_msg(
        "writing through a shared reference to an array",
        "fn wr(r: &[i32; 3]) { r[1] = 9; }\nfn main() i32 { return 0; }\n",
        "cannot assign",
    );
}

// A mutable capture is an exclusive borrow held while the closure lives: reading, borrowing,
// assigning or moving the captured variable before the closure's last call is rejected; after its
// last call the variable is free again.
@test
fn mutable_captures_are_exclusive_borrows() {
    h::expect_err_msg(
        "a shared borrow while a mutating closure lives",
        "fn main() i32 {\n    let mut n: i32 = 0;\n    let c = || n += 1;\n    let r = &n;\n    c();\n    return *r;\n}\n",
        "cannot borrow this value as immutable while it is already borrowed as mutable",
    );
    h::expect_err_msg(
        "a second mutable borrow while a mutating closure lives",
        "fn main() i32 {\n    let mut n: i32 = 0;\n    let c = || n += 1;\n    let q = &mut n;\n    c();\n    *q = 3;\n    return n;\n}\n",
        "cannot borrow this value as mutable while it is already borrowed as mutable",
    );
    h::expect_err_msg(
        "a read while a mutating closure lives",
        "fn main() i32 {\n    let mut n: i32 = 0;\n    let c = || n += 1;\n    let m = n;\n    c();\n    return m;\n}\n",
        "cannot use this value while it is mutably borrowed",
    );
    h::expect_err_msg(
        "an assignment while a mutating closure lives",
        "fn main() i32 {\n    let mut n: i32 = 0;\n    let c = || n += 1;\n    n = 5;\n    c();\n    return n;\n}\n",
        "cannot assign to this value while it is borrowed",
    );
    h::expect_err_msg(
        "a move while a closure holding a mutable capture lives",
        "fn keep<F: fn()>(f: F) F { return f; }\nfn main() i32 {\n    let mut s = String::from_str(\"a\");\n    let c = keep(|| s.push_str(\"b\"));\n    let t = s;\n    c();\n    return t.len() as i32;\n}\n",
        "cannot move this value while it is borrowed",
    );
    h::expect_ok(
        "the variable is usable after the closure's last call",
        "fn run<F: fn()>(f: F) { f(); }\nfn main() i32 {\n    let mut n: i32 = 0;\n    let c = || n += 1;\n    c();\n    c();\n    let m = n;\n    let mut s = String::from_str(\"a\");\n    run(|| s.push_str(\"b\"));\n    s.push_str(\"c\");\n    let t = s;\n    return m + t.len() as i32 - 5;\n}\n",
    );
}

// A store through any reference to a container records the stored borrow in the container: the
// `&mut` argument may be a local holding the reference, a reborrow of one, or reach caller storage
// through a parameter.
@test
fn store_through_reference_chain() {
    let put = "fn put<'x>(v: &mut Vector<&'x i32>, e: &'x i32) { v.push(e); }\n";
    let asg = "error: cannot assign to this value while it is borrowed\n--> <harness>:";
    let esc = "error: borrowed value does not live long enough: it is stored into caller-visible data whose lifetime it is not declared to outlive\n--> <harness>:";
    h::expect_err_msg(
        "a store through a local `&mut` borrows the argument",
        format(
            "{}fn main() i32 {{\n    let mut v = Vector::<&i32>::new();\n    let mut a = 1;\n    let r = &mut v;\n    put(r, &a);\n    a = 2;\n    return **v.at(0);\n}}\n",
            put,
        ).as_str(),
        format("{}7:5", asg).as_str(),
    );
    h::expect_err_msg(
        "a store through a reborrow chain borrows the argument",
        format(
            "{}fn main() i32 {{\n    let mut v = Vector::<&i32>::new();\n    let mut a = 1;\n    let r = &mut v;\n    let r2 = &mut *r;\n    put(r2, &a);\n    a = 2;\n    return **v.at(0);\n}}\n",
            put,
        ).as_str(),
        format("{}8:5", asg).as_str(),
    );
    h::expect_err_msg(
        "a method store through a local `&mut` borrows the argument",
        "fn main() i32 {\n    let mut v = Vector::<&i32>::new();\n    let mut a = 1;\n    let r = &mut v;\n    r.push(&a);\n    a = 2;\n    return **v.at(0);\n}\n",
        format("{}6:5", asg).as_str(),
    );
    h::expect_err_msg(
        "a local borrow stored through a `&mut` parameter escapes",
        format(
            "{}fn fill<'x>(w: &mut Vector<&'x i32>, n: i32) {{\n    let a = n;\n    put(w, &a);\n}}\nfn main() i32 {{\n    let mut v = Vector::<&i32>::new();\n    fill(&mut v, 3);\n    return 0;\n}}\n",
            put,
        ).as_str(),
        format("{}4:12", esc).as_str(),
    );
    h::expect_err_msg(
        "a local borrow stored through a reborrowed parameter escapes",
        "fn fill<'x>(w: &mut Vector<&'x i32>, n: i32) {\n    let a = n;\n    let r = &mut *w;\n    r.push(&a);\n}\nfn main() i32 {\n    let mut v = Vector::<&i32>::new();\n    fill(&mut v, 3);\n    return 0;\n}\n",
        format("{}4:12", esc).as_str(),
    );
    h::expect_ok(
        "the argument written before the store is not borrowed",
        format(
            "{}fn main() i32 {{\n    let mut a = 1;\n    let mut v = Vector::<&i32>::new();\n    a = 2;\n    let r = &mut v;\n    put(r, &a);\n    return **v.at(0);\n}}\n",
            put,
        ).as_str(),
    );
    h::expect_ok(
        "the borrow ends at the container's last use",
        "struct Slot<'a> { pub r: &'a i32 }\nfn set<'x>(s: &mut Slot<'x>, e: &'x i32) { s.r = e; }\nfn main() i32 {\n    let b = 0;\n    let mut a = 1;\n    let mut s = Slot { r: &b };\n    let r = &mut s;\n    set(r, &a);\n    let n = *s.r;\n    a = 2;\n    return n + a - 3;\n}\n",
    );
    h::expect_err_msg(
        "the borrow lasts while the container is used",
        "struct Slot<'a> { pub r: &'a i32 }\nfn set<'x>(s: &mut Slot<'x>, e: &'x i32) { s.r = e; }\nfn main() i32 {\n    let b = 0;\n    let mut a = 1;\n    let mut s = Slot { r: &b };\n    let r = &mut s;\n    set(r, &a);\n    a = 2;\n    return *s.r;\n}\n",
        format("{}9:5", asg).as_str(),
    );
    h::expect_ok(
        "a store of a parameter's borrow through a reborrowed parameter",
        format(
            "{}fn relay<'x>(w: &mut Vector<&'x i32>, e: &'x i32) {{\n    let r = &mut *w;\n    put(r, e);\n}}\nfn main() i32 {{\n    let a = 1;\n    let mut v = Vector::<&i32>::new();\n    relay(&mut v, &a);\n    return **v.at(0) - 1;\n}}\n",
            put,
        ).as_str(),
    );
}

// Every borrow reads the place's current value: a `&mut` of a moved or uninitialized place is a use
// of it, so its holder cannot read or drop stale bytes. An index operand that moves the indexed
// value moves it while the outer access's `index_mut` call, evaluated first, borrows it.
@test
fn mut_borrow_requires_init() {
    h::expect_err_msg(
        "`&mut` of a moved value",
        "fn main() i32 {\n    let mut v = Vector::<i32>::new();\n    let m = v;\n    let r = &mut v;\n    r.push(1);\n    return m.len() as i32;\n}\n",
        "use of moved value",
    );
    h::expect_err_msg(
        "`&mut` of an uninitialized value",
        "fn get(p: &mut bool) bool { return *p; }\nfn main() i32 {\n    let mut b: bool;\n    return get(&mut b) as i32;\n}\n",
        "use of possibly uninitialized value",
    );
    h::expect_err_msg(
        "an index operand moves the indexed vector",
        "fn main() i32 {\n    let mut row = Vector::<i32>::new();\n    row.push(42);\n    let mut arr = Vector::<Vector<i32>>::new();\n    arr.push(row);\n    let alias = &mut arr[0][switch 0 { _ => { let moved = arr; 0usize } }];\n    return *alias;\n}\n",
        "cannot move this value while it is borrowed",
    );
}

// A value read through a reference reaches its store whole: a `str<'b>` (no field names its lifetime)
// stored through a `&mut str<'a>` needs `'b: 'a`.
@test
fn store_of_a_view_through_a_reference() {
    h::expect_err_msg(
        "a str stored through a &mut str",
        "fn f<'a, 'b>(x: &mut str<'a>, y: &str<'b>) { *x = *y; }\nfn main() i32 {\n    return 0;\n}\n",
        "stored into caller-visible data",
    );
    h::expect_ok(
        "a str stored through a &mut str under 'b: 'a",
        "fn f<'a, 'b: 'a>(x: &mut str<'a>, y: &str<'b>) { *x = *y; }\nfn main() i32 {\n    let mut s = \"ab\";\n    let t = \"xyz\";\n    f(&mut s, &t);\n    return s.len() as i32 - 3;\n}\n",
    );
}

// A field read through a user Deref (`b.v` on a Box) borrows the referent: moving the Box while the
// field's borrow lives is rejected.
@test
fn deref_field_borrow_holds_owner() {
    h::expect_err_msg(
        "move of a Box under a field borrow",
        "struct P { pub v: i32 }\nfn drop_it(b: Box<P>) { let _ = b; }\nfn main() i32 {\n    let b = Box::<P>::new(P { v: 52 });\n    let x = &b.v;\n    drop_it(b);\n    return *x;\n}\n",
        "cannot move this value while it is borrowed",
    );
}

// A store through several `&mut` levels lands in the storage the last one reaches: directly
// (`**mm = v`), through a struct's `&mut` member, and through a callee storing into `**x`.
@test
fn deep_reference_stores() {
    h::expect_err_msg(
        "a store through `**mm`",
        "const K: i32 = 0;\nfn main() i32 {\n    let mut out: &i32 = &K;\n    let mut m = &mut out;\n    let mm = &mut m;\n    {\n        let b = Box::<i32>::new(52);\n        **mm = &*b;\n    }\n    return *out;\n}\n",
        "destroyed at the end of this block while a reference to it is still stored",
    );
    h::expect_err_msg(
        "a store through a member's `&mut` reached by `&mut`",
        "struct H<'a, 'b> { pub r: &'b mut &'a i32 }\nconst K: i32 = 0;\nfn main() i32 {\n    let mut out: &i32 = &K;\n    let mut h = H { r: &mut out };\n    let hr = &mut h;\n    {\n        let b = Box::<i32>::new(52);\n        *hr.r = &*b;\n    }\n    return *out;\n}\n",
        "destroyed at the end of this block while a reference to it is still stored",
    );
    h::expect_err_msg(
        "a callee storing into `**x`",
        "fn put<'a, 'b, 'c>(x: &'c mut &'b mut &'a i32, y: &'a i32) { **x = y; }\nconst K: i32 = 0;\nfn main() i32 {\n    let mut out: &i32 = &K;\n    let mut m = &mut out;\n    {\n        let b = Box::<i32>::new(52);\n        put(&mut m, &*b);\n    }\n    return *out;\n}\n",
        "destroyed at the end of this block while a reference to it is still stored",
    );
}

// A conformance may store an interface's lifetime and type parameters in `Self`: a call through
// `dyn` or a generic bound stores the arguments those parameters type into the receiver, as the
// direct call does. A generic body storing through its bound stays legal.
@test
fn interface_call_stores() {
    let mut s1 = String::from_str(INTERFACE_CALL_STORES_DECLS);
    s1.push_str(
        "fn main() i32 {\n    let mut h = H { r: &K };\n    {\n        let d: &mut dyn Put = &mut h;\n        let b = Box::<i32>::new(52);\n        d.put(&*b);\n    }\n    return h.get();\n}\n",
    );
    h::expect_err_msg("a store through `&mut dyn`", &s1, "destroyed at the end of this block");
    let mut s2 = String::from_str(INTERFACE_CALL_STORES_DECLS);
    s2.push_str(
        "fn call<'a, T: Put<'a>>(t: &mut T, x: &'a i32) { t.put(x); }\nfn main() i32 {\n    let mut h = H { r: &K };\n    {\n        let b = Box::<i32>::new(52);\n        call(&mut h, &*b);\n    }\n    return h.get();\n}\n",
    );
    h::expect_err_msg("a store through a generic bound", &s2, "destroyed at the end of this block");
    h::expect_err_msg(
        "a store through `&mut dyn Put<&i32>`",
        "interface Put<X> { fn put(self: &mut Self, x: X); fn get(self: &Self) i32; }\nstruct H<'a> { pub r: &'a i32 }\nextend<'a> H<'a> as Put<&'a i32> {\n    pub fn put(self: &mut Self, x: &'a i32) { self.r = x; }\n    pub fn get(self: &Self) i32 { return *self.r; }\n}\nconst K: i32 = 0;\nfn main() i32 {\n    let mut h = H { r: &K };\n    {\n        let d: &mut dyn Put<&i32> = &mut h;\n        let b = Box::<i32>::new(52);\n        d.put(&*b);\n    }\n    return h.get();\n}\n",
        "destroyed at the end of this block",
    );
}

// An owned `dyn I` in a signature is `dyn I + 'static`: a `Box<dyn ..>` returned or passed on holds
// only `'static` borrows, and a `'static` bound (`launch`) rejects one holding a local borrow. Inside
// one function a boxed closure may still borrow a local.
@test
fn owned_dyn_is_static_at_boundaries() {
    h::expect_err_msg(
        "a returned boxed closure borrowing a parameter",
        "fn yikes(x: &Box<i32>) Box<dyn fn() i32> {\n    return Box::new(|| **x);\n}\nfn main() i32 {\n    let t = Box::<i32>::new(52);\n    let c = yikes(&t);\n    return c() - 52;\n}\n",
        "the returned value's lifetime is not declared to outlive the return type's lifetime",
    );
    h::expect_err_msg(
        "a returned interface object borrowing a parameter",
        "interface Get { fn get(self: &Self) i32; }\nstruct Ref<'a> { pub r: &'a Box<i32> }\nextend<'a> Ref<'a> as Get { fn get(self: &Self) i32 { return **self.r; } }\nfn mk(x: &Box<i32>) Box<dyn Get> {\n    return Box::new(Ref { r: x });\n}\nfn main() i32 {\n    let t = Box::<i32>::new(52);\n    let c = mk(&t);\n    return c.get() - 52;\n}\n",
        "the returned value's lifetime is not declared to outlive the return type's lifetime",
    );
    h::expect_err_msg(
        "a 'static bound on a value holding a borrowing interface object",
        "interface Show { fn show(self: &Self) i32; }\nstruct H<'a> { pub r: &'a i32 }\nextend<'a> H<'a> as Show { fn show(self: &Self) i32 { return *self.r; } }\nfn keep<F: fn() i32 + 'static>(f: F) i32 { return f(); }\nfn main() i32 {\n    let b = Box::<i32>::new(52);\n    let d: Box<dyn Show> = Box::<H>::new(H { r: &*b });\n    return keep(move || d.show()) - 52;\n}\n",
        "this value must satisfy 'static",
    );
}

// A closure takes its arguments at any lifetime: storing one argument into another's referent is
// rejected, and a closure whose body names an enclosing function's lifetime holds that region.
@test
fn closure_argument_and_lifetime_regions() {
    h::expect_err_msg(
        "a closure storing one argument into another",
        "fn main() i32 {\n    let mut out: Option<&Box<i32>> = Option::<&Box<i32>>::None;\n    let c = |x: &Box<i32>, o: &mut Option<&Box<i32>>| { *o = Option::<&Box<i32>>::Some(x); };\n    let b = Box::<i32>::new(52);\n    c(&b, &mut out);\n    return 0;\n}\n",
        "a closure argument is stored where it must outlive the closure",
    );
    h::expect_err_msg(
        "a returned closure naming the caller's lifetime",
        "static mut S: *const Box<i32> = null;\nunsafe fn get<'a>() &'a Box<i32> { return unsafe &*S; }\nfn yikes<'a>(x: &'a Box<i32>) Box<dyn fn() i32> {\n    unsafe { S = x; }\n    return Box::new(fn() i32 {\n        let p: &'a Box<i32> = unsafe get();\n        return **p;\n    });\n}\nfn main() i32 {\n    return 0;\n}\n",
        "the returned value's lifetime is not declared to outlive the return type's lifetime",
    );
    h::expect_err_msg(
        "a closure storing its argument into a capture it owns",
        "fn f(h: &i32) i32 {\n    let mut v: Vector<&i32> = Vector::new();\n    let mut k = fn(w: &i32) i32 {\n        v.push(w);\n        return *v[0];\n    };\n    {\n        let y = 5;\n        let _ = k(&y);\n    }\n    return k(h);\n}\nfn main() i32 { let h = 1; return f(&h); }\n",
        "a closure argument is stored where it must outlive the closure",
    );
    h::expect_err_msg(
        "a closure's destruction keeps what its owned captures hold, after a move too",
        "fn main() i32 {\n    let mut y = 1;\n    let mut v: Vector<&i32> = Vector::new();\n    v.push(&y);\n    let mut n = 0;\n    let k = || { n += v.len() as i32; };\n    let mut k2 = k;\n    k2();\n    y = 2;\n    return 0;\n}\n",
        "cannot assign to this value while it is borrowed",
    );
    h::expect_err_msg(
        "a closure storing a reference to its own copy of a capture into another capture",
        "fn main() i32 {\n    let mut b: Vector<Box<dyn fn() i32>> = Vector::new();\n    let m = 5;\n    let mut v: Vector<&i32> = Vector::new();\n    let mut k = fn() i32 {\n        v.push(&m);\n        return *v[0];\n    };\n    let _ = k();\n    b.push(Box::new(k));\n    return b.at(0)();\n}\n",
        "borrowed value does not live long enough",
    );
}

// A type argument kept behind an `UnsafeCell` is invariant: a shared reference may store values of
// it (`Sender::send`, a `Mutex` guard), and the values tied through it (a channel and its endpoints)
// share what is stored, whichever endpoint stores or reads.
@test
fn interior_mutability_stores() {
    // The programs import std::parallel, which the in-process compile does not load: a build.
    let mut b = cli::Batch::new("", "");
    b.add(
        "a short borrow sent, read from the receiver after the sender is gone",
        "import std::parallel::channel as *;\nfn main() i32 {\n    let ch = Channel::<&i32>::unbounded();\n    let rx = ch.receiver();\n    {\n        let b = Box::<i32>::new(52);\n        let tx = ch.sender();\n        let _ = tx.send(&*b);\n    }\n    let r = rx.recv().unwrap();\n    return *r;\n}\n",
        "destroyed at the end of this block",
    );
    b.add(
        "a short borrow pushed through a mutex guard",
        "import std::parallel::sync as *;\nfn main() i32 {\n    let m = Mutex::<Vector<&i32>>::new(Vector::<&i32>::new());\n    {\n        let b = Box::<i32>::new(52);\n        let mut g = m.lock();\n        g.push(&*b);\n    }\n    let g = m.lock();\n    return **g.at(0);\n}\n",
        "destroyed at the end of this block",
    );
    h::expect_build_errs(b);
}

// A map's and a set's iterators borrow the collection: they cannot outlive it or see it grow.
@test
fn map_iterators_borrow_the_map() {
    h::expect_err_msg(
        "a values iterator outliving its map",
        "fn main() i32 {\n    let mut it: MapValues<i32>;\n    {\n        let mut m = Map::<i32, i32>::new();\n        m.insert(3, 4);\n        it = m.values();\n    }\n    let mut t = 0;\n    while let Some(k) = it.next() { t += *k; }\n    return t;\n}\n",
        "destroyed at the end of this block",
    );
    h::expect_err_msg(
        "inserting while a keys iterator lives",
        "fn main(args: Vector<str>) i32 {\n    let mut m = Map::<u8, i32>::new();\n    m.insert(1, 2);\n    let mut it = m.keys();\n    for i in 0..args.len() { m.insert(i as u8, 0); }\n    let mut t = 0;\n    while let Some(k) = it.next() { t += *k as i32; }\n    return t;\n}\n",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
    h::expect_err_msg(
        "a set iterator returned from its set's function",
        "fn mk() MapKeys<i32> { let mut s = Set::<i32>::new(); s.insert(5); return s.iter(); }\nfn main() i32 { return 0; }\n",
        "returning a value borrowing from a local, which does not outlive the call",
    );
}

// A sub-view of a `[]mut T` reborrows it: the outer view cannot be written or handed on mutably while
// the sub-view lives.
@test
fn mut_view_sub_slices_reborrow() {
    h::expect_err_msg(
        "a write through a []mut while its sub-view lives",
        "fn main() i32 {\n    let mut a: [i32; 4] = [1, 2, 3, 4];\n    let x: []mut i32 = a;\n    let y = x[0..2];\n    x[0] = 9;\n    return y[0];\n}\n",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
    h::expect_err_msg(
        "a []mut and its shared sub-view passed together",
        "fn f(x: []mut i32, y: []i32) i32 {\n    x[0] = 9;\n    return y[0];\n}\nfn main() i32 {\n    let mut arr: [i32; 2] = [1, 2];\n    let x: []mut i32 = arr;\n    let y = x[0..2];\n    return f(x, y);\n}\n",
        "already borrowed as immutable",
    );
}

// An associated type holds what its conformance's type holds: an extend lifetime it names must be
// fixed by the target or the interface's arguments, and `T::Output` is `'static` only when `T` is.
@test
fn associated_type_lifetimes() {
    h::expect_err_msg(
        "an associated type naming an unconstrained extend lifetime",
        "interface Producer { type Output; }\nstruct P {}\nstruct Ref<'a> { pub r: &'a i32 }\nextend<'a> P as Producer { type Output = Ref<'a>; }\nfn main() i32 { return 0; }\n",
        "the lifetime 'a of this extend is named by an associated type",
    );
    h::expect_err_msg(
        "a projection passed where 'static is required",
        "fn keep<U: 'static>(u: U) { let _ = u; }\ninterface Producer { type Output; }\nstruct Ref<'a> { pub r: &'a i32 }\nstruct Q<'a> { pub q: &'a i32 }\nextend<'a> Q<'a> as Producer { type Output = Ref<'a>; }\nfn write_any<T: Producer>(t: T, x: T::Output) { let _ = t; keep(x); }\nfn main() i32 { return 0; }\n",
        "this value must satisfy 'static",
    );
}

// A constant is one value every task reaches: one holding an `UnsafeCell` must be `Sync`.
@test
fn interior_mutable_constants() {
    h::expect_err_msg(
        "a non-Sync cell constant",
        "struct MyCell { c: UnsafeCell<i64> }\nextend MyCell {\n    pub const fn new(v: i64) MyCell { return MyCell { c: UnsafeCell::<i64>::new(v) }; }\n}\nconst K: MyCell = MyCell::new(0);\nfn main() i32 { return 0; }\n",
        "a constant of type 'MyCell' holds an 'UnsafeCell' but is not 'Sync'",
    );
    h::expect_ok(
        "a Sync cell constant",
        "struct MyCell { c: UnsafeCell<i64> }\nunsafe extend MyCell as Sync {}\nextend MyCell {\n    pub const fn new(v: i64) MyCell { return MyCell { c: UnsafeCell::<i64>::new(v) }; }\n}\nconst K: MyCell = MyCell::new(0);\nfn main() i32 { return 0; }\n",
    );
}

// A by-value pattern cannot move an owning part out of a value whose type has a user `free`: that
// `free` would not run. Without a user `free` the parts move out and the rest drops per part.
@test
fn pattern_moves_from_user_free() {
    h::expect_err_msg(
        "a struct with a user free destructured by value",
        "struct H { pub name: String, pub n: i32 }\nextend H as Free { fn free(self: &mut Self) { let _ = self; } }\nfn drop_it(s: String) { let _ = s; }\nfn main() i32 {\n    let h = H { name: String::from_str(\"abc\"), n: 1 };\n    switch h {\n        H { name, n } => { drop_it(name); return n - 1; },\n    }\n    return 0;\n}\n",
        "cannot move a part out of a value whose type implements Free",
    );
    h::expect_err_msg(
        "an enum with a user free destructured by value",
        "enum E { S(String), N }\nextend E as Free { fn free(self: &mut Self) { let _ = self; } }\nfn drop_it(s: String) { let _ = s; }\nfn main() i32 {\n    let e = E::S(String::from_str(\"abc\"));\n    switch e {\n        S(s) => drop_it(s),\n        N => {},\n    }\n    return 0;\n}\n",
        "cannot move a part out of a value whose type implements Free",
    );
    h::expect_ok(
        "a struct without a user free destructured by value",
        "struct H { pub name: String, pub n: i32 }\nfn drop_it(s: String) { let _ = s; }\nfn main() i32 {\n    let h = H { name: String::from_str(\"abc\"), n: 1 };\n    switch h {\n        H { name, n } => { drop_it(name); return n - 1; },\n    }\n    return 0;\n}\n",
    );
}

// `*b` through `deref_mut` needs a mutable binding, and the write claims the Box exclusively.
@test
fn box_deref_mut_rules() {
    h::expect_err_msg(
        "an immutable Box written through *b",
        "fn main() i32 {\n    let b = Box::<i32>::new(52);\n    *b = 1;\n    return *b - 1;\n}\n",
        "cannot assign to this expression",
    );
    h::expect_err_msg(
        "a write through *b while a shared borrow lives",
        "fn main() i32 {\n    let mut b = Box::<i32>::new(52);\n    let x = &*b;\n    *b = 2;\n    return *x;\n}\n",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
}

// A store into a container field of a parameter follows that field's declared element lifetime.
@test
fn store_into_parameter_field_container() {
    h::expect_err_msg(
        "a 'b borrow pushed into a Vector<&'a i32> field",
        "struct H<'a> { pub v: Vector<&'a i32> }\nfn put<'a, 'b>(h: &mut H<'a>, x: &'b i32) { h.v.push(x); }\nfn main() i32 { return 0; }\n",
        "stored into caller-visible data",
    );
}

// A closure that writes its environment (an owned capture it mutates) is called only through a
// writable value: never through `&F` with a `fn move` bound, a shared reference to it, or `&dyn fn`.
@test
fn env_writing_closures_need_a_writable_value() {
    h::expect_err_msg(
        "a fn move bound called through a shared reference",
        "fn call_ref<F: fn move() usize>(f: &F) usize {\n    return (*f)();\n}\nfn main() i32 {\n    return 0;\n}\n",
        "cannot call this closure through a shared reference",
    );
    h::expect_err_msg(
        "a writing closure called through a shared reference",
        "fn main() i32 {\n    let mut s = String::from_str(\"a\");\n    let c = move fn() usize {\n        s.push_str(\"b\");\n        return s.len();\n    };\n    let r = &c;\n    return (*r)() as i32;\n}\n",
        "cannot call this closure through a shared reference",
    );
    h::expect_err_msg(
        "a writing closure viewed as &dyn fn",
        "fn run(f: &dyn fn() usize) usize {\n    return f();\n}\nfn main() i32 {\n    let mut s = String::from_str(\"a\");\n    let c = move fn() usize {\n        s.push_str(\"b\");\n        return s.len();\n    };\n    return run(&c) as i32;\n}\n",
        "cannot be viewed as '&dyn fn'",
    );
    h::expect_ok(
        "a plain fn bound and a reading closure through shared references",
        "fn call_ref<F: fn() usize>(f: &F) usize {\n    return (*f)();\n}\nfn main() i32 {\n    let k: usize = 3;\n    let d = fn() usize { return k; };\n    let rd = &d;\n    return ((*rd)() + call_ref(&d)) as i32 - 6;\n}\n",
    );
}

// A borrow made through `&'a dyn I` is the referent's, as through `&'a T`; a closure tying its
// result to its argument meets `F: fn(T) Option<U>`, and the call relates the two; an accessor
// indexing a raw-pointer field is not tied to `self`, as its dereference form is not.
@test
fn borrow_relations_through_dyn_bounds_and_raw_fields() {
    h::expect_ok(
        "a borrow through &'a dyn",
        "pub interface Named {\n    fn name(self: &Self) &i32;\n}\npub struct K { pub v: i32 }\npub struct Holder<'a> { pub r: &'a i32 }\nfn keep<'a>(h: &mut Holder<'a>, e: &'a dyn Named) {\n    h.r = e.name();\n}\nfn get<'a>(e: &'a dyn Named) &'a i32 {\n    return e.name();\n}\nextend K as Named {\n    pub fn name(self: &K) &i32 { return &self.v; }\n}\nfn main() i32 {\n    let k = K { v: 3 };\n    let z = 0;\n    let mut h = Holder { r: &z };\n    keep(&mut h, &k);\n    return *h.r + *get(&k) - 6;\n}\n",
    );
    h::expect_err_msg(
        "a borrow through a dyn view outlives its referent",
        "pub interface Named {\n    fn name(self: &Self) &i32;\n}\npub struct K { pub v: i32 }\nextend K as Named {\n    pub fn name(self: &K) &i32 { return &self.v; }\n}\nfn main() i32 {\n    let z = 0;\n    let mut r = &z;\n    {\n        let k = K { v: 3 };\n        let d: &dyn Named = &k;\n        r = d.name();\n    }\n    return *r - 3;\n}\n",
        "does not live long enough",
    );
    h::expect_ok(
        "a closure returning its borrowed argument",
        "fn fm<T, U, F: fn(T) Option<U>>(x: T, f: F) Option<U> {\n    return f(x);\n}\nfn main() i32 {\n    let s = String::from_str(\"abc\");\n    let o = fm(&s, |s: &String| Option::<&String>::Some(s));\n    return (o.unwrap().len() as i32) - 3;\n}\n",
    );
    h::expect_err_msg(
        "the call relates the bound's type parameters",
        "fn fm<T, U, F: fn(T) Option<U>>(x: T, f: F) Option<U> {\n    return f(x);\n}\nfn main() i32 {\n    let z = String::from_str(\"zz\");\n    let mut o = Option::<&String>::Some(&z);\n    {\n        let s = String::from_str(\"abc\");\n        o = fm(&s, |q: &String| Option::<&String>::Some(q));\n    }\n    return (o.unwrap().len() as i32) - 3;\n}\n",
        "does not live long enough",
    );
    h::expect_ok(
        "an index of a raw-pointer field",
        "struct It<'a> {\n    pub data: *const i32,\n    pub idx: usize,\n}\nextend<'a> It<'a> {\n    fn by_deref(self: &mut It<'a>) &'a i32 {\n        return unsafe &*(self.data + self.idx);\n    }\n    fn by_index(self: &mut It<'a>) &'a i32 {\n        return &unsafe self.data[self.idx];\n    }\n}\nfn main() i32 {\n    let a: [i32; 2] = [1, 2];\n    let mut it = It { data: &a[0], idx: 1 };\n    return *it.by_deref() + *it.by_index() - 4;\n}\n",
    );
}

@test
fn callable_value_coerces_view_arguments() {
    h::expect_ok(
        "fn pointer and closure coerce &Vector, &mut Vector, and array to slice views",
        M"(fn sum_slice(xs: []i32) i32 {
    let mut t: i32 = 0;
    for i in 0..xs.len() {
        t += xs[i];
    }
    return t;
}
fn bump_first(xs: []mut i32) {
    if xs.len() > 0 {
        xs[0] += 1;
    }
}
fn apply_ro(f: fn([]i32) i32, a: [i32; 3]) i32 {
    let mut v = Vector::<i32>::new();
    v.push(10);
    v.push(20);
    return f(&v) + f(a);
}
fn apply_mut(f: fn([]mut i32)) i32 {
    let mut v = Vector::<i32>::new();
    v.push(10);
    f(&mut v);
    return v[0];
}
fn main() i32 {
    let mut v = Vector::<i32>::new();
    v.push(10);
    v.push(20);
    let a: [i32; 3] = [1, 2, 3];
    let c = |xs: []i32| sum_slice(xs);
    let g: fn([]mut i32) = bump_first;
    g(&mut v);
    return apply_ro(sum_slice, a) + apply_mut(bump_first) + c(&v) - 78;
}
)",
    );
    h::expect_err_msg(
        "callable value rejects immutable &Vector for []mut i32 parameter",
        M"(fn bump(xs: []mut i32) {
    if xs.len() > 0 { xs[0] += 1; }
}
fn main() i32 {
    let f: fn([]mut i32) = bump;
    let v = Vector::<i32>::new();
    f(&v);
    return 0;
}
)",
        "mismatched types",
    );
}
