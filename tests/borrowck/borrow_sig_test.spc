// Signature ties of call results: elision ties a result to its single borrowing input only through the
// result's elided lifetime positions. A result without one (an owned `dyn`, a struct holding one) holds only
// `'static` borrows, which the callee's own return check enforces.
import tests::harness as h;

@test
fn an_owned_dyn_result_is_not_tied_to_its_input() {
    let c = h::compile(
        M"(interface I {
    fn f(self: &Self) i32;
}
struct A {
    pub n: i32,
}
extend A as I {
    pub fn f(self: &Self) i32 {
        return self.n;
    }
}
struct S {
    pub b: Option<Box<dyn I>>,
    pub n: i32,
}
fn mk(p: str) Box<dyn I> {
    return Box::<A>::new(A { n: p.len() as i32 });
}
fn wrap() Box<dyn I> {
    let name = String::from_str("x");
    let b = mk(name.as_str());
    return b;
}
fn make(p: str) S {
    return S { b: Option::<Box<dyn I>>::None, n: p.len() as i32 };
}
fn keep() S {
    let name = String::from_str("x");
    let s = make(name.as_str());
    return s;
}
fn main() i32 {
    return wrap().f() + keep().n - 2;
}
)",
        h::STAGE_TYPECHECK,
    );
    assert(c.ok(), "owned dyn and struct holding owned dyn outlive their borrowing inputs");

    // Contrast: a borrowed `&dyn I` result IS tied to its borrowing input and cannot outlive a local.
    let tied = h::compile(
        M"(interface I {
    fn f(self: &Self) i32;
}
struct A {
    pub n: i32,
}
extend A as I {
    pub fn f(self: &Self) i32 {
        return self.n;
    }
}
fn borrow_dyn<'a>(a: &'a A) &'a dyn I {
    return a;
}
fn escape() i32 {
    let r: &dyn I;
    {
        let a = A { n: 5 };
        r = borrow_dyn(&a);
    }
    return r.f();
}
fn main() i32 {
    return escape();
}
)",
        h::STAGE_TYPECHECK,
    );
    assert(!tied.ok() && tied.stage == h::STAGE_BORROWCK, "borrowed dyn result stays tied to its input");
    assert(
        tied.msg_has("does not live long enough") || tied.msg_has("dangling") || tied.msg_has("outlive"),
        "borrowed dyn reports lifetime error",
    );
}

@test
fn a_returned_owned_dyn_cannot_capture_a_borrow() {
    let c = h::compile(
        "fn mk(x: &i32) Box<dyn fn() i32> {\n    return Box::new(|| *x);\n}\n\nfn main() i32 {\n    let v = 3;\n    let f = mk(&v);\n    return f() - 3;\n}\n",
        h::STAGE_TYPECHECK,
    );
    assert(
        c.msg_has(
            "lifetime mismatch: the returned value's lifetime is not declared to outlive the return type's lifetime",
        ),
        "the callee rejects the borrowing closure",
    );
    let s = h::compile(
        "struct S {\n    pub b: Box<dyn fn() i32>,\n}\n\nfn mk(x: &i32) S {\n    return S { b: Box::new(|| *x) };\n}\n\nfn main() i32 {\n    let v = 3;\n    let s = mk(&v);\n    return (s.b)() - 3;\n}\n",
        h::STAGE_TYPECHECK,
    );
    assert(
        s.msg_has("lifetime mismatch: this argument's lifetime is not declared to outlive 'static"),
        "a field of an owned dyn takes only 'static borrows",
    );
}
