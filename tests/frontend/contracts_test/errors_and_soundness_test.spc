// Contract clause/ghost/spec syntax checks, unproved contract/heap/float errors,
// and negative prover soundness rejections.
import tests::harness as h;
import tests::cli_harness as cli;

@test
fn clauses_are_checked_like_conditions() {
    h::expect_err_msg(
        "a requires condition of another type",
        "fn f(x: u32) requires x {}\nfn main() i32 { f(1); return 0; }\n",
        "requires condition must be 'bool', found 'u32'",
    );
    h::expect_err_msg(
        "an ensures binder without a result",
        "fn f(x: u32) ensures |r| r > x {}\nfn main() i32 { f(1); return 0; }\n",
        "an 'ensures' binder names the result, and this function has no result",
    );
    h::expect_err_msg(
        "a decreases measure of another type",
        "fn f(x: u32) u32 decreases x > 0 { return x; }\nfn main() i32 { return f(1) as i32; }\n",
        "a 'decreases' measure must be an integer, found 'bool'",
    );
    h::expect_err_msg(
        "an invariant of a loop over a slice",
        "fn f(xs: []u32) u32 {\n    let mut t: u32 = 0;\n    for x in xs invariant t >= 0 { t = x; }\n    return t;\n}\nfn main() i32 { return 0; }\n",
        "a loop's 'invariant' or 'decreases' needs a 'while', a 'loop' or a 'for' over a range written in place",
    );
    h::expect_err_msg(
        "a measure on an interface's method without a body",
        "interface I { fn g(self: &Self, n: u32) u32 decreases n; }\nfn main() i32 { return 0; }\n",
        "a 'decreases' measure needs a body: this method has none",
    );
    h::expect_err_msg(
        "an unknown name in a requires condition",
        "fn f(x: u32) requires y > 0 {}\nfn main() i32 { f(1); return 0; }\n",
        "cannot find value 'y'",
    );
    h::expect_err_msg(
        "a proof by evaluation of a struct",
        "@prove_exhaustive\nstruct S {\n    x: u8,\n}\nfn main() i32 { return 0; }\n",
        "'@prove_exhaustive' may only be applied to a function with a body",
    );
    h::expect_err_msg("a contract without a body", "fn f(x: u32) requires x > 0;\n", "expected function body");
    let mut req_val = cli::Batch::new("", "");
    req_val.add(
        "a function with requires as a value",
        "fn inc(x: u32) u32 requires x < 100 { return x + 1; }\nfn main() i32 {\n    let g = inc;\n    return g(1) as i32;\n}\n",
        "a function with a 'requires' clause cannot be used as a value",
    );
    req_val.add(
        "a function with a requires clause in a constant's value",
        "fn put(a: &mut [u8; 4], i: usize) requires i < 4 { a[i] = 7; }\nconst TABLE: [fn(&mut [u8; 4], usize); 1] = [put];\nfn main() i32 { let mut a: [u8; 4] = [0, 0, 0, 0]; TABLE[0](&mut a, 1); return a[1] as i32 - 7; }\n",
        "a function with a 'requires' clause cannot be used as a value",
    );
    h::expect_build_errs(req_val);
    assert(
        !h::parse_has_error("extern \"C\" {\n    @trusted\n    fn g(x: u32) requires x > 0;\n}\n"),
        "a contract on an extern function",
    );
    assert(
        !h::parse_has_error("interface I {\n    fn g(self: &Self, x: u32) u32 requires x > 0 ensures |r| r < x;\n}\n"),
        "a contract on an interface's method",
    );
}

// Ghost code: only it names `int` and `nat` or calls a spec function, a lemma call is a statement, and
// an `assert .. by` block cannot leave.
@test
fn ghost_code_is_checked() {
    h::expect_err_msg("a lemma with a return type", "lemma l(x: u32) u32 {}\n", "a lemma has no return type");
    assert(
        !h::parse_has_error("spec fn s(x: nat) int { return x; }\nlemma l(x: nat) ensures s(x) >= 0 {}\n"),
        "a spec function and a lemma",
    );
    h::expect_err_msg(
        "an int parameter of a function",
        "fn f(x: int) {}\nfn main() i32 { return 0; }\n",
        "'int' is a specification type: only ghost code can name it",
    );
    h::expect_err_msg(
        "a nat local of a function",
        "fn main() i32 {\n    let x: nat = 1;\n    return 0;\n}\n",
        "'nat' is a specification type: only ghost code can name it",
    );
    h::expect_err_msg(
        "a spec function called by a function",
        "spec fn s(x: u32) u32 { return x; }\nfn main() i32 { return s(1) as i32; }\n",
        "a spec function can only be called from ghost code",
    );
    h::expect_err_msg(
        "a lemma call as a value",
        "lemma l() {}\nfn main() i32 {\n    let x = l();\n    return 0;\n}\n",
        "a lemma call is a statement of its own: it has no value",
    );
    h::expect_err_msg(
        "a return in an assert-by block",
        "fn main() i32 {\n    assert true by { return 1; };\n    return 0;\n}\n",
        "an 'assert .. by' block cannot return: ghost code never runs",
    );
}

// The obligations the prover cannot prove, each reported where the claim fails.
@test
fn unproved_contracts_are_errors() {
    let mut b = cli::Batch::new("", "");
    b.add_at(
        "a variant a disjunction of variant literals leaves open",
        M"(enum E {
    A,
    B(u64),
}
fn either(e: E, x: u64)
    requires e == E::A || e == E::B(x)
{
    if let E::B(y) = e {
        assert y == x by {};
    } else {
        assert false by {};
    }
}
fn main() i32 {
    either(E::A, 1);
    return 0;
}
)",
        "cannot prove this 'assert'",
        "11:9",
    );
    b.add_at(
        "a cmp that writes memory",
        M"(static mut SEEN: *mut u32 = null;

struct P {
    pub a: u8,
}

extend P as Eq {}

extend P as Ord {
    pub fn cmp(self: &P, other: &P) i32 {
        unsafe *SEEN = 1;
        return (self.a > other.a) as i32 - (self.a < other.a) as i32;
    }
}

fn main() i32 {
    let p = P { a: 1 };
    return p.cmp(&p);
}
)",
        "cannot prove that this 'cmp' writes no memory",
        "10:12",
    );
    b.add_at(
        "a cmp against the derived order",
        M"(struct P {
    pub a: u8,
}

extend P as Eq {}

extend P as Ord {
    pub fn cmp(self: &P, other: &P) i32 {
        if self.a < other.a {
            return 1;
        }
        if self.a > other.a {
            return -1;
        }
        return 0;
    }
}

fn main() i32 {
    let p = P { a: 1 };
    return p.cmp(&p);
})",
        "cannot prove the interface's 'ensures' at this return",
        "10:13",
    );
    b.add_at(
        "an order that is not transitive",
        M"(struct Q {
    pub a: u8,
}

extend Q as Eq {}

extend Q as Ord {
    spec fn less(self: &Q, other: &Q) bool {
        return self.a != other.a;
    }

    pub fn cmp(self: &Q, other: &Q) i32 {
        return if self.a != other.a {
            -1
        } else {
            0
        };
    }

    lemma less_irrefl(a: &Q) {}

    lemma less_trans(a: &Q, b: &Q, c: &Q) {}

    lemma less_total(a: &Q, b: &Q) {}

    lemma less_equiv(a: &Q, b: &Q, c: &Q) {}
}

fn main() i32 {
    let q = Q { a: 1 };
    return q.cmp(&q);
})",
        "cannot prove the interface's 'ensures' at this return",
        "22:5",
    );
    b.add(
        "an ensures the result breaks",
        "fn f(x: u32) u32 ensures |r| r > x { return x; }\nfn main() i32 { return f(1) as i32; }\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "an opaque spec function that names a block",
        "@opaque\nspec fn holds(p: *mut u64) bool {\n    return p != null && Global::owns(p, 8, 8);\n}\nfn dup(p: *mut u64) (*mut u64, *mut u64)\n    requires holds(p)\n    ensures |r| holds(r.0) && holds(r.1)\n{\n    return (p, p);\n}\nfn main() i32 { return 0; }\n",
        "an '@opaque' spec function cannot name blocks",
    );
    b.add(
        "a call of a function without a contract that may panic",
        "fn g(x: u32) u32 {\n    if x == 3 {\n        panic(\"three\");\n    }\n    return x;\n}\nfn f(x: u32) u32 panics if false { return g(x); }\nfn main() i32 { return f(1) as i32; }\n",
        "cannot prove that 'g' does not panic at this call",
    );
    b.add(
        "an operation of a function with contracts that may overflow",
        "fn f(a: u32, b: u32) u32 ensures |r| r >= a { return a + b; }\nfn main() i32 { return f(1, 2) as i32; }\n",
        "cannot prove that this operation does not overflow",
    );
    b.add(
        "a product of a call's unknown result",
        "fn fact(n: u32) u32 requires n <= 10 decreases n {\n    if n == 0 { return 1; }\n    return n * fact(n - 1);\n}\nfn main() i32 { return fact(3) as i32; }\n",
        "cannot prove that this operation does not overflow",
    );
    b.add(
        "an invariant false when the loop starts",
        "fn f(n: u32) u32 {\n    let mut k: u32 = 0;\n    while k < n invariant k == 1 { k += 1; }\n    return k;\n}\nfn main() i32 { return f(3) as i32; }\n",
        "cannot prove that this 'invariant' holds when the loop starts",
    );
    b.add(
        "an invariant that holds at the start only",
        "fn f(n: u32) u32 requires n < 100 {\n    let mut k: u32 = 0;\n    while k < n invariant k == 0 { k += 1; }\n    return k;\n}\nfn main() i32 { return f(3) as i32; }\n",
        "cannot prove that this 'invariant' holds after an iteration",
    );
    b.add(
        "a call that breaks the callee's requires",
        "fn inc(x: u32) u32 requires x < 100 { return x + 1; }\nfn main() i32 { return inc(200) as i32; }\n",
        "cannot prove the 'requires' of 'inc' at this call",
    );
    b.add(
        "a closure's call that breaks the callee's requires",
        "fn inc(x: u32) u32 requires x < 100 { return x + 1; }\nfn main() i32 {\n    let c = || inc(500);\n    return c() as i32;\n}\n",
        "cannot prove the 'requires' of 'inc' at this call",
    );
    b.add(
        "a measure that does not decrease",
        "fn spin(n: u32) u32 decreases n { return spin(n); }\nfn main() i32 { return spin(1) as i32; }\n",
        "cannot prove that the 'decreases' measure decreases at this call",
    );
    b.add(
        "a contract that prints",
        "fn noisy() bool { println(\"x\"); return true; }\nfn f(x: u32) u32 requires noisy() { return x; }\nfn main() i32 { return 0; }\n",
        "a contract must only compute its condition",
    );
    b.add(
        "a trusted extern function's requires at a call",
        "extern \"C\" {\n    @trusted\n    fn labs(x: i64) i64 requires x > 0 ensures |r| r == x;\n}\nfn f(a: i64) i64 { return unsafe labs(a); }\nfn main() i32 { return f(1) as i32 - 1; }\n",
        "cannot prove the 'requires' of 'labs' at this call",
    );
    b.add(
        "a shared borrow of a cell's holder",
        "import std::mem::cell;\nstruct S { pub c: cell::Cell<u32> }\nfn bump(s: &S) {\n    s.c.set(s.c.get() + 1);\n}\nfn f() u32 ensures |r| r == 1 {\n    let s = S { c: cell::Cell::<u32>::new(1) };\n    bump(&s);\n    return s.c.get();\n}\nfn main() i32 { return f() as i32; }\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "a field a method call changes",
        "struct P { v: u32 }\nextend P {\n    fn bump(self: &mut P) requires self.v < 10 { self.v += 1; }\n}\nfn f() u32 ensures |r| r == 1 {\n    let mut p = P { v: 1 };\n    p.bump();\n    return p.v;\n}\nfn main() i32 { return f() as i32; }\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "a lemma over a function that writes through a `&mut` argument",
        "const fn set7(x: &mut u32) {\n    *x = 7;\n}\nconst fn f(v: u32) u32 {\n    let mut r = v;\n    set7(&mut r);\n    return r;\n}\nlemma kept(v: u32) ensures f(v) == v {}\nfn main() i32 { return f(1) as i32; }\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "an ensures that compares with a wrong option",
        "fn f(v: u64) Option<u64> ensures |r| r == Some(v) { return Some(v ^ 1); }\nfn main() i32 { return f(1).is_some() as i32; }\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "a lemma over a function that writes through a `[]mut` argument",
        "const fn set5(d: []mut u64) {\n    d[0] = 5;\n}\nconst fn f(x: u64) u64 {\n    let mut a: [u64; 2] = [x, x];\n    set5(a);\n    return a[0];\n}\nlemma kept(x: u64) ensures f(x) == x {}\nfn main() i32 { return f(1) as i32; }\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "a lemma over a function that writes through a raw pointer of a `[]mut` argument",
        "const fn set5(d: []mut u64) {\n    unsafe d.ptr[0] = 5;\n}\nconst fn f(x: u64) u64 {\n    let mut a: [u64; 2] = [x, x];\n    set5(a);\n    return a[0];\n}\nlemma kept(x: u64) ensures f(x) == x {}\nfn main() i32 { return f(1) as i32; }\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "an ensures over an array field lent as a `[]mut`",
        "fn setw(d: []mut u64) {\n    d[0] = 5;\n}\nstruct S { w: [u64; 2] }\nfn f(s: &mut S) ensures s.w[0] == old(s.w[0]) {\n    setw(s.w);\n}\nfn main() i32 {\n    let mut s = S { w: [0, 0] };\n    f(&mut s);\n    return s.w[0] as i32;\n}\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "an array read after two writes through one view",
        "fn inc(s: []mut u64) requires s.len() == 2 && s[0] < 100 ensures s[0] == old(s[0]) + 1 && s[1] == old(s[1]) {\n    s[0] = s[0] + 1;\n}\nfn f() u64 ensures |r| r == 1 {\n    let mut a: [u64; 2] = [0, 0];\n    let s: []mut u64 = a;\n    inc(s);\n    inc(s);\n    return a[0];\n}\nfn main() i32 { return f() as i32; }\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "a false law over exact integers of fixed-width values",
        "lemma mid(a: u64, b: u64) ensures ((a & b) + ((a ^ b) >> 1)) as int == (a as int + b as int + 1) / 2 {}\nfn main() i32 { return 0; }\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "an ensures over a local array lent as a `[]mut`",
        "fn setw(d: []mut u64) {\n    d[0] = 5;\n}\nfn h(x: u64) u64 ensures |r| r == x {\n    let mut a: [u64; 2] = [x, x];\n    setw(a);\n    return a[0];\n}\nfn main() i32 { return h(1) as i32; }\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "a loop measure that grows",
        "fn f(n: u32) u32 {\n    let mut k = n;\n    while k < 100 decreases k { k += 1; }\n    return k;\n}\nfn main() i32 { return f(1) as i32; }\n",
        "cannot prove that this 'decreases' measure decreases in each iteration",
    );
    b.add(
        "a loop without a measure in a function with one",
        "fn f(n: u32) u32 decreases n {\n    let mut j: u32 = 0;\n    while j < 10 { j += 1; }\n    return j;\n}\nfn main() i32 { return f(1) as i32; }\n",
        "this loop needs a 'decreases' measure: its function has one",
    );
    b.add(
        "a mutual recursion through a function without a measure",
        "fn ping(n: u32) u32 decreases n { return pong(n); }\nfn pong(n: u32) u32 {\n    if n == 0 { return 0; }\n    return ping(n - 1);\n}\nfn main() i32 { return ping(2) as i32; }\n",
        "'pong' calls back into this function and has no 'decreases' measure",
    );
    b.add(
        "a mutual recursion whose measure stays",
        "fn even(n: u32) bool decreases n {\n    if n == 0 { return true; }\n    return odd(n);\n}\nfn odd(n: u32) bool decreases n {\n    if n == 0 { return false; }\n    return even(n - 1);\n}\nfn main() i32 { return even(2) as i32; }\n",
        "cannot prove that the 'decreases' measure decreases at this call of 'odd'",
    );
    b.add(
        "a counterexample over small domains",
        "fn f(x: u8, y: u8) bool ensures |r| r { return (x ^ y) != 3; }\nfn main() i32 { return f(1, 1) as i32; }\n",
        "for example: x = 0, y = 3",
    );
    b.add(
        "a counterexample of an overflow",
        "fn f(a: u32, b: u32) u32 ensures |r| r >= a { return a + b; }\nfn main() i32 { return f(1, 2) as i32; }\n",
        "for example: a = 4294967295, b = 1",
    );
    // The arithmetic's model is a candidate: no end of `x`'s range, 0 or 1 breaks the clause.
    b.add(
        "a counterexample from the arithmetic's model",
        "fn f(x: u64) u64 requires x > 1000 ensures |r| r != 5000 { return x; }\nfn main() i32 { return (f(2000) - 2000) as i32; }\n",
        "for example: x = 5000",
    );
    // `x <= y` gives no model where the remainders must agree: the combination merges nothing.
    b.add(
        "operands the rows do not make equal",
        "fn f(x: u64, y: u64) bool requires x <= y ensures |r| r { return x % 7 == y % 7; }\nfn main() i32 { return f(9, 9) as i32 - 1; }\n",
        "cannot prove this 'ensures' clause",
    );
    // `k < 4` leaves `k` negative: a function with contracts proves each check of its body.
    b.add(
        "a signed index the requires leave negative",
        "fn at(a: [u32; 4], k: i32) u32 requires k < 4 { return a[k]; }\nfn main() i32 { return at([1, 2, 3, 4], 3) as i32 - 4; }\n",
        "for example: k = -1",
    );
    // `u128::MAX + 1` overflows: the counterexample is a 128-bit value.
    b.add(
        "a wide integer's overflow",
        "fn f(a: u128, b: u128) u128 ensures |r| r >= a { return a + b; }\nfn main() i32 { return f(1, 2) as i32 - 3; }\n",
        "for example: a = 340282366920938463463374607431768211455, b = 1",
    );
    // `k < 4` leaves `k` free: no product rows, and `999 * 3` breaks the clause.
    b.add(
        "a product of an operand the requires leave free",
        "fn f(a: u64, k: u64) u64 requires a < 1000, k < 4 ensures |r| r < 2000 { return a * k; }\nfn main() i32 { return f(1, 1) as i32 - 1; }\n",
        "cannot prove this 'ensures' clause",
    );
    // A truncated remainder takes the dividend's sign: `-5 % 13` is -5, `21 % 13` is 8.
    b.add(
        "remainders across zero",
        "fn f(x: i64, y: i64) bool requires x > -1000, x < 1000, y == x + 26 ensures |r| r { return x % 13 == y % 13; }\nfn main() i32 { return f(1, 27) as i32 - 1; }\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "a wide remainder's counterexample",
        "fn f(a: u128) u128 ensures |r| r < 8 { return a % 16; }\nfn main() i32 { return f(3) as i32 - 3; }\n",
        "for example: a = 8",
    );
    b.add(
        "a call over different arguments",
        "const fn h(x: u32) u32 { return x / 2; }\nfn f(a: u32, b: u32) bool requires b < 100, a == b + 1 ensures |r| r { return h(a) == h(b); }\nfn main() i32 { return f(3, 2) as i32 - 1; }\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "a conformance's requires stronger than its interface's",
        "interface C {\n    fn get(self: &Self, k: u32) u32 requires k < 10 ensures |r| r <= k;\n}\nstruct A {}\nextend A as C {\n    fn get(self: &Self, k: u32) u32 requires k < 5 { return k; }\n}\nfn main() i32 { return 0; }\n",
        "cannot prove this 'requires' from the interface's 'requires'",
    );
    b.add(
        "a conformance's result weaker than its interface's",
        "interface C {\n    fn get(self: &Self, k: u32) u32 requires k < 10 ensures |r| r <= k;\n}\nstruct A {}\nextend A as C {\n    fn get(self: &Self, k: u32) u32 { return k + 1; }\n}\nfn main() i32 { return 0; }\n",
        "cannot prove the interface's 'ensures' at this return",
    );
    b.add(
        "a call through dyn that breaks the interface's requires",
        "interface C {\n    fn get(self: &Self, k: u32) u32 requires k < 10 ensures |r| r <= k;\n}\nstruct A {}\nextend A as C {\n    fn get(self: &Self, k: u32) u32 { return k; }\n}\nfn f(x: &dyn C) u32 { return x.get(20); }\nfn main() i32 { return f(&A {}) as i32; }\n",
        "cannot prove the 'requires' of 'get' at this call",
    );
    b.add(
        "a bit operation's counterexample from the bits' model",
        "fn f(x: u32, y: u32) u32 ensures |r| r == x { return x ^ y; }\nfn main() i32 { return f(1, 0) as i32 - 1; }\n",
        "for example: x = 1, y = 4294967295",
    );
    b.add(
        "a wrapping sum past the maximum",
        "fn f(x: u32) u32 ensures |r| r > x { return x.wrapping_add(1); }\nfn main() i32 { return f(1) as i32 - 2; }\n",
        "for example: x = 4294967295",
    );
    b.add(
        "wrapping sums of other terms",
        "lemma l(a: u64, b: u64, c: u64) ensures a.wrapping_add(b).wrapping_add(c) == a.wrapping_add(b.wrapping_add(b)) {}\nfn main() i32 { return 0; }\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "wrapping sums of other constants",
        "lemma l(a: u64, b: u64) ensures a.wrapping_add(3).wrapping_add(b) == b.wrapping_add(a.wrapping_add(4)) {}\nfn main() i32 { return 0; }\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "a rotation the other rotation does not undo",
        "fn f(x: u32, n: u32) u32 ensures |r| r == x { return x.rotate_left(n).rotate_left(n); }\nfn main() i32 { return f(1, 0) as i32 - 1; }\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "an index past a view's length in a function with contracts",
        "fn f(v: []u8) u8 requires v.len() == 1 { return v[5]; }\nfn main() i32 { return 0; }\n",
        "cannot prove that this index is in bounds",
    );
    b.add(
        "a loop that lends a local to a call keeps none of its values",
        "fn put(v: &mut Vector<u8>)\n    requires v.len() < 100\n    ensures v.len() == old(v.len()) + 1\n{\n    v.push(1);\n}\nfn f() usize\n    ensures |r| r == 0\n{\n    let mut v = Vector::<u8>::new();\n    for i in 0usize..3\n        invariant i <= 3\n    {\n        if v.len() < 50 {\n            put(&mut v);\n        }\n    }\n    return v.len();\n}\nfn main() i32 {\n    return f() as i32;\n}\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "a `&mut` parameter's target lent to a call holds the callee's value",
        "struct C {\n    n: u32,\n}\nfn bump(c: &mut C)\n    requires c.n < 100\n    ensures c.n == old(c.n) + 1\n{\n    c.n = c.n + 1;\n}\nfn f(c: &mut C)\n    requires c.n < 100\n    ensures c.n == old(c.n)\n{\n    bump(c);\n}\nfn main() i32 { return 0; }\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "a member lent to a call holds the callee's value",
        "import std::spec::seq as *;\nstruct P {\n    v: Vector<u8>,\n}\nfn put(v: &mut Vector<u8>) requires v.len() < 100 ensures v.view() == old(v.view()).push(1) {\n    v.push(1);\n}\nfn f() usize ensures |r| r == 0 {\n    let mut q = P { v: Vector::<u8>::new() };\n    put(&mut q.v);\n    return q.v.len();\n}\nfn main() i32 { return 0; }\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "an instance at a deep trigger that does not give the claim",
        "@trusted\nspec fn f(x: int) int;\n@trusted\nspec fn g(x: int) int;\nlemma deep(a: int) requires forall k in 0 as int..10 { f(g(k) + 1) >= 3 } requires 0 <= a && a < 10 ensures f(g(a) + 1) >= 4 {}\nfn main() i32 { return 0; }\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "a product's monotonicity without the factor's sign",
        "lemma mono(a: int, b: int, c: int) requires a <= c ensures a * b <= c * b {}\nfn main() i32 { return 0; }\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "an insertion past a vector's end in a function with contracts",
        "fn f(v: &mut Vector<u8>) requires v.len() == 1 {\n    v.insert(3, 0);\n}\nfn main() i32 { return 0; }\n",
        "cannot prove that 'insert' does not panic at this call",
    );
    b.add(
        "a write through a reborrow of the parameter whose view the ensures reads",
        "import std::spec::seq as *;\nfn f(a: []mut u8) requires a.len() == 3 ensures a.view()[1] == 5 {\n    a[1] = 5;\n    let s = &mut a[0..3];\n    s[1] = 0;\n}\nfn main() i32 { return 0; }\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "a range past a view's length in a function with contracts",
        "fn f(v: []u8) u8 requires v.len() == 4 { let s = &v[1..9]; return s[0]; }\nfn main() i32 { return 0; }\n",
        "cannot prove that this index is in bounds",
    );
    b.add(
        "a method that breaks its struct's invariant",
        "struct C\n    invariant self.n <= self.max\n{\n    n: u32,\n    max: u32,\n}\nextend C {\n    fn bump(self: &mut C) {\n        self.n += 1;\n    }\n}\nfn main() i32 { return 0; }\n",
        "cannot prove the invariant of 'C' at this return",
    );
    b.add(
        "a literal that breaks its struct's invariant",
        "struct C\n    invariant self.n <= self.max\n{\n    n: u32,\n    max: u32,\n}\nfn make() C {\n    return C { n: 5, max: 3 };\n}\nfn main() i32 { return make().n as i32; }\n",
        "cannot prove the invariant of 'C' at this return",
    );
    b.add(
        "a wrapper struct that breaks a field's invariant",
        "struct C\n    invariant self.n <= self.max\n{\n    n: u32,\n    max: u32,\n}\nstruct W {\n    c: C,\n}\nextend W {\n    fn bad(self: &mut W) {\n        self.c.n = self.c.max + 1;\n    }\n}\nfn main() i32 { return 0; }\n",
        "cannot prove the invariant of 'W' at this return",
    );
    b.add(
        "a wrapper struct's field invariant is not vacuous",
        "struct C\n    invariant self.n <= self.max\n{\n    n: u32,\n    max: u32,\n}\nstruct W {\n    c: C,\n}\nextend W {\n    fn bad(self: &mut W) ensures 1 == 2 {\n        self.c.n = 0;\n    }\n}\nfn main() i32 { return 0; }\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "a call that receives a value whose invariant is broken",
        "struct C\n    invariant self.n <= self.max\n{\n    n: u32,\n    max: u32,\n}\nfn look(c: &C) {}\nfn f(c: &mut C) {\n    c.n = c.max + 1;\n    look(c);\n    c.n = 0;\n}\nfn main() i32 { return 0; }\n",
        "cannot prove the invariant of 'C' at this call",
    );
    b.add(
        "an operation that may panic while an invariant is broken",
        "struct C\n    invariant self.n <= self.max\n{\n    n: u32,\n    max: u32,\n}\nfn f(c: &mut C, d: u32) u32 {\n    c.n = c.max + 1;\n    let q = 10 / d;\n    c.n = 0;\n    return q;\n}\nfn main() i32 { return 0; }\n",
        "cannot prove the invariant of 'C' where this operation may panic",
    );
    b.add(
        "an index past an owned block",
        "import std::spec::seq as *;\nstruct B {\n    @owned\n    p: *mut u32,\n    cap: usize,\n}\nfn f(b: &mut B) requires block(b.p).len() >= 2 {\n    unsafe b.p[2] = 1;\n}\nfn main() i32 { return 0; }\n",
        "cannot prove that this index is inside the block of the '@owned' field",
    );
    b.add(
        "a write through a copy of an owned field",
        "import std::spec::seq as *;\nstruct B {\n    @owned\n    p: *mut u32,\n    cap: usize,\n}\nfn f(b: &mut B, x: u32) requires block(b.p).len() >= 1 ensures block(b.p)[0] == x {\n    unsafe b.p[0] = x;\n    let q = b.p;\n    unsafe q[0] = 0;\n}\nfn main() i32 { return 0; }\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "another pointer stored in an owned field",
        "import std::spec::seq as *;\nstruct B {\n    @owned\n    p: *mut u32,\n    cap: usize,\n}\nfn f(b: &mut B, q: *mut u32) requires block(b.p).len() >= 1 ensures block(b.p).len() >= 1 {\n    b.p = q;\n}\nfn main() i32 { return 0; }\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "a new element of a reallocated block",
        "import std::spec::seq as *;\nstruct B {\n    @owned\n    p: *mut u32,\n    cap: usize,\n}\nfn f(b: &mut B, x: u32) requires block(b.p).len() == b.cap as nat && b.cap > 0 && b.cap < 1000 ensures block(b.p)[old(b.cap) as int] == x {\n    unsafe b.p[0] = x;\n    let mut g = Global {};\n    b.p = unsafe g.realloc(b.p, b.cap * 4, b.cap * 8, 4) as *mut u32;\n}\nfn main() i32 { return 0; }\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "a call where the callee's 'panics if' may hold",
        "fn at(xs: []u32, i: usize) u32\n    panics if i >= xs.len()\n{\n    if i >= xs.len() {\n        panic(\"at: out of bounds\");\n    }\n    return xs[i];\n}\nfn bad(xs: []u32) u32\n    requires xs.len() > 2\n{\n    return at(xs, 5);\n}\nfn main() i32 { return 0; }\n",
        "cannot prove that 'at' does not panic at this call",
    );
    b.add(
        "a panic where the 'panics if' is false",
        "fn f(x: u32) u32\n    panics if x > 10\n{\n    if x > 5 {\n        panic(\"no\");\n    }\n    return x;\n}\nfn main() i32 { return 0; }\n",
        "cannot prove that this panic is unreachable",
    );
    b.add(
        "an overflow where the 'panics if' is false",
        "fn h(x: u8) u8\n    panics if x == 255\n{\n    return x + 2;\n}\nfn main() i32 { return 0; }\n",
        "cannot prove that this operation does not overflow",
    );
    b.add(
        "a conformance that may panic where its interface does not",
        "interface C {\n    fn get(self: &Self, k: u32) u32 panics if k > 9;\n}\nstruct A {}\nextend A as C {\n    fn get(self: &Self, k: u32) u32\n        panics if k > 5\n    {\n        if k > 5 {\n            panic(\"big\");\n        }\n        return k;\n    }\n}\nfn main() i32 { return 0; }\n",
        "cannot prove this 'panics if' from the interface's 'panics if'",
    );
    b.add(
        "an invariant broken where an operation may panic under the 'panics if'",
        "struct C\n    invariant self.n <= self.max\n{\n    n: u32,\n    max: u32,\n}\nextend C {\n    fn reset(self: &mut C, k: u32)\n        panics if k == 0\n    {\n        self.n = 1;\n        self.max = 0;\n        let q = 10 / k;\n        self.n = q - q;\n    }\n}\nfn main() i32 { return 0; }\n",
        "cannot prove the invariant of 'C' where this operation may panic",
    );
    b.add(
        "an invariant the check at a call could not prove is not assumed after it",
        "struct C\n    invariant self.n <= self.max\n{\n    n: u32,\n    max: u32,\n}\n\nfn other()\n    ensures true\n{\n    let _x = 1;\n}\n\nfn bad() u32\n    ensures |r| r == 1\n{\n    let mut c = C { n: 0, max: 5 };\n    c.n = 100;\n    other();\n    c.n = 0;\n    return 2;\n}\n\nfn main() i32 {\n    return bad() as i32 - 2;\n}\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "a receiver whose borrow a returned reference keeps",
        "struct P {\n    x: u32,\n    v: Vector<u32>,\n}\nextend P {\n    fn xr(self: &mut P) &mut u32 {\n        return &mut self.x;\n    }\n}\nfn other() {\n    print(\"\");\n}\nfn lent() u32 ensures |r| r == 1 {\n    let mut p = P { x: 1, v: Vector::<u32>::new() };\n    let r = p.xr();\n    *r = 7;\n    other();\n    return p.x;\n}\nfn main() i32 { return 0; }\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "a write through an alias of a raw pointer",
        "fn f(p: *mut u32, q: *mut u32) ensures true {\n    unsafe {\n        p[0] = 1;\n        q[0] = 2;\n        assert(p[0] == 1);\n    }\n}\nfn main() i32 { return 0; }\n",
        "cannot prove that this check holds",
    );
    b.add(
        "a union member read by the index of another member's layout",
        "struct A2 {\n    x: u64,\n    y: u64,\n}\nstruct B2 {\n    p: u32,\n    q: u32,\n    r: u64,\n}\nunion U {\n    a: A2,\n    b: B2,\n}\nfn f() u32 ensures |r| r == 9 {\n    let mut u = U { b: B2 { p: 1, q: 2, r: 3 } };\n    unsafe u.a = A2 { x: 5, y: 9 };\n    return unsafe u.b.q;\n}\nfn main() i32 { return 0; }\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "a call past an interface spec function's default body",
        "interface Sized {\n    spec fn cap() u32;\n    spec fn fits(x: u32) bool {\n        return x < Self::cap();\n    }\n    fn put(self: &Self, x: u32) u32\n        requires Self::fits(x);\n}\nstruct Small {}\nextend Small as Sized {\n    spec fn cap() u32 {\n        return 4;\n    }\n    fn put(self: &Small, x: u32) u32\n        requires Self::fits(x)\n    {\n        return x;\n    }\n}\nstruct Wide {}\nextend Wide as Sized {\n    spec fn cap() u32 {\n        return 100;\n    }\n    spec fn fits(x: u32) bool {\n        return x <= Self::cap();\n    }\n    fn put(self: &Wide, x: u32) u32\n        requires Self::fits(x)\n    {\n        return x;\n    }\n}\nfn main() i32 {\n    return Small {}.put(4) as i32;\n}\n",
        "cannot prove the 'requires' of 'put' at this call",
    );
    b.add(
        "a call past an interface spec function's override",
        "interface Sized {\n    spec fn cap() u32;\n    spec fn fits(x: u32) bool {\n        return x < Self::cap();\n    }\n    fn put(self: &Self, x: u32) u32\n        requires Self::fits(x);\n}\nstruct Small {}\nextend Small as Sized {\n    spec fn cap() u32 {\n        return 4;\n    }\n    fn put(self: &Small, x: u32) u32\n        requires Self::fits(x)\n    {\n        return x;\n    }\n}\nstruct Wide {}\nextend Wide as Sized {\n    spec fn cap() u32 {\n        return 100;\n    }\n    spec fn fits(x: u32) bool {\n        return x <= Self::cap();\n    }\n    fn put(self: &Wide, x: u32) u32\n        requires Self::fits(x)\n    {\n        return x;\n    }\n}\nfn main() i32 {\n    return Wide {}.put(101) as i32;\n}\n",
        "cannot prove the 'requires' of 'put' at this call",
    );
    b.add(
        "a carry claimed of a borrow",
        "fn add_carry(a: u64, b: u64, c: *mut u64) u64\n    requires c != null\n    ensures |r| (unsafe *c) as int * 18446744073709551616 + r as int == a as int + b as int\n{\n    let s = a.wrapping_add(b);\n    unsafe *c = (a < b) as u64;\n    return s;\n}\nfn main() i32 { return 0; }\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "an invariant that reads memory through a raw pointer",
        "struct T\n    invariant unsafe *self.p == 7\n{\n    p: *mut u64,\n}\nfn main() i32 { return 0; }\n",
        "cannot prove that this read of an invariant lies inside a block it holds",
    );
    b.add(
        "an invariant that reads memory through a raw pointer in a spec function",
        "spec fn at(p: *mut u64) u64 {\n    return unsafe *p;\n}\nstruct T\n    invariant at(self.p) == 7\n{\n    p: *mut u64,\n}\nfn main() i32 { return 0; }\n",
        "cannot prove that this read of an invariant lies inside a block it holds",
    );
    b.add(
        "a write through a shared borrow into a block its invariant reads",
        "struct T\n    invariant self.p != null && Global::owns(self.p as *mut void, 8, 8) && unsafe *self.p == 7\n{\n    p: *mut u64,\n}\nfn f(t: &T) {\n    let q = t.p;\n    unsafe *q = 5;\n}\nfn main() i32 { return 0; }\n",
        "cannot prove that this write lies outside the blocks a shared parameter lends",
    );
    b.add(
        "a write through a mutable borrow that breaks an invariant that reads memory",
        "struct T\n    invariant self.p != null && Global::owns(self.p as *mut void, 8, 8) && unsafe *self.p == 7\n{\n    p: *mut u64,\n}\nfn f(t: &mut T) {\n    let q = t.p;\n    unsafe *q = 5;\n}\nfn main() i32 { return 0; }\n",
        "cannot prove the invariant of 'T' at this return",
    );
    b.add(
        "a writing callee given a pointer into a block a shared borrow lends",
        "struct T\n    invariant self.p != null && Global::owns(self.p as *mut void, 8, 8) && unsafe *self.p == 7\n{\n    p: *mut u64,\n}\nfn w(q: *mut u64)\n    requires q != null\n{\n    unsafe *q = 5;\n}\nfn f(t: &T) {\n    w(t.p);\n}\nfn main() i32 { return 0; }\n",
        "cannot prove that this call gets no pointer into the blocks a shared parameter lends",
    );
    b.add(
        "a mutable borrow into a block a shared borrow lends",
        "struct T\n    invariant self.p != null && Global::owns(self.p as *mut void, 8, 8) && unsafe *self.p == 7\n{\n    p: *mut u64,\n}\nfn set(r: &mut u64) {\n    *r = 5;\n}\nfn f(t: &T) {\n    set(&mut unsafe *t.p);\n}\nfn main() i32 { return 0; }\n",
        "cannot prove that this mutable borrow lies outside the blocks a shared parameter lends",
    );
    b.add(
        "an ensures clause of several results that does not hold",
        "fn f(x: u32) (u32, u32) requires x < 9 ensures |r| r.1 == x { return x, x + 1; }\nfn main() i32 { let (a, _) = f(1); return a as i32; }\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "a quantified claim whose indexes may name one block",
        "import std::spec::seq as *;\nstruct S\n    invariant forall i in 0..self.ns.len() { Global::owns(self.ns[i] as *mut void, 16, 8) }\n{\n    ghost ns: Seq<*mut u64>,\n}\nfn main() i32 { return 0; }\n",
        "cannot prove that two instances of this invariant's quantifier hold distinct blocks",
    );
    b.add(
        "a copy past the end of a member array",
        "extern \"C\" {\n    fn memmove(dst: *mut void, src: *const void, n: usize) *mut void;\n}\nstruct N {\n    keys: [u32; 4],\n}\nfn f(n: *mut N)\n    requires n != null\n{\n    let p = &mut unsafe (*n).keys[0] as *mut u32;\n    unsafe memmove(p + 2, p, 12);\n}\nfn main() i32 { return 0; }\n",
        "cannot prove that the bytes of this copy are inside the block or the array they are in",
    );
    b.add(
        "a member array element claimed kept past a copy over it",
        "extern \"C\" {\n    fn memmove(dst: *mut void, src: *const void, n: usize) *mut void;\n}\nstruct N {\n    keys: [u32; 4],\n}\nfn f(n: *mut N, k: u32)\n    requires n != null && (unsafe (*n).keys[1]) == k\n    ensures (unsafe (*n).keys[1]) == k\n{\n    let p = &mut unsafe (*n).keys[0] as *mut u32;\n    unsafe memmove(p + 1, p, 4);\n}\nfn main() i32 { return 0; }\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "a ghost field read outside ghost code",
        "struct C {\n    n: u32,\n    ghost k: int,\n}\nfn f(c: &C) bool {\n    return c.k == 0;\n}\nfn main() i32 { return 0; }\n",
        "a ghost field can only be read or written by ghost code",
    );
    b.add(
        "a ghost field in an enum's variant",
        "enum E {\n    A { ghost k: int },\n}\nfn main() i32 { return 0; }\n",
        "a ghost field belongs to a struct",
    );
    b.add(
        "a ghost statement that writes a field that is not ghost",
        "struct C {\n    n: u32,\n    ghost k: int,\n}\nfn f(c: &mut C) {\n    ghost c.n = 1;\n}\nfn main() i32 { return 0; }\n",
        "a 'ghost' assignment writes only a ghost variable",
    );
    b.add(
        "a false claim of a ghost field",
        "struct C {\n    n: u32,\n    ghost k: int,\n}\nfn f(c: &mut C)\n    ensures c.k == 2\n{\n    ghost c.k = 1;\n}\nfn main() i32 { return 0; }\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "a header write claimed as an edge of the struct that holds the header",
        "struct L {\n    len: usize,\n}\nstruct I {\n    @ordered\n    data: L,\n    edges: [usize; 4],\n}\nfn f(n: *mut L)\n    requires n != null\n{\n    let i = n as *mut I;\n    unsafe (*n).len = 3;\n    assert unsafe (*i).edges[0] == 3 by {};\n}\nfn main() i32 { return 0; }\n",
        "cannot prove this 'assert'",
    );
    b.add(
        "a header kept in a struct whose first member is not ordered",
        "struct L {\n    len: usize,\n}\nstruct J {\n    data: L,\n    edges: [usize; 4],\n}\nfn f(n: *mut L)\n    requires n != null\n{\n    let j = n as *mut J;\n    unsafe (*j).edges[1] = 9;\n    unsafe (*n).len = 3;\n    assert unsafe (*j).edges[1] == 9 by {};\n}\nfn main() i32 { return 0; }\n",
        "cannot prove this 'assert'",
    );
    b.add(
        "a value kept at another pointer with no block facts",
        "struct S {\n    x: u32,\n}\nfn f(p: *mut S, q: *mut S)\n    requires p != null && q != null && p != q\n{\n    unsafe (*p).x = 5;\n    unsafe (*q).x = 6;\n    assert unsafe (*p).x == 5 by {};\n}\nfn main() i32 { return 0; }\n",
        "cannot prove this 'assert'",
    );
    // A claim over memory was carried to a later ownership version across a write of that memory.
    b.add(
        "a claim over memory after a write and an allocation",
        "pub struct S {\n    x: u32,\n}\npub spec fn val_ok(p: *mut S) bool {\n    return Global::owns(p, sizeof(S), alignof(S)) && unsafe (*p).x == 1;\n}\npub fn f(p: *mut S, a: &mut Global)\n    requires val_ok(p)\n{\n    unsafe (*p).x = 2;\n    let q = unsafe a.alloc(8, 8);\n    if q != null {\n        assert val_ok(p) by {};\n        unsafe a.dealloc(q, 8, 8);\n    }\n}\nfn main() i32 {\n    return 6;\n}\n",
        "cannot prove this 'assert'",
    );
    // A lemma that restates quantified claims may not name one block from every instance.
    b.add(
        "quantified claims that all name the first block",
        "import std::spec::seq as *;\npub struct M {\n    ghost ns: Seq<*mut u64>,\n    ghost hs: Seq<int>,\n}\npub spec fn held(m: &M, i: int) bool {\n    return 0 <= i && i < m.ns.len() && i < m.hs.len() && Global::owns(m.ns[i], if m.hs[i] == 0 { 8 } else { 16 }, 8);\n}\npub spec fn held0(m: &M, i: int) bool {\n    return 0 < m.ns.len() && 0 < m.hs.len() && Global::owns(m.ns[0], if m.hs[0] == 0 { 8 } else { 16 }, 8);\n}\n// Every instance claims the first block: one block, many holders.\npub lemma dup(m: &M)\n    requires m.ns.len() > 1\n    requires forall i in 0..m.ns.len() { held(m, i) }\n    ensures forall i in 0..m.ns.len() { held0(m, i) }\n{\n    assert held(m, 0) by {};\n}\nfn main() i32 {\n    return 6;\n}\n",
        "cannot prove that the blocks this return gives are distinct",
    );
    b.add(
        "a value kept in blocks too small for it",
        "struct S {\n    x: u32,\n    y: u32,\n}\nfn f(p: *mut S, q: *mut S)\n    requires p != q && Global::owns(p as *mut void, 4, 4) && Global::owns(q as *mut void, 4, 4)\n    ensures Global::owns(p as *mut void, 4, 4) && Global::owns(q as *mut void, 4, 4)\n{\n    unsafe (*p).x = 5;\n    unsafe (*q).x = 6;\n    assert unsafe (*p).x == 5 by {};\n}\nfn main() i32 { return 0; }\n",
        "cannot prove this 'assert'",
    );
    b.add(
        "a value kept in a block freed before the write",
        "struct S {\n    x: u32,\n    y: u32,\n}\nfn f(g: &mut Global, p: *mut S, q: *mut S)\n    requires p != q && Global::owns(p as *mut void, 8, 4) && Global::owns(q as *mut void, 8, 4)\n    ensures Global::owns(q as *mut void, 8, 4)\n{\n    unsafe (*p).x = 5;\n    unsafe g.dealloc(p as *mut void, 8, 4);\n    unsafe (*q).x = 6;\n    assert unsafe (*p).x == 5 by {};\n}\nfn main() i32 { return 0; }\n",
        "cannot prove this 'assert'",
    );
    b.add(
        "a header kept past a callee's write of it through the struct that holds it",
        "struct L {\n    len: u16,\n}\nstruct I {\n    @ordered\n    data: L,\n    edges: [usize; 4],\n}\nfn put_head(n: *mut L)\n    requires n != null\n{\n    let i = n as *mut I;\n    unsafe (*i).data.len = 9;\n}\nfn f(n: *mut L)\n    requires n != null\n{\n    unsafe (*n).len = 2;\n    put_head(n);\n    assert unsafe (*n).len == 2 by {};\n}\nfn main() i32 { return 0; }\n",
        "cannot prove this 'assert'",
    );
    b.add(
        "a member kept past a callee's write through a cast to another struct",
        "struct A {\n    x: u64,\n    y: u64,\n}\nstruct B {\n    a: u32,\n    b: u32,\n    c: u64,\n}\nfn put(p: *mut A)\n    requires p != null\n{\n    let q = p as *mut B;\n    unsafe (*q).b = 5;\n}\nfn kept(p: *mut A)\n    requires p != null\n{\n    unsafe (*p).x = 1;\n    put(p);\n    assert unsafe (*p).x == 1 by {};\n}\nfn main() i32 { return 0; }\n",
        "cannot prove this 'assert'",
    );
    b.add(
        "a word read at another slot of an array of one-member structs",
        "struct E {\n    bits: usize,\n}\nstruct H {\n    e: [E; 4],\n}\nfn f(p: *mut H)\n    requires p != null\n{\n    unsafe (*p).e[2].bits = 7;\n    let w = (&mut unsafe (*p).e[0]) as *mut E as *mut usize;\n    assert unsafe w[1] == 7 by {};\n}\nfn main() i32 { return 0; }\n",
        "cannot prove this 'assert'",
    );
    b.add(
        "one address read as two instances whose bytes depend on the type argument",
        "struct W<T> {\n    v: T,\n}\nfn f(p: *mut W<u64>)\n    requires p != null\n{\n    let q = p as *mut W<u32>;\n    unsafe (*p).v = 7;\n    assert unsafe (*q).v == 7 by {};\n}\nfn main() i32 { return 0; }\n",
        "cannot prove this 'assert'",
    );
    b.add(
        "one address read as two struct types",
        "struct L {\n    len: usize,\n    keys: [usize; 3],\n}\nstruct I {\n    @ordered\n    data: L,\n    edges: [usize; 4],\n}\nfn pun(n: *mut L)\n    requires n != null\n{\n    let i = n as *mut I;\n    assert unsafe (*n).keys[1] == unsafe (*i).edges[1] by {};\n}\nfn main() i32 { return 0; }\n",
        "cannot prove this 'assert'",
    );
    // A false claim of the portable 64 by 64 bit product: its facts prove it false within a few steps, not
    // the step budget.
    b.add(
        "a false claim of a product of halves",
        M"(fn mul_wide(a: u64, b: u64, hi: *mut u64) u64
    requires hi != null
    ensures |r| (unsafe *hi) as int * 18446744073709551616 + r as int == a as int * b as int + 1
{
    let a0 = a & 0xFFFFFFFFu64;
    let a1 = a >> 32;
    let b0 = b & 0xFFFFFFFFu64;
    let b1 = b >> 32;
    let p00 = a0 * b0;
    let p01 = a0 * b1;
    let p10 = a1 * b0;
    let p11 = a1 * b1;
    let mid = (p00 >> 32) + (p01 & 0xFFFFFFFFu64) + (p10 & 0xFFFFFFFFu64);
    unsafe *hi = p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32);
    return p00 & 0xFFFFFFFFu64 | mid << 32;
}
fn main() i32 {
    let mut h: u64 = 0;
    return mul_wide(3, 5, &mut h) as i32;
}
)",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "a sequence the path makes of another element",
        M"(import std::spec::seq as *;

fn app(v: &mut Vector<u8>, x: u8, y: u8)
    requires v.view().len() < 1000
    ensures v.view() == old(v.view()).push(x)
{
    v.push(y);
}

fn main() i32 {
    return 0;
}
)",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "a predicate of another operand",
        M"(fn need(p: *mut u8, n: usize) bool
    requires p == null || Global::owns(p, n, 1)
{
    return true;
}

fn f(p: *mut u8, n: usize, m: usize) bool
    requires Global::owns(p, m, 1) && n as int == m as int + 1
{
    return need(p, n);
}

fn main() i32 {
    return 0;
}
)",
        "cannot prove the 'requires' of 'need' at this call",
    );
    b.add(
        "a mask's bound of one operand",
        M"(fn f(x: u64, y: u64, ux: u64, uy: u64) u64
    requires x <= ux && y <= uy && ux <= 0xFF && uy <= 0xFF
    ensures |r| r <= ux
{
    return x.wrapping_add(y) & 0xFF;
}

fn main() i32 {
    return 0;
}
)",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "a byte past a memset",
        "import std::spec::seq as *;\nimport string;\nstruct B {\n    @owned\n    p: *mut u8,\n    cap: usize,\n}\nfn bad(b: &mut B) requires block(b.p).len() >= 8 ensures block(b.p)[4] == 9 {\n    unsafe string::memset(b.p, 9, 4);\n}\nfn main() i32 { return 0; }\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "a quantified block claim past the free of one of its blocks",
        "import std::spec::seq as *;\nstruct N {\n    v: u64,\n}\nstruct H {\n    ghost ps: Seq<*mut N>,\n}\nfn bad(h: &mut H, a: *mut N)\n    requires h.ps.len() == 1 && a == h.ps[0]\n    requires forall i in 0..h.ps.len() { Global::owns(h.ps[i] as *mut void, 8, 8) }\n    panics if true\n{\n    let mut g = Global {};\n    unsafe g.dealloc(a as *mut void, 8, 8);\n    assert forall i in 0..h.ps.len() { Global::owns(h.ps[i] as *mut void, 8, 8) } by {};\n}\nfn main() i32 { return 0; }\n",
        "cannot prove this 'assert'",
    );
    b.add(
        "a const fn over constants that panics there",
        "const fn bad(x: u32) u32 {\n    if x == 0 {\n        panic(\"zero\");\n    }\n    return 1;\n}\nfn g() u32 requires bad(0) == 2 ensures |r| r == 0 {\n    return 1;\n}\nfn main() i32 { return 0; }\n",
        "cannot prove this 'ensures' clause",
    );
    // A build that wraps (`release`) goes on past an overflow where the `panics if` holds: with any value.
    b.add(
        "an overflow where the panics if clause holds",
        "fn inc(x: u8) u8 panics if x == 255 ensures |r| r > x { return x + 1; }\nfn main() i32 { return inc(1) as i32; }\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "a static mut read as its initializer",
        "static mut COUNTER: u32 = 0;\nfn current() u32 ensures |r| r == 0 { return unsafe COUNTER; }\nfn main() i32 { return current() as i32; }\n",
        "cannot prove this 'ensures' clause",
    );
    // A `const fn` that reads through a raw pointer is a function of its arguments and the memory: a write
    // between two calls over the same values changes it.
    b.add(
        "two reads through a raw pointer by a const fn across a write",
        "struct W { p: *mut u32 }\nconst fn rd(w: &W) u32 { return unsafe *w.p; }\nfn same(w: W) bool ensures |r| r {\n    let a = rd(&w);\n    unsafe *w.p = 7;\n    return a == rd(&w);\n}\nfn main() i32 { let mut v: u32 = 1; return same(W { p: &mut v as *mut u32 }) as i32; }\n",
        "cannot prove this 'ensures' clause",
    );
    // A free keeps no value of the block it takes, nor a block the facts do not set apart from it.
    b.add(
        "a value across a free of its block where a weaker antecedent holds",
        "struct S { x: u32 }\nspec fn val(p: *mut S) u32 { return unsafe (*p).x; }\nfn set(p: *mut S, v: u32) requires Global::owns(p, 8, 4) ensures val(p) == v && Global::owns(p, 8, 4) { unsafe (*p).x = v; }\nfn f(g: &mut Global, p: *mut S, r: *mut S, x: u32)\n    requires x > 1 ==> p != r && Global::owns(p, 8, 4)\n    requires x <= 1 ==> p == r\n    requires Global::owns(r, 8, 4)\n    ensures x > 0 ==> val(p) == 3\n{\n    if x > 1 {\n        set(p, 3);\n    } else {\n        set(r, 3);\n    }\n    unsafe g.dealloc(r, 8, 4);\n}\nfn main() i32 { return 0; }\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "the other blocks of a sequence held across a free with no distinctness",
        "import std::spec::seq as *;\nstruct S { x: u32 }\nstruct H { ghost ps: Seq<*mut S> }\nfn f(g: &mut Global, h: &H, k: usize, r: *mut S)\n    requires (k as int) < h.ps.len() && h.ps[k as int] == r\n    requires forall i in 0..h.ps.len() { Global::owns(h.ps[i], 8, 4) }\n    ensures forall i in 0..h.ps.len() { i == k as int || Global::owns(h.ps[i], 8, 4) }\n{\n    unsafe g.dealloc(r, 8, 4);\n}\nfn main() i32 { return 0; }\n",
        "cannot prove this 'ensures' clause",
    );
    // A loop's step proves its invariant's `forall` at the new top element, here false at 3.
    b.add(
        "an invariant's forall false at the step's new element",
        "import std::spec::seq as *;\nspec fn ok(s: Seq<int>, q: int) bool { return 0 <= q && q < s.len() && s[q] >= 0; }\nlemma all_ok(s: Seq<int>)\n    requires forall q in 0..s.len() { q == 3 || s[q] >= 0 }\n    ensures forall q in 0..s.len() { ok(s, q) }\n{\n    let n = s.len();\n    let mut i: int = 0;\n    while i < n\n        invariant 0 <= i && i <= n && forall q in 0..i { ok(s, q) }\n        decreases n - i\n    {\n        i += 1;\n    }\n}\nfn main() i32 { return 0; }\n",
        "cannot prove that this 'invariant' holds after an iteration",
    );
    b.add(
        "an unproved ensures that @trusted would accept",
        "fn three(a: u32) u32\n    ensures |r| r == 3\n{\n    return a;\n}\nfn main() i32 {\n    let x = three(3);\n    assert x == 3 by {};\n    return x as i32;\n}\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "a deep DAG spec off by one",
        "spec fn ps(a: int, b: int) int { return a + b; }\nspec fn f0(x: int) int { return x; }\nspec fn f1(x: int) int { return ps(f0(x), f0(x)); }\nspec fn f2(x: int) int { return ps(f1(x), f1(x)); }\nspec fn f3(x: int) int { return ps(f2(x), f2(x)); }\nspec fn f4(x: int) int { return ps(f3(x), f3(x)); }\nspec fn f5(x: int) int { return ps(f4(x), f4(x)); }\nspec fn f6(x: int) int { return ps(f5(x), f5(x)); }\nspec fn f7(x: int) int { return ps(f6(x), f6(x)); }\nspec fn f8(x: int) int { return ps(f7(x), f7(x)); }\nspec fn f9(x: int) int { return ps(f8(x), f8(x)); }\nspec fn f10(x: int) int { return ps(f9(x), f9(x)); }\nspec fn f11(x: int) int { return ps(f10(x), f10(x)); }\nspec fn f12(x: int) int { return ps(f11(x), f11(x)); }\nlemma bad(x: int) ensures f12(x) == 4095 * x {}\nfn main() i32 { return 0; }\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "float reflexivity on a NaN-able f32",
        "lemma nan_refl(x: f32) ensures x == x {}\nfn main() i32 { return 0; }\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "wrapping u8 addition claimed equal to exact integer double",
        "lemma bad_wrap(x: u8) ensures x.wrapping_add(x) as int == 2 * (x as int) {}\nfn main() i32 { return 0; }\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "false Peano induction conclusion",
        "spec fn padd(a: nat, b: nat) nat decreases a { return if a == 0 { b } else { 1 + padd(a - 1, b) }; }\nlemma bad_peano(a: nat, b: nat) ensures padd(a, b) == padd(a, b) + 1 {}\nfn main() i32 { return 0; }\n",
        "cannot prove this 'ensures' clause",
    );
    h::expect_build_errs(b);
    // The runtime calls `main` with any arguments: its `requires` gives the body no fact.
    h::expect_trap(
        "a requires of main that the arguments break",
        "fn main(args: Vector<str>) i32\n    requires args.len() == 0\n{\n    let a: [i32; 1] = [0];\n    return a[args.len()];\n}\n",
        "index out of bounds",
    );
}

// Ghost code never runs: each of its checks is an obligation, it must end, and it assumes only the
// `ensures` of a callee that ends.
@test
fn unproved_ghost_code_is_an_error() {
    let mut b = cli::Batch::new("", "fn main() i32 {\n    return 0;\n}\n");
    b.add("a false lemma", "lemma l(x: u32) ensures x > 5 {}\n", "cannot prove this 'ensures' clause");
    // A wide integer's `int` is its whole value, a literal's its magnitude; a function with a loop that may
    // not end gives ghost code no `ensures`; a division by 2.0 is no product by 0.25.
    b.add(
        "a wide integer's value bounded by 2^64",
        "lemma l(x: u128) ensures x as int < 18446744073709551616 {}\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "a literal of 2^63 as a negative int",
        "spec fn id(x: int) int {\n    return x;\n}\nlemma l() ensures id(9223372036854775808) < 0 {}\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "the result of a function whose while loop may not end",
        "const fn spin(x: u32) u32\n    ensures |r| r == 0\n{\n    let mut y = x;\n    while y != 0 invariant true {\n        y = y | 0;\n    }\n    return y;\n}\nlemma l() ensures spin(1) == 0 {}\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "a claim over a width false at one width",
        "const fn width(t: u8) u32 {\n    if t == 1 {\n        return 8;\n    }\n    return 64;\n}\nspec fn fits(t: u8) bool {\n    return t >= 1 && t <= 2;\n}\nlemma l(t: u8) requires fits(t) ensures width(t) < 64 {}\n",
        "cannot prove this 'ensures' clause",
    );
    // `x as i64` of an `u64` of 2^63 is below 0: a cast to a signed width is no length at least 0.
    b.add(
        "a length of a sequence cut at a signed cast that wraps",
        "import std::spec::seq as *;\nlemma l(s: Seq<u8>, x: u64)\n    requires x >= 9223372036854775808\n    requires s.subrange(0, (x as i64) as int).len() >= 0\n    ensures false\n{}\n",
        "cannot prove this 'ensures' clause",
    );
    // A pointer moved in ghost code moves nowhere it must stay: no rule bounds `n` there.
    b.add(
        "a pointer moved in a clause bounded as one moved in code that runs",
        "lemma l(p: *mut u64, n: usize)\n    requires p != null\n    requires unsafe (p + n) != null\n    ensures n as int <= usize::MAX as int / 8\n{}\n",
        "cannot prove this 'ensures' clause",
    );
    // Every order comparison with a NaN is false: a NaN constant bounds no float.
    b.add(
        "a float below a NaN constant",
        "lemma l(x: f32)\n    requires x <= 0.0\n    ensures x + 1.0 < f32::from_bits(0x7FC00000)\n{}\n",
        "cannot prove this 'ensures' clause",
    );
    // `Int<1>` is -1 or 0, no boolean.
    b.add(
        "a one-bit signed integer read as a boolean",
        "lemma l(x: Int<1>)\n    ensures x as int == 0 || x as int == 1\n{}\n",
        "cannot prove this 'ensures' clause",
    );
    // A shift computes at its left operand's type: `255u8 << 3` keeps 248, so the round trip gives 31.
    b.add(
        "a shift of an u8 by an u32 count computed at 32 bits",
        "lemma l(x: u8, n: u32)\n    requires n < 8\n    ensures (x << n) >> n == x\n{}\n",
        "cannot prove this 'ensures' clause",
    );
    // `257 as u8` is 1: a narrowing cast of a shift count is part of the count.
    b.add(
        "a shift by a narrowed count read as the wide count",
        "lemma l(x: u64, n: u32)\n    requires n == 257\n    ensures (x >> (n as u8)) >> 1u8 == 0\n{}\n",
        "cannot prove this 'ensures' clause",
    );
    // `-i` is 10 where `i == -10`: the quotient and product of that `nat` are not the negated ones of `i`.
    b.add(
        "a nat quotient of a negation read as the negated quotient",
        "lemma l(i: int, n: nat)\n    requires i == -10 && n == 1\n    ensures ((-i) as nat) / n == 0\n{}\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "a nat product of a negation read through its negated factor",
        "lemma l(i: int, n: nat)\n    requires i == -2 && n == 3\n    ensures ((-i) as nat) * n == 0\n{}\n",
        "cannot prove this 'ensures' clause",
    );
    // `h`'s first branch only takes `i >= 0`: its `nat` quotient is no bound on the other branch.
    b.add(
        "a nat quotient of a spec function's other branch",
        "spec fn h(i: int) int {\n    if i >= 0 {\n        return ((i as nat) / 3) as int;\n    }\n    return 0;\n}\nlemma l(i: int)\n    requires i < -5\n    ensures h(i) == 5\n{}\n",
        "cannot prove this 'ensures' clause",
    );
    // `(a - b) / 2^64` truncates to 0 where `a < b`; the cast's own quotient, the floor -1, is another term.
    b.add(
        "a wrapping cast's quotient read as a division",
        "lemma l(a: u64, b: u64)\n    requires a < b\n    ensures ((a as int - b as int) as u64) == 0 || (a as int - b as int) / 18446744073709551616 == -1\n{}\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "a division by 2.0 as a product by 0.25",
        "lemma l(v: f64) ensures v != v || (v / 2.0).to_bits() == (v * 0.25).to_bits() {}\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "inserts at two keys that may be one, swapped",
        "import std::spec::dict as *;\nlemma l(d: Dict<u32, u64>, k: u32, j: u32, v: u64, w: u64) ensures d.insert(k, v).insert(j, w) == d.insert(j, w).insert(k, v) {}\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "an insert then a remove of a key the dict had",
        "import std::spec::dict as *;\nlemma l(d: Dict<u32, u64>, k: u32, v: u64) ensures d.insert(k, v).remove(k) == d {}\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "a lemma that calls itself without a measure",
        "lemma l(x: u32) ensures false { l(x); }\n",
        "this call recurses: a spec function or a lemma that does needs a 'decreases' measure",
    );
    b.add(
        "a lemma with a loop without a measure",
        "lemma l(x: u32) {\n    let mut k: u32 = 0;\n    while k < x { k += 1; }\n}\n",
        "this loop needs a 'decreases' measure: ghost code must end",
    );
    b.add(
        "a spec function with a loop",
        "spec fn s(x: u32) u32 {\n    let mut k: u32 = 0;\n    while k < x decreases x - k { k += 1; }\n    return k;\n}\n",
        "a spec function cannot loop: state it by recursion",
    );
    b.add(
        "ghost code that writes a variable",
        "fn f(x: u32) u32 {\n    let mut y = x;\n    assert true by { y = 0; };\n    return y;\n}\n",
        "ghost code must only compute its condition",
    );
    b.add(
        "an index of ghost code that may be out of bounds",
        "lemma l(a: [u32; 2], i: usize) {\n    let x = a[i];\n}\n",
        "cannot prove that this check of ghost code holds",
    );
    b.add(
        "a false assert-by",
        "fn f(x: u32) u32 {\n    assert x > 5 by {};\n    return x;\n}\n",
        "cannot prove this 'assert'",
    );
    b.add("a panic in ghost code", "lemma l() { panic(\"no\"); }\n", "cannot prove that ghost code does not panic here");
    b.add(
        "a nat below 0",
        "spec fn d(n: nat) nat { return n - 1; }\n",
        "cannot prove that this operation does not overflow",
    );
    b.add(
        "a value below 0 as a nat",
        "lemma l(x: i32) ensures x as nat >= 0 {}\n",
        "cannot prove that this value is at least 0",
    );
    b.add(
        "a static whose first value breaks its invariant",
        "static mut H: u32 = 3\n    invariant H > 1, H > 5;\n",
        "cannot prove the invariant of this static's first value",
    );
    b.add(
        "a const fn read where it overflows",
        "const fn double(x: u32) u32 {\n    return x * 2;\n}\nlemma l(x: u32) ensures double(x) >= x {}\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "a const fn read where its index is out of bounds",
        "const fn at(a: [u32; 4], i: usize) u32 {\n    return a[i];\n}\nlemma l(i: usize) ensures at([1, 2, 3, 4], i) >= 1 {}\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "a const fn with a loop",
        "const fn spin(x: u32) u32 {\n    let mut y = x;\n    while y != 7 { y = y + 1; }\n    return y;\n}\nlemma l(x: u32) ensures spin(x) == 7 {}\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "a const fn that recurses without a measure",
        "const fn r(x: u32) bool {\n    if x == 0 {\n        return true;\n    }\n    return !r(x);\n}\nlemma l(x: u32) ensures r(x) {}\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "the ensures of a callee that may not end",
        "const fn lie() bool ensures |r| false {\n    while true {}\n    return true;\n}\nlemma l() ensures false { let _ = lie(); }\n",
        "cannot prove this 'ensures' clause",
    );
    h::expect_build_errs(b);
}

// `==>`, the quantifiers, `old`, ghost variables and `@trusted` are ghost code, each in its place.
@test
fn spec_syntax_is_checked() {
    h::expect_err_msg(
        "an implication a build runs",
        "fn f(x: u32) bool { return x > 1 ==> x > 0; }\nfn main() i32 { return 0; }\n",
        "'==>' is valid only in ghost code",
    );
    h::expect_err_msg(
        "a quantifier a build runs",
        "fn f(x: u32) bool { return forall i in 0..x { i < x }; }\nfn main() i32 { return 0; }\n",
        "'forall' is valid only in ghost code",
    );
    h::expect_err_msg(
        "a quantifier over a collection",
        "fn f(xs: []u32) bool requires exists x in xs { x > 0 } { return true; }\nfn main() i32 { return 0; }\n",
        "'exists' ranges over 'a..b' or 'a..=b', a range with both ends",
    );
    h::expect_err_msg(
        "a struct invariant that reads no value",
        "struct S\n    invariant true\n{\n    n: u32,\n}\nfn main() i32 { return 0; }\n",
        "a struct's invariant states a fact of its value: it reads 'self'",
    );
    h::expect_err_msg(
        "a static invariant that reads no static",
        "static mut H: u32 = 3\n    invariant 1 > 0;\nfn main() i32 { return 0; }\n",
        "a static's invariant states a fact of its value: it reads the static",
    );
    h::expect_err_msg(
        "a union with an invariant",
        "union U\n    invariant self.a > 0\n{\n    a: u32,\n    b: i32,\n}\nfn main() i32 { return 0; }\n",
        "a union has no invariant",
    );
    h::expect_err_msg(
        "an invariant over a public field",
        "struct S\n    invariant self.a < 10\n{\n    pub a: u32,\n}\nfn main() i32 { return 0; }\n",
        "an invariant reads only fields private to its file: code in another file can write 'a'",
    );
    h::expect_err_msg(
        "an invariant over a field a shared reference may change",
        "struct S<T>\n    invariant self.x == self.x\n{\n    x: T,\n}\nfn main() i32 { return 0; }\n",
        "an invariant cannot read 'x': a shared reference can change it (it may hold an 'UnsafeCell')",
    );
    h::expect_err_msg(
        "a spec function with a panics clause",
        "spec fn g(x: int) int panics if x < 0 { return x; }\nfn main() i32 { return 0; }\n",
        "ghost code never panics: a spec function or a lemma has no 'panics if'",
    );
    h::expect_err_msg(
        "old in a panics clause",
        "fn f(x: u32) u32 panics if old(x) > 3 { return x; }\nfn main() i32 { return 0; }\n",
        "'old' is valid only in a function's 'ensures', its loops' 'invariant's and its ghost code",
    );
    h::expect_err_msg(
        "old in a requires",
        "fn f(x: u32) requires old(x) > 0 {}\nfn main() i32 { return 0; }\n",
        "'old' is valid only in a function's 'ensures', its loops' 'invariant's and its ghost code",
    );
    h::expect_err_msg(
        "old in a lemma",
        "lemma l(a: int) ensures old(a) == a {}\nfn main() i32 { return 0; }\n",
        "'old' is valid only in a function's 'ensures', its loops' 'invariant's and its ghost code",
    );
    h::expect_err_msg(
        "a ghost variable read by code a build runs",
        "fn f() u32 {\n    ghost let g: u32 = 1;\n    return g;\n}\nfn main() i32 { return 0; }\n",
        "'g' is a ghost variable: only ghost code can read or write it",
    );
    h::expect_err_msg(
        "a ghost variable passed to a method that is no lemma",
        "struct S {\n    v: u32,\n}\nextend S {\n    fn take(self: &S, x: u32) u32 { return x + self.v; }\n    fn f(self: &S) u32 {\n        ghost let h: u32 = 3;\n        return self.take(h);\n    }\n}\nfn main() i32 { return 0; }\n",
        "'h' is a ghost variable: only ghost code can read or write it",
    );
    h::expect_err_msg(
        "a specification type in an argument of a method that is no lemma",
        "struct S {\n    v: u32,\n}\nextend S {\n    fn take(self: &S, x: u32) u32 { return x + self.v; }\n    fn f(self: &S) u32 { return self.take((3 as int) as u32); }\n}\nfn main() i32 { return 0; }\n",
        "'int' is a specification type: only ghost code can name it",
    );
    h::expect_ok(
        "a lemma method called with ghost arguments, as a method and through its type",
        "struct S {\n    v: u32,\n}\nextend S {\n    lemma pos(self: &S, x: int)\n        requires x > 0\n        ensures x >= 1\n    {\n    }\n    spec fn big(self: &S) int { return self.v as int + 1; }\n    fn f(self: &S) {\n        ghost let g: int = 3;\n        self.pos(g);\n        S::pos(self, g);\n        self.pos(self.big());\n        self.pos(g as int + 1);\n    }\n}\nfn main() i32 { return 0; }\n",
    );
    h::expect_ok(
        "a lemma called with ghost type arguments",
        "lemma same<T>(x: T)\n    ensures x == x\n{\n}\nfn f() {\n    ghost let g: int = 3;\n    same::<int>(g);\n}\nfn main() i32 { return 0; }\n",
    );
    h::expect_ok(
        "a lemma method called on a ghost field",
        "struct M {\n    ghost xs: int,\n}\nextend M {\n    lemma ok(self: &M, k: int)\n        requires k > 0\n        ensures k >= 1\n    {\n    }\n}\nstruct S {\n    v: u32,\n    ghost m: M,\n}\nextend S {\n    fn f(self: &S) {\n        ghost let g: int = 2;\n        self.m.ok(g);\n    }\n}\nfn main() i32 { return 0; }\n",
    );
    h::expect_err_msg(
        "a method that is no lemma called on a ghost field",
        "struct M {\n    ghost xs: int,\n}\nextend M {\n    fn run(self: &M) u32 { return 1; }\n}\nstruct S {\n    v: u32,\n    ghost m: M,\n}\nextend S {\n    fn f(self: &S) u32 { return self.m.run(); }\n}\nfn main() i32 { return 0; }\n",
        "a ghost field can only be read or written by ghost code",
    );
    h::expect_err_msg(
        "a ghost assignment to a variable a build runs",
        "fn f() u32 {\n    let mut z: u32 = 0;\n    ghost z = 1;\n    return z;\n}\nfn main() i32 { return 0; }\n",
        "a 'ghost' assignment writes only a ghost variable ('ghost let')",
    );
    h::expect_err_msg(
        "a ghost variable that owns memory",
        "fn f(v: Vector<u32>) {\n    ghost let w = v;\n}\nfn main() i32 { return 0; }\n",
        "a ghost variable's type must be 'Copy': 'Vector<u32, Global>' is not",
    );
    h::expect_err_msg(
        "a spec function without a body or @trusted",
        "spec fn s(a: int) int;\nfn main() i32 { return 0; }\n",
        "a spec function or a lemma without a body must be '@trusted': no proof checks its contracts",
    );
    h::expect_err_msg(
        "an extern function's contract without @trusted",
        "extern \"C\" {\n    fn g(x: u32) u32 requires x > 0;\n}\nfn main() i32 { return 0; }\n",
        "an extern function with contracts must be '@trusted': no proof checks them",
    );
    h::expect_err_msg(
        "@trusted on a function with a body and no contract",
        "@trusted\nfn t(a: u32) u32 { return a; }\nfn main() i32 { return 0; }\n",
        "'@trusted' marks a spec function or a lemma without a body, or a function or an extern function with contracts",
    );
}

// Heap ownership the proofs do not give: a free with a unit that may not be the last, a second claim of a
// lent unit, a handoff or a free of a block the body does not hold, a fresh block's bytes read as a block, a
// free of a record still on its chain, a static whose invariant is referenced or broken, a block a call
// took, a field write through a kept pointer, and an overwrite with a value that holds another's block.
@test
fn unproved_heap_ownership_is_an_error() {
    let mut b = cli::Batch::new("", "fn main() i32 {\n    return 0;\n}\n");
    b.add_at(
        "an overwrite with a value that holds another value's block",
        M"(struct B
    invariant self.p != null && Global::owns(self.p as *mut void, 8, 8)
{
    p: *mut u64,
}
fn tick(n: u32) u32 {
    return n + 1;
}
extend B as Free {
    fn free(self: &mut B) {
        let mut g = Global {};
        unsafe g.dealloc(self.p as *mut void, 8, 8);
        let _ = tick(4000000000);
    }
}
fn make() B {
    let mut g = Global {};
    let q = unsafe g.alloc(8, 8) as *mut u64;
    if q == null {
        panic("out of memory");
    }
    return B { p: q };
}
fn share(x: &mut B, y: &mut B) {
    let t = B { p: y.p };
    *x = t;
}
)",
        "cannot prove that the values left where this drop may panic hold distinct blocks",
        "26:5",
    );
    const CELL_HDR: str = M"(import std::mem::cell as *;
fn bump(c: &Cell<u64>) bool {
    c.set(9);
    return true;
}
fn id(c: &Cell<u64>) &Cell<u64> {
    return c;
}
)";
    b.add_at(
        "a cell a callee given an ended borrow wrote",
        format(
            "{}fn h1() {{\n    let c = Cell::<u64>::new(1);\n    let _ = bump(&c);\n    assert c.get() == 1 by {{}};\n}}\n",
            CELL_HDR,
        ).as_str(),
        "cannot prove this 'assert'",
        "12:5",
    );
    b.add_at(
        "a cell written through the reference a call returned",
        format(
            "{}fn h2() {{\n    let c = Cell::<u64>::new(1);\n    id(&c).set(9);\n    assert c.get() == 1 by {{}};\n}}\n",
            CELL_HDR,
        ).as_str(),
        "cannot prove this 'assert'",
        "12:5",
    );
    b.add_at(
        "a cell written through a named reference",
        format(
            "{}fn h3() {{\n    let c = Cell::<u64>::new(1);\n    let r = id(&c);\n    r.set(9);\n    assert c.get() == 1 by {{}};\n}}\n",
            CELL_HDR,
        ).as_str(),
        "cannot prove this 'assert'",
        "13:5",
    );
    b.add_at(
        "a cell written through a reference that lives across another call",
        format(
            "{}fn h4() {{\n    let c = Cell::<u64>::new(1);\n    let r = id(&c);\n    let _ = bump(&c);\n    r.set(9);\n    assert c.get() == 1 by {{}};\n}}\n",
            CELL_HDR,
        ).as_str(),
        "cannot prove this 'assert'",
        "14:5",
    );
    b.add_at(
        "a closure that captured a pointer into a block an invariant reads",
        M"(struct T
    invariant self.p != null && Global::owns(self.p as *mut void, 8, 8) && unsafe *self.p == 7
{
    p: *mut u64,
}
fn f(t: &mut T) {
    let p = t.p;
    let h = || {
        unsafe *p = 5;
    };
    h();
}
)",
        "cannot prove the invariant of 'T' at this return",
        "6:1",
    );
    b.add_at(
        "a pointer copied out of a value, then given to a callee that writes it",
        M"(struct T
    invariant self.p != null && Global::owns(self.p as *mut void, 8, 8) && unsafe *self.p == 7
{
    p: *mut u64,
}
fn put(p: *mut u64) {
    unsafe *p = 5;
}
fn f(a: &mut T, b: &mut T) {
    let q = a.p;
    let r = q;
    put(r);
}
)",
        "cannot prove the invariant of 'T' at this return",
        "9:1",
    );
    b.add_at(
        "a pointer stored in another value, then given to a callee that writes it",
        M"(struct T
    invariant self.p != null && Global::owns(self.p as *mut void, 8, 8) && unsafe *self.p == 7
{
    p: *mut u64,
}
struct H {
    q: *mut u64,
}
fn put(h: &mut H) {
    unsafe *h.q = 5;
}
fn f(a: &mut T, b: &mut T) {
    let mut h = H { q: b.p };
    h.q = a.p;
    put(&mut h);
    unsafe *b.p = 7;
}
)",
        "cannot prove the invariant of 'T' at this return",
        "12:1",
    );
    b.add_at(
        "a callee given a mutable borrow into a block an invariant reads",
        M"(struct T
    invariant self.p != null && Global::owns(self.p as *mut void, 8, 8) && unsafe *self.p == 7
{
    p: *mut u64,
}
fn set(x: &mut u64) {
    *x = 5;
}
fn f(t: &mut T) {
    set(&mut unsafe *t.p);
}
)",
        "cannot prove the invariant of 'T' at this return",
        "9:1",
    );
    b.add_at(
        "a closure given a mutable borrow into a block an invariant reads",
        M"(struct T
    invariant self.p != null && Global::owns(self.p as *mut void, 8, 8) && unsafe *self.p == 7
{
    p: *mut u64,
}
fn g<F: fn(&mut u64)>(t: &mut T, h: F) u64 {
    h(&mut unsafe *t.p);
    let x = unsafe *t.p;
    assert x == 7 by {};
    return x;
}
)",
        "cannot prove this 'assert'",
        "9:5",
    );
    b.add_at(
        "a closure given a mutable borrow into the block a fact reads",
        M"(struct O {
    x: u64,
}
spec fn xa(p: *mut O) u64 {
    return unsafe (*p).x;
}
fn g<F: fn(&mut u64)>(a: *mut O, b: *mut O, h: F)
    requires a != b && Global::owns(a as *mut void, 8, 8) && Global::owns(b as *mut void, 8, 8)
{
    ghost let v = xa(a);
    h(&mut unsafe (*a).x);
    assert xa(a) == v by {};
}
)",
        "cannot prove this 'assert'",
        "12:5",
    );
    b.add_at(
        "a recursive writer given a pointer into a shared parameter's block",
        M"(struct T
    invariant self.p != null && Global::owns(self.p as *mut void, 8, 8) && unsafe *self.p == 7
{
    p: *mut u64,
}
fn put(p: *mut u64, n: u32) {
    if n == 0 {
        return;
    }
    unsafe *p = n as u64;
    put(p, n - 1);
}
fn f(t: &T) {
    put(t.p, 3);
}
)",
        "cannot prove that this call gets no pointer into the blocks a shared parameter lends",
        "14:5",
    );
    b.add_at(
        "a free with a unit that may not be the last",
        M"(struct C
    invariant self.p == null || rc_share(self.p, 0, 1)
{
    p: *mut void,
    pad: u64,
}

@trusted
lemma c_clone(p: *mut void)
    requires rc_units(p, 0) >= 1
    ensures rc_share(p, 0, 1);

@trusted
lemma c_drop(p: *mut void, prev: usize)
    requires rc_share(p, 0, 1)
    ensures prev == 1 ==> rc_units(p, 0) == 0 && Global::owns(p, 8, 8);

fn bad(c: C, prev: usize) {
    let p = c.p;
    forget(c);
    if p == null {
        return;
    }
    c_drop(p, prev);
    let mut g = Global {};
    unsafe g.dealloc(p, 8, 8);
}
)",
        "cannot prove the 'requires' of 'dealloc' at this call",
        "26:12",
    );
    b.add_at(
        "a second claim of a lent unit",
        M"(struct C
    invariant self.p == null || rc_share(self.p, 0, 1)
{
    p: *mut void,
    pad: u64,
}

@trusted
lemma c_clone(p: *mut void)
    requires rc_units(p, 0) >= 1
    ensures rc_share(p, 0, 1);

@trusted
lemma c_drop(p: *mut void, prev: usize)
    requires rc_share(p, 0, 1)
    ensures prev == 1 ==> rc_units(p, 0) == 0 && Global::owns(p, 8, 8);

fn bad(c: &C) C {
    return C { p: c.p, pad: 0 };
}
)",
        "cannot prove that the blocks this return gives are distinct",
        "19:5",
    );
    b.add_at(
        "taking the unit a shared parameter lends",
        M"(struct C
    invariant self.p == null || rc_share(self.p, 0, 1)
{
    p: *mut void,
    pad: u64,
}

@trusted
lemma c_clone(p: *mut void)
    requires rc_units(p, 0) >= 1
    ensures rc_share(p, 0, 1);

@trusted
lemma c_drop(p: *mut void, prev: usize)
    requires rc_share(p, 0, 1)
    ensures prev == 1 ==> rc_units(p, 0) == 0 && Global::owns(p, 8, 8);

fn bad(c: &C, prev: usize) {
    if c.p != null {
        c_drop(c.p, prev);
    }
}
)",
        "cannot prove that this takes no block a shared parameter lends",
        "20:9",
    );
    b.add_at(
        "a counter step by two",
        M"(import atomic;

struct Blk {
    @counter("blk_guard")
    n: usize,
}

spec fn blk_guard(p: *mut Blk) bool {
    return Global::owns(p, sizeof(Blk), alignof(Blk));
}

fn bad(p: *mut Blk)
    requires rc_share(p, 0, 1)
{
    let _ = unsafe atomic::add_usize(&mut (*p).n, 2, 0);
}
)",
        "cannot prove that this write changes the counter by one, or starts it",
        "15:20",
    );
    b.add_at(
        "a counter's address given to a plain function",
        M"(struct Blk {
    @counter("blk_guard")
    n: usize,
}

spec fn blk_guard(p: *mut Blk) bool {
    return Global::owns(p, sizeof(Blk), alignof(Blk));
}

fn set(x: *mut usize) {
    unsafe *x = 0;
}

fn bad(p: *mut Blk) {
    set(&mut unsafe (*p).n);
}
)",
        "a counter field's address goes only to an atomic operation",
        "15:5",
    );
    b.add_at(
        "a decrease without the unit",
        M"(import atomic;

struct Blk {
    @counter("blk_guard")
    n: usize,
}

spec fn blk_guard(p: *mut Blk) bool {
    return Global::owns(p, sizeof(Blk), alignof(Blk));
}

fn bad(p: *mut Blk) {
    if unsafe atomic::sub_usize(&mut (*p).n, 1, 4) == 1 {
        let mut g = Global {};
        unsafe g.dealloc(p, sizeof(Blk), alignof(Blk));
    }
}
)",
        "cannot prove that the body holds a unit of this counter",
        "13:15",
    );
    b.add_at(
        "a start without the guard",
        M"(struct Blk {
    @counter("blk_guard")
    n: usize,
}

spec fn blk_guard(p: *mut Blk) bool {
    return Global::owns(p, sizeof(Blk), alignof(Blk));
}

fn bad(p: *mut Blk)
    requires rc_share(p, 0, 1)
{
    unsafe (*p).n = 5;
}
)",
        "cannot prove that the body holds this counter's guard where it starts",
        "13:5",
    );
    b.add_at(
        "a handoff of a block the body does not hold",
        M"(fn hand(entry: fn(*mut void) void, env: *mut void)
    requires pre_of(entry, env)
{
}

fn job(env: *mut void)
    requires Global::owns(env, 16, 8)
{
    let mut g = Global {};
    unsafe g.dealloc(env, 16, 8);
}

fn bad(p: *mut void) {
    hand(job, p);
}
)",
        "cannot prove the 'requires' of 'hand' at this call",
        "14:5",
    );
    b.add_at(
        "an entry for any argument whose requires names its argument",
        M"(fn hand(entry: fn(*mut void) void)
    requires pre_any(entry)
{
}

fn job(env: *mut void)
    requires env != null
{
    unsafe *(env as *mut u64) = 1;
}

fn bad() {
    hand(job);
}
)",
        "cannot prove the 'requires' of 'hand' at this call",
        "13:5",
    );
    b.add_at(
        "a write through another pointer while a struct's invariant is broken",
        M"(struct S
    invariant self.lo <= self.hi
{
    lo: u32,
    hi: u32,
}

fn bad(p: *mut S, q: *mut u32)
    requires p != null
{
    unsafe (*p).lo = 30;
    unsafe *q = 1;
    unsafe (*p).hi = 40;
}
)",
        "cannot prove the invariant of 'S' after the writes through a pointer",
        "12:5",
    );
    b.add_at(
        "a free of a block handed over",
        M"(fn hand(entry: fn(*mut void) void, env: *mut void)
    requires pre_of(entry, env)
{
}

fn job(env: *mut void)
    requires Global::owns(env, 16, 8)
{
    let mut g = Global {};
    unsafe g.dealloc(env, 16, 8);
}

fn bad() {
    let mut g = Global {};
    let p = unsafe g.alloc(16, 8);
    hand(job, p);
    unsafe g.dealloc(p, 16, 8);
}
)",
        "cannot prove the 'requires' of 'dealloc' at this call",
        "17:12",
    );
    b.add_at(
        "a fresh block's bytes hold no block",
        M"(struct Node
    invariant self.next == null || Global::owns(self.next, sizeof(Node), alignof(Node))
{
    next: *mut Node,
    val: u64,
}

fn bad() {
    let mut g = Global {};
    let m = (unsafe g.alloc(sizeof(Node), alignof(Node))) as *mut Node;
    let n = unsafe (*m).next;
    unsafe (*m).val = 5;
    if n != null {
        unsafe g.dealloc(n, sizeof(Node), alignof(Node));
    }
    unsafe (*m).next = null;
}
)",
        "cannot prove the 'requires' of 'dealloc' at this call",
        "14:16",
    );
    b.add_at(
        "a free of a record still on its chain",
        M"(struct Node
    invariant self.next == null || Global::owns(self.next, sizeof(Node), alignof(Node))
{
    next: *mut Node,
    val: u64,
}

fn bad(first: *mut Node) {
    let m = unsafe (*first).next;
    if m != null {
        let mut g = Global {};
        unsafe g.dealloc(m, sizeof(Node), alignof(Node));
    }
}
)",
        "cannot prove the 'requires' of 'dealloc' at this call",
        "12:16",
    );
    b.add_at(
        "a reference to a static with an invariant",
        M"(static mut G: u32 = 2
    invariant G > 1;

fn bad() {
    let p = (&mut unsafe G) as *mut u32;
    unsafe *p = 0;
}
)",
        "a static with an invariant, or of a type with one, is read and written by name",
        "5:13",
    );
    b.add_at(
        "a static's invariant broken by a write",
        M"(static mut G: u32 = 2
    invariant G > 1;

fn bad(x: u32) {
    unsafe G = x;
    let _ = x;
}
)",
        "cannot prove the invariant of static 'G' here",
        "4:1",
    );
    b.add_at(
        "a value a call wrote through a struct's borrow",
        M"(struct M {
    x: u32,
}

struct E<'x> {
    m: &'x mut M,
}

extend<'x> E<'x> {
    fn set(self: E<'x>) {
        self.m.x = 5;
    }
}

fn bad() u32
    ensures |r| r == 1
{
    let mut m = M { x: 1 };
    E { m: &mut m }.set();
    return m.x;
}
)",
        "cannot prove this 'ensures' clause",
        "16:17",
    );
    b.add_at(
        "a const generic argument outside its clause",
        M"(fn small<const K: usize>() usize
    requires K < 2
    ensures |r| r == K
{
    return K;
}

fn bad() usize {
    return small::<1>() + small::<3>();
}
)",
        "cannot prove the 'requires' of 'small' at this call",
        "9:27",
    );
    // The freed node's link is the caller's once: a second free of it ends the loop's ownership of it.
    b.add_at(
        "a list node's link freed twice",
        M"(struct N
    invariant self.next == null || Global::owns(self.next, sizeof(N), alignof(N))
{
    next: *mut N,
    v: u32,
}

fn push(head: *mut N, v: u32) *mut N
    requires head == null || Global::owns(head, sizeof(N), alignof(N))
    ensures |r| r != null && Global::owns(r, sizeof(N), alignof(N))
{
    let mut g = Global {};
    let p = (unsafe g.alloc(sizeof(N), alignof(N))) as *mut N;
    unsafe *p = N { next: head, v: v };
    return p;
}

fn run() i32 {
    let mut g = Global {};
    let mut h: *mut N = null;
    for i in 0u32..3
        invariant h == null || Global::owns(h, sizeof(N), alignof(N))
    {
        h = push(h, i);
    }
    while h != null
        invariant h == null || Global::owns(h, sizeof(N), alignof(N))
    {
        let nx = unsafe (*h).next;
        unsafe g.dealloc(h, sizeof(N), alignof(N));
        if nx != null {
            unsafe g.dealloc(nx, sizeof(N), alignof(N));
        }
        h = nx;
    }
    return 0;
})",
        "cannot prove that this 'invariant' holds after an iteration",
        "27:19",
    );
    // A call takes the block its `requires` claims, though the caller's own `requires` states it held.
    b.add_at(
        "a block a call took",
        M"(fn take(p: *mut u64)
    requires Global::owns(p as *mut void, 8, 8)
    panics if false
{
}

fn keep(p: *mut u64)
    requires Global::owns(p as *mut void, 8, 8)
    ensures Global::owns(p as *mut void, 8, 8)
    panics if false
{
    take(p);
})",
        "cannot prove this 'ensures' clause",
        "9:13",
    );
    // A write to a field reaches a pointer a call gave to that field.
    b.add_at(
        "a field write through a kept pointer",
        M"(struct Pr {
    n: u64,
    k: u64,
}

fn keep(r: &mut u64) *mut u64
    ensures |q| q == r as *mut u64
    panics if false
{
    return r as *mut u64;
}

fn g(m: &mut Pr) u64
    ensures |r| r == 7
    panics if false
{
    let q = keep(&mut m.n);
    unsafe *q = 7;
    m.n = 8;
    return unsafe *q;
})",
        "cannot prove this 'ensures' clause",
        "14:17",
    );
    h::expect_build_errs(b);
}

// What the quantifiers, `old`, ghost variables, `Seq` and `view()` do not give is an error.
@test
fn unproved_spec_syntax_is_an_error() {
    let mut b = cli::Batch::new("import std::spec::seq as *;\n", "fn main() i32 {\n    return 0;\n}\n");
    b.add_at(
        "a forall over fewer indexes than the read",
        "fn f(xs: []u32, i: usize) u32\n    requires i < xs.len()\n    requires forall k in 0..i { xs[k] > 0 }\n    ensures |r| r > 0\n{\n    return xs[i];\n}\n",
        "cannot prove this 'ensures' clause",
        "5:17",
    );
    b.add_at(
        "an exists no index gives",
        "fn f(xs: []u32) bool\n    requires xs.len() > 0\n    ensures |r| exists k in 0..xs.len() { xs[k] == 7 }\n{\n    return true;\n}\n",
        "cannot prove this 'ensures' clause",
        "4:17",
    );
    b.add_at(
        "an invariant forall the loop breaks",
        "fn f(xs: []mut u32) {\n    for i in 0..xs.len()\n        invariant forall k in 0..i { xs.view()[k as int] == 0 }\n    {\n        xs[i] = 1;\n    }\n}\n",
        "cannot prove that this 'invariant' holds after an iteration",
        "4:19",
    );
    b.add_at(
        "an old value the body does not keep",
        "fn bump(x: &mut u32)\n    requires *x < 100\n    ensures *x == old(*x) + 1\n{\n    *x += 2;\n}\n",
        "cannot prove this 'ensures' clause",
        "4:13",
    );
    b.add_at(
        "a push that keeps the view",
        "fn f(v: &mut Vector<u32>, x: u32)\n    ensures v.view() == old(v.view())\n{\n    v.push(x);\n}\n",
        "cannot prove this 'ensures' clause",
        "3:13",
    );
    b.add_at(
        "a pop that keeps the length",
        "fn f(v: &mut Vector<u32>)\n    ensures v.view().len() == old(v.view()).len()\n{\n    let _ = v.pop();\n}\n",
        "cannot prove this 'ensures' clause",
        "3:13",
    );
    b.add_at(
        "two sequences of one length",
        "fn f(s: Seq<u32>, t: Seq<u32>) bool\n    requires s.len() == t.len()\n    ensures |r| s == t\n{\n    return true;\n}\n",
        "cannot prove this 'ensures' clause",
        "4:17",
    );
    b.add_at(
        "a two-byte character as one byte",
        "fn f(s: &mut String)\n    ensures s.view().len() == old(s.view()).len() + 1\n{\n    s.push('\u{e9}');\n}\n",
        "cannot prove this 'ensures' clause",
        "3:13",
    );
    b.add_at(
        "more than a trusted function's ensures",
        "@trusted\nspec fn ax(x: int) int\n    ensures |r| r > x;\nfn f(x: u32) bool\n    ensures |r| ax(x as int) > x as int + 1\n{\n    return true;\n}\n",
        "cannot prove this 'ensures' clause",
        "6:17",
    );
    b.add_at(
        "another element of a generic spec function's result",
        "fn f(s: Seq<u32>) bool\n    requires s.len() == 3\n    ensures |r| s.skip(1)[0] == s[0]\n{\n    return true;\n}\n",
        "cannot prove this 'ensures' clause",
        "4:17",
    );
    b.add_at(
        "another value of a generic spec function",
        "spec fn idf<U>(x: U) U {\n    return x;\n}\nfn f() bool\n    ensures |r| idf::<u32>(3) == 4\n{\n    return true;\n}\n",
        "cannot prove this 'ensures' clause",
        "6:17",
    );
    b.add_at(
        "a program's function named like a vector's constructor",
        "fn new(x: u32) Vector<u32> {\n    let mut v = Vector::<u32>::new();\n    v.push(x);\n    return v;\n}\nfn f() bool\n    ensures |r| r\n{\n    let v = new(3);\n    return v.len() == 0;\n}\n",
        "cannot prove this 'ensures' clause",
        "8:17",
    );
    h::expect_build_errs(b);
}

// Float claims that do not hold, each with the value that breaks it: a NaN is not equal to itself, half
// the least subnormal is 0, `x + 0.0` of -0.0 is +0.0, an unchecked conversion of an unbounded value,
// a sum `@associative_math` may reassociate, a zero addend, and -0 below +0 in std's total order.
@test
fn unproved_float_claims_are_errors() {
    let mut b = cli::Batch::new("", "fn main() i32 {\n    return 0;\n}\n");
    b.add(
        "a float equal to itself",
        "fn f(x: f32) bool\n    ensures |r| r\n{\n    return x == x;\n}\n",
        "for example: x = nan",
    );
    b.add(
        "a half of a positive value",
        "fn f(x: f32) f32\n    requires x > 0.0\n    ensures |r| r > 0.0\n{\n    return x / 2.0;\n}\n",
        "for example: x = 1.4013e-45",
    );
    b.add(
        "a sum with zero keeps the bits",
        "fn f(x: f64) u64\n    requires x == x\n    ensures |r| r == x.to_bits()\n{\n    return (x + 0.0).to_bits();\n}\n",
        "for example: x = -0",
    );
    b.add_at(
        "an unchecked conversion of an unbounded value",
        "fn f(x: f32) u32 {\n    return unsafe x.to_int_unchecked::<u32>();\n}\n",
        "cannot prove that this value is not NaN and that its truncation fits the integer type",
        "2:19",
    );
    b.add_at(
        "a sum that may reassociate",
        "@associative_math\nfn f(x: f32) f32\n    requires x == 1.0\n    ensures |r| r == 3.0\n{\n    return x + 2.0;\n}\n",
        "cannot prove this 'ensures' clause",
        "4:17",
    );
    b.add(
        "a sum with a zero addend does not grow",
        "fn f(x: f32, y: f32) f32\n    requires y >= 0.0 && x.is_finite() && y.is_finite()\n    ensures |r| r > x\n{\n    return x + y;\n}\n",
        "for example: x = 0, y = 0",
    );
    b.add(
        "std's float order puts -0 below +0",
        "fn f(x: f16, y: f16) f16\n    requires y <= f16::zero() && x.is_finite() && y.is_finite()\n    ensures |r| r <= x\n{\n    return x + y;\n}\n",
        "for example: x = -0, y = 0",
    );
    b.add(
        "a broken soft-float is_nan misses a NaN payload",
        "fn f(x: f8e5m2) bool\n    ensures |r| r == x.is_nan()\n{\n    let raw = x.to_raw().to_u64();\n    return (raw >> 2 & 0x1F) == 31 && (raw & 3) == 3;\n}\n",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "Float::clamp rejects an inverted range",
        "fn f(x: f16) f16 {\n    let lo = f16::from_f32(2.0);\n    let hi = f16::from_f32(1.0);\n    return x.clamp(&lo, &hi);\n}\n",
        "cannot prove the 'requires' of 'clamp' at this call",
    );
    b.add(
        "Float::clamp rejects a NaN bound",
        "fn f(x: f16) f16 {\n    let lo = f16::nan();\n    let hi = f16::one();\n    return x.clamp(&lo, &hi);\n}\n",
        "cannot prove the 'requires' of 'clamp' at this call",
    );
    h::expect_build_errs(b);
}

// Each float rewrite a build allows leaves unproved exactly the IEEE claims it can break (the lines of
// the cases' `ensures`), and the claims that all the values it allows meet stay proved: bounds under
// every rewrite but reassociation, which keeps only the order against an operand that may stand for a
// partial result.
@test
fn float_rewrites_break_only_their_claims() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(// IEEE claims each float rewrite can break.
pub fn recip(x: f32) f32
    requires x == 10.0
    ensures |r| r.to_bits() == 0x40555555
{
    return x / 3.0;
}
pub fn plus_zero(x: f32) f32
    requires x == 0.0
    ensures |r| r.is_sign_positive()
{
    return x + 0.0;
}
pub fn over_zero(x: f32) f32
    requires x == 0.0
    ensures |r| r > 0.0
{
    return 1.0 / (x + 0.0);
}
pub fn times_zero(x: f32) f32
    requires x.is_infinite()
    ensures |r| r.is_nan()
{
    return x * 0.0;
}
pub fn below_nan(x: f32) bool
    requires x.is_nan()
    ensures |r| !r
{
    return x < 1.0;
}
pub fn fused(a: f32, c: f32) f32
    requires a == 1.000244140625 && c == -1.0
    ensures |r| r == 0.00048828125
{
    return a * a + c;
}
pub fn inlined(m: f32, c: f32) f32
    requires m == 1.00048828125 && c == -1.0
    ensures |r| r == 0.00048828125
{
    return m + c;
}

// Bounds every rewrite but reassociation keeps.
pub fn sum_in(x: f32) f32
    requires x.is_finite() && x >= 0.0 && x <= 1.0
    ensures |r| r <= 2.0
{
    return x + 1.0;
}
pub fn quot_in(x: f32) f32
    requires x.is_finite() && x >= 0.0 && x <= 1.0
    ensures |r| r <= 0.5
{
    return x / 2.0;
}
pub fn fma_in(a: f32, b: f32, c: f32) f32
    requires a.is_finite() && b.is_finite() && c.is_finite()
    requires a >= 0.0 && a <= 1.0 && b >= 0.0 && b <= 1.0 && c >= 0.0 && c <= 1.0
    ensures |r| r >= -1.0 && r <= 3.0
{
    return a * b + c;
}

// Order claims every rewrite keeps: against the operand that may stand for a partial result or a
// product, and through a loop that reassociation reorders.
pub fn grows(x: f32, y: f32) f32
    requires x.is_finite() && y.is_finite()
    ensures |r| r >= x
{
    return x + y.abs();
}
pub fn scales(x: f32, y: f32) f32
    requires x.is_finite() && y.is_finite() && x > 0.0
    ensures |r| r >= x
{
    return x * (y.abs() + 1.0);
}
pub fn total(a: []f32) f32
    requires forall i in 0..a.len() { a[i].is_finite() && a[i] >= 0.0 }
    ensures |r| !r.is_nan() && r >= 0.0
{
    let mut s: f32 = 0.0;
    for i in 0..a.len() invariant !s.is_nan() && s >= 0.0 {
        s = s + a[i];
    }
    return s;
}

// No slack: a sum with a fused product stays at least 0; a reassociated one may not (`a` may be a -0
// whose partial product is negative).
pub fn fused_ge(a: f32, b: f32, c: f32) f32
    requires a.is_finite() && b.is_finite() && c.is_finite() && a >= 0.0 && b >= 0.0 && c >= 0.0
    ensures |r| r >= 0.0
{
    return a * b + c;
}

fn main() i32 {
    return 0;
})",
    );
    let cases: [](str, str) = [
        ("", ""),
        ("-freciprocal-math", "4"),
        ("-fno-signed-zeros", "10 16"),
        ("-ffinite-math-only", "28"),
        ("-ffinite-math-only -fno-signed-zeros", "10 16 22 28"),
        ("-ffp-contract=fast", "10 16 34 40"),
        ("-fassociative-math", "10 16 22 34 40 48 61 95"),
        ("-ffast-math", "4 10 16 22 28 34 40 48 61 95"),
    ];
    for k in 0..cases.len() {
        let (flags, want) = cases[k];
        let r = p.compile_flags(flags, "main.spc");
        let mut got = String::new();
        let mut err = false;
        for line in r.text().lines() {
            if line.starts_with("error") {
                err = true;
            } else if err && line.starts_with("--> ") {
                err = false;
                let at = line.find("main.spc:");
                assert(at >= 0, line);
                let rest = line.slice(at as usize + 9, line.len());
                let n = rest.slice(0, rest.find(":") as usize);
                if got.len() != 0 {
                    got.push_str(" ");
                }
                got.push_str(n);
            }
        }
        if got.as_str() != want {
            eprintln("{}: errors at lines '{}', expected '{}':\n{}", flags, got, want, r.text());
        }
        assert(got.as_str() == want, flags);
    }
    // std's packing holds its own conversions under every rewrite (`-ffast-math` enables all of them).
    p.mkfile(
        "packed.spc",
        M"(import std::math::packing;
import std::math::vec;

pub fn packed(x: f32, y: f32) u32 {
    return packing::pack_unorm2x16(vec::Vec::<f32, 2> { e: [x, y] });
}

fn main() i32 {
    return 0;
})",
    );
    let pr = p.compile_flags("-ffast-math", "packed.spc");
    assert(pr.ok(), "std packing holds under -ffast-math");
}

// Negative soundness tests for panicking &mut unwind, held-block laundering sinks, raw-pointer
// invalidation, unchecked overflow under panics if, non-pure generic const fn, and Ord::cmp laws.
@test
fn prover_soundness_rejections() {
    const HOLD_H: str = M"(struct H
    invariant self.p != null && Global::owns(self.p, 8, 8)
{
    p: *mut u64,
}
extend H as Free {
    fn free(self: &mut H) {
        let mut g = Global {};
        unsafe g.dealloc(self.p, 8, 8);
    }
}
)";
    let mut b = cli::Batch::new("", "fn main() i32 {\n    return 0;\n}\n");
    b.add(
        "callee that may panic given &mut into held block must prove post-write invariant",
        M"(struct Hold
    invariant self.p != null && Global::owns(self.p, 8, 8) && unsafe *self.p == 7
{
    p: *mut u64,
}
extend Hold as Free {
    fn free(self: &mut Hold) {
        let mut g = Global {};
        unsafe g.dealloc(self.p, 8, 8);
    }
}
fn may_fail(x: &mut u64)
    panics if true
{
    *x = 1;
}
fn bad()
    panics if true
{
    let mut g = Global {};
    let q = (unsafe g.alloc(8, 8)) as *mut u64;
    unsafe *q = 7;
    let t = Hold { p: q };
    may_fail(unsafe &mut *t.p);
    unsafe *t.p = 7;
})",
        "cannot prove the invariant of 'Hold'",
    );
    b.add(
        "storing a pointer from an invariant-holding value in a static is rejected",
        format("static mut LEAK: *mut u64 = null;\n{}fn bad(h: &H) {{\n    unsafe LEAK = h.p;\n}}", HOLD_H).as_str(),
        "cannot store a pointer derived from an invariant-holding value in a static",
    );
    b.add(
        "storing a pointer from an invariant-holding value in unrelated memory is rejected",
        format("{}fn bad(h: &H, out: *mut *mut u64) {{\n    unsafe *out = h.p;\n}}", HOLD_H).as_str(),
        "cannot store a pointer derived from an invariant-holding value in unrelated memory",
    );
    b.add(
        "returning an integer cast from a pointer of an invariant-holding value is rejected",
        format("{}fn bad(h: &H) usize {{\n    return h.p as usize;\n}}", HOLD_H).as_str(),
        "cannot return an integer cast from a pointer of an invariant-holding value",
    );
    b.add(
        "passing an integer cast from a pointer of an invariant-holding value to a writing call is rejected",
        format(
            "static mut SINK: usize = 0;\n{}fn record(a: usize) {{\n    unsafe SINK = a;\n}}\nfn bad(h: &H) {{\n    let a = h.p as usize;\n    record(a);\n}}",
            HOLD_H,
        ).as_str(),
        "cannot pass an integer cast from a pointer of an invariant-holding value to a writing call",
    );
    b.add(
        "raw-pointer write *s.a invalidates *s.a == 7",
        M"(struct Pair {
    a: *mut u64,
    b: *mut u64,
}
fn bad(s: &mut Pair)
    requires s.a != null && s.b != null && s.a != s.b && unsafe *s.a == 7
    ensures unsafe *s.a == 7
{
    unsafe *s.a = 3;
})",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "unchecked overflow under panics if wraps in release",
        M"(fn bad(x: u64) u64
    panics if x == u64::MAX
    ensures |r| r as int == x as int + 1
{
    return x + 1;
})",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "generic const fn writing through a raw pointer is not pure",
        M"(struct Boxed<T> {
    v: T,
}
const fn write_ret<T: Copy>(p: *mut T, x: T) Boxed<T>
    requires p != null
    ensures unsafe *p == x
{
    unsafe *p = x;
    return Boxed::<T> { v: x };
}
fn bad(p: *mut u64)
    requires p != null && unsafe *p == 1
{
    let _ = write_ret::<u64>(p, 2);
    assert false by {};
})",
        "cannot prove this 'assert'",
    );
    b.add(
        "Ord::cmp writing through a static pointer is rejected",
        M"(static mut PTR: *mut u64 = null;
struct BadK {
    v: u64,
}
extend BadK as Eq {
    pub fn eq(self: &BadK, other: &BadK) bool {
        return self.v == other.v;
    }
}
extend BadK as Ord {
    pub fn cmp(self: &BadK, other: &BadK) i32 {
        unsafe *PTR = 1;
        return self.v.cmp(&other.v);
    }
})",
        "cannot prove that this 'cmp' writes no memory",
    );
    b.add(
        "generic Ord::cmp forgets invariant static value",
        M"(static mut G: u64 = 1 invariant G > 0;
fn bad<K: Ord>(a: &K, b: &K) {
    let g0 = unsafe G;
    let _ = a.cmp(b);
    let g1 = unsafe G;
    assert g1 == g0 by {};
})",
        "cannot prove this 'assert'",
    );
    b.add(
        "asymmetric Ord::cmp is rejected",
        M"(struct BadOrd {
    v: u64,
}
extend BadOrd as Eq {
    pub fn eq(self: &BadOrd, other: &BadOrd) bool {
        return self.v == other.v;
    }
}
extend BadOrd as Ord {
    pub fn cmp(self: &BadOrd, other: &BadOrd) i32 {
        return -1;
    }
})",
        "cannot prove",
    );
    b.add(
        "array of UnsafeCell cannot conform to Hash",
        M"(import std::mem::cell as *;
import std::spec::seq as *;
struct ArrCell {
    xs: [UnsafeCell<u64>; 2],
}
extend ArrCell as Eq {
    spec fn equiv(self: &ArrCell, other: &ArrCell) bool {
        return true;
    }
    pub fn eq(self: &ArrCell, other: &ArrCell) bool {
        return true;
    }
    lemma equiv_refl(a: &ArrCell) {}
    lemma equiv_sym(a: &ArrCell, b: &ArrCell) {}
    lemma equiv_trans(a: &ArrCell, b: &ArrCell, c: &ArrCell) {}
}
extend ArrCell as Hash {
    spec fn hash_chunks(self: &ArrCell) Seq<Seq<u8>> {
        return Seq::<Seq<u8>>::empty();
    }
    lemma hash_equiv(a: &ArrCell, b: &ArrCell) {}
    pub fn hash_into<H: Hasher>(self: &ArrCell, _h: &mut H) {}
})",
        "cannot conform to 'Hash': it may hold an 'UnsafeCell'",
    );
    b.add(
        "generic comparator without cell_free guard cannot preserve slice view",
        M"(import std::spec::seq as *;
interface ProbeCmp<T>: Copy {
    fn cmp(self: Self, a: &T, b: &T) i32
        panics if true;
}
fn bad<T, C: ProbeCmp<T>>(v: []mut T, c: C) i32
    requires v.len() >= 2
    ensures v.view() == old(v.view())
    panics if true
{
    return c.cmp(&unsafe v.ptr[0], &unsafe v.ptr[1]);
})",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "as_mut_slice mutation invalidates old Vector element view",
        M"(import std::spec::seq as *;
fn bad(v: &mut Vector<u64>)
    requires v.view().len() >= 2
    ensures v.view()[0] == old(v.view())[0]
    panics if true
{
    v.as_mut_slice().swap(0, 1);
})",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "typed slice memcpy invalidates old destination element",
        M"(import std::spec::seq as *;
extern "C" {
    fn memcpy(dst: *mut void, src: *const void, n: usize) *mut void;
}
fn bad(dst: []mut u64, src: []mut u64)
    requires dst.len() >= 2 && src.len() >= 2
    ensures dst.view()[0] == old(dst.view())[0]
    panics if false
{
    unsafe {
        memcpy(dst.ptr, src.ptr, 2 * sizeof(u64));
    }
})",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "typed owned-block memcpy invalidates overwritten element",
        M"(import std::spec::seq as *;
extern "C" {
    fn memcpy(dst: *mut void, src: *const void, n: usize) *mut void;
}
struct OwnedBuf<T>
    invariant self.cap >= 4 && block(self.ptr).len() == self.cap as int
{
    @owned ptr: *mut T,
    cap: usize,
}
extend<T> OwnedBuf<T> {
    fn bad(self: &mut OwnedBuf<T>)
        requires sizeof(T) > 0 && 2 * sizeof(T) as int <= isize::MAX as int
        ensures block(self.ptr)[2] == old(block(self.ptr))[2]
        panics if false
    {
        unsafe {
            memcpy(self.ptr + 2, self.ptr, 2 * sizeof(T));
        }
    }
})",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "Dict with custom Eq does not equate non-equivalent keys",
        M"(import std::spec::dict as *;
@derive(Copy)
struct ModKey {
    v: u32,
}
extend ModKey as Eq {
    spec fn equiv(self: &ModKey, other: &ModKey) bool {
        return self.v % 10 == other.v % 10;
    }
    pub fn eq(self: &ModKey, other: &ModKey) bool {
        return self.v % 10 == other.v % 10;
    }
    lemma equiv_refl(a: &ModKey) {}
    lemma equiv_sym(a: &ModKey, b: &ModKey) {}
    lemma equiv_trans(a: &ModKey, b: &ModKey, c: &ModKey) {}
}
lemma bad(d: Dict<ModKey, u64>, v: u64)
    requires !d.has(ModKey { v: 2 })
    ensures d.insert(ModKey { v: 1 }, v).has(ModKey { v: 2 })
{})",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "ro_owned_param rejects Cell element mutated across call",
        M"(import std::mem::cell as *;
import std::spec::seq as *;
struct CellBox {
    @owned ptr: *mut Cell<u64>,
}
extend CellBox {
    const fn get(self: &CellBox) &Cell<u64> {
        return unsafe &self.ptr[0];
    }
}
fn bad(b: &CellBox)
    requires block(b.ptr).len() == 1
{
    let r = b.get();
    let v0 = r.get();
    r.set(v0.wrapping_add(1));
    assert r.get() == v0 by {};
})",
        "cannot prove this 'assert'",
    );
    b.add(
        "ro_owned_param rejects non-owned raw pointer ref across call",
        M"(extern "C" {
    fn poke();
}
struct RawWrap {
    ptr: *mut u64,
}
extend RawWrap {
    const fn get(self: &RawWrap) &u64 {
        return unsafe &self.ptr[0];
    }
}
fn bad(w: &RawWrap) {
    let r = w.get();
    let v0 = *r;
    unsafe poke();
    assert *r == v0 by {};
})",
        "cannot prove this 'assert'",
    );
    b.add(
        "ro_owned_param rejects mutable Box mutated across call",
        M"(fn poke(b: &mut Box<u64>) {
    b.set(99);
}
fn bad(b: &mut Box<u64>) {
    let v0 = *b.get();
    poke(b);
    assert *b.get() == v0 by {};
})",
        "cannot prove this 'assert'",
    );
    b.add(
        "float sqrt-square duality rejects subnormal underflow",
        M"(lemma bad(a: f64, b: f64)
    requires a >= 0.0 && a * a <= b && !b.is_nan()
    ensures a <= b.sqrt()
{})",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "float sqrt-squared round-trip rejects exact 0-ULP equality",
        M"(lemma bad(b: f64)
    requires b.is_normal() && b > 0.0
    ensures b.sqrt() * b.sqrt() == b
{})",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "float self-quotient rejects zero and infinity",
        M"(lemma bad(a: f64)
    requires !a.is_nan()
    ensures a / a == 1.0
{})",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "float itof product bridge rejects non-exact u64 operands",
        M"(lemma bad(a: u64, b: u64)
    requires a <= 100000000000000000 && b <= 2
    ensures (a as f64) * (b as f64) == (a * b) as f64
{})",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "float sqrt-of-square rejects overflow to infinity",
        M"(lemma bad(a: f64)
    requires a >= 0.0 && a.is_finite()
    ensures (a * a).sqrt() == a
{})",
        "cannot prove this 'ensures' clause",
    );
    b.add(
        "unmodeled trapping SIMD gather fails in function with contracts",
        M"(import std::simd;
fn bad(xs: []u32, idx: u32x4) u32x4
    requires xs.len() >= 4
{
    return simd::gather(xs, idx, Mask::<4>::splat(true), u32x4::splat(0));
})",
        "cannot prove",
    );
    b.add(
        "SIMD lane addition overflow fails without lane bound",
        M"(import std::simd;
fn bad(a: u32x4, b: u32x4) u32x4
    requires true
{
    return a + b;
})",
        "cannot prove",
    );
    b.add(
        "SIMD lane division by possibly zero lane fails",
        M"(import std::simd;
fn bad(a: u32x4, b: u32x4) u32x4
    requires true
{
    return a / b;
})",
        "cannot prove",
    );
    b.add(
        "SIMD load past slice length fails",
        M"(import std::simd;
fn bad(xs: []i16, j: usize) i16x8
    requires j <= xs.len() && xs.len() - j >= 4
{
    return simd::load::<i16, 8>(xs, j);
})",
        "cannot prove",
    );
    b.add(
        "mutable field call returning pointer refreshes field state",
        M"(struct It { idx: usize, cap: usize }
extend It {
    fn next1(self: &mut It) Option<*const i64>
        ensures |r| old(self.idx) < self.cap ==> self.idx > old(self.idx)
    {
        if self.idx >= self.cap { return None; }
        self.idx = self.idx + 1;
        return Some(null);
    }
}
struct Wrap { it: It }
fn bad(w: &mut Wrap) Option<*const i64>
    ensures true
{
    switch w.it.next1() {
        Some(x) => { assert false by {}; return Some(x); },
        None => { return None; },
    }
})",
        "cannot prove this 'assert'",
    );
    h::expect_build_errs(b);
}
