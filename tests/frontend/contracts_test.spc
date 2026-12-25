// Contracts: `requires`, `ensures`, `decreases` and loop `invariant` clauses, their checks, the
// prover that runs in every build, `@prove_exhaustive` (a proof by evaluation of every input), ghost
// code (`spec fn`, `lemma`, `assert .. by`, `int` and `nat`), and the flags that keep the checks at run
// time (`-fcontract-checks`) or skip the proofs (`-fno-prove`).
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

fn proved_contracts(b: &mut h::ExitBatch) {
    // Orders: a derived struct order its own `cmp` decides, an enum's law through `if let` on its second
    // variant, a generic comparison after a law, and the orders of `str` and of a tuple.
    // A spec function whose type parameters have no bounds reads no memory through them: its value at a moved
    // parameter holds after a call that may write memory.
    b.add(
        "an unbounded spec function across a move",
        M"(import std::spec::seq as *;

@opaque
spec fn first_is<K>(a: Seq<K>, k: K) bool {
    return a.len() == 1 && a[0] == k;
}

fn consume<K>(k: K) {}

fn keep<K>(key: K, s: Seq<K>)
    requires first_is::<K>(s, key)
    ensures first_is::<K>(s, key)
{
    consume::<K>(key);
}

fn main() i32 {
    return 0;
}
)",
        0,
    );
    // Tuples of type parameters' values are equal where their members are.
    b.add(
        "tuples equal by members",
        M"(import std::spec::seq as *;

lemma same<K, V>(a: Seq<K>, b: Seq<V>, s: Seq<(K, V)>, t: Seq<(K, V)>)
    requires a.len() == 2 && b.len() == 2 && s.len() == 2 && t.len() == 2
    requires forall j in 0..s.len() { s[j] == (a[j], b[j]) && t[j] == (a[j], b[j]) }
    ensures forall j in 0..s.len() { s[j] == t[j] }
{}

lemma by_members<K, V>(x: (K, V), y: (K, V))
    requires x.0 == y.0 && x.1 == y.1
    ensures x == y
{}

fn main() i32 {
    return 0;
}
)",
        0,
    );
    // A comparison writes no memory: a block the body holds keeps its value across a generic `cmp`.
    b.add(
        "a block kept across a generic comparison",
        M"(fn keep<T: Ord>(x: &T, z: &T, p: *mut u32)
    requires Global::owns(p as *mut void, 4, 4) && unsafe *p == 5
    ensures Global::owns(p as *mut void, 4, 4)
{
    let _c = x.cmp(z);
    assert unsafe *p == 5 by {};
}

fn main() i32 {
    return 0;
}
)",
        0,
    );
    b.add(
        "orders and their laws",
        M"(struct P {
    pub a: u8,
    pub b: u8,
}

extend P as Eq {}

extend P as Ord {
    pub fn cmp(self: &P, other: &P) i32 {
        if self.a != other.a {
            return if self.a < other.a {
                -1
            } else {
                1
            };
        }
        return if self.b < other.b {
            -1
        } else if self.b > other.b {
            1
        } else {
            0
        };
    }
}

enum R<T, E> {
    A(T),
    B(E),
}

spec fn r_less<T: Ord, E: Ord>(s: &R<T, E>, o: &R<T, E>) bool {
    return switch s {
        A(a) => switch o {
            A(b) => T::less(a, b),
            B(_) => true,
        },
        B(a) => switch o {
            A(_) => false,
            B(b) => E::less(a, b),
        },
    };
}

lemma r_irrefl<T: Ord, E: Ord>(a: &R<T, E>)
    ensures !r_less(a, a)
{
    if let A(x) = a {
        T::less_irrefl(x);
    }
    if let B(x) = a {
        E::less_irrefl(x);
    }
}

fn least<T: Ord>(x: &T, y: &T, z: &T) bool
    requires T::less(x, y) && T::less(y, z)
    ensures |r| r
{
    T::less_trans(x, y, z);
    let c = x.cmp(z);
    return c < 0;
}

fn main() i32 {
    let p = P { a: 1, b: 2 };
    let q = P { a: 1, b: 3 };
    let r = P { a: 2, b: 0 };
    if !least(&p, &q, &r) {
        return 1;
    }
    let s = "ab";
    let t = "abc";
    let u = (1u8, 2i32, 3u64);
    let v = (1u8, 2i32, 4u64);
    return p.cmp(&q) + s.cmp(&t) + u.cmp(&v) + 3;
})",
        0,
    );
    // An interface's spec function with a default body: a conformance that defines none takes it, with
    // its `Self` the conformance's type; one that defines it overrides it.
    b.add(
        "an interface spec function's default body and an override",
        M"(interface Sized {
    spec fn cap() u32;
    spec fn fits(x: u32) bool {
        return x < Self::cap();
    }
    fn put(self: &Self, x: u32) u32
        requires Self::fits(x);
}
struct Small {}
extend Small as Sized {
    spec fn cap() u32 {
        return 4;
    }
    fn put(self: &Small, x: u32) u32
        requires Self::fits(x)
    {
        return x;
    }
}
struct Wide {}
extend Wide as Sized {
    spec fn cap() u32 {
        return 100;
    }
    spec fn fits(x: u32) bool {
        return x <= Self::cap();
    }
    fn put(self: &Wide, x: u32) u32
        requires Self::fits(x)
    {
        return x;
    }
}
fn main(args: Vector<str>) i32 {
    let k = args.len() as u32;
    let mut r = Small {}.put(3) + Wide {}.put(100);
    if k < 4 {
        r += Small {}.put(k);
    }
    return r as i32;
}
)",
        104,
    );
    // A function with contracts calls ones without: a `const fn` where its walk at the arguments returns
    // (over constants, a size; under the caller's `requires`), and a body with no operation that may panic
    // (a shift and a division by constants).
    b.add(
        "calls of functions without contracts that cannot panic there",
        M"(struct Big {
    a: [u64; 5],
}
const AL: usize = 64;
const fn bytes() usize {
    return (sizeof(Big) + AL - 1) / AL * AL;
}
const fn inc(x: u32) u32 {
    return x + 1;
}
fn mix(x: u64) u64 {
    return (x >> 3) / 5;
}
fn f(x: u32) u32
    requires x < 10
    ensures |r| r == x + 1
{
    return inc(x);
}
fn main() i32 {
    return (bytes() as u64 + mix(40) + f(1) as u64) as i32;
}
)",
        67,
    );
    // Ghost code reads a `const fn` that ends as its body: a law over the program's own functions, a
    // recursion under `decreases` by induction, an operation where it fits; a lemma call gives real code
    // the law.
    b.add(
        "lemmas over const fns read their bodies",
        M"(const fn clamp(x: u32, hi: u32) u32 {
    if x > hi {
        return hi;
    }
    return x;
}
const fn double(x: u32) u32 {
    return x * 2;
}
const fn sum_to(n: u32) u64
    requires n <= 1000
    ensures |r| r <= n as u64 * 1000
    decreases n
{
    if n == 0 {
        return 0;
    }
    return n as u64 + sum_to(n - 1);
}
lemma clamp_le(x: u32, hi: u32)
    ensures clamp(x, hi) <= hi
{}
lemma double_even(x: u32)
    requires x < 1000
    ensures double(x) % 2 == 0
{}
lemma sum_ge(n: u32)
    requires n <= 1000
    ensures sum_to(n) >= n as u64
{}
fn main(args: Vector<str>) i32 {
    let k = args.len() as u32;
    let c = clamp(k + 40, 7);
    clamp_le(k + 40, 7);
    let a: [u32; 8] = [0, 1, 2, 3, 4, 5, 6, 7];
    sum_ge(4);
    return (a[c as usize] + double(3) + sum_to(4) as u32) as i32;
}
)",
        23,
    );
    // A literal of a generic struct with an array member is the value of its elements, and a narrowing cast
    // inside a function without clauses keeps every value in its definition: a round trip proves both ways.
    b.add(
        "lemmas over generic struct values and narrowing casts",
        M"(struct Pair<T, const N: usize> {
    e: [T; N],
}
const fn pack(v: Pair<i16, 2>) i32 {
    return ((v.e[0] as u16) as u32 | (v.e[1] as u16) as u32 << 16) as i32;
}
const fn unpack(p: i32) Pair<i16, 2> {
    return Pair::<i16, 2> { e: [p as i16, (p as u32 >> 16) as i16] };
}
lemma round_trip(v: Pair<i16, 2>, p: i32)
    ensures unpack(pack(v)).e == v.e
    ensures pack(unpack(p)) == p
{}
fn main(args: Vector<str>) i32 {
    let v = Pair::<i16, 2> { e: [-3, args.len() as i16 + 30] };
    return unpack(pack(v)).e[1];
}
)",
        31,
    );
    // A spec function's or a lemma's body never runs: a value of a type parameter is read there as often as
    // the proof needs, as in a clause.
    b.add(
        "a lemma reads a value of a type parameter twice",
        M"(import std::spec::seq as *;

lemma pushed_twice<T>(s: Seq<T>, x: T)
    ensures s.push(x).len() == s.len() + 1
{
    ghost let a = s.push(x);
    ghost let b = s.push(x);
    assert a == b by {};
}
fn main(args: Vector<str>) i32 {
    return args.len() as i32 + 4;
}
)",
        5,
    );
    // In ghost code a call through a built-in type reaches its conformance, a blanket `extend<T: Int> T` too,
    // and the generic body's operators and `T::one()` reach the built-in's `const fn` conformances.
    b.add(
        "lemmas through blanket conformances of built-in types",
        M"(import std::math::scalar as *;
import std::math::vec as *;

pub interface Dec: Elem {
    fn dec(x: Self) Self;
    fn three(x: Self) Vec<Self, 3>;
}
extend<T: Int> T as Dec {
    pub const fn dec(x: T) T {
        return x - T::one();
    }
    pub const fn three(x: T) Vec<T, 3> {
        return Vec::<T, 3>::new(x, x, x);
    }
}
lemma dec_i16(a: i16)
    requires a > 0
    ensures i16::dec(a) == a - 1
{}
lemma three_u32(a: u32)
    ensures u32::three(a).e[2] == a
{}
fn main(args: Vector<str>) i32 {
    return i32::dec(args.len() as i32 + 6);
}
)",
        6,
    );
    // Ghost code unfolds a `const fn` with a loop by running the loop, and a call that writes through a
    // `&mut` argument (an automatic one too) gives its referent the value the callee leaves.
    b.add(
        "lemmas over loops and writes through `&mut` arguments",
        M"(const fn set_low(x: &mut u32, v: u32) {
    if *x > 10 {
        *x = *x - 10;
    }
    *x = *x & ~0xFu32 | v & 0xF;
}
const fn twice(v: u32) u32 {
    let mut r = v;
    for _i in 0..2 {
        set_low(&mut r, 3);
    }
    return r;
}
struct C { n: u32 }
extend C {
    const fn bump(self: &mut C) {
        self.n = self.n + 1;
    }
}
const fn bumped(n: u32) u32 {
    let mut c = C { n: n };
    c.bump();
    c.bump();
    return c.n;
}
lemma twice_small(v: u32)
    requires v <= 10
    ensures twice(v) == (v & ~0xFu32 | 3)
{}
lemma bumped_adds(n: u32)
    requires n < 100
    ensures bumped(n) == n + 2
{}
fn main(args: Vector<str>) i32 {
    return twice(args.len() as u32) as i32 + bumped(1) as i32;
}
)",
        6,
    );
    // A clause's `==` through an `Eq` conformance is that conformance's body: `Option`'s, then the payload's.
    b.add(
        "clauses that compare through Eq conformances",
        M"(struct P { a: u32, b: i16 }
extend P as Eq {
    pub const fn eq(self: &P, other: &P) bool {
        return self.a == other.a && self.b == other.b;
    }
}
fn pick(v: u64) Option<u64>
    ensures |r| (r == Option::<u64>::None) == (v != 0)
    ensures |r| v != 0 || r == Some(v)
{
    if v != 0 {
        return None;
    }
    return Some(v);
}
fn point(v: u32) Option<P>
    ensures |r| r == Some(P { a: v, b: -1 })
{
    return Some(P { a: v, b: -1 });
}
fn main(args: Vector<str>) i32 {
    return pick(args.len() as u64 - 1).is_some() as i32 + point(3).is_some() as i32 + 5;
}
)",
        7,
    );
    // A raw read through a slice's `ptr`, or a `str` made of it, is the slice's element where the index is
    // below the lengths.
    b.add(
        "lemmas over raw reads of slices and strings",
        M"(const fn first(s: []u8) u8 {
    return unsafe s.ptr[0];
}
const fn ascii2(s: []u8) bool {
    let t = unsafe str::from_raw(s.ptr, 2);
    return unsafe t.ptr()[0] < 0x80 && unsafe t.ptr()[1] < 0x80;
}
lemma first_is_the_element(s: []u8)
    requires s.len() >= 1
    ensures first(s) == s[0]
{}
lemma two_ascii_bytes_are_utf8(s: []u8)
    requires s.len() == 2 && s[0] < 0x80 && s[1] < 0x80
    ensures ascii2(s)
{}
fn main(args: Vector<str>) i32 {
    let b: [u8; 2] = [0x41, 0x42];
    return first(b) as i32 - 0x40 + ascii2(b) as i32 + args.len() as i32 - 1;
}
)",
        2,
    );
    // Ghost code assumes the `ensures` of a function whose loops have measures (its `decreases`), also
    // through an interface at a type: the conformance's clauses.
    b.add(
        "lemmas over the clauses of measured loops through conformances",
        M"(pub interface Sum: Copy {
    fn sum_to(self: Self) Self;
}
spec fn tri(n: u32) int
    decreases n
{
    if n == 0 {
        return 0;
    }
    return tri(n - 1) + n as int;
}
extend u32 as Sum {
    pub const fn sum_to(self: u32) u32
        ensures |r| self > 1000 || r as int == tri(self)
        decreases self
    {
        let mut s: u32 = 0;
        let mut i: u32 = 0;
        while i < self && i < 1000
            invariant i <= self && i <= 1000 && s as int == tri(i) && s as int <= i as int * 1000
            decreases self - i
        {
            i += 1;
            s += i;
        }
        return s;
    }
}
const fn total<T: Sum>(x: T) T {
    return x.sum_to();
}
lemma total_is_tri(n: u32)
    requires n <= 1000
    ensures total(n) as int == tri(n)
{}
fn main(args: Vector<str>) i32 {
    return total(args.len() as u32 + 2) as i32;
}
)",
        6,
    );
    // `count_ones` is the sum of the bits, and a complement's count the width less the count; a remainder by
    // an unknown divisor has the dividend's sign and lies strictly inside the divisor's magnitude.
    b.add(
        "bit counts and remainders by unknown divisors",
        M"(fn bits(x: u64) usize
    ensures |r| r <= 64
{
    return x.count_ones();
}
fn rem_in(x: i32, d: i32) i32
    requires d != 0 && !(x == i32::MIN && d == -1)
    ensures |r| d > 0 ==> r < d && r as i64 > -(d as i64)
    ensures |r| d < 0 ==> r > d && (r as i64) < -(d as i64)
    ensures |r| x >= 0 ==> r >= 0
{
    return x % d;
}
lemma ones_split(x: u32)
    ensures x.count_zeros() + x.count_ones() == 32
{}
fn main(args: Vector<str>) i32 {
    return bits(0xFF) as i32 + rem_in(-7, 3) + args.len() as i32 - 1;
}
)",
        7,
    );
    // Twenty branches in a row make 2^20 paths: the walk that merges them at each join proves the call's
    // `requires` past the exact walk's budget.
    b.add(
        "a call after twenty branches in a row",
        M"(fn quarter(i: usize) usize
    requires i < 1000
    ensures |r| r < 4
{
    return i % 4;
}
fn many(a: &[u32; 4], x: u32, n: usize) u32 {
    let mut s: u32 = 0;
    if (x & 1) != 0 { s += 1; }
    if (x & 2) != 0 { s += 1; }
    if (x & 4) != 0 { s += 1; }
    if (x & 8) != 0 { s += 1; }
    if (x & 16) != 0 { s += 1; }
    if (x & 32) != 0 { s += 1; }
    if (x & 64) != 0 { s += 1; }
    if (x & 128) != 0 { s += 1; }
    if (x & 256) != 0 { s += 1; }
    if (x & 512) != 0 { s += 1; }
    if (x & 1024) != 0 { s += 1; }
    if (x & 2048) != 0 { s += 1; }
    if (x & 4096) != 0 { s += 1; }
    if (x & 8192) != 0 { s += 1; }
    if (x & 16384) != 0 { s += 1; }
    if (x & 32768) != 0 { s += 1; }
    if (x & 65536) != 0 { s += 1; }
    if (x & 131072) != 0 { s += 1; }
    if (x & 262144) != 0 { s += 1; }
    if (x & 524288) != 0 { s += 1; }
    return s + a[quarter(n % 1000)];
}
fn main() i32 {
    let a = [1u32, 2, 3, 4];
    return many(&a, 5, 1002) as i32;
}
)",
        5,
    );
    // A clause's `const fn` call through a `&mut` parameter (`c.get()`) reads the caller's value at the
    // call; a call that only reads leaves the parameter's target as it was (`old(c.get())`).
    b.add(
        "a const fn of a mutable parameter in clauses",
        M"(struct C { n: u32 }
extend C {
    const fn get(self: &C) u32 ensures |r| r == self.n { return self.n; }
    fn need(self: &mut C) requires self.n < u32::MAX { self.n += 1; }
}
fn f(c: &mut C)
    requires c.get() < u32::MAX
    ensures old(c.get()) < u32::MAX
{
    c.need();
}
fn g(c: &mut C) u32 requires c.get() < u32::MAX {
    return 1;
}
fn main() i32 {
    let mut c = C { n: 0 };
    let mut d = C { n: 5 };
    let k = g(&mut d);
    f(&mut c);
    return (c.n + k) as i32;
}
)",
        2,
    );
    // A trusted extern function's `ensures` holds at its calls; a `@noreturn` one ends the path.
    b.add(
        "trusted extern contracts",
        M"(extern "C" {
    @trusted
    fn llabs(x: i64) i64 requires x > -1000, x < 1000 ensures |r| r >= 0 && r < 1000;
    @noreturn
    fn abort() void;
}
fn small(a: i64) u8 requires a > -1000, a < 1000 ensures |r| r < 250 {
    let k = unsafe llabs(a);
    if k >= 250 {
        unsafe abort();
    }
    return k as u8;
}
fn main() i32 {
    return small(-7);
}
)",
        7,
    );
    b.add(
        "a sum modulo a bound",
        M"(fn add_mod(a: u32, b: u32, m: u32) u32
    requires m > 0, m <= 1000, a < m, b < m
    ensures |r| r < m
{
    let s = a + b;
    return if s >= m { s - m } else { s };
}
fn main() i32 {
    return add_mod(3, 4, 5) as i32;
}
)",
        2,
    );
    b.add(
        "a counting loop and its invariants",
        M"(fn count(n: u32) u32
    ensures |r| r == n
{
    let mut acc: u32 = 0;
    for i in 0..n
        invariant i <= n
        invariant acc == i
    {
        acc += 1;
    }
    return acc;
}
fn main() i32 {
    return count(7) as i32;
}
)",
        7,
    );
    b.add(
        "a callee's ensures and a slice's length",
        M"(fn inc(x: u32) u32
    requires x < 100
    ensures |r| r == x + 1
{
    return x + 1;
}
fn twice(x: u32) u32
    requires x < 50
    ensures |r| r == x + 2
{
    return inc(inc(x));
}
fn get(xs: []u32, i: usize) u32
    requires i < xs.len()
{
    return xs[i];
}
fn first(xs: []u32) u32
    requires xs.len() > 0
{
    return get(xs, 0);
}
fn main() i32 {
    let xs: [u32; 3] = [4, 5, 6];
    let mut t: u32 = 0;
    for i in 0..10u32 {
        t = inc(i);
    }
    return (twice(3) + t + xs[0]) as i32;
}
)",
        19,
    );
    b.add(
        "a recursion with a measure and a casted difference",
        M"(fn down(n: u64) u64
    ensures |r| r == 0
    decreases n
{
    if n == 0 {
        return 0;
    }
    return down(n - 1);
}
fn gap(a: i32, b: i32) u32
    ensures |r| a == b || r > 0
{
    if a > b {
        return (a as i64 - b as i64) as u32;
    }
    return (b as i64 - a as i64) as u32;
}
fn main() i32 {
    return (down(100000) + gap(2, 9) as u64) as i32;
}
)",
        7,
    );
    b.add(
        "fields, a method through a mutable reference, arrays and their views",
        M"(struct P {
    v: u32,
    w: u32,
}
extend P {
    fn bump(self: &mut P)
        requires self.v < 10
    {
        self.v += 1;
    }
}
fn first(xs: []u32) u32
    requires xs.len() > 0
{
    return xs[0];
}
fn pick(a: [u32; 4], i: usize) u32
    requires i < 4
{
    return a[i];
}
fn field_sum(p: P) u32
    requires p.v < 100
    requires p.w < 100
    ensures |r| r < 200
{
    return p.v + p.w;
}
fn set_field() u32
    ensures |r| r == 3
{
    let mut p = P { v: 1, w: 2 };
    p.v = 3;
    return p.v;
}
fn main() i32 {
    let mut p = P { v: 1, w: 2 };
    p.bump();
    let xs: [u32; 3] = [4, 5, 6];
    return (first(xs) + pick([1, 2, 3, 4], 2) + field_sum(P { v: 1, w: 2 }) + set_field() + p.v) as i32;
}
)",
        15,
    );
    b.add(
        "bit operations over small domains, proved by enumeration",
        M"(fn low_nibble(x: u8) u8
    ensures |r| r < 16
{
    return x & 15;
}
fn parity(x: u8) bool
    ensures |r| r == ((x & 1) == 1)
{
    return x % 2 == 1;
}
fn rot(x: u8) u8
    ensures |r| r >> 1 == (x & 127)
{
    return x << 1 | x >> 7;
}
fn main() i32 {
    return (low_nibble(0x3c) as u32 + parity(3) as u32 + rot(1) as u32) as i32;
}
)",
        15,
    );
    b.add(
        "loop measures and a mutual recursion",
        M"(fn even(n: u32) bool
    decreases n
{
    if n == 0 {
        return true;
    }
    return odd(n - 1);
}
fn odd(n: u32) bool
    decreases n
{
    if n == 0 {
        return false;
    }
    return even(n - 1);
}
fn down(n: u32) u32
    decreases n
{
    let mut k = n;
    while k > 0
        decreases k
    {
        k -= 1;
    }
    for i in 0..n {
        k += 0;
    }
    return k;
}
fn main() i32 {
    return even(4) as i32 * 10 + down(5) as i32;
}
)",
        10,
    );
    b.add(
        "interface contracts through generic and dyn calls, and conformances that refine them",
        M"(interface Counter {
    fn get(self: &Self, k: u32) u32
        requires k < 10
        ensures |r| r <= k;
}
struct A {
    v: u32,
}
extend A as Counter {
    fn get(self: &Self, k: u32) u32 {
        return k;
    }
}
struct B {
    v: u32,
}
extend B as Counter {
    fn get(self: &Self, k: u32) u32
        requires k < 20
        ensures |r| r == 0
    {
        return 0;
    }
}
fn via_generic<T: Counter>(x: &T) u32
    ensures |r| r <= 3
{
    return x.get(3);
}
fn via_dyn(x: &dyn Counter) u32
    ensures |r| r <= 5
{
    return x.get(5);
}
fn main() i32 {
    let a = A { v: 0 };
    let b = B { v: 0 };
    return (via_generic(&a) + via_dyn(&a) + via_generic(&b) + via_dyn(&b)) as i32;
}
)",
        8,
    );
}

// `@prove_exhaustive`: each function's runs over all its inputs hold, so the build proves it and runs.
fn exhaustive_proofs(b: &mut h::ExitBatch) {
    // A comparison reads each operand at its own type, in a constant as at run time: `0u32 < -1i64` is false.
    b.add(
        "a constant that compares an u32 with an i64",
        "const fn lt(x: u32, y: i64) bool {\n    return x < y;\n}\nconst C: bool = lt(0, 0 - 1);\nfn main() i32 {\n    return C as i32;\n}\n",
        0,
    );
    b.add(
        "a table and its inverse, proved as a lemma with an empty body",
        M"(const S: [u8; 4] = [2, 0, 3, 1];
const INV: [u8; 4] = [1, 3, 0, 2];
@prove_exhaustive
fn inverse(x: u8)
    requires x < 4
    ensures INV[S[x as usize] as usize] == x
{}
fn main() i32 {
    return S[INV[2] as usize];
}
)",
        2,
    );
    b.add(
        "an enum's variants, a bool, and a method that takes its enum by reference",
        M"(enum Color {
    Red,
    Green = 5,
    Blue,
}
extend Color {
    @prove_exhaustive
    fn code(self: &Self) u8
        ensures |r| r < 3
    {
        return switch *self {
            Color::Red => 0,
            Color::Green => 1,
            Color::Blue => 2,
        };
    }
}
@prove_exhaustive
fn choose(c: Color, b: bool) u8
    ensures |r| r != 7
{
    if b && c == Color::Blue {
        return 6;
    }
    return c.code();
}
fn main() i32 {
    return choose(Color::Blue, false) + Color::Green.code();
}
)",
        3,
    );
    b.add(
        "a usize narrowed by its requires, and inputs its requires excludes",
        M"(const T: [u8; 300] = [3; 300];
@prove_exhaustive
fn look(i: usize) u8
    requires i < 300
    ensures |r| r < 7
{
    return T[i];
}
@prove_exhaustive
fn share(x: u8) u8
    requires x != 0
    ensures |r| r <= 100
{
    return 100 / x;
}
fn main() i32 {
    return look(299) + share(7);
}
)",
        17,
    );
    b.add(
        "a loop invariant, a callee's requires and a function without contracts",
        M"(fn half(x: u8) u8
    requires x % 2 == 0
{
    return x / 2;
}
@prove_exhaustive
fn twice_half(x: u8) u8
    requires x < 100
{
    return half(x * 2);
}
@prove_exhaustive
fn tri(n: u8) u32
    ensures |r| r <= 32385
{
    let mut s: u32 = 0;
    let mut i: u8 = 0;
    while i < n
        invariant s <= 32385
    {
        s += i;
        i += 1;
    }
    return s;
}
@prove_exhaustive
fn mix(a: u8, b: bool) u8 {
    return if b { a / 2 } else { a ^ 0x5A };
}
@prove_exhaustive
fn three() u8
    ensures |r| r == 3
{
    return 3;
}
fn main() i32 {
    return (twice_half(3) as u32 + tri(4) + mix(10, true) as u32 + three() as u32) as i32;
}
)",
        17,
    );
    b.add(
        "a cycle with a measure through a function each of whose runs ended",
        M"(fn even(n: u8) bool
    requires n < 40
    decreases n
{
    if n == 0 {
        return true;
    }
    return odd(n - 1);
}
@prove_exhaustive
fn odd(n: u8) bool
    requires n < 40
{
    if n == 0 {
        return false;
    }
    return even(n - 1);
}
fn main() i32 {
    return even(4) as i32 + odd(3) as i32 * 2;
}
)",
        3,
    );
    b.add(
        "an enum's conformance that refines its interface",
        M"(interface Area {
    fn area(self: &Self, k: u8) u8
        requires k < 10
        ensures |r| r < 100;
}
enum Kind {
    A,
    B,
}
extend Kind as Area {
    @prove_exhaustive
    fn area(self: &Self, k: u8) u8
        requires k < 12
        ensures |r| r < 133
    {
        return k * 11;
    }
}
fn main() i32 {
    return Kind::B.area(2);
}
)",
        22,
    );
    b.add(
        "a looped exhaustive proof with requires, ghost code, direct callee and wrapping ops",
        M"(fn step_mix(v: u32, k: u32) u32 {
    return v.wrapping_mul(3u32).wrapping_add(k ^ 7u32);
}
@prove_exhaustive
fn loop_vm_mix(x: u8) u32
    requires x >= 4 && x < 200
    ensures |r| r == loop_vm_ref(x)
{
    ghost let mut _g: int = x as int + 1;
    ghost _g = _g + 1;
    let mut acc: u32 = x as u32;
    let mut i: u32 = 0;
    while i < 8
        invariant i <= 8
    {
        acc = step_mix(acc, i);
        i += 1;
    }
    return acc;
}
const fn loop_vm_ref(x: u8) u32 {
    let mut acc: u32 = x as u32;
    let mut i: u32 = 0;
    while i < 8 {
        acc = acc.wrapping_mul(3u32).wrapping_add(i ^ 7u32);
        i += 1;
    }
    return acc;
}
fn main() i32 {
    return (loop_vm_mix(10) == loop_vm_ref(10)) as i32;
}
)",
        1,
    );
}

// Proofs the theory solvers make together: congruence over equal operands (a `const fn` call, a
// division, an array read, one at an index narrower than `usize` or under a bit operation), equalities
// the arithmetic implies (`x <= y, y <= x`), a product bounded by its operands' ranges, and an integer
// equality with no solution (`x == 2 * y` against an odd value).
fn theory_proofs(b: &mut h::ExitBatch) {
    b.add(
        "reads at narrow indexes and bit operations over reads",
        M"(fn read32(a: [u32; 4], i: u32, j: u32) u32
    requires i == j, i < 4
    ensures |r| r == a[j]
{
    return a[i];
}
fn read_signed(a: [u32; 4], i: i32, j: i32) u32
    requires i == j, i >= 0, i < 4
    ensures |r| r == a[j]
{
    return a[i];
}
fn low_bits(a: [u32; 4], i: usize, j: usize) bool
    requires i == j, i < 4
    ensures |r| r
{
    return (a[i] & 1) == (a[j] & 1);
}
fn main() i32 {
    let a: [u32; 4] = [1, 2, 3, 4];
    return (read32(a, 2, 2) + read_signed(a, 1, 1)) as i32 + low_bits(a, 3, 3) as i32;
}
)",
        6,
    );
    b.add(
        "congruence and implied equalities",
        M"(const fn half(x: u32) u32 {
    return x / 2 + 1;
}
fn calls(a: u32, b: u32) bool
    requires a == b
    ensures |r| r
{
    return half(a) == half(b);
}
fn thirds(x: u64, y: u64) u64
    requires x == y
    ensures |r| r == y / 3
{
    return x / 3;
}
fn read(a: [u32; 4], i: usize, j: usize) u32
    requires i == j, i < 4
    ensures |r| r == a[j]
{
    return a[i];
}
fn sevens(x: u64, y: u64) bool
    requires x <= y, y <= x
    ensures |r| r
{
    return x % 7 == y % 7;
}
// The remainders' facts leave rational points with no integer one (`r_x - r_y` a multiple of 7 that is
// not 0, between -6 and 6): Gomory cuts end them, where splits of one atom do not.
fn shift7(x: u64, y: u64) bool
    requires x < 1000, y == x + 7
    ensures |r| r
{
    return x % 7 == y % 7;
}
fn shift13(x: i64, y: i64) bool
    requires x > -1000, x < -100, y == x + 26
    ensures |r| r
{
    return x % 13 == y % 13;
}
fn main() i32 {
    let r = read([1, 2, 3, 4], 2, 2);
    return calls(3, 3) as i32 + (thirds(9, 9) == 3) as i32 + r as i32 + sevens(8, 8) as i32 + shift7(3, 10) as i32 + shift13(-500, -474) as i32;
}
)",
        8,
    );
    b.add(
        "products and integer equalities",
        M"(fn area(w: u16, h: u16) u64
    ensures |r| r <= 4294836225
{
    return (w as u64) * (h as u64);
}
fn odd_off(x: u32, y: u32, z: u32) bool
    requires y < 1000, z < 1000, x == 2 * y
    ensures |r| r
{
    return x != 2 * z + 1;
}
fn main() i32 {
    return (area(3, 4) - 12) as i32 + odd_off(4, 2, 7) as i32;
}
)",
        1,
    );
    // `u128` and `i128` (`UInt<128>`, `Int<128>`) are integers to the prover: their comparisons,
    // `+`, `-`, `*`, implicit conversions and literals past 64 bits.
    b.add(
        "wide integers",
        M"(fn sum(a: u128, b: u128) u128
    requires a < 1000, b < 1000
    ensures |r| r < 2000
    ensures |r| r >= a
{
    return a + b;
}
fn above(a: u128) u128
    requires a > 18446744073709551615, a < 100000000000000000000
    ensures |r| r > 18446744073709551616
{
    return a + 1;
}
fn neg(a: i128, b: i128) i128
    requires a < 0, b < 0, a > -100, b > -100
    ensures |r| r > -200
    ensures |r| r < a
{
    return a + b;
}
fn scale(a: u128) bool
    requires a < 1000
    ensures |r| r
{
    return a * 3 - a == a * 2 && a != a + 1;
}
fn main() i32 {
    let x: u128 = 18446744073709551616;
    return (sum(1, 2) - 3) as i32 + (above(x) > x) as i32 + (neg(-1, -2) + 3) as i32 + scale(7) as i32;
}
)",
        2,
    );
    // Division and remainder (by a constant: the quotient's bounds), bit operations and shifts of
    // wide integers.
    b.add(
        "wide division, bit operations and shifts",
        M"(fn half(a: u128) u128
    requires a < 1000
    ensures |r| r < 500
{
    return a / 2;
}
fn low(a: u128) u128
    ensures |r| r < 16
{
    return a % 16;
}
fn mask(a: u128) u128
    ensures |r| r <= 255
{
    return a & 255;
}
fn same(a: u128, b: u128) bool
    requires a == b
    ensures |r| r
{
    return (a ^ 5) == (b ^ 5) && (a << 3) == (b << 3) && (a >> 2) == (b >> 2) && ~a == ~b;
}
fn sdiv(a: i128) i128
    requires a > -1000, a < 1000
    ensures |r| r > -500
    ensures |r| r < 500
{
    return a / 2;
}
fn main() i32 {
    return (half(10) + low(17) + mask(300) - 50) as i32 + same(9, 9) as i32 + sdiv(-7) as i32 + 4;
}
)",
        2,
    );
    // `k == 3` makes `a * k` the linear `3 * a`, on built-in and wide integers.
    b.add(
        "a product by an operand the requires fix",
        M"(fn scale(a: u128, k: u128) bool
    requires a < 1000, k == 3
    ensures |r| r
{
    return a * k - a == a * 2;
}
fn sc64(a: u64, k: u64) u64
    requires a < 1000, k == 3
    ensures |r| r < 3000
{
    return a * k;
}
fn neg(a: i32, k: i32) i32
    requires a > -100, a < 100, k == -2
    ensures |r| r > -200
{
    return k * a;
}
fn main() i32 {
    return scale(7, 3) as i32 + (sc64(5, 3) - 15) as i32 + neg(3, -2) + 6;
}
)",
        1,
    );
    b.add(
        "integers wider than 128 bits",
        M"(type U256 = UInt<256>;
type I512 = Int<512>;
fn add256(a: U256, b: U256) U256
    requires a < 1000, b < 1000
    ensures |r| r < 2000
{
    return a + b;
}
fn big(a: U256) U256
    requires a > 340282366920938463463374607431768211455, a < 340282366920938463463374607431768211457000
    ensures |r| r > 340282366920938463463374607431768211456
{
    return a + 1;
}
fn neg512(a: I512) I512
    requires a < 0, a > -1000
    ensures |r| r < 1
{
    return a * 2 + 1;
}
fn shr256(a: U256) U256
    requires a < 1024
    ensures |r| r < 64
{
    return a >> 4;
}
fn main() i32 {
    let x: U256 = 340282366920938463463374607431768211456;
    return (add256(1, 2) - 3) as i32 + (big(x) > x) as i32 + (neg512(-1) + 1) as i32 + shr256(100) as i32 - 3;
}
)",
        4,
    );
}

// Goals the arithmetic reads only as atoms, refuted by the bits of their terms (a SAT refutation).
fn bit_proofs(b: &mut h::ExitBatch) {
    // An `int` of fixed-width values has the bits of its exact value: a midpoint without overflow, and the
    // quotient and remainder truncated toward zero.
    b.add(
        "exact integers of fixed-width values, proved by their bits",
        M"(lemma mid(a: u64, b: u64)
    ensures ((a & b) + ((a ^ b) >> 1)) as int == (a as int + b as int) / 2
{}
lemma truncated(a: i8, b: i8)
    requires b != 0
    ensures (a as int) / (b as int) * (b as int) + (a as int) % (b as int) == a as int
    ensures (a as int) % (b as int) == 0 || ((a as int) % (b as int) < 0) == (a < 0)
{}
fn main(args: Vector<str>) i32 {
    return args.len() as i32 - 1;
}
)",
        0,
    );
    b.add(
        "bit operations and shifts, proved by their bits",
        M"(fn xor_back(x: u32, y: u32) u32
    ensures |r| r == x
{
    return x ^ y ^ y;
}
fn mask_le(x: u32) u32
    ensures |r| r <= x
{
    return x & 0xF0F0;
}
fn low_clear(x: u32) u32
    requires x > 0
    ensures |r| r < x
{
    return x & (x - 1);
}
fn even(x: u32) bool
    ensures |r| r == (x % 2 == 0)
{
    return (x & 1) == 0;
}
fn split_join(x: u64) u64
    ensures |r| r == x
{
    let h = x >> 32;
    let l = x & 0xFFFFFFFF;
    return h << 32 | l;
}
fn main() i32 {
    return (xor_back(5, 9) + mask_le(0x34) + low_clear(12) + even(4) as u32) as i32 + (split_join(7) - 7) as i32;
}
)",
        62,
    );
    b.add(
        "wrapping and rotating operations",
        M"(fn wrap_back(x: u32, y: u32) u32
    ensures |r| r == x
{
    return x.wrapping_add(y).wrapping_sub(y);
}
fn rot_back(x: u32, n: u32) u32
    ensures |r| r == x
{
    return x.rotate_left(n).rotate_right(n);
}
fn quarter(a: u32, b: u32, d: u32) u32
    ensures |r| (r.rotate_right(16) ^ a.wrapping_add(b)) == d
{
    return (d ^ a.wrapping_add(b)).rotate_left(16);
}
fn odd_times(x: u32) u32
    ensures |r| (r & 1) == (x & 1)
{
    return x.wrapping_mul(3);
}
fn signed_rot(x: i32) i32
    ensures |r| r.rotate_right(3) == x
{
    return x.rotate_left(3);
}
fn negated(x: i64) i64
    ensures |r| r.wrapping_add(x) == 0
{
    return x.wrapping_neg();
}
lemma regrouped(a: u64, b: u64, c: u64, d: u64)
    ensures a.wrapping_add(b).wrapping_add(c).wrapping_add(d) == d.wrapping_add(c.wrapping_add(b).wrapping_add(a))
    ensures a.wrapping_add(3).wrapping_add(b).wrapping_add(4) == b.wrapping_add(a.wrapping_add(7))
{}
fn main() i32 {
    let q = quarter(1, 2, 3);
    return (wrap_back(7, 4294967295) + rot_back(2, 33) + odd_times(5) % 2 + (q >> 16 ^ 3)) as i32 + signed_rot(-2) + negated(5) as i32 + 5;
}
)",
        4,
    );
}

fn prover_rules(b: &mut h::ExitBatch) {
    // A bool argument against its literal under its condition; a division by a negated divisor; a wide
    // sign-changing cast, also of a call; a lemma's call that writes through `&mut`; shifts by a computed
    // count, of wide integers and of their bit operations; a wide integer's exact `int` value; a literal
    // past 2^63 as `int`; a counted loop's function, whose `ensures` ghost code assumes; a disjunction of a
    // disequality, the equality a fact; a division by 2.0 as the product by 0.5; a generic call's own type
    // argument under a conversion of its result.
    b.add(
        "the prover's rules of literals, negated divisors, wide casts and shifts, writes and loops",
        M"(const fn pick(c: bool, a: u64, b: u64) u64 {
    if c {
        return a;
    }
    return b;
}
const fn opaque(v: u64, x: bool) u64 {
    let mut s: u64 = 0;
    for i in 0..3u64 {
        s += pick(x, v, i);
    }
    return s;
}
lemma at_true(v: u64)
    requires v < 100
    ensures opaque(v, true) == 3 * v
{}
lemma at_false(v: u64)
    requires v < 100
    ensures opaque(v, false) == 3
{}
lemma both(v: u64, x: bool)
    requires v < 100
    ensures opaque(v, x) == if x {
        3 * v
    } else {
        3
    }
{
    if x {
        at_true(v);
    } else {
        at_false(v);
    }
}
lemma neg_divisor(n: int, d: int)
    requires d > 0
    ensures n / -d == -(n / d) && n % -d == n % d
{}
lemma round_trip(x: u128, y: i128)
    ensures (x as i128) as u128 == x && (y as u128) as i128 == y
{}
const fn wide(l: u64, h: u64) u128 {
    return (h as u128) << 64usize | l;
}
lemma wide_cast(l: u64, h: u64)
    ensures wide(l, h) as i128 == ((h as u128) << 64usize | l) as i128
{}
const fn set(v: u64, out: &mut u64) u8 {
    *out = v + 1;
    return 3;
}
lemma written(v: u64)
    requires v < 100
{
    let mut r: u64 = 0;
    let s = set(v, &mut r);
    assert s == 3 && r == v + 1 by {};
}
lemma chain(lo: u64, m: u64)
    requires m >= 1 && m < 64
    ensures lo >> 1 >> 63 - m == lo >> 64 - m
{}
lemma wide_chain(a: u128, i: usize)
    requires i < 127
    ensures a >> i >> 1usize == a >> i + 1
{}
lemma spread(q: u128, p: u128, i: usize)
    requires i < 128
    ensures (q | p) >> i == (q >> i | p >> i)
{}
lemma exact_int(x: u128)
    requires x == 1267650600228229401496703205376
    ensures x as int == 1267650600228229401496703205376
{}
spec fn id(x: int) int {
    return x;
}
lemma magnitude()
    ensures id(9223372036854775808) == 9223372036854775808
{}
const fn count(n: u32) u32
    ensures |r| r == 7
{
    let mut s: u32 = 0;
    for i in 0..n {
        let _ = i;
        s = s | 0;
    }
    return 7;
}
lemma counted(n: u32)
    ensures count(n) == 7
{}
spec fn cube(t: u8, x: u64) u64 {
    return x.wrapping_mul(x).wrapping_mul(x).wrapping_mul(t as u64 + 3);
}
lemma implied(ty: u8, x: u64)
    ensures ty != 4 || cube(ty, x) == cube(4, x)
{}
lemma halves(v: f64)
    ensures v != v || (v / 2.0).to_bits() == (v * 0.5).to_bits()
{}
const fn size_of<T>(x: T) u128 {
    let _ = x;
    return sizeof(T) as u64;
}
fn main() i32 {
    let a = size_of::<u16>(3u16) as i128;
    let b = size_of(7u32) as i128;
    return (a * 10 + b) as i32;
}
)",
        24,
    );
    // A claim over a value that selects a width, `wrap`'s `t`: it holds at each of the values the facts leave
    // it (`fits`: 1 to 4), proved case by case with the constant in place of `t`.
    b.add(
        "a lemma over a width proved at each width",
        M"(const fn width(t: u8) u32 {
    if t == 1 {
        return 8;
    }
    if t == 2 {
        return 16;
    }
    if t == 3 {
        return 32;
    }
    return 64;
}
const fn wrap(t: u8, x: u64) u64 {
    let w = width(t);
    if w >= 64 {
        return x;
    }
    return x & ((1u64 << w as u64) - 1);
}
spec fn fits(t: u8, x: u64) bool {
    return t >= 1 && t <= 4 && wrap(t, x) == x;
}
lemma wrap_add(t: u8, x: u64, y: u64)
    requires fits(t, x) && fits(t, y)
    ensures wrap(t, wrap(t, x.wrapping_add(y)).wrapping_sub(y)) == x
{}
fn main() i32 {
    return wrap(1, 300) as i32;
}
)",
        44,
    );
    // A `requires` that bounds a parameter by the least or greatest value next to its type's end: the entry
    // range's bound is one past the constant.
    b.add(
        "a parameter required above -1",
        M"(fn above_m1(x: i32) i32
    requires x > -1
{
    return x;
}
fn below_0(x: i32) i32
    requires x < 0
{
    return x + 8;
}
fn main() i32 {
    return above_m1(4) + below_0(-4);
}
)",
        8,
    );
    // A shift of an `u8` by an `u32` count keeps 8 bits: `255 << 3` is 248, and `248 >> 3` is 31.
    b.add(
        "a shift of an u8 by a wider count",
        M"(lemma narrow_shift(x: u8, n: u32)
    requires x == 255 && n == 3
    ensures (x << n) >> n == 31
{}
fn main() i32 {
    return 31;
}
)",
        31,
    );
    // A narrowing cast of a shift count wraps it: `257 as u8` is 1, so `4 >> 1 >> 1` is 1.
    b.add(
        "a shift by a narrowed count",
        M"(lemma narrowed(x: u64, n: u32)
    requires n == 257 && x == 4
    ensures (x >> (n as u8)) >> 1u8 == 1
{}
fn main() i32 {
    return 9;
}
)",
        9,
    );
    // Two calls of a `const fn` that reads through a raw pointer, with no write between: one value.
    b.add(
        "two reads through a raw pointer by a const fn",
        M"(struct W {
    p: *mut u32,
}
const fn rd(w: &W) u32 {
    return unsafe *w.p;
}
fn same(w: W) bool
    ensures |r| r
{
    let a = rd(&w);
    return a == rd(&w);
}
fn main() i32 {
    let mut v: u32 = 1;
    return same(W { p: &mut v as *mut u32 }) as i32 + 4;
}
)",
        5,
    );
    // The values and blocks a free keeps: a call's value from the epoch a callee's `ensures` names it on an
    // equal pointer, where the frame's condition needs a size's definition; the other blocks of a sequence
    // held; a value where the goal's antecedent makes its block another.
    b.add(
        "the values and blocks a free keeps",
        M"(import std::spec::seq as *;
struct S {
    x: u32,
}
struct H {
    ghost ps: Seq<*mut S>,
}
spec fn sz(h: int) usize {
    return if h == 0 {
        4usize
    } else {
        8usize
    };
}
spec fn val(p: *mut S) u32 {
    return unsafe (*p).x;
}
fn set(p: *mut S, v: u32)
    requires Global::owns(p, 8, 4)
    ensures val(p) == v && Global::owns(p, 8, 4)
{
    unsafe (*p).x = v;
}
fn kept(g: &mut Global, h: &H, p: *mut S, r: *mut S)
    requires h.ps.len() == 1 && h.ps[0] == p && p != r
    requires Global::owns(p, sz(1), 4) && Global::owns(r, 8, 4)
    ensures val(h.ps[0]) == 3
{
    set(p, 3);
    unsafe g.dealloc(r, 8, 4);
}
fn others(g: &mut Global, h: &H, k: usize, r: *mut S)
    requires (k as int) < h.ps.len() && h.ps[k as int] == r
    requires forall i in 0..h.ps.len() { Global::owns(h.ps[i], 8, 4) }
    requires forall i in 0..h.ps.len() { forall j in 0..h.ps.len() { i == j || h.ps[i] != h.ps[j] } }
    ensures forall i in 0..h.ps.len() { i == k as int || Global::owns(h.ps[i], 8, 4) }
{
    unsafe g.dealloc(r, 8, 4);
}
fn cond(g: &mut Global, p: *mut S, r: *mut S, x: u32)
    requires x > 0 ==> p != r && Global::owns(p, 8, 4)
    requires x == 0 ==> p == r
    requires Global::owns(r, 8, 4)
    ensures x > 0 ==> val(p) == 3
{
    if x > 0 {
        set(p, 3);
    }
    unsafe g.dealloc(r, 8, 4);
}
fn main() i32 {
    return 6;
}
)",
        6,
    );
    // A signed range check as one unsigned comparison of wrapping differences: the quotients of the casts
    // are 0 or 1 (`wrap_facts`), so the linear facts prove it without a search over the bits.
    b.add(
        "a signed range check by its wrapping differences",
        M"(lemma range_signed(x: u64, lo: u64, hi: u64)
    ensures !(lo as i64 <= hi as i64) || (lo as i64 <= x as i64 && x as i64 <= hi as i64) == (x.wrapping_sub(lo) <= hi.wrapping_sub(lo))
{}
fn main() i32 {
    return 7;
}
)",
        7,
    );
    // A value a clause equates with a variant literal has that variant: a pattern of another variant does
    // not match it, and one of that variant reads the literal's payload.
    b.add(
        "the variant of a value equal to a variant literal",
        M"(enum E {
    A,
    B(u64),
}
fn payload(e: E, x: u64) u64
    requires e == E::B(x)
    ensures |r| r == x
{
    if let E::B(y) = e {
        return y;
    }
    assert false by {};
    return 0;
}
fn other(e: E, x: u64)
    requires e == E::B(x)
{
    if let E::A = e {
        assert false by {};
    }
}
fn either(e: E, x: u64)
    requires e == E::A || e == E::B(x)
{
    if let E::B(y) = e {
        assert y == x by {};
    }
}
fn main() i32 {
    other(E::B(3), 3);
    either(E::A, 1);
    return payload(E::B(8), 8) as i32;
}
)",
        8,
    );
}

@test
fn exit_cases_00() {
    let mut b = h::ExitBatch::new();
    proved_contracts(&mut b);
    exhaustive_proofs(&mut b);
    b.run();
}

@test
fn exit_cases_02() {
    let mut b = h::ExitBatch::new();
    invariant_proofs(&mut b);
    allocator_proofs(&mut b);
    heap_proofs(&mut b);
    prover_btree_proofs(&mut b);
    b.run();
}

// The facts the allocator contracts and their containers need: a `&self` call of a generic struct keeps
// its members, a bit count's facts at the last attempt, union members as one set of bytes, a slice
// literal's length, a clause's `const fn` over constants, an invariant of two disjunctive clauses kept
// by a member update, a byte size from a helper's `ensures`, a loop that calls a clause's `const fn`.
fn allocator_proofs(b: &mut h::ExitBatch) {
    b.add(
        "a shared call of a generic struct and a power of two from the leading zeros",
        M"(import std::spec::seq as *;

struct S<T>
    invariant block(self.p).len() == self.a as int && self.n <= self.a
{
    a: usize,
    n: usize,
    @owned
    p: *mut T,
}

extend<T> S<T> {
    fn get(self: &S<T>, k: usize) usize
        requires self.a > 0 && k <= self.a
        ensures |r| r < self.a
    {
        return k % self.a;
    }

    fn two(self: &mut S<T>, i: usize, j: usize) usize {
        if i >= self.n || j >= self.n {
            panic("out");
        }
        let x = self.get(i);
        let y = self.get(j);
        return x + y;
    }
}

const fn next_pow2(n: usize, limit: usize) usize
    requires limit >= 1 && (limit & (limit - 1)) == 0 && n <= limit
    ensures |r| r >= n && r >= 1 && (r & (r - 1)) == 0 && r <= limit
{
    if n <= 1 {
        return 1;
    }
    return 1 as usize << sizeof(usize) * 8 - (n - 1).leading_zeros();
}

fn main() i32 {
    let mut s = S::<u32> { a: 0, n: 0, p: null };
    let _ = s;
    return next_pow2(5, 8) as i32 - 8;
}
)",
        0,
    );
    b.add(
        "union members that share bytes and a slice literal's length",
        M"(struct L {
    ptr: *mut u8,
    len: usize,
    cap: usize,
}

struct M {
    data: [u8; sizeof(L) - 1],
    len: u8,
}

union R {
    large: L,
    small: M,
}

const BIG: usize = 1 << sizeof(usize) * 8 - 1;

fn large_after_cap(c: usize) bool
    requires c < BIG
    ensures |r| r
{
    let mut u = R { small: M { len: 0 } };
    unsafe u.large.ptr = null;
    unsafe u.large.len = 0;
    unsafe u.large.cap = c | BIG;
    return (unsafe u.small.len & 0x80) != 0;
}

fn small_cap(n: u8) usize
    requires n < 24
    ensures |r| r < BIG
{
    let u = R { small: M { len: n } };
    return unsafe u.large.cap;
}

union U {
    a: u32,
    b: u32,
}

fn same_bytes(x: u32) u32
    ensures |r| r == x
{
    let mut u = U { b: 7 };
    unsafe u.a = x;
    return unsafe u.b;
}

fn take(s: []u32) usize
    requires s.len <= 4
    ensures |r| r == s.len
{
    return s.len;
}

fn literal_len(p: *const u32, n: usize) usize
    requires n <= 4
    ensures |r| r == n
{
    return take(unsafe Slice::<u32> { ptr: p, len: n });
}

fn main() i32 {
    let a: [u32; 2] = [1, 2];
    // The small form's length is the top byte of the large form's capacity, at every pointer width.
    let top = small_cap(2) >> sizeof(usize) * 8 - 8;
    return large_after_cap(3) as i32 + top as i32 + same_bytes(1) as i32 - 4 + literal_len(&a[0], 2) as i32 - 2;
}
)",
        0,
    );
    b.add(
        "a ring buffer over an allocator: byte sizes, a moved head, a copy loop",
        M"(import std::spec::seq as *;

extern "C" {
    fn memmove(dst: *mut void, src: *const void, n: usize) *mut void;
}

struct S<T, A: Allocator = Global>
    invariant self.len <= self.cap && block(self.p).len() >= self.cap as int && self.head < self.cap.max(1)
    invariant self.cap <= S::<T, A>::max_cap() && (sizeof(T) != 0 || self.cap == 1)
    invariant sizeof(T) == 0 || self.cap == 0 || A::owns(self.p, S::<T, A>::bytes(self.cap), alignof(T))
{
    @owned
    p: *mut T,
    head: usize,
    len: usize,
    cap: usize,
    alloc: A,
}

extend<T, A: Allocator> S<T, A> {
    const fn max_cap() usize
        ensures |r| r >= 1 && (r & (r - 1)) == 0
        ensures |r| sizeof(T) == 0 && r == 1 || sizeof(T) != 0 && r as int <= isize::MAX as int / sizeof(T) as int
    {
        if sizeof(T) == 0 {
            return 1;
        }
        let m = isize::MAX as usize / sizeof(T);
        return 1 as usize << sizeof(usize) * 8 - 1 - m.leading_zeros();
    }

    const fn bytes(n: usize) usize
        requires n <= S::<T, A>::max_cap()
        ensures |r| r as int == n as int * sizeof(T) as int && r as int <= isize::MAX as int
    {
        return n * sizeof(T);
    }
}

extend<T, A: Allocator> S<T, A> {
    fn with_cap(mut alloc: A, cap: usize) S<T, A>
        panics if sizeof(T) != 0 && cap > S::<T, A>::max_cap()
        ensures |r| r.len == 0 && (sizeof(T) == 0 || r.cap >= cap)
    {
        if sizeof(T) == 0 {
            return S::<T, A> { p: dangling::<T>(), head: 0, len: 0, cap: 1, alloc: alloc };
        }
        if cap == 0 {
            return S::<T, A> { p: dangling::<T>(), head: 0, len: 0, cap: 0, alloc: alloc };
        }
        if cap > S::<T, A>::max_cap() {
            panic("capacity");
        }
        let p = (unsafe alloc.alloc(S::<T, A>::bytes(cap), alignof(T))) as *mut T;
        return S::<T, A> { p: p, head: 0, len: 0, cap: cap, alloc: alloc };
    }

    fn push_front(self: &mut S<T, A>, v: T)
        requires self.len < self.cap
        ensures self.cap == old(self.cap)
    {
        self.head = if self.head == 0 {
            self.cap - 1
        } else {
            self.head - 1
        };
        unsafe self.p[self.head] = v;
        self.len += 1;
    }

    fn shift(self: &mut S<T, A>, src: usize, dst: usize, n: usize)
        requires src < self.cap && dst < self.cap && n <= self.cap
    {
        let cap = self.cap;
        let mut left = n;
        let mut s = src;
        let mut t = dst;
        while left > 0
            invariant s < cap && t < cap && cap <= S::<T, A>::max_cap()
        {
            let c = left.min(cap - s.max(t));
            unsafe memmove(self.p + t, self.p + s, S::<T, A>::bytes(c));
            s = (s + c) % cap;
            t = (t + c) % cap;
            left -= c;
        }
    }
}

extend<T, A: Allocator> S<T, A> as Free {
    fn free(self: &mut S<T, A>) {
        if sizeof(T) != 0 && self.cap != 0 {
            unsafe self.alloc.dealloc(self.p, S::<T, A>::bytes(self.cap), alignof(T));
        }
    }
}

struct Q
    invariant self.cap <= Q::mc()
{
    cap: usize,
}

extend Q {
    const fn mc() usize {
        return isize::MAX as usize / sizeof(u64);
    }
}

fn main() i32 {
    let mut s = S::<u32, Global>::with_cap(Global {}, 4);
    s.push_front(7);
    s.shift(0, 1, 1);
    let q = Q { cap: 4 };
    return s.len as i32 + q.cap as i32 - 5;
}
)",
        0,
    );
}

// Heap ownership the proofs give: counted units (`rc_share`), a handoff (`pre_of`), a chain of records
// each holding the next, two arrays of one record from two allocations, writes through a pointer that
// later reads see, a static's invariant holding its block, a block kept across a call that borrows
// another field, an overwrite whose old value's destructor may panic (the place then holds the new value),
// and quantified claims of distinct holders where a panic may unwind. Each run's leak check frees every
// block once.
fn heap_proofs(b: &mut h::ExitBatch) {
    b.add(
        "an overwrite whose old value's destructor may panic",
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
fn reset(x: &mut B) {
    *x = make();
}
fn main() i32 {
    let mut b = make();
    reset(&mut b);
    return 0;
}
)",
        0,
    );
    b.add(
        "the quantified claims of a call's result and of values a loop carries, where a drop may panic",
        M"(import std::spec::seq as *;
struct QN {
    v: u64,
    ghost gi: int,
}
struct QS
    invariant forall i in 0..self.ns.len() { Global::owns(self.ns[i] as *mut void, 16, 8) && unsafe (*self.ns[i]).gi == i }
{
    n: u64,
    ghost ns: Seq<*mut QN>,
}
fn tick(n: u32) u32 {
    return n + 1;
}
extend QS as Free {
    fn free(self: &mut QS) {
        let _ = tick(9);
    }
}
fn step(h: QS) QS {
    let _ = tick(7);
    return h;
}
fn make() QS {
    let _ = tick(3);
    let mut h = QS { n: 0 };
    ghost h.ns = Seq::<*mut QN>::empty();
    return h;
}
fn after_loop(t: &mut QS, a: QS, b: QS) {
    let mut x = a;
    let mut y = b;
    let mut i: u32 = 0;
    while i < 3 {
        x = step(x);
        y = step(y);
        i += 1;
    }
    *t = make();
}
fn beside(t: &mut QS, a: QS) {
    let x = a;
    *t = make();
}
fn main() i32 {
    return 0;
}
)",
        0,
    );
    b.add(
        "the reference a const fn returns on its one returning path",
        M"(const fn key_of<K, V>(o: &Option<(K, V)>) &K
    requires o.is_some()
    panics if false
{
    if let Some(t) = o {
        return &t._0;
    }
    panic("absent");
}
fn f<K: Ord, V>(pa: Option<(K, V)>, pb: Option<(K, V)>)
    requires pa.is_some() && pb.is_some()
{
    let c = key_of::<K, V>(&pa).cmp(key_of::<K, V>(&pb));
    if c == 0 {
        if let Some(a) = &pa {
            if let Some(b) = &pb {
                assert K::equiv(&a.0, &b.0) by {};
            }
        }
    }
}
fn main() i32 {
    return 0;
}
)",
        0,
    );
    b.add(
        "a local's value across a later call once the borrows of it ended",
        M"(struct D<K, V>
    invariant self.p != null && Global::owns(self.p as *mut void, 8, 8)
{
    n: usize,
    p: *mut u64,
}
extend<K, V> D<K, V> {
    @trusted
    fn next(self: &mut D<K, V>) Option<(K, V)>
        ensures |r| old(self.n) == 0 || r.is_some()
        panics if false
    {
        unsafe *self.p = 1;
        return None;
    }
}
const fn key_of<K, V>(o: &Option<(K, V)>) &K
    requires o.is_some()
    panics if false
{
    if let Some(t) = o {
        return &t._0;
    }
    panic("absent");
}
fn look<K, V>(o: &Option<(K, V)>) bool {
    return o.is_some();
}
fn d<K: Ord, V>(da: &mut D<K, V>, db: &mut D<K, V>) {
    let mut pa = da.next();
    let mut pb = db.next();
    let r = look::<K, V>(&pa);
    ghost let n1 = da.n;
    pa = da.next();
    pb = db.next();
    assert n1 == 0 || pa.is_some() by {};
}
fn e<K: Ord, V>(da: &mut D<K, V>, db: &mut D<K, V>) {
    let mut pa = da.next();
    let mut pb = db.next();
    if pa.is_some() && pb.is_some() {
        let c = key_of::<K, V>(&pa).cmp(key_of::<K, V>(&pb));
    }
    ghost let n1 = da.n;
    pa = da.next();
    pb = db.next();
    assert n1 == 0 || pa.is_some() by {};
}
fn main() i32 {
    return 0;
}
)",
        0,
    );
    b.add(
        "a member of a variant literal's payload, read through a pattern",
        M"(import std::spec::seq as *;
struct W<K, V> {
    ghost gk: Seq<(K, V)>,
    ghost i: int,
}
fn g<K: Ord, V>(x: &K, pa: Option<(K, V)>, w: &W<K, V>)
    requires 0 <= w.i && w.i < w.gk.len() && pa == Some(w.gk[w.i]) && K::less(x, &w.gk[w.i].0)
{
    if let Some(t) = pa {
        assert t == w.gk[w.i] by {};
    }
}
fn g2<K: Ord, V>(x: &K, pa: Option<(K, V)>, w: &W<K, V>)
    requires 0 <= w.i && w.i < w.gk.len() && pa == Some(w.gk[w.i]) && K::less(x, &w.gk[w.i].0)
{
    if let Some(t) = pa {
        assert K::less(x, &t.0) by {};
    }
}
fn main() i32 {
    return 0;
}
)",
        0,
    );
    b.add(
        "a value's invariant across a call given only another value",
        M"(struct T
    invariant self.p != null && Global::owns(self.p as *mut void, 8, 8) && unsafe *self.p == 7
{
    p: *mut u64,
}
fn f<F: fn(&mut T)>(a: &mut T, b: &mut T, h: F) {
    h(b);
}
fn main() i32 {
    return 0;
}
)",
        0,
    );
    b.add(
        "a local value a method returning `Option<T>` updates, across a generic clone in a loop",
        M"(struct Bag<T> {
    n: usize,
    last: Option<T>,
}
extend<T> Bag<T> {
    fn put(self: &mut Bag<T>, x: T) Option<T>
        requires self.n < 1000
        ensures self.n == old(self.n) + 1
    {
        self.n += 1;
        return replace(&mut self.last, Some(x));
    }
}
fn fill<T: Clone>(xs: []T) usize
    requires xs.len() < 1000
    ensures |r| r == xs.len()
{
    let mut b = Bag::<T> { n: 0, last: None };
    for i in 0..xs.len()
        invariant b.n == i
    {
        let c = xs[i].clone();
        let _ = b.put(c);
    }
    return b.n;
}
fn main() i32 {
    return 0;
}
)",
        0,
    );
    b.add(
        "a fact on one block across a closure given a mutable borrow into another",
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
    h(&mut unsafe (*b).x);
    assert xa(a) == v by {};
}
fn main() i32 {
    return 0;
}
)",
        0,
    );
    b.add(
        "a recursive reader given a pointer into a shared parameter's block",
        M"(struct T
    invariant self.p != null && Global::owns(self.p as *mut void, 8, 8) && unsafe *self.p == 7
{
    p: *mut u64,
}
fn sum(p: *const u64, n: u32) u64 {
    if n == 0 {
        return 0;
    }
    return unsafe *p + sum(p, n - 1);
}
fn f(t: &T) u64 {
    return sum(t.p, 3);
}
fn main() i32 {
    return 0;
}
)",
        0,
    );
    b.add(
        "counted units: a new value, a copy, the last release frees",
        M"(struct C
    invariant self.p == null || rc_share(self.p, 0, 1)
{
    p: *mut void,
    pad: u64,
}

@trusted
lemma c_new(p: *mut void)
    requires Global::owns(p, 8, 8)
    ensures rc_share(p, 0, 1);

@trusted
lemma c_clone(p: *mut void)
    requires rc_units(p, 0) >= 1
    ensures rc_share(p, 0, 1);

@trusted
lemma c_drop(p: *mut void, prev: usize)
    requires rc_share(p, 0, 1)
    ensures prev == 1 ==> rc_units(p, 0) == 0 && Global::owns(p, 8, 8);

fn make() C {
    let mut g = Global {};
    let p = unsafe g.alloc(8, 8);
    c_new(p);
    return C { p: p, pad: 0 };
}

fn dup(c: &C) C {
    if c.p == null {
        return C { p: null, pad: 0 };
    }
    c_clone(c.p);
    return C { p: c.p, pad: 0 };
}

fn release(c: C, prev: usize) {
    let p = c.p;
    forget(c);
    if p == null {
        return;
    }
    c_drop(p, prev);
    if prev == 1 {
        let mut g = Global {};
        unsafe g.dealloc(p, 8, 8);
    }
}

fn main() i32 {
    let c = make();
    let d = dup(&c);
    release(d, 2);
    release(c, 1);
    return 3;
}
)",
        3,
    );
    b.add(
        "a counter field: a start, an increase, a lock, the last decrease frees",
        M"(import atomic;

struct Blk {
    @counter("blk_guard")
    @counter_lock
    n: usize,
}

spec fn blk_guard(p: *mut Blk) bool {
    return Global::owns(p, sizeof(Blk), alignof(Blk));
}

struct C
    invariant self.p == null || rc_share(self.p, 0, 1)
{
    p: *mut Blk,
}

fn make() C {
    let mut g = Global {};
    let p = (unsafe g.alloc(sizeof(Blk), alignof(Blk))) as *mut Blk;
    unsafe *p = Blk { n: 1 };
    return C { p: p };
}

fn dup(c: &C) C {
    let p = c.p;
    if p == null {
        return C { p: null };
    }
    let old = unsafe atomic::add_usize(&mut (*p).n, 1, 4);
    if old > 1000 {
        panic("count");
    }
    return C { p: p };
}

fn alone(c: &mut C) bool {
    let p = c.p;
    if p == null || !unsafe atomic::cas_usize(&mut (*p).n, 1, ~(0 as usize), false, 4, 4) {
        return false;
    }
    unsafe atomic::store_usize(&mut (*p).n, 1, 4);
    return true;
}

fn release(c: C) {
    let p = c.p;
    forget(c);
    if p == null {
        return;
    }
    if unsafe atomic::sub_usize(&mut (*p).n, 1, 4) == 1 {
        let mut g = Global {};
        unsafe g.dealloc(p, sizeof(Blk), alignof(Blk));
    }
}

fn main() i32 {
    let mut c = make();
    let d = dup(&c);
    let a = alone(&mut c);
    release(d);
    let b = alone(&mut c);
    release(c);
    return if !a && b {
        5
    } else {
        1
    };
}
)",
        5,
    );
    b.add(
        "a handoff gives the block to the entry",
        M"(struct Job {
    entry: fn(*mut void) void,
    env: *mut void,
}

fn hand(entry: fn(*mut void) void, env: *mut void) Job
    requires pre_of(entry, env)
{
    return Job { entry: entry, env: env };
}

fn job(env: *mut void)
    requires Global::owns(env, 16, 8)
{
    let mut g = Global {};
    unsafe g.dealloc(env, 16, 8);
}

fn main() i32 {
    let mut g = Global {};
    let p = unsafe g.alloc(16, 8);
    let j = hand(job, p);
    let f = j.entry;
    f(j.env);
    return 4;
}
)",
        4,
    );
    // Bit splits, products of split values, wrapping arithmetic and boolean casts: the portable 64 by 64 bit
    // product, an addition with its carry, a subtraction with its borrow, a wrapping product's low half.
    b.add(
        "a wide product from its halves, and carries",
        M"(fn mul_wide(a: u64, b: u64, hi: *mut u64) u64
    requires hi != null
    ensures |r| (unsafe *hi) as int * 18446744073709551616 + r as int == a as int * b as int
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

fn add_carry(a: u64, b: u64, c: *mut u64) u64
    requires c != null
    ensures |r| (unsafe *c) as int * 18446744073709551616 + r as int == a as int + b as int
{
    let s = a.wrapping_add(b);
    unsafe *c = (s < a) as u64;
    return s;
}

fn sub_borrow(a: u64, b: u64, c: *mut u64) u64
    requires c != null
    ensures |r| r as int - (unsafe *c) as int * 18446744073709551616 == a as int - b as int
{
    let s = a.wrapping_sub(b);
    unsafe *c = (a < b) as u64;
    return s;
}

fn low(a: u64, b: u64) u64
    ensures |r| r as int == a as int * b as int % 18446744073709551616
{
    return a.wrapping_mul(b);
}

fn join(x: u64, y: u64) u64
    requires y < 0x100000000
    ensures |r| r as int == (x >> 32) as int + y as int * 4294967296
{
    return x >> 32 ^ y << 32;
}

fn main() i32 {
    let mut h: u64 = 0;
    let l = mul_wide(0xFFFFFFFFFFFFFFFF, 3, &mut h);
    let mut c: u64 = 0;
    let s = add_carry(0xFFFFFFFFFFFFFFFF, 2, &mut c);
    let mut d: u64 = 0;
    let t = sub_borrow(1, 2, &mut d);
    let ok = h == 2 && l == 0xFFFFFFFFFFFFFFFD && c == 1 && s == 1 && d == 1 && t == 0xFFFFFFFFFFFFFFFF;
    let ok2 = low(0x100000001, 0x100000001) == 0x200000001 && join(0x500000000, 2) == 0x200000005;
    return if ok && ok2 {
        6
    } else {
        1
    };
}
)",
        6,
    );
    // Moller and Granlund's 2-by-1 division by the divisor's reciprocal: the estimate's remainder bounds,
    // the remainder word modulo 2^64, and the two corrections, each step a lemma of few facts.
    b.add(
        "a 128 by 64 bit division by a reciprocal",
        M"(spec fn bb() int {
    return 18446744073709551616;
}

lemma mul_eq(x: int, y: int, z: int)
    requires x == y
    ensures x * z == y * z
{}

lemma mul_le(a: int, b: int, c: int, e: int)
    requires 0 <= a && a <= c && 0 <= b && b <= e
    ensures a * b <= c * e
{}

// The estimate's remainder `rt = u1 * 2^64 + u0 - (qq + 1) * d` times 2^64, by the reciprocal's defect
// `k = 2^128 - (2^64 + v) * d`, where `qq * 2^64 + s0 == (2^64 + v) * u1 + u0`.
lemma identity(u1: int, u0: int, d: int, v: int, qq: int, s0: int)
    requires qq * bb() + s0 == (bb() + v) * u1 + u0
    ensures bb() * (u1 * bb() + u0 - (qq + 1) * d) == u1 * (bb() * bb() - (bb() + v) * d) + u0 * (bb() - d) + s0 * d - bb() * d
{
    mul_eq(qq * bb() + s0, (bb() + v) * u1 + u0, d);
}

// The estimate fits a word.
lemma est_q(u1: int, u0: int, d: int, v: int, qq: int, s0: int)
    requires 0 <= u1 && u1 < d && 0 <= u0 && u0 < bb() && 0 <= s0 && s0 < bb() && 0 <= v
    requires (bb() + v) * d <= bb() * bb() - 1
    requires qq * bb() + s0 == (bb() + v) * u1 + u0
    ensures qq < bb()
{
    mul_le(u1, bb() + v, d - 1, bb() + v);
}

// The estimate's remainder is above `s0 - 2^64` and at least `-d`.
lemma est_lo(u1: int, u0: int, d: int, v: int, qq: int, s0: int)
    requires bb() / 2 <= d && d < bb() && 0 <= u1 && u1 < d && 0 <= u0 && u0 < bb() && 0 <= s0 && s0 < bb()
    requires (bb() + v) * d <= bb() * bb() - 1
    requires qq * bb() + s0 == (bb() + v) * u1 + u0
    ensures u1 * bb() + u0 - (qq + 1) * d > s0 - bb() && u1 * bb() + u0 - (qq + 1) * d >= 0 - d
{
    identity(u1, u0, d, v, qq, s0);
    mul_le(0, 0, u1, bb() * bb() - (bb() + v) * d);
    mul_le(0, 0, u0, bb() - d);
    mul_le(1, 1, bb() - s0, bb() - d);
}

// The estimate's remainder is below `s0` or below `2^64 - d`.
lemma est_hi(u1: int, u0: int, d: int, v: int, qq: int, s0: int)
    requires bb() / 2 <= d && d < bb() && 0 <= u1 && u1 < d && 0 <= u0 && u0 < bb() && 0 <= s0 && s0 < bb()
    requires (bb() + v) * d <= bb() * bb() - 1 && bb() * bb() - 1 < (bb() + v + 1) * d
    requires qq * bb() + s0 == (bb() + v) * u1 + u0
    ensures u1 * bb() + u0 - (qq + 1) * d < s0 || u1 * bb() + u0 - (qq + 1) * d < bb() - d
{
    identity(u1, u0, d, v, qq, s0);
    mul_le(u1, bb() * bb() - (bb() + v) * d, d - 1, d);
    mul_le(u0, bb() - d, bb() - 1, bb() - d);
    if s0 >= bb() - d {
        mul_le(bb() - d, bb() - d, bb() - d, s0);
    } else {
        mul_le(s0, d, bb() - d, d);
    }
}

// An estimate of 2^64 leaves a negative remainder: the dividend is below `d * 2^64`.
lemma top(u1: int, u0: int, d: int, qq: int)
    requires 0 <= u1 && u1 < d && 0 <= u0 && u0 < bb()
    ensures qq + 1 == bb() ==> u1 * bb() + u0 - (qq + 1) * d < 0
{}

// The first correction taken (the remainder word above `s0`): the estimate less one, its remainder plus d.
lemma taken(rt: int, r0: int, rn: int, qn: int, qq: int, s0: int, d: int)
    requires 0 <= r0 && r0 < bb() && 0 <= rn && rn < bb() && 0 <= qn && qn < bb() && 0 <= qq && qq < bb()
    requires bb() / 2 <= d && d < bb() && 0 <= s0 && s0 < bb() && r0 > s0
    requires rt > s0 - bb() && rt >= 0 - d && (rt < s0 || rt < bb() - d)
    requires (r0 - rt) % bb() == 0 && (rn - rt - d) % bb() == 0 && (qn - qq) % bb() == 0
    ensures qn == qq && rn == rt + d && rn < 2 * d
{}

// The first correction not taken: the estimate and its remainder.
lemma kept(rt: int, r0: int, q0: int, qq: int, s0: int, d: int)
    requires 0 <= r0 && r0 < bb() && 0 <= q0 && q0 < bb() && 0 <= qq && qq < bb()
    requires bb() / 2 <= d && d < bb() && 0 <= s0 && s0 < bb() && r0 <= s0
    requires rt > s0 - bb() && (rt < s0 || rt < bb() - d) && (qq + 1 == bb() ==> rt < 0)
    requires (r0 - rt) % bb() == 0 && (q0 - qq - 1) % bb() == 0
    ensures q0 == qq + 1 && r0 == rt && r0 < 2 * d
{}

// A quotient whose remainder is at least the divisor is below the most a word holds, less one.
lemma no_carry(q: int, r: int, d: int, n: int)
    requires q * d + r == n && n < d * bb() && r >= d && 0 <= q && 0 < d
    ensures q + 1 < bb()
{
    if q + 1 >= bb() {
        mul_le(bb(), d, q + 1, d);
    }
}

fn mul_wide(a: u64, b: u64, hi: *mut u64) u64
    requires hi != null
    ensures |r| (unsafe *hi) as int * 18446744073709551616 + r as int == a as int * b as int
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

fn div2by1_pre(u1: u64, u0: u64, d: u64, v: u64, r: *mut u64) u64
    requires r != null && d >= 0x8000000000000000 && u1 < d
    requires (18446744073709551616 + v as int) * d as int <= 340282366920938463463374607431768211455
    requires 340282366920938463463374607431768211455 < (18446744073709551617 + v as int) * d as int
    ensures |q| q as int * d as int + (unsafe *r) as int == u1 as int * 18446744073709551616 + u0 as int
    ensures (unsafe *r) < d
{
    let mut q1: u64 = 0;
    let q0 = mul_wide(v, u1, &mut q1);
    ghost let h = q1 as int;
    let s0 = q0.wrapping_add(u0);
    let c1 = (s0 < q0) as u64;
    q1 = q1.wrapping_add(u1).wrapping_add(c1).wrapping_add(1);
    ghost let qq = h + u1 as int + c1 as int;
    ghost let rt = u1 as int * bb() + u0 as int - (qq + 1) * d as int;
    est_q(u1 as int, u0 as int, d as int, v as int, qq, s0 as int);
    est_lo(u1 as int, u0 as int, d as int, v as int, qq, s0 as int);
    est_hi(u1 as int, u0 as int, d as int, v as int, qq, s0 as int);
    top(u1 as int, u0 as int, d as int, qq);
    let mut rem = u0.wrapping_sub(q1.wrapping_mul(d));
    ghost let r0 = rem as int;
    assert (r0 - rt) % bb() == 0 by {};
    assert (q1 as int - qq - 1) % bb() == 0 by {};
    if rem > s0 {
        q1 = q1.wrapping_sub(1);
        rem = rem.wrapping_add(d);
        assert (rem as int - rt - d as int) % bb() == 0 && (q1 as int - qq) % bb() == 0 by {};
        taken(rt, r0, rem as int, q1 as int, qq, s0 as int, d as int);
    } else {
        kept(rt, r0, q1 as int, qq, s0 as int, d as int);
    }
    if rem >= d {
        no_carry(q1 as int, rem as int, d as int, u1 as int * bb() + u0 as int);
        q1 = q1 + 1;
        rem = rem - d;
    }
    unsafe *r = rem;
    return q1;
}

fn main() i32 {
    let mut r1: u64 = 0;
    let q1 = div2by1_pre(5, 7, 0x8000000000000000, 0xFFFFFFFFFFFFFFFF, &mut r1);
    let mut r2: u64 = 0;
    let q2 = div2by1_pre(3, 5, 0xFFFFFFFFFFFFFFFF, 1, &mut r2);
    return (q1 + r1 + q2 + r2) as i32;
}
)",
        28,
    );
    b.add(
        "wrapping chains modulo 2^64",
        M"(fn w3(h: u64, u: u64, c: u64) u64
    ensures |r| r as int == (h as int + u as int + c as int + 1) % 18446744073709551616
{
    return h.wrapping_add(u).wrapping_add(c).wrapping_add(1);
}

fn rem_word(u0: u64, h: u64, u1: u64, d: u64) u64
    ensures |r| (r as int - (u0 as int - (h as int + u1 as int + 1) * d as int)) % 18446744073709551616 == 0
{
    let q1 = h.wrapping_add(u1).wrapping_add(1);
    return u0.wrapping_sub(q1.wrapping_mul(d));
}

fn main() i32 {
    let a = w3(0xFFFFFFFFFFFFFFFF, 2, 3);
    let b = rem_word(100, 1, 2, 5);
    return (a + b) as i32;
}
)",
        85,
    );
    // A write through a pointer parameter reaches no local of the body, whose address a call took.
    b.add(
        "a local past a write through a parameter",
        M"(fn put(a: u64, hi: *mut u64) u64
    requires hi != null
{
    unsafe *hi = a;
    return a;
}

fn kept(r: *mut u64, c: bool) u64
    requires r != null
    ensures |q| q == 6
{
    let mut q1: u64 = 0;
    let _ = put(1, &mut q1);
    q1 = 5;
    if c {
        q1 = q1 + 1;
    } else {
        q1 = 6;
    }
    unsafe *r = 1;
    return q1;
}

fn main() i32 {
    let mut x: u64 = 0;
    return (kept(&mut x, true) + x) as i32;
}
)",
        7,
    );
    // A `memset` sets its bytes to its value's low byte, in a block a field takes after it and in a
    // field's block, and keeps the others.
    b.add(
        "the bytes a memset sets",
        M"(import std::spec::seq as *;
import string;

struct B {
    @owned
    p: *mut u8,
    cap: usize,
}

fn zero(n: usize) B
    requires n > 3 && n < 1000
    ensures |r| block(r.p).len() == n as nat && block(r.p)[2] == 0 && block(r.p)[n as int - 1] == 0
    ensures |r| Global::owns(r.p, n, 1)
{
    let mut g = Global {};
    let p = (unsafe g.alloc(n, 1)) as *mut u8;
    unsafe string::memset(p, 0, n);
    return B { p: p, cap: n };
}

fn part(b: &mut B, x: i32)
    requires block(b.p).len() >= 8 && Global::owns(b.p, 8, 1)
    ensures Global::owns(b.p, 8, 1)
    ensures block(b.p).len() == old(block(b.p)).len() && block(b.p)[1] == x as u8 && block(b.p)[4] == old(block(b.p))[4]
{
    unsafe string::memset(b.p, x, 4);
}

fn main() i32 {
    let mut b = zero(8);
    part(&mut b, 0x1205);
    let r = unsafe b.p[1] + unsafe b.p[4];
    let mut g = Global {};
    unsafe g.dealloc(b.p, 8, 1);
    return r as i32;
}
)",
        5,
    );
    // `pre_any`: the entry's `requires` hold of every argument, so the callee may call it with storage of
    // its own.
    b.add(
        "an entry for any argument",
        M"(fn hand(entry: fn(*mut void) void) bool
    requires pre_any(entry)
{
    let mut x: u64 = 7;
    entry(((&mut x) as *mut u64) as *mut void);
    return x == 1;
}

fn any_job(env: *mut void)
    requires env == null || env != null
{
    if env != null {
        unsafe *(env as *mut u64) = 1;
    }
}

fn plain_job(env: *mut void) {
    let _ = env;
}

fn main() i32 {
    let a = hand(any_job);
    let b = hand(plain_job);
    return if a && !b {
        3
    } else {
        1
    };
}
)",
        3,
    );
    // A struct whose invariant a write through its pointer breaks: restored before a write through
    // another pointer, which may reach it.
    b.add(
        "an invariant restored before a write through another pointer",
        M"(struct S
    invariant self.lo <= self.hi
{
    lo: u32,
    hi: u32,
}

fn widen(p: *mut S, q: *mut u32)
    requires p != null
{
    unsafe (*p).hi = 20;
    unsafe (*p).lo = 10;
    unsafe *q = 1;
}

fn main() i32 {
    let mut s = S { lo: 0, hi: 1 };
    let mut x: u32 = 0;
    widen((&mut s) as *mut S, (&mut x) as *mut u32);
    return (s.hi - s.lo + x) as i32;
}
)",
        11,
    );
    b.add(
        "a chain of records: each holds the next",
        M"(struct Node
    invariant self.next == null || Global::owns(self.next, sizeof(Node), alignof(Node))
{
    next: *mut Node,
    val: u64,
}

fn push(first: *mut Node, v: u64) {
    let mut g = Global {};
    let m = (unsafe g.alloc(sizeof(Node), alignof(Node))) as *mut Node;
    let old = unsafe (*first).next;
    unsafe (*first).next = m;
    unsafe m[0] = Node { next: old, val: v };
}

fn release(first: *mut Node) {
    let mut m = unsafe (*first).next;
    unsafe (*first).next = null;
    let mut g = Global {};
    while m != null
        invariant m == null || Global::owns(m, sizeof(Node), alignof(Node))
    {
        let nx = unsafe (*m).next;
        unsafe (*m).next = null;
        unsafe g.dealloc(m, sizeof(Node), alignof(Node));
        m = nx;
    }
}

fn main() i32 {
    let mut first = Node { next: null, val: 0 };
    let p = (&mut first) as *mut Node;
    push(p, 1);
    push(p, 2);
    let n = unsafe (*(*p).next).val;
    release(p);
    return n as i32;
}
)",
        2,
    );
    b.add(
        "two arrays of one record, freed after their fields are cleared",
        M"(struct R
    invariant self.n as int <= isize::MAX as int / 384
    invariant self.a == null || Global::owns(self.a, array_bytes::<u64>(self.n), 128)
    invariant self.b == null || Global::owns(self.b, array_bytes::<u32>(self.n), 128)
{
    a: *mut u64,
    n: usize,
    b: *mut u32,
}

fn release(s: *mut R) {
    let mut g = Global {};
    let n = unsafe (*s).n;
    let pa = unsafe (*s).a;
    let pb = unsafe (*s).b;
    unsafe (*s).a = null;
    unsafe (*s).b = null;
    if pa != null {
        unsafe g.dealloc(pa, array_bytes::<u64>(n), 128);
    }
    if pb != null {
        unsafe g.dealloc(pb, array_bytes::<u32>(n), 128);
    }
}

fn main() i32 {
    let mut g = Global {};
    let a = (unsafe g.alloc(array_bytes::<u64>(4), 128)) as *mut u64;
    let b = (unsafe g.alloc(array_bytes::<u32>(4), 128)) as *mut u32;
    let mut r = R { a: a, n: 4, b: b };
    release((&mut r) as *mut R);
    return 5;
}
)",
        5,
    );
    b.add(
        "writes through a pointer reach later reads",
        M"(struct P<F> {
    body: F,
    cell: *mut void,
}

struct C {
    a: u64,
    m: Array<u64, 2>,
}

fn need(c: *mut C)
    requires Global::owns(c, sizeof(C), alignof(C))
{
    let mut g = Global {};
    unsafe g.dealloc(c, sizeof(C), alignof(C));
}

fn put<F>(f: F, c: *mut void) bool
    requires c != null
{
    let mut g = Global {};
    let env = (unsafe g.alloc(sizeof(P<F>), alignof(P<F>))) as *mut P<F>;
    unsafe env[0] = P::<F> { body: f, cell: c };
    let mut h: *mut void = null;
    assert(unsafe (*env).cell != null);
    h = c;
    let ok = unsafe (*env).cell == h;
    unsafe g.dealloc(env, sizeof(P<F>), alignof(P<F>));
    return ok;
}

fn main() i32 {
    let mut g = Global {};
    let co = (unsafe g.alloc(sizeof(C), alignof(C))) as *mut C;
    unsafe co[0] = C { a: 1, m: Array::<u64, 2>::new() };
    let x = &mut unsafe (*co).m[0];
    *x = 7;
    let v = unsafe (*co).m[0];
    need(co);
    let mut y: u64 = 3;
    let ok = put::<u64>(1, ((&mut y) as *mut u64) as *mut void);
    if !ok {
        return 1;
    }
    return v as i32 - 1;
}
)",
        6,
    );
    b.add(
        "a static's invariant holds the block it points to",
        M"(static mut H: *mut u64 = null
    invariant H == null || Global::owns(H, 8, 8);

fn set(v: u64) {
    if unsafe H == null {
        let mut g = Global {};
        let p = (unsafe g.alloc(8, 8)) as *mut u64;
        unsafe p[0] = v;
        unsafe H = p;
    }
}

fn clear() {
    let p = unsafe H;
    if p != null {
        unsafe H = null;
        let mut g = Global {};
        unsafe g.dealloc(p, 8, 8);
    }
}

fn main() i32 {
    set(9);
    let v = unsafe *H;
    clear();
    return v as i32 - 2;
}
)",
        7,
    );
    // A struct value that holds a `&mut` of a local lends it to the call it is given to, for that call.
    b.add(
        "a struct's borrow lent to one call",
        M"(struct M
    invariant Global::owns(self.a, 8, 1) && Global::owns(self.b, 8, 1)
{
    a: *mut u8,
    b: *mut u8,
}

extend M {
    fn touch(self: &mut M) {
        unsafe *self.a = 1;
    }
}

struct E<'x> {
    m: &'x mut M,
}

extend<'x> E<'x> {
    fn run(self: E<'x>) {
        self.m.touch();
    }
}

fn main() i32 {
    let mut g = Global {};
    let a = unsafe g.alloc(8, 1) as *mut u8;
    let b = unsafe g.alloc(8, 1) as *mut u8;
    unsafe *a = 0;
    unsafe *b = 0;
    let mut m = M { a: a, b: b };
    E { m: &mut m }.run();
    let (pa, pb) = (m.a, m.b);
    let v = unsafe *pa;
    forget(m);
    unsafe g.dealloc(pa as *mut void, 8, 1);
    unsafe g.dealloc(pb as *mut void, 8, 1);
    return v as i32 - 1;
}
)",
        0,
    );
    // In a struct's own file, a value a call's result holds (`Some(b)` of `pop()`) satisfies its invariant,
    // and a value whose storage ended needs none.
    b.add(
        "a record a vector gives back, freed in a loop",
        M"(struct Held
    invariant Global::owns(self.ptr, 8, 8)
{
    ptr: *mut void,
}

fn main() i32 {
    let mut g = Global {};
    let mut held = Vector::<Held>::new();
    for _i in 0..3 {
        let p = unsafe g.alloc(8, 8);
        held.push(Held { ptr: p });
    }
    while let Some(b) = held.pop() {
        unsafe g.dealloc(b.ptr, 8, 8);
    }
    return 0;
}
)",
        0,
    );
    // A `dealloc` of a struct with an invariant gives the caller the blocks the struct owned: a list frees
    // its nodes without clearing their links.
    b.add(
        "a list node freed with its link, which the caller then frees",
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

fn main() i32 {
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
        h = nx;
    }
    return 0;
})",
        0,
    );
    // A generic spec function's call is one term in every module: `pre_of` of a `*mut void` result here and
    // in std's `spawn`.
    b.add(
        "an entry's precondition handed on to another module",
        M"(import std::platform::thread;

fn work(_a: *mut void) *mut void {
    return null;
}

fn start(entry: fn(*mut void) *mut void, arg: *mut void) bool
    requires pre_of(entry, arg)
    panics if true
{
    let t = unsafe thread::spawn(entry, arg);
    if t.is_err() {
        return false;
    }
    return t.unwrap().join().is_ok();
}

fn main() i32 {
    let _ = start(work, null);
    return 0;
}
)",
        0,
    );
    // A spec function's `switch` over a value of an enum that is not generic reads the variant of a literal.
    b.add(
        "a spec function over the variants of an enum that is not generic",
        M"(enum R {
    Ok(usize),
    Err(u8),
}

spec fn ok_of(r: R) bool {
    return switch r {
        Ok(_) => true,
        Err(_) => false,
    };
}

fn get(x: usize) R
    ensures |r| ok_of(r) == (x <= 5)
{
    if x > 5 {
        return R::Err(1);
    }
    return R::Ok(x);
}

fn main() i32 {
    let _r = get(3);
    return 0;
}
)",
        0,
    );
    // A const generic parameter is one value in a body and its clauses, a call's argument at the call, and
    // the extend's parameter in the invariant of `Self`.
    b.add(
        "a const generic parameter in clauses, a body and an invariant",
        M"(struct Al<const K: usize>
    invariant K < 9 && (self.p & (16usize << K) - 1) == 0
{
    p: usize,
}

extend<const K: usize> Al<K> {
    fn next(self: &mut Self) usize
        requires self.p as int + (16usize << K) as int <= usize::MAX as int
        ensures |r| (r & (16usize << K) - 1) == 0
    {
        let r = self.p;
        self.p = self.p + (16usize << K);
        return r;
    }
}

fn width<const K: usize>() usize
    requires K < 9
    ensures |r| r == 16usize << K
{
    return 16usize << K;
}

fn main() i32 {
    let mut a = Al::<2> { p: 64 };
    let x = a.next();
    return (x + width::<1>()) as i32 - 96;
}
)",
        0,
    );
    b.add(
        "a write through a pointer read through an equal one",
        M"(struct S {
    x: u32,
    y: u32,
}

fn put(p: *mut S, q: *mut S) u32
    requires p == q && p != null
    ensures |r| r == 11
{
    unsafe (*p).x = 5;
    unsafe (*p).y = 6;
    return unsafe (*q).x + unsafe (*q).y;
}

fn main() i32 {
    let mut s = S { x: 0, y: 0 };
    return put(&mut s, &mut s) as i32 - 11;
}
)",
        0,
    );
    b.add(
        "member addresses through raw pointers, a header inside a larger struct, and distinct blocks",
        M"(import std::spec::seq as *;

extern "C" {
    fn memmove(dst: *mut void, src: *const void, n: usize) *mut void;
}

struct L {
    len: usize,
    keys: [u32; 3],
}

struct I {
    @ordered
    data: L,
    edges: [usize; 4],
}

const fn keys(n: *mut L) *mut u32
    ensures |r| r == (&mut unsafe (*n).keys[0]) as *mut u32
{
    return &mut unsafe (*n).keys[0];
}

spec fn key_at(n: *mut L, i: usize) u32
    requires i < 3
{
    return unsafe keys(n)[i];
}

fn put(n: *mut L, k: u32) u32
    requires n != null
    ensures |r| r == k
{
    unsafe keys(n)[2] = k;
    assert key_at(n, 2) == k by {};
    return unsafe (*n).keys[2];
}

fn head(n: *mut L) usize
    requires n != null
    ensures |r| r == 12
{
    let i = n as *mut I;
    unsafe (*n).len = 3;
    unsafe (*i).edges[1] = 9;
    return unsafe (*i).data.len + unsafe (*i).edges[1];
}

struct E<T> {
    bits: usize,
}

fn phantom(p: *mut E<u8>) usize
    requires p != null
    ensures |r| r == 7
{
    unsafe (*p).bits = 7;
    return unsafe (*(p as *mut E<u64>)).bits;
}

struct H<T> {
    n: u32,
    e: [E<T>; 4],
}

const fn es<T>(p: *mut H<T>) *mut E<T>
    ensures |r| r == (&mut unsafe (*p).e[0]) as *mut E<T>
{
    return &mut unsafe (*p).e[0];
}

fn word<T>(p: *mut H<T>) usize
    requires p != null
    ensures |r| r == 7
{
    unsafe (*p).e[2].bits = 7;
    let w = es::<u8>(p as *mut H<u8>) as *mut usize;
    return unsafe w[2];
}

struct N {
    len: u16,
    keys: [u32; 3],
}

struct NI {
    @ordered
    data: N,
    edges: [E<u8>; 4],
}

const fn node_edges(n: *mut N) *mut E<u8>
    ensures |r| r == (&mut unsafe (*(n as *mut NI)).edges[0]) as *mut E<u8>
{
    let i = n as *mut NI;
    return &mut unsafe (*i).edges[0];
}

fn put_edge(n: *mut N, i: usize, e: E<u8>)
    requires n != null && i < 4
{
    let ep = node_edges(n);
    unsafe ep[i] = e;
}

fn heads(n: *mut N, c: *mut N) u16
    requires n != c && Global::owns(n as *mut void, 48, 8) && Global::owns(c as *mut void, 48, 8)
    ensures |r| r == 7 && Global::owns(n as *mut void, 48, 8) && Global::owns(c as *mut void, 48, 8)
{
    unsafe (*n).len = 2;
    unsafe (*c).len = 5;
    put_edge(n, 1, E::<u8> { bits: 7 });
    return unsafe (*n).len + unsafe (*c).len;
}

struct GN<K> {
    len: u16,
    keys: [K; 3],
}

struct GI<K, T> {
    @ordered
    data: GN<K>,
    edges: [E<T>; 4],
}

const fn g_edges<K, T>(n: *mut GN<K>) *mut E<T>
    ensures |r| r == (&mut unsafe (*(n as *mut GI<K, T>)).edges[0]) as *mut E<T>
{
    let i = n as *mut GI<K, T>;
    return &mut unsafe (*i).edges[0];
}

const fn g_put<K, T>(n: *mut GN<K>, i: usize, e: E<T>)
    requires n != null && i < 4
{
    let ep = g_edges::<K, T>(n);
    unsafe ep[i] = e;
}

fn g_head<K, T>(n: *mut GN<K>, e: E<T>) u16
    requires n != null
    ensures |r| r == 3
{
    unsafe (*n).len = 3;
    g_put::<K, T>(n, 2, e);
    return unsafe (*n).len;
}

struct Counted
    invariant self.n as int == self.count
{
    n: u32,
    ghost count: int,
}

fn bump(c: &mut Counted)
    requires c.n < 100
    ensures c.count == old(c.count) + 1
{
    c.n += 1;
    ghost c.count = c.count + 1;
}

struct GT {
    len: u16,
    ghost total: int,
}

struct VN {
    keys: [u32; 4],
    ghost gk: Seq<u32>,
}

spec fn vn_ok(n: *mut VN) bool {
    let ks: []u32 = unsafe (*n).keys;
    return unsafe (*n).gk == ks.view();
}

struct SN {
    len: u16,
    keys: [u32; 4],
    ghost gk: Seq<u32>,
}

spec fn sn_ok(n: *mut SN) bool {
    let l = unsafe (*n).len as int;
    return l <= 4 && unsafe (*n).gk.len() == l && forall j in 0..l { unsafe (*n).gk[j] == unsafe (*n).keys[j as usize] };
}

struct SS {
    a: *mut SN,
    ghost nodes: Seq<*mut SN>,
    ghost at: int,
}

// One node of a set changes; every node of the set keeps its predicate, the written one read through the
// set (equal to `a` by a fact) too.
fn ss_put(s: &SS, k: u32)
    requires 0 <= s.at && s.at < s.nodes.len() && s.a == s.nodes[s.at] && (unsafe (*s.a).len) > 0
    requires forall j in 0..s.nodes.len() { sn_ok(s.nodes[j]) && Global::owns(s.nodes[j] as *mut void, 32, 8) }
    requires forall j in 0..s.nodes.len() { j == s.at || s.nodes[j] != s.a }
    ensures forall j in 0..s.nodes.len() { sn_ok(s.nodes[j]) && Global::owns(s.nodes[j] as *mut void, 32, 8) }
{
    let a = s.a;
    unsafe (*a).keys[0] = k;
    ghost unsafe (*a).gk = unsafe (*a).gk.update(0, k);
    assert sn_ok(a) by {};
    assert forall j in 0..s.nodes.len() { j == s.at || sn_ok(s.nodes[j]) } by {};
}

struct IN<K> {
    len: u16,
    keys: [K; 4],
    ghost gk: Seq<K>,
}

spec fn in_ok<K>(n: *mut IN<K>) bool {
    let l = (unsafe (*n).len) as usize;
    return l <= 4 && unsafe (*n).gk.len() == l as int && forall j in 0..l { unsafe (*n).gk[j as int] == unsafe (*n).keys[j] };
}

// Insert into a node with room: the keys after `idx` move up one slot (a `memmove` of member array
// elements), and the ghost keys take the key at `idx`.
fn in_insert<K>(n: *mut IN<K>, idx: usize, k: K)
    requires n != null && in_ok::<K>(n) && (unsafe (*n).len) < 4 && idx <= (unsafe (*n).len) as usize
    ensures in_ok::<K>(n)
    ensures unsafe (*n).gk == old(unsafe (*n).gk).take(idx as int).push(k).concat(old(unsafe (*n).gk).skip(idx as int))
{
    let l = (unsafe (*n).len) as usize;
    ghost let g0 = unsafe (*n).gk;
    let p = &mut unsafe (*n).keys[0] as *mut K;
    unsafe memmove(p + idx + 1, p + idx, (l - idx) * sizeof(K));
    unsafe (*n).keys[idx] = k;
    unsafe (*n).len = (l + 1) as u16;
    ghost unsafe (*n).gk = unsafe (*n).gk.take(idx as int).push(k).concat(unsafe (*n).gk.skip(idx as int));
    assert forall j in idx + 1..l + 1 { unsafe (*n).keys[j] == g0[(j - 1) as int] } by {};
    assert forall j in idx + 1..l + 1 { unsafe (*n).gk[j as int] == g0[(j - 1) as int] } by {};
    assert forall j in 0..idx { unsafe (*n).gk[j as int] == unsafe (*n).keys[j] } by {};
    assert unsafe (*n).gk[idx as int] == unsafe (*n).keys[idx] by {};
}

struct KV<K, V> {
    keys: [K; 4],
    vals: [V; 4],
}

spec fn kv_keys<K, V>(n: *mut KV<K, V>) Seq<K> {
    let ks: []K = unsafe (*n).keys;
    return ks.view();
}

extend<K, V> KV<K, V> {
    const fn keys(self: *mut KV<K, V>) *mut K
        ensures |r| r == (&mut unsafe (*self).keys[0]) as *mut K
    {
        return &mut unsafe (*self).keys[0];
    }

    const fn vals(self: *mut KV<K, V>) *mut V
        ensures |r| r == (&mut unsafe (*self).vals[0]) as *mut V
    {
        return &mut unsafe (*self).vals[0];
    }

    // Two copies inside one value: the keys the first one leaves stay past the second.
    const fn shift(self: *mut KV<K, V>, di: usize, si: usize, n: usize)
        requires n <= 4 && di <= 4 - n && si <= 4 - n
        ensures kv_keys::<K, V>(self) == old(kv_keys::<K, V>(self)).take(di as int).concat(
            old(kv_keys::<K, V>(self)).subrange(si as int, (si + n) as int),
        ).concat(old(kv_keys::<K, V>(self)).skip((di + n) as int))
    {
        unsafe memmove(self.keys() + di, self.keys() + si, n * sizeof(K));
        unsafe memmove(self.vals() + di, self.vals() + si, n * sizeof(V));
    }
}

// An invariant that reads the memory of the block it holds; a mutable borrow keeps it.
struct OM
    invariant self.p != null && Global::owns(self.p as *mut void, 8, 8) && unsafe *self.p == 7
{
    p: *mut u64,
}

struct MN<K> {
    k: K,
    ks: [u64; 4],
}

extend<K> MN<K> {
    fn mn_take<A: Allocator>(self: *mut MN<K>, b: *mut MN<K>)
        requires A::owns(self as *mut void, sizeof(MN<K>), alignof(MN<K>)) && A::owns(b as *mut void, sizeof(MN<K>), alignof(MN<K>))
        ensures A::owns(self as *mut void, sizeof(MN<K>), alignof(MN<K>)) && A::owns(b as *mut void, sizeof(MN<K>), alignof(MN<K>))
    {
    }

    // A method's own type argument binds the callee's clauses: `A::owns` is the caller's.
    fn mn_call<A: Allocator>(self: *mut MN<K>, q: *mut MN<K>)
        requires A::owns(self as *mut void, sizeof(MN<K>), alignof(MN<K>)) && A::owns(q as *mut void, sizeof(MN<K>), alignof(MN<K>))
        ensures A::owns(self as *mut void, sizeof(MN<K>), alignof(MN<K>)) && A::owns(q as *mut void, sizeof(MN<K>), alignof(MN<K>))
    {
        self.mn_take::<A>(q);
    }
}

spec fn mn_view<K>(n: *mut MN<K>) Seq<u64> {
    let ks: []u64 = unsafe (*n).ks;
    return ks.view();
}

fn mn_put<K>(q: *mut MN<K>, p: *mut MN<K>)
    requires Global::owns(p as *mut void, sizeof(MN<K>), alignof(MN<K>)) && Global::owns(q as *mut void, sizeof(MN<K>), alignof(MN<K>))
    ensures Global::owns(p as *mut void, sizeof(MN<K>), alignof(MN<K>)) && Global::owns(q as *mut void, sizeof(MN<K>), alignof(MN<K>))
    ensures mn_view::<K>(p) == old(mn_view::<K>(p))
{
    unsafe (*q).ks[0] = 3;
}

// An element of an array whose view a call keeps: the element of the earlier view.
fn mn_keep<K>(p: *mut MN<K>, q: *mut MN<K>, i: usize)
    requires i < 4 && Global::owns(p as *mut void, sizeof(MN<K>), alignof(MN<K>)) && Global::owns(q as *mut void, sizeof(MN<K>), alignof(MN<K>))
    ensures Global::owns(p as *mut void, sizeof(MN<K>), alignof(MN<K>)) && Global::owns(q as *mut void, sizeof(MN<K>), alignof(MN<K>))
{
    ghost let k0 = mn_view::<K>(p);
    mn_put::<K>(q, p);
    assert mn_view::<K>(p)[i as int] == k0[i as int] by {};
}

// Several results: the binder names their tuple.
fn res2(x: u32) (u32, u32)
    requires x < 9
    ensures |r| r.0 == x && r.1 == x + 1
{
    return x, x + 1;
}

struct QN {
    v: u64,
    ghost gi: int,
}

// A quantified claim: each node knows its index, so two indexes name two blocks.
struct QS
    invariant forall i in 0..self.ns.len() { Global::owns(self.ns[i] as *mut void, 16, 8) && unsafe (*self.ns[i]).gi == i }
{
    ghost ns: Seq<*mut QN>,
}

fn om_keep(t: &mut OM) {
    let q = t.p;
    unsafe *q = 7;
}

fn om_read(t: &OM) u64
    ensures |r| r == 7
{
    return unsafe *t.p;
}

fn vn_first(n: *mut VN) u32
    requires n != null && vn_ok(n)
    ensures |r| r == unsafe (*n).gk[0]
{
    return unsafe (*n).keys[0];
}

fn g_set(p: *mut GT, v: u16)
    requires p != null
    ensures unsafe (*p).total == v as int
{
    unsafe (*p).len = v;
    ghost unsafe (*p).total = v as int;
}

fn g_len(p: *mut GT) {
    unsafe (*p).len = 1;
}

// A call that writes another field of the value keeps its ghost field.
fn g_keep(p: *mut GT)
    requires p != null && unsafe (*p).total == 4
    panics if true
{
    g_len(p);
    assert unsafe (*p).total == 4 by {};
}

// Writes into one node's array through a pointer a generic method gives, moved by elements, keep
// another node.
struct FL<K> {
    len: u16,
    keys: [K; 4],
}

extend<K> FL<K> {
    const fn keys(self: *mut FL<K>) *mut K
        ensures |r| r == (&mut unsafe (*self).keys[0]) as *mut K
    {
        return &mut unsafe (*self).keys[0];
    }

    fn shift(self: *mut FL<K>) {
        unsafe memmove(self.keys() + 1, self.keys(), 2 * sizeof(K));
    }

    fn put(self: *mut FL<K>, x: K) {
        unsafe (*self).keys[1] = x;
    }
}

// The keys of a held node, none for another: a spec function of two paths.
spec fn fl_keys<K>(n: *mut FL<K>) Seq<K> {
    if !Global::owns(n as *mut void, sizeof(FL<K>), alignof(FL<K>)) {
        return Seq::<K>::empty();
    }
    let ks: []K = unsafe (*n).keys;
    return ks.view();
}

struct FS<K> {
    ghost ns: Seq<*mut FL<K>>,
    ghost ks: Seq<Seq<K>>,
}

// A call that writes into one node keeps the keys of every other node, a quantified fact through that
// function.
fn fl_all<K>(s: &mut FS<K>, a: *mut FL<K>, g: usize, x: K)
    requires (g as int) < s.ns.len() && s.ks.len() == s.ns.len() && a == s.ns[g as int]
    requires forall i in 0..s.ns.len() { Global::owns(s.ns[i] as *mut void, sizeof(FL<K>), alignof(FL<K>)) }
    requires forall i in 0..s.ns.len() { i == g as int || s.ns[i] != a }
    requires forall i in 0..s.ns.len() { fl_keys::<K>(s.ns[i]) == s.ks[i] }
    panics if true
{
    a.put(x);
    assert forall i in 0..s.ns.len() { i == g as int || fl_keys::<K>(s.ns[i]) == s.ks[i] } by {};
}

fn fl_frame<K, A: Allocator>(a: *mut FL<K>, b: *mut FL<K>, x: K)
    requires A::owns(a as *mut void, sizeof(FL<K>), alignof(FL<K>)) && A::owns(b as *mut void, sizeof(FL<K>), alignof(FL<K>))
    requires a != b && unsafe (*b).len == 3
    panics if true
{
    a.shift();
    let k = a.keys();
    unsafe k[1] = x;
    assert unsafe (*b).len == 3 by {};
}

fn two(p: *mut L, q: *mut L) usize
    requires p != q && Global::owns(p as *mut void, 32, 8) && Global::owns(q as *mut void, 32, 8)
    ensures |r| r == 5 && Global::owns(p as *mut void, 32, 8) && Global::owns(q as *mut void, 32, 8)
{
    unsafe (*p).len = 5;
    unsafe (*q).len = 6;
    return unsafe (*p).len;
}

fn main() i32 {
    let mut a = I { data: L { len: 0, keys: [0, 0, 0] }, edges: [0, 0, 0, 0] };
    let p = &mut a.data as *mut L;
    let mut c = Counted { n: 0 };
    ghost c.count = 0;
    bump(&mut c);
    let mut t = GT { len: 0 };
    g_set(&mut t, 4);
    let (u, w) = res2(3);
    assert u == 3 && w == 4 by {};
    return (put(p, 7) as usize + head(p)) as i32 - 19 + c.n as i32 + t.len as i32 - 5 + (w - u) as i32 - 1;
}
)",
        0,
    );
    // A write to one field after a call that borrowed another keeps the block the call gave back.
    b.add(
        "a block kept across a call that borrows another field",
        M"(struct Mp {
    n: u64,
    alloc: Global,
}

fn lend(a: &mut Global, p: *mut u64)
    requires Global::owns(p as *mut void, 8, 8) && unsafe *p == 3
    ensures Global::owns(p as *mut void, 8, 8) && unsafe *p == 3
    panics if false
{
}

fn f(m: &mut Mp, p: *mut u64) u64
    requires Global::owns(p as *mut void, 8, 8) && unsafe *p == 3
    ensures |r| r == 3 && Global::owns(p as *mut void, 8, 8)
    panics if false
{
    lend(&mut m.alloc, p);
    m.n = 1;
    return unsafe *p;
}

fn main() i32 {
    let mut g0 = Global {};
    let p = unsafe g0.alloc(8, 8) as *mut u64;
    if p == null {
        return 1;
    }
    unsafe *p = 3;
    let mut m = Mp { n: 0, alloc: Global {} };
    let r = f(&mut m, p);
    unsafe g0.dealloc(p as *mut void, 8, 8);
    return r as i32;
})",
        3,
    );
}

// A struct's invariant, which its own file's code keeps, and the blocks of `@owned` fields: an allocation,
// a `realloc` that keeps the elements, null, a generic element type.
fn invariant_proofs(b: &mut h::ExitBatch) {
    b.add(
        "functions that may panic where their 'panics if' holds, called where it does not",
        "fn at(xs: []u32, i: usize) u32\n    panics if i >= xs.len()\n{\n    if i >= xs.len() {\n        panic(\"at: out of bounds\");\n    }\n    return xs[i];\n}\n\nfn inc(x: u8) u8\n    panics if x == 255\n    ensures |r| r as int == x as int + 1\n{\n    if x == 255 {\n        panic(\"inc: overflow\");\n    }\n    return x + 1;\n}\n\nfn user(xs: []u32) u32\n    requires xs.len() > 2\n{\n    return at(xs, 1) / 2 + inc(3) as u32;\n}\n\ninterface C {\n    fn get(self: &Self, k: u32) u32 panics if k > 9;\n}\n\nstruct A {}\n\nextend A as C {\n    fn get(self: &Self, k: u32) u32\n        panics if k > 20\n    {\n        if k > 20 {\n            panic(\"big\");\n        }\n        return k;\n    }\n}\n\nfn main() i32 {\n    let mut v = Vector::<u32>::new();\n    v.push(1);\n    v.push(2);\n    v.push(3);\n    let a = A {};\n    return user(v.as_slice()) as i32 + a.get(1) as i32 - 6;\n}\n",
        0,
    );
    b.add(
        "an invariant broken after the only operation that may panic",
        "struct C\n    invariant self.n <= self.max\n{\n    n: u32,\n    max: u32,\n}\nextend C {\n    fn reset(self: &mut C, k: u32)\n        panics if k == 0\n    {\n        let q = 10 / k;\n        self.n = 1;\n        self.max = 0;\n        self.n = q - q;\n    }\n}\nfn main() i32 {\n    let mut c = C { n: 0, max: 3 };\n    c.reset(2);\n    return c.n as i32;\n}\n",
        0,
    );
    b.add(
        "a box with an invariant over its block: zero-sized values, a destructor, shared parameters",
        "import std::spec::seq as *;\n\nstruct Bx<T, A: Allocator = Global>\n    invariant sizeof(T) == 0 || block(self.ptr).len() == 1 && A::owns(self.ptr, sizeof(T), alignof(T))\n{\n    @owned\n    ptr: *mut T,\n    alloc: A,\n}\n\nextend<T, A: Allocator> Bx<T, A> {\n    fn new_in(alloc: A, value: T) Bx<T, A> {\n        let mut a = alloc;\n        let p = if sizeof(T) == 0 {\n            dangling::<T>()\n        } else {\n            (unsafe a.alloc(sizeof(T), alignof(T))) as *mut T\n        };\n        unsafe p[0] = value;\n        return Bx::<T, A> { ptr: p, alloc: a };\n    }\n\n    fn get(self: &Bx<T, A>) &T\n        ensures |r| *r == unsafe self.ptr[0]\n    {\n        return unsafe &self.ptr[0];\n    }\n\n    fn set(self: &mut Bx<T, A>, value: T) {\n        unsafe self.ptr[0].free();\n        unsafe self.ptr[0] = value;\n    }\n}\n\nextend<T, A: Allocator> Bx<T, A> as Free {\n    fn free(self: &mut Bx<T, A>) {\n        self.ptr.free();\n        if sizeof(T) != 0 {\n            unsafe self.alloc.dealloc(self.ptr, sizeof(T), alignof(T));\n        }\n    }\n}\n\nextend<T: Eq, A: Allocator> Bx<T, A> as Eq {\n    spec fn equiv(self: &Bx<T, A>, other: &Bx<T, A>) bool {\n        return T::equiv(&unsafe self.ptr[0], &unsafe other.ptr[0]);\n    }\n\n    fn eq(self: &Bx<T, A>, other: &Bx<T, A>) bool {\n        return unsafe self.ptr[0] == unsafe other.ptr[0];\n    }\n\n    fn ne(self: &Bx<T, A>, other: &Bx<T, A>) bool {\n        return !self.eq(other);\n    }\n\n    lemma equiv_refl(a: &Bx<T, A>) {\n        T::equiv_refl(&unsafe a.ptr[0]);\n    }\n\n    lemma equiv_sym(a: &Bx<T, A>, b: &Bx<T, A>) {\n        T::equiv_sym(&unsafe a.ptr[0], &unsafe b.ptr[0]);\n    }\n\n    lemma equiv_trans(a: &Bx<T, A>, b: &Bx<T, A>, c: &Bx<T, A>) {\n        T::equiv_trans(&unsafe a.ptr[0], &unsafe b.ptr[0], &unsafe c.ptr[0]);\n    }\n}\n\nstruct E {}\n\nfn main() i32 {\n    let mut b = Bx::<u32, Global>::new_in(Global {}, 3);\n    b.set(4);\n    let c = Bx::<u32, Global>::new_in(Global {}, 4);\n    let _z = Bx::<E, Global>::new_in(Global {}, E {});\n    if !(b == c) {\n        return 1;\n    }\n    return *b.get() as i32 - 4;\n}\n",
        0,
    );
    b.add(
        "an invariant broken across a call that cannot panic",
        "struct C\n    invariant self.n <= self.max\n{\n    n: u32,\n    max: u32,\n}\n\nfn other()\n    ensures true\n{\n    let _x = 1;\n}\n\nfn good() u32\n    ensures |r| r == 2\n{\n    let mut c = C { n: 0, max: 5 };\n    c.n = 100;\n    other();\n    c.n = 0;\n    return 2 + c.n;\n}\n\nfn main() i32 {\n    return good() as i32 - 2;\n}\n",
        0,
    );
    b.add(
        "a write through a copy of an owned field keeps the block's length",
        "import std::spec::seq as *;\n\nstruct B\n    invariant block(self.p).len() == 4\n{\n    @owned\n    p: *mut u32,\n}\n\nextend B {\n    fn poke(self: &mut B) u32 {\n        let q = self.p;\n        unsafe q[1] = 5;\n        return unsafe self.p[3];\n    }\n}\n\nfn main() i32 {\n    return 0;\n}\n",
        0,
    );
    b.add(
        "a receiver lent to a call that keeps no borrow keeps its facts past later calls",
        "struct P {\n    x: u32,\n    v: Vector<u32>,\n}\nextend P {\n    fn bump(self: &mut P) requires self.x < 10 ensures self.x == old(self.x) + 1 {\n        self.x += 1;\n    }\n}\nfn other() {\n    print(\"\");\n}\nfn kept() u32 ensures |r| r == 2 {\n    let mut p = P { x: 1, v: Vector::<u32>::new() };\n    p.bump();\n    other();\n    return p.x;\n}\nfn main() i32 {\n    return kept() as i32 - 2;\n}\n",
        0,
    );
    b.add(
        "struct invariants and owned blocks",
        M"(import std::spec::seq as *;

pub struct Counter
    invariant self.n <= self.max
{
    n: u32,
    max: u32,
}

extend Counter {
    pub fn new(max: u32) Counter {
        return Counter { n: 0, max: max };
    }

    pub fn bump(self: &mut Counter) {
        if self.n < self.max {
            self.n += 1;
        }
    }

    pub const fn get(self: &Counter) u32 {
        return self.n;
    }

    pub fn reset(self: &mut Counter, m: u32) {
        self.max = m;
        self.n = 0;
    }
}

fn within(c: &Counter)
    ensures c.n <= c.max
{}

spec fn small(c: &Counter) bool {
    return c.n <= 100;
}

lemma same(c: &Counter)
    requires small(c)
    ensures small(c)
{}

pub struct Buf {
    @owned
    p: *mut u32,
    cap: usize,
}

extend Buf {
    pub fn make(n: usize) Buf
        requires n > 0 && n < 1000
        ensures |r| block(r.p).len() == n as nat && r.cap == n && (r.p as usize & 3) == 0
        ensures |r| Global::owns(r.p, n * 4, 4)
    {
        let mut g = Global {};
        let p = unsafe g.alloc(n * 4, 4) as *mut u32;
        return Buf { p: p, cap: n };
    }

    pub fn grow(self: &mut Buf, x: u32)
        requires block(self.p).len() == self.cap as nat && self.cap > 0 && self.cap < 1000 && (self.p as usize & 3) == 0
        requires Global::owns(self.p, self.cap * 4, 4)
        ensures block(self.p).len() == old(self.cap) as nat * 2 && self.cap == old(self.cap) * 2
        ensures block(self.p)[0] == x && (self.p as usize & 3) == 0
        ensures Global::owns(self.p, self.cap * 4, 4)
    {
        unsafe self.p[0] = x;
        let mut g = Global {};
        let np = unsafe g.realloc(self.p, self.cap * 4, self.cap * 8, 4) as *mut u32;
        self.p = np;
        self.cap = self.cap * 2;
    }

    pub const fn first(self: &Buf) u32
        requires block(self.p).len() >= 1
        ensures |r| r == block(self.p)[0]
    {
        return unsafe self.p[0];
    }

    pub fn set0(self: &mut Buf, x: u32)
        requires block(self.p).len() >= 1 && self.cap < 1000 && Global::owns(self.p, self.cap * 4, 4)
        ensures Global::owns(self.p, self.cap * 4, 4)
        ensures block(self.p)[0] == x && block(self.p).len() == old(block(self.p).len()) && self.cap == old(self.cap)
    {
        unsafe self.p[0] = x;
    }

    pub fn release(self: &mut Buf)
        requires self.cap < 1000 && Global::owns(self.p, self.cap * 4, 4)
        ensures block(self.p).len() == 0
    {
        let mut g = Global {};
        unsafe g.dealloc(self.p, self.cap * 4, 4);
        self.p = null;
        self.cap = 0;
    }
}

pub struct Many<T> {
    @owned
    p: *mut T,
    cap: usize,
}

extend<T> Many<T> {
    pub fn make(n: usize) Many<T>
        requires n > 0 && n < 1000 && sizeof(T) < 1000
        ensures |r| block(r.p).len() == n as nat && r.cap == n
        ensures |r| Global::owns(r.p, n * sizeof(T), alignof(T))
    {
        let mut g = Global {};
        let p = unsafe g.alloc(n * sizeof(T), alignof(T)) as *mut T;
        return Many::<T> { p: p, cap: n };
    }

    pub fn release(self: &mut Many<T>)
        requires self.cap < 1000 && sizeof(T) < 1000 && Global::owns(self.p, self.cap * sizeof(T), alignof(T))
    {
        let mut g = Global {};
        unsafe g.dealloc(self.p, self.cap * sizeof(T), alignof(T));
        self.p = null;
        self.cap = 0;
    }
}

fn main() i32 {
    let mut c = Counter::new(3);
    c.bump();
    c.bump();
    within(&c);
    let mut m = Many::<u64>::make(3);
    m.release();
    let mut b = Buf::make(2);
    b.grow(7);
    b.release();
    let mut d = Buf::make(1);
    d.set0(5);
    let v = unsafe d.p[0];
    d.release();
    return (c.get() + v) as i32 - 7;
}
)",
        0,
    );
    b.add(
        "a wrapper struct inherits a field's invariant across construction, reads, and autoref calls",
        M"(struct Tag {}
struct Inner<K, V>
    invariant self.x >= 0
{
    x: i32,
    k: *mut K,
    v: *mut V,
}
extend<K, V> Inner<K, V> {
    const fn new() Inner<K, V> {
        return Inner::<K, V> { x: 0, k: null, v: null };
    }
    fn bump(self: &mut Inner<K, V>)
        requires self.x < 100
        ensures self.x == old(self.x) + 1
        panics if true
    {
        self.x += 1;
    }
}
struct Wrap<T> {
    m: Inner<T, Tag>,
}
extend<T> Wrap<T> {
    const fn new() Wrap<T> {
        return Wrap::<T> { m: Inner::<T, Tag>::new() };
    }
    const fn get(self: &Wrap<T>) i32
        ensures |r| r >= 0
    {
        return self.m.x;
    }
    fn bump(self: &mut Wrap<T>)
        requires self.m.x < 100
        ensures self.m.x == old(self.m.x) + 1
        panics if true
    {
        self.m.bump();
    }
}
fn main() i32 {
    let mut w = Wrap::<u32>::new();
    w.bump();
    return w.get() - 1;
}
)",
        0,
    );
}

@test
fn exit_cases_01() {
    let mut b = h::ExitBatch::new();
    spec_syntax_proofs(&mut b);
    seq_proofs(&mut b);
    view_proofs(&mut b);
    container_proofs(&mut b);
    nonlinear_proofs(&mut b);
    trigger_proofs(&mut b);
    ghost_proofs(&mut b);
    prover_rules(&mut b);
    b.run();
}

// The instances of quantifiers: at a match of a trigger deep in the body; where the formulas hold more
// integer terms than the wide stage takes, at those the model puts in range (`model`), and at the
// matches of a user's trigger the body's value does not hold (`user`).
fn trigger_proofs(b: &mut h::ExitBatch) {
    b.add(
        "quantifier instances at triggers and at the model's terms",
        M"(import std::spec::quant as *;
@trusted
spec fn f(x: int) int;
@trusted
spec fn g(x: int) int;
@trusted
spec fn h(x: int) int;
@trusted
spec fn u(x: int) int;
lemma deep(a: int)
    requires forall k in 0 as int..10 { f(g(k) + 1) >= 3 }
    requires 0 <= a && a < 10
    ensures f(g(a) + 1) >= 3
{}
lemma model(p0: int, p1: int, p2: int, p3: int, p4: int, p5: int, p6: int, p7: int, p8: int, p9: int, p10: int, p11: int, p12: int, p13: int, p14: int, p15: int, p16: int, p17: int, p18: int, p19: int, p20: int, p21: int, p22: int, p23: int, p24: int, p25: int, p26: int, p27: int, p28: int, p29: int, p30: int, p31: int, p32: int, p33: int, p34: int, p35: int, p36: int, p37: int, p38: int, p39: int, a: int, b: int, c: int)
    requires 0 <= c && c < 100 && a <= c && c < b
    requires forall k in 0 as int..100 { k < a || k >= b }
    requires p0 >= 200
    requires p1 >= 201
    requires p2 >= 202
    requires p3 >= 203
    requires p4 >= 204
    requires p5 >= 205
    requires p6 >= 206
    requires p7 >= 207
    requires p8 >= 208
    requires p9 >= 209
    requires p10 >= 210
    requires p11 >= 211
    requires p12 >= 212
    requires p13 >= 213
    requires p14 >= 214
    requires p15 >= 215
    requires p16 >= 216
    requires p17 >= 217
    requires p18 >= 218
    requires p19 >= 219
    requires p20 >= 220
    requires p21 >= 221
    requires p22 >= 222
    requires p23 >= 223
    requires p24 >= 224
    requires p25 >= 225
    requires p26 >= 226
    requires p27 >= 227
    requires p28 >= 228
    requires p29 >= 229
    requires p30 >= 230
    requires p31 >= 231
    requires p32 >= 232
    requires p33 >= 233
    requires p34 >= 234
    requires p35 >= 235
    requires p36 >= 236
    requires p37 >= 237
    requires p38 >= 238
    requires p39 >= 239
    ensures h(p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8 + p9 + p10 + p11 + p12 + p13 + p14 + p15 + p16 + p17 + p18 + p19 + p20 + p21 + p22 + p23 + p24 + p25 + p26 + p27 + p28 + p29 + p30 + p31 + p32 + p33 + p34 + p35 + p36 + p37 + p38 + p39) == 7
{}
lemma user(p0: int, p1: int, p2: int, p3: int, p4: int, p5: int, p6: int, p7: int, p8: int, p9: int, p10: int, p11: int, p12: int, p13: int, p14: int, p15: int, p16: int, p17: int, p18: int, p19: int, p20: int, p21: int, p22: int, p23: int, p24: int, p25: int, p26: int, p27: int, p28: int, p29: int, p30: int, p31: int, p32: int, p33: int, p34: int, p35: int, p36: int, p37: int, p38: int, p39: int, a: int, b: int, c: int, d: int)
    requires u(c * d) == 1
    requires forall k in 0 as int..100 { (k < a || k >= b) && trigger(u(k)) * 0 == 0 }
    requires p0 >= 200
    requires p1 >= 201
    requires p2 >= 202
    requires p3 >= 203
    requires p4 >= 204
    requires p5 >= 205
    requires p6 >= 206
    requires p7 >= 207
    requires p8 >= 208
    requires p9 >= 209
    requires p10 >= 210
    requires p11 >= 211
    requires p12 >= 212
    requires p13 >= 213
    requires p14 >= 214
    requires p15 >= 215
    requires p16 >= 216
    requires p17 >= 217
    requires p18 >= 218
    requires p19 >= 219
    requires p20 >= 220
    requires p21 >= 221
    requires p22 >= 222
    requires p23 >= 223
    requires p24 >= 224
    requires p25 >= 225
    requires p26 >= 226
    requires p27 >= 227
    requires p28 >= 228
    requires p29 >= 229
    requires p30 >= 230
    requires p31 >= 231
    requires p32 >= 232
    requires p33 >= 233
    requires p34 >= 234
    requires p35 >= 235
    requires p36 >= 236
    requires p37 >= 237
    requires p38 >= 238
    requires p39 >= 239
    ensures c * d < 0 || c * d >= 100 || c * d < a || c * d >= b || h(p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8 + p9 + p10 + p11 + p12 + p13 + p14 + p15 + p16 + p17 + p18 + p19 + p20 + p21 + p22 + p23 + p24 + p25 + p26 + p27 + p28 + p29 + p30 + p31 + p32 + p33 + p34 + p35 + p36 + p37 + p38 + p39) == 7
{}
fn main() i32 {
    return 0;
}
)",
        0,
    );
}

// Products of unknowns over `int`: monotonicity, a product of two bounds, signs, a square.
fn nonlinear_proofs(b: &mut h::ExitBatch) {
    b.add(
        "products of unknowns",
        M"(lemma mono(a: int, b: int, c: int)
    requires 0 <= b && a <= c
    ensures a * b <= c * b
{}
lemma mono2(a: int, b: int, c: int, d: int)
    requires 0 <= a && a <= c && 0 <= b && b <= d
    ensures a * b <= c * d
{}
lemma box(a: int, b: int)
    requires 0 <= a && a <= 10 && 0 <= b && b <= 20
    ensures a * b <= 200
{}
lemma sign(a: int, b: int)
    requires 1 <= a && 1 <= b
    ensures a * b >= 1
{}
lemma sq(a: int)
    requires 3 <= a
    ensures a * a >= 9
{}
fn main() i32 { return 0; }
)",
        0,
    );
}

// Containers held in members: a callee's contract through `&mut q.v`, a method of `p.v` behind `&mut p`;
// and the methods that change a vector or a string, each by its effect on the view.
fn container_proofs(b: &mut h::ExitBatch) {
    b.add(
        "containers held in members",
        M"(import std::spec::seq as *;
struct P {
    x: u32,
    v: Vector<u8>,
}
fn put(v: &mut Vector<u8>)
    requires v.len() < 100
    ensures v.view() == old(v.view()).push(1)
{
    v.push(1);
}
fn c(p: &mut P)
    requires p.v.len() < 100
    ensures p.v.view() == old(p.v.view()).push(1) && p.x == old(p.x)
{
    put(&mut p.v);
}
fn d() u32
    ensures |r| r == 2
{
    let mut q = P { x: 2, v: Vector::<u8>::new() };
    put(&mut q.v);
    assert q.v.view().len() == 1 by {};
    return q.x;
}
fn e(p: &mut P) u8
    requires p.v.len() == 0
    ensures |r| r == 6 && p.x == old(p.x)
{
    p.v.push(5);
    p.v.push(6);
    return p.v[1];
}
fn main() i32 {
    let mut p = P { x: 1, v: Vector::<u8>::new() };
    c(&mut p);
    let mut q = P { x: 0, v: Vector::<u8>::new() };
    return (p.x + d() + e(&mut q) as u32) as i32;
}
)",
        9,
    );
    b.add(
        "the methods that change a vector or a string",
        M"(import std::spec::seq as *;
fn t_set() u8
    ensures |r| r == 9
{
    let mut v = Vector::<u8>::new();
    v.push(1);
    v.push(2);
    v.set(1, 9);
    return v[1];
}
fn t_trunc() usize
    ensures |r| r == 1
{
    let mut v = Vector::<u8>::new();
    v.push(1);
    v.push(2);
    v.truncate(1);
    v.truncate(5);
    return v.len();
}
fn t_insert() u8
    ensures |r| r == 7
{
    let mut v = Vector::<u8>::new();
    v.push(1);
    v.push(2);
    v.insert(1, 7);
    assert v.len() == 3 by {};
    return v[1];
}
fn t_remove() u8
    ensures |r| r == 2
{
    let mut v = Vector::<u8>::new();
    v.push(1);
    v.push(2);
    let _ = v.remove(0);
    let _ = v.remove(5);
    assert v.len() == 1 by {};
    return v[0];
}
fn t_swap() u8
    ensures |r| r == 2
{
    let mut v = Vector::<u8>::new();
    v.push(1);
    v.push(2);
    v.swap(0, 1);
    return v[0];
}
fn t_extend() usize
    ensures |r| r == 4
{
    let mut v = Vector::<u8>::new();
    v.push(1);
    let mut w = Vector::<u8>::new();
    w.push(2);
    w.push(3);
    v.extend_copy(&w);
    v.extend_from_slice(&w[0..1]);
    v.reserve(10);
    return v.len();
}
fn t_same() usize
    ensures |r| r == 2
{
    let mut v = Vector::<u8>::new();
    v.push(3);
    v.push(1);
    v.reverse();
    v.dedup();
    return v.len() + (2 - v.len());
}
// A sort keeps the length; it may panic (an order that is not total).
fn t_sort() usize
    ensures |r| r == 2
    panics if true
{
    let mut v = Vector::<u8>::new();
    v.push(3);
    v.push(1);
    v.sort();
    return v.len();
}
fn t_str() u8
    ensures |r| r == 66
{
    let mut s = String::new();
    s.push_byte(65);
    s.push_byte(66);
    s.insert_byte(0, 64);
    s.set_byte(0, 1);
    let x = s.pop_byte();
    let y = s.remove_byte(0);
    assert y == 1 && s.len() == 1 by {};
    s.truncate(0);
    assert s.len() == 0 by {};
    return x;
}
fn t_resize() usize
    ensures |r| r == 4
{
    let mut v = Vector::<u8>::new();
    v.push(5);
    v.resize_default(4);
    let _ = v.swap_remove(9);
    return v.len();
}
fn main() i32 {
    return (t_set() as usize + t_trunc() + t_insert() as usize + t_remove() as usize + t_swap() as usize + t_extend() + t_same() + t_sort() + t_str() as usize + t_resize()) as i32;
}
)",
        99,
    );
}

// Views and the values a proof keeps: an `old` value that is not `Copy`, a range of a view or a vector, a `[]mut` parameter a call or a
// loop's writes through another cannot reach, a `[]mut` read as `[]T`, a drop beside a written view, a
// choice of equal booleans, a named constant's value.
fn view_proofs(b: &mut h::ExitBatch) {
    b.add(
        "ranges of a view and of a vector",
        M"(import std::spec::seq as *;
fn mid(v: []u8) u8
    requires v.len() == 4
    ensures |r| r == v.view()[1]
{
    let s = &v[1..4];
    return s[0];
}
fn tail_sum(v: &Vector<u8>) u32
    requires v.len() == 3
{
    let s = &v[1..=2];
    return s[0] as u32 + s[1] as u32;
}
fn main() i32 {
    let a: [u8; 4] = [1, 5, 2, 3];
    let mut v = Vector::<u8>::new();
    v.push(1);
    v.push(2);
    v.push(4);
    if v.len() != 3 {
        return 1;
    }
    return mid(&a[0..4]) as i32 + tail_sum(&v) as i32;
}
)",
        11,
    );
    b.add(
        "a named constant and a choice of equal booleans",
        M"(import std::spec::seq as *;
spec fn h(c: bool, a: Seq<u8>, n: int) Seq<u8>
    decreases n
{
    return if n <= 0 || n > a.len() { a } else { h(c, a, n - 1).push(a[n - 1]) };
}
lemma same_choice(c1: bool, c2: bool, a: Seq<u8>)
    requires c1 == c2
    ensures h(c1, a, 3) == h(c2, a, 3)
{}
const N: usize = 4;
fn at_most_four(k: usize) usize
    requires k <= 4
{
    return k;
}
fn total() usize {
    let mut s = 0usize;
    for k in 2..N + 1 {
        s += at_most_four(k);
    }
    return s;
}
fn main() i32 {
    return total() as i32;
}
)",
        9,
    );
    b.add(
        "old values that are not Copy",
        M"(import std::spec::seq as *;
struct P {
    x: u32,
    v: Vector<u8>,
}
fn c(p: &mut P)
    requires p.x < 100
    ensures p.x == old(*p).x + 1 && p.v.view() == old(*p).v.view()
{
    p.x += 1;
}
fn d(v: &mut Vector<u8>)
    requires v.len() < 100
    ensures v.view() == old(*v).view().push(3)
{
    v.push(3);
}
fn main() i32 {
    let mut p = P { x: 1, v: Vector::<u8>::new() };
    c(&mut p);
    let mut v = Vector::<u8>::new();
    d(&mut v);
    return (p.x as usize + v.len()) as i32;
}
)",
        3,
    );
    b.add(
        "a view a loop's writes through another parameter keep",
        M"(import std::spec::seq as *;
fn clear(a: []mut u8, b: []mut u8)
    requires a.len() == 3 && b.len() == 3
    ensures a.view()[2] == 0 && b.view()[1] == 5
{
    b[1] = 5;
    for i in 0usize..3
        invariant a.len() == 3 && b.len() == 3 && b.view()[1] == 5
        invariant i > 2 ==> a.view()[2] == 0
    {
        let mut v = Vector::<u8>::new();
        v.push(0);
        a[i] = v[0];
    }
}
fn main() i32 {
    let mut x: [u8; 3] = [1, 1, 1];
    let mut y: [u8; 3] = [0, 0, 0];
    clear(&mut x[0..3], &mut y[0..3]);
    return (x[0] + x[1] + x[2] + y[1]) as i32;
}
)",
        5,
    );
    b.add(
        "views a call or a drop cannot change",
        M"(import std::spec::seq as *;
fn set0(b: []mut u8)
    requires b.len() == 2
    ensures b.len() == 2 && b.view()[0] == 7
{
    b[0] = 7;
}
fn both(a: []mut u8, b: []mut u8)
    requires a.len() == 2 && b.len() == 2
    ensures a.view()[0] == 7 && b.view()[0] == 7
{
    set0(a);
    set0(b);
}
fn first(x: []u8) u8
    requires x.len() == 2
    ensures |r| r == x.view()[0]
{
    return x[0];
}
fn shared(a: []mut u8) u8
    requires a.len() == 2
    ensures |r| r == 9
{
    a[0] = 9;
    return first(a);
}
fn kept(a: []mut u8) u32
    requires a.len() == 2
    ensures |r| r == 3
{
    let mut v = Vector::<u8>::new();
    v.push(1);
    a[1] = 3;
    return a[1] as u32;
}
fn main() i32 {
    let mut x: [u8; 2] = [0, 0];
    let mut y: [u8; 2] = [0, 0];
    both(&mut x[0..2], &mut y[0..2]);
    let s = shared(&mut y[0..2]);
    return (x[0] + y[0] + s) as i32 + kept(&mut x[0..2]) as i32;
}
)",
        28,
    );
}

// `==>`, `forall` and `exists` (their instances, a witness, a nested one, a loop invariant), `old`
// through `&mut`, a ghost variable, and a signed index whose bounds check stays.
fn spec_syntax_proofs(b: &mut h::ExitBatch) {
    // A function whose body no proof follows states it as `@trusted` contracts: callers assume its `ensures`.
    b.add(
        "a trusted function's ensures",
        "@trusted\nfn three(a: u32) u32\n    ensures |r| r == 3\n{\n    return a;\n}\nfn main() i32 {\n    let x = three(3);\n    assert x == 3 by {};\n    return x as i32;\n}\n",
        3,
    );
    b.add(
        "quantifiers and implications",
        M"(fn get(xs: []u32, i: usize) u32
    requires i < xs.len()
    requires forall k in 0..xs.len() { xs[k] > 0 }
    ensures |r| r > 0
{
    return xs[i];
}
fn find(xs: []u32, v: u32) usize
    requires exists k in 0..xs.len() { xs[k] == v }
    ensures |r| r < xs.len() && xs[r] == v
{
    for i in 0..xs.len()
        invariant forall k in 0..i { xs[k] != v }
    {
        if xs[i] == v {
            return i;
        }
    }
    // No index is left: the loop's invariant and the requires exclude this end.
    return 0;
}
fn first_pos(xs: []u32) u32
    requires xs.len() > 0
    requires forall k in 0..xs.len() { xs[k] > 0 }
    ensures |r| exists k in 0..xs.len() { xs[k] == r }
{
    return xs[0];
}
fn zero(a: [u32; 4]) [u32; 4]
    ensures |r| forall k in 0..4 { r[k] == 0 }
{
    let mut r = a;
    for i in 0..4
        invariant forall k in 0..i { r[k] == 0 }
    {
        r[i] = 0;
    }
    return r;
}
fn imp(x: u32, y: u32) u32
    requires x > 10 ==> y > 5
    requires x > 10
    ensures |r| r > 5
{
    return y;
}
fn sorted3(xs: []u32) bool
    requires forall i in 0..xs.len() { forall j in 0..i { xs[j] <= xs[i] } }
    requires xs.len() >= 3
    ensures |r| r
{
    return xs[0] <= xs[2];
}
fn main() i32 {
    let a: [u32; 3] = [4, 5, 6];
    let z = zero([1, 2, 3, 4]);
    return (get(a, 1) + find(a, 6) as u32 + first_pos(a) + z[2] + imp(11, 6)) as i32 + sorted3(a) as i32;
}
)",
        18,
    );
    b.add(
        "old values through mutable references and a ghost counter",
        M"(struct Acc {
    n: u32,
}
extend Acc {
    fn add(self: &mut Acc, k: u32)
        requires self.n < 1000 && k < 1000
        ensures self.n == old(self.n) + k
    {
        self.n += k;
    }
}
fn bump(x: &mut u32)
    requires *x < 100
    ensures *x == old(*x) + 1
{
    *x += 1;
}
fn twice(x: &mut u32)
    requires *x < 50
    ensures *x == old(*x) + 2
{
    bump(x);
    bump(x);
}
fn count(xs: []u32) usize
    ensures |r| r == xs.len()
{
    ghost let mut seen: int = 0;
    let mut n: usize = 0;
    for i in 0..xs.len()
        invariant n == i
        invariant seen == i as int
    {
        n += 1;
        ghost seen = seen + 1;
    }
    return n;
}
fn main() i32 {
    let mut x: u32 = 5;
    twice(&mut x);
    let mut a = Acc { n: 1 };
    a.add(3);
    let v: [u32; 3] = [1, 2, 3];
    return (x + a.n) as i32 + count(v) as i32;
}
)",
        14,
    );
}

// std::spec::seq: `Seq` operations, the views of vectors, strings, slices and arrays and the methods
// that change them, extensionality, trusted and generic spec functions, and a spec function's reference.
fn seq_proofs(b: &mut h::ExitBatch) {
    b.add(
        "the views of vectors and arrays and the sequence operations",
        M"(import std::spec::seq as *;
fn add(v: &mut Vector<u32>, x: u32)
    requires v.len() as int < Vector::<u32>::max_len()
    ensures v.view() == old(v.view()).push(x)
    ensures v.len() as int == old(v.len()) as int + 1
{
    v.push(x);
}
fn set0(v: &mut Vector<u32>)
    requires v.len() > 0
    ensures v.view()[0] == 7
    ensures v.view().len() == old(v.view()).len()
{
    v[0] = 7;
}
fn shrink(v: &mut Vector<u32>)
    requires v.len() > 0
    ensures v.view() == old(v.view()).subrange(0, old(v.view()).len() - 1)
{
    let _ = v.pop();
}
fn build() Vector<u32>
    ensures |r| r.view() == Seq::<u32>::empty().push(1).push(2)
{
    let mut v = Vector::<u32>::new();
    v.push(1);
    v.push(2);
    return v;
}
fn third(v: &Vector<u32>) u32
    requires v.len() > 2
    ensures |r| r == v.view()[2]
{
    return v[2];
}
spec fn sum(s: Seq<u32>, n: nat) int
    requires n <= s.len()
    decreases n
{
    return if n == 0 {
        0
    } else {
        sum(s, n - 1) + s[n - 1] as int
    };
}
fn total(xs: []u32) u64
    requires xs.len() <= 1000
    ensures |r| r as int == sum(xs.view(), xs.len() as nat)
{
    let mut acc: u64 = 0;
    for i in 0..xs.len()
        invariant acc as int == sum(xs.view(), i as nat)
        invariant acc <= i as u64 * 4294967295
    {
        acc += xs[i];
    }
    return acc;
}
fn split(xs: []u32) bool
    requires xs.len() >= 2
    ensures |r| xs.view().subrange(0, 1).concat(xs.view().subrange(1, xs.view().len())) == xs.view()
    ensures |r| xs.view().take(1).len() == 1 && xs.view().skip(1)[0] == xs[1]
{
    return true;
}
fn main() i32 {
    let mut v = build();
    add(&mut v, 3);
    set0(&mut v);
    let t = third(&v);
    shrink(&mut v);
    let a: [u32; 3] = [1, 2, 3];
    let s: [u32; 2] = [4, 5];
    return (v[0] + v[1] + t) as i32 + total(a) as i32 + split(s) as i32;
}
)",
        19,
    );
    b.add(
        "the views of strings and mutable slices, ghost sequences and spec functions",
        M"(import std::spec::seq as *;
fn greet(s: &mut String)
    requires s.view().len() < 1000
    ensures s.view() == old(s.view()).concat("hi".view())
{
    s.push_str("hi");
}
fn put(s: &mut String)
    requires s.view().len() < 1000
    ensures s.view().len() == old(s.view()).len() + 3
{
    s.push('A');
    s.push('\u{e9}');
}
fn fill(xs: []mut u32)
    ensures forall k in 0..xs.len() { xs.view()[k as int] == 0 }
{
    for i in 0..xs.len()
        invariant forall k in 0..i { xs.view()[k as int] == 0 }
    {
        xs[i] = 0;
    }
}
@trusted
spec fn grows(x: int) int
    requires x >= 0
    ensures |r| r >= x;
lemma grows_pos(x: int)
    requires x >= 1
    ensures grows(x) >= 1
{
}
spec fn head(s: &Seq<u32>) &u32
    requires s.len() > 0
{
    return &s[0];
}
spec fn same<U>(x: U) U {
    return x;
}
fn first(xs: []u32) u32
    requires xs.len() > 0
    ensures |r| same(xs.view()) == xs.view() && same::<u32>(r) == xs[0]
{
    ghost let s: Seq<u32> = xs.view();
    assert *head(&s) == xs[0] by {};
    grows_pos(xs.len() as int);
    return xs[0];
}
fn main() i32 {
    let mut s = String::new();
    greet(&mut s);
    put(&mut s);
    let mut a: [u32; 3] = [1, 2, 3];
    fill(&mut a[0..3]);
    let b: [u32; 2] = [9, 8];
    return s.len() as i32 + a[1] as i32 + first(b) as i32;
}
)",
        14,
    );
    b.add(
        "the laws of finite maps",
        M"(import std::spec::dict as *;
lemma get_put(d: Dict<u32, u64>, k: u32, j: u32, v: u64)
    requires j != k && d.has(j)
    ensures d.insert(k, v).get(k) == v && d.insert(k, v).get(j) == d.get(j)
    ensures d.insert(k, v).has(j) && !d.remove(k).has(k) && !Dict::<u32, u64>::empty().has(k)
{}
lemma put_twice(d: Dict<u32, u64>, k: u32, j: u32, v: u64, w: u64)
    requires j != k
    ensures d.insert(k, v).insert(k, w) == d.insert(k, w)
    ensures d.insert(k, v).insert(j, w) == d.insert(j, w).insert(k, v)
{}
lemma put_remove(d: Dict<u32, u64>, k: u32, v: u64)
    requires !d.has(k)
    ensures d.insert(k, v).remove(k) == d
{}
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
lemma equiv_keys_share_slot(d: Dict<ModKey, u64>, k1: ModKey, k2: ModKey, v: u64, w: u64)
    requires ModKey::equiv(&k1, &k2)
    ensures d.insert(k1, v).has(k2) && d.insert(k1, v).get(k2) == v
    ensures d.insert(k1, v).insert(k2, w) == d.insert(k1, w)
    ensures d.insert(k1, v).remove(k2) == d.remove(k1)
{}
fn main() i32 {
    return 3;
}
)",
        3,
    );
}

// Ghost code no build runs: spec functions and their definitions, lemmas by induction, `assert .. by`,
// `int` and `nat`, and std::spec.
fn ghost_proofs(b: &mut h::ExitBatch) {
    // A definition's variant result names its tag and payload; bits a mask or a constant fixes give a bit
    // count; a wide integer's `as` of a built-in integer is its low 64 bits; a loop of a function a task
    // reaches, cut into chunks, still runs as often as its trip count in a definition.
    b.add(
        "variant results, known bits, wide narrowing and a task's loop in ghost code",
        M"(import std::parallel::runtime as runtime;
const fn below(x: u8) Option<u8> {
    if x > 3 {
        return Some(x - 3);
    }
    return None;
}
lemma variant_value(x: u8)
    ensures below(x).is_none() == (x <= 3)
    ensures x <= 3 || below(x).unwrap() == x - 3
{}
lemma known_bits(x: u32)
    ensures (x & 0xFF | 0x100).leading_zeros() == 23 && (x | 1).trailing_zeros() == 0
    ensures (x << 4 | 8).trailing_zeros() == 3 && (x & 0xF0F0 | 0x0F0F).count_ones() >= 8
{}
lemma narrow(x: u64, y: u64)
    ensures (x as u128) as u64 == x && ((x as u128) << 64usize | y) as u64 == y
{}
const fn five(v: u64) u64 {
    let mut s: u64 = 0;
    for _ in 0..5 {
        s += 1;
    }
    return s + v - v;
}
lemma five_is(v: u64)
    requires v < 100
    ensures five(v) == 5
{}
fn work(x: u32) {
    let _ = five(x);
}
fn spawn_work() {
    launch || {
        work(3);
    };
    runtime::shutdown();
}
fn main(args: Vector<str>) i32 {
    // A task reaches `work`; none runs (wasm has one thread).
    if args.len() > 9 {
        spawn_work();
    }
    return below(45).unwrap() as i32;
}
)",
        42,
    );
    // A sequence's equality from a callee met no read of an array view's element (a read of the array's
    // member), two instances of one layout had two sizes, and a write to a header lost every member of the
    // larger struct around it.
    b.add(
        "array view reads after a callee's ensures, sizes of one layout, and a header write's frame",
        M"(import std::spec::seq as *;
struct E {
    bits: usize,
}
struct EG<A> {
    bits: usize,
}
struct L<K> {
    len: u16,
    keys: [K; 3],
}
struct I<K, A> {
    @ordered
    data: L<K>,
    edges: [EG<A>; 4],
}
struct IE {
    @ordered
    data: L<u32>,
    edges: [E; 4],
}
spec fn es(n: *mut L<u32>) Seq<E> {
    let v: []E = unsafe (*(n as *mut IE)).edges;
    return v.view();
}
spec fn eg<K>(n: *mut L<K>) Seq<EG<u8>> {
    let v: []EG<u8> = unsafe (*(n as *mut I<K, u8>)).edges;
    return v.view();
}
fn take(n: *mut L<u32>, i: usize) E
    requires i < 4
    ensures |r| r == old(es(n))[i as int]
    ensures es(n) == old(es(n)).update(i as int, E { bits: 0 })
{
    let e = unsafe (*(n as *mut IE)).edges[i];
    unsafe (*(n as *mut IE)).edges[i] = E { bits: 0 };
    return e;
}
fn put(n: *mut L<u32>, i: usize, e: E)
    requires i < 4
    ensures es(n) == old(es(n)).update(i as int, e)
{
    unsafe (*(n as *mut IE)).edges[i] = e;
}
fn set_len<K>(n: *mut L<K>, v: u16)
    ensures unsafe (*n).len == v
{
    unsafe (*n).len = v;
}
fn shift(n: *mut L<u32>, i: usize) u32
    requires i < 3
{
    let e = take(n, i);
    put(n, i + 1, e);
    assert es(n)[i as int] == (E { bits: 0 }) by {};
    return unsafe (*(n as *mut IE)).edges[i].bits as u32;
}
fn apart<K, A>(p: *mut L<K>, q: *mut L<K>)
    requires p != q && Global::owns(p as *mut void, sizeof(I<K, A>), alignof(I<K, A>))
    requires Global::owns(q as *mut void, sizeof(I<K, A>), alignof(I<K, A>))
{
    ghost let s0 = eg::<K>(q);
    set_len::<K>(p, 3);
    assert eg::<K>(q) == s0 by {};
}
fn main() i32 {
    let mut a = IE { data: L::<u32> { len: 0, keys: [0, 0, 0] }, edges: [E { bits: 5 }, E { bits: 6 }, E { bits: 7 }, E { bits: 8 }] };
    let p = &mut a.data as *mut L<u32>;
    return shift(p, 1) as i32 + a.edges[2].bits as i32;
}
)",
        6,
    );
    // Proof-only heap-framing, quantified-claim, and generic-spec regressions combined in one program.
    b.add(
        "quantified heap framing, restated index-dependent claims, spares, and generic spec arguments",
        M"(import std::spec::seq as *;
// Raw write frame over held blocks and call frame at a pointer a place holds.
struct N1 {
    a: i32,
    b: i32,
}
struct H1 {
    ghost ps: Seq<*mut N1>,
    ghost as_: Seq<i32>,
}
spec fn held1(p: *mut N1) bool {
    return Global::owns(p as *mut void, sizeof(N1), alignof(N1));
}
fn bump1(p: *mut N1)
    requires held1(p)
    ensures held1(p) && unsafe (*p).b == 1
{
    unsafe (*p).b = 1;
}
fn write_one(h: &mut H1, p: *mut N1, g: usize)
    requires (g as int) < h.ps.len() && h.as_.len() == h.ps.len() && p == h.ps[g as int]
    requires forall i in 0..h.ps.len() { held1(h.ps[i]) }
    requires forall i in 0..h.ps.len() { i == g as int || h.ps[i] != p }
    requires forall i in 0..h.ps.len() { unsafe (*h.ps[i]).a == h.as_[i] }
{
    unsafe (*p).a = 7;
    assert forall i in 0..h.ps.len() { i == g as int || unsafe (*h.ps[i]).a == h.as_[i] } by {};
}
fn call_one(ps: []*mut N1, g: usize, j: usize) i32
    requires g < ps.len && j < ps.len && g != j && ps[g] != ps[j]
    requires forall i in 0..ps.len { held1(ps[i]) }
    requires unsafe (*ps[j]).a == 5
{
    bump1(ps[g]);
    assert unsafe (*ps[j]).a == 5 by {};
    return unsafe (*ps[j]).a + unsafe (*ps[g]).b;
}

// Quantified fact over memory after a write elsewhere, at a point and for every index.
struct E2<A> {
    bits: usize,
}
struct L2 {
    len: u16,
    parent: *mut L2,
    edges: [E2<u8>; 4],
}
spec fn held2(p: *mut L2) bool {
    return Global::owns(p, sizeof(L2), alignof(L2));
}
spec fn em2(n: *mut L2, es: Seq<usize>) bool
    requires held2(n)
{
    let v: []E2<u8> = unsafe (*n).edges;
    return es.len() <= v.view().len() && forall e in 0..es.len() { v.view()[e].bits == es[e] };
}
spec fn nm2(n: *mut L2, h: int, par: *mut L2, es: Seq<usize>) bool {
    if h < 0 || !held2(n) {
        return false;
    }
    return unsafe (*n).parent == par && (h == 0 || em2(n, es));
}
spec fn body2(ns: Seq<*mut L2>, ess: Seq<Seq<usize>>, i: int) bool {
    if i < 0 || i >= ns.len() || i >= ess.len() {
        return false;
    }
    let n = ns[i];
    return nm2(n, 1, unsafe (*n).parent, ess[i]);
}
struct W2 {
    ghost ns: Seq<*mut L2>,
    ghost ess: Seq<Seq<usize>>,
}
fn setl2(c: *mut L2, x: u16)
    ensures unsafe (*c).len == x
{
    unsafe (*c).len = x;
}
fn one2(w: &W2, c: *mut L2, y: usize)
    requires (y as int) < w.ns.len() && held2(c) && c != w.ns[y as int]
    requires forall i in 0..w.ns.len() { body2(w.ns, w.ess, i) }
{
    setl2(c, 1);
    assert body2(w.ns, w.ess, y as int) by {};
}
fn every2(w: &W2, c: *mut L2, x: usize)
    requires (x as int) < w.ns.len() && c == w.ns[x as int]
    requires forall i in 0..w.ns.len() { i == x as int || w.ns[i] != c }
    requires forall i in 0..w.ns.len() { body2(w.ns, w.ess, i) }
{
    setl2(c, 1);
    assert forall i in 0..w.ns.len() { i == x as int || body2(w.ns, w.ess, i) } by {};
}

// Struct with a pointer member as a spec argument, and blocks a quantified claim lends and gives back.
struct L3 {
    len: u16,
    parent: *mut L3,
    keys: [u32; 3],
    ghost gi: int,
}
struct W3 {
    ghost ns: Seq<*mut L3>,
    ghost ls: Seq<int>,
}
spec fn hdr3(d: L3, n: int) bool {
    return (d.len as int) == n;
}
spec fn body3(w: &W3, i: int) bool {
    if i < 0 || i >= w.ns.len() || i >= w.ls.len() {
        return false;
    }
    let n = w.ns[i];
    return Global::owns(n, sizeof(L3), alignof(L3)) && unsafe (*n).gi == i && hdr3(unsafe *n, w.ls[i]);
}
fn one3(w: W3, y: usize)
    requires (y as int) < w.ns.len() && body3(&w, y as int)
{
    assert hdr3(unsafe *w.ns[y as int], w.ls[y as int]) by {};
}
fn keep3(w: W3)
    requires forall i in 0..w.ns.len() { body3(&w, i) }
    ensures forall i in 0..w.ns.len() { body3(&w, i) }
{}
fn setl3(c: *mut L3, x: u16)
    ensures unsafe (*c).len == x
{
    unsafe (*c).len = x;
}
fn others3(w: W3, c: *mut L3, x: usize)
    requires (x as int) < w.ns.len() && c == w.ns[x as int]
    requires forall i in 0..w.ns.len() { body3(&w, i) }
    ensures forall i in 0..w.ns.len() { i == x as int || body3(&w, i) }
{
    setl3(c, 1);
}

// Quantified claims of index-dependent sizes restated by a lemma.
pub struct M4 {
    ghost ns: Seq<*mut u64>,
    ghost vs: Seq<u64>,
    ghost hs: Seq<int>,
}
pub spec fn held4(m: &M4, i: int) bool {
    return 0 <= i && i < m.ns.len() && i < m.hs.len() && Global::owns(m.ns[i], if m.hs[i] == 0 { 8 } else { 16 }, 8);
}
pub spec fn p4(m: &M4, i: int) bool {
    return held4(m, i) && i < m.vs.len() && unsafe *m.ns[i] == m.vs[i];
}
pub spec fn q4(m: &M4, i: int) bool {
    return held4(m, i) && i < m.vs.len() && unsafe *m.ns[i] <= m.vs[i];
}
pub lemma weaken4(m: &M4)
    requires forall i in 0..m.ns.len() { p4(m, i) }
    ensures forall i in 0..m.ns.len() { q4(m, i) }
{
    assert forall i in 0..m.ns.len() { p4(m, i) && q4(m, i) } by {};
}

// Claim kept across a write to another block and a call that writes it.
pub struct S5 {
    x: u32,
}
pub spec fn val_ok5(p: *mut S5) bool {
    return Global::owns(p, sizeof(S5), alignof(S5)) && unsafe (*p).x == 1;
}
pub fn set5(q: *mut S5)
    requires Global::owns(q, sizeof(S5), alignof(S5))
    ensures Global::owns(q, sizeof(S5), alignof(S5))
{
    unsafe (*q).x = 2;
}
pub fn f5(p: *mut S5, q: *mut S5)
    requires val_ok5(p) && Global::owns(q, sizeof(S5), alignof(S5))
    ensures val_ok5(p) && Global::owns(q, sizeof(S5), alignof(S5))
{
    unsafe (*q).x = 2;
    assert val_ok5(p) by {};
    set5(q);
}

// Block beside a quantified claim, and one quantified claim from call to call.
struct L6 {
    len: u16,
    ghost gi: int,
}
struct W6 {
    ghost ns: Seq<*mut L6>,
}
spec fn ok6(w: &W6, i: int) bool {
    if i < 0 || i >= w.ns.len() {
        return false;
    }
    let n = w.ns[i];
    return Global::owns(n, sizeof(L6), alignof(L6)) && unsafe (*n).gi == i;
}
fn spare6(w: W6, pr: *mut L6)
    requires Global::owns(pr, sizeof(L6), alignof(L6)) && forall i in 0..w.ns.len() { w.ns[i] != pr }
    requires forall i in 0..w.ns.len() { ok6(&w, i) }
    ensures Global::owns(pr, sizeof(L6), alignof(L6)) && unsafe (*pr).gi == w.ns.len()
    ensures forall i in 0..w.ns.len() { ok6(&w, i) }
{
    ghost unsafe (*pr).gi = w.ns.len();
}
fn chain6(w: W6)
    requires forall i in 0..w.ns.len() { ok6(&w, i) }
    ensures forall i in 0..w.ns.len() { ok6(&w, i) }
{
    keep6(w);
    keep6(w);
}
fn keep6(w: W6)
    requires forall i in 0..w.ns.len() { ok6(&w, i) }
    ensures forall i in 0..w.ns.len() { ok6(&w, i) }
{}

// Spec function over a value of a type parameter.
spec fn grows<K>(s: Seq<K>, t: Seq<K>, k: K) bool {
    return t == s.push(k);
}
lemma grown<K>(s: Seq<K>, t: Seq<K>, k: K)
    requires grows::<K>(s, t, k)
    ensures t.len() == s.len() + 1
{}
lemma grown_twice<K>(s: Seq<K>, t: Seq<K>, k: K)
    requires grows::<K>(s, t, k)
    ensures t.len() == s.len() + 1
{
    grown::<K>(s, t, k);
}

fn main() i32 {
    return 6;
}
)",
        6,
    );
    // A load of a struct and of its first member at one pointer were two values: a write into the larger
    // struct lost the header. Two struct values compared whole met no fact of their members.
    b.add(
        "a header after a write into its larger struct, and views of struct elements",
        M"(import std::spec::seq as *;
struct L {
    len: u16,
    keys: [u32; 3],
}
struct E {
    bits: usize,
}
struct I {
    @ordered
    data: L,
    edges: [E; 4],
}
spec fn es(n: *mut L) Seq<E> {
    let v: []E = unsafe (*(n as *mut I)).edges;
    return v.view();
}
fn put(n: *mut L, i: usize, e: E)
    requires i < 4
    ensures unsafe (*n).len == old(unsafe (*n).len) && es(n) == old(es(n)).update(i as int, e)
{
    unsafe (*(n as *mut I)).edges[i] = e;
}
fn same(n: *mut L) bool
    ensures |r| r
{
    return unsafe (*n).len == unsafe (*(n as *mut I)).data.len;
}
lemma upd_of(s0: Seq<E>, w: Seq<E>, i: int, e: E)
    requires 0 <= i && i < s0.len() && w.len() == s0.len() && w[i] == e
    requires forall j in 0..s0.len() { j == i || w[j] == s0[j] }
    ensures w == s0.update(i, e)
{}
fn main() i32 {
    let mut a = I { data: L { len: 5, keys: [0, 0, 0] }, edges: [E { bits: 0 }, E { bits: 0 }, E { bits: 0 }, E { bits: 0 }] };
    let p = &mut a.data as *mut L;
    put(p, 2, E { bits: 9 });
    let one = if same(p) {
        1
    } else {
        0
    };
    return unsafe (*p).len as i32 + one;
}
)",
        6,
    );
    // The lemma call is a statement of the assert's own site: the build counted its blocks twice and the
    // inliner's size of `f` underflowed.
    b.add(
        "a lemma call inside an 'assert .. by' block",
        M"(lemma pos(x: u32)
    requires x > 0
    ensures x >= 1
{}
fn f(x: u32) u32
    requires x > 0
    ensures |r| r >= 1
{
    assert x >= 1 by {
        pos(x);
    };
    return x;
}
fn main() i32 {
    return f(3) as i32;
}
)",
        3,
    );
    b.add(
        "a spec function, a lemma by induction and a loop invariant over int",
        M"(spec fn sum_spec(xs: []u32, n: usize) int
    requires n <= xs.len()
    decreases n
{
    return if n == 0 {
        0
    } else {
        sum_spec(xs, n - 1) + xs[n - 1] as int
    };
}
lemma sum_bound(xs: []u32, n: usize)
    requires n <= xs.len()
    ensures sum_spec(xs, n) <= n as int * 4294967295
    decreases n
{
    if n > 0 {
        sum_bound(xs, n - 1);
    }
}
fn sum(xs: []u32) u64
    requires xs.len() <= 1000
    ensures |r| r as int == sum_spec(xs, xs.len())
{
    let mut acc: u64 = 0;
    for i in 0..xs.len()
        invariant acc as int == sum_spec(xs, i)
    {
        sum_bound(xs, i + 1);
        acc += xs[i];
    }
    return acc;
}
fn main() i32 {
    let v: [u32; 3] = [4, 5, 6];
    return sum(v) as i32;
}
)",
        15,
    );
    b.add(
        "assert by, calls over constants and nat",
        M"(spec fn pow2(n: nat) nat
    decreases n
{
    return if n == 0 {
        1
    } else {
        2 * pow2(n - 1)
    };
}
spec fn pred(n: nat) nat
    requires n > 0
{
    return n - 1;
}
lemma pred_less(n: nat)
    requires n > 0
    ensures pred(n) < n
{
}
fn halve(x: u32) u32
    ensures |r| r as int * 2 <= x as int
{
    assert pow2(5) == 32 by {};
    pred_less(x as nat + 1);
    return x / 2;
}
fn main() i32 {
    return halve(9) as i32;
}
)",
        4,
    );
    b.add(
        "std::spec from a function",
        M"(import std::spec::arith as *;
fn mulmod(a: u32, b: u32, m: u32) u32
    requires m > 0
    ensures |r| r as int == a as int * (b as int) % (m as int)
{
    mod_mul(a as int, b as int, m as int);
    return (a as u64 * b as u64 % m as u64) as u32;
}
fn shifted(x: u32) u64
    ensures |r| r as int == x as int * pow2(8)
{
    return x as u64 << 8;
}
fn main() i32 {
    return mulmod(3, 5, 7) as i32 + (shifted(1) >> 4) as i32;
}
)",
        17,
    );
}

// `@prove_exhaustive`: the first input whose run fails, reported where it fails, and the functions
// whose inputs cannot run.
@test
fn exhaustive_failures_are_reported() {
    let mut b = cli::Batch::new("", "fn main() i32 {\n    return 0;\n}\n");
    b.add_at(
        "an ensures over a table",
        "const S: [u8; 4] = [2, 0, 3, 1];\n@prove_exhaustive\nfn inv(x: u8) requires x < 4 ensures S[S[x as usize] as usize] == x {}\n",
        "this 'ensures' clause does not hold",
        "3:38",
    );
    b.add_at(
        "a loop invariant",
        "@prove_exhaustive\nfn sum(n: u8) u32 {\n    let mut s: u32 = 0;\n    let mut i: u8 = 0;\n    while i < n invariant s <= 1000 {\n        s += i;\n        i += 1;\n    }\n    return s;\n}\n",
        "this 'invariant' does not hold",
        "5:27",
    );
    b.add_at(
        "a looped ensures failure after requires and ghost code",
        "@prove_exhaustive\nfn loop_bad(x: u8) u32\n    requires x >= 2 && x < 20\n    ensures |r| r < 100\n{\n    ghost let _g: int = x as int;\n    let mut s: u32 = 0;\n    let mut i: u32 = 0;\n    while i < x as u32 {\n        s += i;\n        i += 1;\n    }\n    return s;\n}\n",
        "this 'ensures' clause does not hold",
        "4:17",
    );
    b.add_at(
        "a callee's requires",
        "fn half(x: u8) u8 requires x % 2 == 0 { return x / 2; }\n@prove_exhaustive\nfn calls(x: u8) u8 { return half(x); }\n",
        "the 'requires' of 'half' does not hold at this call",
        "3:29",
    );
    b.add_at(
        "an overflow",
        "@prove_exhaustive\nfn add1(x: u8) u8 { return x + 1; }\n",
        "undefined behavior for some arguments: arithmetic overflow",
        "2:28",
    );
    b.add_at(
        "an overflow in a callee",
        "fn inner(x: u8) u8 { return x * 2; }\n@prove_exhaustive\nfn outer(x: u8) u8 { return inner(x); }\n",
        "undefined behavior for some arguments: arithmetic overflow (in inner)",
        "3:29",
    );
    b.add_at(
        "an index past the end",
        "@prove_exhaustive\nfn idx(i: u8) u8 {\n    let t: [u8; 10] = [0; 10];\n    return t[i as usize];\n}\n",
        "undefined behavior for some arguments: index out of bounds",
        "4:12",
    );
    b.add_at(
        "a division by zero",
        "@prove_exhaustive\nfn dv(x: u8, y: u8) u8 requires x < 4 { return x / y; }\n",
        "undefined behavior for some arguments: division by zero",
        "2:48",
    );
    b.add_at(
        "a panic",
        "@prove_exhaustive\nfn pan(x: u8) u8 {\n    if x == 77 {\n        panic(\"no\");\n    }\n    return x;\n}\n",
        "this statement panics for some arguments: no\n",
        "4:9",
    );
    b.add_at(
        "an assertion",
        "@prove_exhaustive\nfn asrt(x: i8) i8 {\n    assert(x != -3, \"x\");\n    return x;\n}\n",
        "this assertion fails",
        "3:12",
    );
    b.add_at(
        "a callee's ensures",
        "fn g(x: u8) u8 ensures |r| r < 200 { return x; }\n@prove_exhaustive\nfn h(x: u8) u8 { return g(x); }\n",
        "the 'ensures' of 'g' does not hold in this call",
        "3:25",
    );
    b.add_at(
        "a run that does not end",
        "@prove_exhaustive\nfn spin(x: u8) u8 {\n    let mut y = x;\n    while y != 3 {\n        y = y;\n    }\n    return y;\n}\n",
        "cannot prove that this function ends: its evaluation takes more than 262144 steps",
        "2:4",
    );
    b.add_at(
        "a generic function",
        "@prove_exhaustive\nfn gen<T>(x: T) T { return x; }\n",
        "'@prove_exhaustive' cannot evaluate a generic function",
        "2:4",
    );
    b.add_at(
        "a measure",
        "@prove_exhaustive\nfn dec(x: u8) u8 decreases x { return x; }\n",
        "a '@prove_exhaustive' function takes no 'decreases' measure",
        "2:28",
    );
    b.add_at(
        "a parameter without a small set of values",
        "@prove_exhaustive\nfn strp(s: str) usize { return s.len(); }\n",
        "'@prove_exhaustive' cannot enumerate the values of parameter 's'",
        "2:9",
    );
    b.add_at(
        "too many inputs",
        "@prove_exhaustive\nfn two(x: u16, y: u8) u16 { return x + y; }\n",
        "'x' takes 65536 values, 'y' takes 256 values",
        "2:4",
    );
    b.add_at(
        "a call the evaluator cannot run",
        "import stdlib;\n@prove_exhaustive\nfn env(x: u8) u8 {\n    let p = stdlib::getenv(\"HOME\");\n    return x + (p == null) as u8;\n}\n",
        "'@prove_exhaustive' cannot evaluate this at compile time",
        "4:13",
    );
    b.add_at(
        "a contract that calls a function that is not a const fn",
        "fn big(x: u8) bool { return x > 3; }\n@prove_exhaustive\nfn f(x: u8) u8 requires big(x) { return x; }\n",
        "a contract must only compute its condition",
        "3:25",
    );
    b.add_at(
        "a function with a requires used as a value",
        "fn half(x: u8) u8 requires x % 2 == 0 { return x / 2; }\n@prove_exhaustive\nfn v(x: u8) u8 {\n    let f = half;\n    return x;\n}\n",
        "a function with a 'requires' clause cannot be used as a value",
        "4:13",
    );
    b.add_at(
        "an enum's conformance weaker than its interface",
        "interface Area {\n    fn area(self: &Self, k: u8) u8 requires k < 10 ensures |r| r < 100;\n}\nenum Kind {\n    A,\n}\nextend Kind as Area {\n    @prove_exhaustive\n    fn area(self: &Self, k: u8) u8 requires k < 12 ensures |r| r < 133 { return k * 12; }\n}\n",
        "cannot prove the interface's 'ensures' at this return",
        "9:74",
    );
    // A run holds what the program computes on every target, or it refuses: `nat` stays at least 0, `int`
    // holds an `u64` past `i64::MAX`, a comparison reads each operand at its own type, and the runs never
    // read a NaN's bits, call a C function that rounds per library, compute floats under fast-math or
    // give two references one object.
    b.add(
        "a nat below 0",
        "@prove_exhaustive\nlemma bad(x: u8) requires x == 1 ensures ((x as int) - 5) as nat < 0 {}\n",
        "a nat below 0",
    );
    b.add(
        "an u64 past i64::MAX as an int",
        "@prove_exhaustive\nlemma neg(x: u64) requires x == 18446744073709551615 ensures x as int < 0 {}\n",
        "'@prove_exhaustive' cannot evaluate this at compile time",
    );
    b.add(
        "an unsigned operand below a wider signed one",
        "@prove_exhaustive\nfn lt(x: u8) bool requires x == 0 ensures |r| r { return (x as u32) < (x as i64) - 1; }\n",
        "this 'ensures' clause does not hold",
    );
    b.add(
        "the bits of a NaN",
        "@prove_exhaustive\nfn f(x: u8) f64 requires x == 0 ensures |r| r.to_bits() == 0x7FF8000000000000 {\n    let z = x as f64;\n    return z / z;\n}\n",
        "'@prove_exhaustive' cannot evaluate this at compile time",
    );
    // The wasm target's `sin` is std's own code (`std/rt/libm.spc`), which the run evaluates.
    if !h::target_lane() {
        b.add(
            "a sine",
            "@prove_exhaustive\nfn f(x: u8) f64 requires x == 0 ensures |r| r.to_bits() == 4596071417487880053 {\n    return (0.1928f64 + x as f64).sin();\n}\n",
            "'@prove_exhaustive' cannot evaluate this at compile time",
        );
    }
    b.add(
        "two references compared",
        "@prove_exhaustive\nfn same(a: &bool, b: &bool) bool ensures |r| !r {\n    return (a as *const bool) == (b as *const bool);\n}\n",
        "'@prove_exhaustive' cannot evaluate this at compile time",
    );
    h::expect_build_errs(b);
    let fm = h::diff_build(
        "@prove_exhaustive\nfn f(x: u8) f64 requires x == 1 ensures |r| r.to_bits() == 0 {\n    let a = x as f64 * 0.1;\n    let p: f64 = 0.010000000000000002;\n    return a * a - p;\n}\nfn main() i32 {\n    return 0;\n}\n",
        ["-ffast-math"],
    );
    assert(
        !fm.built && cli::diag_has(&fm.diag, "'@prove_exhaustive' cannot evaluate this at compile time"),
        "a float product under fast-math",
    );
}

// A build checks no contract at run time unless `-fcontract-checks` asks: with the proofs skipped,
// a false `ensures` returns its value in one build and traps in the other.
@test
fn contract_checks_run_on_request() {
    let src = "fn f(x: u32) u32 ensures |r| r > x { return x; }\nfn main() i32 { return f(3) as i32; }\n";
    let plain = h::diff_build(src, ["-fno-prove"]);
    assert(plain.built, "a build without proofs accepts a false contract");
    assert_eq(h::diff_run(&plain, "").exit, 3);
    // One build with `-fno-prove -fcontract-checks` tests ensures traps, `panics if` (no check),
    // quantifiers, and `old` via argument count dispatch.
    let checked = h::diff_build(
        M"(fn bad_ensures(x: u32) u32 ensures |r| r > x {
    return x;
}
fn pan(x: u32) u32 panics if x > 3 {
    return x;
}
fn get(xs: []u32, i: usize) u32
    requires i < xs.len()
    requires forall k in 0..xs.len() { xs[k] > 0 }
    requires exists k in 0..=i { xs[k] == 1 }
{
    return xs[i];
}
fn bump(x: &mut u32)
    requires *x < 100
    ensures *x == old(*x) + 1
{
    *x += 2;
}
fn main(args: Vector<str>) i32 {
    let a: [u32; 3] = [1, 2, 3];
    let b: [u32; 3] = [5, 0, 3];
    let mut x: u32 = 5;
    if args.len() > 4 {
        return bad_ensures(3) as i32;
    }
    if args.len() > 3 {
        return pan(5) as i32;
    }
    if args.len() > 2 {
        return get(b, 2) as i32;
    }
    if args.len() > 1 {
        bump(&mut x);
    }
    return get(a, 2) as i32 + x as i32;
}
)",
        ["-fno-prove", "-fcontract-checks"],
    );
    assert(checked.built, "a build with checks accepts quantifiers, old, panics if, and unproved ensures");
    assert_eq(h::diff_run(&checked, "").exit, 8);
    let orun = h::diff_run(&checked, "x");
    assert(orun.exit != 0 && orun.err.contains("assertion failed: `ensures *x == old(*x) + 1`"), "the old check traps");
    let qr = h::diff_run(&checked, "x y");
    assert(
        qr.exit != 0 && qr.err.contains("assertion failed: `requires forall k in 0..xs.len() { xs[k] > 0 }`"),
        "the forall check traps",
    );
    assert_eq(h::diff_run(&checked, "x y z").exit, 5);
    let r = h::diff_run(&checked, "x y z w");
    assert(r.exit != 0 && r.err.contains("assertion failed: `ensures |r| r > x`"), "the ensures check traps");
    // Clauses that cannot run as checks (`int`/`nat`, spec calls, non-Eq equality, non-Copy `old`).
    let mut b = cli::Batch::new("", "");
    b.flags = String::from_str("-fcontract-checks");
    b.add(
        "a conversion into int",
        "fn f(x: u32) u32 requires x as int < 10 { return x; }\nfn main() i32 { return f(1) as i32; }\n",
        "this contract converts into 'int' or 'nat'",
    );
    b.add(
        "a spec function's call",
        "spec fn s(x: u32) u32 { return x; }\nfn f(x: u32) u32 requires s(x) < 10 { return x; }\nfn main() i32 { return f(1) as i32; }\n",
        "this contract calls a spec function",
    );
    b.add(
        "a sequence's equality",
        "import std::spec::seq as *;\nfn f(v: &mut Vector<u32>, x: u32) ensures v.view() == old(v.view()).push(x) { v.push(x); }\nfn main() i32 { let mut v = Vector::<u32>::new(); f(&mut v, 1); return 0; }\n",
        "this contract compares values of a type without 'eq'",
    );
    b.add(
        "an old value that is not Copy in a run clause",
        "struct P {\n    x: u32,\n    v: Vector<u8>,\n}\nfn c(p: &mut P) requires p.x < 100 ensures p.x == old(*p).x + 1 { p.x += 1; }\nfn main() i32 { let mut p = P { x: 1, v: Vector::<u8>::new() }; c(&mut p); return 0; }\n",
        "'old' in a clause '-fcontract-checks' runs copies its value: 'P' is not 'Copy'",
    );
    h::expect_build_errs(b);
}

// The proof record of a build tree: a later build takes the proofs of each unchanged module from it,
// an edit of a module proves it and its importers again, and a failed proof is never recorded. The
// records every build tree shares give a new project std's proofs, and a budget outside the default is
// part of the key. A cache of its own: the suite's holds other tests' records.
@test
fn proofs_are_recorded_per_module() {
    let p = cli::proj_new();
    let cache = format("{}/cache", p.dir());
    let _env = cli::set_env("SC_CACHE_DIR", &cache);
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/lib.spc", "pub fn inc(x: u32) u32 requires x < 100 ensures |r| r == x + 1 { return x + 1; }\n");
    p.mkfile(
        "src/main.spc",
        "import lib;\nfn twice(x: u32) u32 requires x < 50 ensures |r| r == x + 2 { return lib::inc(lib::inc(x)); }\nfn main() i32 { return twice(3) as i32; }\n",
    );
    let root = p.dir();
    let first = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build");
    assert(first.ok() && first.out_has(", 0 from the proof record"), "the first build proves every module");
    // Another project's tree with an edited root: it proves the root alone; the unchanged `lib` and std
    // take their proofs from the records every tree shares.
    let q = cli::proj_new();
    q.mkfile("build.toml", "bin = \"other\"\nroot = \"src/main.spc\"\n");
    q.mkfile("src/lib.spc", "pub fn inc(x: u32) u32 requires x < 100 ensures |r| r == x + 1 { return x + 1; }\n");
    q.mkfile(
        "src/main.spc",
        "import lib;\nfn twice(x: u32) u32 requires x < 50 ensures |r| r == x + 2 { return lib::inc(lib::inc(x)); }\nfn main() i32 { return twice(4) as i32; }\n",
    );
    let other = cli::superc_env_in(q.dir(), "SC_CEMIT_STATS", "1", "build");
    assert(
        other.ok() && other.out_has("prove: 1 to prove"),
        "a new project takes the unchanged modules' proofs from the shared records",
    );
    // A comment-only edit hits the AST-normalized canonical proof record (0 modules re-proved).
    p.mkfile(
        "src/main.spc",
        "import lib;\n// twice\nfn twice(x: u32) u32 requires x < 50 ensures |r| r == x + 2 { return lib::inc(lib::inc(x)); }\nfn main() i32 { return twice(3) as i32; }\n",
    );
    let comment_only = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build");
    assert(
        comment_only.ok() && comment_only.out_has("prove: 0 to prove"),
        "a comment-only edit hits the canonical proof record",
    );
    // A semantic edit to the root re-proves the root module alone; other modules stay cached.
    p.mkfile(
        "src/main.spc",
        "import lib;\n// twice\nfn twice(x: u32) u32 requires x < 50 ensures |r| r == x + 2 { return lib::inc(lib::inc(x)); }\nfn main() i32 { return twice(5) as i32; }\n",
    );
    let again = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build");
    assert(again.ok() && again.out_has("prove: 1 to prove"), "the other modules take their proofs from the record");
    // build.toml's `prove-steps` is part of the key of each module outside std: those prove again under
    // it, std does not, and the default's records hold once it is gone.
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\nprove-steps = 1\n");
    let starved = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build");
    assert(starved.exit != 0 && starved.out_has("prove: 2 to prove"), "the two modules outside std prove again");
    assert(starved.out_has("raise build.toml's 'prove-steps' (now 1)"), "1 step is too few");
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    let back = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build");
    assert(back.ok() && back.out_has("prove: 0 to prove"), "the default budget's records hold");
    p.mkfile(
        "src/lib.spc",
        "pub fn inc(x: u32) u32 requires x < 100 ensures |r| r == x + 1 || x == 7 { return x + 1; }\n",
    );
    let edited = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build");
    assert(edited.exit != 0 && edited.out_has("prove: 2 to prove"), "the edited module and its importer prove again");
    assert(edited.out_has("cannot prove this 'ensures' clause"), "the importer's proof fails on the weaker ensures");
    let still = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build");
    assert(still.exit != 0 && still.out_has("prove: 1 to prove"), "only the module whose proof failed proves again");
    assert(still.out_has("cannot prove this 'ensures' clause"), "a failed proof is not recorded");
}

// A `@prove_exhaustive` function's module depends on the functions its runs call, not on every module:
// an edit of another function's body proves its own module alone, an edit of a called one proves the
// caller's module again.
@test
fn exhaustive_proofs_record_what_they_run() {
    let p = cli::proj_new();
    let cache = format("{}/cache", p.dir());
    let _env = cli::set_env("SC_CACHE_DIR", &cache);
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/lib.spc", "pub fn sq(x: u8) u32 { return x as u32 * x as u32; }\n");
    p.mkfile("src/other.spc", "pub const K: i32 = 0;\npub fn id(x: u32) u32 { return x; }\n");
    p.mkfile(
        "src/main.spc",
        "import lib;\nimport other;\n@prove_exhaustive\nfn bound(x: u8) {\n    assert(lib::sq(x) <= 65025);\n}\nfn main() i32 { return other::K; }\n",
    );
    let root = p.dir();
    let first = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build");
    assert(first.ok() && first.out_has(", 0 from the proof record"), "the first build proves every module");
    p.mkfile("src/other.spc", "pub const K: i32 = 0;\npub fn id(x: u32) u32 { return x + 0; }\n");
    let other = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build");
    assert(other.ok() && other.out_has("prove: 1 to prove"), "a function the runs do not call proves its module alone");
    p.mkfile("src/lib.spc", "pub fn sq(x: u8) u32 { return x as u32 * x as u32 + 1; }\n");
    let called = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build");
    assert(
        called.exit != 0 && called.out_has("prove: 2 to prove"),
        "an edit of a called function proves the caller again",
    );
}

// A struct's invariant is a fact of each of its values in another module: a proof there uses it.
@test
fn invariants_hold_in_other_modules() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/counter.spc",
        "pub struct Counter\n    invariant self.n <= self.max\n{\n    n: u32,\n    max: u32,\n}\nextend Counter {\n    pub fn new(max: u32) Counter {\n        return Counter { n: 0, max: max };\n    }\n    pub spec fn count(self: &Counter) u32 {\n        return self.n;\n    }\n    pub spec fn limit(self: &Counter) u32 {\n        return self.max;\n    }\n}\n",
    );
    p.mkfile(
        "src/main.spc",
        "import counter as *;\nfn check(c: &Counter) ensures c.count() <= c.limit() {}\nfn wrong(c: &Counter) ensures c.count() < c.limit() {}\nfn main() i32 {\n    let c = Counter::new(3);\n    check(&c);\n    wrong(&c);\n    return 0;\n}\n",
    );
    let r = cli::superc_in(p.dir(), "build");
    assert(r.exit != 0 && r.out_has("main.spc:3:"), "the false ensures is reported");
    assert(!r.out_has("main.spc:2:"), "the invariant proves the true one");
}

// The diagnostics of a build's output: its error, location and note lines.
fn diags(out: str) String {
    let mut s = String::new();
    for line in out.lines() {
        if line.starts_with("error") || line.starts_with("-->") || line.trim_start().starts_with("= note") {
            s.push_str(line);
            s.push_str("\n");
        }
    }
    return s;
}

// The proofs run on several workers and report as one: the same diagnostics, in the same order.
@test
fn parallel_proofs_report_like_one() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/main.spc",
        cli::par_sized(
            "fn a(x: u32) u32 ensures |r| r > x { return x; }\nfn b(x: u32) u32 requires x < 9 { return x; }\nfn c(x: u8) bool ensures |r| r { return x != 4; }\nfn main() i32 { return (a(1) + b(20) + c(2) as u32) as i32; }\n",
        ).as_str(),
    );
    let root = p.dir();
    let one = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build --jobs=1");
    let many = cli::superc_env_in(root, "SC_CEMIT_STATS", format("1 {}", cli::NO_JOBSERVER).as_str(), "build --jobs=4");
    assert(one.exit != 0 && one.out_has("for example: x = 4"), "the serial build reports the failed proofs");
    assert(one.out_has(", 1 workers\n") && many.out_has(", 4 workers\n"), "the builds prove on one worker and on four");
    assert(many.exit != 0 && diags(one.text()) == diags(many.text()), "the parallel build reports the same text");
}

// `@prove_exhaustive` names the first failed input by its arguments, in parameter order, and reports
// the same on one worker as on four, whose parts of the inputs run in parallel.
@test
fn exhaustive_proofs_report_like_one() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/main.spc",
        cli::par_sized(
            M"(enum Color {
    Red,
    Blue,
}
extend Color {
    @prove_exhaustive
    fn code(self: &Self) u8
        ensures |r| r < 1
    {
        return *self as u8;
    }
}
@prove_exhaustive
fn choose(c: Color, b: bool) u8
    ensures |r| r != 7
{
    return if b && c == Color::Blue { 7 } else { 1 };
}
@prove_exhaustive
fn sum2(a: u8, b: u8) bool
    ensures |r| r
{
    return a as u32 + 2 * b as u32 <= 300;
}
const T: [u8; 299] = [1; 299];
@prove_exhaustive
fn look(i: usize) u8
    requires i < 300
{
    return T[i];
}
@prove_exhaustive
fn neg(x: i8) i8 {
    assert(x != -3, "x");
    return x;
}
@prove_exhaustive
fn spin(x: u8) u8 {
    let mut y = x;
    while y != 200 {
        y = y;
    }
    return y;
}
fn main() i32 {
    return 0;
}
)",
        ).as_str(),
    );
    let root = p.dir();
    let one = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build --jobs=1");
    let many = cli::superc_env_in(root, "SC_CEMIT_STATS", format("1 {}", cli::NO_JOBSERVER).as_str(), "build --jobs=4");
    assert(one.out_has("= note: for example: self = Color::Blue\n"), "an enum by reference names its variant");
    assert(one.out_has("= note: for example: c = Color::Blue, b = true\n"), "an enum and a bool");
    assert(one.out_has("= note: for example: a = 0, b = 151\n"), "the first parameter varies slowest");
    assert(one.out_has("= note: for example: i = 299\n"), "a usize runs over the range its requires gives");
    assert(one.out_has("= note: for example: x = -3\n"), "a signed value");
    assert(one.out_has("= note: for example: x = 0\n"), "the first run that does not end");
    assert(!one.out_has("unused function"), "a function proved by evaluation is used");
    assert(one.out_has(", 1 workers\n") && many.out_has(", 4 workers\n"), "the builds prove on one worker and on four");
    assert(many.exit != 0 && diags(one.text()) == diags(many.text()), "the parallel build reports the same text");
}

// Float proofs: IEEE 754 operations, conversions and the C library's exact functions, each a circuit of
// the value's bits.
fn float_proofs(b: &mut h::ExitBatch) {
    b.add(
        "a product's bounds and a saturating conversion",
        M"(fn scale(x: f32) i32
    requires x >= 0.0 && x <= 1.0
    ensures |r| r >= 0 && r <= 100
{
    return (x * 100.0) as i32;
}
fn main() i32 {
    return scale(0.42);
}
)",
        42,
    );
    b.add(
        "a square root's unchecked conversion",
        M"(fn root(n: u32) u32
    ensures |r| r <= 65536
{
    return unsafe (n as f64).sqrt().to_int_unchecked::<u32>();
}
fn main() i32 {
    return root(1764) as i32;
}
)",
        42,
    );
    b.add(
        "a NaN takes the branch whose comparison fails",
        M"(fn clamp01(x: f64) f64
    ensures |r| r >= 0.0 && r <= 1.0
{
    if !(x >= 0.0) {
        return 0.0;
    }
    if x > 1.0 {
        return 1.0;
    }
    return x;
}
fn main() i32 {
    return (clamp01(0.42) * 100.0 + 0.5) as i32;
}
)",
        42,
    );
    b.add(
        "a fused multiply-add, a rounding, a widening and back, a negation",
        M"(fn f(x: f64) f64
    requires x == 2.0
    ensures |r| r == 42.0
{
    return x.mul_add(20.0, 1.5).round();
}
fn wide(x: f32) f32
    ensures |r| r == x || x != x
{
    return (x as f64) as f32;
}
fn neg(x: f32) f32
    ensures |r| r.abs() == x.abs() || x != x
{
    return -x;
}
fn main() i32 {
    return f(2.0) as i32 + wide(0.0) as i32 + neg(0.0) as i32;
}
)",
        42,
    );
}

// Claims a SAT search over the circuits alone does not reach: the facts of rounded operations relate a
// result to its operands, to its kind's other results and to its operands' bounds; `Float<E, F, FAMILY>`
// (std's total order, the FINITE_ONLY family's saturation) proves as the built-in floats do.
fn float_relations(b: &mut h::ExitBatch) {
    b.add(
        "a sum grows with a nonnegative addend and keeps its operands' order",
        M"(fn grow(x: f32, y: f32) f32
    requires y >= 0.0 && x.is_finite() && y.is_finite()
    ensures |r| r >= x
{
    return x + y;
}
fn keep(x: f64, y: f64, z: f64) bool
    requires x <= y && x.is_finite() && y.is_finite() && !z.is_nan()
    ensures |r| r
{
    return x + z <= y + z;
}
fn main() i32 {
    return grow(40.0, 2.0) as i32 + keep(1.0, 2.0, 3.0) as i32 - 1;
}
)",
        42,
    );
    b.add(
        "a product by at least one, and a remainder below its divisor",
        M"(fn times(x: f64, y: f64) f64
    requires x >= 0.0 && y >= 1.0 && x.is_finite() && y.is_finite()
    ensures |r| r >= x
{
    return x * y;
}
fn rem(x: f32, y: f32) f32
    requires x.is_finite() && y.is_finite() && y != 0.0
    ensures |r| r.abs() < y.abs() && r.abs() <= x.abs()
{
    return x % y;
}
fn main() i32 {
    return times(20.0, 2.0) as i32 + rem(-7.5, 2.0) as i32 + 3;
}
)",
        42,
    );
    b.add(
        "a polynomial's bounds from its operands' intervals",
        M"(fn cubic(x: f64) f64
    requires x >= 0.0 && x <= 1.0
    ensures |r| r >= 0.0 && r <= 4.0
{
    return x * x * x + 2.0 * x * x + x;
}
fn main() i32 {
    return (cubic(1.0) * 10.0) as i32 + 2;
}
)",
        42,
    );
    b.add(
        "f16 in std's total order, and f8e4m3fn's saturating product",
        M"(fn lower(x: f16, y: f16) f16
    requires y <= f16::zero() && x.is_finite() && y.is_finite()
    ensures |r| r <= x || r.is_zero()
{
    return x + y;
}
fn square(x: f8e4m3fn) f8e4m3fn
    requires x.is_finite()
    ensures |r| r.is_finite()
{
    return x * x;
}
fn main() i32 {
    let a = lower(f16::from_f32(44.0), f16::from_f32(-2.0)).to_f32();
    let s = square(f8e4m3fn::from_f32(448.0)).to_f32();
    return a as i32 + (s - 448.0) as i32;
}
)",
        42,
    );
    b.add(
        "wide integer bit_length, limb, wrapping ops, T_CLZ, and float_bits proofs",
        M"(fn clz_and_bits(x: u32) usize
    ensures |r| r == 32
{
    let w = UInt::<32>::from_u64(x);
    return x.leading_zeros() + w.bit_length();
}
fn wide_limb_roundtrip(x: u64) u64
    ensures |r| r == x
{
    let mut w = UInt::<64>::zero();
    w.set_limb(0, x);
    let one = UInt::<64>::one();
    let q = w.wrapping_add(&one).wrapping_sub(&one);
    return q.limb(0);
}
fn float_bits_roundtrip(x: f32) bool
    requires !x.is_nan()
    ensures |r| r
{
    return f32_from_bits(f32_bits(x)) == x;
}
fn main() i32 {
    let a = clz_and_bits(12345);
    let b = wide_limb_roundtrip(10);
    if !float_bits_roundtrip(1.5) {
        return 1;
    }
    return a as i32 + b as i32;
}
)",
        42,
    );
    b.add(
        "soft-float bit equivalence and clamp/min/max/signum contracts",
        M"(fn my_e5m2_is_nan(x: f8e5m2) bool
    ensures |r| r == x.is_nan()
{
    let raw = x.to_raw().to_u64();
    let exp = raw >> 2 & 0x1F;
    let frac = raw & 3;
    return exp == 31 && frac != 0;
}
fn clamped_f16(x: f16) f16
    requires !x.is_nan()
    ensures |r| !r.is_nan()
{
    let lo = f16::from_f32(-1.0);
    let hi = f16::from_f32(1.0);
    return x.clamp(&lo, &hi);
}
fn main() i32 {
    if !my_e5m2_is_nan(f8e5m2::nan()) || my_e5m2_is_nan(f8e5m2::one()) {
        return 1;
    }
    let c = clamped_f16(f16::from_f32(5.0)).to_f32();
    let z = f16::neg_zero();
    let m = f16::zero().min(&z);
    if !m.is_negative() {
        return 2;
    }
    return c as i32 + 41;
}
)",
        42,
    );
    b.add(
        "const-expr generic arguments and wide integer returns in contracts",
        M"(struct Buf<const N: usize> {
    data: [u64; (N + 1) / 2],
}
extend<const N: usize> Buf<N> {
    fn half_len(self: &Buf<N>) usize
        requires N < usize::MAX
        ensures |r| r == (N + 1) / 2
    {
        return (N + 1) / 2;
    }
}
fn doubled_len<const M: usize>(x: &Buf<{M * 2}>) usize
    requires M >= 1 && M <= 1024
    ensures |r| r == M
{
    return x.half_len();
}
fn keep_slot0(v: u64, i: usize) u64
    requires i >= 1 && i < 4
    ensures |r| r == v
{
    let mut a: [u64; 4] = [0; 4];
    a[0] = v;
    a[i] = 99;
    return a[0];
}
fn wide_roundtrip(v: i64) u64
    ensures |r| r == v as u64
{
    let w = Int::<256>::from(v);
    return w.limb(0);
}
fn main() i32 {
    let b = Buf::<6> { data: [0; 3] };
    let n = doubled_len::<3>(&b);
    let u = wide_roundtrip(keep_slot0(39, 2) as i64);
    return (n + u as usize) as i32;
}
)",
        42,
    );
}

@test
fn exit_cases_03() {
    let mut b = h::ExitBatch::new();
    float_proofs(&mut b);
    float_relations(&mut b);
    theory_proofs(&mut b);
    bit_proofs(&mut b);
    b.run();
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

// Positive regressions for prover completeness and cost rules: same-linear-form congruence,
// inner loop decreases inside recursive functions, opposite unit rows at loop exit,
// large-invariant unconditional conjuncts, unit-difference bound refutation,
// slice-index aggregate eta, panics-if-true overflow cap, read-only loop call and autoref frame,
// update-chain select folding, Drain free loop, raw-pointer writes through &mut struct,
// raw-pointer element clone, ghost borrow in ptr_cast body, pointer difference on invariant holders,
// fresh builder beside lent map, and static-writing Ord::cmp.
fn prover_btree_proofs(b: &mut h::ExitBatch) {
    b.add(
        "prover completeness and cost rules on pure, loop, and seq code",
        M"(import std::spec::seq as *;

@trusted
spec fn f_u(x: int) int;

// Same linear form a + (b - 1) vs (a + b) - 1 without an intermediate equality assert.
lemma same_linear_form(a: int, b: int)
    ensures f_u(a + (b - 1)) == f_u(a + b - 1)
{}

// Recursive function with an inner loop carrying its own decreases measure.
fn rec_inner_loop(d: usize, n: usize) usize
    requires d < 100 && n < 100
    decreases d
    ensures |r| r == d + n || d == 0 && r == n
{
    let mut i: usize = 0;
    while i < n
        invariant i <= n
        decreases n - i
    {
        i += 1;
    }
    if d == 0 {
        return i;
    }
    let _ = rec_inner_loop(d - 1, n);
    return d + i;
}

// while e < n invariant e <= n exits with e == n merged in CC without an explicit assert.
fn loop_exit_eq(n: usize)
    ensures f_u(n as int) == f_u(n as int)
{
    let mut e: usize = 0;
    while e < n
        invariant e <= n
    {
        e += 1;
    }
    assert f_u(e as int) == f_u(n as int) by {};
}

// A large (> 8-leaf) struct invariant surfaces its unconditional conjunct at top-level goals.
spec fn sorted2(s: Seq<int>) bool {
    return forall i in 0..s.len() { s[i] >= 0 };
}

struct BigInv
    invariant (self.a == 0 && self.b == 0 && self.c == 0 || self.a > 0 && self.b >= 0 && self.c >= 0 && self.d >= 0 && self.e >= 0) && sorted2(self.s) && self.a as int <= self.b as int + 10
{
    a: usize,
    b: usize,
    c: usize,
    d: usize,
    e: usize,
    ghost s: Seq<int>,
}

fn large_inv_conjunct(x: &BigInv)
    ensures sorted2(x.s)
{}

// Unit-difference bound chain across many inequalities.
lemma unit_diff_chain(
    x0: int, x1: int, x2: int, x3: int, x4: int, x5: int, x6: int, x7: int,
    y0: int, y1: int, y2: int, y3: int, y4: int, y5: int, y6: int, y7: int,
)
    requires x0 <= x1 && x1 <= x2 && x2 <= x3 && x3 <= x4 && x4 <= x5 && x5 <= x6 && x6 <= x7
    requires y0 <= y1 && y1 <= y2 && y2 <= y3 && y3 <= y4 && y4 <= y5 && y5 <= y6 && y6 <= y7
    requires x7 <= y0 && y7 <= x0
    ensures x0 == y7
{}

// Read-only loop call (no decreases) writes no memory.
fn readonly_spin(n: usize) usize
    requires n < 1000
{
    let mut i: usize = 0;
    while i < n
        invariant i <= n
    {
        i += 1;
    }
    return i;
}

fn readonly_loop_keeps_mem(p: &u64, n: usize) u64
    requires n < 1000
    ensures |r| r == *p
{
    let v = *p;
    let _ = readonly_spin(n);
    assert *p == v by {};
    return *p;
}

// frame_call names an auto-borrowed place's reference.
struct Counter {
    n: usize,
}

extend Counter {
    fn bump(self: &mut Counter)
        requires self.n < 100
        ensures self.n == old(self.n) + 1
    {
        self.n += 1;
    }
}

fn autoref_frame(a: &mut Counter, b: &Counter)
    requires a.n < 50
    ensures b.n == old(b.n)
{
    let old_b = b.n;
    a.bump();
    assert b.n == old_b by {};
}

// panics if false keeps exact checked addition.
fn no_panic_exact_add(x: usize) usize
    requires x < 100
    panics if false
    ensures |r| r == x + 1
{
    return x + 1;
}

// Reading an untouched field through an update-chain equality.
struct State {
    a: u64,
    b: u64,
    c: u64,
}

struct Wrap {
    m: State,
}

fn upd_chain_sel(w: Wrap) Wrap
    requires w.m.a < 100
    ensures |r| r.m == (State { a: w.m.a + 1, b: w.m.b, c: w.m.c })
{
    let mut s = w.m;
    s.a += 1;
    return Wrap { m: s };
}

fn upd_chain_caller(w: Wrap)
    requires w.m.a < 50
{
    let r = upd_chain_sel(w);
    assert r.m.b == w.m.b && r.m.c == w.m.c by {};
}

// Slice-index aggregate eta matches Seq::index.
@derive(Copy)
struct ByteWrap {
    v: u8,
}

spec fn copied_w(out: Seq<ByteWrap>, oo: int, src: Seq<ByteWrap>, c: int) Seq<ByteWrap>
    decreases src.len() - c
{
    return if c >= src.len() || c < 0 || oo < 0 || oo + src.len() > out.len() {
        out
    } else {
        copied_w(out.update(oo + c, src[c]), oo, src, c + 1)
    };
}

fn slice_eta_copy(out: []mut ByteWrap, oo: usize, src: []ByteWrap)
    requires oo as int + src.len() as int <= out.len() as int
    ensures out.len() == old(out.len()) && out.view() == copied_w(old(out.view()), oo as int, src.view(), 0)
{
    for c in 0..src.len()
        invariant out.len() == old(out.len()) && copied_w(out.view(), oo as int, src.view(), c as int) == copied_w(
            old(out.view()),
            oo as int,
            src.view(),
            0,
        )
    {
        ghost let o0 = out.view();
        out[oo + c] = src[c];
        assert copied_w(o0, oo as int, src.view(), c as int) == copied_w(out.view(), oo as int, src.view(), c as int + 1) by {};
    }
    assert copied_w(out.view(), oo as int, src.view(), src.len() as int) == out.view() by {};
}

// panics if true with an unprovable checked addition finishes cheaply.
fn panics_true_ovf(k: usize) usize
    panics if true
    ensures |r| r == k || r != k
{
    return k + 1;
}

// Nested counted for-loop with invariant inside an `assert .. by` block (no contract-block double-count).
fn assert_by_inner_for(n: usize) usize
    requires n < 16
    ensures |r| r == n
{
    assert n < 16 by {
        for j in 0..n
            invariant j <= n
        {}
    };
    return n;
}

// Nested pure call inside a lemma argument reading a ghost variable.
const fn ghost_id(x: i64) i64 {
    return x;
}

lemma ghost_take(x: i64)
    ensures x == x
{}

fn nested_ghost_arg(n: usize) {
    ghost let g: i64 = n as i64;
    ghost_take(ghost_id(g));
}

// Parenthesized raw-pointer ghost-field assignment.
struct GhostCell {
    x: u64,
    ghost g: int,
}

fn write_paren_ghost(p: *mut GhostCell)
    requires p != null && Global::owns(p, sizeof(GhostCell), alignof(GhostCell))
    ensures Global::owns(p, sizeof(GhostCell), alignof(GhostCell)) && unsafe (*p).g == 7
{
    unsafe {
        ghost (*p).g = 7;
    }
}

// Custom `Eq::equiv` + `Eq::eq` inherits default `Eq::ne` without rewriting it.
struct CustomEq {
    a: u32,
    b: u32,
}

extend CustomEq as Eq {
    spec fn equiv(self: &CustomEq, other: &CustomEq) bool {
        return self.a == other.a;
    }

    pub fn eq(self: &CustomEq, other: &CustomEq) bool {
        return self.a == other.a;
    }

    lemma equiv_refl(a: &CustomEq) {}

    lemma equiv_sym(a: &CustomEq, b: &CustomEq) {}

    lemma equiv_trans(a: &CustomEq, b: &CustomEq, c: &CustomEq) {}
}

// Transitive superinterface `MyKey: Hash` satisfies cell-free `Hash` conformance.
interface MyKey: Hash {}

@derive(Eq, Hash)
struct WrapKey<K: MyKey> {
    k: K,
}

fn main() i32 {
    same_linear_form(3, 5);
    let _ = rec_inner_loop(2, 3);
    loop_exit_eq(4);
    let mut bi = BigInv { a: 0, b: 0, c: 0, d: 0, e: 0 };
    ghost bi.s = Seq::<int>::empty();
    large_inv_conjunct(&bi);
    let mut c = Counter { n: 1 };
    let b = Counter { n: 7 };
    autoref_frame(&mut c, &b);
    let x: u64 = 9;
    let _ = readonly_loop_keeps_mem(&x, 2);
    let _ = no_panic_exact_add(10);
    upd_chain_caller(Wrap { m: State { a: 1, b: 2, c: 3 } });
    let mut out = [ByteWrap { v: 0 }; 4];
    let src = [ByteWrap { v: 1 }, ByteWrap { v: 2 }];
    slice_eta_copy(out[0..4], 1, src[0..2]);
    let _ = panics_true_ovf(5);
    let _ = assert_by_inner_for(4);
    nested_ghost_arg(3);
    let ce1 = CustomEq { a: 1, b: 2 };
    let ce2 = CustomEq { a: 1, b: 9 };
    assert(!(ce1 != ce2));
    return 0;
})",
        0,
    );
    b.add(
        "prover heap, Drain, raw-pointer, ghost-borrow, and static-Ord rules",
        M"(import std::spec::seq as *;

// Drain-like Free::free with a natural while-let loop dropping a generic value.
struct DrainLike<T>
    invariant self.rem == 0 && self.p == null || self.rem > 0 && self.p != null && Global::owns(self.p, sizeof(T), alignof(T))
{
    p: *mut T,
    rem: usize,
}

extend<T> DrainLike<T> {
    fn next(self: &mut DrainLike<T>) Option<T>
        panics if false
    {
        if self.rem == 0 {
            return None;
        }
        let v = unsafe *self.p;
        let mut g = Global {};
        unsafe g.dealloc(self.p, sizeof(T), alignof(T));
        self.p = null;
        self.rem = 0;
        return Some(v);
    }
}

extend<T> DrainLike<T> as Free {
    fn free(self: &mut DrainLike<T>) {
        while let Some(_) = self.next() {}
    }
}

// Raw-pointer writes through a &mut struct parameter forward and frame.
struct BoxVal {
    x: u64,
}

struct PairPtr {
    a: *mut u64,
    b: *mut u64,
}

struct BoxPair {
    ba: *mut BoxVal,
    bb: *mut BoxVal,
}

fn raw_mut_write_u64(s: &mut PairPtr)
    requires s.a != null && s.b != null && Global::owns(s.a, 8, 8) && Global::owns(s.b, 8, 8) && unsafe *s.a == 7
    ensures Global::owns(s.a, 8, 8) && Global::owns(s.b, 8, 8) && unsafe *s.a == 7 && unsafe *s.b == 3
{
    unsafe *s.b = 3;
}

fn raw_mut_write_field(s: &mut BoxPair)
    requires s.ba != null && s.bb != null && Global::owns(s.ba, sizeof(BoxVal), alignof(BoxVal)) && Global::owns(s.bb, sizeof(BoxVal), alignof(BoxVal)) && unsafe (*s.ba).x == 9
    ensures Global::owns(s.ba, sizeof(BoxVal), alignof(BoxVal)) && Global::owns(s.bb, sizeof(BoxVal), alignof(BoxVal)) && unsafe (*s.ba).x == 9 && unsafe (*s.bb).x == 4
{
    unsafe (*s.bb).x = 4;
}

// Auto-borrowed raw-pointer element clone keeps the pointer across V::clone.
struct NodeV<V> {
    vals: [V; 2],
}

extend<V> NodeV<V> {
    const fn vals(self: *mut NodeV<V>) *mut V
        ensures |r| r == (&mut unsafe (*self).vals[0]) as *mut V
    {
        return &mut unsafe (*self).vals[0];
    }
}

fn raw_elem_clone<V: Clone>(n: *mut NodeV<V>) V
    requires n != null
{
    return unsafe n.vals()[0].clone();
}

// Shared borrow of a &mut self field to a ghost lemma in a ptr_cast body does not escape self.m.
struct GMod {
    n: u64,
}

lemma touch_mod(m: &GMod)
    ensures m.n == m.n
{}

struct GhostHolder
    invariant self.p != null && Global::owns(self.p, 8, 8) && self.m.n == unsafe *self.p
{
    p: *mut u64,
    ghost m: GMod,
}

extend GhostHolder {
    fn update(self: &mut GhostHolder, v: u64)
        panics if false
    {
        let q = self.p as *mut void;
        let _ = q;
        touch_mod(&self.m);
        unsafe *self.p = v;
        ghost self.m = GMod { n: v };
    }
}

extend GhostHolder as Free {
    fn free(self: &mut GhostHolder) {
        let mut g = Global {};
        unsafe g.dealloc(self.p, 8, 8);
    }
}

// Pointer difference returned from an invariant-holding struct is allowed.
struct SpanHolder
    invariant self.base != null && self.base as usize <= self.cur as usize && Global::owns(self.base, 16, 8)
{
    base: *mut u8,
    cur: *mut u8,
}

extend SpanHolder {
    const fn used(self: &SpanHolder) usize {
        return self.cur as usize - self.base as usize;
    }
}

extend SpanHolder as Free {
    fn free(self: &mut SpanHolder) {
        let mut g = Global {};
        unsafe g.dealloc(self.base, 16, 8);
    }
}

// Fresh owning builder value beside a lent holder across a panicking call.
struct OwnOne
    invariant self.p == null || Global::owns(self.p, 8, 8)
{
    p: *mut u64,
}

extend OwnOne as Free {
    fn free(self: &mut OwnOne) {
        if self.p != null {
            let mut g = Global {};
            unsafe g.dealloc(self.p, 8, 8);
            self.p = null;
        }
    }
}

fn fresh_beside_lent(src: &OwnOne) OwnOne
    panics if true
{
    let mut dst = OwnOne { p: null };
    if src.p != null {
        let mut g = Global {};
        let q = (unsafe g.alloc(8, 8)) as *mut u64;
        unsafe *q = unsafe *src.p;
        dst.p = q;
    }
    return dst;
}

// Ord::cmp writing a static counter directly proves, and generic K::cmp preserves heap memory
// while keeping an invariant static's invariant.
static mut CMP_COUNT: u64 = 0;
static mut INV_CNT: u64 = 1 invariant INV_CNT > 0;

struct CntKey {
    v: u64,
}

extend CntKey as Eq {
    pub fn eq(self: &CntKey, other: &CntKey) bool {
        return self.v == other.v;
    }
}

extend CntKey as Ord {
    pub fn cmp(self: &CntKey, other: &CntKey) i32 {
        unsafe CMP_COUNT += 1;
        return self.v.cmp(&other.v);
    }
}

fn generic_cmp_keeps_heap<K: Ord>(a: &K, b: &K, p: &u64) i32
    ensures *p == old(*p)
{
    let c = a.cmp(b);
    let g = unsafe INV_CNT;
    assert g > 0 by {};
    return c;
}

extern "C" {
    fn memcpy(dst: *mut void, src: *const void, n: usize) *mut void;
    fn memmove(dst: *mut void, src: *const void, n: usize) *mut void;
}

fn slice_memcpy_typed<T>(dst: []mut T, src: []mut T)
    requires dst.len() >= 2 && src.len() >= 2 && sizeof(T) > 0
    ensures dst.view()[0] == src.view()[0] && dst.view()[1] == src.view()[1] && src.view() == old(src.view())
    panics if false
{
    unsafe {
        memcpy(dst.ptr, src.ptr, 2 * sizeof(T));
    }
}

fn slice_memmove_typed<T>(v: []mut T)
    requires v.len() >= 3 && sizeof(T) > 0
    ensures v.view()[1] == old(v.view())[0] && v.view()[2] == old(v.view())[1]
    panics if false
{
    unsafe {
        memmove(v.ptr + 1, v.ptr, 2 * sizeof(T));
    }
}

interface ProbeCmp<T>: Copy {
    fn cmp(self: Self, a: &T, b: &T) i32
        panics if true;
}

@derive(Copy)
struct ProbeU64 {}

extend ProbeU64 as ProbeCmp<u64> {
    fn cmp(self: ProbeU64, a: &u64, b: &u64) i32
        panics if true
    {
        return a.cmp(b);
    }
}

fn cell_free_dual_walk<T, C: ProbeCmp<T>>(v: []mut T, c: C) i32
    requires v.len() >= 2
    ensures cell_free::<T>() ==> v.view() == old(v.view())
    panics if true
{
    return c.cmp(&unsafe v.ptr[0], &unsafe v.ptr[1]);
}

fn as_mut_slice_relink(v: &mut Vector<u64>)
    requires v.view().len() >= 2
    ensures v.view().len() == old(v.view()).len()
    ensures seq_perm(v.view(), old(v.view())) && seq_sorted(v.view())
    panics if true
{
    ghost let s0 = v.view();
    v.as_mut_slice().swap(0, 1);
    ghost let s1 = v.view();
    assert s1[0] == s0[1] && s1[1] == s0[0] by {};
    v.sort();
    seq_perm_trans(v.view(), s1, s0);
}

fn alloc_dealloc_fresh_keeps_slice<T, A: Allocator>(v: []mut T, alloc0: A)
    requires v.len() >= 1 && sizeof(T) > 0 && v.len() as int <= isize::MAX as int / sizeof(T) as int
    ensures v.view() == old(v.view())
    panics if true
{
    let mut alloc = alloc0;
    let buf = (unsafe alloc.alloc(v.len() * sizeof(T), alignof(T))) as *mut T;
    unsafe alloc.dealloc(buf, v.len() * sizeof(T), alignof(T));
}

fn method_turbofish_sort_by_key<T, K: Ord, F: fn(&T) K>(v: &mut Vector<T>, key: F)
    ensures v.view().len() == old(v.view()).len()
    ensures cell_free::<T>() ==> seq_perm(v.view(), old(v.view()))
    panics if true
{
    v.as_mut_slice().sort_by_key::<K, F>(key);
}

struct OwnedBuf<T>
    invariant self.cap >= 4 && block(self.ptr).len() == self.cap as int
{
    @owned ptr: *mut T,
    cap: usize,
}

extend<T> OwnedBuf<T> {
    fn copy_pair_typed(self: &mut OwnedBuf<T>)
        requires sizeof(T) > 0 && 2 * sizeof(T) as int <= isize::MAX as int
        ensures block(self.ptr)[2] == old(block(self.ptr))[0]
        ensures block(self.ptr)[3] == old(block(self.ptr))[1]
        ensures block(self.ptr)[1] == old(block(self.ptr))[1]
        panics if false
    {
        unsafe {
            memcpy(self.ptr + 2, self.ptr, 2 * sizeof(T));
        }
    }
}

lemma builtin_and_mask_type_path_equiv(a: u32, m: Mask<4>)
    ensures u32::equiv(&a, &a) && Mask::<4>::equiv(&m, &m)
{
    u32::equiv_refl(&a);
    Mask::<4>::equiv_refl(&m);
}

lemma res_if_let_laws<T: Eq, E: Eq>(a: &Result<T, E>, b: &Result<T, E>)
    requires Result::<T, E>::equiv(a, b)
    ensures Result::<T, E>::equiv(a, a) && Result::<T, E>::equiv(b, a)
{
    if let Ok(x) = a {
        T::equiv_refl(x);
        if let Ok(y) = b {
            T::equiv_sym(x, y);
        }
    }
    if let Err(x) = a {
        E::equiv_refl(x);
        if let Err(y) = b {
            E::equiv_sym(x, y);
        }
    }
}

struct GFloat<const E: usize, const F: usize> {
    bits: UInt<{1 + E + F}>,
}

lemma gfloat_member_and_method_equiv<const E: usize, const F: usize>(a: &GFloat<E, F>, b: &GFloat<E, F>)
    requires UInt::<{1 + E + F}>::equiv(&a.bits, &b.bits)
    ensures a.bits == a.bits && a.bits.equiv(&b.bits)
{}

fn gfloat_method_hash_into<const E: usize, const F: usize, H: Hasher>(a: &GFloat<E, F>, h: &mut H)
    ensures *h == after_all(&old(*h), UInt::<{1 + E + F}>::hash_chunks(&a.bits))
{
    a.bits.hash_into(h);
}

struct RefWrap<T> {
    @owned ptr: *mut T,
}

extend<T> RefWrap<T> {
    const fn get(self: &RefWrap<T>) &T {
        return &unsafe self.ptr[0];
    }
}

extend<T: Eq> RefWrap<T> as Eq {
    spec fn equiv(self: &RefWrap<T>, other: &RefWrap<T>) bool {
        return T::equiv(self.get(), other.get());
    }
    lemma equiv_refl(a: &RefWrap<T>) {
        T::equiv_refl(a.get());
    }
    lemma equiv_sym(a: &RefWrap<T>, b: &RefWrap<T>) {
        T::equiv_sym(a.get(), b.get());
    }
    lemma equiv_trans(a: &RefWrap<T>, b: &RefWrap<T>, c: &RefWrap<T>) {
        T::equiv_trans(a.get(), b.get(), c.get());
    }
    pub const fn eq(self: &RefWrap<T>, other: &RefWrap<T>) bool {
        return *self.get() == *other.get();
    }
}

struct AllocRefWrap<T, A: Allocator>
    invariant block(self.ptr).len() == 1
{
    @owned ptr: *mut T,
    alloc: A,
}

extend<T, A: Allocator> AllocRefWrap<T, A> {
    const fn get(self: &AllocRefWrap<T, A>) &T {
        return unsafe &self.ptr[0];
    }
}

extend<T: Eq, A: Allocator> AllocRefWrap<T, A> as Eq {
    spec fn equiv(self: &AllocRefWrap<T, A>, other: &AllocRefWrap<T, A>) bool {
        return T::equiv(self.get(), other.get());
    }
    lemma equiv_refl(a: &AllocRefWrap<T, A>) {
        T::equiv_refl(a.get());
    }
    lemma equiv_sym(a: &AllocRefWrap<T, A>, b: &AllocRefWrap<T, A>) {
        T::equiv_sym(a.get(), b.get());
    }
    lemma equiv_trans(a: &AllocRefWrap<T, A>, b: &AllocRefWrap<T, A>, c: &AllocRefWrap<T, A>) {
        T::equiv_trans(a.get(), b.get(), c.get());
    }
    pub const fn eq(self: &AllocRefWrap<T, A>, other: &AllocRefWrap<T, A>) bool {
        return *self.get() == *other.get();
    }
}

extend<T: Hash, A: Allocator> AllocRefWrap<T, A> as Hash {
    spec fn hash_chunks(self: &AllocRefWrap<T, A>) Seq<Seq<u8>> {
        return self.get().hash_chunks();
    }
    lemma hash_equiv(a: &AllocRefWrap<T, A>, b: &AllocRefWrap<T, A>) {
        T::hash_equiv(a.get(), b.get());
    }
    pub fn hash_into<H: Hasher>(self: &AllocRefWrap<T, A>, h: &mut H) {
        self.get().hash_into(h);
    }
}

lemma float_general_laws(a: f64, b: f64, f: f32, u: u64, v: u64)
    requires !a.is_nan() && !b.is_nan() && !f.is_nan()
    requires u < 4294967296 && v < 4294967296
    ensures a * a >= 0.0
    ensures a.is_finite() && a != 0.0 ==> a / a == 1.0
    ensures a.is_normal() && a > 0.0 ==> a.sqrt().is_normal() && a.sqrt() > 0.0
    ensures a >= 0.0 && (a * a).is_normal() ==> (a * a).sqrt() == a
    ensures f >= 0.0 && (f * f).is_normal() ==> (f * f).sqrt() == f
    ensures a >= 0.0 && (a * a).is_normal() && a * a <= b ==> a <= b.sqrt()
    ensures a >= 0.0 && (a * a).is_normal() && 0.0 <= b && b <= a * a ==> b.sqrt() <= a
    ensures b.is_normal() && b > 0.0 ==> b.to_bits() - 1 <= (b.sqrt() * b.sqrt()).to_bits()
        && (b.sqrt() * b.sqrt()).to_bits() <= b.to_bits() + 1
    ensures (u as f64) * (v as f64) == (u * v) as f64
    ensures (u as f64) + (v as f64) == (u + v) as f64
{}

lemma float_ftoi_exact_bracket(y: f64, s: u64)
    requires s <= 4294967295
    requires s as f64 <= y && y < (s + 1) as f64
    ensures unsafe y.to_int_unchecked::<u64>() == s
{}

fn main() i32 {
    let mut d = DrainLike::<u64> { p: null, rem: 0 };
    let _ = d.next();
    let mut g = Global {};
    let pa = (unsafe g.alloc(8, 8)) as *mut u64;
    let pb = (unsafe g.alloc(8, 8)) as *mut u64;
    unsafe *pa = 7;
    unsafe *pb = 0;
    let mut pr = PairPtr { a: pa, b: pb };
    raw_mut_write_u64(&mut pr);
    unsafe g.dealloc(pr.a, 8, 8);
    unsafe g.dealloc(pr.b, 8, 8);
    let pba = (unsafe g.alloc(sizeof(BoxVal), alignof(BoxVal))) as *mut BoxVal;
    let pbb = (unsafe g.alloc(sizeof(BoxVal), alignof(BoxVal))) as *mut BoxVal;
    unsafe (*pba).x = 9;
    unsafe (*pbb).x = 0;
    let mut bp = BoxPair { ba: pba, bb: pbb };
    raw_mut_write_field(&mut bp);
    unsafe g.dealloc(bp.ba, sizeof(BoxVal), alignof(BoxVal));
    unsafe g.dealloc(bp.bb, sizeof(BoxVal), alignof(BoxVal));
    let mut nv = NodeV::<u64> { vals: [5, 6] };
    let _ = raw_elem_clone::<u64>(&mut nv);
    let hp = (unsafe g.alloc(8, 8)) as *mut u64;
    unsafe *hp = 1;
    let mut hd = GhostHolder { p: hp };
    ghost hd.m = GMod { n: 1 };
    hd.update(42);
    let sp = (unsafe g.alloc(16, 8)) as *mut u8;
    let sh = SpanHolder { base: sp, cur: sp };
    let _ = sh.used();
    let o = OwnOne { p: null };
    let o2 = fresh_beside_lent(&o);
    let _ = o2;
    let a: u64 = 7;
    let k1 = CntKey { v: 1 };
    let k2 = CntKey { v: 2 };
    let _ = generic_cmp_keeps_heap(&k1, &k2, &a);
    let mut s1: [u64; 3] = [1, 2, 3];
    let mut s2: [u64; 3] = [4, 5, 6];
    slice_memcpy_typed(&mut s1[0..3], &mut s2[0..3]);
    slice_memmove_typed(&mut s1[0..3]);
    let _ = cell_free_dual_walk(&mut s1[0..3], ProbeU64 {});
    let mut vv = Vector::<u64>::new();
    vv.push(5);
    vv.push(2);
    as_mut_slice_relink(&mut vv);
    alloc_dealloc_fresh_keeps_slice(&mut s1[0..3], Global {});
    method_turbofish_sort_by_key(&mut vv, |x: &u64| *x);
    return 0;
})",
        0,
    );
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

// Discharged obligations stamp every proved scalar, slice-SIMD, and lane-SIMD check (including
// `x + (b as u32)` inside a function with `forall` contracts) so emitted C drops every proved bounds
// check (native LIR lowering drops `RVF_NUW`/`RVF_NSW` arithmetic checks as well, tested in `bce_test`).
@test
fn proved_scalar_and_simd_obligations_elide_all_checks() {
    let src = M"(import std::simd;

pub fn bool_add_with_quant(xs: []u32, i: usize, b: bool) u32
    requires i < xs.len() && forall k in 0..xs.len() { xs[k] <= 1000 }
    ensures |r| r <= 1001
{
    return xs[i] + (b as u32);
}

pub fn simd_slice_and_lanes(src: []u32, dst: []mut u32, j: usize, a: u32, b: u32)
    requires src.len() >= 4 && dst.len() >= 4 && j <= src.len() - 4 && j <= dst.len() - 4 && a <= 1000 && b <= 1000
{
    let loaded = simd::load::<u32, 4>(src, j);
    let va = u32x4::splat(a);
    let vb = u32x4::splat(b);
    let sum = va + vb;
    let diff = (va + vb) - va;
    let pick = va.equal(vb).choose(sum, diff);
    let swz = simd::swizzle::<u32, 4>(pick, [3, 2, 1, 0]);
    simd::store(dst, j, swz.min(loaded));
}

fn main() i32 {
    let a: [u32; 4] = [10, 20, 30, 40];
    let mut dst: [u32; 4] = [0; 4];
    simd_slice_and_lanes(a, dst, 0, 100, 200);
    return (bool_add_with_quant(a, 1, true) != 21 || dst[0] != 10) as i32;
}
)";
    let c = h::compile_c(src);
    assert(c.ok(), "proved scalar and SIMD functions compile cleanly");
    let code = unsafe str::from_cstr(c.code);
    let f1 = h::c_fn(code, "bool_add_with_quant(Slice__u32 xs, size_t i, bool b) {");
    assert(f1.len() != 0, "bool_add_with_quant emitted");
    assert(!f1.contains("__sc_bounds"), "bool_add_with_quant drops bounds checks");
    let f2 = h::c_fn(code, "simd_slice_and_lanes__r(");
    assert(f2.len() != 0, "simd_slice_and_lanes emitted");
    assert(
        !f2.contains("__sc_bounds") && !f2.contains("__sc_fits"),
        "simd_slice_and_lanes drops SIMD slice bounds checks",
    );
}

// Contract-free Wagner-Fischer Levenshtein: all 3 loop invariants (permuted slice lengths,
// `left <= i + 1 + j` difference bound, and row buffer element upper bound `<= 0xFFFFFFFE`) are
// inferred without user loop invariants or refinement cell types, leaving only the entry length guard.
@test
fn levenshtein_inferred_proofs_elide_loop_checks() {
    let src = M"(const LEN_MAX: usize = 0xFFFFFFFD;

fn distance(s1: str, s2: str) u32
    panics if s1.len() > LEN_MAX || s2.len() > LEN_MAX
{
    let (cols, rows) = if s1.len() <= s2.len() {
        (s1, s2)
    } else {
        (s2, s1)
    };
    let m = cols.len();
    let n = rows.len();
    if n > LEN_MAX {
        panic("string too long");
    }
    let mut prev_row = Vector::<u32>::new();
    let mut curr_row = Vector::<u32>::new();
    prev_row.assign_fill(m + 1, 0);
    curr_row.assign_fill(m + 1, 0);
    let mut prev = prev_row.as_mut_slice();
    let mut curr = curr_row.as_mut_slice();
    for j in 0..=m {
        prev[j] = j as u32;
    }
    for i in 0..n {
        let c = rows.byte_at(i);
        let mut left: u32 = (i + 1) as u32;
        curr[0] = left;
        let mut diag: u32 = prev[0];
        for j in 0..m {
            let up = prev[j + 1];
            let sub = diag + (cols.byte_at(j) != c) as u32;
            left = (up + 1).min(left + 1).min(sub);
            curr[j + 1] = left;
            diag = up;
        }
        let filled = curr;
        curr = prev;
        prev = filled;
    }
    return prev[m];
}

fn main() i32 {
    return (distance("kitten", "sitting") != 3) as i32;
}
)";
    let c = h::compile_c(src);
    assert(c.ok(), "contract-free Levenshtein proves cleanly");
    let code = unsafe str::from_cstr(c.code);
    let f = h::c_fn(code, "uint32_t distance(");
    assert(f.len() != 0, "distance emitted");
    assert(
        !f.contains("__sc_bounds") && !f.contains("add_overflow") && !f.contains("sub_overflow"),
        "distance elides all bounds and arithmetic overflow checks via inferred proofs",
    );
}

// Bounded-step inductive accumulator proofs on local scalars and local fixed-size array elements
// (including outer-loop array framing over large `[0; 10000]` arrays) discharge overflow obligations
// without user loop invariants, while rejecting sums whose upper bound can exceed `u32::MAX`.
@test
fn gap8_inductive_accumulator_scalar_and_array() {
    let ok_src = M"(fn scalar_acc(u: u32) u32
    requires u >= 1 && u <= 10000
{
    let mut s: u32 = 0;
    for j in 0..10000u32 {
        s = s + j % u;
    }
    return s + 9999;
}

fn arr_nested(u: u32) u32
    requires u >= 1 && u <= 10000
{
    let mut a: [u32; 10000] = [0; 10000];
    for i in 0..10000usize {
        for j in 0..10000u32 {
            a[i] = a[i] + j % u;
        }
        a[i] += 9999;
    }
    return a[0];
}

fn main() i32 {
    return (scalar_acc(40) != arr_nested(40)) as i32;
}
)";
    h::expect_exit("bounded-step scalar and nested array accumulators prove cleanly", ok_src, 0);

    let bad_src = M"(fn arr_overflow(u: u32) u32
    requires u >= 1 && u <= 10000
{
    let mut a: [u32; 10000] = [0; 10000];
    for i in 0..10000usize {
        for j in 0..1000000u32 {
            a[i] = a[i] + j % u;
        }
    }
    return a[0];
}
fn main() i32 { return arr_overflow(10000) as i32; }
)";
    h::expect_build_err(
        "accumulator whose bound exceeds u32::MAX is rejected",
        bad_src,
        "cannot prove that this operation does not overflow",
    );
}

// Wrapping nanosecond conversion (`sc_rt_now_ns` pattern) emits no checked multiply or add traps.
@test
fn gap7_now_ns_no_overflow_traps() {
    let src = M"(@noinline
pub fn ts_to_ns(sec: i64, nsec: i64) u64 {
    return (sec as u64).wrapping_mul(1000000000).wrapping_add(nsec as u64);
}

fn main() i32 {
    return (ts_to_ns(1, 5) != 1000000005u64) as i32;
}
)";
    let c = h::compile_c(src);
    assert(c.ok(), "wrapping timestamp arithmetic compiles cleanly");
    let code = unsafe str::from_cstr(c.code);
    let f = h::c_fn(code, "uint64_t ts_to_ns(");
    assert(f.len() != 0, "ts_to_ns emitted");
    assert(!f.contains("__sc_mul_u64") && !f.contains("__sc_add_u64"), "ts_to_ns emits no checked multiply or add");
}

// Float-lane SIMD, symbolic-N SIMD, Mask bit/lane semantics, bitcast + swizzle_or_zero + const LUT,
// unaligned slice load/store, full-slice mut-to-const views, and type_info type-identity bridges.
@test
fn simd_prover_float_symbolic_lut_and_type_id() {
    let ok_src = M"(import std::simd as simd;
import std::spec::seq as *;

const TEST_PERM4: [u8; 32] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
    4, 5, 6, 7, 0, 1, 2, 3, 12, 13, 14, 15, 8, 9, 10, 11,
];

const fn f32x4_abs_nonneg(v: f32x4) f32x4
    requires !v[0].is_nan() && !v[1].is_nan() && !v[2].is_nan() && !v[3].is_nan()
    ensures |r| r[0] >= 0.0f32 && r[1] >= 0.0f32 && r[2] >= 0.0f32 && r[3] >= 0.0f32
{
    return v.abs();
}

const fn f32x4_cmp_choose(a: f32x4, b: f32x4) f32x4
    ensures |r| r[0].to_bits() == (if a[0] < b[0] { a[0] } else { b[0] }).to_bits()
{
    return a.less_than(b).choose(a, b);
}

const fn sym_f32_add<const N: usize>(a: Simd<f32, N>, b: Simd<f32, N>, i: usize) f32
    requires i < N
    ensures |r| r.to_bits() == (a[i] + b[i]).to_bits()
{
    let c = a + b;
    return c[i];
}

const fn sym_i32_min<const N: usize>(a: Simd<i32, N>, b: Simd<i32, N>, i: usize) i32
    requires i < N
    ensures |r| r <= a[i] && r <= b[i] && (r == a[i] || r == b[i])
{
    let c = a.min(b);
    return c[i];
}

const fn mask_any_eq(a: i32x4, b: i32x4) bool
    ensures |r| r == (a[0] > b[0] || a[1] > b[1] || a[2] > b[2] || a[3] > b[3])
{
    return a.greater_than(b).any();
}

const fn lut_perm_test<T: SimdElement>(cur: Simd<T, 4>, flip: bool) Simd<T, 4>
    requires sizeof(T) == 4
    ensures |r| (flip ==> (r[0] == cur[1] && r[1] == cur[0] && r[2] == cur[3] && r[3] == cur[2]))
        && (!flip ==> (r[0] == cur[0] && r[1] == cur[1] && r[2] == cur[2] && r[3] == cur[3]))
{
    let idx: usize = if flip { 1usize } else { 0usize };
    let perm = unsafe simd::load_unaligned::<u8, 16>((&TEST_PERM4[0]) as *const u8 + idx * 16);
    return simd::swizzle_or_zero(cur.bitcast::<u8, 16>(), perm).bitcast::<T, 4>();
}

const fn raw_load_store_roundtrip(v: []mut u32, off: usize)
    requires off <= v.len() && 4 <= v.len() - off
    ensures v.view().len() == old(v.view()).len()
    ensures v.view()[off as int] == old(v.view())[off as int]
    ensures v.view()[off as int + 3] == old(v.view())[off as int + 3]
{
    let x = unsafe simd::load_unaligned::<u32, 4>(v.ptr + off);
    unsafe simd::store_unaligned::<u32, 4>(v.ptr + off, x);
}

const fn mut_to_const_view<T: Ord>(v: []mut T) bool
    ensures |r| r == seq_sorted(v.view())
{
    let cv = unsafe Slice::<T> { ptr: v.ptr, len: v.len };
    return cv.is_sorted();
}

const fn inner_u32_first(v: []u32) u32
    requires v.len() > 0
    ensures |r| r == v.view()[0]
{
    return v[0];
}

const fn sym_mask_any_none<const N: usize>(m: Mask<N>) bool
    ensures |r| r == exists i in 0..N { m.get(i) }
    panics if false
{
    return !m.none();
}

const fn bridge_read<T>(v: []T) T
    requires v.len() > 0
    requires sizeof(T) == sizeof(u32)
    requires Reflect::type_info::<T>().kind == TypeTag::Uint && Reflect::type_info::<T>().name.len() <= 3
    ensures |r| r == v.view()[0]
{
    let sv = unsafe Slice::<u32> { ptr: v.ptr as *const u32, len: v.len };
    let res = inner_u32_first(sv);
    return unsafe *(&res as *const u32 as *const T);
}

fn main() i32 {
    let a = f32x4::from_array([-1.0f32, 2.0f32, -3.0f32, 4.0f32]);
    let b = f32x4::from_array([1.0f32, 1.0f32, 1.0f32, 1.0f32]);
    let ab = f32x4_abs_nonneg(a);
    let cc = f32x4_cmp_choose(a, b);
    let s1 = sym_f32_add::<4>(a, b, 1);
    let m1 = sym_i32_min::<4>(i32x4::from_array([1, 5, 3, 4]), i32x4::from_array([2, 2, 2, 2]), 1);
    let ma = mask_any_eq(i32x4::from_array([1, 5, 3, 4]), i32x4::from_array([2, 2, 2, 2]));
    let lp = lut_perm_test::<u32>(Simd::<u32, 4>::from_array([10, 20, 30, 40]), true);
    let mut arr: [u32; 4] = [1, 2, 3, 4];
    raw_load_store_roundtrip(&mut arr[0..4], 0);
    let ok_s = mut_to_const_view::<u32>(&mut arr[0..4]);
    let br = bridge_read::<u32>(&arr[0..4]);
    let sm = sym_mask_any_none::<4>(i32x4::from_array([1, 2, 3, 4]).equal(i32x4::from_array([0, 2, 0, 0])));
    if ab[0] != 1.0f32 || cc[0] != -1.0f32 || s1 != 3.0f32 || m1 != 2 || !ma || lp[0] != 20 || !ok_s || br != 1 || !sm {
        return 1;
    }
    return 0;
}
)";
    h::expect_exit("SIMD float, symbolic-N, LUT, and type_info proofs verify and run cleanly", ok_src, 0);

    // Negative check: omitting name.len() <= 3 allows usize/u64 ambiguity so type-identity bridge must fail.
    let bad_bridge = M"(import std::spec::seq as *;
const fn inner_u64_first(v: []u64) u64
    requires v.len() > 0
    ensures |r| r == v.view()[0]
{
    return v[0];
}

const fn bad_bridge_read<T>(v: []T) T
    requires v.len() > 0
    requires sizeof(T) == sizeof(u64)
    requires Reflect::type_info::<T>().kind == TypeTag::Uint
    ensures |r| r == v.view()[0]
{
    let sv = unsafe Slice::<u64> { ptr: v.ptr as *const u64, len: v.len };
    let res = inner_u64_first(sv);
    return unsafe *(&res as *const u64 as *const T);
}

fn main() i32 {
    let a: [u64; 1] = [7];
    return (bad_bridge_read::<u64>(&a[0..1]) != 7) as i32;
}
)";
    h::expect_build_err(
        "type_info bridge without name.len() <= 3 is rejected",
        bad_bridge,
        "cannot prove this 'ensures' clause",
    );

    // Negative check: wrong float SIMD abs ensures without !is_nan() must fail.
    let bad_f32_abs = M"(const fn bad_abs(v: f32x4) f32x4
    ensures |r| r[0] >= 0.0f32
{
    return v.abs();
}
fn main() i32 {
    let r = bad_abs(f32x4::splat(1.0f32));
    return (r[0] < 0.0f32) as i32;
}
)";
    h::expect_build_err(
        "f32x4 abs >= 0 without !is_nan() is rejected",
        bad_f32_abs,
        "cannot prove this 'ensures' clause",
    );
}

@test
fn prover_generic_iface_and_inliner_contracts() {
    let ok_src = M"(import std::math::scalar as *;
import std::math::vec as *;
import std::math::common as *;
import std::math::integer as *;
import std::simd as *;

// Blanket conformance spec fn dispatch, pure const fn generic arg determinism,
// mut_self_const_iface local-only footprint, and bind_params return-type unification.
const fn double_u32<G: Gen<u32>>(x: G) G
    ensures |r| forall i in 0..G::gen_len() { r.gen_at(i) == x.gen_at(i).wrapping_add(x.gen_at(i)) }
    panics if false
{
    let mut r = x;
    for i in 0..G::len()
        invariant forall k in 0..i { r.gen_at(k) == x.gen_at(k).wrapping_add(x.gen_at(k)) }
    {
        let a = x.at(i);
        r.put(i, a.wrapping_add(a));
    }
    return r;
}

// Re-lowered generic callee with panics if false + symbolic-N SIMD return local.
@always_inline
const fn generic_inlined_simd_xor<const N: usize>(a: Simd<u32, N>, b: Simd<u32, N>) Simd<u32, N>
    ensures |r| forall i in 0..N { r[i] == (a[i] ^ b[i]) }
    panics if false
{
    return a ^ b;
}

@always_inline
const fn generic_inlined_simd_abs<const N: usize>(a: Simd<f32, N>) Simd<f32, N>
    ensures |r| forall i in 0..N { r[i].to_bits() == a[i].abs().to_bits() }
    panics if false
{
    return a.abs();
}

// Pure const fn interface conformance unfolding in contract clauses.
const fn unit_clamped_f32(x: f32) f32
    requires !x.is_nan()
    ensures |r| 0.0f32 <= r && r <= 1.0f32
    panics if false
{
    clamp_unit_f32_range(x);
    return clamp_unit(x);
}

const fn step_zero_or_one(edge: f32, x: f32) f32
    ensures |r| r == 0.0f32 || r == 1.0f32
    panics if false
{
    step_f32_range(edge, x);
    return step(edge, x);
}

fn main() i32 {
    let d1 = double_u32(7u32);
    let d2 = double_u32(Vec::<u32, 2>::new(3u32, 5u32));
    let (s, c) = uadd_carry(0xFFFF_FFFFu32, 2u32);
    let v = generic_inlined_simd_xor::<4>(u32x4::splat(10u32), u32x4::splat(20u32));
    let vf = generic_inlined_simd_abs::<4>(f32x4::splat(-3.5f32));
    let cl = unit_clamped_f32(2.5f32);
    let st = step_zero_or_one(1.0f32, 0.5f32);
    if d1 != 14u32 || d2.e[0] != 6u32 || d2.e[1] != 10u32 || s != 1u32 || c != 1u32 || v[0] != 30u32 || vf[0] != 3.5f32 || cl != 1.0f32 || st != 0.0f32 {
        return 1;
    }
    return 0;
}
)";
    h::expect_exit(
        "blanket spec fn, local mut iface, return-type unification, and generic SIMD inline verify and run",
        ok_src,
        0,
    );
}

// `@refines(target)` binds scalar, branchless, SIMD, and generic variants to one canonical `spec fn`
// or contracted function, forwarding contracts and proved facts to callers and rejecting drift or
// invalid targets.
@test
fn refines_shared_contracts_and_specs() {
    let ok_src = M"(import std::simd as *;

spec fn abs_spec(x: i32) i32
    requires x > i32::MIN
{
    if x < 0 {
        return -x;
    }
    return x;
}

@refines(abs_spec)
fn abs_branchless(x: i32) i32 {
    let mask = x >> 31;
    return (x ^ mask) - mask;
}

// Caller relies solely on `@refines(abs_spec)` to prove its own `ensures`.
fn caller_positive_abs(x: i32) i32
    requires x > 0
    ensures |r| r == x
{
    return abs_branchless(x);
}

spec fn simd_add_spec(a: i32x4, b: i32x4) i32x4
    requires forall i in 0..4 { a[i] >= -1000 && a[i] <= 1000 && b[i] >= -1000 && b[i] <= 1000 }
{
    return a + b;
}

@refines(simd_add_spec)
fn simd_add_variant(a: i32x4, b: i32x4) i32x4 {
    return b + a;
}

fn scale_canon(x: u32) u32
    requires x <= 1000
    ensures |r| r == x * 2
{
    return x * 2;
}

@refines(scale_canon)
fn scale_shift(x: u32) u32 {
    return x << 1;
}

@refines(scale_canon)
fn scale_stronger(x: u32) u32
    requires x <= 2000
    ensures |r| r == x * 2 && r <= 4000
{
    return x + x;
}

spec fn id_spec<T: Copy>(x: T) T {
    return x;
}

@refines(id_spec)
fn id_fast<T: Copy>(x: T) T {
    let y = x;
    return y;
}

// Variant inherits `requires a.len() == b.len()` from canonical scalar fn without repeating it.
fn sum_pair_canon(a: []i32, b: []i32) i32
    requires a.len() == b.len() && a.len() <= 16
    requires forall i in 0..a.len() { a[i] >= -100 && a[i] <= 100 && b[i] >= -100 && b[i] <= 100 }
    ensures |r| r >= -3200 && r <= 3200
{
    let mut acc: i32 = 0;
    for i in 0..a.len()
        invariant acc >= -(i as i32) * 200 && acc <= (i as i32) * 200
    {
        acc = acc + a[i] + b[i];
    }
    return acc;
}

@refines(sum_pair_canon)
fn sum_pair_variant(a: []i32, b: []i32) i32 {
    let mut acc: i32 = 0;
    for i in 0..a.len()
        invariant acc >= -(i as i32) * 200 && acc <= (i as i32) * 200
    {
        acc = acc + (b[i] + a[i]);
    }
    return acc;
}

fn main() i32 {
    if abs_branchless(-42) != 42 || abs_branchless(0) != 0 || caller_positive_abs(17) != 17 {
        return 1;
    }
    let v = simd_add_variant(i32x4::from_array([1, 2, 3, 4]), i32x4::from_array([10, 20, 30, 40]));
    if v[0] != 11 || v[3] != 44 {
        return 2;
    }
    if scale_shift(25) != 50 || scale_stronger(1500) != 3000 || id_fast::<u32>(99) != 99 {
        return 3;
    }
    let xs: [i32; 4] = [1, 2, 3, 4];
    let ys: [i32; 4] = [10, 20, 30, 40];
    if sum_pair_variant(&xs[0..4], &ys[0..4]) != 110 {
        return 4;
    }
    return 0;
}
)";
    h::expect_exit("valid @refines scalar, SIMD, generic, and caller-spec cases prove and run", ok_src, 0);

    // Cross-module `@refines(spec_mod::twice_spec)` + formatter round-trip.
    let p = cli::proj_new();
    p.mkfile("spec_mod.spc", M"(pub spec fn twice_spec(x: u32) u32
    requires x < 10000
{
    return x + x;
}
)");
    let main_src = M"(import spec_mod;

@refines(spec_mod::twice_spec)
fn twice_fast(x: u32) u32 {
    return x << 1;
}

fn main() i32 {
    if twice_fast(123) != 246 {
        return 1;
    }
    return 0;
}
)";
    p.mkfile("main.spc", main_src);
    let r = p.native_build("", "main.spc");
    if !r.ok() {
        r.show();
    }
    assert(r.ok(), "cross-module @refines builds");
    assert_eq(p.run_bin(), 0);
    if !cli::on_wasm() {
        let fchk = cli::superc_in(p.dir(), "fmt --check main.spc");
        if !fchk.ok() {
            fchk.show();
        }
        assert(fchk.ok(), "super-c fmt preserves @refines(mod::fn)");
    }
    p.free();

    // Negative cases: proof failure, stronger requires, signature mismatch, uncontracted target,
    // self/cycle, forbidden owner, and caller violating inherited requires.
    let mut bad = cli::Batch::new("", "");
    bad.add(
        "wrong return value fails @refines(spec_fn)",
        M"(spec fn inc_spec(x: u32) u32 requires x < 100 { return x + 1; }
@refines(inc_spec)
fn inc_bad(x: u32) u32 { return x + 2; }
fn main() i32 { return inc_bad(1) as i32; }
)",
        "cannot prove that the return value matches 'inc_spec'",
    );
    bad.add(
        "wrong return value fails @refines(canon_fn)",
        M"(fn canon(x: u32) u32 requires x < 100 ensures |r| r == x + 1 { return x + 1; }
@refines(canon)
fn bad_impl(x: u32) u32 { return x + 2; }
fn main() i32 { return bad_impl(1) as i32; }
)",
        "cannot prove the refined function's 'ensures' at this return",
    );
    bad.add(
        "stronger requires fails @refines",
        M"(fn canon(x: u32) u32 requires x < 100 ensures |r| r == x { return x; }
@refines(canon)
fn too_strict(x: u32) u32 requires x < 50 { return x; }
fn main() i32 { return too_strict(1) as i32; }
)",
        "cannot prove this 'requires' from the refined function's 'requires'",
    );
    bad.add(
        "signature mismatch in @refines",
        M"(spec fn s(x: u32) u32 { return x; }
@refines(s)
fn wrong_sig(x: u64) u64 { return x; }
fn main() i32 { return wrong_sig(1) as i32; }
)",
        "signature does not match the '@refines' target",
    );
    bad.add(
        "uncontracted non-spec target in @refines",
        M"(fn plain(x: u32) u32 { return x; }
@refines(plain)
fn f(x: u32) u32 { return x; }
fn main() i32 { return f(1) as i32; }
)",
        "'@refines' target must be a 'spec fn' with a body or a function with contracts",
    );
    bad.add(
        "self-refinement rejected",
        M"(@refines(f)
fn f(x: u32) u32 requires x < 10 { return x; }
fn main() i32 { return f(1) as i32; }
)",
        "a function cannot refine itself",
    );
    bad.add(
        "cyclic @refines rejected",
        M"(@refines(b)
fn a(x: u32) u32 requires x < 10 { return x; }
@refines(a)
fn b(x: u32) u32 requires x < 10 { return x; }
fn main() i32 { return a(1) as i32; }
)",
        "cyclic '@refines' chain",
    );
    bad.add(
        "@refines on spec fn rejected",
        M"(spec fn s(x: u32) u32 { return x; }
@refines(s)
spec fn t(x: u32) u32 { return x; }
fn main() i32 { return 0; }
)",
        "may only be applied to a function with a body, not a spec function or a lemma",
    );
    bad.add(
        "@refines on conformance method rejected",
        M"(interface I { fn m(self: &Self) u32; }
struct S { v: u32 }
spec fn s(x: &S) u32 { return x.v; }
extend S as I {
    @refines(s)
    fn m(self: &Self) u32 { return self.v; }
}
fn main() i32 { let x = S { v: 0 }; return x.m() as i32; }
)",
        "a conformance or interface method cannot use '@refines'",
    );
    bad.add(
        "caller violating inherited requires of @refines",
        M"(spec fn bound_spec(x: u32) u32 requires x < 10 { return x + 1; }
@refines(bound_spec)
fn bound_impl(x: u32) u32 { return x + 1; }
fn main() i32 { return bound_impl(20) as i32; }
)",
        "cannot prove the 'requires' of 'bound_impl' at this call",
    );
    h::expect_build_errs(bad);
}

// End-to-end proved-fact forwarding: cross-module, generic, nested, and remainder struct invariants,
// cast-peeled `owns`/`owns_array` disjointness, and soundness regression ensuring `||` invariants are
// never misread as `&&` conjuncts under release optimization.
@test
fn proved_facts_struct_inv_and_owns_noalias() {
    let p = cli::proj_new();
    p.mkfile(
        "inv_mod.spc",
        M"(pub struct CrossInv
    invariant self.len >= 4 && self.len % 4 == 0
{
    pub(read) len: usize,
}

extend CrossInv {
    pub fn new(len: usize) CrossInv
        requires len >= 4 && len % 4 == 0
    {
        return CrossInv { len: len };
    }
}
)",
    );
    p.mkfile(
        "main.spc",
        M"(import inv_mod;

struct Inner {
    n: usize,
}

struct Outer
    invariant self.inner.n >= 8 && self.inner.n <= 64
{
    inner: Inner,
}

struct GenBox<T>
    invariant self.len >= 4 && (self.len & 3) == 0
{
    val: T,
    len: usize,
}

// Disjunctive invariant: must NOT assume `self.a == 0` when `self.b == 0`.
struct OrPair
    invariant self.a == 0 || self.b == 0
{
    a: i32,
    b: i32,
}

@noinline
fn check_or_pair(p: &OrPair) i32 {
    if p.a == 0 {
        return 1;
    }
    return 0;
}

@noinline
fn read_all(c: &inv_mod::CrossInv, o: &Outer, g: &GenBox<i32>) usize {
    return c.len + o.inner.n + g.len;
}

@noinline
fn disjoint_writes(a: *mut i32, b: *mut i32) i32
    requires a != null && Global::owns(a, 4, 4)
    requires b != null && Global::owns(b, 4, 4)
    ensures Global::owns(a, 4, 4) && Global::owns(b, 4, 4)
{
    unsafe {
        *a = 10;
        *b = 20;
        return *a + *b;
    }
}

fn main() i32 {
    let c = inv_mod::CrossInv::new(12);
    let o = Outer { inner: Inner { n: 16 } };
    let g = GenBox::<i32> { val: 1, len: 8 };
    if read_all(&c, &o, &g) != 36 {
        return 1;
    }
    let pair = OrPair { a: 7, b: 0 };
    if check_or_pair(&pair) != 0 {
        return 2;
    }
    let pa = unsafe Global {}.alloc(4, 4) as *mut i32;
    let pb = unsafe Global {}.alloc(4, 4) as *mut i32;
    if pa == null || pb == null {
        return 4;
    }
    let sum = disjoint_writes(pa, pb);
    unsafe Global {}.dealloc(pa, 4, 4);
    unsafe Global {}.dealloc(pb, 4, 4);
    if sum != 30 {
        return 3;
    }
    return 0;
}
)",
    );
    let r = p.native_build("--profile=release", "main.spc");
    if !r.ok() {
        r.show();
    }
    assert(r.ok(), "cross-module/generic/nested/or invariants and owns_noalias build under --release");
    assert_eq(p.run_bin(), 0);
    p.free();
}

@test
fn peano_and_deep_dag_proofs() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(spec fn padd(a: nat, b: nat) nat
    decreases a
{
    return if a == 0 { b } else { 1 + padd(a - 1, b) };
}

spec fn pmul(a: nat, b: nat) nat
    decreases a
{
    return if a == 0 { 0 } else { padd(b, pmul(a - 1, b)) };
}

lemma padd_zero(a: nat)
    ensures padd(a, 0) == a
    decreases a
{
    if a > 0 { padd_zero(a - 1); }
}

lemma padd_succ(a: nat, b: nat)
    ensures 1 + padd(a, b) == padd(a, 1 + b)
    decreases a
{
    if a > 0 { padd_succ(a - 1, b); }
}

lemma padd_comm(a: nat, b: nat)
    ensures padd(a, b) == padd(b, a)
    decreases a
{
    if a == 0 {
        padd_zero(b);
    } else {
        padd_succ(b, a - 1);
        padd_comm(a - 1, b);
    }
}

lemma padd_assoc(a: nat, b: nat, c: nat)
    ensures padd(padd(a, b), c) == padd(a, padd(b, c))
    decreases a
{
    if a > 0 { padd_assoc(a - 1, b, c); }
}

lemma pmul_zero(a: nat)
    ensures pmul(a, 0) == 0
    decreases a
{
    if a > 0 { pmul_zero(a - 1); }
}

lemma pmul_succ(a: nat, b: nat)
    ensures padd(a, pmul(a, b)) == pmul(a, 1 + b)
    decreases a
{
    if a > 0 {
        pmul_succ(a - 1, b);
        padd_assoc(a - 1, b, pmul(a - 1, b));
        padd_comm(a - 1, b);
        padd_assoc(b, a - 1, pmul(a - 1, b));
    }
}

lemma pmul_comm(a: nat, b: nat)
    ensures pmul(a, b) == pmul(b, a)
    decreases a
{
    if a == 0 {
        pmul_zero(b);
    } else {
        pmul_succ(b, a - 1);
        pmul_comm(a - 1, b);
    }
}

spec fn pair_sum(a: int, b: int) int { return a + b; }
spec fn f0(x: int) int { return x; }
spec fn f1(x: int) int { return pair_sum(f0(x), f0(x)); }
spec fn f2(x: int) int { return pair_sum(f1(x), f1(x)); }
spec fn f3(x: int) int { return pair_sum(f2(x), f2(x)); }
spec fn f4(x: int) int { return pair_sum(f3(x), f3(x)); }
spec fn f5(x: int) int { return pair_sum(f4(x), f4(x)); }
spec fn f6(x: int) int { return pair_sum(f5(x), f5(x)); }
spec fn f7(x: int) int { return pair_sum(f6(x), f6(x)); }
spec fn f8(x: int) int { return pair_sum(f7(x), f7(x)); }
spec fn f9(x: int) int { return pair_sum(f8(x), f8(x)); }
spec fn f10(x: int) int { return pair_sum(f9(x), f9(x)); }
spec fn f11(x: int) int { return pair_sum(f10(x), f10(x)); }
spec fn f12(x: int) int { return pair_sum(f11(x), f11(x)); }
spec fn f13(x: int) int { return pair_sum(f12(x), f12(x)); }
spec fn f14(x: int) int { return pair_sum(f13(x), f13(x)); }
spec fn f15(x: int) int { return pair_sum(f14(x), f14(x)); }
spec fn f16(x: int) int { return pair_sum(f15(x), f15(x)); }
spec fn f17(x: int) int { return pair_sum(f16(x), f16(x)); }
spec fn f18(x: int) int { return pair_sum(f17(x), f17(x)); }
spec fn f19(x: int) int { return pair_sum(f18(x), f18(x)); }
spec fn f20(x: int) int { return pair_sum(f19(x), f19(x)); }

lemma dag12(x: int) ensures f12(x) == 4096 * x {}
lemma dag20(x: int) ensures f20(x) == 1048576 * x {}

fn main() i32 { return 0; }
)",
    );
    let r = p.compile("main.spc");
    if !r.ok() {
        r.show();
    }
    assert(r.ok(), "Peano induction lemmas and deep DAG specs (f12, f20) prove");
    p.free();
}

@test
fn syntactic_descend_and_pure_lemma_soundness() {
    // Positive cases: x - k under x >= k, nat x - 1 under x > 0, Seq skip/take descent,
    // and enum structural size descent, plus consecutive pure math lemmas.
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::spec::seq as *;

enum Step {
    Done,
    More(u32),
}

spec fn steps_left(s: Step) nat {
    return switch s {
        Step::Done => 0,
        Step::More(k) => 1 + (k as nat),
    };
}

lemma sum_step2(n: int)
    requires n >= 0
    ensures n >= 0
    decreases n
{
    if n >= 2 {
        sum_step2(n - 2);
    }
}

lemma nat_dec(n: nat)
    ensures n >= 0
    decreases n
{
    if n > 0 {
        nat_dec(n - 1);
    }
}

lemma seq_skip_dec(s: Seq<int>)
    ensures s.len() >= 0
    decreases s.len()
{
    if s.len() > 0 {
        seq_skip_dec(s.skip(1));
    }
}

lemma seq_take_dec(s: Seq<int>)
    ensures s.len() >= 0
    decreases s.len()
{
    if s.len() > 0 {
        seq_take_dec(s.take(s.len() - 1));
    }
}

lemma step_dec(s: Step)
    ensures steps_left(s) >= 0
    decreases steps_left(s)
{
    switch s {
        Step::Done => {},
        Step::More(k) => {
            if k > 0 {
                step_dec(Step::More(k - 1));
            } else {
                step_dec(Step::Done);
            }
        },
    }
}

lemma pure_a(x: int, y: int)
    requires x >= 0 && y >= 0
    ensures x + y >= 0
{}

lemma pure_b(x: int)
    requires x >= 5
    ensures x >= 1
{}

fn main() i32 { return 0; }
)",
    );
    let r = p.compile("main.spc");
    if !r.ok() {
        r.show();
    }
    assert(r.ok(), "valid structural descent patterns and pure math lemmas prove");
    p.free();

    // Negative soundness cases: every invalid descent must be rejected.
    let mut b = cli::Batch::new("", "");
    b.add(
        "step 2 under n >= 1 can violate n - 2 >= 0",
        "lemma bad_step(n: int) requires n >= 0 decreases n { if n >= 1 { bad_step(n - 2); } }\nfn main() i32 { return 0; }\n",
        "cannot prove",
    );
    b.add(
        "skip(0) does not strictly decrease Seq length",
        "import std::spec::seq as *;\nlemma bad_skip0(s: Seq<int>) decreases s.len() { if s.len() > 0 { bad_skip0(s.skip(0)); } }\nfn main() i32 { return 0; }\n",
        "cannot prove that the 'decreases' measure decreases at this call",
    );
    b.add(
        "take(s.len()) does not strictly decrease Seq length",
        "import std::spec::seq as *;\nlemma bad_take_same(s: Seq<int>) decreases s.len() { if s.len() > 0 { bad_take_same(s.take(s.len())); } }\nfn main() i32 { return 0; }\n",
        "cannot prove that the 'decreases' measure decreases at this call",
    );
    h::expect_build_errs(b);
}

// Explicit equational/relational `calc` blocks (`by unfold(...)`, `by rewrite(...)`, `by { ... }`,
// bare steps), contextual identifier compatibility, formatter round-trip, and negative soundness checks.
@test
fn calc_rewrite_and_unfold_soundness() {
    let p = cli::proj_new();
    let src = M"(spec fn padd(a: nat, b: nat) nat
    decreases a
{
    return if a == 0 { b } else { 1 + padd(a - 1, b) };
}

lemma padd_zero(a: nat)
    ensures padd(a, 0) == a
    decreases a
{
    if a == 0 {
        calc {
            padd(0, 0)
            == 0 by unfold(padd);
        }
    } else {
        calc {
            padd(a, 0)
            == 1 + padd(a - 1, 0) by unfold(padd);
            == 1 + (a - 1) by rewrite(padd_zero(a - 1));
            == a;
        }
    }
}

lemma padd_succ(a: nat, b: nat)
    ensures 1 + padd(a, b) == padd(a, 1 + b)
    decreases a
{
    if a == 0 {
        calc {
            1 + padd(0, b)
            == 1 + b by unfold(padd);
            == padd(0, 1 + b) by unfold(padd);
        }
    } else {
        calc {
            1 + padd(a, b)
            == 1 + (1 + padd(a - 1, b)) by unfold(padd);
            == 1 + padd(a - 1, 1 + b) by rewrite(padd_succ(a - 1, b));
            == padd(a, 1 + b) by unfold(padd);
        }
    }
}

lemma padd_comm(a: nat, b: nat)
    ensures padd(a, b) == padd(b, a)
    decreases a
{
    if a == 0 {
        calc {
            padd(0, b)
            == b by unfold(padd);
            == padd(b, 0) by rewrite(padd_zero(b));
        }
    } else {
        calc {
            padd(a, b)
            == 1 + padd(a - 1, b) by unfold(padd);
            == 1 + padd(b, a - 1) by rewrite(padd_comm(a - 1, b));
            == padd(b, a) by rewrite(padd_succ(b, a - 1));
        }
    }
}

lemma ineq_chain(x: int, y: int, z: int)
    requires x <= y && y < z
    ensures x < z + 1
{
    calc {
        x
        <= y by {};
        < z;
        <= z + 1;
    }
}

lemma desc_chain(x: int, y: int, z: int)
    requires x >= y && y > z
    ensures x > z - 1
{
    calc {
        x
        >= y;
        > z;
        >= z - 1;
    }
}

fn runtime_calc_and_contextual_names(x: i32) i32
    requires x >= 0 && x < 100
    ensures |r| r == x + 2
{
    let calc: i32 = x + 1;
    let unfold: i32 = 1;
    let rewrite: i32 = calc + unfold;
    calc {
        rewrite as int
        == calc as int + 1;
        == x as int + 2;
    }
    assert rewrite == x + 2 by {
        calc {
            rewrite as int
            == x as int + 2;
        }
    };
    return rewrite;
}

fn main() i32 {
    return runtime_calc_and_contextual_names(5) - 7;
}
)";
    p.mkfile("main.spc", src);
    let r = p.native_build("", "main.spc");
    if !r.ok() {
        r.show();
    }
    assert(r.ok(), "valid calc blocks with unfold, rewrite, inequalities, and contextual names prove");
    assert_eq(p.run_bin(), 0);

    // Formatter round-trip idempotence on `calc`.
    if !cli::on_wasm() {
        let f1 = cli::superc_in(p.dir(), "fmt main.spc");
        assert(f1.ok(), "fmt succeeds on file with calc blocks");
        let f2 = cli::superc_in(p.dir(), "fmt --check main.spc");
        assert(f2.ok(), "fmt --check is idempotent on calc blocks");
        let r2 = p.native_build("", "main.spc");
        assert(r2.ok(), "formatted file with calc blocks still compiles and proves");
    }
    p.free();

    // Negative soundness and typecheck rejections.
    let mut b = cli::Batch::new("", "");
    b.add(
        "false calc equality step is rejected",
        "lemma bad_eq(x: int) ensures x == x + 1 { calc { x == x + 1; } }\nfn main() i32 { return 0; }\n",
        "cannot prove",
    );
    b.add(
        "calc step whose rewrite does not prove RHS is rejected",
        "lemma id_lem(x: int) ensures x == x {}\nlemma bad_rw(x: int, y: int) ensures x == y { calc { x == y by rewrite(id_lem(x)); } }\nfn main() i32 { return 0; }\n",
        "cannot prove",
    );
    b.add(
        "mixed ascending and descending calc operators are rejected",
        "lemma bad_mix(x: int, y: int) requires x <= y { calc { x <= y; >= x; } }\nfn main() i32 { return 0; }\n",
        "cannot mix",
    );
    b.add(
        "by unfold on a non-spec function is rejected",
        "fn rt_f(x: i64) i64 { return x; }\nlemma bad_unfold(x: int) { calc { x == x by unfold(rt_f); } }\nfn main() i32 { return 0; }\n",
        "'unfold' in a 'calc' step requires a 'spec fn'",
    );
    b.add(
        "by unfold on an opaque spec fn does not reveal its body in a regular fn",
        "@opaque\nspec fn secret(x: int) int { return x + 1; }\nfn leak(x: i32) ensures secret(x as int) == x as int + 1 { calc { secret(x as int) == x as int + 1 by unfold(secret); } }\nfn main() i32 { return 0; }\n",
        "cannot prove",
    );
    h::expect_build_errs(b);
}

// `calc` bounded polynomial ring normalizer (`Z[vars]`) and sound bitvector fast paths
// (shift composition, unit shift cancellation, disjoint-bit OR, shift distribution) plus
// negative soundness tests for wrapping arithmetic, signed shifts, and missing guards.
@test
fn calc_poly_and_bv_fast_paths_soundness() {
    let p = cli::proj_new();
    let src = M"(lemma poly_ring_identities(n: int, p: int, e: int, a: int, b: int, q2: int, r2: int, x0: int, x1: int, y0: int, y1: int)
    ensures n * (p + e) == n * p + n * e
    ensures a * (q2 * b + r2) == q2 * (a * b) + r2 * a
    ensures (x1 * 1000000000000 + x0) * (y1 * 1000000000000 + y0) == x1 * y1 * 1000000000000000000000000 + (x1 * y0 + x0 * y1) * 1000000000000 + x0 * y0
{
    calc {
        n * (p + e)
        == n * p + n * e;
    }
    calc {
        a * (q2 * b + r2)
        == q2 * (a * b) + r2 * a;
    }
    calc {
        (x1 * 1000000000000 + x0) * (y1 * 1000000000000 + y0)
        == x1 * y1 * 1000000000000000000000000 + (x1 * y0 + x0 * y1) * 1000000000000 + x0 * y0;
    }
}

lemma poly_eclass_and_ineq(t: int, k: int, d: int, p: int, a: int, b: int, c: int, q: int)
    requires p == t * k && a >= 0 && c >= 0 && d > 0
    ensures t * (k - d) == p - t * d
    ensures a * b <= a * (b + c)
    ensures q * d < (q + 1) * d
{
    calc {
        t * (k - d)
        == t * k - t * d;
        == p - t * d;
    }
    calc {
        a * b
        <= a * (b + c);
    }
    calc {
        q * d
        < (q + 1) * d;
    }
}

lemma bv_shift_and_or_identities(x: u64, sx: i64, q: u128, a: u64, b: u64, sa: i64, sb: i64, i: usize, u: u64, v: u64)
    requires a < 64 && b < 64 && a + b < 64 && sa >= 0 && sa < 64 && sb >= 0 && sb < 64 && sa + sb < 64 && i < 127 && (u & v) == 0
    ensures x << a << b == x << a + b
    ensures x >> a >> b == x >> a + b
    ensures sx >> sa >> sb == sx >> sa + sb
    ensures 1u128 << i >> i == 1
    ensures (q | 1u128 << i) >> i == (q >> i | 1)
    ensures (q >> i | 1) << i == (q >> i << i | 1u128 << i)
    ensures (u | v) as int == u as int + v as int
{
    calc {
        x << a << b
        == x << a + b;
    }
    calc {
        x >> a >> b
        == x >> a + b;
    }
    calc {
        sx >> sa >> sb
        == sx >> sa + sb;
    }
    calc {
        1u128 << i >> i
        == 1;
    }
    calc {
        (q | 1u128 << i) >> i
        == (q >> i | 1);
    }
    calc {
        (q >> i | 1) << i
        == (q >> i << i | 1u128 << i);
    }
    calc {
        (u | v) as int
        == u as int + v as int;
    }
}

lemma bv_shift_alias_eclass(x: u64, k: u64)
    requires k >= 1 && k < 64
    ensures x << k - 1 << 1 == x << k
{
    let y = x << k - 1;
    calc {
        y << 1
        == x << k;
    }
}

fn main() i32 {
    return 0;
}
)";
    p.mkfile("main.spc", src);
    let r = p.native_build("", "main.spc");
    if !r.ok() {
        r.show();
    }
    assert(r.ok(), "valid calc poly ring and BV fast-path identities prove");
    if !cli::on_wasm() {
        let f1 = cli::superc_in(p.dir(), "fmt main.spc");
        assert(f1.ok(), "fmt succeeds on file with calc bitwise/poly steps");
        let f2 = cli::superc_in(p.dir(), "fmt --check main.spc");
        assert(f2.ok(), "fmt --check is idempotent on calc bitwise/poly steps");
        let r2 = p.native_build("", "main.spc");
        assert(r2.ok(), "formatted calc bitwise/poly steps still parse and prove");
    }
    p.free();

    let mut b = cli::Batch::new("", "");
    b.add(
        "wrapping u64 add is not equated to exact int sum by calc_poly_check",
        "lemma bad_wrap(a: u64) ensures a.wrapping_add(1) as int == a as int + 1 { calc { a.wrapping_add(1) as int == a as int + 1; } }\nfn main() i32 { return 0; }\n",
        "cannot prove this 'calc' step",
    );
    b.add(
        "signed unit shift cancellation (1i8 << 7) >> 7 == 1i8 is rejected",
        "lemma bad_signed_unit() ensures (1i8 << 7) >> 7 == 1i8 { calc { (1i8 << 7) >> 7 == 1i8; } }\nfn main() i32 { return 0; }\n",
        "cannot prove this 'calc' step",
    );
    b.add(
        "disjoint-bit OR without (a & b) == 0 is rejected",
        "lemma bad_or(u: u64, v: u64) ensures (u | v) as int == u as int + v as int { calc { (u | v) as int == u as int + v as int; } }\nfn main() i32 { return 0; }\n",
        "cannot prove this 'calc' step",
    );
    b.add(
        "strict poly inequality fails when factor may be zero",
        "lemma bad_strict(q: int, d: int) requires d >= 0 ensures q * d < (q + 1) * d { calc { q * d < (q + 1) * d; } }\nfn main() i32 { return 0; }\n",
        "cannot prove this 'calc' step",
    );
    b.add(
        "non-negative poly inequality fails when factor may be negative",
        "lemma bad_sign(a: int, b: int, c: int) requires c >= 0 ensures a * b <= a * (b + c) { calc { a * b <= a * (b + c); } }\nfn main() i32 { return 0; }\n",
        "cannot prove this 'calc' step",
    );
    b.add(
        "shift composition fails when sum of shift counts can reach bit width",
        "lemma bad_shift(x: u64, a: u64, b: u64) requires a <= 32 && b <= 32 ensures x << a << b == x << a + b { calc { x << a << b == x << a + b; } }\nfn main() i32 { return 0; }\n",
        "cannot prove that this check of ghost code holds",
    );
    b.add(
        "shift composition fails when combined shift count does not equal a + b",
        "lemma bad_shift_sum(x: u64, a: u64, b: u64) requires a < 30 && b < 30 ensures x << a << b == x << a + b + 1 { calc { x << a << b == x << a + b + 1; } }\nfn main() i32 { return 0; }\n",
        "cannot prove this 'calc' step",
    );
    h::expect_build_errs(b);
}

// Per-item (`DefId`) proof caching inside modified modules: editing 1 lemma re-proves only that item,
// inserting a lemma at line 1 preserves downstream hits, failed items are never cached, and callee
// contract or transparent spec fn edits invalidate dependents soundly.
@test
fn per_item_proof_cache_incremental_and_soundness() {
    let p = cli::proj_new();
    let cache = format("{}/cache", p.dir());
    let _env = cli::set_env("SC_CACHE_DIR", &cache);
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    let mk_src = |top: str, spec_base: str, succ_ens: str, a_ens: str, a_body: str| {
        return format(
            "{}spec fn padd(a: nat, b: nat) nat\n    decreases a\n{{\n    return if a == 0 {{ {} }} else {{ 1 + padd(a - 1, b) }};\n}}\n\nlemma padd_zero(a: nat)\n    ensures padd(a, 0) == a\n    decreases a\n{{\n    if a > 0 {{ padd_zero(a - 1); }}\n}}\n\nlemma padd_succ(a: nat, b: nat)\n    ensures {}\n    decreases a\n{{\n    if a > 0 {{ padd_succ(a - 1, b); }}\n}}\n\nlemma padd_comm(a: nat, b: nat)\n    ensures padd(a, b) == padd(b, a)\n    decreases a\n{{\n    if a == 0 {{\n        padd_zero(b);\n    }} else {{\n        padd_comm(a - 1, b);\n        padd_succ(b, a - 1);\n    }}\n}}\n\nlemma indep_a(x: int)\n    requires x >= 0\n    ensures {}\n{{{}}}\n\nlemma indep_b(x: int)\n    requires x >= 2\n    ensures x >= 1\n{{}}\n\nfn main() i32 {{ return 0; }}\n",
            top,
            spec_base,
            succ_ens,
            a_ens,
            a_body,
        );
    };
    let base_src = mk_src("", "b", "1 + padd(a, b) == padd(a, 1 + b)", "x + 1 >= 1", "");
    p.mkfile("src/main.spc", &base_src);
    let root = p.dir();

    // 1. Cold build populates both module and per-item proof caches.
    let r1 = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build");
    assert(r1.ok() && r1.out_has(", 0 from the proof record"), "cold build proves all modules");

    // 2. Edit 1 independent lemma's body: only that 1 item re-proves; the other 6 items hit cache.
    let edited_a = mk_src("", "b", "1 + padd(a, b) == padd(a, 1 + b)", "x + 1 >= 1", "\n    let _t: int = x;\n");
    p.mkfile("src/main.spc", &edited_a);
    let r2 = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build");
    assert(
        r2.ok() && r2.out_has("prove: 1 to prove") && r2.out_has("prove items: 1 to prove, 6 from the item cache"),
        "editing 1 lemma re-proves only that 1 item",
    );

    // 3. Insert a brand new lemma at line 1: symbol-based hashing preserves all 7 existing item hits.
    let top_l = "lemma inserted_top(z: int) requires z > 0 ensures z >= 1 {}\n\n";
    let inserted = mk_src(top_l, "b", "1 + padd(a, b) == padd(a, 1 + b)", "x + 1 >= 1", "\n    let _t: int = x;\n");
    p.mkfile("src/main.spc", &inserted);
    let r3 = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build");
    assert(
        r3.ok() && r3.out_has("prove: 1 to prove") && r3.out_has("prove items: 1 to prove, 7 from the item cache"),
        "inserting a lemma at line 1 preserves cache hits for all downstream items",
    );

    // 4. Soundness: breaking 1 lemma fails immediately and is never cached across retries.
    let broken_a = mk_src(top_l, "b", "1 + padd(a, b) == padd(a, 1 + b)", "x + 1 >= 99", "\n    let _t: int = x;\n");
    p.mkfile("src/main.spc", &broken_a);
    let r4 = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build");
    assert(
        r4.exit != 0 && r4.out_has("cannot prove this 'ensures' clause") && r4.out_has(
            "prove items: 1 to prove, 7 from the item cache",
        ),
        "breaking 1 lemma fails while keeping untouched items cached",
    );
    let r4b = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build");
    assert(
        r4b.exit != 0 && r4b.out_has("cannot prove this 'ensures' clause") && r4b.out_has(
            "prove items: 1 to prove, 7 from the item cache",
        ),
        "a failed item is never cached on retry",
    );

    // 5. Soundness: weakening a callee lemma's `ensures` invalidates and rejects its caller.
    let weak_callee = mk_src(
        top_l,
        "b",
        "1 + padd(a, b) == padd(a, 1 + b) || a == 7",
        "x + 1 >= 1",
        "\n    let _t: int = x;\n",
    );
    p.mkfile("src/main.spc", &weak_callee);
    let r5 = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build");
    assert(
        r5.exit != 0 && r5.out_has("cannot prove this 'ensures' clause"),
        "weakening a callee lemma contract invalidates its caller",
    );

    // 6. Soundness: editing a transparent `spec fn`'s body invalidates and rejects lemmas depending on it.
    let broken_spec = mk_src(
        top_l,
        "b + 1",
        "1 + padd(a, b) == padd(a, 1 + b)",
        "x + 1 >= 1",
        "\n    let _t: int = x;\n",
    );
    p.mkfile("src/main.spc", &broken_spec);
    let r6 = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build");
    assert(
        r6.exit != 0 && r6.out_has("cannot prove this 'ensures' clause"),
        "editing a transparent spec fn body invalidates dependent lemmas",
    );
}
