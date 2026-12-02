// Borrow-checker oracle: each generated or fixed program carries a rule-derived verdict (accept vs
// reject) and every rejection pins both STAGE_BORROWCK and its expected diagnostic substring.
// Valid cases within each family are bundled into one multi-function compile through STAGE_TYPECHECK.
import tests::harness as h;

// Zero-initialized scenario index list.
struct IdxBuf {
    pub b: [i32; 17],
}

// Per-family type prefixes.
const PRE: str = "struct P { pub a: i32, pub b: i32 }\n";
const OWN: str = "struct Own { pub id: i32 }\nextend Own as Free { fn free(self: &mut Own) { } }\n";
const CDEF: str = "struct C { pub n: i32 }\nextend C { fn bump(self: &mut C) { self.n = self.n + 1; } fn get(self: &C) i32 { return self.n; } }\n";
const CDEF2: str = "struct H { pub v: i32 }\nextend H { fn geti(self: &H) &i32 { return &self.v; } fn seti(self: &mut H, n: i32) { self.v = n; } }\n";
const SINK: str = "struct Own { pub id: i32 }\nextend Own as Free { fn free(self: &mut Own) { } }\nfn sink(v: Own) i32 { return v.id; }\n";

// Two borrow-place overlap rules: whole `p` (index 0) overlaps everything; `p.a` (1) and `p.b` (2) are disjoint.
const fn overlap(i: usize, j: usize) bool {
    return i == j || i == 0 || j == 0;
}

// An i32-valued use of reference binding `name` that borrows place `pi`: `name.a` (whole, auto-deref) or `*name`.
fn use_ref(name: str, pi: usize) String {
    if pi == 0 {
        return format("{}.a", name);
    }
    return format("*{}", name);
}

// Compile through the typechecker and assert borrowck rejects with `needle`.
fn check_reject(label: str, src: str, needle: str) {
    let c = h::compile(src, h::STAGE_TYPECHECK);
    let first = str::from_cbuf(c.first);
    if c.ok() || c.stage != h::STAGE_BORROWCK || !c.msg_has(needle) {
        eprintln("{}: stage {}: {} (expected '{}')", label, c.stage, first, needle);
    }
    assert(!c.ok() && c.stage == h::STAGE_BORROWCK && c.msg_has(needle), label);
}

// Splice prefix `pre` before `body` and assert borrowck rejects with `needle`.
fn case_reject(pre: str, body: str, label: str, needle: str) {
    let src = format("{}{}", pre, body);
    check_reject(label, &src, needle);
}

// A rule the type checker owns (immutability, temporaries, Free-typed init): `src` fails the type check
// itself, before the borrow check, with a first message holding `needle`.
fn check_rejected_by_type_check(label: str, src: str, needle: str) {
    let c = h::compile(src, h::STAGE_TYPECHECK);
    let first = str::from_cbuf(c.first);
    if c.ok() || c.stage != h::STAGE_TYPECHECK || !first.contains(needle) {
        eprintln("{}: stage {}: {}", label, c.stage, first);
    }
    assert(!c.ok() && c.stage == h::STAGE_TYPECHECK && first.contains(needle), label);
}

// Family A: aliasing: two borrows of p, both kept live. Reject iff their places overlap and at least
// one is `&mut`. Symmetry-pruned over `p.a <-> p.b`; all valid cases share one compile.
@test
fn aliasing() {
    let kinds: []str = ["", "mut "];
    let knames: []str = ["immutable", "mutable"];
    let places: []str = ["p", "p.a", "p.b"];
    let pairs: [][usize; 2] = [[0, 0], [0, 1], [1, 0], [1, 1], [1, 2]];
    let mut ok_src = String::from_str(PRE);
    let mut n_ok: usize = 0;
    for k1 in 0..kinds.len() {
        for k2 in 0..kinds.len() {
            for pi in 0..pairs.len() {
                let p1 = pairs[pi][0];
                let p2 = pairs[pi][1];
                let body = format(
                    "let mut p = P {{ a: 1, b: 2 }};\n  let b1 = &{}{};\n  let b2 = &{}{};\n  let keep = {} + {}; return keep;",
                    kinds[k1],
                    places[p1],
                    kinds[k2],
                    places[p2],
                    use_ref("b1", p1).as_str(),
                    use_ref("b2", p2).as_str(),
                );
                if !(overlap(p1, p2) && (k1 != 0 || k2 != 0)) {
                    ok_src.format_into("fn c{}() i32 {{ {} }}\n", n_ok, body.as_str());
                    n_ok += 1;
                } else {
                    let src = format("{}fn main() i32 {{ {} }}\n", PRE, body.as_str());
                    let msg = format(
                        "cannot borrow this value as {} while it is already borrowed as {}",
                        knames[k2],
                        knames[k1],
                    );
                    check_reject("aliasing", &src, &msg);
                }
            }
        }
    }
    ok_src.push_str("fn main() i32 { return 0; }\n");
    h::expect_ok("aliasing valid bundle", &ok_src);
}

// Family B: use-while-borrowed: a stored `&[mut] p<P1>` kept live across a plain READ of p<P2>.
// Reject iff the read overlaps the borrow and the borrow is `&mut`.
@test
fn use_while_borrowed() {
    let kinds: []str = ["", "mut "];
    let places: []str = ["p", "p.a", "p.b"];
    let pairs: [][usize; 2] = [[0, 0], [0, 1], [1, 0], [1, 1], [1, 2]];
    let mut ok_src = String::from_str(PRE);
    let mut n_ok: usize = 0;
    for k in 0..kinds.len() {
        for pi in 0..pairs.len() {
            let p1 = pairs[pi][0];
            let p2 = pairs[pi][1];
            let body = format(
                "let mut p = P {{ a: 1, b: 2 }};\n  let r = &{}{};\n  let y = {};\n  let keep = {}; return keep;",
                kinds[k],
                places[p1],
                places[p2],
                use_ref("r", p1).as_str(),
            );
            if !(overlap(p1, p2) && k != 0) {
                ok_src.format_into("fn c{}() i32 {{ {} }}\n", n_ok, body.as_str());
                n_ok += 1;
            } else {
                let src = format("{}fn main() i32 {{ {} }}\n", PRE, body.as_str());
                check_reject("use while borrowed", &src, "cannot use this value while it is mutably borrowed");
            }
        }
    }
    ok_src.push_str("fn main() i32 { return 0; }\n");
    h::expect_ok("use while borrowed valid bundle", &ok_src);
}

// Family C: NLL: identical to B but the reference's LAST use precedes the read, so EVERY case accepts.
@test
fn nll() {
    let kinds: []str = ["", "mut "];
    let places: []str = ["p", "p.a", "p.b"];
    let mut src = String::from_str(PRE);
    let mut n: usize = 0;
    for k in 0..kinds.len() {
        for p1 in 0..places.len() {
            for p2 in 0..places.len() {
                src.format_into(
                    "fn c{}() i32 {{ let mut p = P {{ a: 1, b: 2 }};\n  let r = &{}{};\n  let used = {};\n  let y = {}; return used; }}\n",
                    n,
                    kinds[k],
                    places[p1],
                    use_ref("r", p1).as_str(),
                    places[p2],
                );
                n += 1;
            }
        }
    }
    src.push_str("fn main() i32 { return 0; }\n");
    h::expect_ok("nll bundle", &src);
}

// Family D: moves under a borrow on a Free type. Reject iff the move happens while the borrow is live.
@test
fn moves() {
    case_reject(
        OWN,
        "fn main() i32 { let s = Own { id: 1 }; let r = &s; let t = s; let keep = r.id; return t.id + keep; }\n",
        "move s while &s live",
        "cannot move this value while it is borrowed",
    );
    h::expect_ok(
        "move s after &s dead (NLL)",
        format(
            "{}fn main() i32 {{ let s = Own {{ id: 1 }}; let r = &s; let keep = r.id; let t = s; return t.id + keep; }}\n",
            OWN,
        ).as_str(),
    );
}

// Family E: lifetimes / dangling returns and their safe counterparts.
@test
fn lifetimes() {
    let ret_local = "returning a pointer/reference to a local variable, which does not outlive the call";
    check_reject(
        "missing lifetime elision",
        "fn f() &i32 { let x = 5; return &x; }\nfn main() i32 { return *f(); }\n",
        "missing lifetime specifier",
    );
    check_reject(
        "return &local",
        "fn f(_: &i32) &i32 { let x = 5; return &x; }\nfn main() i32 { let a = 1; return *f(&a); }\n",
        ret_local,
    );
    check_reject(
        "return stored ref to local",
        "fn f(_: &i32) &i32 { let x = 5; let r = &x; return r; }\nfn main() i32 { let a = 1; return *f(&a); }\n",
        ret_local,
    );
    check_reject(
        "return ref chained to local",
        "fn f(_: &i32) &i32 { let x = 5; let r = &x; let s = r; return s; }\nfn main() i32 { let a = 1; return *f(&a); }\n",
        ret_local,
    );
    check_reject(
        "return &by-value param",
        "fn f(x: i32, _: &i32) &i32 { return &x; }\nfn main() i32 { let a = 1; return *f(5, &a); }\n",
        "returning a pointer/reference to a function parameter, which does not outlive the call",
    );
    check_reject(
        "return &field of local",
        "struct Q { pub a: i32 }\nfn f(_: &i32) &i32 { let q = Q { a: 1 }; return &q.a; }\nfn main() i32 { let a = 1; return *f(&a); }\n",
        ret_local,
    );
    h::expect_ok(
        "lifetimes valid bundle",
        "fn f1(x: &i32) &i32 { return x; }\nfn f2(x: &i32) &i32 { let r = x; return r; }\nfn main() i32 { let v = 5; return *f1(&v) + *f2(&v); }\n",
    );
}

// Family F: scope-scoped borrows and disjoint-field mutation: valid patterns the checker must ACCEPT.
@test
fn valid_patterns() {
    h::expect_ok(
        "valid patterns bundle",
        format(
            "{}fn add2(x: &mut i32, y: &mut i32) i32 {{ return *x + *y; }}\nfn c0() i32 {{ let mut x = 5; {{ let r = &mut x; *r = 1; }} let y = x; return y; }}\nfn c1() i32 {{ let mut p = P {{ a: 1, b: 2 }}; return add2(&mut p.a, &mut p.b); }}\nfn c2() i32 {{ let mut x = 5; let a = &mut x; *a = 2; let b = &x; return *b; }}\nfn c3() i32 {{ let x = 5; let a = &x; let b = &x; let c = &x; return *a + *b + *c; }}\nfn main() i32 {{ return c0() + c1() + c2() + c3(); }}\n",
            PRE,
        ).as_str(),
    );
}

// Family G: the gaps closed after the first audit: implicit method-receiver borrows, assign-while-borrowed,
// reborrows, returned-reference provenance, moves across a loop back-edge; each with its valid counterpart.
@test
fn closed_gaps() {
    let asg = "cannot assign to this value while it is borrowed";
    case_reject(
        CDEF,
        "fn main() i32 { let mut c = C { n: 0 }; let r = &c; c.bump(); return r.n; }\n",
        "method &mut self while &c live",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
    case_reject(
        CDEF,
        "fn main() i32 { let mut c = C { n: 0 }; let r = &mut c; let v = c.get(); return v + r.n; }\n",
        "method &self read while &mut c live",
        "cannot use this value while it is mutably borrowed",
    );
    check_reject("assign x while &x live", "fn main() i32 { let mut x = 5; let r = &x; x = 9; return *r; }\n", asg);
    check_reject(
        "mutate origin while reborrow live",
        "fn main() i32 { let mut x = 5; let r = &mut x; let s = &*r; x = 9; return *s; }\n",
        asg,
    );
    check_reject(
        "assign the referent while a reborrow through a reassigned reference is live",
        "fn main() i32 { let mut x = 5; let y = 6; let mut r = &x; let s = &*r; r = &y; x = 9; return *s + *r; }\n",
        asg,
    );
    check_reject(
        "assign arg while call-result ref live",
        "fn pick(a: &i32) &i32 { return a; }\nfn main() i32 { let mut x = 5; let r = pick(&x); x = 9; return *r; }\n",
        asg,
    );
    case_reject(
        SINK,
        "fn main() i32 { let s = Own { id: 1 }; let mut i = 0; while i < 3 { let k = sink(s); i = i + 1; } return 0; }\n",
        "move in loop, no reassign",
        "use of moved value",
    );
    check_reject(
        "read scrutinee while &mut payload binding live",
        "enum E { V(i32) }\nfn main() i32 { let mut e = E::V(1); let r = switch &mut e { V(y) => y, }; let z = switch &e { V(q) => *q, }; *r = 2; return z; }\n",
        "cannot borrow this value as immutable while it is already borrowed as mutable",
    );
    check_reject(
        "assign arg while tuple-destructured ref live",
        "fn split<'a>(a: &'a mut i32, b: &'a mut i32) (&'a i32, &'a i32) { return (a, b); }\nfn main() i32 { let mut x = 5; let mut y = 6; let (r, s) = split(&mut x, &mut y); x = 9; return *r + *s; }\n",
        asg,
    );
    let mut ok = String::from_str(CDEF);
    ok.push_str(SINK);
    ok.push_str(
        "struct N { pub v: Vector<String> }\nextend N as Index<String, []String> {\n    pub fn index(self: &Self, i: usize) &String { return &self.v[i]; }\n    pub fn index_range(self: &Self, r: Range<usize>) []String { return self.v[r.start..r.end]; }\n}\nenum E { V(i32) }\nfn split<'a>(a: &'a mut i32, b: &'a mut i32) (&'a i32, &'a i32) { return (a, b); }\nfn dm(a: i32, b: i32) (i32, i32) { return (a / b, a % b); }\nfn c0() i32 { let mut v = Vector::<i32>::new(); v.push(1); v.push(v.len() as i32); return v.len() as i32; }\nfn c1() i32 { let mut c = C { n: 0 }; let r = &c; let v = r.n; c.bump(); return v + c.get(); }\nfn c2() i32 { let mut x = 5; let r = &x; let v = *r; x = 9; return x + v; }\nfn c3() i32 { let x = 5; let y = 6; let mut r = &x; let s = &*r; r = &y; return *s + *r; }\nfn c4() i32 { let mut x = 5; let mut y = 6; let mut r = &mut x; let s = &mut *r; r = &mut y; *s = 1; *r = 2; return x + y; }\nfn c5() i32 { let mut n = N { v: Vector::<String>::new() }; n.v.push(String::from_str(\"a\")); let mut ks = Vector::<str>::new(); for i in 0..n.v.len() { ks.push(n[i].as_str()); } return ks[0].len() as i32 - 1; }\nfn c6() i32 { let mut s = Own { id: 1 }; let mut i = 0; while i < 3 { let k = sink(s); s = Own { id: 2 }; i = i + 1; } return 0; }\nfn c7() i32 { let mut s = Own { id: 1 }; let a = sink(s); s = Own { id: 2 }; let b = sink(s); return a + b; }\nfn c8() i32 { let e = E::V(1); let n = switch &e { V(y) => *y, }; return n; }\nfn c9() i32 { let mut x = 5; let mut y = 6; { let (r, s) = split(&mut x, &mut y); let v = *r + *s; } x = 9; return x; }\nfn c10() i32 { let mut x = 5; let (q, r) = dm(17, 5); x = 9; return q + r + x; }\nfn main() i32 { return c0() + c1() + c2() + c3() + c4() + c5() + c6() + c7() + c8() + c9() + c10(); }\n",
    );
    h::expect_ok("closed_gaps valid bundle", &ok);
}

// Family J: reference-binding semantics (second-audit fixes): reassign rebinds (A1), &mut moves / & copies
// (A2), a reborrow freezes its origin (A3), field-through-&mut is tracked (A4), constant array slots are
// disjoint (B5). Each rejection checks its exact diagnostic; valid counterparts share one compile.
@test
fn ref_semantics() {
    let use_mut = "cannot use this value while it is mutably borrowed";
    let mut_mut = "cannot borrow this value as mutable while it is already borrowed as mutable";
    let asg = "cannot assign to this value while it is borrowed";
    check_reject(
        "A1 reassigned ref aliases new target",
        "fn main() i32 { let mut x = 0; let mut y = 0; let mut r = &mut x; r = &mut y; let b = y; return *r + b; }\n",
        use_mut,
    );
    check_reject(
        "A1 reassign ref that had no prior borrow",
        "fn g(p: &mut i32) i32 { let mut y = 0; let mut r = p; r = &mut y; let b = y; return *r + b; }\nfn main() i32 { let mut x = 0; return g(&mut x); }\n",
        use_mut,
    );
    check_reject(
        "A2 copy of &mut moves it",
        "fn main() i32 { let mut x = 0; let r1 = &mut x; let r2 = r1; *r1 = 1; *r2 = 2; return x; }\n",
        "use of moved value",
    );
    check_reject(
        "A2 copied & keeps origin tracked",
        "fn main() i32 { let mut x = 0; let r1 = &x; let r2 = r1; x = 9; return *r1 + *r2; }\n",
        asg,
    );
    check_reject(
        "A3 use origin while reborrow live",
        "fn main() i32 { let mut x = 0; let r = &mut x; let r2 = &mut *r; *r = 1; return *r2; }\n",
        asg,
    );
    case_reject(
        PRE,
        "fn main() i32 { let mut p = P { a: 1, b: 2 }; let r = &mut p; let x = &mut r.a; let y = &mut r.a; return *x + *y; }\n",
        "A4 two &mut same field through ref",
        mut_mut,
    );
    case_reject(
        PRE,
        "fn main() i32 { let mut p = P { a: 1, b: 2 }; let r = &mut p; let x = &mut r.a; let v = r.a; return *x + v; }\n",
        "A4 read field through ref while &mut field live",
        use_mut,
    );
    case_reject(
        PRE,
        "fn main() i32 { let mut p = P { a: 1, b: 2 }; let r = &mut p; let x = &mut r.a; let z = &mut *r; return *x + z.a; }\n",
        "A4 whole reborrow overlaps field reborrow",
        mut_mut,
    );
    check_reject(
        "B5 same constant slot conflicts",
        "fn main() i32 { let mut a = [1, 2, 3]; let x = &mut a[0]; let y = &mut a[0]; return *x + *y; }\n",
        mut_mut,
    );
    check_reject(
        "B5 variable indices conservative",
        "fn main() i32 { let mut a = [1, 2, 3]; let i = 0; let j = 1; let x = &mut unsafe a[i]; let y = &mut unsafe a[j]; return *x + *y; }\n",
        mut_mut,
    );
    h::expect_ok(
        "ref_semantics valid bundle",
        format(
            "{}fn c0() i32 {{ let mut x = 0; let mut y = 0; let mut r = &mut x; r = &mut y; let a = x; return *r + a; }}\nfn c1() i32 {{ let x = 0; let r1 = &x; let r2 = r1; let a = *r1; let b = *r2; return a + b; }}\nfn c2() i32 {{ let mut x = 0; let r = &mut x; {{ let r2 = &mut *r; *r2 = 1; }} *r = 2; return *r; }}\nfn c3() i32 {{ let mut p = P {{ a: 1, b: 2 }}; let r = &mut p; let x = &mut r.a; let y = &mut r.b; return *x + *y; }}\nfn c4() i32 {{ let mut a = [1, 2, 3]; let x = &mut a[0]; let y = &mut a[1]; return *x + *y; }}\nfn c5() i32 {{ let mut a = [1, 2, 3]; let x = &mut a[0]; let v = a[1]; return *x + v; }}\nfn main() i32 {{ return c0() + c1() + c2() + c3() + c4() + c5(); }}\n",
            PRE,
        ).as_str(),
    );
}

// Family K: third-audit fixes: binding-scoped borrow regions, dangling stored refs, method-returned ref
// tracking, flow-accurate return-escape, `move` transparency, loop-aware definite-init, free-through-ref,
// places through ref params, union aliasing, tuple-let roots, same-call double use, unaddressable temporaries,
// defer replay, sub-statement NLL, `&mut`-out-param init. Each rejection paired with its nearest valid program.
@test
fn third_audit() {
    let mut_imm = "cannot borrow this value as mutable while it is already borrowed as immutable";
    let uninit = "use of possibly uninitialized value";
    check_reject(
        "K1 inner-scope rebind keeps borrow",
        "fn main() i32 { let mut x = 1; let y = 2; let mut r = &y; { r = &x; } let m = &mut x; return *r + *m; }\n",
        mut_imm,
    );
    check_reject(
        "K2 stored ref outlives referent",
        "fn main() i32 { let x = 1; let mut r = &x; { let y = 2; r = &y; } return *r; }\n",
        "borrowed value does not live long enough: it is destroyed at the end of this block while a reference to it is still stored",
    );
    case_reject(
        CDEF2,
        "fn main() i32 { let mut h = H { v: 1 }; let r = h.geti(); h.seti(5); return *r; }\n",
        "K3 mutate while method-returned ref live",
        mut_imm,
    );
    check_reject(
        "K4 return ref reassigned to local",
        "fn f(p: &i32) &i32 { let mut r = p; let x = 1; r = &x; return r; }\nfn main() i32 { let v = 5; return *f(&v); }\n",
        "returning a pointer/reference to a local variable, which does not outlive the call",
    );
    case_reject(
        OWN,
        "fn main() i32 { let s = Own { id: 1 }; let t = move s; let u = s; return t.id + u.id; }\n",
        "K5 move keyword still moves",
        "use of moved value",
    );
    check_reject(
        "K6 init only inside while",
        "fn main() i32 { let mut x: i32; let c = false; while c { x = 1; } return x; }\n",
        uninit,
    );
    check_reject(
        "K8 overlapping reborrows through param",
        "fn f(p: &mut i32) i32 { let a = &mut *p; let b = &mut *p; return *a + *b; }\nfn main() i32 { let mut x = 0; return f(&mut x); }\n",
        "cannot borrow this value as mutable while it is already borrowed as mutable",
    );
    check_reject(
        "K9 union members alias",
        "union U { pub a: i32, pub b: f32 }\nfn main() i32 { let mut u = U { a: 1 }; let r = &u.a; let m = &mut u.b; *m = 2.0; return *r; }\n",
        mut_imm,
    );
    check_reject(
        "K10 tuple element double &mut",
        "fn two() (i32, i32) { return (1, 2); }\nfn main() i32 { let mut (a, b) = two(); let r = &a; let m = &mut a; *m = 9; return *r + b; }\n",
        mut_imm,
    );
    case_reject(
        OWN,
        "fn g(v: Own, m: &mut Own) i32 { return v.id + m.id; }\nfn main() i32 { let mut s = Own { id: 1 }; return g(s, &mut s); }\n",
        "K11 move + &mut same value in one call",
        "use of moved value",
    );
    case_reject(
        OWN,
        "fn g(v: Own, w: Own) i32 { return v.id + w.id; }\nfn main() i32 { let s = Own { id: 1 }; return g(s, s); }\n",
        "K11 move same value twice in one call",
        "use of moved value",
    );
    let k12 = format(
        "{}fn make() P {{ return P {{ a: 1, b: 2 }}; }}\nfn main() i32 {{ let r = &make(); return r.a; }}\n",
        PRE,
    );
    check_rejected_by_type_check("K12 address of call result", &k12, "cannot take the address of a temporary value");
    case_reject(
        OWN,
        "fn main() i32 { let mut s = Own { id: 1 }; defer s.free(); defer s.free(); return 0; }\n",
        "K13 two defers free one value",
        "use after free",
    );
    check_reject(
        "K14 use after keeps borrow live",
        "fn f(v: i32, m: &mut i32) i32 { *m = v; return *m; }\nfn main() i32 { let mut x = 1; let r = &x; let v = f(*r, &mut x); return v + *r; }\n",
        mut_imm,
    );
    check_reject(
        "K15 &mut of an uninitialized value is a use",
        "fn init(p: &mut i32) { *p = 42; }\nfn main() i32 { let mut x: i32; init(&mut x); return x; }\n",
        uninit,
    );
    check_reject(
        "K15 shared borrow does not init",
        "fn peek(p: &i32) i32 { return *p; }\nfn main() i32 { let x: i32; let v = peek(&x); return x + v; }\n",
        uninit,
    );
    let mut ok = String::from_str(PRE);
    ok.push_str(OWN);
    ok.push_str(CDEF2);
    ok.push_str(
        "union U { pub a: i32, pub b: f32 }\nfn k4(p: &i32) &i32 { let x = 1; let mut r = &x; r = p; return r; }\nfn kill(o: &mut Own) { o.free(); }\nfn k8(p: &mut P) i32 { let a = &mut p.a; let b = &mut p.b; return *a + *b; }\nfn two() (i32, i32) { return (1, 2); }\nfn k11(v: Own, w: Own) i32 { return v.id + w.id; }\nfn k14(v: i32, m: &mut i32) { *m = v; }\nfn c0() i32 { let mut x = 1; let y = 2; let mut r = &y; { r = &x; } let v = *r; let m = &mut x; *m = 3; return v; }\nfn c1() i32 { let y = 2; let x = 1; let mut r = &x; { r = &y; } return *r; }\nfn c2() i32 { let mut h = H { v: 1 }; let v = *h.geti(); h.seti(5); return v + h.v; }\nfn c3() i32 { let v = 5; return *k4(&v); }\nfn c4() i32 { let s = Own { id: 1 }; let t = move s; return t.id; }\nfn c5() i32 { let mut x: i32; do { x = 1; } while false; return x; }\nfn c6() i32 { let mut s = Own { id: 1 }; kill(&mut s); return 0; }\nfn c7() i32 { let mut q = P { a: 1, b: 2 }; return k8(&mut q); }\nfn c8() i32 { let u = U { a: 1 }; let r = &u.a; let s = &u.a; return *r + *s; }\nfn c9() i32 { let mut (a, b) = two(); let r = &a; let v = *r; let m = &mut a; *m = 9; return v + b; }\nfn c10() i32 { let s = Own { id: 1 }; let u = Own { id: 2 }; return k11(s, u); }\nfn c11() i32 { let r = &P { a: 1, b: 2 }; return r.a; }\nfn c12() i32 { let mut s = Own { id: 1 }; defer s.free(); let v = s.id; return v; }\nfn c13() i32 { let mut x = 1; let r = &x; k14(*r, &mut x); return x; }\nfn c14() i32 { let mut x = 5; let r = &x; x = *r + 1; return x; }\nfn main() i32 { return c0() + c1() + c2() + c3() + c4() + c5() + c6() + c7() + c8() + c9() + c10() + c11() + c12() + c13() + c14(); }\n",
    );
    h::expect_ok("third_audit valid bundle", &ok);
}

// Family H: THREE simultaneous borrows of one variable, all kept live. Valid iff every overlapping pair
// is shared+shared. Symmetry-pruned (`[2, 1, 2]` mirrors `[1, 2, 1]`; for `[1, 1, 2]` and `[2, 2, 2]`,
// `(k1, k2) != (0, 0)` fails at `b2` identically to Family A so only `k1 == 0 && k2 == 0` tests 3-borrow interaction).
@test
fn aliasing3() {
    let kinds: []str = ["", "mut "];
    let places: []str = ["p", "p.a", "p.b"];
    let triples: [][usize; 3] = [[1, 2, 1], [1, 2, 0], [0, 1, 2], [1, 1, 2], [2, 2, 2]];
    let mut ok_src = String::from_str(PRE);
    let mut n_ok: usize = 0;
    for k1 in 0..kinds.len() {
        for k2 in 0..kinds.len() {
            for k3 in 0..kinds.len() {
                for t in 0..triples.len() {
                    if t >= 3 && (k1 != 0 || k2 != 0) {
                        continue;
                    }
                    let p1 = triples[t][0];
                    let p2 = triples[t][1];
                    let p3 = triples[t][2];
                    let body = format(
                        "let mut p = P {{ a: 1, b: 2 }};\n  let b1 = &{}{};\n  let b2 = &{}{};\n  let b3 = &{}{};\n  let keep = {} + {} + {}; return keep;",
                        kinds[k1],
                        places[p1],
                        kinds[k2],
                        places[p2],
                        kinds[k3],
                        places[p3],
                        use_ref("b1", p1).as_str(),
                        use_ref("b2", p2).as_str(),
                        use_ref("b3", p3).as_str(),
                    );
                    let bad = overlap(p1, p2) && (k1 != 0 || k2 != 0) || overlap(p1, p3) && (k1 != 0 || k3 != 0) || overlap(
                        p2,
                        p3,
                    ) && (k2 != 0 || k3 != 0);
                    if !bad {
                        ok_src.format_into("fn c{}() i32 {{ {} }}\n", n_ok, body.as_str());
                        n_ok += 1;
                    } else {
                        let src = format("{}fn main() i32 {{ {} }}\n", PRE, body.as_str());
                        check_reject("aliasing3", &src, "cannot borrow this value as ");
                    }
                }
            }
        }
    }
    ok_src.push_str("fn main() i32 { return 0; }\n");
    h::expect_ok("aliasing3 valid bundle", &ok_src);
}

// Self-contained scenario bodies (each a function body returning i32) with a known verdict, drawn from the
// tricky valid cases and the closed-gap rejections. N_SNIPPET = 16.
const fn snippet_body(i: i32) str<'static> {
    return switch i {
        0 => "let mut x = 0; let a = &x; let b = &x; return *a + *b;",
        1 => "let mut x = 0; let r = &mut x; *r = 1; let y = x; return y;",
        2 => "let mut p = P { a: 1, b: 2 }; let ra = &mut p.a; let rb = &mut p.b; return *ra + *rb;",
        3 => "let mut x = 0; { let r = &mut x; *r = 1; } let y = x; return y;",
        4 => "let mut v = Vector::<i32>::new(); v.push(1); v.push(v.len() as i32); return v.len() as i32;",
        5 => "let mut x = 0; let r = &x; let s = &mut x; return *r + *s;",
        6 => "let mut x = 0; let r = &mut x; let y = x; return *r + y;",
        7 => "let mut x = 0; let r = &x; x = 9; return *r;",
        8 => "let mut x = 0; let mut y = 0; let mut r = &mut x; r = &mut y; let a = x; return *r + a;",
        9 => "let x = 0; let r1 = &x; let r2 = r1; return *r1 + *r2;",
        10 => "let mut x = 0; let r = &mut x; { let r2 = &mut *r; *r2 = 1; } *r = 2; return *r;",
        11 => "let mut p = P { a: 1, b: 2 }; let r = &mut p; let x = &mut r.a; let y = &mut r.b; return *x + *y;",
        12 => "let mut a = [1, 2, 3]; let x = &mut a[0]; let y = &mut a[1]; return *x + *y;",
        13 => "let mut x = 0; let r1 = &mut x; let r2 = r1; *r1 = 1; return *r2;",
        14 => "let mut x = 0; let r = &mut x; let r2 = &mut *r; *r = 1; return *r2;",
        15 => "let mut p = P { a: 1, b: 2 }; let r = &mut p; let x = &mut r.a; let y = &mut r.a; return *x + *y;",
        _ => "",
    };
}

// The expected diagnostic substring for invalid snippets (empty means valid).
const fn snippet_err(i: i32) str<'static> {
    return switch i {
        5 => "cannot borrow this value as mutable while it is already borrowed as immutable",
        6 => "cannot use this value while it is mutably borrowed",
        7 => "cannot assign to this value while it is borrowed",
        13 => "use of moved value",
        14 => "cannot assign to this value while it is borrowed",
        15 => "cannot borrow this value as mutable while it is already borrowed as mutable",
        _ => "",
    };
}

// Bundle snippets idx[0..n) into one program (each its own function; main sums them) and assert the verdict:
// accepted iff EVERY bundled snippet is individually valid; otherwise rejected with the invalid snippet's diagnostic.
fn bundle(idx: *const i32, n: i32, label: str) {
    let mut src = String::from_str(PRE);
    let mut calls = String::new();
    let mut needle: str = "";
    for i in 0..n {
        let bi = unsafe idx[i as usize];
        src.format_into("fn s{}() i32 {{ {} }}\n", i, snippet_body(bi));
        if i != 0 {
            calls.push_str(" + ");
        }
        calls.format_into("s{}()", i);
        let e = snippet_err(bi);
        if e.len() > 0 && needle.len() == 0 {
            needle = e;
        }
    }
    if n == 0 {
        calls.push_str("0");
    }
    src.format_into("fn main() i32 {{ return {}; }}\n", calls.as_str());
    if needle.len() == 0 {
        h::expect_ok(label, &src);
    } else {
        check_reject(label, &src, needle);
    }
}

// Family I: composition: independent scenarios must not interfere, an invalid one must not be masked by
// valids, and per-function borrow state must not leak between them.
@test
fn composition() {
    // All valids bundled -> accept.
    let mut av = IdxBuf {};
    let mut nv: i32 = 0;
    for i in 0..16 {
        if snippet_err(i).len() == 0 {
            unsafe av.b[nv as usize] = i;
            nv = nv + 1;
        }
    }
    bundle(&av.b[0], nv, "bundle: all valid scenarios");

    // Every invalid snippet, surrounded by all the valids -> reject.
    for j in 0..16 {
        if snippet_err(j).len() > 0 {
            let mut idx = IdxBuf {};
            let mut k: i32 = 0;
            for t in 0..nv {
                unsafe idx.b[k as usize] = unsafe av.b[t as usize];
                k = k + 1;
            }
            unsafe idx.b[k as usize] = j;
            k = k + 1;
            bundle(&idx.b[0], k, format("bundle: valids + invalid #{}", j).as_str());
        }
    }

    // Every invalid snippet FIRST, then all the valids -> reject: the order does not mask it either.
    for j in 0..16 {
        if snippet_err(j).len() > 0 {
            let mut idx = IdxBuf {};
            idx.b[0] = j;
            for t in 0..nv {
                unsafe idx.b[(t + 1) as usize] = unsafe av.b[t as usize];
            }
            bundle(&idx.b[0], nv + 1, format("bundle: invalid #{} + valids", j).as_str());
        }
    }
}

// Split declaration/initialization of immutable bindings: `let x: T;` followed by exactly one
// assignment on every path. The borrow checker's late-init set enforces assign-once; loops and
// maybe-assigned paths reject; Free-typed bindings keep requiring an initializer (RAII).
@test
fn split_init() {
    h::expect_ok(
        "split init valid bundle",
        "fn c0() i32 { let x: i32; x = 5; return x - 5; }\nfn pick(c: bool) i32 { let x: i32; if c { x = 1; } else { x = 2; } return x; }\nfn sw(v: i32) i32 { let x: i32; switch v { 1 => { x = 10; }, _ => { x = 20; } } return x; }\nfn main() i32 { return c0() + pick(true) + sw(1); }\n",
    );
    check_reject(
        "split init assign twice",
        "fn main() i32 { let x: i32; x = 5; x = 6; return x; }\n",
        "cannot assign twice to an immutable binding; declare it 'let mut'",
    );
    check_reject(
        "split init maybe then assign",
        "fn f(c: bool) i32 { let x: i32; if c { x = 1; } x = 2; return x; }\nfn main() i32 { return f(false); }\n",
        "cannot assign twice to an immutable binding; declare it 'let mut'",
    );
    check_reject(
        "split init inside loop",
        "fn main() i32 { let x: i32; let mut i = 0; while i < 3 { x = i; i = i + 1; } return x; }\n",
        "cannot initialize an immutable binding inside a loop it was declared outside of",
    );
    check_reject(
        "split decl use before init",
        "fn main() i32 { let x: i32; return x; }\n",
        "use of possibly uninitialized value",
    );
    check_rejected_by_type_check(
        "split init free-typed rejected",
        "fn main() i32 { let v: Vector<i64>; v = Vector::<i64>::new(); let _ = &v; return 0; }\n",
        "a Free-typed binding must be initialized when declared",
    );
    check_rejected_by_type_check(
        "assign to initialized immutable still rejected",
        "fn main() i32 { let x: i32 = 1; x = 2; return x; }\n",
        "cannot assign to this expression",
    );
}

// Specific rejection diagnostics by message. Pins the exact wording of rules outside the generated
// families, including out-parameter escape and partial field moves out of Free structs.
@test
fn rejection_messages() {
    h::expect_err_msg(
        "move out of const",
        "struct O { pub id: i32 }\nextend O as Free { fn free(self: &mut O) {} }\nconst S: O = O { id: 1 };\nfn take(v: O) i32 { return v.id; }\nfn main() i32 { return take(S); }\n",
        "cannot move a value out of a 'const' binding",
    );
    h::expect_err_msg(
        "free through a borrow",
        "struct O { pub id: i32 }\nextend O as Free { fn free(self: &mut O) {} }\nfn main() i32 { let mut o = O { id: 1 }; let r = &mut o; r.free(); return 0; }\n",
        "cannot free a borrowed value",
    );
    h::expect_err_msg(
        "immutable init inside a loop",
        "fn main() i32 { let x: i32; for _i in 0..2 { x = 1; } return 0; }\n",
        "cannot initialize an immutable binding inside a loop it was declared outside of",
    );
    h::expect_err_msg(
        "move a value captured by an enclosing closure",
        "struct O { pub id: i32 }\nextend O as Free { fn free(self: &mut O) {} }\nfn main() i32 { let o = O { id: 1 }; let f = || { let g = || { let t = o; let _ = t.id; }; g(); }; f(); return 0; }\n",
        "cannot take ownership of a value also captured by an enclosing closure",
    );
    h::expect_err_msg(
        "return lifetime cannot be inferred",
        "struct T { pub a: i32 }\nfn pick(x: &T, y: &T) &T { return x; }\nfn main() i32 { return 0; }\n",
        "missing lifetime specifier",
    );
    h::expect_err_msg(
        "mutable borrow while shared borrow is live",
        "fn main() i32 { let mut v = 1; let a = &v; let b = &mut v; *b = 2; let _ = *a; return 0; }\n",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
    h::expect_err_msg(
        "two mutable borrows of one place",
        "fn main() i32 { let mut x = 1; let a = &mut x; let b = &mut x; *a = 2; *b = 3; return 0; }\n",
        "cannot borrow this value as mutable while it is already borrowed as mutable",
    );
    h::expect_err_msg(
        "out-parameter store escapes local",
        "fn f(out: &mut &i32) { let x = 1;\n*out = &x;\n}\nfn main() i32 { let g = 5; let mut slot: &i32 = &g; f(&mut slot); return *slot; }\n",
        "borrowed value does not live long enough: it is stored into caller-visible data whose lifetime it is not declared to outlive",
    );
    h::expect_err_msg(
        "partial field move out of a Free struct",
        "struct P { pub a: String, pub b: String }\nfn takes(s: String) { s.free(); }\nfn takep(p: P) { let _ = p; }\nfn main() i32 { let p = P { a: String::new(), b: String::new() };\ntakes(p.a);\ntakep(p);\nreturn 0; }\n",
        "cannot move a field out of a value implementing Free",
    );
    h::expect_err_msg(
        "return-position field move out of a Free struct",
        "struct Q { pub a: String, pub b: String }\nfn f(q: Q) String {\nreturn q.a;\n}\nfn main() i32 { let q = Q { a: String::new(), b: String::new() }; f(q).free(); return 0; }\n",
        "cannot move a field out of a value implementing Free",
    );
}

// `n` borrows of one local, all live across an `if` (every one is read after it).
fn many_borrows_src(n: i32) String {
    let mut s = String::from_str("fn main() i32 {\n    let x: i32 = 1;\n");
    for i in 0..n {
        s.push_str(format("    let r{} = &x;\n", i).as_str());
    }
    s.push_str("    let mut t = 0;\n    if x > 0 { t = 1; } else { t = 2; }\n");
    for i in 0..n {
        s.push_str(format("    t = t + *r{};\n", i).as_str());
    }
    s.push_str("    return t;\n}\n");
    return s;
}

// A branch snapshot holds every borrow the live state can hold; past the table's capacity the
// function is rejected with a named limit instead of losing borrows.
@test
fn many_live_borrows_across_a_branch() {
    let ok = many_borrows_src(100);
    h::expect_ok("100 live borrows across an if", &ok);
    let over = many_borrows_src(300);
    h::expect_err_msg("300 live borrows", &over, "exceeds the borrow checker's limit of 256 live borrows");
}

// Ownership derived through nested generic instances: `W<W<String>>`, and `S<String>` whose member
// names `W<T>`, own their String, so a second move is an error and a single move frees it once.
@test
fn nested_generic_instances_own_their_members() {
    let wdecl = "struct W<T> { pub a: T }\nstruct S<T> { pub a: W<T> }\n";
    let mut twice = String::from_str(wdecl);
    twice.push_str(
        "fn take(w: W<W<String>>) i32 { return w.a.a.len() as i32; }\nfn main() i32 { let x = W::<W<String>> { a: W::<String> { a: String::from_str(\"abc\") } }; let n = take(x); return n + take(x); }\n",
    );
    h::expect_err_msg("W<W<String>> moved twice", &twice, "use of moved value");
    let mut twice_s = String::from_str(wdecl);
    twice_s.push_str(
        "fn take(w: S<String>) i32 { return w.a.a.len() as i32; }\nfn main() i32 { let x = S::<String> { a: W::<String> { a: String::from_str(\"abc\") } }; let n = take(x); return n + take(x); }\n",
    );
    h::expect_err_msg("S<String> moved twice", &twice_s, "use of moved value");
}

// A `&mut` reference passed to a `&mut self` method whose result grants write is an exclusive
// reborrow of its pointee: the result's loan conflicts with every later use of the pointee while the
// result lives, as an autoref of the pointee (`(*src).index_mut(..)`) or a local's does. A use after
// the result's last use, and shared calls, stay accepted.
@test
fn reborrow_through_a_mut_reference_argument() {
    let pre = "fn main() i32 { let mut v = Vector::<i32>::new(); v.push(1); return f(&mut v); }\n";
    h::expect_err_msg(
        "index_mut then at",
        format(
            "{}fn f(src: &mut Vector<i32>) i32 {{ let d = src.index_mut(0); let r = src.at(0); *d = 5; return *r; }}\n",
            pre,
        ).as_str(),
        "cannot borrow this value as immutable while it is already borrowed as mutable",
    );
    h::expect_err_msg(
        "index_mut then len",
        format(
            "{}fn f(src: &mut Vector<i32>) i32 {{ let d = src.index_mut(0); let n = src.len(); *d = n as i32; return 0; }}\n",
            pre,
        ).as_str(),
        "cannot use this value while it is mutably borrowed",
    );
    let push = h::compile(
        format(
            "{}fn f(src: &mut Vector<i32>) i32 {{ let d = src.index_mut(0); src.push(2); *d = 3; return 0; }}\n",
            pre,
        ).as_str(),
        h::STAGE_TYPECHECK,
    );
    assert(
        !push.ok() && push.stage == h::STAGE_BORROWCK && push.msg_has(
            "cannot use this value while it is mutably borrowed",
        ),
        "index_mut then push",
    );
    assert(!push.msg_has("immutable"), "the reborrow is named mutable");
    h::expect_err_msg(
        "explicit deref, index_mut then len",
        format(
            "{}fn f(src: &mut Vector<i32>) i32 {{ let d = (*src).index_mut(0); let n = src.len(); *d = n as i32; return 0; }}\n",
            pre,
        ).as_str(),
        "cannot use this value while it is mutably borrowed",
    );
    h::expect_err_msg(
        "local, index_mut then len",
        "fn main() i32 { let mut v = Vector::<i32>::new(); v.push(1); let d = v.index_mut(0); let n = v.len(); *d = n as i32; return 0; }\n",
        "cannot use this value while it is mutably borrowed",
    );
    h::expect_ok(
        "reborrow valid bundle",
        "fn f1(src: &mut Vector<i32>) i32 { let d = src.index_mut(0); *d = 3; src.push(2); return *src.at(0) + src.len() as i32; }\nfn f2(src: &mut Vector<i32>) i32 { let r = src.at(0); let n = src.len(); return *r + n as i32; }\nfn main() i32 { let mut v = Vector::<i32>::new(); v.push(1); return f1(&mut v) + f2(&mut v); }\n",
    );
}

const ARGUMENT_READS_TAKE_THEIR_POSITION_DEF: str = "struct U { pub a: String, pub n: u64 }\nfn take(a: String, n: u64, b: String) u64 { return a.len() as u64 + n + b.len() as u64; }\n";

// Arguments evaluate left to right: a scalar read out of a place is taken at its own position when a
// later argument may write the place (`ir::lower` `pin_read`). So a field read through a `Box`'s
// `Deref` ends that borrow before a later argument's `&mut` (the plain-reference shape always
// compiled), and the call sees the value before a later argument changes it.
@test
fn argument_reads_take_their_position() {
    // An owned argument moves at its own position, so a later argument may no longer borrow it (the
    // call used to see the value that argument changed).
    h::expect_err_msg(
        "an owned argument borrowed by a later argument",
        "fn grow(s: &mut String) u64 { s.push_str(\"cd\"); return 0; }\nfn take(a: String, b: u64) u64 { return a.len() as u64 + b; }\nfn main() i32 { let mut s = String::from_str(\"ab\"); return take(s, grow(&mut s)) as i32; }\n",
        "use of moved value",
    );
}

fn argument_reads_take_their_position_cases(b: &mut h::ExitBatch) {
    b.add(
        "a field read through Box before a later &mut argument",
        format(
            "{}fn main() i32 {{ let mut v = Vector::<Box<U>>::new(); v.push(Box::<U>::new(U {{ a: String::new(), n: 3 }})); let u = v.index_mut(0); let r = take(replace(&mut u.a, String::new()), u.n, replace(&mut u.a, String::new())); return r as i32; }}\n",
            ARGUMENT_READS_TAKE_THEIR_POSITION_DEF,
        ).as_str(),
        3,
    );
    b.add(
        "a field read through a reference before a later &mut argument",
        format(
            "{}fn main() i32 {{ let mut v = Vector::<U>::new(); v.push(U {{ a: String::new(), n: 3 }}); let u = v.index_mut(0); let r = take(replace(&mut u.a, String::new()), u.n, replace(&mut u.a, String::new())); return r as i32; }}\n",
            ARGUMENT_READS_TAKE_THEIR_POSITION_DEF,
        ).as_str(),
        3,
    );
    b.add(
        "a field read before a later argument writes it",
        "struct U { pub n: u64 }\nfn set(u: &mut U) u64 { u.n = 5; return 0; }\nfn take2(a: u64, b: u64) u64 { return a * 10 + b; }\nfn main() i32 { let mut x = U { n: 3 }; let mut bx = Box::<U>::new(U { n: 3 }); let r = take2(x.n, set(&mut x)); let r2 = take2(bx.n, set(&mut *bx)); return (r + r2) as i32; }\n",
        60,
    );
    b.add(
        "a struct value read before a later argument writes it",
        "struct P { pub a: i64, pub b: i64 }\nfn set(p: &mut P) i64 { p.a = 5; return 0; }\nfn take(p: P, z: i64) i64 { return p.a * 10 + z; }\nfn main() i32 { let mut p = P { a: 3, b: 0 }; return take(p, set(&mut p)) as i32; }\n",
        30,
    );
    // The moved-out value is a scope temporary: an exit inside a later argument releases it.
    b.add(
        "an exit in a later argument builds",
        "fn take(a: String, b: u64) u64 { return a.len() as u64 * 10 + b; }\nfn f(c: bool) u64 { let s = String::from_str(\"abc\"); return take(s, switch c { true => { return 7; }, false => 2u64, }); }\nfn main() i32 { return (f(true) + f(false)) as i32; }\n",
        39,
    );
    b.add(
        "nested generic owners free their Strings once",
        "struct W<T> { pub a: T }\nstruct S<T> { pub a: W<T> }\nfn take(w: S<String>) i32 { return w.a.a.len() as i32; }\nfn main() i32 { let x = S::<String> { a: W::<String> { a: String::from_str(\"a string long enough to live on the heap\") } }; let y = W::<W<String>> { a: W::<String> { a: String::from_str(\"another string long enough for the heap\") } }; return take(x) + y.a.a.len() as i32; }\n",
        79,
    );
}

// A by-value argument tied to a result only through tokens behind its references passes on what
// lies behind them, not what its own references borrow: `Option<&K>` tied through `K`, or
// `Option<&'a S<'b>>` tied through `'b`, adds no `'a` region and no loan on the `S`. A token at
// the argument's own level still ties its references, so every dangling case stays rejected.
@test
fn reference_levels_inside_by_value_arguments() {
    let hold = "struct Holder<'b> { pub r: &'b i32 }\n";
    let out = "struct Out<'x, 'b> { pub o: Option<&'x Holder<'b>> }\n";
    let get = "fn get<'a, 'b>(o: Option<&'a Holder<'b>>) Option<&'b i32> { return switch o { Some(h) => Option::<&i32>::Some(h.r), None => Option::<&i32>::None, }; }\n";
    let id = "fn id<'a, 'b>(o: Option<&'a Holder<'b>>) Option<&'a Holder<'b>> { return o; }\n";
    let ret = "lifetime mismatch: the returned value's lifetime is not declared to outlive the return type's lifetime";
    let dead = "borrowed value does not live long enough: it is destroyed at the end of this block while a reference to it is still stored";
    let mut ok = String::from_str(hold);
    ok.push_str(out);
    ok.push_str(get);
    ok.push_str(
        "struct M<K> { pub x: K }\npub struct It<'a, K> { pub p: *const K }\nextend<K> M<K> { fn range<'s>(self: &'s M<K>, lo: Option<&K>) It<'s, K> { let _ = lo; return It::<K> { p: &self.x }; } }\nfn fwd_m<'s, K>(m: &'s M<K>, lo: Option<&K>) It<'s, K> { return m.range(lo); }\nfn fwd_h<'a, 'b>(o: Option<&'a Holder<'b>>) Option<&'b i32> { return get(o); }\nfn c_no_loan() i32 { let x = 5; let y = 6; let mut h = Holder { r: &x }; let res = get(Option::<&Holder>::Some(&h)); h = Holder { r: &y }; let _ = h.r; return switch res { Some(r) => *r - 5, None => 1, }; }\nfn f_out<'x, 'b>(s: Out<'x, 'b>) Option<&'b i32> { return get(s.o); }\nfn l_out<'x, 'b>(o: Option<&'x Holder<'b>>) Option<&'b i32> { let s = Out { o: o }; return get(s.o); }\nfn c_out() i32 { let x = 5; let mut res = Option::<&i32>::None; { let h = Holder { r: &x }; let s = Out { o: Option::<&Holder>::Some(&h) }; res = get(s.o); } return switch res { Some(r) => *r - 5, None => 1, }; }\nfn first<'a, K: Copy>(v: Vector<&'a K>) K { return *v[0]; }\nfn fwd_v<'a, 'b>(v: Vector<&'a &'b i32>) &'b i32 { return first(v); }\nfn put<K: Copy>(v: &mut Vector<K>, x: Option<&K>) { switch x { Some(k) => { v.push(*k); }, None => {}, } }\nfn c_put() i32 { let a = 1; let b = 2; let mut v = Vector::<&i32>::new(); let mut k = &a; put(&mut v, Option::<&&i32>::Some(&k)); k = &b; let _ = *k; return *v[0] - 1; }\nfn main() i32 { return c_no_loan() + c_out() + c_put(); }\n",
    );
    h::expect_ok("reference levels valid bundle", &ok);
    h::expect_err_msg(
        "a returned Option's own 'a is not 'b",
        format(
            "{}fn bad<'a, 'b>(o: Option<&'a Holder<'b>>) Option<&'b Holder<'b>> {{ return o; }}\nfn main() i32 {{ return 0; }}\n",
            hold,
        ).as_str(),
        ret,
    );
    h::expect_err_msg(
        "a struct member's own 'x is not 'b",
        format(
            "{}{}fn g<'x, 'b>(s: Out<'x, 'b>) Option<&'b Holder<'b>> {{ return s.o; }}\nfn main() i32 {{ return 0; }}\n",
            hold,
            out,
        ).as_str(),
        ret,
    );
    h::expect_err_msg(
        "a call tied through the Option's own 'a returns it",
        format(
            "{}{}fn bad<'a, 'b>(o: Option<&'a Holder<'b>>) Option<&'b Holder<'b>> {{ return id(o); }}\nfn main() i32 {{ return 0; }}\n",
            hold,
            id,
        ).as_str(),
        ret,
    );
    h::expect_err_msg(
        "a Vector<&'a K> call tied through 'a returns it",
        "fn get0<'a, K>(v: Vector<&'a K>) &'a K { return v[0]; }\nfn bad<'a, 'b>(v: Vector<&'a &'b i32>) &'b &'b i32 { return get0(v); }\nfn main() i32 { return 0; }\n",
        ret,
    );
    h::expect_err_msg(
        "a result tied through the Option's own 'a borrows the Holder",
        format(
            "{}{}fn main() i32 {{ let x = 5; let y = 6; let mut h = Holder {{ r: &x }}; let res = id(Option::<&Holder>::Some(&h)); h = Holder {{ r: &y }}; let _ = h.r; return switch res {{ Some(r) => *r.r - 5, None => 1, }}; }}\n",
            hold,
            id,
        ).as_str(),
        "cannot assign to this value while it is borrowed",
    );
    h::expect_err_msg(
        "a 'b result outlives the value behind the reference",
        format(
            "{}{}fn main() i32 {{ let mut res = Option::<&i32>::None; {{ let x = 5; let h = Holder {{ r: &x }}; res = get(Option::<&Holder>::Some(&h)); }} return switch res {{ Some(r) => *r - 5, None => 1, }}; }}\n",
            hold,
            get,
        ).as_str(),
        dead,
    );
    h::expect_err_msg(
        "an elided output keeps the Option's own reference",
        "fn f<K>(o: Option<&K>) Option<&K> { return o; }\nfn main() i32 { let mut res = Option::<&i32>::None; { let k = 1; res = f(Option::<&i32>::Some(&k)); } return switch res { Some(r) => *r, None => 0, }; }\n",
        dead,
    );
    h::expect_err_msg(
        "a type argument at the own level keeps the reference",
        "fn h<T>(x: Option<T>) T { return x.unwrap(); }\nfn main() i32 { let mut r = &0; { let k = 1; r = h(Option::<&i32>::Some(&k)); } return *r; }\n",
        dead,
    );
    h::expect_err_msg(
        "a store tied through the Option's own 'a keeps the reference",
        "fn put<'a, K>(v: &mut Vector<Option<&'a K>>, x: Option<&'a K>) { v.push(x); }\nfn main() i32 { let mut v = Vector::<Option<&i32>>::new(); { let k = 1; put(&mut v, Option::<&i32>::Some(&k)); } return v.len() as i32 - 1; }\n",
        dead,
    );
}

// `&x` of a local that holds borrows (a reference, a struct with a lifetime) is a loan on x's own
// storage: it may neither outlive x nor leave the function.
@test
fn borrows_of_borrow_carrying_locals() {
    h::expect_err_msg(
        "a reference to a reference local outlives it",
        "fn main() i32 { let x = 5; let res: &&i32; { let h = &x; res = &h; } return **res - 5; }\n",
        "borrowed value does not live long enough: it is destroyed at the end of this block while a reference to it is still stored",
    );
    h::expect_err_msg(
        "an Option of a reference to a lifetime-generic struct local outlives it",
        "struct Holder<'b> { pub r: &'b i32 }\nfn main() i32 { let x = 5; let mut res = Option::<&Holder>::None; { let h = Holder { r: &x }; res = Option::<&Holder>::Some(&h); } return switch res { Some(r) => *r.r - 5, None => 1, }; }\n",
        "borrowed value does not live long enough: it is destroyed at the end of this block while a reference to it is still stored",
    );
    h::expect_err_msg(
        "a reference to a reference local is returned",
        "fn h<'a>(x: &'a i32) &'a &'a i32 { let a = x; return &a; }\nfn main() i32 { return 0; }\n",
        "returning a pointer/reference to a local variable, which does not outlive the call",
    );
}

// An element of a `[]T` or `[]mut T` view is the storage the view borrows, as `(*r)[i]` is: a borrow
// of it holds the view's loans, a store through it lands in that storage, and an array's or a
// vector's view holds a loan on the array or vector, whatever its elements hold.
@test
fn slice_views_of_local_storage() {
    let dead = "borrowed value does not live long enough: it is destroyed at the end of this block while a reference to it is still stored";
    let esc = "returning a value borrowing from a local, which does not outlive the call";
    h::expect_err_msg(
        "a view of a local array of references is returned",
        "const G: i32 = 7;\nfn h<'a>(x: &'a i32) []'a &'static i32 { let _ = x; let a = [&G, &G]; return a; }\nfn main() i32 { return 0; }\n",
        esc,
    );
    h::expect_err_msg(
        "a sub-view of a local array of references is returned",
        "const G: i32 = 7;\nfn h<'a>(x: &'a i32) []'a &'static i32 { let _ = x; let a = [&G, &G]; return a[0..2]; }\nfn main() i32 { return 0; }\n",
        esc,
    );
    h::expect_err_msg(
        "a borrow of a view's element outlives the array",
        "fn main() i32 { let s: []i32; let r: &i32; { let a = [1, 2]; s = a; r = &s[0]; } return *r - 1; }\n",
        dead,
    );
    h::expect_err_msg(
        "the array is written while a borrow of a view's element is live",
        "fn main() i32 { let mut a = [1, 2]; let s: []i32 = a; let r = &s[0]; a[0] = 9; return *r - 1; }\n",
        "cannot assign to this value while it is borrowed",
    );
    h::expect_err_msg(
        "a vector grows while a sub-view of its references is live",
        "fn main() i32 { let x = 1; let mut v = Vector::<&i32>::new(); v.push(&x); let t = v[0..1]; v.push(&x); return *t[0] - 1; }\n",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
    h::expect_err_msg(
        "a store through a []mut view lands in the array",
        "fn main() i32 { let g = 1; let mut a = [&g, &g]; { let s: []mut &i32 = a; let x = 5; s[0] = &x; } return *a[0] - 5; }\n",
        dead,
    );
    h::expect_ok(
        "slice views valid bundle",
        "fn first<'a>(s: []'a i32) &'a i32 { let t = s; return &t[0]; }\nfn tail<'a>(s: []'a &'static i32) &'static i32 { let t = s[1..]; return t[0]; }\nfn sub<'a>(s: []'a i32) []'a i32 { let t = s; return t[1..]; }\nfn pick(c: u32) str<'static> { let cmp: []str = [\"a\", \"b\"]; return cmp[c as usize]; }\nfn fill(s: []mut i32) { s[0] = 5; }\nfn c0() i32 { let a = [1, 2]; let r: &i32; { let s: []i32 = a; r = &s[0]; } return *r - 1; }\nfn c1() i32 { let a = [1, 2]; return *first(a) + sub(a)[0] + pick(1).len() as i32 - 4; }\nfn c2() i32 { let mut a = [1, 2]; { let s: []mut i32 = a; s[1] = 4; fill(s); } let mut v = Vector::<i32>::new(); v.push(1); let t = v[0..1]; let n = t[0]; v.push(2); return a[0] + a[1] + n - 10; }\nfn main() i32 { return c0() + c1() + c2(); }\n",
    );
}

// A loan keeps three reference levels (its own, behind one reference, behind two or more): a value
// read through two references, or a call tied through a position behind two, holds only what lies
// that deep, and a store through two references lands two levels down.
@test
fn three_reference_levels() {
    let ret = "lifetime mismatch: the returned value's lifetime is not declared to outlive the return type's lifetime";
    let asg = "cannot assign to this value while it is borrowed";
    let k = "fn k<'x, K: Copy>(r: &'x Option<&K>) K { return *r.unwrap(); }\n";
    h::expect_ok(
        "three reference levels valid bundle",
        format(
            "{}fn fwd<'x, 'a, 'b>(r: &'x Option<&'a &'b i32>) &'b i32 {{ return k(r); }}\nfn g<'a, 'b>(x: Option<&'a &'b i32>) &'b i32 {{ return *x.unwrap(); }}\nfn c0() i32 {{ let a = 1; let b = 2; let mut h = &a; let o = Option::<&&i32>::Some(&h); let r = k(&o); h = &b; let _ = *h; return *r - 1; }}\nfn c1() i32 {{ let x = 1; let y = 2; let mut a = &x; let b = &a; let c = &b; let r: &i32 = **c; a = &y; let _ = *a; return *r - 1; }}\nfn c2() i32 {{ let a = 1; let b = 2; let mut h = &a; let r = g(Option::<&&i32>::Some(&h)); h = &b; let _ = *h; return *r - 1; }}\nfn main() i32 {{ return c0() + c1() + c2(); }}\n",
            k,
        ).as_str(),
    );
    h::expect_err_msg(
        "a value read through one of two references still borrows the middle one",
        "fn main() i32 { let x = 1; let y = 2; let mut a = &x; let b = &a; let c = &b; let r2: &&i32 = *c; a = &y; let _ = *a; return **r2 - 1; }\n",
        asg,
    );
    h::expect_err_msg(
        "a call returning the Option one level down borrows the inner reference",
        "fn k2<'x, 'y, K>(r: &'x Option<&'y K>) Option<&'y K> { return *r; }\nfn main() i32 { let a = 1; let b = 2; let mut h = &a; let o = Option::<&&i32>::Some(&h); let r = k2(&o); h = &b; let _ = *h; return **r.unwrap() - 1; }\n",
        asg,
    );
    h::expect_err_msg(
        "a call tied through 'a too borrows the middle reference",
        "fn g2<'a, 'b>(x: Option<&'a &'b i32>) &'a &'b i32 { return x.unwrap(); }\nfn main() i32 { let a = 1; let b = 2; let mut h = &a; let r = g2(Option::<&&i32>::Some(&h)); h = &b; let _ = *h; return **r - 1; }\n",
        asg,
    );
    h::expect_err_msg(
        "the innermost borrow still ends with its value",
        format(
            "{}fn main() i32 {{ let mut res = &0; {{ let x = 1; let h = &x; let o = Option::<&&i32>::Some(&h); res = k(&o); }} return *res; }}\n",
            k,
        ).as_str(),
        "borrowed value does not live long enough: it is destroyed at the end of this block while a reference to it is still stored",
    );
    h::expect_err_msg(
        "a store through two references lands in the outer local",
        "fn main() i32 { let g = 1; let mut q = &g; { let mut p1 = &mut q; let p2 = &mut p1; let y = 2; **p2 = &y; } return *q; }\n",
        "borrowed value does not live long enough: it is destroyed at the end of this block while a reference to it is still stored",
    );
    h::expect_err_msg(
        "returning the middle reference of &'x Option<&'a &'b i32> needs 'a",
        "fn k<'x, 'a, 'b>(r: &'x Option<&'a &'b i32>) &'b &'b i32 { return r.unwrap(); }\nfn main() i32 { return 0; }\n",
        ret,
    );
}

// The destruction of an owned carrier observes what it stores only where it may still hold a value:
// moved out on every path, it keeps no borrow alive to the end of its scope. A closure value moved
// into another passes its destruction on.
@test
fn moved_owned_carriers_observe_nothing() {
    let asg = "cannot assign to this value while it is borrowed";
    let sink = "fn sink(v: Vector<&&i32>) { let _ = v.len(); }\n";
    h::expect_ok(
        "moved owned carriers valid bundle",
        format(
            "{}fn c0() i32 {{ let x = 1; let mut h = &x; let y = 2; let mut v = Vector::<&&i32>::new(); v.push(&h); sink(v); h = &y; let _ = *h; return 0; }}\nfn f(c: bool) i32 {{ let x = 1; let mut h = &x; let y = 2; let mut v = Vector::<&&i32>::new(); v.push(&h); if c {{ sink(v); }} else {{ let u = v; let _ = u.len(); }} h = &y; let _ = *h; return 0; }}\nfn main() i32 {{ return c0() + f(true); }}\n",
            sink,
        ).as_str(),
    );
    h::expect_err_msg(
        "a vector moved on one path only",
        format(
            "{}fn f(c: bool) i32 {{ let x = 1; let mut h = &x; let y = 2; let mut v = Vector::<&&i32>::new(); v.push(&h); if c {{ sink(v); }} h = &y; let _ = *h; return 0; }}\nfn main() i32 {{ return f(true); }}\n",
            sink,
        ).as_str(),
        asg,
    );
    h::expect_err_msg(
        "a vector moved and given a new value",
        "fn main() i32 { let x = 1; let mut h = &x; let y = 2; let mut v = Vector::<&&i32>::new(); let w = v; let _ = w.len(); v = Vector::<&&i32>::new(); v.push(&h); h = &y; let _ = *h; return 0; }\n",
        asg,
    );
    h::expect_err_msg(
        "a closure moved into another local",
        "fn main() i32 { let mut y = 1; let mut v: Vector<&i32> = Vector::new(); v.push(&y); let mut n = 0; let k = || { n += v.len() as i32; }; let mut k2 = k; k2(); y = 2; return 0; }\n",
        asg,
    );
}

// A carrier whose every member is moved out one by one holds nothing at its storage end, as one moved
// whole does; a member left in place, or a member moved out on one path only, still holds a value.
@test
fn carriers_emptied_member_by_member_observe_nothing() {
    let asg = "cannot assign to this value while it is borrowed";
    let pair = "struct P<'a> { pub a: Vector<&'a &'a i32>, pub b: Vector<&'a &'a i32> }\nstruct Q<'a> { pub p: P<'a>, pub c: Vector<&'a &'a i32> }\n";
    let head = "let x = 1; let mut h = &x; let y = 2; let mut p = P { a: Vector::<&&i32>::new(), b: Vector::<&&i32>::new() }; p.a.push(&h);";
    h::expect_ok(
        "carriers emptied valid bundle",
        format(
            "{}fn c0() i32 {{ {} p.a.free(); p.b.free(); h = &y; let _ = *h; return 0; }}\nfn c1() i32 {{ let x = 1; let mut h = &x; let y = 2; let mut t = (Vector::<&&i32>::new(), Vector::<&&i32>::new()); t.0.push(&h); t.0.free(); t.1.free(); h = &y; let _ = *h; return 0; }}\nfn c2() i32 {{ {} let mut q = Q {{ p: p, c: Vector::<&&i32>::new() }}; q.p.a.free(); q.p.b.free(); q.c.free(); h = &y; let _ = *h; return 0; }}\nfn main() i32 {{ return c0() + c1() + c2(); }}\n",
            pair,
            head,
            head,
        ).as_str(),
    );
    h::expect_err_msg(
        "one field left in place",
        format("{}fn main() i32 {{ {} p.a.free(); h = &y; let _ = *h; return 0; }}\n", pair, head).as_str(),
        asg,
    );
    h::expect_err_msg(
        "a field freed on one path only",
        format(
            "{}fn f(c: bool) i32 {{ {} if c {{ p.a.free(); }} p.b.free(); h = &y; let _ = *h; return 0; }}\nfn main() i32 {{ return f(true); }}\n",
            pair,
            head,
        ).as_str(),
        asg,
    );
    h::expect_err_msg(
        "a freed field given a new value",
        format(
            "{}fn main() i32 {{ {} p.a.free(); p.b.free(); p.a = Vector::<&&i32>::new(); p.a.push(&h); h = &y; let _ = *h; return 0; }}\n",
            pair,
            head,
        ).as_str(),
        asg,
    );
    h::expect_err_msg(
        "a nested carrier with one inner field left",
        format(
            "{}fn main() i32 {{ {} let mut q = Q {{ p: p, c: Vector::<&&i32>::new() }}; q.p.a.free(); q.c.free(); h = &y; let _ = *h; return 0; }}\n",
            pair,
            head,
        ).as_str(),
        asg,
    );
}

// A build-constant `if` or `switch` the early prune replaced by its taken arm keeps the extension
// the arm has: the temporaries its value borrows live to the end of the block around the whole
// expression, as they do under a run-time condition.
@test
fn pruned_arm_values_keep_their_temporaries() {
    h::expect_ok(
        "pruned arm values valid bundle",
        "fn p0() usize { let s: []str = if ARCH == Arch::AArch64 { [\"a\"] } else { [\"b\", \"c\"] }; let mut n: usize = 0; for x in s { n += x.len(); } return n; }\nfn p1() usize { let s: []str = switch ARCH { AArch64 => [\"a\"], _ => [\"b\", \"c\"], }; let mut n: usize = 0; for x in s { n += x.len(); } return n; }\nfn p2() usize { let s: []String = if ARCH == Arch::AArch64 { [String::from_str(\"a\")] } else { [String::from_str(\"bb\"), String::from_str(\"c\")] }; let mut n: usize = 0; for i in 0..s.len { n += s[i].len(); } return n; }\nfn main() i32 { return (p0() + p1() + p2()) as i32; }\n",
    );
    h::expect_err_msg(
        "the extension ends with the block around a build-constant if",
        "fn pick() usize { let s: []str; { s = if ARCH == Arch::AArch64 { [\"a\"] } else { [\"b\", \"c\"] }; } return s.len; }\nfn main() i32 { return pick() as i32; }\n",
        "borrowed value does not live long enough: it is destroyed at the end of this block while a reference to it is still stored",
    );
}

// A shared reference a closure captures copies: passing it on moves nothing out of the closure, also
// when the closure owns a value of its own (the free rule asks whether the operand owns).
@test
fn a_captured_reference_passes_on_beside_an_owned_local() {
    h::expect_ok(
        "captured reference beside owned local bundle",
        "struct Pk { pub v: Vector<u32> }\nstruct O { pub sc: Vector<u32> }\nextend O { fn run(self: &mut Self, p: &Pk) { self.sc.push(p.v.len() as u32); } }\nfn take(o: &mut O, p: &Pk) { o.sc.push(p.v.len() as u32); }\nfn look(p: &Pk) u32 { return p.v.len() as u32; }\nfn call<F: fn()>(f: F) { f(); }\nfn f0(p: &Pk) { call(|| { let mut o = O { sc: Vector::<u32>::new() }; o.run(p); assert(o.sc.len() == 1, \"k\"); }); }\nfn f1(p: &Pk) { call(|| { let mut o = O { sc: Vector::<u32>::new() }; take(&mut o, p); }); }\nfn f2(p: &Pk) { call(|| { let o = O { sc: Vector::<u32>::new() }; let n = look(p); assert(n == 0 && o.sc.len() == 0, \"n\"); }); }\nfn f3(p: &Pk) { call(|| { let n = look(p); let o = O { sc: Vector::<u32>::new() }; assert(n == 0 && o.sc.len() == 0, \"n\"); }); }\nfn main() i32 { let pk = Pk { v: Vector::<u32>::new() }; f0(&pk); f1(&pk); f2(&pk); f3(&pk); return 0; }\n",
    );
}

// A call through a closure value tied by a function-type bound keeps what the closure's results can
// hold (`Owner::res_deep`): a closure returning what a by-reference capture holds does not keep the
// capture's own storage borrowed; one returning a reference into a capture, or a by-value capture,
// does.
@test
fn closure_results_through_bounds() {
    let call = "fn call<'a, F: fn() &'a i32>(f: F) &'a i32 { return f(); }\n";
    let dead = "borrowed value does not live long enough: it is destroyed at the end of this block while a reference to it is still stored";
    h::expect_ok(
        "closure results valid bundle",
        format(
            "struct H<'a> {{ pub r: &'a i32, pub s: String }}\n{}fn c0() i32 {{ let mut x = 1; let mut r = &0; {{ let h = H {{ r: &x, s: String::new() }}; let f = || h.r; r = f(); }} let _ = *r; x = 5; return 0; }}\nfn c1() i32 {{ let x = 1; let mut r = &0; {{ let mut v = Vector::<&i32>::new(); v.push(&x); let f = || v[0]; r = call(f); }} return *r - 1; }}\nfn main() i32 {{ return c0() + c1(); }}\n",
            call,
        ).as_str(),
    );
    h::expect_err_msg(
        "a borrow inside a captured struct is assigned over",
        format(
            "struct H<'a> {{ pub r: &'a i32, pub s: String }}\n{}fn main() i32 {{ let mut x = 1; let h = H {{ r: &x, s: String::new() }}; let f = || h.r; let r = call(f); x = 5; return *r; }}\n",
            call,
        ).as_str(),
        "cannot assign to this value while it is borrowed",
    );
    h::expect_err_msg(
        "a copied element of a captured vector does not outlive its value",
        format(
            "{}fn main() i32 {{ let mut r = &0; {{ let x = 41; let mut v = Vector::<&i32>::new(); v.push(&x); let f = || v[0]; r = call(f); }} return *r; }}\n",
            call,
        ).as_str(),
        dead,
    );
    h::expect_err_msg(
        "a copied element of a captured vector keeps its value borrowed",
        format(
            "{}fn main() i32 {{ let mut x = 1; let mut r = &0; {{ let mut v = Vector::<&i32>::new(); v.push(&x); let f = || v[0]; r = call(f); }} x = 5; return *r; }}\n",
            call,
        ).as_str(),
        "cannot assign to this value while it is borrowed",
    );
    h::expect_err_msg(
        "a field of a captured struct keeps its value borrowed",
        format(
            "struct H<'a> {{ pub r: &'a i32, pub s: String }}\n{}fn main() i32 {{ let mut x = 1; let mut r = &0; {{ let h = H {{ r: &x, s: String::new() }}; let f = || h.r; r = call(f); }} x = 5; return *r; }}\n",
            call,
        ).as_str(),
        "cannot assign to this value while it is borrowed",
    );
    h::expect_err_msg(
        "a reference into a captured vector keeps the vector borrowed",
        format(
            "{}fn main() i32 {{ let x = 1; let mut r = &0; {{ let mut v = Vector::<i32>::new(); v.push(x); let f = || &v[0]; r = call(f); }} return *r; }}\n",
            call,
        ).as_str(),
        dead,
    );
    h::expect_err_msg(
        "a reference captured by value keeps its value borrowed",
        format(
            "{}fn main() i32 {{ let mut r = &0; {{ let x = 1; let h = &x; let f = move || h; r = call(f); }} return *r; }}\n",
            call,
        ).as_str(),
        dead,
    );
    h::expect_err_msg(
        "a generic returning the closure value keeps its captures borrowed",
        "fn keep<'a, F: fn() &'a i32>(f: F) F { return f; }\nfn main() i32 { let x = 1; let mut v = Vector::<&i32>::new(); v.push(&x); let g = keep(|| v[0]); v.push(&x); return *g() - 1; }\n",
        "cannot borrow this value as mutable while it is already borrowed as immutable",
    );
}

// A value read through a reference or a view's element carries the lifetimes behind it into a
// `'static` parameter.
@test
fn static_reads_through_references_and_views() {
    let need = "fn need(x: &'static i32) {\n    let _ = x;\n}\n";
    let msg = "lifetime mismatch: this argument's lifetime is not declared to outlive 'static";
    h::expect_err_msg(
        "a reference read through a reference",
        format("{}fn f<'a>(r: &&'a i32) {{\n    need(*r);\n}}\nfn main() i32 {{\n    return 0;\n}}\n", need).as_str(),
        msg,
    );
    h::expect_err_msg(
        "a reference read through two references",
        format("{}fn f<'a>(r: &&&'a i32) {{\n    need(**r);\n}}\nfn main() i32 {{\n    return 0;\n}}\n", need).as_str(),
        msg,
    );
    h::expect_err_msg(
        "a reference element of a view",
        format("{}fn f<'a>(s: []&'a i32) {{\n    need(s[0]);\n}}\nfn main() i32 {{\n    return 0;\n}}\n", need).as_str(),
        msg,
    );
}

// A closure argument passes its captures out of a call through its results, and through a
// parameter of its own that can take a store (a `&mut`, a raw pointer, a shared reference to a
// cell); a counting closure over references stores nothing.
@test
fn closure_arguments_store_through_results_and_writable_parameters() {
    let msg = "borrowed value does not live long enough: it is stored into caller-visible data whose lifetime it is not declared to outlive";
    h::expect_ok(
        "counting closures over references valid bundle",
        "pub fn f1(v: &mut Vector<&i64>) u64 {\n    let mut c: u64 = 0;\n    v.retain(fn(x: &&i64) bool {\n        c += 1;\n        return **x > 0;\n    });\n    return c;\n}\npub fn f2(s: []mut &i64) u64 {\n    let mut c: u64 = 0;\n    s.sort_by(fn(x: &&i64, y: &&i64) i32 {\n        c += 1;\n        return (**x).cmp(*y);\n    });\n    return c;\n}\nfn main() i32 {\n    return 0;\n}\n",
    );
    h::expect_err_msg(
        "a closure writes a capture through its &mut parameter",
        "fn apply<T, F: fn(&mut T)>(x: &mut T, f: F) {\n    f(x);\n}\npub fn f(v: &mut &i64) {\n    let local: i64 = 1;\n    apply(v, fn(p: &mut &i64) {\n        *p = &local;\n    });\n}\nfn main() i32 {\n    return 0;\n}\n",
        msg,
    );
    h::expect_err_msg(
        "a closure writes a capture through a shared parameter's cell",
        "pub struct C<T> {\n    v: UnsafeCell<T>,\n}\nextend<T> C<T> {\n    pub fn set(self: &C<T>, x: T) {\n        unsafe *self.v.get() = x;\n    }\n}\nfn apply<T, F: fn(&T)>(x: &T, f: F) {\n    f(x);\n}\npub fn f(c: &C<&i64>) {\n    let local: i64 = 1;\n    apply(c, fn(p: &C<&i64>) {\n        p.set(&local);\n    });\n}\nfn main() i32 {\n    return 0;\n}\n",
        msg,
    );
    h::expect_err_msg(
        "the callee stores a closure's result",
        "fn fill<T, F: fn() T>(s: []mut T, f: F) {\n    s[0] = f();\n}\npub fn f(s: []mut &i64) {\n    let local: i64 = 1;\n    let r = &local;\n    fill(s, fn() &i64 {\n        return r;\n    });\n}\nfn main() i32 {\n    return 0;\n}\n",
        msg,
    );
}

@test
fn exit_cases_00() {
    let mut b = h::ExitBatch::new();
    argument_reads_take_their_position_cases(&mut b);
    b.run();
}
