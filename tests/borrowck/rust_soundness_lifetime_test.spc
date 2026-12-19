// High-signal Rust lifetime, region, variance, closure, and dyn-object soundness invariants
// (modeled on Rust #25860, #32330, #46589, #57910, #70791, #84533 and tests/ui/lifetimes).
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

fn assert_err(label: str, src: str, needle: str) {
    let mut fails = 0;
    check_err(&mut fails, label, src, needle);
    assert(fails == 0, label);
}

// Group 1: Dangling and escaping borrows (14 reject cases).
@test
fn rust_soundness_escaping_borrows() {
    let mut fails = 0;
    // 1. Return &local.
    check_err(
        &mut fails,
        "return &local",
        "fn bad<'a>() &'a i32 { let x = 1; return &x; }\nfn main() i32 { return *bad(); }\n",
        "does not outlive",
    );

    // 2. Return &mut local.
    check_err(
        &mut fails,
        "return &mut local",
        "fn bad<'a>() &'a mut i32 { let mut x = 1; return &mut x; }\nfn main() i32 { return *bad(); }\n",
        "does not outlive",
    );

    // 3. Return &by-value-param.
    check_err(
        &mut fails,
        "return &param",
        "fn bad<'a>(x: i32) &'a i32 { return &x; }\nfn main() i32 { return *bad(1); }\n",
        "does not outlive",
    );

    // 4. Return []i32 slice of local array.
    check_err(
        &mut fails,
        "return slice of local array",
        "fn bad<'a>() []'a i32 { let a: [i32; 3] = [1, 2, 3]; return a; }\nfn main() i32 { return bad()[0]; }\n",
        "does not outlive",
    );

    // 5. Return str view of local String.
    check_err(
        &mut fails,
        "return str of local String",
        "fn bad<'a>() str<'a> { let s = String::from_str(\"hi\"); return s.as_str(); }\nfn main() i32 { return bad().len() as i32; }\n",
        "does not outlive",
    );

    // 6. Return struct holding &local.
    check_err(
        &mut fails,
        "return struct holding &local",
        "struct R<'a> { pub p: &'a i32 }\nfn bad<'a>() R<'a> { let x = 1; return R { p: &x }; }\nfn main() i32 { return *bad().p; }\n",
        "does not outlive",
    );

    // 7. Return tuple holding &local.
    check_err(
        &mut fails,
        "return tuple holding &local",
        "fn bad<'a>() (&'a i32, i32) { let x = 1; return (&x, 2); }\nfn main() i32 { let (r, _) = bad(); return *r; }\n",
        "does not outlive",
    );

    // 8. Return Option::Some(&local).
    check_err(
        &mut fails,
        "return Option::Some(&local)",
        "fn bad<'a>() Option<&'a i32> { let x = 1; return Some(&x); }\nfn main() i32 { return switch bad() { Some(r) => *r, None => 0 }; }\n",
        "does not outlive",
    );

    // 9. Inner-block local borrowed into outer binding.
    check_err(
        &mut fails,
        "inner block local escapes to outer ref",
        M"(fn main() i32 {
    let r: &i32;
    {
        let x = 5;
        r = &x;
    }
    return *r;
})",
        "does not live long enough",
    );

    // 10. Inner-block local stored into outer struct field.
    check_err(
        &mut fails,
        "inner block local escapes via outer struct",
        M"(struct W<'a> { pub r: &'a i32 }
fn main() i32 {
    let g = 1;
    let mut w = W { r: &g };
    {
        let x = 5;
        w.r = &x;
    }
    return *w.r;
})",
        "does not live long enough",
    );

    // 11. Inner-block local pushed into outer Vector<&i32>.
    check_err(
        &mut fails,
        "inner block local escapes via outer Vector",
        M"(fn main() i32 {
    let mut v = Vector::<&i32>::new();
    {
        let x = 5;
        v.push(&x);
    }
    return *v[0];
})",
        "does not live long enough",
    );

    // 12. Inner-block local pushed through &mut reborrow of outer Vector<&i32>.
    check_err(
        &mut fails,
        "inner block local escapes through &mut reborrow of Vector",
        M"(fn put<'a>(v: &mut Vector<&'a i32>, r: &'a i32) { v.push(r); }
fn main() i32 {
    let mut v = Vector::<&i32>::new();
    {
        let x = 5;
        let rv = &mut v;
        let rv2 = &mut *rv;
        put(rv2, &x);
    }
    return *v[0];
})",
        "does not live long enough",
    );

    // 13. Taking &mut of temporary call result (or escaping &temporary across block).
    check_err(
        &mut fails,
        "borrow of temporary call result escapes block",
        M"(fn mk() i32 { return 7; }
fn main() i32 {
    let r: &i32;
    {
        r = &mk();
    }
    return *r;
})",
        "does not live long enough",
    );

    // 14. Storing local ref into &mut &i32 out-parameter.
    check_err(
        &mut fails,
        "local stored into &mut &i32 out-param",
        "fn f(slot: &mut &i32) { let x = 9; *slot = &x; }\nfn main() i32 { let g = 1; let mut s: &i32 = &g; f(&mut s); return *s; }\n",
        "does not live long enough",
    );
    assert(fails == 0, "escaping borrows");
}

// Group 2: Region flow, per-field region tracking, elision, and lifetime ties.
@test
fn rust_soundness_regions_valid() {
    assert_ok(
        "region flow and elision valid cases",
        M"(struct Pair<'a, 'b> { pub x: &'a i32, pub y: &'b i32 }
struct Hold<'a> { pub r: &'a i32 }
extend<'a> Hold<'a> {
    fn new(r: &'a i32) Self { return Hold { r: r }; }
    fn get(self: &Self) &'a i32 { return self.r; }
}

// 15. Tuple per-field region precision: t.0 keeps 'a.
fn tuple_first<'a, 'b>(a: &'a i32, b: &'b i32) &'a i32 {
    let t = (a, b);
    return t.0;
}

// 16. Struct per-field region precision: s.x keeps 'a.
fn struct_first<'a, 'b>(a: &'a i32, b: &'b i32) &'a i32 {
    let p = Pair { x: a, y: b };
    return p.x;
}

// 17. Untied second input can be mutated while result tied to first input is live.
fn first_only<'a, 'b>(a: &'a i32, _b: &'b i32) &'a i32 {
    return a;
}
fn mutate_untied_input() i32 {
    let a = 1;
    let mut b = 2;
    let r = first_only(&a, &b);
    b = 9;
    return *r + b;
}

// 18. Storing &'x i32 into &mut Vector<&'x i32> with matching lifetime.
fn push_matching<'x>(v: &mut Vector<&'x i32>, a: &'x i32) {
    v.push(a);
}

// 19. str sub-view borrows viewed text, not the temporary str binding.
fn str_subview_outlives_copy(s: str) str {
    let view = {
        let tmp = s;
        tmp.trim()
    };
    return view;
}

// 20. &'static parameter accepts a top-level const.
const GVAL: i32 = 42;
fn take_static(r: &'static i32) i32 { return *r; }

// 21. Hold<'a>::new ties returned struct to input.
fn use_hold() i32 {
    let x = 7;
    let h = Hold::new(&x);
    return *h.get();
}

fn main() i32 {
    let a = 1;
    let b = 2;
    let mut v = Vector::<&i32>::new();
    push_matching(&mut v, &a);
    return *tuple_first(&a, &b) + *struct_first(&a, &b) + mutate_untied_input()
        + str_subview_outlives_copy("  ok  ").len() as i32 + take_static(&GVAL) + use_hold();
}
)",
    );
}

@test
fn rust_soundness_regions_reject() {
    // 22. Returning &'b i32 where &'a i32 is expected.
    assert_err(
        "return wrong lifetime parameter",
        "fn bad<'a, 'b>(_a: &'a i32, b: &'b i32) &'a i32 { return b; }\nfn main() i32 { let x = 1; let y = 2; return *bad(&x, &y); }\n",
        "lifetime mismatch",
    );

    // 23. Returning unannotated input as named 'a.
    assert_err(
        "return elided input as named 'a",
        "fn bad<'a>(_a: &'a i32, b: &i32) &'a i32 { return b; }\nfn main() i32 { let x = 1; let y = 2; return *bad(&x, &y); }\n",
        "lifetime mismatch",
    );

    // 24. Returning non-self ref from &self method with elided output lifetime.
    assert_err(
        "return non-self ref as elided self lifetime",
        M"(struct S { pub n: i32 }
extend S {
    fn bad(self: &Self, other: &i32) &i32 { return other; }
}
fn main() i32 { let s = S { n: 1 }; let x = 2; return *s.bad(&x); })",
        "lifetime mismatch",
    );

    // 25. Swapped struct field lifetimes P { x: b, y: a } as P<'a, 'b>.
    assert_err(
        "swapped struct field lifetimes",
        M"(struct P<'a, 'b> { pub x: &'a i32, pub y: &'b i32 }
fn bad<'a, 'b>(a: &'a i32, b: &'b i32) P<'a, 'b> {
    return P { x: b, y: a };
}
fn main() i32 { let x = 1; let y = 2; return *bad(&x, &y).x; })",
        "lifetime mismatch",
    );

    // 26. Tuple per-field region check rejects returning t.1 as &'a.
    assert_err(
        "tuple t.1 rejected as &'a",
        "fn bad<'a, 'b>(a: &'a i32, b: &'b i32) &'a i32 { let t = (a, b); return t.1; }\nfn main() i32 { let x = 1; let y = 2; return *bad(&x, &y); }\n",
        "lifetime mismatch",
    );

    // 27. Struct per-field region check rejects returning p.y as &'a.
    assert_err(
        "struct p.y rejected as &'a",
        M"(struct P<'a, 'b> { pub x: &'a i32, pub y: &'b i32 }
fn bad<'a, 'b>(a: &'a i32, b: &'b i32) &'a i32 {
    let p = P { x: a, y: b };
    return p.y;
}
fn main() i32 { let x = 1; let y = 2; return *bad(&x, &y); })",
        "lifetime mismatch",
    );

    // 28. Field written twice holds union of both regions -> rejected as &'a.
    assert_err(
        "field written twice joins both regions",
        M"(struct P<'a> { pub x: &'a i32 }
fn bad<'a, 'b>(a: &'a i32, b: &'b i32) &'a i32 {
    let mut r = a;
    r = b;
    return r;
}
fn main() i32 { let x = 1; let y = 2; return *bad(&x, &y); })",
        "lifetime mismatch",
    );

    // 29. Ambiguous elided return lifetime with two reference inputs.
    assert_err(
        "ambiguous elided ref return",
        "fn pick(a: &i32, b: &i32) &i32 { return a; }\nfn main() i32 { let x = 1; let y = 2; return *pick(&x, &y); }\n",
        "lifetime",
    );

    // 30. Ambiguous elided return slice with two slice inputs.
    assert_err(
        "ambiguous elided slice return",
        "fn pick(a: []u8, b: []u8) []u8 { return a; }\nfn main() i32 { return 0; }\n",
        "lifetime",
    );

    // 31. Tied return lifetime keeps BOTH inputs borrowed (mutating second fails).
    assert_err(
        "longer<'a> keeps second input borrowed",
        M"(fn longer<'a>(a: &'a i32, b: &'a i32) &'a i32 {
    if *a > *b { return a; }
    return b;
}
fn main() i32 {
    let a = 1;
    let mut b = 2;
    let r = longer(&a, &b);
    b = 9;
    return *r;
})",
        "cannot assign to this value while it is borrowed",
    );

    // 32. extend<'a> W<'a>::new keeps input borrowed while W is live.
    assert_err(
        "extend<'a> Self result keeps referent borrowed",
        M"(struct W<'a> { pub r: &'a i32 }
extend<'a> W<'a> {
    fn new(r: &'a i32) Self { return W { r: r }; }
}
fn main() i32 {
    let mut x = 1;
    let w = W::new(&x);
    x = 5;
    return *w.r;
})",
        "cannot assign to this value while it is borrowed",
    );

    // 33. extend<'a> W<'a>::put rejects storing shorter-lived local into outer W.
    assert_err(
        "extend<'a> put ties argument lifetime to Self",
        M"(struct W<'a> { pub r: &'a i32 }
extend<'a> W<'a> {
    fn put(self: &mut Self, x: &'a i32) { self.r = x; }
}
fn main() i32 {
    let g = 1;
    let mut w = W { r: &g };
    {
        let loc = 9;
        w.put(&loc);
    }
    return *w.r;
})",
        "does not live long enough",
    );

    // 34. Storing unannotated param into &mut Vector<&'x i32>.
    assert_err(
        "store unannotated ref into Vector<&'x i32>",
        "fn fill<'x>(w: &mut Vector<&'x i32>, a: &i32) { w.push(a); }\nfn main() i32 { return 0; }\n",
        "does not live long enough",
    );

    // 35. Passing local to &'static i32 parameter.
    assert_err(
        "local passed to &'static param",
        "fn need_static(r: &'static i32) i32 { return *r; }\nfn main() i32 { let x = 5; return need_static(&x); }\n",
        "static",
    );

    // 36. Calling &'static self method on a local.
    assert_err(
        "local autoref to &'static self",
        M"(struct K { pub n: i32 }
extend K { fn k(self: &'static Self) i32 { return self.n; } }
fn main() i32 { let s = K { n: 3 }; return s.k(); })",
        "static",
    );

    // 37. Struct field missing lifetime annotation.
    assert_err("struct field missing lifetime", "struct Bad { pub r: &i32 }\nfn main() i32 { return 0; }\n", "lifetime");

    // 38. Lifetime parameter after type parameter.
    assert_err(
        "lifetime param after type param",
        "fn bad<T, 'a>(x: &'a T) &'a T { return x; }\nfn main() i32 { return 0; }\n",
        "lifetime parameters must come before type parameters",
    );
}

// Group 3: Variance, function-pointer subtyping, and Rust #25860 lifetime-expansion tests.
@test
fn rust_soundness_variance() {
    assert_ok(
        "valid covariance and contravariance",
        M"(const C: i32 = 10;

// 39. Covariant &'static i32 -> &'a i32.
fn cov_ref<'a>(r: &'static i32) &'a i32 {
    return r;
}

// 40. Covariant fn() &'static i32 -> fn() &'a i32.
fn ret_static() &'static i32 { return &C; }
fn use_fn_cov<'a>(f: fn() &'a i32) &'a i32 { return f(); }
fn call_cov<'a>() &'a i32 { return use_fn_cov(ret_static); }

// 41. Contravariant for<'a> fn(&'a i32) -> fn(&'static i32).
fn any_ref(r: &i32) i32 { return *r; }
fn take_static_fn(f: fn(&'static i32) i32) i32 { return f(&C); }
fn call_contra() i32 { return take_static_fn(any_ref); }

fn main() i32 {
    let x = 1;
    let _ = cov_ref(&C);
    let _ = call_cov();
    return call_contra() + x;
}
)",
    );

    let mut fails = 0;
    // 42. Invariance of &mut &'a i32: cannot shorten &mut &'static i32 to &mut &'a i32.
    check_err(
        &mut fails,
        "invariance rejects shortening &mut &'static to &mut &'a",
        M"(const C: i32 = 1;
fn poison<'a>(slot: &mut &'a i32, loc: &'a i32) {
    *slot = loc;
}
fn main() i32 {
    let mut stat: &'static i32 = &C;
    {
        let loc = 9;
        poison(&mut stat, &loc);
    }
    return *stat;
})",
        "does not live long enough",
    );

    // 43. Invariance of &mut &'a i32 across function boundary (explicit signature).
    check_err(
        &mut fails,
        "invariance rejects &mut &'static i32 as &mut &'a i32 return",
        "fn bad<'a>(r: &'a mut &'static i32) &'a mut &'a i32 { return r; }\nfn main() i32 { return 0; }\n",
        "lifetime",
    );

    // 44. Invariance rejects lengthening &mut &'a i32 to &mut &'static i32.
    check_err(
        &mut fails,
        "invariance rejects lengthening &mut &'a to &mut &'static",
        "fn bad<'a>(r: &'a mut &'a i32) &'a mut &'static i32 { return r; }\nfn main() i32 { return 0; }\n",
        "lifetime",
    );

    // 45. Contravariance rejection (Rust #25860): fn(&'static i32) cannot be passed as for<'a> fn(&'a i32).
    check_err(
        &mut fails,
        "fn(&'static i32) rejected as for<'a> fn(&'a i32)",
        M"(fn needs_static(r: &'static i32) i32 { return *r; }
fn call_with_local(f: for<'a> fn(&'a i32) i32) i32 {
    let loc = 7;
    return f(&loc);
}
fn main() i32 { return call_with_local(needs_static); })",
        "lifetime",
    );

    // 46. Function pointer return covariance rejection: fn() &'a i32 cannot become fn() &'static i32.
    check_err(
        &mut fails,
        "fn() &'a i32 rejected as fn() &'static i32",
        M"(fn wrap<'a>(f: fn() &'a i32) fn() &'static i32 { return f; }
fn main() i32 { return 0; })",
        "lifetime",
    );

    // 47. Rust #25860 lifetime-expansion gadget without outlives bound.
    check_err(
        &mut fails,
        "Rust #25860 helper<'a, 'b> cannot transmute 'b to 'a",
        M"(fn expand<'a, 'b>(_witness: &'a &'b i32, x: &'b i32) &'a i32 {
    return x;
}
fn main() i32 { let a = 1; let b = 2; let rb = &b; return *expand(&rb, &a); })",
        "lifetime mismatch",
    );

    // 48. Invariance of []mut &'a i32 slice: storing local ref into []mut &'static i32.
    check_err(
        &mut fails,
        "invariance of []mut &'a i32 slice",
        M"(const C: i32 = 1;
fn put_slice<'a>(s: []mut &'a i32, loc: &'a i32) { s[0] = loc; }
fn main() i32 {
    let mut arr: [&'static i32; 1] = [&C];
    {
        let loc = 5;
        put_slice(arr, &loc);
    }
    return *arr[0];
})",
        "does not live long enough",
    );

    // 48b. Invariance of []mut &'a i32 return: cannot shorten []'a mut &'static i32 to []'a mut &'a i32.
    check_err(
        &mut fails,
        "invariance rejects []mut &'static to []mut &'a return",
        "fn bad<'a>(s: []'a mut &'static i32) []'a mut &'a i32 { return s; }\nfn main() i32 { return 0; }\n",
        "lifetime mismatch",
    );

    // 48c. Invariance of UnsafeCell wrapper: cannot shorten &MyCell<&'static i32> to &MyCell<&'a i32>.
    check_err(
        &mut fails,
        "invariance rejects &MyCell<&'static> to &MyCell<&'a> return",
        "struct MyCell<T> { pub v: UnsafeCell<T> }\nfn bad<'a>(c: &'a MyCell<&'static i32>) &'a MyCell<&'a i32> { return c; }\nfn main() i32 { return 0; }\n",
        "lifetime mismatch",
    );

    // 48d. Invariance of struct holding &'a mut &'a i32.
    check_err(
        &mut fails,
        "invariance of struct holding &mut &'a i32",
        "struct Inv<'a> { pub r: &'a mut &'a i32 }\nfn bad<'a>(v: Inv<'static>) Inv<'a> { return v; }\nfn main() i32 { return 0; }\n",
        "lifetime mismatch",
    );

    // 48e. Invariance when storing &'a mut &'static i32 into *dst (&mut &'a mut &'a i32).
    check_err(
        &mut fails,
        "invariance rejects storing &mut &'static into *dst of &mut &mut &'a",
        "fn bad<'a>(dst: &mut &'a mut &'a i32, r: &'a mut &'static i32) { *dst = r; }\nfn main() i32 { return 0; }\n",
        "does not live long enough",
    );

    // 48f. Contravariant struct rejects shortening Contra<'static> to Contra<'a>.
    check_err(
        &mut fails,
        "contravariant struct rejects Contra<'static> to Contra<'a>",
        "struct Contra<'a> { pub f: fn(&'a i32) i32 }\nfn bad<'a>(c: Contra<'static>) Contra<'a> { return c; }\nfn main() i32 { return 0; }\n",
        "lifetime mismatch",
    );

    // 48g. Valid covariant stores into *dst (&mut &'a i32) and **dst (&mut &'a mut &'a i32), plus contravariant struct.
    assert_ok(
        "valid covariant stores into &mut params and contravariant fn struct",
        M"(struct Contra<'a> { pub f: fn(&'a i32) i32 }
fn ok_store<'a>(dst: &mut &'a i32, src: &'static i32) { *dst = src; }
fn ok_double<'a>(dst: &mut &'a mut &'a i32, src: &'static i32) { **dst = src; }
fn ok_contra<'a>(c: Contra<'a>) Contra<'static> { return c; }
fn id(r: &i32) i32 { return *r; }
fn main() i32 { let c = Contra { f: id }; let c2 = ok_contra(c); let x = 5; return (c2.f)(&x); })",
    );

    assert(fails == 0, "variance soundness");
}

// Group 4: dyn objects, closures, and 'static bounds soundness (Rust #70791, #84533).
@test
fn rust_soundness_dyn_and_closures() {
    assert_ok(
        "valid dyn and closure lifetime cases",
        M"(interface Eval { fn eval(self: &Self) i32; }
struct ConstVal { pub n: i32 }
extend ConstVal as Eval { pub fn eval(self: &Self) i32 { return self.n; } }

const GLOBAL_CV: ConstVal = ConstVal { n: 5 };

// 49. Owned Box<dyn fn() i32> capturing only owned Copy value is valid.
fn mk_owned_fn(k: i32) Box<dyn fn() i32> {
    return Box::new(|| k + 1);
}

// 50. &'static dyn Eval coerces to &'a dyn Eval (covariant in object lifetime).
fn cov_dyn<'a>(d: &'static dyn Eval) &'a dyn Eval {
    return d;
}

// 51. Generic T: 'static accepts owned types (i32, String).
fn keep_static<T: 'static>(v: T) T { return v; }

// 52. Moving a Free value into a returned fn move closure.
fn mk_mover() Box<dyn fn() i32> {
    let s = String::from_str("hello");
    return Box::new(fn() i32 { return s.len() as i32; });
}

fn main() i32 {
    let f = mk_owned_fn(4);
    let d: &'static dyn Eval = &GLOBAL_CV;
    let d2 = cov_dyn(d);
    let _ = keep_static(3);
    let _ = keep_static(String::from_str("a"));
    let m = mk_mover();
    return f() + d2.eval() + m();
}
)",
    );

    let mut fails = 0;
    // 53. Boxing a struct holding a local borrow as Box<dyn I> (must satisfy 'static).
    check_err(
        &mut fails,
        "Box<dyn I> rejects struct holding local ref",
        M"(interface Eval { fn eval(self: &Self) i32; }
struct RefVal<'a> { pub r: &'a i32 }
extend<'a> RefVal<'a> as Eval { pub fn eval(self: &Self) i32 { return *self.r; } }
fn mk<'a>(r: &'a i32) Box<dyn Eval> {
    return Box::<RefVal<'a>>::new(RefVal { r: r });
}
fn main() i32 {
    let x = 7;
    let b = mk(&x);
    return b.eval();
})",
        "lifetime mismatch",
    );

    // 54. Returning Box<dyn fn() i32> capturing local ref.
    check_err(
        &mut fails,
        "Box<dyn fn()> rejects capturing local ref",
        M"(fn mk() Box<dyn fn() i32> {
    let x = 7;
    let r = &x;
    return Box::new(|| *r);
}
fn main() i32 { let f = mk(); return f(); })",
        "does not",
    );

    // 55. Returning Box<dyn fn() i32> capturing param borrow.
    check_err(
        &mut fails,
        "Box<dyn fn()> rejects capturing param ref",
        M"(fn mk(r: &i32) Box<dyn fn() i32> {
    return Box::new(|| *r);
}
fn main() i32 { let x = 7; let f = mk(&x); return f(); })",
        "lifetime mismatch",
    );

    // 56. Struct with Box<dyn fn()> field rejects borrowing closure.
    check_err(
        &mut fails,
        "struct with Box<dyn fn()> field rejects borrowing closure",
        M"(struct Cb { pub f: Box<dyn fn() i32> }
fn mk(r: &i32) Cb { return Cb { f: Box::new(|| *r) }; }
fn main() i32 { let x = 1; let c = mk(&x); return (c.f)(); })",
        "static",
    );

    // 57. &mut dyn I cannot escape inner block.
    check_err(
        &mut fails,
        "&mut dyn I cannot escape local scope",
        M"(interface Bump { fn bump(self: &mut Self) i32; }
struct C { pub n: i32 }
extend C as Bump { pub fn bump(self: &mut Self) i32 { self.n += 1; return self.n; } }
fn main() i32 {
    let d: &mut dyn Bump;
    {
        let mut c = C { n: 0 };
        d = &mut c;
    }
    return d.bump();
})",
        "does not live long enough",
    );

    // 58. Upcast &dyn Sub -> &dyn Super cannot escape local scope.
    check_err(
        &mut fails,
        "upcast &dyn Sub to &dyn Super keeps local lifetime",
        M"(interface Super { fn s(self: &Self) i32; }
interface Sub: Super { fn sub(self: &Self) i32; }
struct A { pub n: i32 }
extend A as Super { pub fn s(self: &Self) i32 { return self.n; } }
extend A as Sub { pub fn sub(self: &Self) i32 { return self.n + 1; } }
fn up<'a>(x: &'a dyn Sub) &'a dyn Super { return x; }
fn main() i32 {
    let d: &dyn Super;
    {
        let a = A { n: 3 };
        let sub: &dyn Sub = &a;
        d = up(sub);
    }
    return d.s();
})",
        "does not live long enough",
    );

    // 59. &'a dyn I tied to input keeps input borrowed against mutation.
    check_err(
        &mut fails,
        "&'a dyn I keeps referent borrowed",
        M"(interface I { fn v(self: &Self) i32; }
struct A { pub n: i32 }
extend A as I { pub fn v(self: &Self) i32 { return self.n; } }
fn view<'a>(a: &'a A) &'a dyn I { return a; }
fn main() i32 {
    let mut a = A { n: 1 };
    let d = view(&a);
    a.n = 2;
    return d.v();
})",
        "cannot assign to this value while it is borrowed",
    );

    // 60. Generic T: 'static rejects local reference.
    check_err(
        &mut fails,
        "T: 'static rejects &local",
        "fn need<T: 'static>(x: T) T { return x; }\nfn main() i32 { let x = 5; return *need(&x); }\n",
        "static",
    );

    // 61. Generic T: 'static rejects struct wrapping local reference.
    check_err(
        &mut fails,
        "T: 'static rejects struct holding &local",
        M"(struct W<'a> { pub r: &'a i32 }
fn need<T: 'static>(x: T) T { return x; }
fn main() i32 { let x = 5; let w = need(W { r: &x }); return *w.r; })",
        "static",
    );

    // 62. &dyn I<T> is invariant in interface type arguments.
    check_err(
        &mut fails,
        "&dyn I<&'static i32> invariant in interface arg",
        M"(interface Boxed<T> { fn get(self: &Self) T; }
struct H { pub r: &'static i32 }
extend H as Boxed<&'static i32> { pub fn get(self: &Self) &'static i32 { return self.r; } }
fn bad<'a>(d: &'a dyn Boxed<&'static i32>) &'a dyn Boxed<&'a i32> { return d; }
fn main() i32 { return 0; })",
        "mismatch",
    );

    // 63. Passing closure capturing local ref into function taking Box<dyn fn()>.
    check_err(
        &mut fails,
        "passing borrowing closure to Box<dyn fn()> param",
        M"(fn run_boxed(f: Box<dyn fn() i32>) i32 { return f(); }
fn main() i32 {
    let x = 9;
    let r = &x;
    return run_boxed(Box::new(|| *r + 1));
})",
        "static",
    );

    // 64. Returning &i32 from a closure that borrows its own local.
    check_err(
        &mut fails,
        "closure cannot return reference to its own local",
        M"(fn main() i32 {
    let f = || {
        let loc = 5;
        return &loc;
    };
    return *f();
})",
        "does not",
    );

    // 65. Calling a closure returned via fn pointer when it captures state is rejected.
    check_err(
        &mut fails,
        "capturing closure cannot coerce to fn pointer",
        M"(fn take(f: fn() i32) i32 { return f(); }
fn main() i32 {
    let x = 5;
    return take(|| x);
})",
        "a capturing closure cannot be passed as a bare 'fn' pointer",
    );
    assert(fails == 0, "dyn and closures soundness");
}
