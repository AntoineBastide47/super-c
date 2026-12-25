// High-signal Rust drop order, dropck, RAII, Free, defer, and unwinding soundness invariants
// (modeled on Rust #16758, #21232, #22323, #30822, #52304, #59875, #71836 and tests/ui/drop*).
import tests::harness as h;

fn check_err(fails: &mut i32, label: str, src: str, needle: str) {
    let c = h::compile(src, h::STAGE_TYPECHECK);
    let first = str::from_cbuf(c.first);
    if c.ok() || !c.msg_has(needle) {
        eprintln("FAIL {}: stage {}: {} (want '{}')", label, c.stage, first, needle);
        *fails += 1;
    }
}

// Group 1: Compile-time Free, Box, dropck, defer, and const-ownership rejections (20 cases).
@test
fn rust_soundness_drop_compile_reject() {
    let mut fails = 0;

    // 1. Explicit .free() on a borrowed value.
    check_err(
        &mut fails,
        "cannot free a borrowed value",
        M"(fn main() i32 {
    let mut s = String::from_str("hi");
    let r = &s;
    s.free();
    return r.len() as i32;
})",
        "cannot free a borrowed value",
    );

    // 2. Use after explicit .free().
    check_err(
        &mut fails,
        "use after free",
        M"(fn main() i32 {
    let mut s = String::from_str("hi");
    s.free();
    return s.len() as i32;
})",
        "use after free",
    );

    // 3. Explicit .free() on a value holding a Box through a &mut ref outside free().
    check_err(
        &mut fails,
        "cannot free Box-holding struct through &mut ref",
        M"(struct Holder { pub b: Box<i32> }
fn kill(h: &mut Holder) { h.free(); }
fn main() i32 { let mut h = Holder { b: Box::new(1) }; kill(&mut h); return 0; })",
        "holds a Box",
    );

    // 4. Explicit .free() on generic &mut T outside free() (T may hold a Box).
    check_err(
        &mut fails,
        "cannot free generic &mut T outside free()",
        M"(fn kill<T: Free>(x: &mut T) { x.free(); }
fn main() i32 { let mut s = String::from_str("a"); kill(&mut s); return 0; })",
        "Box",
    );

    // 5. Reflect::zeroed cannot build a value holding a Box.
    check_err(
        &mut fails,
        "Reflect::zeroed rejects Box",
        M"(struct Holder { pub b: Box<i32> }
fn main() i32 {
    let h: Holder = unsafe Reflect::zeroed::<Holder>();
    return *h.b;
})",
        "Box",
    );

    // 6. Omitting a Box field in a struct literal (zero-fill forbidden).
    check_err(
        &mut fails,
        "omitted Box field rejected in struct literal",
        M"(struct Holder { pub n: i32, pub b: Box<i32> }
fn main() i32 { let h = Holder { n: 1 }; return h.n; })",
        "missing field 'b'",
    );

    // 7. Omitting a &T field in a struct literal (zero-fill forbidden).
    check_err(
        &mut fails,
        "omitted &T field rejected in struct literal",
        M"(struct RefH<'a> { pub n: i32, pub r: &'a i32 }
fn main() i32 { let h = RefH { n: 1 }; return h.n; })",
        "missing field 'r'",
    );

    // 8. Omitting a fn pointer field in a struct literal (zero-fill forbidden).
    check_err(
        &mut fails,
        "omitted fn pointer field rejected in struct literal",
        M"(struct FnH { pub n: i32, pub f: fn() i32 }
fn main() i32 { let h = FnH { n: 1 }; return h.n; })",
        "missing field 'f'",
    );

    // 9. Uninitialized Free-typed binding rejected.
    check_err(
        &mut fails,
        "uninitialized Free binding rejected",
        "fn main() i32 { let s: String; s = String::from_str(\"a\"); return s.len() as i32; }\n",
        "must be initialized when declared",
    );

    // 10. Moving an owning part out of custom-Free struct via switch pattern.
    check_err(
        &mut fails,
        "switch cannot move owning field out of custom Free struct",
        M"(struct Custom { pub s: String }
extend Custom as Free { fn free(self: &mut Custom) { self.s.free(); } }
fn main() i32 {
    let c = Custom { s: String::from_str("hi") };
    return switch c { Custom { s } => s.len() as i32 };
})",
        "cannot move a part out of a value whose type implements Free",
    );

    // 11. Struct update syntax rejected on struct with custom Free.
    check_err(
        &mut fails,
        "struct update rejected on custom Free struct",
        M"(struct Custom { pub a: i32, pub s: String }
extend Custom as Free { fn free(self: &mut Custom) { self.s.free(); } }
fn main() i32 {
    let base = Custom { a: 1, s: String::from_str("hi") };
    let next = Custom { a: 2, ..base };
    return next.a;
})",
        "Free",
    );

    // 12. static mut cannot hold an owning Free type.
    check_err(
        &mut fails,
        "static mut rejects owning Free type",
        "static mut BAD: String = String::from_str(\"x\");\nfn main() i32 { return 0; }\n",
        "static mut",
    );

    // 13. Moving an owning value out of a const binding.
    check_err(
        &mut fails,
        "cannot move out of const binding",
        M"(struct Own { pub n: i32 }
extend Own as Free { fn free(self: &mut Own) {} }
const K: Own = Own { n: 7 };
fn sink(o: Own) i32 { return o.n; }
fn main() i32 { return sink(K); })",
        "cannot move a value out of a 'const' binding",
    );

    // 14. Dropck (Rust #16758 / RFC 1238): Free struct borrowing a sibling declared AFTER it
    //     would read freed/dangling memory during drop because locals drop in reverse order.
    check_err(
        &mut fails,
        "dropck: Free struct cannot borrow sibling declared after it",
        M"(struct Bomb<'a> { pub r: &'a i32 }
extend<'a> Bomb<'a> as Free {
    fn free(self: &mut Self) { let _ = *self.r; }
}
fn main() i32 {
    let mut b = Bomb { r: &0 };
    let x = 42;
    b.r = &x;
    return *b.r;
})",
        "does not live long enough",
    );

    // 15. Dropck with owning sibling: Bomb<'a> borrows String declared after Bomb.
    check_err(
        &mut fails,
        "dropck: Free struct borrowing String declared after it",
        M"(struct Bomb<'a> { pub r: &'a String }
extend<'a> Bomb<'a> as Free {
    fn free(self: &mut Self) { let _ = self.r.len(); }
}
fn main() i32 {
    let s1 = String::from_str("first");
    let mut b = Bomb { r: &s1 };
    let s2 = String::from_str("second");
    b.r = &s2;
    return b.r.len() as i32;
})",
        "does not live long enough",
    );

    // 16. defer using a moved value is rejected.
    check_err(
        &mut fails,
        "defer cannot use moved value",
        M"(fn sink(s: String) usize { return s.len(); }
fn main() i32 {
    let s = String::from_str("hi");
    defer { let _ = s.len(); }
    let _ = sink(s);
    return 0;
})",
        "moved",
    );

    // 17. defer mutating value while borrowed by an earlier LIFO defer (runs after mutation).
    check_err(
        &mut fails,
        "defer cannot mutate value while borrowed",
        M"(fn main() i32 {
    let mut x = 1;
    let r = &x;
    defer { let _ = *r; }
    defer { x = 2; }
    return 0;
})",
        "borrowed",
    );

    // 18. Blanket Free conformance rejected.
    check_err(
        &mut fails,
        "blanket Free conformance rejected",
        M"(interface Tag {}
extend<T: Tag> T as Free { fn free(self: &mut Self) {} }
fn main() i32 { return 0; })",
        "Free",
    );

    // 19. Duplicate Free conformance on same struct rejected.
    check_err(
        &mut fails,
        "duplicate Free conformance rejected",
        M"(struct Dup { pub n: i32 }
extend Dup as Free { fn free(self: &mut Self) {} }
extend Dup as Free { fn free(self: &mut Self) {} }
fn main() i32 { return 0; })",
        "duplicate",
    );

    // 20. Free on generic struct with swapped parameter order rejected.
    check_err(
        &mut fails,
        "Free with reordered generic params rejected",
        M"(struct G<A, B> { pub a: A, pub b: B }
extend<B, A> G<A, B> as Free { fn free(self: &mut Self) {} }
fn main() i32 { return 0; })",
        "Free",
    );

    assert(fails == 0, "drop compile rejections");
}

// Group 2: Runtime drop order, exact counts, control flow, containers, defer, and unwind safety.
// All normal cases share one ExitBatch binary (rung 4, with SC_LEAK_CHECK=fatal).
@test
fn rust_soundness_drop_runtime_order() {
    let mut b = h::ExitBatch::new();

    // Cases 21-35: LIFO locals, blocks, structs, tuples, enums, branches, loops, early returns, ?
    b.add(
        "LIFO locals, blocks, structs, tuples, enums, branches, loops, returns",
        M"(static mut LOG: [i32; 64] = [0; 64];
static mut LEN: usize = 0;

fn reset() { unsafe { LEN = 0; } }
fn push_log(id: i32) {
    unsafe {
        if LEN < 64 {
            LOG[LEN] = id;
            LEN += 1;
        }
    }
}
fn check_log(want: []i32) bool {
    unsafe {
        if LEN != want.len() { return false; }
        for i in 0..want.len() {
            if LOG[i] != want[i] { return false; }
        }
        return true;
    }
}

struct T { pub id: i32 }
extend T as Free {
    fn free(self: &mut T) { push_log(self.id); }
}
struct Pair { pub a: T, pub b: T }
enum Choice { One(T), Two(T, T), Empty }

fn mk(id: i32) T { return T { id: id }; }
fn sink(t: T) { let _ = t.id; }

fn early_ret(flag: bool) i32 {
    let a = mk(1);
    if flag {
        let b = mk(2);
        return a.id + b.id;
    }
    let c = mk(3);
    return a.id + c.id;
}

fn try_prop(fail: bool) Result<i32, i32> {
    let a = mk(10);
    let r: Result<i32, i32> = if fail { Err(1) } else { Ok(2) };
    let v = r?;
    let b = mk(20);
    return Ok(a.id + b.id + v);
}

fn main() i32 {
    // 21. LIFO local drop order.
    reset();
    {
        let a = mk(1);
        let b = mk(2);
        let c = mk(3);
        let _ = a.id + b.id + c.id;
    }
    if !check_log([3, 2, 1]) { return 1; }

    // 22. Nested blocks drop inner before outer.
    reset();
    {
        let outer = mk(1);
        {
            let inner = mk(2);
            let _ = inner.id;
        }
        let after = mk(3);
        let _ = outer.id + after.id;
    }
    if !check_log([2, 3, 1]) { return 2; }

    // 23. Derived Free struct drops every field once.
    reset();
    {
        let p = Pair { a: mk(1), b: mk(2) };
        let _ = p.a.id + p.b.id;
    }
    if unsafe LEN != 2 { return 3; }

    // 24. Tuple drops every owning element once.
    reset();
    {
        let t = (mk(10), mk(20));
        let _ = t.0.id + t.1.id;
    }
    if unsafe LEN != 2 { return 4; }

    // 25. Enum drops only active variant payload.
    reset();
    {
        let e1 = Choice::One(mk(7));
        let e2 = Choice::Empty;
        let e3 = Choice::Two(mk(8), mk(9));
        let _ = &e1;
        let _ = &e2;
        let _ = &e3;
    }
    if unsafe LEN != 3 { return 5; }

    // 26. Conditional move: moved branch drops in sink, unmoved drops at scope exit.
    reset();
    for step in 0..2 {
        let x = mk(step + 1);
        if step == 0 {
            sink(x);
            push_log(99);
        }
    }
    if !check_log([1, 99, 2]) { return 6; }

    // 27. Early return drops only initialized locals in LIFO order.
    reset();
    let _ = early_ret(true);
    if !check_log([2, 1]) { return 7; }

    // 28. ? propagation drops live locals and skips later locals.
    reset();
    let _ = try_prop(true);
    if !check_log([10]) { return 8; }
    reset();
    let _ = try_prop(false);
    if !check_log([20, 10]) { return 9; }

    // 29. Loop break drops iteration local once.
    reset();
    for i in 0..5 {
        let x = mk(i + 1);
        if i == 2 {
            let y = mk(100);
            let _ = x.id + y.id;
            break;
        }
    }
    if !check_log([1, 2, 100, 3]) { return 10; }

    // 30. Loop continue drops iteration local before next iteration.
    reset();
    for i in 0..3 {
        let x = mk(i + 1);
        if i == 1 {
            let _ = x.id;
            continue;
        }
        let y = mk(i + 10);
        let _ = x.id + y.id;
    }
    if !check_log([10, 1, 2, 12, 3]) { return 11; }

    // 31. Reassignment frees old value before scope exit frees new value.
    reset();
    {
        let mut x = mk(1);
        x = mk(2);
        push_log(99);
        let _ = x.id;
    }
    if !check_log([1, 99, 2]) { return 12; }

    // 32. Move then reinit does NOT double-drop old value.
    reset();
    {
        let mut x = mk(1);
        sink(x);
        push_log(50);
        x = mk(2);
        push_log(60);
        let _ = x.id;
    }
    if !check_log([1, 50, 60, 2]) { return 13; }

    // 33. Short-circuit && / || construct and drop RHS only when evaluated (temporaries drop at block exit).
    reset();
    {
        let _ = false && (mk(1).id == 1);
        let _ = true || (mk(2).id == 2);
    }
    if unsafe LEN != 0 { return 14; }
    {
        let _ = true && (mk(3).id == 3);
    }
    {
        let _ = false || (mk(4).id == 4);
    }
    if !check_log([3, 4]) { return 15; }

    // 34. forget(x) suppresses destructor completely.
    reset();
    {
        let x = mk(77);
        forget(x);
    }
    if unsafe LEN != 0 { return 16; }

    // 35. Struct update overrides owning field (dropping old at scope exit) and moves kept field once.
    reset();
    {
        let base = Pair { a: mk(1), b: mk(2) };
        let next = Pair { a: mk(3), ..base };
        push_log(99);
        let _ = next.a.id + next.b.id;
    }
    if !check_log([99, 1, 3, 2]) { return 17; }

    return 0;
}
)",
        0,
    );

    // Cases 36-46: defer, defer(ok/err), Box, Box<dyn>, Vector, Option, Uninit, generic release, conditional Free
    b.add(
        "defer, Box, Box<dyn>, Vector, Option, Uninit, conditional Free drop exactness",
        M"(static mut LOG: [i32; 64] = [0; 64];
static mut LEN: usize = 0;

fn reset() { unsafe { LEN = 0; } }
fn push_log(id: i32) {
    unsafe {
        if LEN < 64 {
            LOG[LEN] = id;
            LEN += 1;
        }
    }
}
fn check_log(want: []i32) bool {
    unsafe {
        if LEN != want.len() { return false; }
        for i in 0..want.len() {
            if LOG[i] != want[i] { return false; }
        }
        return true;
    }
}

struct T { pub id: i32 }
extend T as Free { fn free(self: &mut T) { push_log(self.id); } }
fn mk(id: i32) T { return T { id: id }; }

interface Ping { fn ping(self: &Self) i32; }
extend T as Ping { pub fn ping(self: &Self) i32 { return self.id; } }

fn release<U>(x: U) { let _ = &x; }

struct CondWrap<U> { pub u: U, pub extra: T }
extend<U: Free> CondWrap<U> as Free {
    fn free(self: &mut Self) {
        push_log(700);
        self.u.free();
        self.extra.free();
    }
}

fn defer_and_locals(fail: bool) Result<i32, i32> {
    let a = mk(1);
    defer push_log(10);
    defer(ok) push_log(20);
    defer(err) push_log(30);
    let b = mk(2);
    if fail { return Err(1); }
    return Ok(a.id + b.id);
}

fn main() i32 {
    // 36. defer runs LIFO before locals drop (including locals declared after defer).
    reset();
    let _ = defer_and_locals(false);
    if !check_log([20, 10, 2, 1]) { return 1; }

    // 37. defer(err) + defer + locals on Err return.
    reset();
    let _ = defer_and_locals(true);
    if !check_log([30, 10, 2, 1]) { return 2; }

    // 38. Box<T> deep-frees payload once.
    reset();
    {
        let bx = Box::<T>::new(mk(5));
        let _ = bx.id;
    }
    if !check_log([5]) { return 3; }

    // 39. Box<dyn Ping> deep-frees concrete payload via vtable __free.
    reset();
    {
        let bx: Box<dyn Ping> = Box::<T>::new(mk(6));
        if bx.ping() != 6 { return 4; }
    }
    if !check_log([6]) { return 5; }

    // 40. Vector<T> drops elements on pop, clear, and scope exit without leaks.
    reset();
    {
        let mut v = Vector::<T>::new();
        v.push(mk(1));
        v.push(mk(2));
        v.push(mk(3));
        let _ = v.pop();
        v.clear();
        v.push(mk(4));
    }
    if unsafe LEN != 4 { return 6; }

    // 41. Option<T> overwrite drops old Some before holding None or new Some.
    reset();
    {
        let mut o: Option<T> = Some(mk(1));
        o = Some(mk(2));
        push_log(99);
        o = None;
        push_log(100);
        let _ = &o;
    }
    if !check_log([1, 99, 2, 100]) { return 7; }

    // 42. Uninit<T> initialized through raw store drops exactly once.
    reset();
    {
        let mut u = Uninit::<T> { none: 0 };
        let p = (&mut u.value) as *mut T;
        unsafe *p = mk(44);
        let v = unsafe *p;
        let _ = v.id;
    }
    if !check_log([44]) { return 8; }

    // 43. Generic release<T> drops Free type and is no-op for scalar.
    reset();
    release(mk(88));
    release(123);
    if !check_log([88]) { return 9; }

    // 44. Conditional extend<U: Free> runs custom Free for T, derived Free for i32.
    reset();
    {
        let w1 = CondWrap::<T> { u: mk(1), extra: mk(2) };
        let _ = w1.extra.id;
    }
    if !check_log([700, 1, 2]) { return 10; }
    reset();
    {
        let w2 = CondWrap::<i32> { u: 5, extra: mk(3) };
        let _ = w2.u;
    }
    if !check_log([3]) { return 11; }

    // 45. Loop conditionally moving and reinitializing: drops == constructions.
    reset();
    {
        let mut x = mk(1);
        for i in 0..4 {
            if i % 2 == 0 {
                release(x);
                x = mk(i + 10);
            }
        }
        let _ = x.id;
    }
    if unsafe LEN != 3 { return 12; }

    // 46. String / Vector inside Box<dyn> and nested containers (verified by SC_LEAK_CHECK=fatal).
    {
        let mut outer = Vector::<Vector<String>>::new();
        for _ in 0..4 {
            let mut inner = Vector::<String>::new();
            inner.push(String::from_str("alpha"));
            inner.push(String::from_str("beta_long_string_exceeding_inline_cap_1234567890"));
            outer.push(inner);
        }
    }

    return 0;
}
)",
        0,
    );

    // Case 47: Panic-during-assignment-drop (Rust #52304): when old.free() panics during
    // `x = fresh;`, old is dropped once before aborting (never double-dropped).
    {
        let r = h::compile_and_run(
            M"(struct Boom { pub id: i32, pub arm: bool }
extend Boom as Free {
    fn free(self: &mut Boom) {
        eprintln("FREE:{}", self.id);
        if self.arm {
            panic("boom_in_drop");
        }
    }
}
fn main() i32 {
    let mut x = Boom { id: 1, arm: true };
    x = Boom { id: 2, arm: false };
    return x.id;
}
)",
        );
        assert(r.built && r.exit != 0, "Case 47 must build and trap on panic in old.free()");
        let out = unsafe str::from_cstr(r.out);
        let i1 = out.find("FREE:1");
        let ib = out.find("boom_in_drop");
        assert(i1 >= 0 && ib > i1, "Case 47 must drop old (FREE:1) before panic");
        assert(out.slice(i1 as usize + 6, out.len()).find("FREE:1") < 0, "Case 47 must not double-drop old (FREE:1)");
    }

    // Case 48: Panic inside a scope unwinds previously-initialized locals cleanly (zero leaks).
    b.add_trap(
        "panic unwinds prior owning locals cleanly",
        M"(struct Guard { pub s: String }
fn main() i32 {
    let g1 = Guard { s: String::from_str("heap_string_over_inline_capacity_1234567890") };
    let g2 = Guard { s: String::from_str("another_heap_string_over_inline_cap_1234567890") };
    let _ = g1.s.len() + g2.s.len();
    panic("unwind_check");
    return 0;
}
)",
        "unwind_check",
    );

    b.run();
}
