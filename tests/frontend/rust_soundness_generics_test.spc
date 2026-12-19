// High-signal Rust generics, interfaces, const generics, Copy/Free, dyn-compatibility,
// recursive type cycles, and const-safety invariants (modeled on Rust #25041, #43784, #49824,
// #57893, #68436, #79690 and tests/ui/generics, const-generics, traits).
import tests::harness as h;
import tests::cli_harness as cli;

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

// Group 1: Infinite-size / recursive type cycle rejections (8 cases).
@test
fn rust_soundness_recursive_types() {
    let mut fails = 0;

    // 1. Direct self-referential struct rejected.
    check_err(
        &mut fails,
        "direct recursive struct rejected",
        "struct Loop { pub next: Loop }\nfn main() i32 { return 0; }\n",
        "infinite size",
    );

    // 2. Mutually recursive structs A -> B -> A rejected.
    check_err(
        &mut fails,
        "mutually recursive structs rejected",
        "struct A { pub b: B }\nstruct B { pub a: A }\nfn main() i32 { return 0; }\n",
        "infinite size",
    );

    // 3. Direct recursive enum without indirection rejected.
    check_err(
        &mut fails,
        "direct recursive enum rejected",
        "enum List { Cons(i32, List), Nil }\nfn main() i32 { return 0; }\n",
        "infinite size",
    );

    // 4. Recursive struct through fixed array [S; 1] rejected.
    check_err(
        &mut fails,
        "recursive struct through array rejected",
        "struct ArrLoop { pub a: [ArrLoop; 1] }\nfn main() i32 { return 0; }\n",
        "infinite size",
    );

    // 5. Recursive struct through tuple rejected.
    check_err(
        &mut fails,
        "recursive struct through tuple rejected",
        "struct TupLoop { pub t: (i32, TupLoop) }\nfn main() i32 { return 0; }\n",
        "infinite size",
    );

    // 6. Recursive struct through Option<Self> rejected.
    check_err(
        &mut fails,
        "recursive struct through Option<Self> rejected",
        "struct OptLoop { pub next: Option<OptLoop> }\nfn main() i32 { return 0; }\n",
        "infinite size",
    );

    // 7. Generic recursive struct through Option<Node<T>> rejected.
    check_err(
        &mut fails,
        "generic recursive struct through Option rejected",
        "struct Node<T> { pub v: T, pub next: Option<Node<T>> }\nfn main() i32 { let _ = sizeof(Node<i32>); return 0; }\n",
        "infinite size",
    );

    // 8. Valid indirection through Box<Node> or *const Node is accepted.
    assert_ok(
        "indirected recursive types via Box and raw pointer are valid",
        M"(struct ListNode { pub v: i32, pub next: Option<Box<ListNode>> }
struct RawNode { pub v: i32, pub next: *const RawNode }
fn main() i32 {
    let n = ListNode { v: 1, next: None };
    let r = RawNode { v: 2, next: null };
    return n.v + r.v;
})",
    );

    assert(fails == 0, "recursive type soundness");
}

// Group 2: Copy / Free / generic ownership & trait-bound soundness (14 cases).
@test
fn rust_soundness_copy_and_bounds() {
    let mut fails = 0;

    // 9. Explicit extend String as Copy rejected (owning type cannot be Copy).
    check_err(
        &mut fails,
        "String cannot implement Copy",
        "extend String as Copy {}\nfn main() i32 { return 0; }\n",
        "Copy",
    );

    // 10. Struct containing Free field cannot implement Copy.
    check_err(
        &mut fails,
        "struct holding String cannot implement Copy",
        "struct Wrap { pub s: String }\nextend Wrap as Copy {}\nfn main() i32 { return 0; }\n",
        "Copy",
    );

    // 11. Struct holding &mut i32 cannot implement Copy (aliasing soundness!).
    check_err(
        &mut fails,
        "struct holding &mut i32 cannot implement Copy",
        "struct MutWrap<'a> { pub r: &'a mut i32 }\nextend<'a> MutWrap<'a> as Copy {}\nfn main() i32 { return 0; }\n",
        "Copy",
    );

    // 12. Passing &mut i32 to T: Copy function rejected.
    check_err(
        &mut fails,
        "&mut i32 does not satisfy T: Copy",
        "fn dup<T: Copy>(x: T) (T, T) { return (x, x); }\nfn main() i32 { let mut v = 1; let (a, b) = dup(&mut v); return *a + *b; }\n",
        "Copy",
    );

    // 13. Passing String to T: Copy function rejected.
    check_err(
        &mut fails,
        "String does not satisfy T: Copy",
        "fn dup<T: Copy>(x: T) (T, T) { return (x, x); }\nfn main() i32 { let s = String::from_str(\"a\"); let (a, b) = dup(s); return (a.len() + b.len()) as i32; }\n",
        "Copy",
    );

    // 14. Unbounded generic T moves on use (cannot be used twice without Copy bound).
    check_err(
        &mut fails,
        "unbounded T moves on use",
        "fn dup<T>(x: T) (T, T) { return (x, x); }\nfn main() i32 { let (a, b) = dup(1); return a + b; }\n",
        "use of moved value",
    );

    // 15. Unsatisfied interface bound rejected.
    check_err(
        &mut fails,
        "unsatisfied interface bound rejected",
        M"(interface Foo { fn foo(self: &Self) i32; }
struct Bar { pub x: i32 }
fn call<T: Foo>(v: &T) i32 { return v.foo(); }
fn main() i32 { let b = Bar { x: 1 }; return call(&b); })",
        "Foo",
    );

    // 16. Generic interface argument mismatch in bound rejected (T: I<bool> vs I<i32>).
    check_err(
        &mut fails,
        "generic interface arg mismatch rejected",
        M"(interface I<A> { fn get(self: &Self) A; }
struct S { pub n: i32 }
extend S as I<i32> { pub fn get(self: &Self) i32 { return self.n; } }
fn want_bool<T: I<bool>>(v: &T) bool { return v.get(); }
fn main() i32 { let s = S { n: 1 }; return want_bool(&s) as i32; })",
        "I<bool>",
    );

    // 17. Associated type mismatch in bound rejected (T: Prod<Output = bool> vs Output = i32).
    check_err(
        &mut fails,
        "associated type mismatch rejected",
        M"(interface Prod { type Output; fn make(self: &Self) Self::Output; }
struct S { pub n: i32 }
extend S as Prod { type Output = i32; pub fn make(self: &Self) i32 { return self.n; } }
fn want<T: Prod<Output = bool>>(v: &T) bool { return v.make(); }
fn main() i32 { let s = S { n: 1 }; return want(&s) as i32; })",
        "Output",
    );

    // 18. Overlapping blanket conformances rejected.
    check_err(
        &mut fails,
        "overlapping blanket conformances rejected",
        M"(interface A {}
interface B {}
interface Target { fn f(self: &Self) i32; }
extend<T: A> T as Target { pub fn f(self: &Self) i32 { return 1; } }
extend<T: B> T as Target { pub fn f(self: &Self) i32 { return 2; } }
fn main() i32 { return 0; })",
        "conflicting conformances",
    );

    // 19. Duplicate method definition across overlapping plain extends rejected.
    check_err(
        &mut fails,
        "duplicate method across overlapping plain extends",
        M"(struct Box2<T> { pub v: T }
extend<T> Box2<T> { fn f(self: &Self) i32 { return 1; } }
extend Box2<i32> { fn f(self: &Self) i32 { return 2; } }
fn main() i32 { return 0; })",
        "duplicate definition of 'f'",
    );

    // 20. Zeroable conformance without unsafe extend rejected.
    check_err(
        &mut fails,
        "Zeroable requires unsafe extend",
        "struct Secret { x: i32 }\nextend Secret as Zeroable {}\nfn main() i32 { return 0; }\n",
        "unsafe extend",
    );

    // 22. Valid generic bounds, associated types, Copy on &T and scalars, and superinterface.
    assert_ok(
        "valid generics, bounds, associated types, and Copy derivation",
        M"(interface Base { fn base(self: &Self) i32; }
interface Derived: Base { fn extra(self: &Self) i32; }
struct Item { pub n: i32 }
extend Item as Base { pub fn base(self: &Self) i32 { return self.n; } }
extend Item as Derived { pub fn extra(self: &Self) i32 { return self.n + 1; } }

fn use_derived<T: Derived>(v: &T) i32 { return v.base() + v.extra(); }
fn dup<T: Copy>(x: T) (T, T) { return (x, x); }

struct RefCopy<'a> { pub r: &'a i32 }
extend<'a> RefCopy<'a> as Copy {}

fn main() i32 {
    let it = Item { n: 3 };
    let x = 5;
    let rc = RefCopy { r: &x };
    let (a, b) = dup(rc);
    return use_derived(&it) + *a.r + *b.r;
})",
    );

    assert(fails == 0, "copy and bounds soundness");
}

// Group 3: dyn-compatibility (object safety) soundness (8 cases).
@test
fn rust_soundness_dyn_compatibility() {
    let mut fails = 0;

    // 23. Method taking by-value self is not dyn-compatible.
    check_err(
        &mut fails,
        "by-value self method is not dyn-compatible",
        M"(interface Consume { fn eat(self: Self) i32; }
fn bad(d: &dyn Consume) i32 { return 0; }
fn main() i32 { return 0; })",
        "dyn",
    );

    // 24. Generic method in interface is not dyn-compatible.
    check_err(
        &mut fails,
        "generic method is not dyn-compatible",
        M"(interface GenM { fn id<T>(self: &Self, x: T) T; }
fn bad(d: &dyn GenM) i32 { return 0; }
fn main() i32 { return 0; })",
        "dyn",
    );

    // 25. Method returning Self is not dyn-compatible.
    check_err(
        &mut fails,
        "method returning Self is not dyn-compatible",
        M"(interface Mk { fn dup(self: &Self) Self; }
fn bad(d: &dyn Mk) i32 { return 0; }
fn main() i32 { return 0; })",
        "dyn",
    );

    // 26. Method taking Self as non-receiver argument is not dyn-compatible.
    check_err(
        &mut fails,
        "Self in parameter position is not dyn-compatible",
        M"(interface Cmp { fn same(self: &Self, other: &Self) bool; }
fn bad(d: &dyn Cmp) i32 { return 0; }
fn main() i32 { return 0; })",
        "dyn",
    );

    // 27. Interface method with no receiver (static method) is excluded from dyn vtable and uncallable.
    check_err(
        &mut fails,
        "static interface method cannot be called on &dyn I",
        M"(interface Factory { fn create() i32; }
fn bad(d: &dyn Factory) i32 { return d.create(); }
fn main() i32 { return 0; })",
        "no field or method 'create'",
    );

    // 28. Superinterface with duplicate method name is not dyn-compatible.
    check_err(
        &mut fails,
        "duplicate method across superinterfaces not dyn-compatible",
        M"(interface A { fn f(self: &Self) i32; }
interface B { fn f(self: &Self) i32; }
interface C: A + B {}
fn bad(d: &dyn C) i32 { return 0; }
fn main() i32 { return 0; })",
        "dyn",
    );

    // 29. Coercing non-conforming type to &dyn I rejected.
    check_err(
        &mut fails,
        "non-conforming type cannot coerce to &dyn I",
        M"(interface Speak { fn hi(self: &Self) i32; }
struct Silent { pub n: i32 }
fn main() i32 { let s = Silent { n: 1 }; let d: &dyn Speak = &s; return d.hi(); })",
        "Speak",
    );

    // 30. Valid dyn with superinterface upcast, tuple return, and generic interface args.
    assert_ok(
        "valid dyn object with superinterface upcast and tuple return",
        M"(interface Base { fn base(self: &Self) i32; }
interface Sub: Base { fn pair(self: &Self) (i32, i32); }
struct Impl { pub v: i32 }
extend Impl as Base { pub fn base(self: &Self) i32 { return self.v; } }
extend Impl as Sub { pub fn pair(self: &Self) (i32, i32) { return (self.v, self.v + 1); } }
fn take_base(b: &dyn Base) i32 { return b.base(); }
fn main() i32 {
    let x = Impl { v: 4 };
    let s: &dyn Sub = &x;
    let (a, b) = s.pair();
    return a + b + take_base(s);
})",
    );

    assert(fails == 0, "dyn compatibility soundness");
}

// Group 4: Const generics & const-safety (UnsafeCell/Sync, overflow, bounds) (15 cases).
@test
fn rust_soundness_const_generics_and_const_safety() {
    let mut fails = 0;

    // 34. Narrowing const generic parameter (usize -> u8) rejected.
    check_err(
        &mut fails,
        "narrowing const generic param usize to u8 rejected",
        M"(struct Small<const K: u8> { pub n: i32 }
fn bad<const N: usize>() Small<N> { return Small::<N> { n: 0 }; }
fn main() i32 { let _ = bad::<300>(); return 0; })",
        "mismatched",
    );

    // 35. Const generic mismatch between S<3> and S<4> rejected.
    check_err(
        &mut fails,
        "const generic S<3> vs S<4> type mismatch",
        M"(struct S<const N: usize> { pub a: [i32; N] }
fn take3(s: S<3>) i32 { return s.a[0]; }
fn main() i32 { let s = S::<4> { a: [1, 2, 3, 4] }; return take3(s); })",
        "mismatched types",
    );

    // 36. Top-level const holding non-Sync UnsafeCell rejected (Rust #57893 interior mutability in const/static).
    check_err(
        &mut fails,
        "const holding non-Sync UnsafeCell rejected",
        M"(const BAD: UnsafeCell<i32> = UnsafeCell::<i32>::new(1);
fn main() i32 { return 0; })",
        "Sync",
    );

    // 37. Top-level const holding struct wrapping UnsafeCell (non-Sync) rejected.
    check_err(
        &mut fails,
        "const holding non-Sync UnsafeCell wrapper rejected",
        M"(struct MyCell<T> { pub v: UnsafeCell<T> }
const BAD: MyCell<i32> = MyCell::<i32> { v: UnsafeCell::<i32>::new(1) };
fn main() i32 { return 0; })",
        "Sync",
    );

    // 38. Local constant cannot read a runtime variable.
    check_err(
        &mut fails,
        "local const cannot read runtime variable",
        "fn f(x: i32) i32 { const K: i32 = x + 1; return K; }\nfn main() i32 { return f(1); }\n",
        "constant",
    );

    // 40. Array length exceeding u32::MAX rejected.
    check_err(
        &mut fails,
        "array length exceeding u32::MAX rejected",
        "fn main() i32 { let _ = sizeof([u8; 4294967296]); return 0; }\n",
        "exceeds the maximum",
    );

    // 41. Type exceeding isize::MAX bytes rejected.
    check_err(
        &mut fails,
        "type exceeding isize::MAX rejected",
        "struct Huge { pub a: [u64; 1073741824] }\nstruct TooBig { pub x: [Huge; 1073741824] }\nfn main() i32 { let _ = sizeof(TooBig); return 0; }\n",
        "too large",
    );

    // 42. Generic extend with unused type parameter rejected.
    check_err(
        &mut fails,
        "extend with unused generic parameter rejected",
        "struct S { pub n: i32 }\nextend<T> S { fn f(self: &Self) i32 { return self.n; } }\nfn main() i32 { return 0; }\n",
        "parameter",
    );

    // 43. Nested param pattern in generic extend target rejected.
    check_err(
        &mut fails,
        "nested param pattern in extend target rejected",
        "struct W<T> { pub v: T }\nextend<T> W<Vector<T>> { fn f(self: &Self) i32 { return 1; } }\nfn main() i32 { return 0; }\n",
        "extend",
    );

    // 44. const fn calling extern C function rejected at declaration.
    check_err(
        &mut fails,
        "const fn calling extern C rejected",
        M"(extern "C" { fn abs(x: i32) i32; }
const fn bad(x: i32) i32 { return unsafe abs(x); }
fn main() i32 { return bad(-1); })",
        "const fn",
    );

    // 45. Valid const generics, symbolic array folding, and generic static_assert.
    assert_ok(
        "valid const generics and generic static_assert",
        M"(struct Fixed<const N: usize> { pub data: [i32; N] }
fn sum_fixed<const N: usize>(f: &Fixed<N>) i32 {
    static_assert(N > 0, "non-empty");
    let mut s = 0;
    for i in 0..N { s += f.data[i]; }
    return s;
}
fn mk_fixed<const K: usize>() Fixed<K> {
    return Fixed::<K> { data: [1; K] };
}
fn main() i32 {
    let f = mk_fixed::<3>();
    return sum_fixed(&f);
})",
    );

    assert(fails == 0, "const generics and const safety");
}

// Group 5: Post-borrowck monomorphization / instance-time checks (cases 21, 31, 32, 33, 39; rung 3).
@test
fn rust_soundness_instance_reject() {
    let mut b = cli::Batch::new("", "");

    // 21. Custom Eq with derived Hash is rejected at instantiation (Hash/Eq contract).
    b.add(
        "custom Eq requires custom Hash when deriving Hash",
        M"(@derive(Hash)
struct S { pub a: i32, pub b: i32 }
extend S as Eq {
    spec fn equiv(self: &S, o: &S) bool { return self.a == o.a; }
    pub fn eq(self: &Self, o: &Self) bool { return self.a == o.a; }
    lemma equiv_refl(a: &S) {}
    lemma equiv_sym(a: &S, b: &S) {}
    lemma equiv_trans(a: &S, b: &S, c: &S) {}
}
fn main() i32 { let mut h = DefaultHasher::new(); let s = S { a: 1, b: 2 }; s.hash_into(&mut h); let _ = h.finish(); return 0; }
)",
        "hash_equiv",
    );

    // 31. Const generic underflow N - 1 at N = 0 rejected at instantiation.
    b.add(
        "const generic underflow N - 1 at N = 0",
        M"(struct S<const N: usize> { pub a: [u8; N - 1] }
fn main() i32 { let _ = sizeof(S<0>); return 0; }
)",
        "is negative",
    );

    // 31b. Non-constant block syntax [u8; {N - 1}] emits a clean error (never ICE).
    b.add(
        "block array length rejected cleanly without ICE",
        M"(struct S<const N: usize> { pub a: [u8; {N - 1}] }
fn main() i32 { let _ = sizeof(S<0>); return 0; }
)",
        "constant expression",
    );

    // 32. Const generic non-linear division 10 / N rejected.
    b.add(
        "const generic non-linear division rejected",
        M"(struct S<const N: usize> { pub a: [u8; 10 / N] }
fn main() i32 { let _ = sizeof(S<0>); return 0; }
)",
        "linear expression",
    );

    // 33. Const generic symbolic array index out of bounds at instantiation.
    b.add(
        "symbolic array index a[2] out of bounds for N = 2",
        M"(fn third<const N: usize>(a: [i32; N]) i32 { return a[2]; }
fn main() i32 { let a: [i32; 2] = [1, 2]; return third(a); }
)",
        "out of bounds",
    );

    // 39. Generic static_assert fails for violating instance.
    b.add(
        "generic static_assert fails on violating instance",
        M"(fn only_large<T>(x: T) i32 {
    static_assert(sizeof(T) >= 4, "type too small");
    let _ = &x;
    return sizeof(T) as i32;
}
fn main() i32 { return only_large(1u8); }
)",
        "type too small",
    );

    h::expect_build_errs(b);
}
