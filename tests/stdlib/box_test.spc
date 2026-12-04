// A `Box` is never null, as in Rust: `zeroed` cannot build a value that holds one (a build error for a
// concrete type, a panic for a generic one), a struct literal cannot leave one out, and an explicit
// `free` through a reference is an error (the owner would free the box again). A destructor frees its
// own parts, and the values the std seeds build (`Array`, derived `Clone` and `Default`) hold real boxes.
import tests::harness as h;

static mut BOX_OWNER_DROPS: i32 = 0;

struct BoxOwner {
    pub b: Box<i32>,
}

extend BoxOwner as Free {
    pub fn free(self: &mut BoxOwner) {
        self.b.free();
        unsafe {
            BOX_OWNER_DROPS += 1;
        }
    }
}

@derive(Clone, Default)
struct BoxPair {
    pub b: Box<i32>,
    pub n: i32,
}

fn seed_zeroed<T>() T {
    return unsafe Reflect::zeroed::<T>();
}

@test
fn zeroed_cannot_build_a_box() {
    h::expect_err_msg(
        "a concrete zeroed Box",
        "fn main() i32 { let z = unsafe Reflect::zeroed::<Box<i32>>(); return 0; }\n",
        "'Reflect::zeroed' cannot build a value that holds a Box",
    );
    h::expect_err_msg(
        "a struct that holds a Box",
        "struct S { pub n: i32, pub b: Option<Box<i32>> }\nfn main() i32 { let z = unsafe Reflect::zeroed::<S>(); return z.n; }\n",
        "'Reflect::zeroed' cannot build a value that holds a Box",
    );
    h::expect_err_msg(
        "an omitted Box field",
        "struct S { pub n: i32, pub b: Box<i32> }\nfn main() i32 { let s = S { n: 1 }; return s.n; }\n",
        "missing field 'b'",
    );
}

@test(should_panic)
fn generic_zeroed_cannot_build_a_box() {
    let _ = seed_zeroed::<Box<i32>>();
}

@test
fn free_through_a_reference_is_an_error() {
    h::expect_err_msg(
        "a parameter",
        "fn f(b: &mut Box<i32>) { b.free(); }\nfn main() i32 { let mut b = Box::<i32>::new(1); f(&mut b); return 0; }\n",
        "cannot free a value that holds a Box through a reference",
    );
    h::expect_err_msg(
        "a field through self",
        "struct S { pub b: Box<i32> }\nextend S { fn drop_b(self: &mut S) { self.b.free(); } }\nfn main() i32 { let mut s = S { b: Box::<i32>::new(1) }; s.drop_b(); return 0; }\n",
        "cannot free a value that holds a Box through a reference",
    );
}

@test
fn boxes_free_once() {
    // A destructor frees its own box, an assignment frees the replaced one, and the std seeds
    // (`Array::filled`, derived `Clone` and `Default`) hold real boxes.
    unsafe {
        BOX_OWNER_DROPS = 0;
    }
    {
        let s = BoxOwner { b: Box::<i32>::new(3) };
        assert_eq(*s.b.get(), 3);
        let mut o = Option::<Box<i32>>::Some(Box::<i32>::new(4));
        assert(o.is_some());
        if let Some(b) = &o {
            assert_eq(*b.get(), 4);
        }
        o = None;
        assert(o.is_none());
        let five = Box::<i32>::new(5);
        let a = Array::<Box<i32>, 3>::filled(&five);
        assert_eq(*a.at(0).get(), 5);
        assert_eq(*a.at(1).get(), 5);
        assert_eq(*a.at(2).get(), 5);
        let d = BoxPair { b: Box::<i32>::new(6), n: 1 };
        let c = d.clone();
        assert_eq(*c.b.get(), 6);
        assert_eq(c.n, 1);
        let z = BoxPair::default();
        assert_eq(*z.b.get(), 0);
        assert_eq(z.n, 0);
    }
    assert_eq(unsafe BOX_OWNER_DROPS, 1);
}
