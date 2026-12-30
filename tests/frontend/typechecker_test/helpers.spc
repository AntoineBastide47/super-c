// Shared fixtures and `expect_one_err` helper for `tests::frontend::typechecker_test`.
import tests::harness as h;

// Every segment of a type path in a type position names a type: a path whose segments go past its
// type (a builtin, a struct, an enum, a generic parameter) is an error in a let, a parameter, a
// return, a field, a cast, a sizeof and a type argument, and no reading of it as its leading segments
// remains. A struct literal's target may name an enum's variant after the enum, and nothing else.
pub(module) fn expect_one_err(label: str, src: str, needle: str) {
    let c = h::compile(src, h::STAGE_TYPECHECK);
    if c.errors != 1 || !c.msg_has(needle) {
        eprintln("{}: {} error(s), first: {}", label, c.errors, str::from_cbuf(c.first));
    }
    assert(c.errors == 1 && c.msg_has(needle), label);
}

// Arm values that borrow arm temporaries: literal views of block arms (the argument of a call, a
// `let`'s value, `switch` arms).
pub(module) const ARM_VIEWS: str = M"(fn total(xs: []usize) usize {
    let mut n: usize = 0;
    for x in xs {
        n += x;
    }
    return n;
}

fn main(args: Vector<str>) i32 {
    let k = args.len();
    let a = total(if k > 5 {
        [k, k + 1]
    } else {
        [k + 2, k + 3]
    });
    let s: []usize = if k > 5 {
        [k]
    } else {
        [k + 4, k + 5, k + 6]
    };
    let t: []usize = switch k {
        0 => {
            [k]
        },
        _ => {
            [k * 10, k * 20]
        },
    };
    return (a != 2 * k + 5 || total(s) != 3 * k + 15 || total(t) != 30 * k) as i32;
}
)";

// Bare `switch` arm literals, `&` of struct literals, owning arrays an arm returns before, and a block
// arm converted to `dyn`.
pub(module) const ARM_OWNED: str = M"(interface Shape {
    fn area(self: &Self) usize;
}

struct Sq {
    pub s: usize,
}

extend Sq as Shape {
    fn area(self: &Sq) usize {
        return self.s * self.s;
    }
}

struct Named {
    pub s: String,
}

fn total(xs: []usize) usize {
    let mut n: usize = 0;
    for x in xs {
        n += x;
    }
    return n;
}

fn lens(xs: []String) usize {
    let mut n: usize = 0;
    for i in 0..xs.len() {
        n += xs[i].len();
    }
    return n;
}

fn name_len(r: &Named) usize {
    return r.s.len();
}

fn early(k: usize) usize {
    let s: []String = if k == 1 {
        [String::from("abc"), String::from("de")]
    } else {
        if k == 2 {
            return 100;
        }
        [String::from("x")]
    };
    let r = name_len(if k == 1 {
        &Named { s: String::from("four") }
    } else {
        &Named { s: String::from("fivee") }
    });
    return lens(s) + r;
}

fn main(args: Vector<str>) i32 {
    let k = args.len();
    let q = Sq { s: k + 2 };
    let w = Sq { s: k };
    let d: &dyn Shape = if k > 5 {
        &w
    } else {
        &q
    };
    let t = total(switch k {
        0 => [k],
        1 => [k, k + 1],
        _ => [k * 3, k, k],
    });
    return (d.area() != 9 || t != 3 || early(k) != 9 || early(0) != 6 || early(2) != 100) as i32;
}
)";

pub(module) const OWNING_POOL_DECL: str = "pub struct Pool { pub used: i64 }\nextend Pool as Allocator {\n    spec fn owns(p: *mut void, n: usize, align: usize) bool { return Global::owns(p, n, align); }\n    pub unsafe const fn alloc(self: &mut Pool, size: usize, align: usize) *mut void { return unsafe Global {}.alloc(size, align); }\n    pub unsafe const fn realloc(self: &mut Pool, p: *mut void, o: usize, n: usize, a: usize) *mut void { return unsafe Global {}.realloc(p, o, n, a); }\n    pub unsafe const fn dealloc(self: &mut Pool, p: *mut void, s: usize, a: usize) void { unsafe Global {}.dealloc(p, s, a); }\n}\nextend Pool as Default { pub const fn default() Pool { return Pool { used: 0 }; } }\n";

// No auto-dereference through a raw pointer (the Rust rule): a field or a method reached through
// `*T` needs the explicit `(*p)` inside `unsafe`; a method whose `self` IS the raw pointer applies
// directly. The explicit form keeps the receiver a PLACE: a `&mut self` method mutates the pointee
// itself, and nothing is copied out and dropped.
pub(module) const RAW_PTR_DECL: str = "struct P { pub v: i32 }\nextend P {\n    fn get(self: &P) i32 { return self.v; }\n    fn bump(self: &mut P) { self.v = self.v + 1; }\n    fn raw_get(self: *const P) i32 { return unsafe (*self).v; }\n}\n";

pub(module) const INTERFACE_CALL_STORES_DECLS: str = "interface Put<'a> { fn put(self: &mut Self, x: &'a i32); fn get(self: &Self) i32; }\nstruct H<'a> { pub r: &'a i32 }\nextend<'a> H<'a> as Put<'a> {\n    pub fn put(self: &mut Self, x: &'a i32) { self.r = x; }\n    pub fn get(self: &Self) i32 { return *self.r; }\n}\nconst K: i32 = 0;\n";
