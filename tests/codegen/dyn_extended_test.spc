// End-to-end tests for extended dyn-compatibility: generic methods on `dyn I`, by-value `self: Self`
// on `Box<dyn I>`, erasable `Self` return types (`Self`, `&Self`, `&mut Self`, `Box<Self[, A]>`,
// `Option`, `Result`, tuples, multi-returns), borrowck lifetime/move soundness, C-emit parity,
// and `.tu_cache` invalidation on new closed-world generic vtable slots.
import tests::harness as h;
import tests::cli_harness as cli;

@test
fn dyn_extended_typecheck_and_borrowck() {
    // 1. Remaining soundness rejections.
    h::expect_err_msg(
        "Self in second param rejected",
        M"(interface Eq2 { fn eq2(self: &Self, other: &Self) bool; }
fn f(d: &dyn Eq2) bool { return false; }
fn main() i32 { return 0; })",
        "not dyn-compatible",
    );
    h::expect_err_msg(
        "Self in where bound of generic method rejected",
        M"(interface Peer<T> { fn p(self: &Self, x: &T) i32; }
interface BadG { fn m<U>(self: &Self, u: U) i32 where U: Peer<Self>; }
fn f(d: &dyn BadG) i32 { return 0; }
fn main() i32 { return 0; })",
        "not dyn-compatible",
    );
    h::expect_err_msg(
        "Vector<Self> return rejected",
        M"(interface BadRet { fn all(self: &Self) Vector<Self>; }
fn f(d: &dyn BadRet) i32 { return 0; }
fn main() i32 { return 0; })",
        "not dyn-compatible",
    );
    h::expect_err_msg(
        "&&Self return rejected",
        M"(interface BadRef2 { fn rr(self: &Self) &&Self; }
fn f(d: &dyn BadRef2) i32 { return 0; }
fn main() i32 { return 0; })",
        "not dyn-compatible",
    );
    h::expect_err_msg(
        "Box<Self, NonDefaultAlloc> return rejected",
        M"(@derive(Copy)
struct NoDef { pub tag: i32 }
extend NoDef as Allocator {
    spec fn owns(p: *mut void, n: usize, align: usize) bool { return Global::owns(p, n, align); }
    pub unsafe fn alloc(self: &mut Self, size: usize, align: usize) *mut void { return unsafe Global {}.alloc(size, align); }
    pub unsafe fn realloc(self: &mut Self, ptr: *mut void, old_size: usize, new_size: usize, align: usize) *mut void { return unsafe Global {}.realloc(ptr, old_size, new_size, align); }
    pub unsafe fn dealloc(self: &mut Self, ptr: *mut void, size: usize, align: usize) { unsafe Global {}.dealloc(ptr, size, align); }
}
interface BadBoxA { fn mk(self: &Self) Box<Self, NoDef>; }
fn f(d: &dyn BadBoxA) i32 { return 0; }
fn main() i32 { return 0; })",
        "not dyn-compatible",
    );

    // 2. By-value `self: Self` call receiver restrictions and move soundness.
    h::expect_err_msg(
        "by-value self rejected on &mut dyn",
        M"(interface Sink { fn eat(self: Self) i32; }
fn f(d: &mut dyn Sink) i32 { return d.eat(); }
fn main() i32 { return 0; })",
        "cannot call a by-value 'self' method",
    );
    h::expect_err_msg(
        "by-value self rejected on &Box<dyn>",
        M"(interface Sink { fn eat(self: Self) i32; }
fn f(d: &Box<dyn Sink>) i32 { return d.eat(); }
fn main() i32 { return 0; })",
        "cannot call a by-value 'self' method",
    );
    h::expect_err_msg(
        "by-value self moves Box<dyn> (use-after-move rejected)",
        M"(interface Sink { fn eat(self: Self) i32; }
struct A { pub x: i32 }
extend A as Sink { pub fn eat(self: Self) i32 { return self.x; } }
fn main() i32 {
    let b: Box<dyn Sink> = Box::new(A { x: 7 });
    let r = b.eat();
    let r2 = b.eat();
    return r + r2;
})",
        "use of moved value",
    );

    // 3. Borrowck lifetime soundness for `-> Self` / `-> &Self` / `-> Box<Self>`.
    h::expect_err_msg(
        "&'a dyn Cloner returning Self cannot escape as 'static Box<dyn Cloner>",
        M"(interface Cloner { fn dup(self: &Self) Self; }
fn leak<'a>(d: &'a dyn Cloner) Box<dyn Cloner> { return d.dup(); }
fn main() i32 { return 0; })",
        "lifetime",
    );
    h::expect_err_msg(
        "&'a dyn Node returning &Self cannot outlive local",
        M"(interface Node { fn me(self: &Self) &Self; }
struct N { pub v: i32 }
extend N as Node { pub fn me(self: &Self) &Self { return self; } }
fn dangle() &dyn Node {
    let n = N { v: 1 };
    let d: &dyn Node = &n;
    return d.me();
}
fn main() i32 { return 0; })",
        "borrowing from a local",
    );
    h::expect_ok(
        "Box<dyn Cloner> and &Box<dyn Cloner> returning Self produce 'static Box<dyn Cloner>",
        M"(interface Cloner { fn dup(self: &Self) Self; }
fn clone_ref(b: &Box<dyn Cloner>) Box<dyn Cloner> { return b.dup(); }
fn clone_own(b: Box<dyn Cloner>) Box<dyn Cloner> { return b.dup(); }
fn main() i32 { return 0; })",
    );
}

fn dyn_generic_methods_cases(b: &mut h::ExitBatch) {
    b.add(
        "generic methods across implementors, types, ZST, aggregates, const generics, defaults, and superinterfaces",
        M"(struct Unit {}
struct Pair { pub a: i32, pub b: i32 }

interface Base {
    fn mix<U>(self: &Self, x: U, k: i32) i32;
    fn tag_n<const N: usize>(self: &Self) usize { return N; }
}

interface Sub: Base {
    fn extra<U>(self: &Self, x: U) U { return x; }
}

struct Alpha { pub v: i32 }
struct Beta { pub w: i32 }

extend Alpha as Base {
    pub fn mix<U>(self: &Self, _x: U, k: i32) i32 { return self.v + k; }
}
extend Alpha as Sub {}

extend Beta as Base {
    pub fn mix<U>(self: &Self, _x: U, k: i32) i32 { return self.w * k; }
    pub fn tag_n<const N: usize>(self: &Self) usize { return N + self.w as usize; }
}
extend Beta as Sub {}

interface GenI<T> {
    fn combine<U>(self: &Self, a: T, b: U) (T, U);
}
struct Hold { pub bias: i32 }
extend Hold as GenI<i32> {
    pub fn combine<U>(self: &Self, a: i32, b: U) (i32, U) { return (a + self.bias, b); }
}

fn call_generic<T>(d: &dyn Sub, x: T) T {
    return d.extra::<T>(x);
}

pub fn main() i32 {
    let a = Alpha { v: 10 };
    let bt = Beta { w: 3 };
    let sa: &dyn Sub = &a;
    let sb: &dyn Sub = &bt;
    let ba: &dyn Base = sa;
    let bb: &dyn Base = sb;

    // Different U types: i32, Unit (ZST), Pair (aggregate), String (owned)
    let m1 = ba.mix::<i32>(1, 5);                     // 15
    let m2 = bb.mix::<Unit>(Unit {}, 4);              // 12
    let m3 = sa.mix::<Pair>(Pair { a: 1, b: 2 }, 7);  // 17
    let m4 = sb.mix::<String>(String::from_str("hi"), 6); // 18

    // Const generic + default vs override
    let n1 = sa.tag_n::<5>(); // 5
    let n2 = bb.tag_n::<5>(); // 8

    // Generic caller + default generic method returning U
    let p = call_generic::<Pair>(sa, Pair { a: 4, b: 9 }); // 13
    let u = sb.extra::<Unit>(Unit {});
    let _ = u;

    // Generic interface + generic method
    let h = Hold { bias: 2 };
    let dg: &dyn GenI<i32> = &h;
    let (x1, x2) = dg.combine::<i64>(20, 100i64); // 22, 100

    let total = m1 + m2 + m3 + m4 + n1 as i32 + n2 as i32 + p.a + p.b + x1 + x2 as i32;
    // 15 + 12 + 17 + 18 + 5 + 8 + 13 + 22 + 100 = 210
    return if total == 210 { 0 } else { 1 };
})",
        0,
    );
}

fn dyn_by_val_self_cases(b: &mut h::ExitBatch) {
    b.add(
        "by-value self on Box<dyn> for scalar, owned struct, ZST, custom Default allocator, and Vector",
        M"(static mut DROPS: i32 = 0;
static mut CUSTOM_DEALLOCS: i32 = 0;

@derive(Copy)
struct TrackAlloc {}
extend TrackAlloc as Default {
    pub fn default() Self { return TrackAlloc {}; }
}
extend TrackAlloc as Allocator {
    spec fn owns(p: *mut void, n: usize, align: usize) bool { return Global::owns(p, n, align); }
    pub unsafe fn alloc(self: &mut Self, size: usize, align: usize) *mut void {
        return Global {}.alloc(size, align);
    }
    pub unsafe fn realloc(self: &mut Self, ptr: *mut void, old_size: usize, new_size: usize, align: usize) *mut void {
        return Global {}.realloc(ptr, old_size, new_size, align);
    }
    pub unsafe fn dealloc(self: &mut Self, ptr: *mut void, size: usize, align: usize) {
        CUSTOM_DEALLOCS += 1;
        Global {}.dealloc(ptr, size, align);
    }
}

interface Sink {
    fn consume(self: Self, bonus: i32) i32;
    fn peek(self: &Self) i32;
}

struct Owned { pub label: String, pub val: i32 }
extend Owned as Free {
    pub fn free(self: &mut Self) {
        unsafe { DROPS += 1; }
    }
}
extend Owned as Sink {
    pub fn consume(self: Self, bonus: i32) i32 {
        return self.val + self.label.len() as i32 + bonus;
    }
    pub fn peek(self: &Self) i32 { return self.val; }
}

struct ZstSink {}
extend ZstSink as Sink {
    pub fn consume(self: Self, bonus: i32) i32 { return bonus * 2; }
    pub fn peek(self: &Self) i32 { return 99; }
}

extend i32 as Sink {
    pub fn consume(self: Self, bonus: i32) i32 { return self + bonus; }
    pub fn peek(self: &Self) i32 { return *self; }
}

pub fn main() i32 {
    let mut items = Vector::<Box<dyn Sink>>::new();
    items.push(Box::new(Owned { label: String::from_str("abc"), val: 10 }));
    items.push(Box::new(ZstSink {}));
    items.push(Box::new(7i32));
    let mut sum = 0;
    let p0 = items[0].peek(); // 10
    while items.len() > 0 {
        let item = items.pop().unwrap();
        sum += item.consume(5);
    }
    // (7 + 5) + (5 * 2) + (10 + 3 + 5) = 12 + 10 + 18 = 40
    let custom: Box<dyn Sink> = Box::new_in(TrackAlloc::default(), Owned { label: String::from_str("xy"), val: 20 });
    let csum = custom.consume(1); // 20 + 2 + 1 = 23
    let drops = unsafe { DROPS };
    let cdeallocs = unsafe { CUSTOM_DEALLOCS };
    // Owned dropped twice (once per consume), custom dealloc called once.
    return if p0 == 10 && sum == 40 && csum == 23 && drops == 2 && cdeallocs == 1 { 0 } else { 1 };
})",
        0,
    );
    b.add(
        "Box<Self, CustomAlloc> return erased to Box<dyn> invokes custom dealloc on drop",
        M"(static mut CUST_RET_DEALLOCS: i32 = 0;

@derive(Copy)
struct RetAlloc {}
extend RetAlloc as Default {
    pub fn default() Self { return RetAlloc {}; }
}
extend RetAlloc as Allocator {
    spec fn owns(p: *mut void, n: usize, align: usize) bool { return Global::owns(p, n, align); }
    pub unsafe fn alloc(self: &mut Self, size: usize, align: usize) *mut void { return Global {}.alloc(size, align); }
    pub unsafe fn realloc(self: &mut Self, ptr: *mut void, old_size: usize, new_size: usize, align: usize) *mut void { return Global {}.realloc(ptr, old_size, new_size, align); }
    pub unsafe fn dealloc(self: &mut Self, ptr: *mut void, size: usize, align: usize) {
        CUST_RET_DEALLOCS += 1;
        Global {}.dealloc(ptr, size, align);
    }
}

interface Maker {
    fn make_custom(self: &Self) Box<Self, RetAlloc>;
    fn get(self: &Self) i32;
}
struct Item { pub v: i32 }
extend Item as Maker {
    pub fn make_custom(self: &Self) Box<Self, RetAlloc> { return Box::new_in(RetAlloc::default(), Item { v: self.v + 5 }); }
    pub fn get(self: &Self) i32 { return self.v; }
}

pub fn main() i32 {
    let base = Item { v: 12 };
    let d: &dyn Maker = &base;
    let mut got = 0;
    {
        let boxed: Box<dyn Maker> = d.make_custom();
        got = boxed.get();
    }
    let cd = unsafe { CUST_RET_DEALLOCS };
    return if got == 17 && cd == 1 { 0 } else { 1 };
})",
        0,
    );
}

fn dyn_self_return_cases(b: &mut h::ExitBatch) {
    b.add(
        "Self, &Self, &mut Self, Box<Self>, Option, Result, tuple, multi-return, ZST, and superinterface returns",
        M"(interface Node {
    fn val(self: &Self) i32;
    fn inc(self: &mut Self, d: i32);
    fn dup(self: &Self) Self;
    fn as_ref(self: &Self) &Self;
    fn as_mut(self: &mut Self) &mut Self;
    fn boxed(self: &Self) Box<Self>;
    fn maybe_ref(self: &Self, ok: bool) Option<&Self>;
    fn maybe_val(self: &Self, ok: bool) Option<Self>;
    fn maybe_box(self: &Self, ok: bool) Option<Box<Self>>;
    fn res_box(self: &Self, ok: bool) Result<Box<Self>, i32>;
    fn pair_ref(self: &Self) (&Self, i32);
    fn multi_box(self: &Self) (Box<Self>, i32);
    fn opt_tuple(self: &Self, ok: bool) Option<(Self, i32)>;
}

interface SubNode: Node {
    fn sub_tag(self: &Self) i32;
}

struct Rec { pub n: i32, pub name: String }
extend Rec as Node {
    pub fn val(self: &Self) i32 { return self.n + self.name.len() as i32; }
    pub fn inc(self: &mut Self, d: i32) { self.n += d; }
    pub fn dup(self: &Self) Self { return Rec { n: self.n + 1, name: self.name.clone() }; }
    pub fn as_ref(self: &Self) &Self { return self; }
    pub fn as_mut(self: &mut Self) &mut Self { return self; }
    pub fn boxed(self: &Self) Box<Self> { return Box::new(self.dup()); }
    pub fn maybe_ref(self: &Self, ok: bool) Option<&Self> {
        return if ok { Some(self) } else { None };
    }
    pub fn maybe_val(self: &Self, ok: bool) Option<Self> {
        return if ok { Some(self.dup()) } else { None };
    }
    pub fn maybe_box(self: &Self, ok: bool) Option<Box<Self>> {
        return if ok { Some(self.boxed()) } else { None };
    }
    pub fn res_box(self: &Self, ok: bool) Result<Box<Self>, i32> {
        return if ok { Ok(self.boxed()) } else { Err(77) };
    }
    pub fn pair_ref(self: &Self) (&Self, i32) { return (self, self.n * 2); }
    pub fn multi_box(self: &Self) (Box<Self>, i32) { return (self.boxed(), self.n * 3); }
    pub fn opt_tuple(self: &Self, ok: bool) Option<(Self, i32)> {
        return if ok { Some((self.dup(), self.n + 7)) } else { None };
    }
}
extend Rec as SubNode {
    pub fn sub_tag(self: &Self) i32 { return 100 + self.n; }
}

struct ZNode {}
extend ZNode as Node {
    pub fn val(self: &Self) i32 { return 5; }
    pub fn inc(self: &mut Self, _d: i32) {}
    pub fn dup(self: &Self) Self { return ZNode {}; }
    pub fn as_ref(self: &Self) &Self { return self; }
    pub fn as_mut(self: &mut Self) &mut Self { return self; }
    pub fn boxed(self: &Self) Box<Self> { return Box::new(ZNode {}); }
    pub fn maybe_ref(self: &Self, ok: bool) Option<&Self> {
        return if ok { Some(self) } else { None };
    }
    pub fn maybe_val(self: &Self, ok: bool) Option<Self> {
        return if ok { Some(ZNode {}) } else { None };
    }
    pub fn maybe_box(self: &Self, ok: bool) Option<Box<Self>> {
        return if ok { Some(Box::new(ZNode {})) } else { None };
    }
    pub fn res_box(self: &Self, ok: bool) Result<Box<Self>, i32> {
        return if ok { Ok(Box::new(ZNode {})) } else { Err(88) };
    }
    pub fn pair_ref(self: &Self) (&Self, i32) { return (self, 11); }
    pub fn multi_box(self: &Self) (Box<Self>, i32) { return (Box::new(ZNode {}), 12); }
    pub fn opt_tuple(self: &Self, ok: bool) Option<(Self, i32)> {
        return if ok { Some((ZNode {}, 13)) } else { None };
    }
}

fn check_node(mut b: Box<dyn Node>, expect_base: i32, expect_err: i32) i32 {
    let d1: Box<dyn Node> = b.dup();
    let r1_v = b.as_ref().val();
    let rm: &mut dyn Node = b.as_mut();
    rm.inc(2);
    let b1: Box<dyn Node> = b.boxed();
    let mr_some = b.maybe_ref(true).unwrap().val();
    let mr_none = b.maybe_ref(false).is_none();
    let mv_some = b.maybe_val(true).unwrap().val();
    let mv_none = b.maybe_val(false).is_none();
    let mb_some = b.maybe_box(true).unwrap().val();
    let mb_none = b.maybe_box(false).is_none();
    let rb_ok = b.res_box(true).unwrap().val();
    let rb_err = switch b.res_box(false) {
        Ok(_) => -1,
        Err(e) => e,
    };
    let (pr0, pr1) = b.pair_ref();
    let pr_v = pr0.val() + pr1;
    let (mbx, mk) = b.multi_box();
    let ot_some = switch b.opt_tuple(true) {
        Some((n, k)) => n.val() + k,
        None => -1,
    };
    let ot_none = b.opt_tuple(false).is_none();
    if !mr_none || !mv_none || !mb_none || !ot_none || rb_err != expect_err || ot_some <= 0 {
        return 1;
    }
    let _ = d1.val() + r1_v + b1.val() + mr_some + mv_some + mb_some + rb_ok + pr_v + mbx.val() + mk + ot_some;
    if b.val() < expect_base {
        return 2;
    }
    return 0;
}

pub fn main() i32 {
    let r0 = check_node(Box::new(Rec { n: 10, name: String::from_str("ab") }), 14, 77);
    let r1 = check_node(Box::new(ZNode {}), 5, 88);

    // Superinterface returns: calling Base::dup and Base::as_ref on `&dyn SubNode` returns `Box<dyn SubNode>` / `&dyn SubNode`!
    let rec = Rec { n: 20, name: String::from_str("x") };
    let ds: &dyn SubNode = &rec;
    let ds_dup: Box<dyn SubNode> = ds.dup();
    let ds_ref: &dyn SubNode = ds.as_ref();
    let db: &dyn Node = ds;
    let db_dup: Box<dyn Node> = db.dup();
    let ok_sub = ds_dup.sub_tag() == 121 && ds_ref.sub_tag() == 120 && db_dup.val() == 22;
    return if r0 == 0 && r1 == 0 && ok_sub { 0 } else { 1 };
})",
        0,
    );
}

fn dyn_combined_cases(b: &mut h::ExitBatch) {
    b.add(
        "combined: generic method taking self: Self and returning Option<Self> and (Box<Self>, U)",
        M"(interface Pipe {
    fn step<U>(self: Self, tag: U, keep: bool) (Option<Self>, U);
    fn val(self: &Self) i32;
}
struct Counter { pub n: i32, pub label: String }
extend Counter as Pipe {
    pub fn step<U>(self: Self, tag: U, keep: bool) (Option<Self>, U) {
        if keep {
            let mut me = self;
            me.n += 10;
            return (Some(me), tag);
        }
        return (None, tag);
    }
    pub fn val(self: &Self) i32 { return self.n + self.label.len() as i32; }
}
pub fn main() i32 {
    let p: Box<dyn Pipe> = Box::new(Counter { n: 5, label: String::from_str("ok") });
    let (next, k1) = p.step::<i32>(42, true);
    let p2: Box<dyn Pipe> = next.unwrap();
    let v2 = p2.val(); // 15 + 2 = 17
    let (done, k2) = p2.step::<i64>(9i64, false);
    return if k1 == 42 && v2 == 17 && done.is_none() && k2 == 9i64 { 0 } else { 1 };
})",
        0,
    );
}

@test
fn dyn_extended_exit_cases() {
    let mut b = h::ExitBatch::new();
    dyn_generic_methods_cases(&mut b);
    dyn_by_val_self_cases(&mut b);
    dyn_self_return_cases(&mut b);
    dyn_combined_cases(&mut b);
    b.run();
}

@test
fn dyn_extended_c_emit_parity_and_tuc_invalidation() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"bin\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/lib.spc",
        M"(pub interface Widget {
    fn tag<U>(self: &Self, u: U) (i32, U);
    fn clone_box(self: &Self) Self;
    fn maybe_ref(self: &Self, ok: bool) Option<&Self>;
    fn opt_tuple(self: &Self, ok: bool) Option<(Self, i32)>;
    fn res_box(self: &Self, ok: bool) Result<Box<Self>, i32>;
    fn into_score(self: Self, bonus: i32) i32;
}

pub struct Boxed { pub v: i32, pub s: String }
extend Boxed as Widget {
    pub fn tag<U>(self: &Self, u: U) (i32, U) { return (self.v + self.s.len() as i32, u); }
    pub fn clone_box(self: &Self) Self { return Boxed { v: self.v + 1, s: self.s.clone() }; }
    pub fn maybe_ref(self: &Self, ok: bool) Option<&Self> { return if ok { Some(self) } else { None }; }
    pub fn opt_tuple(self: &Self, ok: bool) Option<(Self, i32)> {
        return if ok { Some((self.clone_box(), 4)) } else { None };
    }
    pub fn res_box(self: &Self, ok: bool) Result<Box<Self>, i32> {
        return if ok { Ok(Box::new(self.clone_box())) } else { Err(55) };
    }
    pub fn into_score(self: Self, bonus: i32) i32 { return self.v + self.s.len() as i32 + bonus; }
}

pub struct ZstW {}
extend ZstW as Widget {
    pub fn tag<U>(self: &Self, u: U) (i32, U) { return (7, u); }
    pub fn clone_box(self: &Self) Self { return ZstW {}; }
    pub fn maybe_ref(self: &Self, ok: bool) Option<&Self> { return if ok { Some(self) } else { None }; }
    pub fn opt_tuple(self: &Self, ok: bool) Option<(Self, i32)> {
        return if ok { Some((ZstW {}, 6)) } else { None };
    }
    pub fn res_box(self: &Self, ok: bool) Result<Box<Self>, i32> {
        return if ok { Ok(Box::new(ZstW {})) } else { Err(66) };
    }
    pub fn into_score(self: Self, bonus: i32) i32 { return 7 + bonus; }
}

pub fn make_widgets() (Box<dyn Widget>, Box<dyn Widget>) {
    return (
        Box::new(Boxed { v: 10, s: String::from_str("hi") }),
        Box::new(ZstW {}),
    );
}
)",
    );
    p.mkfile(
        "src/main.spc",
        M"(import lib;

pub fn main() i32 {
    let (w1, w2) = lib::make_widgets();
    let (t1, x1) = w1.tag::<i32>(3);
    let c1: Box<dyn lib::Widget> = w1.clone_box();
    let r1 = w1.maybe_ref(true).unwrap();
    let (t1r, _) = r1.tag::<i32>(0);
    let s1 = w1.into_score(5);
    let s1c = c1.into_score(0);

    let c2: Box<dyn lib::Widget> = w2.clone_box();
    let (t2, _) = c2.tag::<i32>(0);
    let s2 = w2.into_score(2);
    // t1=12, x1=3, t1r=12, s1=17, s1c=13, t2=7, s2=9 => sum = 73
    return if t1 + x1 + t1r + s1 + s1c + t2 + s2 == 73 { 0 } else { 1 };
}
)",
    );

    // 1. Native build (populates `.tu_cache`) + run.
    let bn1 = cli::superc_in(p.dir(), "build -o bin");
    assert(bn1.ok(), bn1.text());
    assert_eq(p.run_bin(), 0);

    // 2. Edit ONLY `src/main.spc` to add a new closed-world generic slot (`tag::<i64>`).
    // `src/lib.spc` is untouched and must invalidate its `.tu_cache` entry via `dyn_gdigest`.
    p.mkfile(
        "src/main.spc",
        M"(import lib;

pub fn main() i32 {
    let (w1, w2) = lib::make_widgets();
    let (t1, x1) = w1.tag::<i32>(3);
    let (t2, x2) = w2.tag::<i64>(10i64);
    let c1: Box<dyn lib::Widget> = w1.clone_box();
    let ot1 = switch w1.opt_tuple(true) {
        Some((w, k)) => w.into_score(k),
        None => -1,
    };
    let ot2 = switch w2.opt_tuple(true) {
        Some((w, k)) => w.into_score(k),
        None => -1,
    };
    let rb1 = w1.res_box(true).unwrap().into_score(0);
    let rb2_err = switch w2.res_box(false) {
        Ok(_) => -1,
        Err(e) => e,
    };
    let s1 = w1.into_score(5);
    let s1c = c1.into_score(0);
    let s2 = w2.into_score(2);
    // 12 + 3 + 7 + 10 + 17 + 13 + 9 = 71; ot1 = 17, ot2 = 13, rb1 = 13, rb2_err = 66
    return if t1 + x1 + t2 + x2 as i32 + s1 + s1c + s2 == 71 && ot1 == 17 && ot2 == 13 && rb1 == 13 && rb2_err == 66 { 0 } else { 1 };
}
)",
    );
    let bn2 = cli::superc_in(p.dir(), "build -o bin");
    assert(bn2.ok(), bn2.text());
    assert_eq(p.run_bin(), 0);

    // 3. C emitter parity (`--emit-c` + host C compiler) on the same multi-feature project.
    if !cli::on_wasm() && cli::has_cc() {
        let ce = cli::superc_in(p.dir(), "build --emit-c");
        assert(ce.ok(), ce.text());
        let bc = p.cc_build("");
        assert(bc.ok(), bc.text());
        assert_eq(p.run_bin(), 0);
    }
}
