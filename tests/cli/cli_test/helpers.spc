// Shared CLI test helpers for tests/cli/cli_test/.
import tests::harness as h;

// Per-extend bound filtering: a bounded extension block instantiated over a type that does NOT satisfy the
// bound must not be specialized (its body would call an unprovided method); only the unbounded block emits.
pub(module) fn per_extend_bound_filtering(b: &mut h::ExitBatch) {
    b.add(
        "per extend bound filtering",
        M"(extern "C" { fn exit(code: i32) void; }
pub interface Marker { fn mark(self: &Self) i32; }
pub struct Wrap<T> { pub v: T }
extend<T> Wrap<T> { pub fn raw(self: &Wrap<T>) i32 { return 7; } }
extend<T: Marker> Wrap<T> { pub fn marked(self: &Wrap<T>) i32 { return self.v.mark(); } }
struct Plain { pub n: i32 }
fn main() i32 { let w = Wrap::<Plain> { v: Plain { n: 5 } }; unsafe exit(w.raw()); return 0; }
)",
        7,
    );
}

// A non-Default allocator must still get all String<A> methods/conformances that only need an explicit or
// stored allocator (a multi-file regression: warning-clean without a sentinel `RawAlloc: Default`).
pub(module) fn string_non_default_allocator(b: &mut h::ExitBatch) {
    b.add(
        "string non default allocator",
        M"(extern "C" { fn exit(code: i32) void; }
struct RawAlloc {}
extend RawAlloc as Allocator {
  spec fn owns(p: *mut void, n: usize, align: usize) bool { return Global::owns(p, n, align); }
  unsafe fn alloc(self: &mut RawAlloc, n: usize, align: usize) *mut void { return unsafe Global {}.alloc(n, align); }
  unsafe fn realloc(self: &mut RawAlloc, p: *mut void, old_n: usize, n: usize, align: usize) *mut void { return unsafe Global {}.realloc(p, old_n, n, align); }
  unsafe fn dealloc(self: &mut RawAlloc, p: *mut void, n: usize, align: usize) { unsafe Global {}.dealloc(p, n, align); }
}
fn main() i32 {
  let a = RawAlloc {};
  let mut s = String::<RawAlloc>::from_str_in(a, "abcdefghijklmnopqrstuvwxyz");
  s.push_str("0123456789");
  let mut c = s.clone();
  let mut f = s.fmt();
  let ok = s.eq_str("abcdefghijklmnopqrstuvwxyz0123456789") && s.cmp(&c) == 0 && hash(&s) == hash(&c) && f.len() == s.len();
  if ok { return 42; }
  return 1;
}
)",
        42,
    );
}

// A closure stored in an aggregate (`chunks_mut` keeps its body in `ChunksShared`) has its env defined by
// the declaration pass; a capture the body borrows (a Vector it indexes) is a pointer there too, as in
// the body, so the env, its initializer and the body agree.
pub(module) fn data_parallel_borrowed_capture_in_stored_closure(b: &mut h::ExitBatch) {
    if h::target_lane() {
        return; // WASI has no threads for the runtime
    }
    b.add(
        "data parallel borrowed capture in stored closure",
        M"(import std::parallel::runtime as rt;
import std::parallel::data as parallel;

struct Slot {
    pub i: usize,
    pub v: i32,
}

fn main() i32 {
    let mut src = Vector::<i32>::new();
    src.push(5);
    src.push(7);
    let mut out = Vector::<Slot>::new();
    out.push(Slot { i: 0, v: 0 });
    out.push(Slot { i: 1, v: 0 });
    parallel::chunks_mut(out.index_range_mut(0..2), 1, fn(slot: []mut Slot) {
        slot[0].v = src[slot[0].i] + src.len() as i32;
    });
    rt::shutdown();
    return out[0].v + out[1].v;
}
)",
        16,
    );
}

// A closure stored in a generic struct is its env by value: captures of 16 bytes (a struct, a vector
// whose C type is a vector register) size and align it as C does.
pub(module) fn data_parallel_closure_with_wide_captures(b: &mut h::ExitBatch) {
    if h::target_lane() {
        return; // WASI has no threads for the runtime
    }
    b.add(
        "data parallel closure with wide captures",
        M"(import std::parallel::runtime as rt;
import std::parallel::data as parallel;

struct P {
    pub a: i64,
    pub b: i64,
}

fn main() i32 {
    let k = P { a: 3, b: 4 };
    let v = f32x4::from_array([1.0, 2.0, 3.0, 4.0]);
    let mut out = Vector::<i64>::new();
    out.push(0);
    out.push(0);
    parallel::chunks_mut(out.index_range_mut(0..2), 1, fn(s: []mut i64) {
        s[0] = k.a + k.b + v.get(2) as i64;
    });
    rt::shutdown();
    return (out[0] + out[1]) as i32;
}
)",
        20,
    );
}

// Interior mutability is gated: casting an immutable `&T` to `*mut T` is a hard error (it launders the
// shared-borrow guarantee), so mutation through a shared reference must go through `UnsafeCell`, whose
// contents are stored non-`const` and mutated soundly: exercised here by an `UnsafeCell<i32>` in an
// IMMUTABLE binding whose value is still changed through `get()`.
pub(module) fn interior_mutability_via_unsafe_cell(b: &mut h::ExitBatch) {
    b.add(
        "interior mutability through UnsafeCell",
        "fn main() i32 {\n    let cell = UnsafeCell::<i32>::new(7);\n    unsafe {\n        cell.get()[0] = 42;\n    }\n    return unsafe {\n        cell.get()[0]\n    } - 42;\n}\n",
        0,
    );
}

// The bundled ffi/ bindings, imported by a C header's bare name (import math; -> ffi/math.spc): a raw pub
// extern binding with its real unmangled C symbol, and a thin wrapper: compiled -Werror + linked -lm.
pub(module) fn ffi_bindings(b: &mut h::ExitBatch) {
    b.add(
        "ffi bindings",
        M"(import math;
import ctype;
extern "C" { fn exit(code: i32) void; }
fn main() i32 {
  let s = unsafe math::sqrt(144.0) as i32;
  let mut acc = 0;
  if ctype::is_digit(53) { acc = acc + 1; }
  if ctype::is_alpha(53) { acc = acc + 10; }
  unsafe exit(s + acc); return 0;
}
)",
        13,
    );
}

// Format conformances across the prelude, built multi-file: String/Vector/Option/Result render to a String.
// A value type conforming to a prelude interface must NOT pull the interface module's header (no cycle).
pub(module) fn format_conformances(b: &mut h::ExitBatch) {
    b.add(
        "format conformances",
        M"(fn main() i32 {
  let mut v = Vector::<String>::new();
  v.push(String::from_str("a")); v.push(String::from_str("b"));
  let vs = v.fmt();
  let o = Option::<String>::Some(String::from_str("x"));
  let os = o.fmt();
  let r = Result::<String, String>::Ok(String::from_str("y"));
  let rs = r.fmt();
  return vs.len() as i32 + os.len() as i32 + rs.len() as i32;
}
)",
        18,
    );
}

// CTFE hardening: const-dependency cycles are diagnosed (not budget-burned), proven UB in an
// emitted expression fails the build with call-stack detail, a short-circuited RHS never
// false-positives, an unfoldable array length is a hard error, and a provable panic in a plain
// function keeps its defined runtime behavior.
pub(module) fn ctfe_reinterpret_is_not_folded(b: &mut h::ExitBatch) {
    // A pointer-cast type pun (`*((&x) as *const f64 as *const u64)`) has no compile-time byte
    // representation to read through: the evaluator must LEAVE it to runtime, not substitute the
    // unconverted value. The literal also carries its context's type, so the fold that does happen
    // (none here) would be at the right precision.
    b.add(
        "ctfe reinterpret is not folded",
        M"(import stdio;
fn bits(v: f64) u64 {
    let x = v;
    return unsafe *((&x) as *const f64 as *const u64);
}
fn main() i32 {
    return (bits(0.1) != 0x3FB999999999999A) as i32;
}
)",
        0,
    );
}

// A chain of aggregate constants evaluates each once: a reference thaws the memoized value
// instead of evaluating the chain behind it again.
pub(module) fn deep_aggregate_constant_chain(b: &mut h::ExitBatch) {
    let mut src = String::from_str("struct S { pub x: i64 }\nconst S0: S = S { x: 0 };\n");
    for i in 1..3000 {
        src.push_str(format("const S{}: S = S {{ x: S{}.x + 1 }};\n", i, i - 1).as_str());
    }
    // Mod 100: an exit code below 126, which WASI takes.
    src.push_str("fn main() i32 { return (S2999.x % 100) as i32; }\n");
    b.add("deep aggregate constant chain", &src, 2999 % 100);
}

// Differential: a const fn produces the same value at compile time (const initializer) and at
// runtime (plain call), for arithmetic- and branch-heavy bodies.
pub(module) fn ctfe_differential(b: &mut h::ExitBatch) {
    b.add(
        "ctfe differential",
        M"(const fn mix(n: u32) u64 {
    let mut h: u64 = 1469598103934665603u64;
    let mut i: u32 = 0;
    while i < n {
        h = (h ^ i as u64).wrapping_mul(1099511628211u64);
        if (h & 1u64) == 0u64 { h = h >> 1; } else { h = h.wrapping_mul(3u64).wrapping_add(1u64); }
        i = i + 1;
    }
    return h;
}
const CT: u64 = mix(500);
fn main(argv: Vector<str>) i32 {
    let rt = mix(499 + argv.len() as u32);
    if rt == CT { return 0; }
    return 1;
}
)",
        0,
    );
}

// `import std::core;` loads the very file the prelude auto-loads, so the loader flags it in place instead
// of loading a second copy under `__std::core`. The builtin seeder recognised only the `__std::core` PATH,
// so an explicit import left `i8`/`i32`/... without their synthetic nominal decls and every
// `extend i8 as Ord` in that same file then failed its `Eq` superinterface. Any std module may be named
// explicitly; core is the one whose own body depends on the seeding.
pub(module) fn explicit_std_module_import(b: &mut h::ExitBatch) {
    b.add(
        "explicit std module import",
        "import std::core as core;\nimport std::vector as vec;\n\nfn main() i32 {\n    let mut v = Vector::<i32>::new();\n    v.push(3);\n    let ok = v.at(0) == 3;\n    v.free();\n    if ok { return 0; }\n    return 1;\n}\n",
        0,
    );
}

// `TypeInfo.methods` enumerates the `extend` functions declared for a type: across modules, for
// builtins and generic instances too, and carries `@reflect` entries on methods. Enumeration
// only: a descriptor cannot invoke.
pub(module) fn method_reflection(b: &mut h::ExitBatch) {
    b.add(
        "method reflection",
        M"(pub struct Robot { pub id: i32, }
extend Robot {
  @reflect(doc = "primary accessor")
  pub fn ident(self: &Robot) i32 { return self.id; }
  fn helper(self: &Robot, _k: i32, _j: bool) {}
  pub fn make(v: i32) Robot { return Robot { id: v }; }
}
const fn nmeth() usize { return Reflect::type_info::<Robot>().methods.len; }
fn main() i32 {
  static_assert(nmeth() == 3, "extend fns enumerate in CTFE");
  let ti = Reflect::type_info::<Robot>();
  let m = ti.method("ident").unwrap();
  if m.arity != 0 || !m.is_pub || m.ret != TypeTag::Int { return 1; }
  if !m.has_meta("doc") || m.meta("doc").unwrap().s != "primary accessor" { return 2; }
  let h = ti.method("helper").unwrap();
  if h.arity != 2 || h.is_pub || h.ret != TypeTag::Void { return 3; }
  let mk = ti.method("make").unwrap();
  if mk.arity != 1 || mk.ret != TypeTag::Struct { return 4; }
  if Reflect::type_info::<i32>().method("fmt").is_none() { return 5; }
  if Reflect::type_info::<Vector<i32>>().method("push").is_none() { return 6; }
  print("ok\n");
  return 0;
}
)",
        0,
    );
}

// `Reflect::zeroed::<T>()` folds recursively (so a derived `Default` folds through it), and `static_assert`
// runs INSIDE fn bodies: per instantiation for a generic fn, where a violated guard is a
// compile error naming the offending type argument.
pub(module) fn ctfe_zeroed_and_body_asserts(b: &mut h::ExitBatch) {
    b.add(
        "zeroed, derived default, and body asserts all fold",
        M"(struct Inner { pub p: *const u8, pub n: i64, }
struct P { pub x: i32, pub f: f64, pub inner: Inner, pub ok: bool, }
const fn cz() bool {
  let z = unsafe Reflect::zeroed::<P>();
  return z.x == 0 && z.f == 0.0 && z.inner.n == 0 && z.inner.p == null && !z.ok;
}
static_assert(cz(), "zeroed folds recursively");
@derive(Default)
struct Point2 { pub a: i32, pub b: i32, }
const fn cd() i32 {
  let d = Point2::default();
  return d.a + d.b;
}
static_assert(cd() == 0, "derived default folds through zeroed");
struct S { pub x: i32, }
fn only_structs<T>(v: &T) usize {
  static_assert(Reflect::type_info::<T>().kind == TypeTag::Struct, "only_structs takes a struct");
  let _ = v;
  return sizeof(T);
}
const fn cguard() usize {
  let s = S { x: 1 };
  static_assert(1 + 1 == 2, "arithmetic still works");
  return only_structs(&s);
}
static_assert(cguard() == 4, "const fn body asserts evaluate");
fn main() i32 {
  let s = S { x: 1 };
  if only_structs(&s) != 4 { return 1; }
  print("ok\n");
  return 0;
}
)",
        0,
    );
}

// A variant the build constants do not have is an error even in a removed branch, and so is a
// profile name no profile has; the build-constant names are reserved. An unknown platform or
// instruction set is no error: it names no target of the compiler, so it equals no setting.
pub(module) fn build_constants_of_no_platform(b: &mut h::ExitBatch) {
    b.add(
        "an unknown Platform variant equals no platform",
        "fn main() i32 {\n    if PLATFORM == Platform::Haiku {\n        return 1;\n    }\n    if ARCH != Arch::Sparc64 {\n        return 0;\n    }\n    return 2;\n}\n",
        0,
    );
}

// A loop inside a cancellable launched task gets a compiled cancellation safepoint: the loop would take
// days (a recurrence no optimizer closes), so only the safepoint ends the run in time.
pub(module) fn loop_in_a_cancellable_task_gets_a_safepoint(b: &mut h::ExitBatch) {
    if h::target_lane() {
        return; // WASI has no threads for the runtime
    }
    b.add(
        "loop in a cancellable task gets a safepoint",
        M"(import std::parallel::runtime as rt;
import std::parallel::sync as sync;
import std::parallel::channel as chan;
static mut FINISHED: bool = false;
static mut SINK: u64 = 0;
fn main() i32 {
    rt::set_worker_count(2);
    let kch = chan::Channel::<rt::TaskKey>::bounded(1);
    let ktx = kch.sender();
    let krx = kch.receiver();
    let wg = sync::WaitGroup::new();
    wg.add(1);
    let w = wg.clone();
    launch || {
        defer w.done();
        let _ = ktx.send(rt::current_key());
        let mut s: u64 = 1;
        for i in 0u64..1000000000000000u64 {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(i);
        }
        unsafe SINK = s;
        unsafe FINISHED = true;
    };
    let key = krx.recv().unwrap();
    let _ = rt::request_cancel(key, rt::CR_USER);
    wg.wait();
    rt::shutdown();
    if unsafe FINISHED {
        return 1;
    }
    return 0;
}
)",
        0,
    );
}
