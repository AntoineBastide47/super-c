# Language Tour

Super-C is a statically typed systems language that compiles to native code (x86-64, AArch64,
wasm32) and to readable C11 (`--emit-c`).

## Bindings, Functions, Tuples, and Multiple Return Values

```superc
fn divmod(p: (i32, i32)) (i32, i32) {
    return p.1 / p.0, p.1 % p.0;
}

fn main() i32 {
    let x: i32 = 10;                   // explicit type
    let (div, rem) = divmod((x, 25));  // inferred types, unpacked into two names
    let mut sum = 0;                   // `mut` makes a binding changeable
    for i in 0..=rem {
        sum = sum + i;
    }
    assert_eq(div, 2);
    assert_eq(sum, 15);
    return 0;
}
```

- **Built-in types:** `bool`, `char`, `i8`, `i16`, `i32`, `i64`, `isize`, `u8`, `u16`, `u32`,
  `u64`, `usize`, `f32`, `f64`, `c32`, `c64` (C complex numbers), and `void`. The standard library
  adds arbitrary-width integers and floats.
- **Entry point:** `main` is either `fn main() i32` or `fn main(args: Vector<str>) i32`.
- **Multiple return values vs tuples:** `fn f() (A, B)` returns two results, not a single tuple
  value. Tuples hold 2 to 4 values and work in fields, arguments, and containers
  (`Vector<(i32, bool)>`). To return a tuple, name it with a type alias (`type P = (A, B);`). Add
  parentheses to index a nested tuple: `(t.0).1`.
- **Numeric widening and overflow:** Integer overflow traps by default in all profiles (`debug`,
  `test`, `release`, `bench`); set `overflow-checks = false` in a `build.toml` profile to wrap
  instead. Division by zero and out-of-range shifts always trap. Use `wrapping_*`, `checked_*`,
  and `saturating_*` methods to choose overflow behavior explicitly. Values widen automatically
  (`i32` to `i64`, `f32` to `f64`); all other conversions require `as`.

## Structs, Methods, and Visibility

```superc
struct Counter {
    pub n: i32,
}

extend Counter {
    pub const STEP: i32 = 1;

    fn get(self: &Counter) i32 {
        return self.n;
    }

    fn bump(self: &mut Counter) {
        self.n = self.n + Counter::STEP;
    }
}

struct UnitMarker;
struct Pair(i32, bool);

fn main() i32 {
    let mut c = Counter { n: 0 };
    c.bump();
    c.bump();
    let p = Pair(c.get(), true);
    assert_eq(p.0, 2);
    assert(p.1);
    return 0;
}
```

- Structs include named-field structs, unit structs (`struct S;`), and tuple structs
  (`struct Pair(i32, bool)` constructed with `Pair(1, true)` and accessed via `p.0`).
- `extend T { ... }` attaches methods and associated constants (`T::N`) to `T`.
- **Visibility:** items and fields are private to their file by default.
  - `pub`: visible to all modules and downstream packages.
  - `pub(package)`: visible to all files in the same package (project, `std`, `ffi`, or one
    `vendor/<name>`).
  - `pub(module)`: visible to files in the same module directory (files sharing the declaring
    file's parent module path).
  - `pub(read)` (struct and union fields only): readable from any file, writable and constructible
    only in the declaring file.

## Enums, `switch`, and Pattern Matching

```superc
enum Color {
    Red = 1,
    Green,
    Blue = 10,
}

enum Shape {
    Circle(i32),
    Rect { w: i32, h: i32 },
    Unit,
}

fn area(s: Shape) i32 {
    return switch s {
        Circle(r) => r * r * 3,
        Rect { w, h } => w * h,
        Unit => 0,
    };
}

fn classify(n: i32) i32 {
    return switch n {
        0 => 0,
        1 | 2 | 3 => 1,
        v @ 4..=9 => v,
        n if n < 0 => -1,
        _ => 2,
    };
}

fn main() i32 {
    assert_eq(area(Shape::Circle(2)), 12);
    assert_eq(area(Shape::Rect { w: 3, h: 4 }), 12);
    assert_eq(area(Shape::Unit), 0);
    assert_eq(classify(2), 1);
    assert_eq(classify(6), 6);
    assert_eq(classify(-5), -1);
    assert_eq(Color::Blue as i32, 10);

    let r = Shape::Rect { w: 5, h: 9 };
    let w_only = switch r {
        Rect { w, .. } => w,
        _ => 0,
    };
    assert_eq(w_only, 5);
    return 0;
}
```

- `switch` is exhaustive and can produce a value.
- Patterns support alternation (`|`), inclusive ranges (`4..=9`), guards (`n if n < 0`),
  sub-pattern bindings (`x @ pat`), rest wildcards (`V(a, ..)`, `S { f, .. }`), and `_` to discard
  a value.
- Data-free enums compile to plain C `enum` values, and `switch` over them compiles to a C
  `switch`. Only data-free enums accept explicit integer discriminants and cast to integers.
  Data-carrying enums compile to tagged unions.

## Loops, Labels, `let` Conditionals, and Format Specifiers

```superc
fn main() i32 {
    let mut v = Vector::<i32>::new();
    v.push(3);
    v.push(8);
    v.push(5);

    // `loop` produces a value via `break <value>`
    let mut n = 0;
    let seed = loop {
        n += 1;
        if n * n > 20 {
            break n;
        }
    };

    // `do { .. } while (cond);` runs the body at least once
    let mut steps = 0;
    do {
        steps += 1;
    } while (steps < 2);

    // Labels break or continue outer loops
    let mut pairs = 0;
    'outer: for i in 0..4 {
        for j in 0..4 {
            if i + j == seed {
                break 'outer;
            }
            pairs += 1;
        }
    }

    // `while let` loops while the pattern matches; `if let` tests once
    let mut last_eight = 0;
    while let Some(x) = v.pop() {
        if let 8 = x {
            last_eight = x;
        }
    }

    let formatted = format("{:>4} {:06.2} {:b} {{}}", seed, 3.5, 6);
    assert_eq(formatted.as_str(), "   5 003.50 110 {}");
    assert_eq(seed, 5);
    assert_eq(steps, 2);
    assert_eq(pairs, 11);
    assert_eq(last_eight, 8);
    return 0;
}
```

- Loops: `while`, `for`, `loop`, and `do { .. } while (cond);`.
- Format placeholders use `{:[fill][<^>][0][width][.precision][x|X|b]}`. For example, `{:08.2}`
  formats a float 8 characters wide with 2 decimal digits and leading zeros, and `{:b}` formats
  binary. Escape literal braces with `{{` and `}}`.
- `print` and `println` write to stdout; `eprint` and `eprintln` write to stderr; `format(..)`
  returns a `String`.

## Interfaces, Generics, `@derive`, and Compile-Time Reflection

```superc
interface Shape {
    fn area(self: &Self) i32;
    fn twice(self: &Self) i32 {
        return 2 * self.area();
    }
}

interface Scale {
    type Output;
    fn scaled(self: &Self, k: i32) Self::Output;
}

@derive(Format, Eq, Clone)
struct Sq {
    pub s: i32,
}

extend Sq as Shape {
    pub fn area(self: &Sq) i32 {
        return self.s * self.s;
    }
}

extend Sq as Scale {
    type Output = Sq;
    pub fn scaled(self: &Sq, k: i32) Sq {
        return Sq { s: self.s * k };
    }
}

fn largest<T>(xs: []T) i32 where T: Shape {
    let mut m = 0;
    for i in 0..xs.len() {
        if xs[i].area() > m {
            m = xs[i].area();
        }
    }
    return m;
}

struct V<const N: usize> {
    pub d: [i32; N],
}

fn main() i32 {
    let a: [Sq; 2] = [Sq { s: 2 }, Sq { s: 3 }];
    let c = a[1].clone();
    assert(c == a[1]);
    assert_eq(c.scaled(2).s, 6);
    let v = V::<3> { d: [1, 2, 3] };
    assert_eq(largest(a) + a[0].twice() + v.d[2], 20);
    return 0;
}
```

- Functions, structs, enums, interfaces, and methods can be generic; methods may declare their own
  type parameters (for example `map<U>`).
- Place bounds in the parameter list (`T: Ord`) or in a `where` clause. Interfaces support default
  type parameters (`interface Add<Rhs = Self>`), default methods, and associated types
  (`type Output;`).
- Generics are monomorphized across modules: the compiler emits specialized code for each concrete
  type combination.
- Blanket implementations (`extend<T: Shape> T as Twice { .. }`) apply an interface to every type
  matching the bound. Parameters may come from the interface's type arguments
  (`extend<const N: usize> f32 as Mul<V<N>>`).
- `@derive(Format, Eq, Clone, Hash, ..)` generates interface implementations from struct fields or
  enum variants.

### Compile-Time Reflection and `inline for`

Compile-time reflection lives under `Reflect::`: `Reflect::type_info::<T>()`,
`Reflect::type_id::<T>()`, `Reflect::fields_of::<T>()`, `Reflect::fields(&v)`, and
`Reflect::variants(&e)`. `@reflect(key = value)` attaches metadata to fields, and
`reflect_string(&v)` formats any struct using its reflection descriptor. `inline for` unrolls a
loop over a constant range or reflected field list at compile time.

```superc
struct Point {
    @reflect(label = "x-coord")
    pub x: i32,
    pub y: i32,
}

fn sum_indices() usize {
    let mut total: usize = 0;
    inline for i in 0..Reflect::type_info::<Point>().fields.len {
        total += i + 1;
    }
    return total;
}

fn main() i32 {
    let ti = Reflect::type_info::<Point>();
    assert_eq(ti.fields.len, 2);
    assert_eq(sum_indices(), 3);
    return 0;
}
```

## Closures, Function Pointers, and Higher-Ranked Bounds

```superc
fn apply(f: fn(i32) i32, x: i32) i32 {
    return f(x);
}

fn scale<F: fn(i32) i32>(x: i32, f: F) i32 {
    return f(x) * 2;
}

fn apply_ref(f: for<'a> fn(&'a i32) &'a i32, x: &i32) i32 {
    return *f(x);
}

fn id_ref<'a>(x: &'a i32) &'a i32 {
    return x;
}

fn main() i32 {
    let g = |x: i32| x * 2;
    let h = fn(x: i32) i32 { return x + 1; };
    let k = 10;
    let add_k = |x: i32| x + k;
    let total = apply(g, 20) + apply(h, 0) + scale(5, add_k) + add_k(1);
    assert_eq(total, 82);
    let n = 7;
    assert_eq(apply_ref(id_ref, &n), 7);
    return 0;
}
```

- A non-capturing closure compiles to a plain C function pointer (`fn(..)`), with no hidden data
  and no heap allocation.
- A capturing closure stores its captures in a stack-allocated struct and passes directly to a
  generic parameter bounded by `F: fn(..) ..` (used by standard library adapters such as `map`,
  `find`, `retain`, `and_then`, and `filter`).
- **Capture modes:**
  - **Read-only:** the closure copies the value at creation time; later changes to the original are
    not observed. Fixed-size arrays are copied whole.
  - **Mutated:** if the closure assigns to or takes `&mut` of a variable, it captures a mutable
    pointer to the original (which must be `mut`).
  - **Owned values:** a `Free` value (`String`, `Vector`, ...) is borrowed under `F: fn(..) ..`.
    Under `F: fn move(..) ..`, the value moves into the closure, the original becomes unavailable,
    and the closure frees it once. A `fn move` closure can be called multiple times, but passed by
    value only once.
- Function types support higher-ranked lifetime bounds (`for<'a> fn(&'a i32) &'a i32`).

## Trait Objects (`dyn`)

Use `dyn` when concrete types vary at run time (for example, heterogeneous collections, plugins, or
stored callbacks):

```superc
interface Shape {
    fn area(self: &Self) i32;
    fn tag(self: &Self) i32 {
        return 0;
    }
}

struct Circle {
    pub r: i32,
}

struct Sq {
    pub s: i32,
}

extend Circle as Shape {
    pub fn area(self: &Circle) i32 {
        return 3 * self.r * self.r;
    }
}

extend Sq as Shape {
    pub fn area(self: &Sq) i32 {
        return self.s * self.s;
    }
}

fn total(a: &dyn Shape, b: &dyn Shape) i32 {
    return a.area() + b.area();
}

fn main() i32 {
    let mut v: Vector<Box<dyn Shape>> = Vector::<Box<dyn Shape>>::new();
    v.push(Box::<Circle>::new(Circle { r: 1 }));
    v.push(Box::<Sq>::new(Sq { s: 2 }));
    let mut sum = 0;
    for i in 0..v.len() {
        sum = sum + v.at(i).area();
    }
    assert_eq(sum, 7);
    assert_eq(total(&Circle { r: 1 }, &Sq { s: 1 }), 4);
    return 0;
}
```

- A `dyn` value is a fat pointer: one data pointer and one method-table pointer.
- Three forms exist: `&dyn I` (shared borrow, zero allocation), `&mut dyn I` (mutable borrow for
  `&mut self` methods), and `Box<dyn I>` (heap-owned, freed automatically).
- **Object safety:** an interface is `dyn`-compatible when every method takes `self` by reference,
  does not mention `Self` elsewhere in its signature, and has no method-level generic parameters.

Closures work with `dyn fn(..) ..` in the same way:

```superc
fn make_adder(k: i32) Box<dyn fn(i32) i32> {
    return |x: i32| x + k;
}

fn double_it(x: i32) i32 {
    return x * 2;
}

fn main() i32 {
    let mut on_event: Vector<Box<dyn fn(i32) i32>> = Vector::<Box<dyn fn(i32) i32>>::new();
    on_event.push(make_adder(10));
    on_event.push(double_it);
    assert_eq((*on_event.at(0))(5), 15);
    assert_eq((*on_event.at(1))(5), 10);
    return 0;
}
```

Borrow a capturing closure as `&dyn fn(..)` with `&f`, or move it into `Box<dyn fn(..) ..>`. Keep
generic `F: fn(..)` as the zero-cost default when static dispatch works.

## Memory: Pointers, `unsafe`, References, and Lifetimes

```superc
fn main() i32 {
    let mut x = 41;
    let p = &mut x as *mut i32; // raw pointer to x
    unsafe {
        *p = *p + 1;            // raw-pointer dereference requires `unsafe`
    }
    let r: &i32 = unsafe &*p;   // create a reference from the raw pointer
    assert_eq(*r, 42);          // reading a reference needs no `unsafe`
    return 0;
}
```

- `*const T` and `*mut T` are raw pointers; `&T` and `&mut T` are references.
- `Box::<T>::new(v)` allocates `v` on the heap and frees it at scope exit.
- `sizeof(T)` and `alignof(T)` evaluate to a type's size and alignment in bytes at compile time.

### The `unsafe` Boundary

Operations the compiler cannot verify require an `unsafe { ... }` block or an `unsafe <expr>`
expression:

- Every raw-pointer dereference, indexing, or arithmetic operation. Raw pointers do not auto-deref:
  write `(*p).field`.
- Calling an `extern "C"` function, unless the declaration carries `@unsafe(safe)`.
- Calling an `unsafe fn`, or taking an `unsafe fn` or `extern` function as a value.
- Indexing a fixed-size array with a non-constant index (slices and containers bounds-check at run
  time instead).

Comparing raw pointers and using references remain safe.

### References, NLL Borrows, and Lifetimes

The borrow checker verifies reference rules at compile time:

- A value may have many `&T` borrows or one `&mut T` borrow at a time. Distinct struct fields
  borrow independently (`p.a` and `p.b` do not conflict).
- A value cannot be read or moved while an active `&mut` borrow exists.
- Borrows use non-lexical lifetimes (NLL): a borrow ends at its last use, not at the closing brace.
- Returning a reference to a local variable is a compile error.

Lifetimes tie returned references to input references when elision does not suffice:

```superc
fn longer<'a>(a: &'a String, b: &'a String) &'a String {
    if a.len() > b.len() {
        return a;
    }
    return b;
}

fn main() i32 {
    let a = String::from_str("hi");
    let b = String::from_str("hello");
    assert_eq(longer(&a, &b).as_str(), "hello");
    return 0;
}
```

Structs holding references declare lifetime parameters (`struct View<'a> { s: str<'a> }`).
Functions returning borrowed data with no borrowed input name `'static`
(`fn name() str<'static>`). Higher-ranked bounds (`for<'x> fn(&'x T) &'x U`) and generic
associated types (GATs) are supported. Lifetimes are erased after checking and do not appear in
generated code.

## Ownership and Automatic Cleanup

Values that own resources implement `Free` (`fn free(self: &mut Self)`) and are freed
automatically, once, when they leave scope. Any struct or enum containing owning fields becomes
owning automatically; the compiler generates its `free`. Write a manual `extend T as Free` only
when custom teardown is required. The compiler still frees any remaining owning fields, so a custom
`free` cannot accidentally leak a field.

- An owning `union` requires a hand-written `Free` implementation because only user code knows the
  active variant.
- Raw pointers and references never own memory; use `Box<T>`, `Vector<T>`, `String`, or another
  `Free` type for ownership.

```superc
struct Session {
    pub name: String,
    pub log: Vector<String>,
}

fn retitle(s: &mut Session) String {
    return replace(&mut s.name, String::from_str("bob"));
}

fn main() i32 {
    let mut s = Session {
        name: String::from_str("alice"),
        log: Vector::<String>::new(),
    };
    let old = retitle(&mut s);
    assert_eq(old.as_str(), "alice");
    assert_eq(s.name.as_str(), "bob");
    return 0;
}
```

### Moves, `replace`, `forget`, and `defer`

Owning values move instead of copying. Reading a moved value is a compile error:

```superc,compile_fail
let a = String::from_str("owned");
let b = a;
let _ = a.len(); // error: use of moved value `a`
```

- Assigning to an owning place frees its old value first (`s.name = fresh;` does not leak).
- Moving a field out of an owning value or through a reference is rejected; use
  `replace(&mut place, new_value)` to swap a value out safely. Inside `unsafe`, you may move out of
  a reference directly and assume ownership responsibility.
- `forget(value)` suppresses automatic cleanup on purpose; the runtime leak tracker still reports
  the allocation so deliberate leaks stay visible.
- `defer <stmt>;` runs at every exit from its enclosing block (normal fallthrough, `return`,
  `break`, `continue`) in reverse declaration order. Return expressions evaluate before `defer`
  runs.

```superc
extern "C" {
    fn malloc(n: usize) *mut void;
    fn free(p: *mut void) void;
}

fn alloc_and_read() i32 {
    let p = unsafe malloc(sizeof(i32)) as *mut i32;
    defer unsafe free(p);
    unsafe *p = 42;
    return unsafe *p; // evaluated before `free(p)` runs
}

fn main() i32 {
    assert_eq(alloc_and_read(), 42);
    return 0;
}
```

## Slices and Arrays

```superc
fn sum(xs: []i32) i32 {
    let mut t = 0;
    for x in xs {
        t = t + x;
    }
    return t;
}

fn scale(xs: []mut i32, k: i32) {
    for i in 0..xs.len() {
        xs[i] = xs[i] * k;
    }
}

fn main() i32 {
    let mut a: [i32; 4] = [10, 20, 30, 40];
    scale(a, 2);                                  // array coerces to `[]mut i32`
    let t: [i32; 128] = [['a'] = 1, ['z'] = 2];   // designated initialization
    assert_eq(sum(a[1..3]) + t['a' as usize], 101);
    return 0;
}
```

- `[]T` is a borrowed slice (pointer plus length); `[]mut T` is an exclusive mutable slice that
  moves like `&mut` and compiles to a `restrict` C parameter.
- `s[lo..hi]` creates a sub-slice; `[e; n]` repeats `e` `n` times.
- Fixed-size array length is part of the type (`[i32; 4]` and `[i32; 8]` are distinct types), and
  arrays work as generic arguments (`Wrap<[i32; 4]>`) and container elements (`Vector<[i32; 4]>`).

## Modules and Conditional Compilation

A project is a directory tree of `.spc` files. `import` loads another module, and visibility
modifiers decide what callers can see:

```superc,ignore
// geom.spc
pub struct Point { pub x: i32, pub y: i32 }
pub fn manhattan(p: Point) i32 { return p.x + p.y; }

// app.spc
import geom;

fn main() i32 {
    let p = geom::Point { x: 3, y: 4 };
    return geom::manhattan(p); // 7
}
```

- `import P as Q;` aliases module `P` as `Q`.
- `import P as *;` imports all public items of `P` into the current scope.
- Imports are transitive: if `A` imports `B`, callers importing `A` may access `B` as `B::foo()` or
  through a glob.
- Modules may import each other mutually. Only direct by-value recursive type cycles are errors.

### Conditional Compilation and Build Constants

Super-C has no `#ifdef`. Attributes filter items before resolution:

```superc
@platform(macos | linux | ios | android)
fn os_family() str<'static> {
    return "unix";
}

@platform(windows)
fn os_family() str<'static> {
    return "windows";
}

@platform(wasm)
fn os_family() str<'static> {
    return "wasm";
}

fn main() i32 {
    assert(os_family().len() > 0);
    if TEST {
        assert(false);
    }
    return 0;
}
```

- `@platform(windows | macos | linux | wasm | ios | android)` and
  `@arch(x86_64 | aarch64 | wasm32)` gate items, `extend` members, and `extern` members. `|`
  combines sets and `!x` negates.
- `@when(C)` gates items, members, or imports on build flags `TEST`, `LOCKDEP`, and
  `OVERFLOW_CHECKS` using `!`, `&&`, `||`, and parentheses.
- Build constants (`PLATFORM`, `ARCH`, `ENDIAN`, `TEST`, `PROFILE`, ...) work in expressions; an
  `if` over build constants eliminates untaken branches at compile time.

## C Interop (FFI)

```superc,no_run
extern "C" "stdio.h" {
    type FILE;
    fn fopen(path: *const char, mode: *const char) *mut FILE;
    fn fclose(file: *mut FILE) i32;
}

fn main() i32 {
    let mut path = String::from_str("data.txt");
    let mut mode = String::from_str("r");
    let f = unsafe fopen(path.cstr(), mode.cstr());
    if f != null {
        let _ = unsafe fclose(f);
    }
    return 0;
}
```

- `extern "C"` declarations call C functions directly with no wrapper. Calls require `unsafe`
  unless marked `@unsafe(safe)`.
- An opaque `type` names a real C type defined in an included header; `@layout(size, align)`
  specifies its size and alignment when known.
- `extern "C" "header.h" { .. }` reads the header during compilation to verify declarations and
  includes it in emitted C. Headers beside the `.spc` file resolve relative to it; otherwise they
  resolve on the target's C include path.
- Link prebuilt C libraries with `@link`:

```superc,ignore
@link("-Lbuild/native")
@link("native")
extern "C" "native.h" {
    fn native_mix(a: i32, b: i32) i32;
    @import("pt") pub struct pt { pub x: i32, pub y: i32 }
    pub const NATIVE_MAX: i32 = 7;
}
```

- A `struct`, `union`, or `enum` inside an `extern "C" "header.h"` block must list all fields in C
  declaration order. The compiler verifies every type size, field offset, constant value, and
  function prototype against the C header.
- `@unsafe(const)` allows compile-time evaluation to call a binding.
- `@blocking` offloads calls to a blocking thread pool when invoked from a coroutine.
- C string conversion helpers: `String::cstr()`, `unsafe str::from_cstr(p)`, and
  `str::from_cbuf(buf)`.
- `@link("m")` links `-lm`; flags starting with `-` pass verbatim. All link flags collect into
  `build/<profile>/raw/__ldflags` automatically. Bundled `math`, `pthread`, and `dlfcn` modules
  already declare their libraries.
- Generate bindings automatically from C headers with `super-c bindgen`.

### Variadic Functions

Variadic calls work in both directions. Declare C variadics with `...`, or implement variadic
Super-C functions using `va_list`, `va_start`, `unsafe va_arg(ap, T)`, and `va_end`:

```superc
extern "C" "stdio.h" {
    fn vsnprintf(buf: *mut char, n: usize, fmt: *const char, ap: va_list) i32;
}

fn format_into(buf: *mut char, n: usize, fmt: *const char, ...) i32 {
    let ap: va_list;
    va_start(ap, fmt);
    let written = unsafe vsnprintf(buf, n, fmt, ap);
    va_end(ap);
    return written;
}

fn main() i32 {
    let mut buf: [char; 32] = [0 as char; 32];
    let mut fmt = String::from_str("%d+%d=%d");
    let n = format_into(&mut buf[0], 32, fmt.cstr(), 2, 3, 5);
    assert_eq(n, 5);
    return 0;
}
```

## Attributes and Inline Assembly

Place attributes before an item (and before `pub`):

- **C-facing attributes:** `@inline`, `@always_inline`, `@noinline`, `@cold`, `@noreturn`,
  `@align(N)`, `@packed`, `@export("sym")`, `@import("sym")`, `@used`, `@unused`, and `@emit_macro`
  (emits a generic struct or enum as a C macro for plain C callers).
- **Language attributes:**
  - `@thread_local` on a `static mut`: one instance per OS thread.
  - `@tail_recurse`: requires self-tail calls to compile as jumps (loop lowering); fails the build
    if any tail call cannot become a jump.
  - `@no_const`: marks a type that cannot exist at compile time (such as an OS handle) or a
    function that can never be `const fn`.

```superc
@packed
struct Header {
    pub magic: u32,
    pub version: u16,
}

@align(64)
struct CacheLine {
    pub data: [u8; 64],
}

@export("superc_guide_init")
pub fn init() i32 {
    return 0;
}

@thread_local
static mut CALLS: u32 = 0;

@tail_recurse
fn gcd(a: u64, b: u64) u64 {
    if b == 0 {
        return a;
    }
    return gcd(b, a % b);
}

fn check(err: i32) i32 {
    unsafe {
        CALLS += 1;
    }
    if unlikely(err != 0) {
        return -1;
    }
    return gcd(48, 18) as i32;
}

fn main() i32 {
    static_assert(sizeof(Header) == 6, "packed Header is 6 bytes");
    static_assert(alignof(CacheLine) == 64, "CacheLine is 64-byte aligned");
    assert_eq(init(), 0);
    assert_eq(check(0), 6);
    assert_eq(check(1), -1);
    return 0;
}
```

### Inline Assembly and Unsafe Placements

- `asm("template" : outputs : inputs : clobbers);` inside `unsafe` writes GCC extended inline
  assembly.
- Module-level `asm("...");` writes file-scope assembly (gate with `@platform` and `@arch`).
- `@unsafe(link_section = "s")` places a function or `static mut` in object section `s`
  (`"segment,section"` on macOS and iOS).
- `@unsafe(naked)` emits a function's `asm("...");` statements as its entire machine code with no
  prologue or epilogue:

```superc,no_run
@arch(aarch64)
@unsafe(naked)
fn add_one(x: i64) i64 {
    asm("add x0, x0, #1\n\tret");
}

fn main() i32 {
    return 0;
}
```

## Testing, Benchmarking, and Leak Detection

### Unit Tests and Fixtures

Mark test functions with `@test`, per-test fixtures with `@test_init` / `@test_free`, and shared
read-only suite fixtures with `@test_init(global)` / `@test_free(global)`:

```superc,ignore
struct Fx {
    pub v: Vector<i32>,
}

@test_init
fn setup() Fx {
    let mut v = Vector::<i32>::new();
    v.push(1);
    v.push(2);
    return Fx { v: v };
}

@test
fn drains(fx: &mut Fx) {
    let mut s = 0;
    while let Some(x) = fx.v.pop() {
        s += x;
    }
    assert_eq(s, 3);
}

@test(should_panic)
fn rejects_bad_input() {
    panic("boom");
}
```

You can also group tests as methods on a type (`module::Counter::starts_at_zero`, one group per
type per module):

```superc,ignore
struct Counter {
    pub n: i32,
}

extend Counter {
    fn bump(self: &mut Counter) {
        self.n += 1;
    }

    @test_init
    fn setup() Counter {
        return Counter { n: 0 };
    }

    @test
    fn starts_at_zero(self: &Counter) {
        assert_eq(self.n, 0);
    }

    @test
    fn bump_increments(self: &mut Counter) {
        self.bump();
        assert_eq(self.n, 1);
    }
}
```

- Each test runs in its own forked process by default, isolating crashes and assertions.
  `--test-no-fork` runs in-process for a debugger and skips `should_panic` tests.
- `@test(should_panic)` passes only when the test panics. `@test(timeout = 5)` overrides the
  default 90-second timeout for one test; a timed-out test dumps every thread's stack.
- `assert(cond[, "msg"])`, `assert_eq(a, b)`, and `assert_ne(a, b)` print the expression, values,
  file, and line on failure.
- Tests are excluded from normal builds. `super-c test --filter=S` compiles only files holding
  matching tests. Use `--test-shard=K/N`, `--test-durations=F`, and `--test-record-durations[=F]`
  for balanced CI sharding.

### Benchmarks

Place `@bench` functions in `bench/` and run them with `super-c bench`:

```superc,ignore
import std::testing::bench;

@bench
pub fn sum_to_1000(b: &mut bench::Bencher) {
    while b.running() {
        let mut s = 0u64;
        for i in 0..1000u64 {
            s += i;
        }
        bench::black_box(s);
    }
}
```

### Leak, Double-Free, and Fault Detection

Every compiled program includes a built-in leak and double-free checker that costs one branch per
allocation when disabled and works on every platform (including Apple Silicon):

```sh
super-c lint                   # catches many leaks statically
SC_LEAK_CHECK=1 ./app          # report leaked allocations and call sites at exit
SC_LEAK_CHECK=fatal ./app      # also exit 23 on leaks and abort (134) on double free
```

```text
== super-c leaks: 1 allocation(s), 44 byte(s) ==
leak: 1 allocation(s), 44 byte(s)
    0   app      0x0000000104c8a1a0 String__with_capacity_in__Global + 228
```

- Each report points to the first function outside the allocator that requested the block.
- The checker tracks `malloc`, `calloc`, `realloc`, `free`, and aligned allocations, catching
  double frees and `realloc` on freed pointers. With `SC_LEAK_CHECK=1`, a second free is skipped
  and reported; with `fatal`, the process aborts (exit 134).
- Compiled binaries also report stack overflow (`super-c: stack overflow`, with stack size and a
  `runtime::set_stack_size` hint for tasks) and illegal instructions
  (`super-c: illegal instruction at 0x...`) before exiting.

## Compile-Time Evaluation and `const fn`

Super-C evaluates code at compile time in constant contexts: `const` and `static` initializers
(including local constants), array lengths, constant generic arguments, `static_assert`, enum
discriminants, and `Reflect::type_info`. Any function may be called in a constant context;
failures (such as division by zero, out-of-bounds access, or use after free) are compile errors
with a compile-time call stack.

```superc
struct PacketHeader {
    magic: u32,
    version: u16,
}

static_assert(sizeof(PacketHeader) == 8, "PacketHeader must stay 8 bytes");

const fn table_size(bits: u32) usize {
    return (1u32 << bits) as usize;
}

fn evens() Array<u32, 5> {
    let mut v = Vector::<u32>::new();
    for i in 0..5u32 {
        v.push(i * 2);
    }
    let mut a = Array::<u32, 5>::new();
    for i in 0..a.len() {
        a.set(i, *v.at(i));
    }
    return a;
}

const N: usize = table_size(8);
const V: Array<u32, 5> = evens();

fn main() i32 {
    assert_eq(N, 256);
    assert_eq(*V.at(0), 0);
    assert_eq(*V.at(4), 8);
    return 0;
}
```

- Control compile-time budgets with `--const-eval-steps=N` (default ~2M steps) and
  `--const-eval-memory=SIZE` (default ~96 MiB), or in `build.toml`.
- `static_assert(cond, "msg")` works at top level and inside generic functions (checked per
  monomorphized instance). Emitted C verifies computed struct layouts with `_Static_assert`.
- Compile-time evaluation supports loops, recursion, structs, arrays, enums, generics, floating
  point, and heap allocations (`Vector`, `String`). Cyclic constants report
  `cyclic constant dependency`.
- `const fn` validates at declaration time that the function can evaluate at compile time: calling
  an extern function without `@unsafe(const)`, touching a `static mut`, being variadic (`assert` is
  variadic), naming a `@no_const` type, or failing on every path is a compile error. A `const fn`
  remains a normal function at run time.
- Constants with owning types (`const V: Vector<i32> = ...;`) live in static storage and cannot be
  moved out (preventing freeing static memory); their allocator must be stateless.
- Run `super-c lint --const` (optionally with `--fix`) to find functions that can be marked
  `const fn`.

## Additional Language Features

- **Error propagation (`?`) and `From`:** `expr?` returns early on `Err` (converting error types
  automatically through `From`) or `None`.
- **Operator overloading:** implement interfaces for `+`, `-`, `*`, `/`, `%`, `&`, `|`, `^`, `<<`,
  `>>`, unary `-` and `~`, compound assignment, `==`, `<`, indexing, range indexing, and
  `into` / `try_into`.
- **Untagged `union`s:** C-compatible unions (require manual `Free` if owning).
- **Global `static mut`:** mutable process-wide or `@thread_local` globals (reads and writes
  require `unsafe`).
- **Auto-dereference:** implement `Deref` and `DerefMut` for smart-pointer dereferencing.
- **Total float ordering:** floats implement `Eq`, `Ord`, and `Hash` so floats can be sorted and
  used as `Map` keys; `Vector::sort_by` and `sort_by_key` sort with custom comparators.
- **Matchertext strings:** raw delimited strings `M"(say "hi")"` need no escaping; the
  `M{}"(...)"` form interpolates `{expr}` placeholders.
- **Literals:** hexadecimal floats (`0x1.8p3`), byte strings (`b"abc"` of type `[]u8`), and typed
  number suffixes (`1u8`, `1.0f32`).

```superc
enum AppErr {
    Code(i32),
}

struct LowErr {
    pub code: i32,
}

extend AppErr as From<LowErr> {
    pub fn from(e: LowErr) AppErr {
        return Code(e.code);
    }
}

fn step(x: i32) Result<i32, LowErr> {
    if x < 0 {
        return Err(LowErr { code: -x });
    }
    return Ok(x * 2);
}

fn pipeline(x: i32) Result<i32, AppErr> {
    let y = step(x)?;
    return Ok(y + 1);
}

fn main() i32 {
    assert_eq(pipeline(5).unwrap(), 11);
    assert(pipeline(-3).is_err());

    let raw = M"(say "hi")";
    assert_eq(raw, "say \"hi\"");
    let who = "world";
    let interp = M{}"(hello {who}!)";
    assert_eq(interp.as_str(), "hello world!");

    let hf: f64 = 0x1.8p3; // 1.5 * 8 = 12.0
    assert_eq(hf, 12.0);

    let bytes: []u8 = b"ABC";
    assert_eq(bytes.len(), 3);
    assert_eq(bytes[0], 65u8);

    let mut xs = Vector::<f64>::new();
    xs.push(3.0);
    xs.push(1.0);
    xs.push(2.0);
    xs.sort_by(|a: &f64, b: &f64| a.cmp(b));
    assert_eq(*xs.at(0), 1.0);
    assert_eq(*xs.at(2), 3.0);
    return 0;
}
```
