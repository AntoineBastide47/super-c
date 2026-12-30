// CLI tests for C emission, headers, FFI, and native/C parity.
import tests::cli_harness as cli;
import tests::harness as h;
import module::loader as loader;
import driver::util as du;
import std::platform::fs;
import std::platform::process;

// Zero-length arrays emit strict ISO C: a local, a member, a pointer to one, a subscript of one, an
// Array<T, 0> and a loop over one in a const-generic instance compile under -pedantic-errors and
// -Wtype-limits (no `i < 0` loop header, no unsigned `i >= 0` bounds test) and run leak-free. A
// zero-length array of an owning element holds nothing: its drop emits no loop over absent storage
// (tests/ir/zst_test.spc has the semantics).
@test
fn zero_length_arrays_emit_valid_c() {
    if !cli::has_cc() {
        return; // the C compiler builds it
    }
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(struct S { pub a: [u32; 0], pub b: u8 }
struct H { pub a: [String; 0], pub n: i32 }
fn sum<const N: usize>(a: [i32; N]) i32 { let mut s = 0; for x in a { s += x; } return s; }
fn count<const N: usize>(_a: [String; N]) usize { return N; }
fn main() i32 {
    let e: [i32; 0] = [];
    let s = S { a: [], b: 1 };
    let ps: *const [u32; 0] = &s.a;
    let q = unsafe (ps + 1);
    let mut a = Array::<u64, 0>::new();
    a.reverse();
    let h = H { a: [], n: 2 };
    let es: [String; 0] = [];
    let nested: [[String; 0]; 3] = [[], [], []];
    let mut v = Vector::<H>::new();
    v.push(H { a: [], n: 5 });
    let k = count(es) as i32 + count([String::from_str("x")]) as i32 + sizeof(nested) as i32;
    return sum(e) + s.b as i32 - 1 + (q != ps) as i32 + h.n - 2 + v.len() as i32 - 1 + k - 1;
}
)",
    );
    assert(p.compile("main.spc").ok());
    assert(p.cc_build("-pedantic-errors -Wtype-limits ").ok());
    assert(p.run_bin_env("SC_LEAK_CHECK=fatal ").ok());
}

// A comparison the range of an operand's C type decides is its constant: range patterns at both
// extremes of every width, unsigned and const-generic bounds at zero and at the type's maximum in
// either operand order, hex bounds, widening casts, a folded `~0usize`, the isize and i64 limits and
// constant C expressions (a shift, a mask, a truncating cast) at a limit. The emitted C compiles
// under the harness C compiler with -Wall -Wextra -Wtype-limits -pedantic-errors (gcc rejects an
// always-true `x >= 0` there), compile time and run time agree, and an operand with an effect
// (a call) still runs.
const LIMIT_CMPS: str = M"(const LO: i8 = -128;
static mut CALLS: i32 = 0;
fn bump() u32 {
    unsafe CALLS += 1;
    return 7;
}
fn p8(x: i8) i32 { return switch x { -128.. => 1, _ => 3, }; }
fn p8b(x: i8) i32 { return switch x { -128..=-1 => 1, 0..=127 => 2, _ => 3, }; }
fn p16(x: i16) i32 { return switch x { -32768..0 => 1, 0..=32767 => 2, _ => 3, }; }
fn p32(x: i32) i32 { return switch x { -2147483648..0 => 1, 0..=2147483647 => 2, _ => 3, }; }
fn p64(x: i64) i32 { return switch x { -9223372036854775808..0 => 1, 0..=9223372036854775807 => 2, _ => 3, }; }
fn pis(x: isize) i32 { return switch x { -9223372036854775808..0 => 1, 0.. => 2, _ => 3, }; }
fn pu8(x: u8) i32 { return switch x { 0..=9 => 1, 10..=255 => 2, _ => 3, }; }
fn pu16(x: u16) i32 { return switch x { 0..10 => 1, 10..=65535 => 2, _ => 3, }; }
fn pu32(x: u32) i32 { return switch x { 0..10 => 1, 10..=4294967295 => 2, _ => 3, }; }
fn pu64(x: u64) i32 { return switch x { 0..10 => 1, 10..=18446744073709551615 => 2, _ => 3, }; }
fn pus(x: usize) i32 { return switch x { 0..10 => 1, 10.. => 2, _ => 3, }; }
fn pch(x: char) i32 { return switch x { '\0'..='a' => 1, 'b'..='\xff' => 2, _ => 3, }; }
fn pref(x: &u8) i32 {
    if let 0..=255 = x {
        return 1;
    }
    return 0;
}
fn cmps<const N: usize>(i: usize) i32 {
    return (i < N) as i32 + (i <= N) as i32 * 2 + (i > N) as i32 * 4 + (i >= N) as i32 * 8 + (N > i) as i32 * 16 + (N <= i) as i32 * 32 + (i == N) as i32 * 64 + (N != i) as i32 * 128;
}
fn top<const M: u8>(x: u8) i32 {
    assert(x <= M);
    return (x > M) as i32 + (M >= x) as i32 * 2 + (x != M) as i32 * 4;
}
fn low<const L: i8>(x: i8) i32 {
    assert(x >= L);
    return (x < L) as i32 + (L <= x) as i32 * 2;
}
fn hex(b: u8) i32 {
    return (b >= 0xC0) as i32 + (b <= 0xDF) as i32 * 2 + (b < 0x80u8) as i32 * 4;
}
fn wide(a: u8, b: u32, c: u64) i32 {
    return ((a as i32) < 300) as i32 + ((b as u64) <= 4294967295) as i32 * 2 + ((a as u16) >= 0) as i32 * 4 + (c <= usize::MAX as u64) as i32 * 8;
}
fn lims(x: isize, y: i64, u: usize, b: u8) i32 {
    let named = (x <= isize::MAX) as i32 + (x >= isize::MIN) as i32 * 2 + (y >= i64::MIN) as i32 * 4 + (i64::MIN < y) as i32 * 8;
    let top = (x <= (~0usize >> 1) as isize) as i32 * 16 + ((~0usize >> 1) as isize >= x) as i32 * 32;
    return named + top + (b <= (~0u32) as u8) as i32 * 64 + (u <= (~0usize | 0)) as i32 * 128 + (b > (0xFFFFu32 & 0xFF) as u8) as i32 * 256;
}
fn loops<const N: usize>(a: [i32; N]) i32 {
    let mut s = 0;
    for x in a {
        s += x;
    }
    let mut i: usize = 0;
    while i < N {
        i += 1;
    }
    return s + i as i32;
}
static_assert(p8(-128) == 1 && p8b(-128) == 1 && p8b(127) == 2 && p16(-32768) == 1 && p16(32767) == 2);
static_assert(p32(-2147483648) == 1 && p64(-9223372036854775808) == 1 && p64(9223372036854775807) == 2);
static_assert(pu8(255) == 2 && pu16(65535) == 2 && pu32(4294967295) == 2 && pu64(18446744073709551615) == 2);
static_assert(pus(18446744073709551615) == 2 && pch('\xff') == 2 && pref(&255) == 1);
static_assert(cmps::<0>(0) == 106 && cmps::<0>(5) == 172 && cmps::<18446744073709551615>(5) == 147);
static_assert(top::<255>(255) == 2 && top::<255>(3) == 6 && low::<LO>(-128) == 2 && low::<LO>(5) == 2);
static_assert(hex(0xC5) == 3 && hex(0x10) == 6 && wide(200, 9, 1) == 15);
static_assert(lims(3, -4, 5, 7) == 255 && lims(isize::MIN, i64::MIN, 0, 255) == 247);
fn main() i32 {
    let z: [i32; 0] = [];
    let r = p8(-128) + p8b(-1) + p16(-32768) + p32(-2147483648) + p64(-9223372036854775808) + pis(-3);
    let u = pu8(255) + pu16(65535) + pu32(4294967295) + pu64(18446744073709551615) + pus(0) + pch('\xff') + pref(&0);
    let c = cmps::<0>(0) + cmps::<0>(5) + cmps::<18446744073709551615>(5);
    let t = top::<255>(255) + top::<255>(3) + low::<LO>(-128) + low::<LO>(5);
    let h = hex(0xC5) + hex(0x10) + wide(200, 9, 1) + loops(z) + loops([1, 2]);
    let e = (bump() >= 0) as i32 + (0 > bump()) as i32 + unsafe CALLS;
    let l = lims(3, -4, 5, 7) + lims(isize::MIN, i64::MIN, 0, 255);
    print("{} {} {} {} {} {} {}\n", r, u, c, t, h, e, l);
    return 0;
}
)";

@test
fn type_limit_comparisons_emit_valid_c() {
    if !cli::has_cc() {
        return; // the C compiler builds it
    }
    let p = cli::proj_new();
    p.mkfile("main.spc", LIMIT_CMPS);
    assert(p.compile("main.spc").ok());
    assert(p.cc_build("-pedantic-errors -Wtype-limits ").ok());
    let r = p.run_bin_env("SC_LEAK_CHECK=fatal ");
    assert(r.ok() && r.out_shows("6 12 425 12 29 3 502\n"));
}

// A program whose `@X@` markers long_string_constants_emit_valid_c replaces with long string bodies.
const LONG_STRS: str = M"(import string as cstring;
const CP: str = "@P@";
const CM: str = M"(@M@)";
const CA: [str; 2] = ["@P@", "y"];
const CS: [str; 2] = ["\u{e9}\x41\t", M[]"(a<b)"];
fn rep(unit: str, n: usize) String {
    let mut s = String::new();
    for _ in 0..n {
        s.push_str(unit);
    }
    return s;
}
fn main() i32 {
    let p = rep("ab\x41\u{e9}\n\"\\", 600);
    let m = rep(M"(x(y)"z\n)", 700);
    let mut fe = rep("{a}", 1400);
    fe.push_str("7");
    let s: str = "@P@";
    let t = M"(@M@)";
    let bs: []u8 = b"@B@";
    let cp: *const u8 = "@P@";
    let n = unsafe cstring::strlen("@P@");
    let f = format("@F@{}", 7);
    let e: str = "@A@";
    let e1: str = "@A@a";
    let mut okb = bs.len() == 4200;
    for i in 0..bs.len() {
        okb = okb && bs[i] == if i % 2 == 0 {
            b'q'
        } else {
            0xff
        };
    }
    let okp = unsafe cstring::strlen(cp as *const char) == 4800 && unsafe *(cp + 3) == 0xc3;
    assert(s == "@P@");
    assert(t == M"(@M@)", "long matchertext");
    assert_eq(e1.len(), "@A@a".len());
    print("{} {} {} {} {} ", CP == p.as_str(), CM == m.as_str(), CA[0] == p.as_str(), s == p.as_str(), t == m.as_str());
    print("{} {} {} {} ", okb, okp, n == 4800, f.as_str() == fe.as_str());
    print("{} {} ", CS[0] == "\u{e9}\x41\t" && CS[0].len() == 4, CS[1] == "a<b" && M[]"(a<b)" == "a<b");
    print("{} {} {}\n", s.len() + t.len() + bs.len(), e.len(), e1.len());
    print("@F@|{}\n", CA[1]);
    return 0;
}
)";

// C11 guarantees string literals of 4095 bytes only (-pedantic-errors rejects a longer one): a string
// constant past that length spells as a static array of its bytes, with the length and the
// terminating 0 a literal has. Plain (with escapes), matchertext and byte strings, file-scope
// constants and a constant array element, `str` views, C-string pointers and format segments of a
// long string all compile under -pedantic-errors and hold their exact bytes; 4095 bytes stay a
// literal. An assertion message spells at most 1000 bytes of an expression's source. Short
// file-scope constants decode their escapes and matchertext delimiter chains like body constants.
@test
fn long_string_constants_emit_valid_c() {
    if !cli::has_cc() {
        return; // the C compiler builds it
    }
    // Each marker's unit source text, repeated past 4095 decoded bytes.
    let mut big = String::new();
    rep(&mut big, M"(ab\x41\u{e9}\n\"\\)", 600);
    let mut bigm = String::new();
    rep(&mut bigm, M"(x(y)"z\n)", 700);
    let mut bytes = String::new();
    rep(&mut bytes, M"(q\xff)", 2100);
    let mut bigf = String::new();
    rep(&mut bigf, "{{a}}", 1400);
    let mut a4095 = String::new();
    rep(&mut a4095, "a", 4095);
    let src = String::from_str(LONG_STRS).replace("@P@", &big).replace("@M@", &bigm).replace("@B@", &bytes).replace(
        "@F@",
        &bigf,
    ).replace("@A@", &a4095);
    let p = cli::proj_new();
    p.mkfile("main.spc", &src);
    assert(p.compile("main.spc").ok());
    assert(p.gen_has("main.c", "sizeof(\"aaa") && p.gen_has("main.c", "static const uint8_t __sc_lit"));
    assert(p.cc_build("-pedantic-errors ").ok());
    let r = p.run_bin_env("SC_LEAK_CHECK=fatal ");
    let mut out = String::from_str("true true true true true true true true true true true 14600 4095 4096\n");
    rep(&mut out, "{a}", 1400);
    out.push_str("|y\n");
    assert(r.ok() && r.out_shows(&out));
}

fn rep(dst: &mut String, unit: str, n: usize) {
    for _ in 0..n {
        dst.push_str(unit);
    }
}

// C11 has no `0o` or `0b` integer prefix (gcc 13 rejects `0o`, -pedantic both): octal and binary
// literals reach C in hex with the same value, underscores and u64::MAX included.
@test
fn octal_and_binary_literals_emit_c11() {
    if !cli::has_cc() {
        return; // the C compiler builds it
    }
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        "fn main() i32 {\n    let a: u32 = 0o1_7;\n    let b: u32 = 0b101;\n    let c: u64 = 0o1777777777777777777777;\n    let d: u64 = 0b1111_1111;\n    return (a + b + (c - 18446744073709551615) as u32 + d as u32 - 275) as i32;\n}\n",
    );
    assert(p.compile("main.spc").ok());
    assert(p.gen_has("main.c", "0xf") && p.gen_has("main.c", "0xffffffffffffffff"), "hex spellings");
    assert(!p.gen_has("main.c", "0o") && !p.gen_has("main.c", "0b1"), "no C2y prefix survives");
    assert(p.cc_build("-pedantic-errors ").ok());
    assert(p.run_bin_env("SC_LEAK_CHECK=fatal ").ok());
}

// A constant shift count or divisor is read by its value, whatever its spelling: a hex count past the
// width is an error at the operation, a run-time count past it reaches the checked helper (C leaves
// `x >> 64` undefined) and traps, and a hex divisor stays a C operator.
@test
fn hex_shift_counts_reach_the_checked_helper() {
    if !cli::has_cc() {
        return; // the C compiler builds it
    }
    let p = cli::proj_new();
    p.mkfile("hex.spc", "fn f(x: u64) u64 {\n    return x >> 0x40;\n}\nfn main() i32 {\n    return f(1) as i32;\n}\n");
    p.expect_fail("hex.spc", "error: this operation is undefined behavior when executed: shift out of range\n--> ");
    p.mkfile(
        "main.spc",
        "static mut K: u64 = 200;\n@noinline\nfn f(x: u64, n: u64) u64 {\n    return x / 0x10 + (x >> n);\n}\nfn main() i32 {\n    print(\"{}\\n\", f(unsafe K, unsafe K - 0x88));\n    return 0;\n}\n",
    );
    assert(p.compile("main.spc").ok());
    assert(p.gen_has("main.c", "__sc_shr_u64(x, n)") && p.gen_has("main.c", "(x / 0x10ULL)"));
    assert(p.cc_build("-pedantic-errors ").ok());
    let r = p.run_bin_env("");
    assert(r.exit != 0 && r.out_shows("attempt to shift right with overflow"));
}

// An inlined call that passes one integer for two parameters compares it with itself: the comparison
// folds where it is spelled, so C never sees `x > x` (a -Wtautological-compare warning).
@test
fn inlined_self_comparison_folds() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"main.spc\"\n");
    p.mkfile(
        "main.spc",
        "@noinline\nfn tail(s: str, end: usize) str {\n    return s.slice(end, end);\n}\nfn main() i32 {\n    return tail(\"abc\", 2).len() as i32;\n}\n",
    );
    assert(cli::superc_in(p.dir(), "build --profile=release --emit-c").ok());
    let c = loader::read_file(format("{}/build/release/raw/main.c", p.dir()).as_str()).unwrap();
    assert(!c.as_str().contains("(end > end)") && c.as_str().contains("((void)(end), false)"));
}

// A single-file build takes every option of its profile: the release profile strips the binary, at
// the link or with `strip` after it, as a manifest build does.
@test
fn a_single_file_release_build_is_stripped() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        "@noinline\nfn zz_strip_probe_fn(x: i32) i32 {\n    return x * 3 + 1;\n}\nfn main(args: Vector<str>) i32 {\n    return zz_strip_probe_fn(args.len() as i32) - 4;\n}\n",
    );
    let root = p.dir();
    let r = cli::superc_in(root, "build --profile=release main.spc -o bin");
    assert(r.ok(), "the program builds at the release profile");
    assert_eq(p.run_bin(), 0);
    let bin = loader::read_file(format("{}/bin{}", root, unsafe str::from_cstr(cli::binext())).as_str()).unwrap();
    assert(!bin.as_str().contains("zz_strip_probe_fn"), "the binary holds no symbol names");
}

// A `&mut` parameter is exclusive for the call, so its C parameter is `restrict`; a `&` one is not. The
// success test of `?` reaches C as a likely branch, at run time and in constant evaluation alike.
@test
fn mut_refs_restrict_and_question_success_is_likely() {
    if !cli::has_cc() {
        return; // the C compiler builds it
    }
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        "@noinline\nfn bump(n: &mut i32, by: &i32) { *n = *n + *by; }\nconst fn half(x: i32) Option<i32> {\n    if x % 2 == 0 {\n        return Option::<i32>::Some(x / 2);\n    }\n    return Option::<i32>::None;\n}\nconst fn quarter(x: i32) Option<i32> {\n    let h = half(x)?;\n    return half(h);\n}\nconst Q: i32 = quarter(8).unwrap_or(0);\nfn main() i32 {\n    let mut n = 1;\n    let k = 2;\n    bump(&mut n, &k);\n    return switch quarter(4 * n) {\n        Some(q) => q - 3 + Q - 2,\n        None => 1,\n    };\n}\n",
    );
    assert(p.compile("main.spc").ok());
    assert(p.gen_has("main.c", "int32_t *restrict n, const int32_t *by"), "only the &mut parameter is restrict");
    assert(p.gen_has("main.c", "__builtin_expect("), "the success test of `?` is likely");
    assert(p.cc_build("-pedantic-errors ").ok());
    assert(p.run_bin_env("SC_LEAK_CHECK=fatal ").ok());
}

// A `[]mut T` parameter is exclusive for the call like a `&mut`: `f__r` receives it as a `restrict`
// element pointer and a length, every direct call splits the view, and `f` keeps the struct ABI for
// function values and `@export`. Recursion, methods, generics and a call result argument agree.
const SPLIT_VIEWS: str = M"(fn axpy(y: []mut f64, x: []f64, a: f64) {
    for i in 0..y.len() {
        y.set(i, *y.at(i) + a * *x.at(i));
    }
}
fn fill<T: Copy>(d: []mut T, v: T) {
    for i in 0..d.len() {
        d.set(i, v);
    }
}
struct Acc { pub n: i64 }
extend Acc {
    fn take(self: &mut Acc, d: []mut i64) {
        for i in 0..d.len() {
            self.n += *d.at(i);
            d.set(i, 0);
        }
    }
}
fn rec(d: []mut i32, k: usize) i32 {
    if k == 0 {
        return *d.at(0);
    }
    d.set(0, *d.at(0) + 1);
    // Not a tail call (the addition runs after it), so the recursive call stays a call.
    let v = rec(d, k - 1);
    return v + 0;
}
fn pick(x: []mut i32) []mut i32 {
    return x;
}
@export("sc_scale")
fn scale(d: []mut f32, s: f32) {
    for i in 0..d.len() {
        d.set(i, *d.at(i) * s);
    }
}
fn main(args: Vector<str>) i32 {
    let mut y: [f64; 8] = [1.0; 8];
    let x: [f64; 8] = [2.0; 8];
    axpy(y, x, args.len() as f64);
    let mut a: [i64; 4] = [0; 4];
    fill(a, 3i64);
    let mut acc = Acc { n: 0 };
    acc.take(a);
    let mut r: [i32; 2] = [0; 2];
    let v = rec(pick(r), 5);
    let fp = rec;
    let w = fp(r, 2);
    let mut f: [f32; 3] = [1.0; 3];
    scale(f, 2.0);
    return (y[7] as i64 + acc.n + v as i64 + w as i64 + f[0] as i64 + a[0]) as i32 - 29;
}
)";

@test
fn mut_views_split_into_restrict_pointers() {
    if !cli::has_cc() {
        return; // the C compiler builds it
    }
    let p = cli::proj_new();
    p.mkfile("main.spc", SPLIT_VIEWS);
    assert(p.compile("main.spc").ok(), "the program compiles");
    assert(p.gen_has("main.c", "void axpy__r(double *restrict __sc_sp"), "the definition splits the view");
    assert(
        p.gen_has("main.c", "void axpy(SliceMut__f64 __sc_a0, Slice__f64 __sc_a1, double __sc_a2) {"),
        "the entry keeps the struct ABI",
    );
    assert(
        p.gen_has("main.c", "void (sc_scale)(SliceMut__f32 __sc_a0, float __sc_a1) {"),
        "an export keeps the struct ABI",
    );
    assert(p.gen_has("main.c", "rec__r(d.ptr, d.len, "), "a direct call passes the pointer and the length");
    assert(p.cc_build("-pedantic-errors ").ok(), "the emitted C compiles under -pedantic-errors");
    assert(p.run_bin_env("SC_LEAK_CHECK=fatal ").ok(), "the program runs clean");
}

// A literal pattern and both ends of a range pattern take the matched value's type, read through a
// reference, at every width: the emitted C spells each in that type (a u64 bound past i64::MAX is no
// signed literal) and compiles under -Werror, and compile time and run time agree. A literal the type
// cannot hold is an error.
const PAT_LITS: str = M"(fn wide(x: u64) i32 {
    return switch x {
        9223372036854775808..=18446744073709551613 => 1,
        18446744073709551614 => 2,
        18446744073709551615 => 3,
        _ => 4,
    };
}
fn narrow(a: u8, b: u16, c: u32, d: usize) i32 {
    return switch (a, b, c, d) {
        (200..=254, 60000..65535, 4000000000..=4294967294, 18446744073709551615) => 1,
        (7, 9, 11, 13) => 2,
        _ => 3,
    };
}
fn signed(a: i8, b: i16, c: i32, d: i64) i32 {
    return switch (a, b, c, d) {
        (-127..=-100, -32767..-30000, -2147483647..=-2000000000, -9223372036854775807..=-9000000000000000000) => 1,
        (-7, 9, -11, 13) => 2,
        _ => 3,
    };
}
fn by_ref(x: &u64) i32 {
    if let 9223372036854775809..=18446744073709551615 = x {
        return 1;
    }
    return 0;
}
static_assert(wide(9223372036854775808) == 1 && wide(18446744073709551614) == 2 && wide(18446744073709551615) == 3);
static_assert(wide(5) == 4 && by_ref(&18446744073709551615) == 1 && by_ref(&9223372036854775808) == 0);
static_assert(narrow(254, 65534, 4294967294, 18446744073709551615) == 1 && narrow(7, 9, 11, 13) == 2);
static_assert(signed(-127, -32767, -2147483647, -9223372036854775807) == 1 && signed(-7, 9, -11, 13) == 2);
static_assert(signed(-128, -30000, -2000000000, -9000000000000000000) == 3);
static mut TOP: u64 = 18446744073709551615;
fn main() i32 {
    let t = unsafe TOP;
    let n: usize = 18446744073709551615;
    print("{} {} {} {} ", wide(t), wide(t - 1), wide(t / 2 + 1), wide(t / 2));
    print("{} {} {}\n", by_ref(&t), narrow(254, 65534, 4294967294, n), signed(-100, -30001, -2000000000, -9000000000000000000));
    return 0;
}
)";

@test
fn pattern_literals_take_the_scrutinee_type() {
    if !cli::has_cc() {
        return; // the C compiler builds it
    }
    let p = cli::proj_new();
    p.mkfile("main.spc", PAT_LITS);
    assert(p.compile("main.spc").ok(), "the program compiles");
    assert(p.cc_build("-pedantic-errors ").ok(), "the emitted C compiles under -pedantic-errors");
    let r = p.run_bin_env("");
    assert(r.ok(), "the program runs clean");
    assert(r.out_shows("3 2 1 4 1 1 1"), "each pattern matches in its type");
    h::expect_err_msg(
        "a range bound out of range",
        "fn f(x: u8) i32 {\n    return switch x {\n        0..=300 => 1,\n        _ => 0,\n    };\n}\n",
        "error: integer literal is out of range for 'u8'",
    );
    h::expect_err_msg(
        "a literal out of range through a reference",
        "fn f(x: &i8) i32 {\n    if let -129 = x {\n        return 1;\n    }\n    return 0;\n}\n",
        "error: integer literal is out of range for 'i8'",
    );
    h::expect_err_msg(
        "a negative literal of an unsigned type",
        "fn f(x: u32) i32 {\n    return switch x {\n        -1 => 1,\n        _ => 0,\n    };\n}\n",
        "error: cannot apply unary operator '-' to type 'u32'",
    );
    h::expect_err_msg(
        "a string literal of an integer",
        "fn f(x: i32) i32 {\n    return switch x {\n        \"a\" => 1,\n        _ => 0,\n    };\n}\n",
        "error: mismatched types: expected 'i32', found 'str'",
    );
}

// Eager emission must stay warning-clean under -Wunused-function: generic methods, inherited defaults and
// private functions may be omitted or explicitly marked unused.
@test
fn warning_clean_unused_emission() {
    if !cli::has_cc() {
        return; // the C compiler builds it
    }
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(extern "C" { fn exit(code: i32) void; }
fn unused_private() i32 { return 99; }
interface I { fn value(self: &Self) i32; fn unused_default(self: &Self) i32 { return 123; } }
struct S { pub x: i32 }
extend S as I { fn value(self: &Self) i32 { return self.x; } }
struct Wrap<T> { pub v: T }
extend<T: Copy> Wrap<T> {
  fn get(self: &Self) T { return self.v; }
  fn unused_method(self: &Self) T { return self.v; }
}
fn main() i32 { let s = S { x: 20 }; let w = Wrap::<i32> { v: 22 }; unsafe exit(s.value() + w.get()); return 0; }
)",
    );
    let r = p.compile("main.spc");
    assert(r.ok(), "the program compiles");
    let cc = p.cc_build("");
    assert(cc.ok(), "the emitted C compiles and links");
    assert_eq(p.run_bin(), 42);
}

// usize/isize literal ranges follow the SELECTED target's pointer width, not the host's: a 64-bit
// usize literal is legal for 64-bit targets and rejected for wasm32.
@test
fn usize_literal_range_follows_target() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(fn main() i32 {
    let sentinel: usize = 0xFFFFFFFFFFFFFFFFusize;
    let big: usize = 4294967296;
    return ((sentinel & 1) + (big & 1) - 1) as i32;
}
)",
    );
    let r = p.compile("main.spc");
    assert(r.ok(), "a 64-bit host target accepts usize MAX literals");
    let r2 = p.compile_flags("--target=wasm", "main.spc");
    assert(r2.exit != 0, "wasm32 rejects 64-bit usize literals");
    assert(r2.out_has("does not fit in its suffixed type"), "the suffixed literal names its diagnostic");
    assert(r2.out_has("out of range"), "the expected-type literal names its diagnostic");
}

// Compile-time evaluation wraps usize/isize at the SELECTED target's pointer width, as the emitted C
// does: on wasm32, 0.wrapping_sub(1) is 2^32 - 1 and a zero usize has 32 trailing zeros.
@test
fn usize_const_eval_follows_target() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(const fn m1() usize {
    let z: usize = 0;
    return z.wrapping_sub(1);
}
const W: u64 = sizeof(usize) as u64 * 8;
static_assert(m1() as u64 == (1u64 << W - 1) - 1 + (1u64 << W - 1), "usize wraps at the target width");
static_assert(-1 as isize as usize == m1(), "isize converts at the target width");
static_assert(m1().count_ones() as u64 == W && (0 as usize).trailing_zeros() as u64 == W, "bit counts");
fn main() i32 {
    return 0;
}
)",
    );
    assert(p.compile("main.spc").ok(), "the host target");
    assert(p.compile_flags("--target=wasm", "main.spc").exit == 0, "wasm32");
}

// A `@platform`-gated @test exists only for the targets it names: on every other target the item is
// filtered out, so the runner must not register it (else it calls a function the emitter never wrote).
// Two tests gated to disjoint platform sets: exactly one exists on any host.
@test
fn platform_gates_tests() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(@test
fn always() {
    assert(1 == 1);
}

@platform(windows)
@test
fn only_windows() {
    assert(1 == 1);
}

@platform(macos | linux)
@test
fn only_posix() {
    assert(1 == 1);
}

fn main() i32 {
    return 0;
}
)",
    );
    let r = p.test_file("--quiet", "main.spc", "");
    assert(r.ok(), "the gated-out test is not registered");
    assert(r.out_has("running 2 tests"), "one gated test exists on this host, the other does not");
    assert(r.out_has("2 passed, 0 failed"), "tally");
}

@test
fn platform_gates_ext_c() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(@platform(windows)
@link("scrt_win_only_lib")
extern "C" "scrt_no_such_header.h" {
    pub fn scrt_win_only() i32;
}

@link("m")
extern "C" {
    fn scrt_needs_m() f64;
}

fn main() i32 {
    return 0;
}
)",
    );
    // Builds on the host even though the windows block names a header that does not exist: it is gated out.
    let r = p.compile("main.spc");
    assert(r.ok());
    // The always-on link is present; the windows-only one only when windows is what we are building for.
    assert(p.gen_has("__ldflags", "-lm"), "ungated @link lands in __ldflags");
    if cli::on_windows() {
        assert(p.gen_has("__ldflags", "scrt_win_only_lib"), "the windows @link is kept on windows");
    } else {
        assert(!p.gen_has("__ldflags", "scrt_win_only_lib"), "windows @link is filtered out on the host");
    }
}

// A minimumNumber and maximumNumber loop (`x < lo || x == lo && x.is_sign_negative()`), which the release
// build vectorizes (`lir::loops` `num_red`), over NaNs (quiet and signaling), zeros of both signs and 0.25:
// a signaling NaN lane skips as a quiet one, and -0 stays below +0, as the scalar steps give.
@test
fn a_minimum_number_loop_skips_signaling_nans_in_its_lanes() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        "const fn view<'a, T>(p: *const T, n: usize) []'a T {\n    return unsafe Slice::<T> { ptr: p, len: n };\n}\n\n@noinline\nfn min_max(xp: *const f32, n: usize) (f32, f32) {\n    let mut lo: f32 = 1.0 / 0.0;\n    let mut hi: f32 = -1.0 / 0.0;\n    for x in view(xp, n) {\n        if x < lo || x == lo && x.is_sign_negative() {\n            lo = x;\n        }\n        if x > hi || x == hi && !x.is_sign_negative() {\n            hi = x;\n        }\n    }\n    return (lo, hi);\n}\n\n@noinline\nfn step(x: f32, lo: &mut f32, hi: &mut f32) {\n    if x < *lo || x == *lo && x.is_sign_negative() {\n        *lo = x;\n    }\n    if x > *hi || x == *hi && !x.is_sign_negative() {\n        *hi = x;\n    }\n}\n\nfn main() i32 {\n    let specials: [u32; 6] = [0x7fc00000, 0x7fa00000, 0xffa00000, 0x80000000, 0, 0x3e800000];\n    let mut r: u64 = 12345;\n    let mut bad: i32 = 0;\n    for trial in 0..3000u32 {\n        let n = (trial % 70) as usize;\n        let mut v = Vector::<f32>::new();\n        for _ in 0..n {\n            r = r.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);\n            v.push(f32::from_bits(specials[((r >> 33) % 6) as usize]));\n        }\n        let (a, b) = min_max(v.as_ptr(), n);\n        let mut lo: f32 = 1.0 / 0.0;\n        let mut hi: f32 = -1.0 / 0.0;\n        for k in 0..n {\n            step(v[k], &mut lo, &mut hi);\n        }\n        if a.to_bits() != lo.to_bits() || b.to_bits() != hi.to_bits() {\n            bad += 1;\n        }\n    }\n    return bad.min(100);\n}\n",
    );
    assert(cli::superc_in(p.dir(), "build --profile=release main.spc -o bin").ok(), "the build");
    assert_eq(p.run_bin(), 0);
}

// Sums into an array by the counter modulo its length (12 and 16 elements, the array filled by its
// initial value), which the release build carries in registers (`lir::loops` `carry`: 3 and 4 vectors),
// and a choice by a mask's bits in a loop, whose lane mask the build makes once (`lir::opt`
// `bits_lanes`): every length and every mask give what the scalar steps give.
@test
fn modulo_sums_and_choices_by_bits_run_as_their_scalar_steps() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::simd;

const fn view<'a, T>(p: *const T, n: usize) []'a T {
    return unsafe Slice::<T> { ptr: p, len: n };
}

@noinline
fn mod12(wp: *const i32, n: usize) i32 {
    let w = view(wp, n);
    let mut l: [i32; 12] = [0; 12];
    for i in 0..n {
        l[i % 12] += w[i];
    }
    let mut s: i32 = 0;
    for k in 0..12usize {
        s = s.wrapping_mul(31).wrapping_add(l[k]);
    }
    return s;
}

@noinline
fn ref12(wp: *const i32, n: usize) i32 {
    let w = view(wp, n);
    let mut l: [i32; 12] = [0; 12];
    let mut j: usize = 0;
    for i in 0..n {
        l[j] += w[i];
        j += 1;
        if j == 12 {
            j = 0;
        }
    }
    let mut s: i32 = 0;
    for k in 0..12usize {
        s = s.wrapping_mul(31).wrapping_add(l[k]);
    }
    return s;
}

@noinline
fn mod16(wp: *const i32, n: usize) i32 {
    let w = view(wp, n);
    let mut l: [i32; 16] = [0; 16];
    for i in 0..n {
        l[i % 16] += w[i];
    }
    let mut s: i32 = 0;
    for k in 0..16usize {
        s = s.wrapping_mul(31).wrapping_add(l[k]);
    }
    return s;
}

@noinline
fn ref16(wp: *const i32, n: usize) i32 {
    let w = view(wp, n);
    let mut l: [i32; 16] = [0; 16];
    let mut j: usize = 0;
    for i in 0..n {
        l[j] += w[i];
        j += 1;
        if j == 16 {
            j = 0;
        }
    }
    let mut s: i32 = 0;
    for k in 0..16usize {
        s = s.wrapping_mul(31).wrapping_add(l[k]);
    }
    return s;
}

@noinline
fn pick(xp: *const f32, yp: *const f32, n: usize, bits: u64) f32 {
    let x = view(xp, n);
    let y = view(yp, n);
    let mk = Mask::<4>::from_bits_truncate(bits);
    let mut acc = Simd::<f32, 4>::splat(0.0);
    let mut i: usize = 0;
    while i + 4 <= n {
        acc = acc + mk.choose(simd::load::<f32, 4>(x, i), simd::load::<f32, 4>(y, i));
        i += 4;
    }
    return simd::reduce_add_tree(acc);
}

@noinline
fn pick_ref(xp: *const f32, yp: *const f32, n: usize, bits: u64) f32 {
    let x = view(xp, n);
    let y = view(yp, n);
    let mut s: f32 = 0.0;
    for i in 0..n - n % 4 {
        if (bits >> (i % 4) as u64 & 1) != 0 {
            s += x[i];
        } else {
            s += y[i];
        }
    }
    return s;
}

fn main() i32 {
    let mut w = Vector::<i32>::new();
    let mut x = Vector::<f32>::new();
    let mut y = Vector::<f32>::new();
    for k in 0..4099usize {
        w.push((k * 7 % 101) as i32 - 50);
        x.push((k % 13) as f32 - 6.0);
        y.push((k % 5) as f32);
    }
    let ns: [usize; 8] = [0, 1, 11, 12, 13, 47, 96, 4099];
    for q in 0..8usize {
        let n = unsafe ns[q];
        if mod12(w.as_ptr(), n) != ref12(w.as_ptr(), n) {
            return 1 + q as i32;
        }
        if mod16(w.as_ptr(), n) != ref16(w.as_ptr(), n) {
            return 11 + q as i32;
        }
    }
    for bits in 0..16u64 {
        if pick(x.as_ptr(), y.as_ptr(), 1024, bits) != pick_ref(x.as_ptr(), y.as_ptr(), 1024, bits) {
            return 30 + bits as i32;
        }
    }
    return 0;
}
)",
    );
    assert(cli::superc_in(p.dir(), "build --profile=release main.spc -o bin").ok(), "the build");
    assert_eq(p.run_bin(), 0);
}

// Vector kernels of a release build give their lanes' values: a minimumNumber and maximumNumber of loaded
// operands and of accumulators (8 and 16 f32 lanes, 4 f64 lanes) over both zeros, infinities and quiet and
// signaling NaNs, against the operation on the encodings, a product and sum of 8 lanes, and the operations a
// level computes with its own entries (float and byte lanes, sums of 8 lanes), against the scalar ones, and
// the lanes a constant mask selects through pointers. On
// x86-64 the run-time copies for the processor's level run (their own registers, `lir::ir::Body.cpu`), then
// the build's own bodies (`SC_SIMD_LEVEL=0`).
@test
fn vector_kernels_run_as_their_lanes_at_every_level() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::simd;
import std::float as fl;

const fn view<'a, T>(p: *const T, n: usize) []'a T {
    return unsafe Slice::<T> { ptr: p, len: n };
}

const fn view_mut<'a, T>(p: *mut T, n: usize) []'a mut T {
    return unsafe SliceMut::<T> { ptr: p, len: n };
}

// The minimumNumber (the maximumNumber when `max`) of encodings `a` and `b`.
fn num32(a: u32, b: u32, max: bool) u32 {
    let an = (a & 0x7FFFFFFF) > 0x7F800000;
    let bn = (b & 0x7FFFFFFF) > 0x7F800000;
    if an && bn {
        return a | 0x00400000;
    }
    if an || bn {
        return if an {
            b
        } else {
            a
        };
    }
    let x = fl::f32_from_bits(a);
    let y = fl::f32_from_bits(b);
    if x == y {
        return if max {
            a & b
        } else {
            a | b
        };
    }
    return if max == (x > y) {
        a
    } else {
        b
    };
}

fn num64(a: u64, b: u64, max: bool) u64 {
    let an = (a & 0x7FFFFFFFFFFFFFFF) > 0x7FF0000000000000;
    let bn = (b & 0x7FFFFFFFFFFFFFFF) > 0x7FF0000000000000;
    if an && bn {
        return a | 0x0008000000000000;
    }
    if an || bn {
        return if an {
            b
        } else {
            a
        };
    }
    let x = fl::f64_from_bits(a);
    let y = fl::f64_from_bits(b);
    if x == y {
        return if max {
            a & b
        } else {
            a | b
        };
    }
    return if max == (x > y) {
        a
    } else {
        b
    };
}

@noinline
fn lanes(ap: *const f32, bp: *const f32, n: usize, op: *mut f32) {
    let a = view(ap, n);
    let b = view(bp, n);
    let o = view_mut(op, 2 * n);
    let mut i: usize = 0;
    while i + 8 <= n {
        let x = simd::load::<f32, 8>(a, i);
        let y = simd::load::<f32, 8>(b, i);
        simd::store(o, i, x.min_num(y));
        simd::store(o, n + i, x.max_num(y));
        i += 8;
    }
}

@noinline
fn lanes64(ap: *const f64, bp: *const f64, n: usize, op: *mut f64) {
    let a = view(ap, n);
    let b = view(bp, n);
    let o = view_mut(op, 2 * n);
    let mut i: usize = 0;
    while i + 4 <= n {
        let x = simd::load::<f64, 4>(a, i);
        let y = simd::load::<f64, 4>(b, i);
        simd::store(o, i, x.min_num(y));
        simd::store(o, n + i, x.max_num(y));
        i += 4;
    }
}

@noinline
fn extremes(xp: *const f32, n: usize, op: *mut f32) {
    let x = view(xp, n);
    let o = view_mut(op, 32);
    let mut lo = Simd::<f32, 16>::splat(1.0 / 0.0);
    let mut hi = Simd::<f32, 16>::splat(-1.0 / 0.0);
    let mut i: usize = 0;
    while i + 16 <= n {
        let v = simd::load::<f32, 16>(x, i);
        lo = lo.min_num(v);
        hi = hi.max_num(v);
        i += 16;
    }
    simd::store(o, 0, lo);
    simd::store(o, 16, hi);
}

@noinline
fn scaled(a: f32, xp: *const f32, yp: *mut f32, n: usize) {
    let x = view(xp, n);
    let y = view_mut(yp, n);
    let av = Simd::<f32, 8>::splat(a);
    let mut i: usize = 0;
    while i + 8 <= n {
        simd::store(y, i, av * simd::load::<f32, 8>(x, i) + simd::load::<f32, 8>(y, i));
        i += 8;
    }
}

// Operations a level may compute with its own entries (the absolute value, the square root, the floor, the
// minimum, the fused product and sum), a selection of them, and a sum by halves of the 8 accumulators.
@noinline
fn rooted(xp: *const f32, n: usize, op: *mut f32) f32 {
    let x = view(xp, n);
    let o = view_mut(op, n);
    let one = Simd::<f32, 8>::splat(1.0);
    let mut acc = Simd::<f32, 8>::splat(0.0);
    let mut i: usize = 0;
    while i + 8 <= n {
        let v = simd::load::<f32, 8>(x, i);
        let r = v.abs().sqrt().floor();
        acc = acc + one.less_than(v).choose(r, v.minimum(r));
        simd::store(o, i, r.fma(v, acc));
        i += 8;
    }
    return simd::reduce_add_tree(acc);
}

fn rooted_ref(xp: *const f32, n: usize, op: *mut f32) f32 {
    let x = view(xp, n);
    let o = view_mut(op, n);
    let mut acc: [f32; 8] = [0.0; 8];
    for i in 0..n - n % 8 {
        let v = x[i];
        let r = v.abs().sqrt().floor();
        acc[i % 8] = acc[i % 8] + if 1.0 < v {
            r
        } else {
            v.minimum(r)
        };
        o[i] = r.mul_add(v, acc[i % 8]);
    }
    let mut h: usize = 4;
    while h != 0 {
        for j in 0..h {
            acc[j] = acc[j] + acc[j + h];
        }
        h /= 2;
    }
    return acc[0];
}

// Byte lanes over 32 bytes (a saturating sum or the larger byte, by a comparison) and a sum of 8 lanes of
// 4 bytes.
@noinline
fn bytes(ap: *const u8, bp: *const u8, wp: *const u32, n: usize, op: *mut u8) u32 {
    let a = view(ap, n);
    let b = view(bp, n);
    let w = view(wp, n / 4);
    let o = view_mut(op, n);
    let mut acc = Simd::<u32, 8>::splat(0);
    let mut i: usize = 0;
    while i + 32 <= n {
        let x = simd::load::<u8, 32>(a, i);
        let y = simd::load::<u8, 32>(b, i);
        simd::store(o, i, x.less_than(y).choose(x.saturating_add(y), x.max(y)));
        acc = acc.wrapping_add(simd::load::<u32, 8>(w, i / 4));
        i += 32;
    }
    return simd::reduce_add(acc);
}

fn bytes_ref(ap: *const u8, bp: *const u8, wp: *const u32, n: usize, op: *mut u8) u32 {
    let a = view(ap, n);
    let b = view(bp, n);
    let w = view(wp, n / 4);
    let o = view_mut(op, n);
    let mut s: u32 = 0;
    for i in 0..n - n % 32 {
        o[i] = if a[i] < b[i] {
            a[i].saturating_add(b[i])
        } else {
            a[i].max(b[i])
        };
        if i % 4 == 0 {
            s = s.wrapping_add(w[i / 4]);
        }
    }
    return s;
}

// The lanes a constant mask selects, through pointers: each row's first 13 of 16 lanes scaled into rows 16
// apart (the other elements keep their values), and the bytes of a mask with gaps (the lanes it leaves out
// load the fallback and store nothing).
@noinline
fn rows(a: f32, xp: *const f32, yp: *mut f32, n: usize) {
    let av = Simd::<f32, 16>::splat(a);
    let fb = Simd::<f32, 16>::splat(-1.0);
    let row = Mask::<16>::from_bits_truncate(0x1FFF);
    for r in 0..n {
        unsafe simd::store_masked_ptr(yp + r * 16, row, av * simd::load_masked_ptr(xp + r * 13, row, fb));
    }
}

@noinline
fn gaps(xp: *const u8, yp: *mut u8, zp: *mut u8) {
    let m = Mask::<16>::from_bits_truncate(0xB0F6);
    let v = unsafe simd::load_masked_ptr(xp, m, Simd::<u8, 16>::splat(7));
    simd::store(view_mut(zp, 16), 0, v);
    unsafe simd::store_masked_ptr(yp, m, v.wrapping_add(Simd::<u8, 16>::splat(1)));
}

// The first lanes of a vector through a pointer, the fallback's past them: 9 to 15 of 16 f32 lanes, then
// 1 to 3 and 5 to 7 of 8 f64 lanes (every part size of a 16-byte and of a 32-byte register).
@noinline
fn leads(xp: *const f32, zp: *mut f32) {
    let fb = Simd::<f32, 16>::splat(-2.0);
    simd::store(view_mut(unsafe (zp + 0), 16), 0, unsafe simd::load_masked_ptr(xp, Mask::<16>::from_bits_truncate(0x1FF), fb));
    simd::store(view_mut(unsafe (zp + 16), 16), 0, unsafe simd::load_masked_ptr(xp, Mask::<16>::from_bits_truncate(0x3FF), fb));
    simd::store(view_mut(unsafe (zp + 32), 16), 0, unsafe simd::load_masked_ptr(xp, Mask::<16>::from_bits_truncate(0x7FF), fb));
    simd::store(view_mut(unsafe (zp + 48), 16), 0, unsafe simd::load_masked_ptr(xp, Mask::<16>::from_bits_truncate(0xFFF), fb));
    simd::store(view_mut(unsafe (zp + 64), 16), 0, unsafe simd::load_masked_ptr(xp, Mask::<16>::from_bits_truncate(0x1FFF), fb));
    simd::store(view_mut(unsafe (zp + 80), 16), 0, unsafe simd::load_masked_ptr(xp, Mask::<16>::from_bits_truncate(0x3FFF), fb));
    simd::store(view_mut(unsafe (zp + 96), 16), 0, unsafe simd::load_masked_ptr(xp, Mask::<16>::from_bits_truncate(0x7FFF), fb));
}

@noinline
fn leads8(xp: *const f64, zp: *mut f64) {
    let fb = Simd::<f64, 8>::splat(-2.0);
    simd::store(view_mut(unsafe (zp + 0), 8), 0, unsafe simd::load_masked_ptr(xp, Mask::<8>::from_bits_truncate(0x1), fb));
    simd::store(view_mut(unsafe (zp + 8), 8), 0, unsafe simd::load_masked_ptr(xp, Mask::<8>::from_bits_truncate(0x3), fb));
    simd::store(view_mut(unsafe (zp + 16), 8), 0, unsafe simd::load_masked_ptr(xp, Mask::<8>::from_bits_truncate(0x7), fb));
    simd::store(view_mut(unsafe (zp + 24), 8), 0, unsafe simd::load_masked_ptr(xp, Mask::<8>::from_bits_truncate(0x1F), fb));
    simd::store(view_mut(unsafe (zp + 32), 8), 0, unsafe simd::load_masked_ptr(xp, Mask::<8>::from_bits_truncate(0x3F), fb));
    simd::store(view_mut(unsafe (zp + 40), 8), 0, unsafe simd::load_masked_ptr(xp, Mask::<8>::from_bits_truncate(0x7F), fb));
}

fn main() i32 {
    let vals: [u32; 12] = [0x3F800000, 0xBF800000, 0, 0x80000000, 0x7F800000, 0xFF800000, 0x40600000, 1, 0x7FC00000, 0x7F800001, 0xFFC01234, 0x7FA00023];
    let n: usize = 144;
    let mut a = Vector::<f32>::new();
    let mut b = Vector::<f32>::new();
    let mut a8 = Vector::<f64>::new();
    let mut b8 = Vector::<f64>::new();
    for k in 0..n {
        let x = unsafe vals[k % 12];
        let y = unsafe vals[k / 12];
        a.push(fl::f32_from_bits(x));
        b.push(fl::f32_from_bits(y));
        // The same values as f64 encodings: the sign, the exponent's ends and the payload's low bits.
        a8.push(fl::f64_from_bits((x as u64 & 0xFFF00000) << 32 | (x as u64 & 0xFFFFF)));
        b8.push(fl::f64_from_bits((y as u64 & 0xFFF00000) << 32 | (y as u64 & 0xFFFFF)));
    }
    let mut o = Vector::<f32>::new();
    let mut o8 = Vector::<f64>::new();
    for _ in 0..2 * n {
        o.push(0.0);
        o8.push(0.0);
    }
    lanes(a.as_ptr(), b.as_ptr(), n, o.as_mut_ptr());
    lanes64(a8.as_ptr(), b8.as_ptr(), n, o8.as_mut_ptr());
    for k in 0..n {
        let (x, y) = (fl::f32_bits(a[k]), fl::f32_bits(b[k]));
        if fl::f32_bits(o[k]) != num32(x, y, false) || fl::f32_bits(o[n + k]) != num32(x, y, true) {
            return 1;
        }
        let (x8, y8) = (fl::f64_bits(a8[k]), fl::f64_bits(b8[k]));
        if fl::f64_bits(o8[k]) != num64(x8, y8, false) || fl::f64_bits(o8[n + k]) != num64(x8, y8, true) {
            return 2;
        }
    }
    // Accumulators over each length: lane `k` over the elements `k` modulo 16.
    let mut e: [f32; 32] = [0.0; 32];
    for m in [0usize, 16, 32, 96, 144] {
        extremes(b.as_ptr(), m, &mut e[0]);
        for k in 0..16usize {
            let mut lo: u32 = 0x7F800000;
            let mut hi: u32 = 0xFF800000;
            let mut i = k;
            while i < m {
                lo = num32(lo, fl::f32_bits(b[i]), false);
                hi = num32(hi, fl::f32_bits(b[i]), true);
                i += 16;
            }
            if fl::f32_bits(e[k]) != lo || fl::f32_bits(e[16 + k]) != hi {
                return 3;
            }
        }
    }
    let mut x = Vector::<f32>::new();
    let mut y = Vector::<f32>::new();
    for k in 0..64usize {
        x.push((k % 13) as f32 - 6.5);
        y.push((k % 5) as f32 * 0.25);
    }
    scaled(1.5, x.as_ptr(), y.as_mut_ptr(), 64);
    for k in 0..64usize {
        if y[k] != 1.5 * ((k % 13) as f32 - 6.5) + (k % 5) as f32 * 0.25 {
            return 4;
        }
    }
    // Both zeros, fractions below and above 1, negative values.
    let mut r = Vector::<f32>::new();
    let mut ro = Vector::<f32>::new();
    let mut rr = Vector::<f32>::new();
    let mut ba = Vector::<u8>::new();
    let mut bb = Vector::<u8>::new();
    let mut bo = Vector::<u8>::new();
    let mut br = Vector::<u8>::new();
    let mut bw = Vector::<u32>::new();
    for k in 0..136usize {
        r.push(
            if k % 17 == 0 {
                -0.0
            } else if k % 19 == 0 {
                0.0
            } else {
                ((k * 37 % 101) as f32 - 40.0) * 1.37
            },
        );
        ro.push(0.0);
        rr.push(0.0);
        ba.push((k * 91 % 256) as u8);
        bb.push((k * 57 % 256) as u8);
        bo.push(0);
        br.push(0);
        bw.push((k as u32).wrapping_mul(0x9E3779B9));
    }
    for m in [0usize, 8, 24, 136] {
        let a = rooted(r.as_ptr(), m, ro.as_mut_ptr());
        let b = rooted_ref(r.as_ptr(), m, rr.as_mut_ptr());
        if fl::f32_bits(a) != fl::f32_bits(b) {
            return 5;
        }
        for k in 0..m {
            if fl::f32_bits(ro[k]) != fl::f32_bits(rr[k]) {
                return 6;
            }
        }
    }
    for m in [0usize, 32, 96, 136] {
        if bytes(ba.as_ptr(), bb.as_ptr(), bw.as_ptr(), m, bo.as_mut_ptr()) != bytes_ref(
            ba.as_ptr(),
            bb.as_ptr(),
            bw.as_ptr(),
            m,
            br.as_mut_ptr(),
        ) {
            return 7;
        }
        for k in 0..m - m % 32 {
            if bo[k] != br[k] {
                return 8;
            }
        }
    }
    let mut rx = Vector::<f32>::new();
    let mut ry = Vector::<f32>::new();
    for k in 0..64usize {
        rx.push((k * 7 % 23) as f32 - 9.5);
        ry.push(-5.0);
    }
    rows(1.5, rx.as_ptr(), ry.as_mut_ptr(), 4);
    for k in 0..64usize {
        let want = if k % 16 < 13 {
            1.5 * rx[k / 16 * 13 + k % 16]
        } else {
            -5.0
        };
        if ry[k] != want {
            return 9;
        }
    }
    let mut gy: [u8; 16] = [200; 16];
    let mut gz: [u8; 16] = [0; 16];
    gaps(ba.as_ptr(), &mut gy[0], &mut gz[0]);
    for k in 0..16usize {
        let on = (0xB0F6u32 >> k as u32 & 1) != 0;
        if gz[k] != if on {
            ba[k]
        } else {
            7
        } {
            return 10;
        }
        if gy[k] != if on {
            ba[k].wrapping_add(1)
        } else {
            200
        } {
            return 11;
        }
    }
    let mut lx = Vector::<f32>::new();
    let mut lx8 = Vector::<f64>::new();
    let mut lz = Vector::<f32>::new();
    let mut lz8 = Vector::<f64>::new();
    for k in 0..112usize {
        lx.push(k as f32 + 1.0);
        lx8.push(k as f64 + 1.0);
        lz.push(0.0);
        lz8.push(0.0);
    }
    leads(lx.as_ptr(), lz.as_mut_ptr());
    leads8(lx8.as_ptr(), lz8.as_mut_ptr());
    for k in 0..112usize {
        if lz[k] != if k % 16 < 9 + k / 16 {
            lx[k % 16]
        } else {
            -2.0
        } {
            return 12;
        }
    }
    let counts: [usize; 6] = [1, 2, 3, 5, 6, 7];
    for k in 0..48usize {
        if lz8[k] != if k % 8 < counts[k / 8] {
            lx8[k % 8]
        } else {
            -2.0
        } {
            return 13;
        }
    }
    return 0;
}
)",
    );
    assert(cli::superc_in(p.dir(), "build --profile=release main.spc -o bin").ok(), "the build");
    assert_eq(p.run_bin(), 0);
    assert_eq(p.run_bin_env("SC_SIMD_LEVEL=0 ").exit, 0);
}

// A pointer to an array of aggregates names the array's wrapper struct, an array's address converts
// to it as a value, and a pointer to an array spells its element with no qualifier (C11 rejects
// `&a` as a pointer to an array of const elements): the emitted C passes a pedantic C11 compile with
// the most aggressive strict-aliasing diagnostics.
@test
fn array_pointers_are_strict_c() {
    if !cli::has_cc() {
        return; // the C compiler builds it
    }
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(struct Node { pub kids: *mut [Node; 2], pub v: i32 }
struct A { pub bs: *const [B; 2], pub x: i32 }
struct B { pub a: *mut [A; 3], pub y: i32 }
struct F { pub f: fn(*mut [F; 2]) i32, pub v: i32 }
struct P { pub x: i32, pub y: i32 }

fn sum(n: *const Node) i32 {
    let k = unsafe (*n).kids;
    if k == null {
        return unsafe (*n).v;
    }
    return unsafe (*n).v + sum(unsafe &(*k)[0]) + sum(unsafe &(*k)[1]);
}

fn first(p: *mut [F; 2]) i32 {
    return unsafe (*p)[0].v;
}

fn cread(q: *const [i32; 2]) i32 {
    return unsafe (*q)[1];
}

fn total(s: [][P; 2]) i32 {
    let mut t = 0;
    for pr in s {
        t += pr[0].x + pr[1].y;
    }
    return t;
}

fn main() i32 {
    let mut leaves: [Node; 2] = [Node { kids: null, v: 1 }, Node { kids: null, v: 2 }];
    let mut two: [[Node; 2]; 2] = [leaves, leaves];
    let p0: *mut [Node; 2] = &mut two[0];
    let root = Node { kids: &mut leaves, v: 100 };
    let r3 = Node { kids: unsafe (p0 + 1), v: 0 };
    if sum(&root) != 103 || unsafe (*(r3.kids - 1))[1].v != 2 {
        return 1;
    }
    let mut as3: [A; 3] = [A { bs: null, x: 1 }, A { bs: null, x: 2 }, A { bs: null, x: 3 }];
    let bs: [B; 2] = [B { a: &mut as3, y: 5 }, B { a: null, y: 6 }];
    as3[2].bs = &bs;
    if unsafe (*as3[2].bs)[1].y != 6 {
        return 2;
    }
    let mut fs: [F; 2] = [F { f: first, v: 3 }, F { f: first, v: 4 }];
    if (fs[1].f)(&mut fs) != 3 {
        return 3;
    }
    let mut xs: [i32; 2] = [7, 8];
    let cq: *const [i32; 2] = &xs;
    let mq: *mut [i32; 2] = &mut xs;
    if cread(cq) + cread(mq) != 16 {
        return 4;
    }
    let mut v = Vector::<[P; 2]>::new();
    v.push([P { x: 1, y: 2 }, P { x: 3, y: 4 }]);
    v.push([P { x: 5, y: 6 }, P { x: 7, y: 8 }]);
    let grid: [[P; 2]; 2] = [[P { x: 1, y: 1 }, P { x: 2, y: 2 }], [P { x: 3, y: 3 }, P { x: 4, y: 4 }]];
    return total(v[0..2]) + total(grid) - 28;
}
)",
    );
    assert(p.compile("main.spc").ok());
    assert(p.gen_has("__sc_t/Node.h", "Node__a2 *kids;"), "the member points at the wrapper");
    if cli::on_wasm() {
        return;
    }
    assert(p.cc_build("-pedantic-errors -Wstrict-aliasing=1 -fstrict-aliasing -O2 ").ok());
    assert(p.run_bin_env("SC_LEAK_CHECK=fatal ").ok());
}

// A trivial app should not dump the whole std prelude tree (Vector/Map/String not written).
@test
fn prelude_output_is_demand_driven() {
    if !cli::has_cc() {
        return; // the C compiler builds it
    }
    let p = cli::proj_new();
    p.mkfile("main.spc", "extern \"C\" { fn exit(code: i32) void; }\nfn main() i32 { unsafe exit(42); return 0; }\n");
    let r = p.compile("main.spc");
    assert(r.ok(), "the program compiles");
    assert(!p.gen_exists("__std/vector.c"), "trivial output should not emit unused std vector.c");
    assert(!p.gen_exists("__std/map.c"), "trivial output should not emit unused std map.c");
    assert(!p.gen_exists("__std/string.c"), "trivial output should not emit unused std string.c");
    let cc = p.cc_build("");
    assert(cc.ok(), "the emitted C compiles and links");
    assert_eq(p.run_bin(), 42);
}

// A constant argument past a variadic callee's parameters is read as its promoted C type, so it is
// spelled with exactly that type: a folded `i32` or a `u8` is cast to its type (promoting to `int`), a
// `u32` is `unsigned`. The build compiles under -Werror, where a `long long` spelling of an `i32` fails
// -Wformat, and where the i64 minimum spelled as a negated literal is an unsigned literal.
@test
fn variadic_constants_match_their_promoted_type() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/main.spc",
        M"(import stdio;
const fn next(x: i32) i32 { return x + 1; }
const fn triple(x: u8) u8 { return x * 3; }
const fn lo() i64 { return -9223372036854775807i64 - 1; }
fn above(a: i64) i32 { if a > lo() { return 1; } return 0; }
fn main() i32 {
    let _ = unsafe stdio::printf("%d %d %u %d %d %d\n", next(1), 7u8, 4000000000u32, 5, triple(2), above(5));
    return 0;
}
)",
    );
    let root = p.dir();
    let r = cli::superc_in(root, "run");
    assert(r.ok(), "the program runs");
    assert(r.out_shows("2 7 4000000000 5 6 1"), "every constant reads back as its value");
    if !cli::has_cc() {
        return; // the C compiler builds the C tree
    }
    assert(cli::superc_in(root, "build --emit-c").ok(), "the C tree");
    assert(p.cc_build_plain("-Wformat -Werror").ok(), "the C tree compiles under -Werror");
    let c = p.run_bin_env("");
    assert(c.ok() && c.out_shows("2 7 4000000000 5 6 1"), "the C program reads every constant back");
}

// A string literal's pointer (`"text".ptr()`) is the literal itself: C passes `printf` its format as a
// literal, which `-Wformat-security` accepts, and compile-time code reads its bytes.
@test
fn a_literals_pointer_is_the_literal() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/main.spc",
        M"(import stdio;
const FIRST: u8 = unsafe *"xyz".ptr();
fn main() i32 {
    let _ = unsafe stdio::printf("no format arguments\n".ptr() as *const char);
    let _ = unsafe stdio::printf("%d\n".ptr() as *const char, FIRST as i32);
    return 0;
}
)",
    );
    let root = p.dir();
    let r = cli::superc_in(root, "run");
    assert(r.ok() && r.out_shows("no format arguments") && r.out_shows("120"), "the program runs");
    if !cli::has_cc() {
        return; // the C compiler builds the C tree
    }
    assert(cli::superc_in(root, "build --emit-c").ok(), "the C tree");
    assert(p.cc_build_plain("-Wformat -Wformat-security -Werror").ok(), "the C tree compiles under -Werror");
    let c = p.run_bin_env("");
    assert(c.ok() && c.out_shows("no format arguments") && c.out_shows("120"), "the C program prints both lines");
}

// A `UInt<128>` whose width an expression of a generic's parameters gives (`f128`'s significand) is C's
// `unsigned __int128` in its methods' definitions as in their calls (`Mangler::c128_kind`): the C tree
// compiles and computes the native result.
@test
fn a_folded_128_bit_width_is_cs_int128_in_every_signature() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/main.spc",
        M"(import std::float as fl;
fn main() i32 {
    let mut a = fl::f128::from_f64(1.5);
    for i in 0..10u32 {
        a = a * fl::f128::from_f64(3.25) + fl::f128::from_f64(i as f64);
    }
    return (a.sqrt().to_f64() as i32) % 251;
}
)",
    );
    let root = p.dir();
    assert(cli::superc_in(root, "run").exit == 221, "the native program");
    assert(cli::superc_in(root, "run -fno-prove").exit == 221, "the native program without prove");
    if !cli::has_cc() {
        return; // the C compiler builds the C tree
    }
    assert(cli::superc_in(root, "build --emit-c -fno-prove").ok(), "the C tree");
    assert(p.cc_build_plain("").ok(), "the C tree compiles");
    assert(p.run_bin_env("").exit == 221, "the C program computes the native result");
}

// The POSIX bindings (unistd, fcntl, filesystem) declare a BACKING HEADER, and this is what proves they
// need to: none of `<unistd.h>`, `<sys/stat.h>` or `<dirent.h>` is among the standard headers the runtime
// prologue carries, so an unnamed extern block leaves every one of these calls an implicit declaration:
// an error under C99, which is exactly how `unistd` and `filesystem` shipped unusable. Compiled -Werror and
// run: create a directory, open + write + close a file in it, walk it with opendir/readdir, then
// unlink and rmdir.
@test
fn ffi_posix_bindings() {
    if PLATFORM == Platform::Windows || cli::on_wasm() {
        return; // no dirent.h
    }
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import unistd;
import fcntl;
import filesystem;

fn main() i32 {
    let mut dir = String::from_str("sc_ffi_probe_dir");
    let _ = unsafe filesystem::mkdir(dir.cstr(), 493);
    let mut file = String::from_str("sc_ffi_probe_dir/f");
    let fd = unsafe fcntl::open(file.cstr(), fcntl::O_WRONLY | fcntl::O_CREAT | fcntl::O_TRUNC, 420);
    if fd < 0 {
        return 1;
    }
    let mut msg = String::from_str("hello");
    let n = unsafe unistd::write(fd, msg.cstr(), 5);
    let _ = unsafe unistd::close(fd);
    let d = unsafe filesystem::opendir(dir.cstr());
    if d == null {
        return 2;
    }
    let mut entries = 0;
    while unsafe filesystem::readdir(d) != null {
        entries = entries + 1;
    }
    let _ = unsafe filesystem::closedir(d);
    let _ = unsafe filesystem::unlink(file.cstr());
    let _ = unsafe filesystem::rmdir(dir.cstr());
    if n != 5 || entries < 3 || unsafe unistd::getpid() <= 0 {
        return 3;
    }
    return 0;
}
)",
    );
    let r = p.compile("main.spc");
    assert(r.ok());
    assert(p.xhdr_has("#include <unistd.h>"), "the unistd block pulls in its header");
    assert(p.xhdr_has("#include <dirent.h>"), "the filesystem blocks pull in theirs");
    let cc = p.native_build("", "main.spc");
    assert(cc.ok());
    // The program makes its probe directory in its working directory: the scratch project, never the
    // repository. Restore cwd before `p` drops so `--test-no-fork` never stands in a deleted directory.
    let prev_cwd = process::current_dir().unwrap();
    defer {
        let _ = process::set_current_dir(&prev_cwd);
    }
    assert(process::set_current_dir(p.dir()).is_ok(), "into the scratch project");
    let run = p.run_bin_env("SC_LEAK_CHECK=fatal ");
    assert(run.ok());
}

// External C code: a backing header's same-stem `.c` file is no part of the build (C comes prebuilt,
// through `@link`); @link lands in build/__ldflags; removing the block prunes its flag;
@test
fn external_c_sources() {
    if !cli::has_cc() {
        return; // the C compiler builds it
    }
    let p = cli::proj_new();
    p.mkfile("helper.h", "int helper_add(int a, int b);\n");
    p.mkfile("helper.c", "#include \"helper.h\"\nint helper_add(int a, int b) { return a + b; }\n");
    p.mkfile("extra.h", "int extra_mul(int a, int b);\n");
    p.mkfile("extra.c", "#include \"extra.h\"\nint extra_mul(int a, int b) { return a * b; }\n");
    // The block's library has to exist on this platform (mingw ships no libc.a) AND differ from what the
    // driver seeds by itself, or phase two below cannot tell the block's flag from the prelude's: libm is
    // seeded on POSIX only, libc exists on POSIX only, so the two swap roles by target.
    let lib = if cli::on_windows() {
        "m"
    } else {
        "c"
    };
    let mut src = String::from_str("extern \"C\" \"helper.h\" {\n  fn helper_add(a: i32, b: i32) i32;\n}\n@link(\"");
    src.push_str(lib);
    src.push_str(
        "\")\nextern \"C\" \"extra.h\" {\n  fn extra_mul(a: i32, b: i32) i32;\n}\nextern \"C\" { fn exit(code: i32) void; }\nfn main() i32 { unsafe exit(helper_add(20, 22) + extra_mul(2, 3)); return 0; }\n",
    );
    p.mkfile("main.spc", &src);
    let mut flag = String::from_str("-l");
    flag.push_str(lib);
    let r = p.compile("main.spc");
    assert(r.ok(), "the program compiles");
    assert_eq(p.gen_count("__ext"), 0);
    assert(p.gen_has("__ldflags", &flag), "@link lands in build/__ldflags");
    let cc = p.cc_build_with("", "helper.c extra.c");
    assert(cc.ok(), "the emitted C compiles and links");
    assert_eq(p.run_bin(), 48);

    // Drop the extern blocks: the flag they contributed goes. `-lm` stays;
    // the prelude's float methods are emitted into every program, so libm is on every POSIX link line.
    p.mkfile("main.spc", "extern \"C\" { fn exit(code: i32) void; }\nfn main() i32 { unsafe exit(0); return 0; }\n");
    let r2 = p.compile("main.spc");
    assert(r2.ok(), "the program compiles");
    assert(!p.gen_has("__ldflags", &flag), "a dropped extern block takes its link flag with it");
    if !cli::on_windows() {
        assert(p.gen_has("__ldflags", "-lm"), "the prelude's own libm flag stays: every program emits float methods");
    }
}

// Shim prototypes (`sc_` externs) and block-wrapper prototypes live in the forward header, which
// includes no definition header: one whose array declarator has an aggregate element (`[S; 2]`)
// is a declaration of the unit that calls it, after the definition it needs. By-value `S`
// parameters and returns stay (a declaration may name an incomplete type), and so does a pointer to
// an array of `S`, which names the array's wrapper struct. The C side calls the `@export` functions back; the tree compiles
// -Wall -Wextra -Werror. A result pointer to an array of `S` converts at the call (`(void *)`), and a
// local named like that extern, declared before the call, takes another C name.
@test
fn extern_prototypes_see_complete_types() {
    if !cli::has_cc() {
        return; // the C compiler builds it
    }
    let p = cli::proj_new();
    // A header-declared C function that takes `int a[4]` and writes through it: a `[i32; 4]` argument is a
    // value, so the call hands it a copy (also when the function is named as a value), and an array read
    // through `&T`, a `const` object in C, passes.
    p.mkfile("bump.h", "int arr_bump(int a[4]);\n");
    p.mkfile("bump.c", "#include \"bump.h\"\nint arr_bump(int a[4]) { a[0] = 100; return a[0] + a[3]; }\n");
    p.mkfile("side.h", "");
    p.mkfile(
        "side.c",
        M"(#include <stdint.h>
typedef struct S { int32_t a; int32_t b; } S;
S sc_twice(S s);
int32_t sc_arr(S a[2]);
int32_t sc_parr(const S (*p)[2]);
int32_t sc_sum2(const S (*p)[2]) { return (*p)[0].a + (*p)[1].b + sc_parr(p); }
int32_t sc_arrx(S a[2]) { return sc_arr(a) * 10; }
int32_t sc_val(S s) { return sc_twice(s).b + s.a; }
S sc_mk(int32_t a) { S s = { a, a + 1 }; return s; }
S sc_bval(S s) { S r = { s.b, s.a }; return r; }
int32_t sc_bptr(const S (*p)[2]) { return (*p)[1].b * 100; }
static const S sc_pair[2] = { { 7, 8 }, { 9, 10 } };
const S (*sc_rows(void))[2] { return &sc_pair; }
)",
    );
    p.mkfile(
        "main.spc",
        M"(import std::parallel::blocking as blocking;
import std::parallel::runtime as rt;

pub struct S { pub a: i32, pub b: i32 }

// side.c, linked beside the program, brings the definitions the header-less block below declares.
extern "C" "side.h" {}

extern "C" {
    fn sc_sum2(p: *const [S; 2]) i32;
    fn sc_arrx(a: [S; 2]) i32;
    fn sc_val(s: S) i32;
    fn sc_mk(a: i32) S;
    @blocking
    fn sc_bval(s: S) S;
    @blocking
    fn sc_bptr(p: *const [S; 2]) i32;
    fn sc_rows() *const [S; 2];
}

extern "C" "bump.h" {
    fn arr_bump(a: [i32; 4]) i32;
}

pub struct Row { pub l: [i32; 4] }

fn bump_row(r: &Row) i32 {
    return unsafe arr_bump(r.l);
}

fn rows(k: i32) i32 {
    let mut t: i32 = 0;
    {
        let mut sc_rows: i32 = k;
        if k > 2 {
            sc_rows = k * 2;
        }
        t += sc_rows;
    }
    let p = unsafe sc_rows();
    return t + unsafe (*p)[1].a;
}

@export("sc_twice")
pub fn twice(s: S) S {
    return S { a: s.a * 2, b: s.b * 2 };
}

@export("sc_arr")
pub fn arr(a: [S; 2]) i32 {
    return a[0].a + a[1].b;
}

@export("sc_parr")
pub fn parr(p: *const [S; 2]) i32 {
    return unsafe (*p)[1].a;
}

fn main() i32 {
    let v: [S; 2] = [S { a: 1, b: 2 }, S { a: 3, b: 4 }];
    if unsafe sc_sum2(&v) != 8 || unsafe sc_arrx(v) != 50 || unsafe sc_val(v[0]) != 5 {
        return 1;
    }
    if unsafe sc_mk(5).b != 6 || unsafe sc_bval(v[1]).a != 4 || unsafe sc_bptr(&v) != 400 {
        return 2;
    }
    if rows(v[0].a) != 10 {
        return 3;
    }
    let row = Row { l: [1, 2, 3, 4] };
    let mut m: [i32; 4] = [5, 6, 7, 8];
    let bump: fn([i32; 4]) i32 = unsafe arr_bump;
    if bump_row(&row) != 104 || unsafe arr_bump(m) != 108 || bump(m) != 108 || row.l[0] != 1 || m[0] != 5 {
        return 4;
    }
    m[1] = 0;
    // The block wrappers ran on the pool: release it and the runtime.
    let _ = blocking::try_shutdown(5000000000);
    rt::shutdown();
    return 0;
}
)",
    );
    let r = p.compile("main.spc");
    assert(r.ok());
    assert(!p.gen_has("__sc_fwd.h", "sc_arrx("), "an array-of-aggregate shim prototype leaves the forward header");
    assert(p.gen_has("main.c", "int32_t __sc_blk_main__sc_arrx("), "the unit that calls it declares its wrapper");
    assert(
        p.gen_has("__sc_fwd.h", "__sc_blk_main__sc_bptr(const main__S__a2 *a0)"),
        "a block wrapper taking a pointer to an array of S stays",
    );
    assert(p.gen_has("__sc_fwd.h", "sc_val("), "a by-value aggregate parameter stays in the forward header");
    let cc = p.cc_build_with("", "bump.c side.c");
    assert(cc.ok());
    assert_eq(p.run_bin(), 0);
}

// `@unsafe(...)` lists claims about an extern function, in any order: `safe` makes it callable without
// `unsafe`; `const` gives it a body that compile-time evaluation runs while run-time calls go to the C
// symbol. It applies only to a function in an extern block, once, and the compiler rejects the claims it
// can disprove.
@test
fn unsafe_extern_attributes() {
    let p = cli::proj_new();
    p.mkfile(
        "ok.spc",
        M"(extern "C" {
    @unsafe(safe) fn toupper(c: i32) i32;
    @unsafe(safe, const) fn llabs(x: i64) i64 {
        if x < 0 { return -x; }
        return x;
    }
    @unsafe(const) fn imaxabs(x: i64) i64 { return llabs(x); }
    @unsafe(const, safe) fn abs(x: i32) i32 { return llabs(x as i64) as i32; }
}
const A: i64 = llabs(-7);
static_assert(A == 7, "a modeled extern folds");
static_assert(unsafe imaxabs(-2) == 2, "an unsafe modeled extern folds");
const fn twice(x: i64) i64 { return llabs(x) * 2; }
static_assert(twice(-4) == 8, "a const fn calls a modeled extern");
static_assert(abs(-3) == 3, "the claims list in any order");
fn main(argv: Vector<str>) i32 {
    let n = argv.len() as i32;
    return toupper(97) - 65 + abs(-n) + llabs(-(n as i64)) as i32 + unsafe imaxabs(-1) as i32 - 3;
}
)",
    );
    let r = p.compile("ok.spc");
    assert(r.ok(), "the program compiles");
    assert(p.gen_has("ok.c", "llabs(_"), "a run-time call goes to the C symbol");
    assert(!p.gen_has("ok.c", "int64_t llabs("), "the model body is never emitted");
    let cc = p.native_build("", "ok.spc");
    assert(cc.ok(), "the program builds");
    assert_eq(p.run_bin(), 0);

    // Each program fails to compile with a diagnostic containing its text.
    h::expect_err_msg(
        "safe outside an extern block",
        "@unsafe(safe)\nfn f() i32 { return 1; }\nfn main() i32 { return f() - 1; }\n",
        "may only be applied to a function in an 'extern \"C\"' block",
    );
    h::expect_err_msg(
        "an unknown claim",
        "extern \"C\" {\n    @unsafe(fast) fn abs(x: i32) i32;\n}\nfn main() i32 { return 0; }\n",
        "attribute '@unsafe' takes a list of the claims 'safe', 'const', 'naked' and 'link_section = \"name\"'",
    );
    h::expect_err_msg(
        "a duplicate attribute",
        "extern \"C\" {\n    @unsafe(safe) @unsafe(const) fn llabs(x: i64) i64 { return x; }\n}\nfn main() i32 { return 0; }\n",
        "duplicate attribute '@unsafe'",
    );
    h::expect_err_msg(
        "a claim listed twice",
        "extern \"C\" {\n    @unsafe(safe, safe) fn abs(x: i32) i32;\n}\nfn main() i32 { return 0; }\n",
        "claim 'safe' is listed twice in '@unsafe(...)'",
    );
    h::expect_err_msg(
        "a safe function that takes a raw pointer",
        "extern \"C\" {\n    @unsafe(safe) fn strlen(s: *const u8) usize;\n}\nfn main() i32 { return 0; }\n",
        "cannot take a raw pointer",
    );
    h::expect_err_msg(
        "a safe variadic function",
        "extern \"C\" {\n    @unsafe(safe) fn printf(f: i32, ...) i32;\n}\nfn main() i32 { return 0; }\n",
        "cannot be variadic",
    );
    h::expect_err_msg(
        "a safe function that returns a borrow",
        "extern \"C\" {\n    @unsafe(safe) fn get(x: &i32) &i32;\n}\nfn main() i32 { return 0; }\n",
        "cannot return a borrow",
    );
    h::expect_err_msg(
        "an extern body without the const claim",
        "extern \"C\" {\n    fn abs(x: i32) i32 { return x; }\n}\nfn main() i32 { return 0; }\n",
        "extern function declarations cannot have a body",
    );
    h::expect_err_msg(
        "a const claim without a body",
        "extern \"C\" {\n    @unsafe(const) fn abs(x: i32) i32;\n}\nfn main() i32 { return 0; }\n",
        "an '@unsafe(const)' extern function needs a body",
    );
    h::expect_err_msg(
        "a call of a const extern function needs unsafe",
        "extern \"C\" {\n    @unsafe(const) fn llabs(x: i64) i64 { return x; }\n}\nfn main() i32 { return llabs(0) as i32; }\n",
        "calling an extern \"C\" function requires an 'unsafe' block",
    );
    // These import stdlib, which the in-process compile does not load: a build.
    let mut b = cli::Batch::new("", "");
    b.file = String::from_str("bad.spc");
    b.add(
        "a const extern body that calls an extern function",
        "import stdlib;\nextern \"C\" {\n    @unsafe(const) fn r() i32 { return unsafe stdlib::rand(); }\n}\nfn main() i32 { return 0; }\n",
        "is declared '@unsafe(const)' but calls an extern function",
    );
    b.add(
        "an extern function named as a value needs unsafe",
        "import stdlib;\nfn main() i32 {\n    let f: fn(i32) void = stdlib::exit;\n    f(0);\n    return 0;\n}\n",
        "naming an extern \"C\" function as a value requires an 'unsafe' block",
    );
    p.expect_batch(b);
}

// The ffi/ bindings carry the claims: libm and the pointer-free queries are callable without `unsafe`, and
// the fully specified string and integer functions fold through their models. A string literal reads as a
// C string at compile time as at run time: its storage ends in a NUL and `char` views its bytes.
@test
fn ffi_bindings_carry_unsafe_claims() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import math;
import stdlib;
import string as cstring;
import unistd;
const fn clen(s: str) usize { return unsafe cstring::strlen(s.ptr() as *const char); }
const fn tail(p: *const char) usize { return unsafe cstring::strlen(p); }
const L: usize = clen("hello");
static_assert(L == 5, "strlen folds over a literal");
static_assert(tail(unsafe cstring::strchr("a/b/c".ptr() as *const char, 47)) == 4, "strchr");
static_assert(tail(unsafe cstring::strrchr("a/b/c".ptr() as *const char, 47)) == 2, "strrchr");
static_assert(tail(unsafe cstring::strstr("abcdef".ptr() as *const char, "cd".ptr() as *const char)) == 4, "strstr");
static_assert(unsafe cstring::strstr("abc".ptr() as *const char, "x".ptr() as *const char) == null, "strstr miss");
static_assert(tail(unsafe cstring::memchr("hello".ptr() as *const void, 108, 5) as *const char) == 3, "memchr");
static_assert(unsafe stdlib::abs(-4) == 4 && unsafe stdlib::llabs(-9) == 9, "abs and llabs");
fn main() i32 {
    if unistd::getpid() <= 0 {
        return 1;
    }
    return math::sqrt(16.0) as i32 - 4 + (unsafe cstring::strlen("hello".ptr() as *const char) - L) as i32;
}
)",
    );
    assert(p.native_build("", "main.spc").ok());
    assert(p.run_bin_env("SC_LEAK_CHECK=fatal ").ok());
}

// `bindgen` reads a C header through its own preprocessor and writes the `extern "C"` module for it.
// Checked end to end, because the only claim worth making is that the generated bindings COMPILE and CALL
// the library: the test links a real implementation, compiled beside the program, and reads its answer
// back.
@test
fn bindgen_generates_callable_bindings() {
    if !cli::has_cc() {
        return; // the C compiler builds it
    }
    let p = cli::proj_new();
    p.mkfile(
        "lib.h",
        "#ifndef LIB_H\n#define LIB_H\n#include <stddef.h>\ntypedef struct lib_ctx lib_ctx;\ntypedef int (*lib_cb)(const char *s, void *user);\nlib_ctx *lib_open(int seed);\nsize_t lib_len(const lib_ctx *c, const char *s, unsigned long bump);\nvoid lib_each(lib_ctx *c, lib_cb cb, void *user);\nvoid lib_close(lib_ctx *c);\nstatic inline int lib_inline(int x) { return x; }\n#endif\n",
    );
    p.mkfile(
        "lib.c",
        "#include \"lib.h\"\n#include <stdlib.h>\n#include <string.h>\nstruct lib_ctx { int seed; };\nlib_ctx *lib_open(int seed) { lib_ctx *c = malloc(sizeof *c); if (c) c->seed = seed; return c; }\nsize_t lib_len(const lib_ctx *c, const char *s, unsigned long bump) { return strlen(s) + (size_t)c->seed + bump; }\nvoid lib_each(lib_ctx *c, lib_cb cb, void *user) { (void)c; cb(\"x\", user); }\nvoid lib_close(lib_ctx *c) { free(c); }\n",
    );
    let root = p.dir();
    let mut args = String::new();
    args.format_into("bindgen \"{}/lib.h\" --header=lib.h -o \"{}/lib.spc\"", root, root);
    let gen = p.run_raw(&args);
    assert(gen.ok(), "bindgen succeeds");

    let mut path = String::new();
    path.format_into("{}/lib.spc", root);
    let mut spc = String::new();
    switch loader::read_file(&path) {
        Some(t) => {
            spc.push_string(&t);
        },
        None => {},
    }
    // The shapes the mapper has to get right, and the one it must leave out.
    assert(spc.as_str().contains("pub type lib_ctx;"));
    assert(spc.as_str().contains("pub fn lib_open(seed: i32) *mut lib_ctx;"));
    assert(spc.as_str().contains("c: *const lib_ctx"));
    assert(spc.as_str().contains("s: *const char"));
    assert(spc.as_str().contains("bump: u64") || spc.as_str().contains("bump: u32"));
    assert(spc.as_str().contains("usize"));
    assert(spc.as_str().contains("cb: fn(*const char, *mut void) i32"));
    // A static inline has no symbol to bind.
    assert(!spc.as_str().contains("lib_inline"));

    p.mkfile(
        "main.spc",
        "@link(\"-L. -llib\")\nextern \"C\" {}\nimport lib;\n\nfn main() i32 {\n    let c = unsafe lib::lib_open(3);\n    let n = unsafe lib::lib_len(c, \"abcd\".ptr() as *const char, 2);\n    unsafe lib::lib_close(c);\n    if n == 9 { return 0; }\n    return 1;\n}\n",
    );
    assert(p.c_lib("lib", "lib.c"), "the C library builds");
    let r = p.native_build("", "main.spc");
    assert(r.ok(), "the program builds");
    assert_eq(p.run_bin(), 0);
}

// The bindings a C library needs: its records, its enums and its constants, not just its
// functions. A record declared inside the extern block IS the header's type: the emitted C uses the
// header's own definition and checks each field against it, so the test passes a struct BY POINTER
// and BY VALUE, reads an enumerator back through C, and compares a generated const.
@test
fn bindgen_generates_records_enums_and_consts() {
    if !cli::has_cc() {
        return; // the C compiler builds it
    }
    let p = cli::proj_new();
    p.mkfile(
        "lib.h",
        "#ifndef LIB_H\n#define LIB_H\n#include <stddef.h>\n#define LIB_VERSION 7\n#define LIB_NAME \"lib\"\n#define LIB_SCALE 0.5\n#define LIB_EXPR (LIB_VERSION + 1)\n#define LIB_MODE 0170000\n#define LIB_MASK 0b101u\n#define LIB_ZERO 0\nenum lib_mode { LIB_FAST, LIB_SLOW = 10, LIB_LAST };\nenum { LIB_FLAG_A = 1, LIB_FLAG_B = 2 };\ntypedef struct lib_pt { int x; int y; } lib_pt;\nstruct lib_cfg { const char *name; size_t len; lib_pt origin; char tag[8]; enum lib_mode mode; };\nstruct lib_bits { unsigned a : 3; };\nstruct lib_wrap { struct lib_bits b; int n; };\nint lib_wrap_n(const struct lib_wrap *w);\nint lib_wrap_by_value(struct lib_wrap w);\nint lib_sum(const struct lib_cfg *c);\nlib_pt lib_origin(const struct lib_cfg *c);\nint lib_mode_of(enum lib_mode m);\n#endif\n",
    );
    p.mkfile(
        "lib.c",
        "#include \"lib.h\"\n#include <string.h>\nint lib_sum(const struct lib_cfg *c) { return (int)c->len + c->origin.x + c->origin.y + (int)c->mode + c->tag[0]; }\nlib_pt lib_origin(const struct lib_cfg *c) { return c->origin; }\nint lib_mode_of(enum lib_mode m) { return (int)m; }\n",
    );
    let root = p.dir();
    let mut args = String::new();
    args.format_into("bindgen \"{}/lib.h\" --header=lib.h -o \"{}/lib.spc\"", root, root);
    assert_eq(p.run_raw(&args).exit, 0);

    let mut path = String::new();
    path.format_into("{}/lib.spc", root);
    let mut spc = String::new();
    switch loader::read_file(&path) {
        Some(t) => {
            spc.push_string(&t);
        },
        None => {},
    }
    // An integer constant sits in the extern block, whose C compile checks it; the others do not.
    assert(spc.as_str().contains("    pub const LIB_VERSION: i32 = 7;"));
    assert(spc.as_str().contains("\npub const LIB_NAME: str<'static> = \"lib\";"));
    assert(spc.as_str().contains("\npub const LIB_SCALE: f64 = 0.5;"));
    // An anonymous enum is a const block.
    assert(spc.as_str().contains("pub const LIB_FLAG_B: i32 = 2;"));
    // Folded from LIB_VERSION + 1.
    assert(spc.as_str().contains("pub const LIB_EXPR: i32 = 8;"));
    // C's octal and binary literals.
    assert(spc.as_str().contains("pub const LIB_MODE: i32 = 61440;"));
    assert(spc.as_str().contains("pub const LIB_MASK: u32 = 5;"));
    assert(spc.as_str().contains("pub const LIB_ZERO: i32 = 0;"));
    assert(spc.as_str().contains("LIB_SLOW = 10"));
    // A tag C never typedef'd spells as its tag, with no pin.
    assert(spc.as_str().contains("    pub enum lib_mode {"));
    assert(!spc.as_str().contains("@import(\"enum lib_mode\")"));
    // C's auto-increment continues from the explicit value.
    assert(spc.as_str().contains("LIB_LAST = 11"));
    // A record spells as its tag: no pin, whether C typedef'd it (`lib_pt`) or not (`lib_cfg`).
    assert(spc.as_str().contains("    pub struct lib_cfg {"));
    assert(!spc.as_str().contains("@import(\"struct lib_cfg\")"));
    assert(!spc.as_str().contains("@import(\"lib_pt\")"));
    // An array field keeps its extent.
    assert(spc.as_str().contains("pub tag: [char; 8]"));
    // A bitfield has no field-list form, and a record that holds one by value has no layout either.
    assert(!spc.as_str().contains("lib_bits"));
    assert(spc.as_str().contains("    pub type lib_wrap;"));
    assert(!spc.as_str().contains("pub struct lib_wrap"));
    // A function that takes it by value is skipped: Super-C holds no value of a type without a layout.
    assert(!spc.as_str().contains("lib_wrap_by_value"));

    p.mkfile(
        "main.spc",
        "@link(\"-L. -llib\")\nextern \"C\" {}\nimport lib;\n\nfn main() i32 {\n    let mut cfg = lib::lib_cfg {\n        name: \"c\".ptr() as *const char,\n        len: 5,\n        origin: lib::lib_pt { x: 2, y: 3 },\n        tag: [0 as char; 8],\n        mode: lib::lib_mode::LIB_SLOW,\n    };\n    cfg.tag[0] = 'A' as char;\n    let n = unsafe lib::lib_sum(&cfg);\n    let o = unsafe lib::lib_origin(&cfg);\n    let m = unsafe lib::lib_mode_of(lib::lib_mode::LIB_LAST);\n    if n == 85 && o.x == 2 && o.y == 3 && m == 11 && lib::LIB_VERSION == 7 { return 0; }\n    return 1;\n}\n",
    );
    assert(p.c_lib("lib", "lib.c"), "the C library builds");
    let r = p.native_build("", "main.spc");
    assert(r.ok(), "the program builds");
    assert_eq(p.run_bin(), 0);
}

// `bindgen` takes a list of paths like `fmt` and `lint` do, and a directory recurses. The output tree
// MIRRORS the headers', which is also where each module's `#include` spelling comes from: name the include
// root and `net/http/http.h` is what the generated module writes, exactly as C code would.
@test
fn bindgen_walks_paths_recursively() {
    let p = cli::proj_new();
    p.mkfile("inc/a.h", "#ifndef A_H\n#define A_H\nint a_go(int x);\n#endif\n");
    p.mkfile("inc/net/http/http.h", "#ifndef H_H\n#define H_H\nint http_get(const char *url);\n#endif\n");
    p.mkfile("inc/README.md", "not a header\n");
    p.mkfile("other/z-lib.h", "#ifndef Z_H\n#define Z_H\nint z_run(void);\n#endif\n");
    let root = p.dir();

    let mut args = String::new();
    args.format_into("bindgen \"{}/inc\" \"{}/other/z-lib.h\" -o \"{}/gen\"", root, root, root);
    assert_eq(p.run_raw(&args).exit, 0);

    let mut hp = String::new();
    hp.format_into("{}/gen/net/http/http.spc", root);
    let mut got = String::new();
    switch loader::read_file(&hp) {
        Some(t) => {
            got.push_string(&t);
        },
        None => {},
    }
    assert(got.as_str().contains("extern \"C\" \"net/http/http.h\""));
    assert(got.as_str().contains("pub fn http_get(url: *const char) i32;"));

    let mut ap = String::new();
    ap.format_into("{}/gen/a.spc", root);
    let mut top = String::new();
    switch loader::read_file(&ap) {
        Some(t) => {
            top.push_string(&t);
        },
        None => {},
    }
    assert(top.as_str().contains("extern \"C\" \"a.h\""));

    // A file name that is not an identifier cannot be imported, so the module is renamed (the `#include`
    // spelling is not).
    let mut zp = String::new();
    zp.format_into("{}/gen/z_lib.spc", root);
    let mut z = String::new();
    switch loader::read_file(&zp) {
        Some(t) => {
            z.push_string(&t);
        },
        None => {},
    }
    assert(z.as_str().contains("pub fn z_run() i32;"));

    // A directory has many outputs, so it needs somewhere to put them.
    let mut bad = String::new();
    bad.format_into("bindgen \"{}/inc\"", root);
    let r = p.run_raw(&bad);
    assert_eq(r.exit, 1);
    assert(r.out_has("needs '-o <dir>'"));
}

// Constants outside i64 are left out instead of aborting bindgen; a function-pointer type with an
// unmodelled parameter is refused like a function with one; and a tag reached only through a record
// field or a global still gets its opaque declaration.
@test
fn bindgen_overflow_fnptr_params_and_field_opaques() {
    let p = cli::proj_new();
    p.mkfile(
        "lib.h",
        "#ifndef LIB_H\n#define LIB_H\n#define LIB_ALL 0xFFFFFFFFFFFFFFFF\n#define LIB_TOP 0x8000000000000000\n#define LIB_WIDE 99999999999999999999\n#define LIB_MUL (4611686018427387904 * 4)\n#define LIB_SUB (-9223372036854775807 - 2)\n#define LIB_SHL (3 << 62)\n#define LIB_HALF 0x4000000000000000\nenum lib_e { LIB_E_MAX = 0x7FFFFFFFFFFFFFFF, LIB_E_NEXT };\ntypedef int (*lib_cb)(struct { int x; } s);\nint lib_use_cb(lib_cb cb);\nstruct lib_holder { struct lib_hidden *h; int n; };\nextern struct lib_other *lib_global;\nint lib_get(struct lib_holder *h);\n#endif\n",
    );
    let root = p.dir();
    let mut args = String::new();
    args.format_into("bindgen \"{}/lib.h\" --header=lib.h -o \"{}/lib.spc\"", root, root);
    assert_eq(p.run_raw(&args).exit, 0);

    let mut path = String::new();
    path.format_into("{}/lib.spc", root);
    let mut spc = String::new();
    switch loader::read_file(&path) {
        Some(t) => {
            spc.push_string(&t);
        },
        None => {},
    }
    assert(!spc.as_str().contains("LIB_ALL"));
    assert(!spc.as_str().contains("LIB_TOP"));
    assert(!spc.as_str().contains("LIB_WIDE"));
    assert(!spc.as_str().contains("LIB_MUL"));
    assert(!spc.as_str().contains("LIB_SUB"));
    assert(!spc.as_str().contains("LIB_SHL"));
    assert(spc.as_str().contains("pub const LIB_HALF: i64 = 4611686018427387904;"));
    assert(!spc.as_str().contains("fn(?"));
    assert(!spc.as_str().contains("lib_use_cb"));
    assert(spc.as_str().contains("pub type lib_hidden;"));
    assert(spc.as_str().contains("pub type lib_other;"));

    // The generated module resolves: every type it names is declared.
    p.mkfile("main.spc", "import lib;\n\nfn main() i32 {\n    return 0;\n}\n");
    assert(p.compile("main.spc").ok());
}

// Constants take C's types: a literal the type its base and suffix give it, operands the usual arithmetic
// conversions, an unsigned result wraps, a cast converts; a result C leaves undefined is left out.
@test
fn bindgen_constants_follow_c_types() {
    let p = cli::proj_new();
    p.mkfile(
        "lib.h",
        "typedef unsigned short lib_u16;\n#define LIB_CAST ((unsigned)-1)\n#define LIB_TOP (((unsigned long long)1 << 63) - 1)\n#define LIB_SIGN (1 << 31)\n#define LIB_CONV (-1 + 0u)\n#define LIB_WIDE (-1L + 0u)\n#define LIB_USHR (0xFFFFFFF0u >> 4)\n#define LIB_NOT (~0u)\n#define LIB_HEX 0xFFFFFFFF\n#define LIB_UDIV (-7 / 2u)\n#define LIB_TD ((lib_u16)70000)\n#define LIB_LOST (2 << 31)\n#define LIB_SCHAR ((signed char)200)\n#define LIB_CHAR ((char)1)\n",
    );
    let root = p.dir();
    let mut args = String::new();
    args.format_into("bindgen \"{}/lib.h\" --header=lib.h -o \"{}/lib.spc\"", root, root);
    assert_eq(p.run_raw(&args).exit, 0);
    let spc = loader::read_file(format("{}/lib.spc", root).as_str()).unwrap();
    let t = spc.as_str();
    assert(t.contains("pub const LIB_CAST: u32 = 4294967295;"));
    assert(t.contains("pub const LIB_TOP: u64 = 9223372036854775807;"));
    assert(t.contains("pub const LIB_SIGN: i32 = -2147483648;"));
    assert(t.contains("pub const LIB_CONV: u32 = 4294967295;"));
    // `long` is 64 bits under LP64, so `-1L + 0u` stays a signed -1; 32 bits under LLP64 (Windows),
    // where the sum converts to `unsigned long`.
    if cli::on_windows() {
        assert(t.contains("pub const LIB_WIDE: u32 = 4294967295;"));
    } else {
        assert(t.contains("pub const LIB_WIDE: i32 = -1;"));
    }
    assert(t.contains("pub const LIB_USHR: u32 = 268435455;"));
    assert(t.contains("pub const LIB_NOT: u32 = 4294967295;"));
    assert(t.contains("pub const LIB_HEX: u32 = 4294967295;"));
    assert(t.contains("pub const LIB_UDIV: u32 = 2147483644;"));
    assert(t.contains("pub const LIB_TD: i32 = 4464;"));
    assert(!t.contains("LIB_LOST"));
    assert(!t.contains("LIB_SCHAR"));
    assert(!t.contains("LIB_CHAR"));
}

// The shapes a real C library uses that a literals-only reader loses: constants written as expressions
// (`(1 << 3)`, or one macro in terms of another), types declared as `typedef struct { .. } Name;` with no
// tag at all, and the globals a library exports. curl.h alone defines 91 of its constants as shift
// expressions, so refusing them was refusing most of the library's surface.
@test
fn bindgen_expressions_anonymous_types_and_globals() {
    if !cli::has_cc() {
        return; // the C compiler builds it
    }
    let p = cli::proj_new();
    p.mkfile(
        "lib.h",
        "#ifndef LIB_H\n#define LIB_H\n#define LIB_BASE 4\n#define LIB_SHIFT (1 << 3)\n#define LIB_SUM (LIB_BASE + LIB_SHIFT)\n#define LIB_MIX ((LIB_BASE | 1) & 7)\n#define LIB_CALL(x) ((x) + 1)\ntypedef struct { int x; int y; } lib_pt;\ntypedef enum { LIB_A = 0, LIB_B = 1 << 3, LIB_C } lib_mode;\ntypedef union { int i; float f; } lib_val;\nextern int lib_counter;\nint lib_use(const lib_pt *p, lib_mode m);\n#endif\n",
    );
    p.mkfile(
        "lib.c",
        "#include \"lib.h\"\nint lib_counter = 41;\nint lib_use(const lib_pt *p, lib_mode m) { return p->x + p->y + (int)m; }\n",
    );
    let root = p.dir();
    let mut args = String::new();
    args.format_into("bindgen \"{}/lib.h\" --header=lib.h -o \"{}/lib.spc\"", root, root);
    assert_eq(p.run_raw(&args).exit, 0);

    let mut path = String::new();
    path.format_into("{}/lib.spc", root);
    let mut spc = String::new();
    switch loader::read_file(&path) {
        Some(t) => {
            spc.push_string(&t);
        },
        None => {},
    }
    assert(spc.as_str().contains("pub const LIB_SHIFT: i32 = 8;"));
    // One macro in terms of others.
    assert(spc.as_str().contains("pub const LIB_SUM: i32 = 12;"));
    assert(spc.as_str().contains("pub const LIB_MIX: i32 = 5;"));
    // Function-like macros have no const form.
    assert(!spc.as_str().contains("LIB_CALL"));
    // Named by its typedef, having no tag: the pin is the typedef name.
    assert(spc.as_str().contains("@import(\"lib_pt\")\n    pub struct lib_pt"));
    assert(spc.as_str().contains("@import(\"lib_val\")\n    pub union lib_val"));
    assert(spc.as_str().contains("@import(\"lib_mode\")\n    pub enum lib_mode"));
    // An enumerator written as an expression.
    assert(spc.as_str().contains("LIB_B = 8"));
    // And C's auto-increment continues from it.
    assert(spc.as_str().contains("LIB_C = 9"));
    // An exported WRITABLE global.
    assert(spc.as_str().contains("pub static mut lib_counter: i32;"));

    p.mkfile(
        "main.spc",
        "@link(\"-L. -llib\")\nextern \"C\" {}\nimport lib;\n\nfn main() i32 {\n    let pt = lib::lib_pt { x: 2, y: 3 };\n    let n = unsafe lib::lib_use(&pt, lib::lib_mode::LIB_B);\n    let c = unsafe lib::lib_counter;\n    if n == 13 && c == 41 && lib::LIB_SUM == 12 { return 0; }\n    return 1;\n}\n",
    );
    assert(p.c_lib("lib", "lib.c"), "the C library builds");
    let r = p.native_build("", "main.spc");
    assert(r.ok(), "the program builds");
    assert_eq(p.run_bin(), 0);
}

// `super-c vendor` copies a dependency into vendor/<name>, where the loader's project-root-relative
// import resolution already finds it: no manifest entry, no search path. A git source is recognized
// by a scheme, a `git@` remote, or a `.git` suffix and is cloned; anything else must be a local
// directory and is copied. The vendored modules then import as `vendor::<name>::<module>`, which is
// checked end to end by running a program through two of them.
@test
fn vendor_copies_and_imports_resolve() {
    let p = cli::proj_new();
    p.mkfile("dep/geo.spc", "pub fn area(w: i32, h: i32) i32 { return w * h; }\n");
    p.mkfile("dep/util/more.spc", "pub fn twice(x: i32) i32 { return x * 2; }\n");
    let root = p.dir();
    let mut args = String::new();
    args.format_into("vendor \"{}/dep\" --dir=\"{}\"", root, root);
    let r = p.run_raw(&args);
    assert(r.ok());
    assert(r.out_has("import vendor::dep::"), "the success line teaches the import spelling");
    let mut nested = String::new();
    nested.format_into("{}/vendor/dep/util/more.spc", root);
    assert(loader::read_file(&nested).is_some(), "nested files arrive");
    nested.free();
    // The same name again is refused, not overwritten.
    let r2 = p.run_raw(&args);
    assert(r2.exit != 0);
    assert(r2.out_has("already exists"));
    args.free();
    // A missing source is an error, not an empty vendor directory.
    let mut bad = String::new();
    bad.format_into("vendor \"{}/nope\" --dir=\"{}\"", root, root);
    let rb = p.run_raw(&bad);
    assert(rb.exit != 0);
    assert(rb.out_has("not a directory"));
    bad.free();
    // The vendored modules resolve through ordinary imports and run.
    p.mkfile(
        "main.spc",
        "import vendor::dep::geo;\nimport vendor::dep::util::more;\nfn main() i32 { return geo::area(6, 7) + more::twice(0) - 42; }\n",
    );
    let c = p.native_build("", "main.spc");
    assert(c.ok());
    assert_eq(p.run_bin(), 0);
}

// The clone path, against a local bare repository (offline), with the `.git` suffix as the trigger.
// What matters beyond arrival: the clone's own `.git` is gone; vendored source belongs to the
// project's history, and a nested repository would shadow it from the outer one.
@test
fn vendor_clones_git_and_strips_the_repository() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("srcrepo/lib.spc", "pub fn seven() i32 { return 7; }\n");
    let root = p.dir();
    let mut g = String::new();
    g.format_into("git -C \"{}/srcrepo\" init -q", root);
    if cli::run_quiet(g.cstr()) != 0 {
        g.free();
        // No git on this machine: the clone path cannot be exercised.
        return;
    }
    g.free();
    let mut ga = String::new();
    ga.format_into("git -C \"{}/srcrepo\" add lib.spc", root);
    assert_eq(cli::run_quiet(ga.cstr()), 0);
    ga.free();
    let mut gc = String::new();
    gc.format_into(
        "git -C \"{}/srcrepo\" -c user.email=v@e -c user.name=v -c commit.gpgsign=false commit -q -m x",
        root,
    );
    assert_eq(cli::run_quiet(gc.cstr()), 0);
    gc.free();
    // Tag the first state, then move the tip past it: --ref must be able to reach back.
    let mut gt = String::new();
    gt.format_into("git -C \"{}/srcrepo\" tag v1", root);
    assert_eq(cli::run_quiet(gt.cstr()), 0);
    gt.free();
    p.mkfile("srcrepo/lib.spc", "pub fn seven() i32 { return 8; }\n");
    let mut g2 = String::new();
    g2.format_into(
        "git -C \"{}/srcrepo\" -c user.email=v@e -c user.name=v -c commit.gpgsign=false commit -q -am y",
        root,
    );
    assert_eq(cli::run_quiet(g2.cstr()), 0);
    g2.free();
    let mut gb = String::new();
    gb.format_into("git clone -q --bare \"{}/srcrepo\" \"{}/dep.git\"", root, root);
    assert_eq(cli::run_quiet(gb.cstr()), 0);
    gb.free();
    // Pinned to the tag: the vendored tree is the FIRST state, not the tip.
    let mut args = String::new();
    args.format_into("vendor \"{}/dep.git\" mylib --ref=v1 --dir=\"{}\"", root, root);
    let r = p.run_raw(&args);
    args.free();
    assert(r.ok());
    let mut lib = String::new();
    lib.format_into("{}/vendor/mylib/lib.spc", root);
    switch loader::read_file(&lib) {
        Some(mut t) => {
            assert(cli::contains_str(t.cstr(), "return 7"), "--ref=v1 vendors the tagged state");
            t.free();
        },
        None => {
            assert(false, "the clone arrived under the given name");
        },
    }
    let mut head = String::new();
    head.format_into("{}/vendor/mylib/.git/HEAD", root);
    assert(loader::read_file(&head).is_none(), "no .git survives vendoring");
    head.free();
    // provenance: the stamp names the source and the exact commit the repository cannot answer for.
    let mut st = String::new();
    st.format_into("{}/vendor/mylib/.vendor", root);
    switch loader::read_file(&st) {
        Some(mut t) => {
            assert(cli::contains_str(t.cstr(), "source = "), "the stamp names the source");
            assert(cli::contains_str(t.cstr(), "commit = "), "and the commit");
            t.free();
        },
        None => {
            assert(false, "a git vendor writes a .vendor stamp");
        },
    }
    st.free();
    // --force re-vendors in place; without a ref that lands the tip, proving the replace really happened.
    let mut fargs = String::new();
    fargs.format_into("vendor \"{}/dep.git\" mylib --force --dir=\"{}\"", root, root);
    assert_eq(p.run_raw(&fargs).exit, 0);
    fargs.free();
    switch loader::read_file(&lib) {
        Some(mut t) => {
            assert(cli::contains_str(t.cstr(), "return 8"), "--force replaced the pinned state with the tip");
            t.free();
        },
        None => {
            assert(false, "the re-vendor arrived");
        },
    }
    lib.free();
    // A ref the repository does not have is an error, and leaves nothing behind.
    let mut bargs = String::new();
    bargs.format_into("vendor \"{}/dep.git\" other --ref=nope --dir=\"{}\"", root, root);
    let bad = p.run_raw(&bargs);
    bargs.free();
    assert(bad.exit != 0 && bad.out_has("vendor: no ref 'nope'"), "missing ref is rejected");
    let mut op = String::new();
    op.format_into("{}/vendor/other/lib.spc", root);
    assert(loader::read_file(&op).is_none(), "a failed ref checkout is cleaned up");
    op.free();
    p.mkfile("main.spc", "import vendor::mylib::lib;\nfn main() i32 { return lib::seven() - 8; }\n");
    let c = p.native_build("", "main.spc");
    assert(c.ok());
    assert_eq(p.run_bin(), 0);
}

// A git dependency with a submodule, vendored at an older tag: the submodule holds the tag's commit,
// and no `.git` survives at any level (a submodule's `.git` file would point at the deleted
// `.git/modules`). Local submodule clones need `protocol.file.allow`, passed through the environment.
@test
fn vendor_strips_submodule_git_and_follows_the_ref() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("subrepo/s.spc", "pub fn s() i32 { return 1; }\n");
    p.mkfile("srcrepo/lib.spc", "pub fn seven() i32 { return 7; }\n");
    let root = p.dir();
    let gc = "-c user.email=v@e -c user.name=v -c commit.gpgsign=false -c protocol.file.allow=always";
    if git_ok(root, "subrepo", "init -q") != 0 {
        // No git on this machine: the clone path cannot be exercised.
        return;
    }
    assert_eq(git_ok(root, "subrepo", "add s.spc"), 0);
    let mut c1 = String::new();
    c1.format_into("{} commit -q -m a", gc);
    assert_eq(git_ok(root, "subrepo", &c1), 0);
    assert_eq(git_ok(root, "srcrepo", "init -q"), 0);
    let mut sa = String::new();
    sa.format_into("{} submodule add -q \"{}/subrepo\" sub", gc, root);
    assert_eq(git_ok(root, "srcrepo", &sa), 0);
    assert_eq(git_ok(root, "srcrepo", "add lib.spc"), 0);
    assert_eq(git_ok(root, "srcrepo", &c1), 0);
    assert_eq(git_ok(root, "srcrepo", "tag v1"), 0);
    // Move the submodule past the tag and record it in the superproject.
    p.mkfile("subrepo/s.spc", "pub fn s() i32 { return 2; }\n");
    let mut c2 = String::new();
    c2.format_into("{} commit -q -am b", gc);
    assert_eq(git_ok(root, "subrepo", &c2), 0);
    assert_eq(git_ok(root, "srcrepo/sub", "pull -q"), 0);
    assert_eq(git_ok(root, "srcrepo", &c2), 0);
    let mut gb = String::new();
    gb.format_into("git clone -q --bare \"{}/srcrepo\" \"{}/dep.git\"", root, root);
    assert_eq(cli::run_quiet(gb.cstr()), 0);
    let mut args = String::new();
    args.format_into("vendor \"{}/dep.git\" mylib --ref=v1", root);
    let r = cli::superc_env_in(
        root,
        "GIT_CONFIG_COUNT",
        "1 GIT_CONFIG_KEY_0=protocol.file.allow GIT_CONFIG_VALUE_0=always",
        &args,
    );
    assert(r.ok(), "the vendor succeeds");
    let mut s = String::new();
    s.format_into("{}/vendor/mylib/sub/s.spc", root);
    switch loader::read_file(&s) {
        Some(mut t) => {
            assert(cli::contains_str(t.cstr(), "return 1"), "the submodule holds the tag's commit");
            t.free();
        },
        None => {
            assert(false, "the submodule arrived");
        },
    }
    let mut sg = String::new();
    sg.format_into("{}/vendor/mylib/sub/.git", root);
    assert(du::file_mtime(&sg) == 0, "no submodule .git survives");
    let mut tg = String::new();
    tg.format_into("{}/vendor/mylib/.git", root);
    assert(du::file_mtime(&tg) == 0, "no top .git survives");
}

// `git -C <root>/<dir> <args>`, its exit status.
fn git_ok(root: str, dir: str, args: str) i32 {
    let mut g = String::new();
    g.format_into("git -C \"{}/{}\" {}", root, dir, args);
    return cli::run_quiet(g.cstr());
}

// A writable C global: `static mut` inside an extern block DECLARES what the C side defines. The
// access carries static mut's unsafe rule across the FFI, codegen emits no definition and no mangled
// name: the emitted C reads and writes the library's own symbol.
@test
fn extern_static_mut_binds_a_writable_global() {
    if !cli::has_cc() {
        return; // the C compiler builds it
    }
    let p = cli::proj_new();
    p.mkfile("g.h", "extern int counter;\n");
    p.mkfile("g.c", "#include \"g.h\"\nint counter = 1;\n");
    p.mkfile(
        "main.spc",
        "@link(\"-L. -lg\")\nextern \"C\" \"g.h\" {\n    pub static mut counter: i32;\n}\nfn main() i32 {\n    unsafe {\n        counter = counter + 41;\n    }\n    return unsafe counter - 42;\n}\n",
    );
    assert(p.c_lib("g", "g.c"), "the C library builds");
    let r = p.native_build("", "main.spc");
    assert(r.ok(), "the program builds");
    assert_eq(p.run_bin(), 0);
    // The write is guarded exactly like any static mut.
    h::expect_err_msg(
        "a write without unsafe",
        "extern \"C\" \"g.h\" {\n    pub static mut counter: i32;\n}\nfn main() i32 {\n    counter = 5;\n    return 0;\n}\n",
        "requires an 'unsafe' block",
    );
    // And the C side owns the storage: an initializer here is refused.
    h::expect_err_msg(
        "an initializer",
        "extern \"C\" \"g.h\" {\n    pub static mut counter: i32 = 3;\n}\nfn main() i32 { return 0; }\n",
        "the C side defines it",
    );
}

// A `static mut` of a header-less extern block (a thread-local one too) has no header to declare it: the
// units that use it declare it, as a header-less function gets its prototype, also one only named as a
// value.
@test
fn headerless_extern_static_mut_is_declared() {
    let p = cli::proj_new();
    // def.c, linked beside the program, defines the statics and the function; the header declares nothing.
    p.mkfile("def.h", "");
    p.mkfile("def.c", "int hl_counter = 41;\n_Thread_local int hl_tls = 1;\nvoid hl_fn(void) {}\n");
    p.mkfile(
        "main.spc",
        "extern \"C\" \"def.h\" {}\nextern \"C\" {\n    static mut hl_counter: i32;\n    @thread_local\n    static mut hl_tls: i32;\n    fn hl_fn();\n}\nfn main() i32 {\n    let f: fn() = unsafe hl_fn;\n    f();\n    unsafe hl_counter = unsafe hl_counter + 1;\n    unsafe hl_tls = unsafe hl_tls + 2;\n    return unsafe hl_counter + unsafe hl_tls - 45;\n}\n",
    );
    let r = p.compile("main.spc");
    assert(r.ok(), "the program compiles");
    assert(p.gen_has("main.c", "extern int32_t hl_counter;"), "the unit declares the static");
    assert(p.gen_has("__sc_fwd.h", "extern void hl_fn(void);"), "a header-less function named as a value");
    if !cli::has_cc() {
        return; // the C compiler builds it
    }
    let cc = p.cc_build_with("", "def.c");
    assert(cc.ok(), "the emitted C compiles and links");
    assert_eq(p.run_bin(), 0);
}

// Bindgen binds globals by what C itself declares: writable ones as `static mut`, const-qualified
// ones as `const`, and --cflag reaches the preprocessor, so a feature-gated declaration appears
// exactly when the flag says so. The generated module is then used end to end: lib.c, linked beside the
// program, supplies the definitions, and the program mutates the bound global through it.
@test
fn bindgen_globals_and_cflag() {
    if !cli::has_cc() {
        return; // the C compiler builds it
    }
    let p = cli::proj_new();
    p.mkfile(
        "lib.h",
        "extern int counter;\nextern const int limit;\n#ifdef FEATURE_ON\nint gated_fn(int x);\n#endif\nint bump(int by);\n",
    );
    p.mkfile(
        "lib.c",
        "#include \"lib.h\"\nint counter = 2;\nconst int limit = 40;\nint bump(int by) { counter += by; return counter; }\n",
    );
    let root = p.dir();
    let mut args = String::new();
    args.format_into("bindgen \"{}/lib.h\" --header=lib.h -o \"{}/lib.spc\"", root, root);
    assert_eq(p.run_raw(&args).exit, 0);
    args.free();
    let mut gp = String::new();
    gp.format_into("{}/lib.spc", root);
    switch loader::read_file(&gp) {
        Some(mut t) => {
            assert(cli::contains_str(t.cstr(), "pub static mut counter: i32;"), "a writable global binds as static mut");
            assert(cli::contains_str(t.cstr(), "pub const limit: i32;"), "a const-qualified one stays const");
            assert(!cli::contains_str(t.cstr(), "gated_fn"), "the gated declaration is absent without the flag");
            t.free();
        },
        None => {
            assert(false, "bindgen wrote the module");
        },
    }
    // --cflag reaches the preprocessor: the gate opens.
    let mut args2 = String::new();
    args2.format_into("bindgen \"{}/lib.h\" --header=lib.h --cflag=-DFEATURE_ON -o \"{}/lib.spc\"", root, root);
    assert_eq(p.run_raw(&args2).exit, 0);
    args2.free();
    switch loader::read_file(&gp) {
        Some(mut t) => {
            assert(cli::contains_str(t.cstr(), "pub fn gated_fn(x: i32) i32;"), "--cflag turned the declaration on");
            t.free();
        },
        None => {
            assert(false, "bindgen wrote the module again");
        },
    }
    gp.free();
    // The generated module works: read the const, mutate the global directly and through the library.
    p.mkfile(
        "main.spc",
        "@link(\"-L. -llib\")\nextern \"C\" {}\nimport lib;\nfn main() i32 {\n    unsafe {\n        lib::counter = lib::counter + 1;\n    }\n    let n = unsafe lib::bump(2);\n    return n + lib::limit - 45;\n}\n",
    );
    assert(p.c_lib("lib", "lib.c"), "the C library builds");
    let c = p.native_build("", "main.spc");
    assert(c.ok(), "the program builds");
    assert_eq(p.run_bin(), 0);
}

// A C name that is a Super-C keyword binds under its escaped spelling: a function or global keeps
// its C symbol through `@import`, and a field or constant just gains the underscore. The module
// must parse and link.
@test
fn bindgen_escapes_keyword_names() {
    if !cli::has_cc() {
        return; // the C compiler builds it
    }
    let p = cli::proj_new();
    p.mkfile(
        "lib.h",
        "struct pair { int select; int n; };\nint select(int a, int b);\nint pair_n(struct pair *p);\nextern int launch;\nextern const int move;\n",
    );
    p.mkfile(
        "lib.c",
        "#include \"lib.h\"\nint select(int a, int b) { return a + b; }\nint pair_n(struct pair *p) { return p->n; }\nint launch = 5;\nconst int move = 6;\n",
    );
    let root = p.dir();
    let mut args = String::new();
    args.format_into("bindgen \"{}/lib.h\" --header=lib.h -o \"{}/lib.spc\"", root, root);
    assert_eq(p.run_raw(&args).exit, 0);
    let mut gp = String::new();
    gp.format_into("{}/lib.spc", root);
    let spc = loader::read_file(&gp).unwrap();
    // A record member is the C member it pins: the escaped field reads `select` through C.
    assert(spc.as_str().contains("@import(\"select\")\n        pub select_: i32,"));
    assert(spc.as_str().contains("@import(\"select\")\n    pub fn select_(a: i32, b: i32) i32;"));
    assert(spc.as_str().contains("@import(\"launch\")\n    pub static mut launch_: i32;"));
    assert(spc.as_str().contains("@import(\"move\")\n    pub const move_: i32;"));
    p.mkfile(
        "main.spc",
        "@link(\"-L. -llib\")\nextern \"C\" {}\nimport lib;\n\nfn main() i32 {\n    let mut q = lib::pair { select_: 4, n: 1 };\n    q.select_ = q.select_ + unsafe lib::pair_n(&mut q);\n    let a = unsafe lib::select_(2, 3);\n    return a + unsafe lib::launch_ + lib::move_ + q.select_ - 21;\n}\n",
    );
    assert(p.c_lib("lib", "lib.c"), "the C library builds");
    assert(p.native_build("", "main.spc").ok(), "the program builds");
    assert_eq(p.run_bin(), 0);
}

// `bindgen` reads headers under the C environment of `--target`, with no C compiler: the same header binds
// `long` as 8 bytes for Linux and 4 for Windows, and the built-in `<stddef.h>` serves `size_t`. A C flag
// the environment does not model fails.
@test
fn bindgen_follows_the_target() {
    let p = cli::proj_new();
    // The build's C environment gates the last two: its POSIX level and unsigned char, and on Windows its
    // API level, which no toolchain default decides.
    p.mkfile(
        "lib.h",
        "#include <stddef.h>\n#include <sysonly.h>\nlong lw(long x);\nsize_t sz(size_t n);\n#if _POSIX_C_SOURCE == 200809L && defined(__CHAR_UNSIGNED__)\nint build_env(int);\n#endif\n#if _WIN32_WINNT == 0x0A00\nint win10(int);\n#endif\n",
    );
    p.mkfile("linux/usr/include/sysonly.h", "int from_linux(int);\n");
    p.mkfile("mingw/include/_mingw.h", "");
    p.mkfile("mingw/include/sysonly.h", "int from_mingw(int);\n");
    let root = p.dir();
    let mut args = String::new();
    args.format_into(
        "bindgen \"{}/lib.h\" --header=lib.h --target=linux --arch=x86_64 --sysroot=\"{}/linux\" -o \"{}/l.spc\"",
        root,
        root,
        root,
    );
    assert(p.run_raw(&args).ok(), "bindgen for linux");
    let l = loader::read_file(format("{}/l.spc", root).as_str()).unwrap();
    assert(l.as_str().contains("pub fn lw(x: i64) i64;"), "linux long is 8 bytes");
    assert(l.as_str().contains("pub fn sz(n: usize) usize;"), "size_t from the built-in stddef.h");
    assert(l.as_str().contains("pub fn build_env(") && !l.as_str().contains("win10"), "the build's linux environment");
    args.clear();
    args.format_into(
        "bindgen \"{}/lib.h\" --header=lib.h --target=windows --arch=x86_64 --sysroot=\"{}/mingw\" -o \"{}/w.spc\"",
        root,
        root,
        root,
    );
    assert(p.run_raw(&args).ok(), "bindgen for windows");
    let w = loader::read_file(format("{}/w.spc", root).as_str()).unwrap();
    assert(w.as_str().contains("pub fn lw(x: i32) i32;"), "windows long is 4 bytes");
    assert(w.as_str().contains("pub fn sz(n: usize) usize;"), "size_t from the built-in stddef.h");
    assert(
        w.as_str().contains("pub fn build_env(") && w.as_str().contains("pub fn win10("),
        "the build's windows environment",
    );
    args.clear();
    args.format_into(
        "bindgen \"{}/lib.h\" --target=linux --arch=x86_64 --sysroot=\"{}/linux\" --cflag=-O2 -o \"{}/x.spc\"",
        root,
        root,
        root,
    );
    let r = p.run_raw(&args);
    assert(r.exit != 0 && r.out_shows("the C flag '-O2' is not modelled"), "an unmodelled C flag fails");
}

// A public function whose body never returns (it exits or panics), called only from another module,
// keeps its declared result type in C: the checker records every function's declared results.
@test
fn diverging_function_called_from_another_module() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/c1.spc",
        "extern \"C\" {\n    @noreturn\n    fn exit(code: i32) void;\n}\n\npub fn f() i32 {\n    unsafe exit(5);\n}\n",
    );
    p.mkfile("src/main.spc", "import c1;\n\nfn main() i32 {\n    let v = c1::f();\n    return v;\n}\n");
    assert_eq(cli::superc_in(p.dir(), "run").exit, 5);
}

// A left-associative chain at the parser's limit (4096 operands) nests as deep on its left operand.
// The resolver, the checker, the lowering and the formatter walk the chain without a stack frame per
// operator.
@test
fn operator_chain_at_the_parser_limit_compiles() {
    let p = cli::proj_new();
    let mut src = String::from_str("fn f(x: i32, b: bool) i32 {\n    let s = x");
    for _ in 1..4096 {
        src.push_str(" + x");
    }
    src.push_str(";\n    let c = b");
    for _ in 1..4096 {
        src.push_str(" && b");
    }
    src.push_str(
        ";\n    if c {\n        return s - 4090;\n    }\n    return 0;\n}\n\nfn main() i32 {\n    return f(1, true);\n}\n",
    );
    p.mkfile("main.spc", &src);
    assert(p.native_build("", "main.spc").ok());
    assert_eq(p.run_bin(), 6);
    let mut args = String::from_str("fmt --check \"");
    args.push_str(p.dir());
    args.push_str("/main.spc\"");
    let fr = p.run_raw(&args);
    assert(fr.ok());
}

// Builtin limits and associated constants as const-generic arguments and as patterns emit strict ISO C:
// the instances spell their values, a limit a pattern reads in a wider type is that type's literal,
// integer ranges that cover their type need no catch-all (one after them is an unreachable arm), and
// overlapping ranges match in arm order. The C compiles under -pedantic-errors and -Wtype-limits.
@test
fn qualified_constants_emit_valid_c() {
    if !cli::has_cc() {
        return; // the C compiler builds it
    }
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(struct Lim { pub a: i32 }
extend Lim {
    pub const LO: u8 = 10;
    pub const K: i64 = 7;
}
struct U<const N: u64> { pub x: i32 }
extend<const N: u64> U<N> { pub fn n(self: &Self) u64 { return N; } }
fn off<const N: isize>(x: isize) isize { return x + N; }
fn lo<const N: i64>() i64 { return N; }
fn sign(x: i64) i32 { return switch x { i64::MIN..=-1 => 1, 0 => 2, 1..=i64::MAX => 3 }; }
fn half(x: u64) i32 { return switch x { 0..=i64::MAX => 1, 9223372036854775808..=u64::MAX => 2 }; }
fn all(x: u64) i32 { return switch x { 0..=u64::MAX => 1 }; }
fn byte(x: u8) i32 { return switch x { 0..Lim::LO => 1, Lim::LO..=u8::MAX => 2, _ => 3 }; }
fn pair(x: i32, b: bool) i32 { return switch (x, b) { (0..=5, true) => 1, (3..=10, _) => 2, _ => 3 }; }
fn main() i32 {
    let u = U::<u64::MAX> { x: 0 };
    let a = off::<isize::MAX>(0);
    print("{} {} {} {} {} {} {} {} {} {}\n", a, lo::<Lim::K>(), u.n(), sign(i64::MIN), sign(i64::MAX), half(9223372036854775808), all(0), byte(9), byte(255), pair(4, false));
    return u.x;
}
)",
    );
    let c = p.compile("main.spc");
    assert(c.ok());
    assert(c.out_has("unreachable arm: a previous arm matches every value"));
    assert(p.cc_build("-pedantic-errors -Wtype-limits ").ok());
    let r = p.run_bin_env("SC_LEAK_CHECK=fatal ");
    assert(r.ok() && r.out_shows("9223372036854775807 7 18446744073709551615 1 3 2 1 1 2 2\n"));
}

// The sum of the counts of function `name` in block counts `text` (`name<TAB>count` lines), and its lines.
const fn block_count(text: str, name: str) (u64, u32) {
    let mut sum: u64 = 0;
    let mut n: u32 = 0;
    for line in text.lines() {
        let tab = line.find("\t");
        if tab > 0 && line.slice(0, tab as usize) == name {
            sum += line.slice(tab as usize + 1, line.len()).parse_i64().unwrap() as u64;
            n += 1;
        }
    }
    return (sum, n);
}

// An error path the optimizer moves to a cold function of its own (`lopt::outline_cold`) runs as it did:
// the warm path returns its value, and the error path prints its message and panics.
@test
fn an_outlined_error_path_runs() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::platform::env;

@noinline
fn pick(v: &Vector<u64>, i: usize) u64 {
    if i >= v.len() {
        let msg = format("index {} past the end of a vector of {} items", i, v.len());
        eprintln("{}", msg.as_str());
        panic("bad index");
    }
    return v[i] * 3;
}

fn main() i32 {
    let n = env::get("AT").unwrap().unwrap().as_str().parse_i64().unwrap() as usize;
    let mut v = Vector::<u64>::new();
    for k in 0..10u64 {
        v.push(k);
    }
    return pick(&v, n) as i32;
}
)",
    );
    let r = p.native_build("--profile=release", "main.spc");
    if !r.ok() {
        r.show();
    }
    assert(r.ok(), "the program builds");
    assert_eq(p.run_bin_env("AT=3 ").exit, 9);
    let bad = p.run_bin_env("AT=12 ");
    if !(bad.exit != 0 && bad.out_has("index 12 past the end of a vector of 10 items") && bad.out_has("bad index")) {
        bad.show();
    }
    assert(
        bad.exit != 0 && bad.out_has("index 12 past the end of a vector of 10 items") && bad.out_has("bad index"),
        "the error path",
    );
    p.free();
}

// A program's dyn tables keep only the methods its dyn calls read (`Package::trim_tables`): `name_len`'s
// word in each of the two tables is cleared. A `dyn` value that may reach code built apart keeps every
// word (`DYN_OUT`): one a C function's parameter reaches through a field, an `@export` function's, one
// whose pointer a cast erases, and one a static holds.
const TRIMMED: str = M"(interface Shape {
    fn area(self: &Self) u64;
    fn name_len(self: &Self) u64;
}

struct Sq {
    pub s: u64,
}

struct Tri {
    pub b: u64,
}

extend Sq as Shape {
    fn area(self: &Self) u64 {
        return self.s * self.s;
    }

    fn name_len(self: &Self) u64 {
        return 2;
    }
}

extend Tri as Shape {
    fn area(self: &Self) u64 {
        return self.b / 2;
    }

    fn name_len(self: &Self) u64 {
        return 3;
    }
}

@noinline
fn total(d: &dyn Shape) u64 {
    return d.area();
}

struct Holder {
    pub d: *const Box<dyn Shape>,
}

fn main() i32 {
    let s = Sq { s: 3 };
    let t = Tri { b: 8 };
    return finish(total(&s) + total(&t)) as i32;
}
)";

@test
fn a_dyn_table_keeps_the_methods_dyn_calls_read() {
    let p = cli::proj_new();
    let ends: [str; 5] = [
        "\nfn finish(n: u64) u64 {\n    return n;\n}\n",
        "\nextern \"C\" { fn strlen(s: *const Holder) usize; }\n\nfn finish(n: u64) u64 {\n    let b: Box<dyn Shape> = Box::new(Sq { s: 1 });\n    let h = Holder { d: &b as *const Box<dyn Shape> };\n    let _ = unsafe strlen(&h as *const Holder);\n    return n;\n}\n",
        "\nfn finish(n: u64) u64 {\n    return n;\n}\n\n@export(\"shape_area\")\nfn shape_area(d: &dyn Shape) u64 {\n    return d.area();\n}\n",
        "\nextern \"C\" { fn strlen(s: *const u8) usize; }\n\nfn finish(n: u64) u64 {\n    let b: Box<dyn Shape> = Box::new(Sq { s: 1 });\n    let _ = unsafe strlen(&b as *const Box<dyn Shape> as *const u8);\n    return n;\n}\n",
        "\nstatic mut KEPT: u64 = 0;\n\nstatic mut SEEN: *const Holder = null;\n\nfn finish(n: u64) u64 {\n    unsafe {\n        KEPT = n;\n        if SEEN != null {\n            KEPT += 1;\n        }\n    }\n    return n;\n}\n",
    ];
    let cut: [str; 5] = ["2", "0", "0", "0", "0"];
    for k in 0..5usize {
        p.mkfile("main.spc", format("{}{}", TRIMMED, ends[k]).as_str());
        let r = cli::superc_env_in(
            p.dir(),
            "SC_NATIVE_STATS",
            "1",
            "build --profile=release --out-dir=native main.spc -o bin",
        );
        let want = format("dyn tables: {} method words cleared", cut[k]);
        if !(r.ok() && r.out_shows(&want)) {
            r.show();
        }
        assert(r.ok() && r.out_shows(&want), want.as_str());
        assert_eq(p.run_bin(), 13);
    }
    p.free();
}

// A `-fblock-counts` program also appends each block's executions to the file $SC_BLOCK_PROFILE names, and
// a build that reads that profile (`SC_PROFILE_USE`) marks the blocks the run never entered unlikely
// (`Lower::profile_blocks`), here one that calls a function that ran, gives each branch the odds of its
// edges, and keeps the program's result.
@test
fn a_block_profile_marks_the_blocks_a_run_never_entered() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::platform::env;

@noinline
fn mix(x: u64) u64 {
    return x * 31 + 7;
}

@noinline
fn pick(n: u64) u64 {
    let mut r = mix(n);
    if n > 1000 {
        r = mix(r).wrapping_add(mix(n.wrapping_add(1)));
    }
    return r;
}

fn main() i32 {
    let n = env::get("TURNS").unwrap().unwrap().as_str().parse_i64().unwrap() as u64;
    let mut s: u64 = 0;
    for i in 0..n {
        s = s.wrapping_add(pick(i));
    }
    return (s % 7) as i32;
}
)",
    );
    let r = p.native_build("--profile=release -fblock-counts", "main.spc");
    assert(r.ok(), "the counted program builds");
    let root = p.dir();
    let prof = format("{}/prof.txt", root);
    let prof2 = format("{}/prof2.txt", root);
    let run = p.run_bin_env(format("TURNS=10 SC_BLOCK_PROFILE={} ", prof.as_str()).as_str());
    let run2 = p.run_bin_env(format("TURNS=1010 SC_BLOCK_PROFILE={} ", prof2.as_str()).as_str());
    let text = cli::read_text(&prof);
    let at = text.as_str().find("main__pick\t");
    assert(at >= 0 && text.as_str().slice(at as usize, text.len()).find(" 0") >= 0, text.as_str());
    let env = format("{} SC_LIR_PRINT=pick", prof.as_str());
    let u = cli::superc_env_in(root, "SC_PROFILE_USE", &env, "build --profile=release --out-dir=used main.spc -o bin");
    assert(u.ok() && u.text().contains(": unlikely"), "a block the run never entered is unlikely");
    assert_eq(p.run_bin_env("TURNS=10 ").exit, run.exit);
    // A run that enters the block 9 times in 1010 gives its branch those odds (`Lower::profile_odds`).
    let env2 = format("{} SC_LIR_PRINT=pick", prof2.as_str());
    let u2 = cli::superc_env_in(
        root,
        "SC_PROFILE_USE",
        &env2,
        "build --profile=release --out-dir=used2 main.spc -o bin",
    );
    assert(u2.ok() && u2.text().contains(", b2 odds 583"), "the branch's odds");
    assert_eq(p.run_bin_env("TURNS=1010 ").exit, run2.exit);
    p.free();
}

// A `-fblock-counts` program appends each function's Core IR block executions at exit to the file
// $SC_BLOCK_COUNTS names, `%p` in it the process id: a function called n times counts n times its blocks,
// a loop of n turns grows its function's count by the same amount per turn, and a second run appends.
@test
fn block_counts_count_each_functions_blocks() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::platform::env;

@noinline
fn step(x: u64) u64 {
    return x ^ 0x5A;
}

@noinline
fn spin(n: u64) u64 {
    let mut s: u64 = 0;
    for i in 0..n {
        s ^= step(i);
    }
    return s;
}

fn main() i32 {
    let n = env::get("TURNS").unwrap().unwrap().as_str().parse_i64().unwrap() as u64;
    return (spin(n) == 12345) as i32;
}
)",
    );
    let r = p.native_build("-fblock-counts", "main.spc");
    if !r.ok() {
        r.show();
    }
    assert(r.ok(), "the counted program builds");
    let root = p.dir();
    let mut texts = Vector::<String>::new();
    for n in [0, 10, 20] {
        let path = format("{}/c{}.txt", root, n);
        let run = p.run_bin_env(format("TURNS={} SC_BLOCK_COUNTS={} ", n, path.as_str()).as_str());
        assert_eq(run.exit, 0);
        texts.push(cli::read_text(&path));
    }
    let (s0, _) = block_count(&texts[0], "main__step");
    let (s10, _) = block_count(&texts[1], "main__step");
    let (s20, _) = block_count(&texts[2], "main__step");
    assert(s0 == 0 && s10 > 0 && s20 == 2 * s10, "a function called n times counts its blocks n times");
    let (l0, _) = block_count(&texts[0], "main__spin");
    let (l10, _) = block_count(&texts[1], "main__spin");
    let (l20, _) = block_count(&texts[2], "main__spin");
    assert(l0 > 0 && l10 > l0 && l20 - l10 == l10 - l0, "each turn of a loop counts its blocks once more");
    // A second run appends to the file.
    let again = format("{}/c10.txt", root);
    assert_eq(p.run_bin_env(format("TURNS=10 SC_BLOCK_COUNTS={} ", again.as_str()).as_str()).exit, 0);
    let at = cli::read_text(&again);
    let (twice, lines) = block_count(&at, "main__step");
    assert(twice == 2 * s10 && lines == 2, "a second run appends its counts");
    // `%p` is the process id.
    assert_eq(p.run_bin_env(format("TURNS=1 SC_BLOCK_COUNTS={}/p%p.txt ", root).as_str()).exit, 0);
    let mut named = false;
    let mut d = fs::read_dir(root).unwrap();
    while let Some(Ok(e)) = d.next() {
        let nm = e.name;
        if nm.starts_with("p") && nm.ends_with(".txt") {
            let digits = nm.slice(1, nm.len() - 4);
            named = digits.len() != 0 && digits.parse_i64().is_some();
        }
    }
    assert(named, "the file is named by the process id");
    p.free();
}

// Per-thread `-fblock-counts` buffers produce exact totals across both joined OS threads (`thread_exit`
// merge) and coroutine scheduler workers (both shut down under `SC_LEAK_CHECK=fatal` and still alive at
// `atexit` `dump`) with zero lost increments.
@test
fn block_counts_are_exact_across_parallel_threads() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::platform::env;
import std::parallel::runtime as rt;
import std::parallel::sync as sync;
import std::parallel::thread as thread;

@noinline
fn step(x: u64) u64 {
    return x ^ 0x5A;
}

@noinline
fn spin(n: u64) u64 {
    let mut s: u64 = 0;
    for i in 0..n {
        s ^= step(i);
    }
    return s;
}

fn main() i32 {
    let mut handles = Vector::<thread::JoinHandle<u64>>::new();
    for _ in 0..4 {
        handles.push(thread::spawn(fn() u64 {
            return spin(25000);
        }));
    }
    let mut acc: u64 = 0;
    while handles.len() > 0 {
        acc ^= handles.pop().unwrap().join();
    }
    rt::set_worker_count(4);
    let wg = sync::WaitGroup::new();
    wg.add(4);
    for _ in 0..4 {
        let wgc = wg.clone();
        launch || {
            let _ = spin(25000);
            wgc.done();
        };
    }
    wg.wait();
    if env::get("SHUTDOWN").unwrap().unwrap().as_str() == "1" {
        rt::shutdown();
    }
    return (acc == 12345) as i32;
}
)",
    );
    let r = p.native_build("--profile=release -fblock-counts", "main.spc");
    if !r.ok() {
        r.show();
    }
    assert(r.ok(), "the parallel counted program builds");
    let path1 = format("{}/par1.txt", p.dir());
    let run1 = p.run_bin_env(format("SHUTDOWN=1 SC_LEAK_CHECK=fatal SC_BLOCK_COUNTS={} ", path1.as_str()).as_str());
    assert_eq(run1.exit, 0);
    let text1 = cli::read_text(&path1);
    let (steps1, _) = block_count(&text1, "main__step");
    // 4 OS threads * 25,000 + 4 launched tasks * 25,000 = 200,000 exact calls of 1-block `step`.
    assert_eq(steps1, 200000);
    let path2 = format("{}/par2.txt", p.dir());
    let run2 = p.run_bin_env(format("SHUTDOWN=0 SC_LEAK_CHECK=0 SC_BLOCK_COUNTS={} ", path2.as_str()).as_str());
    assert_eq(run2.exit, 0);
    let text2 = cli::read_text(&path2);
    let (steps2, _) = block_count(&text2, "main__step");
    assert_eq(steps2, 200000);
    p.free();
}

// `--opt-report[=PATH]` emits deterministic JSONL covering vectorization (applied + missed with
// reason), inlining (applied + missed with reason), and bounds checks (eliminated + kept with
// reason), bypasses emit-stamp reuse, and produces byte-identical binaries to a plain build.
@test
fn opt_report_jsonl_and_byte_identity() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/main.spc",
        M"(fn tiny_add(a: i32, b: i32) i32 {
    return a + b;
}

@noinline
fn noinl_fn(x: i32) i32 {
    return x * 3 + 1;
}

@noinline
fn many_args(
    a0: i64, a1: i64, a2: i64, a3: i64, a4: i64, a5: i64, a6: i64, a7: i64,
    a8: i64, a9: i64, a10: i64, a11: i64, a12: i64, a13: i64, a14: i64, a15: i64,
    a16: i64, a17: i64, a18: i64, a19: i64, a20: i64, a21: i64, a22: i64, a23: i64,
) i64 {
    return a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15 + a16 + a17 + a18 + a19 + a20 + a21 + a22 + a23;
}

@noinline
fn sum_vec(a: []i32) i32 {
    let mut s: i32 = 0;
    for i in 0..a.len() {
        s = s.wrapping_add(a[i]);
    }
    return s;
}

@noinline
fn dep_loop(a: []mut i32) i32 {
    let mut s: i32 = 0;
    for i in 1..a.len() {
        a[i] = a[i - 1] + 1;
        s = s + a[i];
    }
    return s;
}

@noinline
fn dynamic_read(a: []i32, idx: usize) i32 {
    return a[idx];
}

fn main() i32 {
    let mut arr = [1, 2, 3, 4, 5, 6, 7, 8];
    let x = tiny_add(sum_vec(arr[0..8]), noinl_fn(2));
    let y = dep_loop(arr[0..8]);
    let z = dynamic_read(arr[0..8], 3);
    let m = many_args(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24);
    return if m == 300 && x + y + z > 0 { 0 } else { 1 };
}
)",
    );
    let bin = format("{}/bin", p.dir());
    let rep1 = format("{}/rep1.jsonl", p.dir());
    let rep4 = format("{}/rep4.jsonl", p.dir());

    let r0 = p.native_build("-O2", "");
    assert(r0.ok(), "plain build succeeds");
    let b0 = cli::read_text(&bin);

    // Re-building immediately with `--opt-report` must bypass `.emit_stamp` and match bytes exactly.
    let r1 = p.native_build(format("-O2 --jobs=1 --opt-report={}", rep1.as_str()).as_str(), "");
    assert(r1.ok(), "opt-report jobs=1 build succeeds");
    let b1 = cli::read_text(&bin);
    assert_eq(b0.len(), b1.len());
    assert(b0.as_str() == b1.as_str(), "--opt-report must not change compiled bytes");

    let r4 = p.native_build(format("-O2 --jobs=4 --opt-report={}", rep4.as_str()).as_str(), "");
    assert(r4.ok(), "opt-report jobs=4 build succeeds");
    let b4 = cli::read_text(&bin);
    assert(b0.as_str() == b4.as_str(), "--opt-report --jobs=4 must not change compiled bytes");

    let t1 = cli::read_text(&rep1);
    let t4 = cli::read_text(&rep4);
    assert(t1.len() != 0, "opt-report is non-empty");
    assert(t1.as_str() == t4.as_str(), "--jobs=1 and --jobs=4 opt-reports must be byte-identical");

    // Every line is a JSON object with required keys.
    let mut lines = t1.as_str().split("\n");
    loop {
        let lo = lines.next();
        if lo.is_none() {
            break;
        }
        let ln = lo.unwrap();
        if ln.len() == 0 {
            continue;
        }
        assert(ln.starts_with("{\"pass\":") && ln.ends_with("}"), "valid JSONL line");
    }

    let s = t1.as_str();
    assert(
        s.contains("\"pass\":\"vectorize\",\"status\":\"applied\",\"function\":\"sum_vec\""),
        "vectorized loop reported",
    );
    assert(s.contains("\"lanes\":"), "vectorized loop reports lane count");
    assert(
        s.contains("\"pass\":\"vectorize\",\"status\":\"missed\",\"function\":\"dep_loop\""),
        "rejected loop reported",
    );
    assert(
        s.contains("\"pass\":\"inline\",\"status\":\"applied\"") && s.contains("\"callee\":\"tiny_add\""),
        "inlined call reported",
    );
    assert(
        s.contains("\"pass\":\"inline\",\"status\":\"missed\"") && s.contains("\"reason\":\"noinline\""),
        "missed noinline call reported",
    );
    assert(s.contains("\"pass\":\"bounds_check\",\"status\":\"eliminated\""), "eliminated bounds check reported");
    assert(
        s.contains("\"pass\":\"bounds_check\",\"status\":\"kept\",\"function\":\"dynamic_read\"") && s.contains(
            "\"reason\":\"unknown_index\"",
        ),
        "kept bounds check reported with reason",
    );

    // Verify the compiled binary actually executes cleanly (including 24-arg call).
    let run = p.run_bin_env("");
    assert_eq(run.exit, 0);
    p.free();
}
