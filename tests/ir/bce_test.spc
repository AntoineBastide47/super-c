// Bounds-check normalization and elimination:
// safety cases panic at the semantic operation, removal cases inspect the generated C for the
// explicit check calls, and the verifier rejects malformed check operations. Dynamic values are
// derived from argv so compile-time evaluation cannot fold the failing access away.
import tests::harness as h;
import tests::cli_harness as cli;
import ast::ast as *;
import ir::core as ir;
import ir::verify as irv;
import lexer::token as tok;
import driver_shim as shim;
import module::loader as loader;
import resolver::resolver as res;
import typechecker::typechecker as tc;
import ir::interp as iri;
import ir::lower as irl;
import prove::prove as prv;

// How many times `needle` occurs in `code`.
const fn occurrences(code: str, needle: str) usize {
    let mut n: usize = 0;
    let mut rest = code;
    loop {
        let at = rest.find(needle);
        if at < 0 {
            return n;
        }
        n += 1;
        rest = rest.slice(at as usize + needle.len(), rest.len());
    }
}

// How many checks of the kind `kind` names a snippet's C spells; any other `kind` counts as itself. A
// structural view's check calls the runtime helper `kind` names; a std container's check is the panic
// guard of its `index` method, inlined (its message, counted once per panic site by the literal's
// first spelling: a `str` literal spells its text twice) or called. "__sc_bounds(": an element check;
// "__sc_bounds_group(": a group, a coalesced check or a widened guard (`__sc_fits`), whose one panic
// message is the group's, not an element check's; "__sc_range(": a range check.
const fn check_count(code: str, kind: str) usize {
    if kind == "__sc_bounds_group(" {
        return occurrences(code, kind) + occurrences(code, "__sc_fits(");
    }
    if kind == "__sc_range(" {
        return occurrences(code, kind) + occurrences(code, "[a..b]: range out of bounds\",") + occurrences(
            code,
            "__index_range(",
        );
    }
    if kind == "__sc_bounds(" {
        let n = occurrences(code, kind) + occurrences(code, "[i]: index out of bounds\",") + occurrences(
            code,
            "__index(",
        );
        let g = occurrences(code, "__sc_fits(");
        if n < g {
            return 0;
        }
        return n - g;
    }
    return occurrences(code, kind);
}

// Does the snippet's C spell a check of kind `kind` (`check_count`)?
const fn spelled(c: &h::CompiledC, kind: str) bool {
    return c.code != null && check_count(unsafe str::from_cstr(c.code), kind) != 0;
}

// Check `kind` inside C function `def` of an already-compiled `code`.
fn check_in_fn(label: str, code: str, def: str, kind: str, present: bool) {
    let body = h::c_fn(code, def);
    if check_count(body, kind) != 0 != present {
        eprintln("{}", body);
    }
    assert(check_count(body, kind) != 0 == present, label);
}

fn expect_c_user_absent(label: str, src: str, needle: str) {
    let c = h::compile_c_user(src);
    assert(c.ok(), label);
    if spelled(&c, needle) {
        eprintln("{}", unsafe str::from_cstr(c.code));
    }
    assert(!spelled(&c, needle), label);
}

// Program `s` as a batch module: its one `fn main(argv: Vector<str>) i32` renamed `case_main`, public
// and `@noinline`, so it stays a function of its own.
fn case_module(s: str) String {
    let head = "fn main(argv: Vector<str>) i32 {\n";
    let mut at: isize = -1;
    let mut i: usize = 0;
    while i + head.len() <= s.len() {
        if (i == 0 || s.byte_at(i - 1) == b'\n') && s.slice(i, i + head.len()) == head {
            assert(at < 0, "one main per program");
            at = i as isize;
        }
        i += 1;
    }
    assert(at >= 0, "the program has `fn main(argv: Vector<str>) i32`");
    let mut m = String::from_str(s.slice(0, at as usize));
    m.push_str("@noinline\npub fn case_main(argv: Vector<str>) i32 {\n");
    m.push_str(s.slice(at as usize + head.len(), s.len()));
    return m;
}

// The root over modules `case_0` .. `case_<n-1>`: dispatches by the trailing CLI argument so each
// case sees `argv.len() == 1` on both native and wasm targets.
fn case_root(n: usize) String {
    let mut root = String::new();
    let mut arms = String::new();
    for k in 0..n {
        root.format_into("import case_{};\n", k);
        arms.format_into("    if k == {} {{\n        return case_{}::case_main(a);\n    }}\n", k, k);
    }
    root.format_into(
        "fn main(argv: Vector<str>) i32 {{\n    let mut a = argv;\n    let k = a.pop().unwrap().parse_i64().unwrap();\n{}    return 99;\n}}\n",
        arms.as_str(),
    );
    return root;
}

// Build `cases` (`(label, src, code, trap)`) once under `opts` (passed directly to `h::diff_build_in`
// without mutating process env) and verify each case's exit code or trap message.
fn run_env_batch(opts: []str, cases: [](str, str, i32, str)) {
    let p = h::diff_proj();
    for k in 0..cases.len() {
        let (_, src, _, _) = cases[k];
        let m = case_module(src);
        p.mkfile(format("case_{}.spc", k).as_str(), &m);
    }
    p.mkfile("main.spc", case_root(cases.len()).as_str());
    let b = h::diff_build_in(p, opts);
    if !b.built {
        eprintln("env batch build failed:\n{}", b.diag.as_str());
    }
    assert(b.built, "env batch builds");
    for k in 0..cases.len() {
        let (label, _, code, trap) = cases[k];
        let arg = format("{}", k);
        let r = h::diff_run(&b, &arg);
        let ok = if trap.len() == 0 {
            r.exit == code
        } else {
            r.exit != 0 && r.err.contains(trap)
        };
        if !ok {
            eprintln("{}: exit {}: {}", label, r.exit, r.err.as_str());
        }
        assert(ok, label);
    }
}

fn safety_element_checks(b: &mut h::ExitBatch) {
    // Element index equal to the length.
    b.add_trap(
        "index == len panics",
        "fn main(argv: Vector<str>) i32 {\n    let a: [i32; 2] = [1, 2];\n    let s: []i32 = a[0..2];\n    let i = argv.len() + 1; // == 2 at runtime\n    return s[i];\n}\n",
        "index out of bounds",
    );
    // Empty view element access.
    b.add_trap(
        "empty view access panics",
        "fn main(argv: Vector<str>) i32 {\n    let a: [i32; 2] = [1, 2];\n    let s: []i32 = a[0..0];\n    let i = argv.len() - 1; // == 0\n    return s[i];\n}\n",
        "index out of bounds",
    );
    // A signed index below a constant bound may be negative: a lane and an array element check it.
    b.add_trap(
        "a negative lane index below the lane count panics",
        "fn main(argv: Vector<str>) i32 {\n    let v = Simd::<i32, 8>::splat(3);\n    let i = 0 - argv.len() as i32; // == -1\n    if i < 8 {\n        return v[i];\n    }\n    return 0;\n}\n",
        "index out of bounds",
    );
    b.add_trap(
        "a negative array index below the length panics",
        "fn main(argv: Vector<str>) i32 {\n    let a: [i32; 8] = [1, 2, 3, 4, 5, 6, 7, 8];\n    let i = 0 - argv.len() as i64; // == -1\n    if i < 8 {\n        return a[i];\n    }\n    return 0;\n}\n",
        "index out of bounds",
    );
    b.add_trap(
        "a negative index below a value equal to the length panics",
        "fn main(argv: Vector<str>) i32 {\n    let a: [i32; 8] = [1, 2, 3, 4, 5, 6, 7, 8];\n    let i = 0 - argv.len() as i64; // == -1\n    let n = argv.len() as i64 + 7; // == 8\n    if n == 8 && i < n {\n        return a[i];\n    }\n    return 0;\n}\n",
        "index out of bounds",
    );
    // A valid dynamic access still works.
    b.add(
        "valid dynamic access",
        "fn main(argv: Vector<str>) i32 {\n    let a: [i32; 3] = [7, 8, 9];\n    let s: []i32 = a[0..3];\n    let i = argv.len() - 1; // == 0\n    return s[i] - 7;\n}\n",
        0,
    );
}

fn safety_range_checks(b: &mut h::ExitBatch) {
    // Exclusive range with start > end.
    b.add_trap(
        "start > end panics",
        "fn main(argv: Vector<str>) i32 {\n    let a: [i32; 4] = [1, 2, 3, 4];\n    let s: []i32 = a[0..4];\n    let lo = argv.len() + 2; // == 3\n    let t: []i32 = s[lo..1];\n    return t.len() as i32;\n}\n",
        "range out of bounds",
    );
    // Exclusive range with end > len.
    b.add_trap(
        "end > len panics",
        "fn main(argv: Vector<str>) i32 {\n    let a: [i32; 4] = [1, 2, 3, 4];\n    let s: []i32 = a[0..4];\n    let hi = argv.len() + 4; // == 5\n    let t: []i32 = s[0..hi];\n    return t.len() as i32;\n}\n",
        "range out of bounds",
    );
    // Inclusive range with end == len.
    b.add_trap(
        "inclusive end == len panics",
        "fn main(argv: Vector<str>) i32 {\n    let a: [i32; 4] = [1, 2, 3, 4];\n    let s: []i32 = a[0..4];\n    let hi = argv.len() + 3; // == 4\n    let t: []i32 = s[0..=hi];\n    return t.len() as i32;\n}\n",
        "range out of bounds",
    );
    // inclusive range with end == usize::MAX: `end + 1` must NOT wrap past the check.
    b.add_trap(
        "inclusive end == usize::MAX panics",
        "fn main(argv: Vector<str>) i32 {\n    let a: [i32; 4] = [1, 2, 3, 4];\n    let s: []i32 = a[0..4];\n    let hi = 0xFFFFFFFFFFFFFFFFu64 as usize - 1 + argv.len(); // == usize::MAX\n    let t: []i32 = s[0..=hi];\n    return t.len() as i32;\n}\n",
        "range out of bounds",
    );
    // A range whose length subtraction would underflow without the ordered check.
    b.add_trap(
        "underflowing range panics",
        "fn main(argv: Vector<str>) i32 {\n    let a: [i32; 4] = [1, 2, 3, 4];\n    let s: []i32 = a[0..4];\n    let lo = argv.len() + 3; // == 4\n    let t: []i32 = s[lo..2];\n    return t.len() as i32;\n}\n",
        "range out of bounds",
    );
    // Valid inclusive range still slices.
    b.add(
        "valid inclusive range",
        "fn main(argv: Vector<str>) i32 {\n    let a: [i32; 4] = [1, 2, 3, 4];\n    let s: []i32 = a[0..4];\n    let hi = argv.len() + 1; // == 2\n    let t: []i32 = s[0..=hi];\n    return t.len() as i32 - 3;\n}\n",
        0,
    );
}

fn safety_mutation_and_zst(b: &mut h::ExitBatch) {
    // A vector mutation between the proof and the access keeps the (passing) check honest.
    b.add(
        "mutation between proof and access",
        "fn main(argv: Vector<str>) i32 {\n    let mut v = Vector::<i32>::new();\n    v.push(5);\n    let n = v.len() - argv.len() + 1; // == 1\n    v.push(6);\n    return v[n] - 6;\n}\n",
        0,
    );
    // Zero-sized elements use logical lengths: in-range works, out-of-range panics.
    b.add(
        "zst logical length in range",
        "struct Z {}\nfn main(argv: Vector<str>) i32 {\n    let mut v = Vector::<Z>::new();\n    v.push(Z {});\n    v.push(Z {});\n    let i = argv.len(); // == 1\n    let _ = v[i];\n    return v.len() as i32 - 2;\n}\n",
        0,
    );
    b.add_trap(
        "zst logical length out of range panics",
        "struct Z {}\nfn main(argv: Vector<str>) i32 {\n    let mut v = Vector::<Z>::new();\n    v.push(Z {});\n    let i = argv.len() + 1; // == 2\n    let _ = v[i];\n    return 0;\n}\n",
        "index out of bounds",
    );
    // A view of zero-sized elements may be usize::MAX long: after `s[i]` passed, `i + 2` overflows and
    // traps before the next guard; a widened guard must not panic with the index message first.
    b.add_trap(
        "an overflow past a zero-sized element traps first",
        "struct Z {}\nfn main(argv: Vector<str>) i32 {\n    let zs = Z {};\n    let s = unsafe Slice::<Z> { ptr: &zs, len: usize::MAX };\n    let i = usize::MAX - argv.len(); // == usize::MAX - 1\n    let a = &s[i];\n    let b = &s[i + 2];\n    let _ = a;\n    let _ = b;\n    return 0;\n}\n",
        "attempt to add with overflow",
    );
}

// Fixed-array checks from the facts of `&&` conditions, at another offset, through one value, and
// a range check from the facts of its bounds; the length of `[T; N]` is the constant N.
@test
fn removal_array_constant_bounds() {
    let SRC: str = M"(fn two(m: &[[i32; 8]; 4], i: usize, j: usize) i32 {
    if i < 4 && j < 8 {
        return m[i][j];
    }
    return 0;
}
fn prev(a: &[i32; 16], i: usize) i32 {
    if i >= 1 && i <= 16 {
        return a[i - 1];
    }
    return 0;
}
fn via(a: &[i32; 16], i: usize, n: usize) i32 {
    if n == 16 && i < n {
        return a[i];
    }
    return 0;
}
fn part(a: &[i32; 16], lo: usize, hi: usize) usize {
    if lo <= hi && hi <= 16 {
        return a[lo..hi].len();
    }
    return 0;
}
fn upto(a: &[i32; 16], lo: usize, hi: usize) usize {
    if lo <= hi && hi < 16 {
        return a[lo..=hi].len();
    }
    return 0;
}
fn even(a: &[i32; 16]) i32 {
    let mut s = 0;
    let mut i: usize = 0;
    while i < 16 {
        s += a[i] + a[i + 1];
        i += 2;
    }
    return s;
}
fn odd(a: &[i32; 16], i0: usize) i32 {
    let mut s = 0;
    let mut i = i0;
    while i < 16 {
        s += a[i] + a[i + 1];
        i += 2;
    }
    return s;
}
fn bce_clamp(a: &[i32; 16], i: i64) i32 {
    let mut k = i;
    if k < 0 {
        k = 0;
    }
    if k > 15 {
        k = 15;
    }
    return a[k];
}
)";
    let c = h::compile_c_user(SRC);
    assert(c.ok(), "array constant bounds compile");
    let code = unsafe str::from_cstr(c.code);
    check_in_fn("an `&&` of constant bounds", code, "int32_t two(", "__sc_bounds(", false);
    check_in_fn("a bound at another offset", code, "int32_t prev(", "__sc_bounds(", false);
    check_in_fn("a bound through one value", code, "int32_t via(", "__sc_bounds(", false);
    check_in_fn("a range from its bounds' facts", code, "size_t part(", "__sc_range(", false);
    check_in_fn("an inclusive range from its bounds' facts", code, "size_t upto(", "__sc_range(", false);
    check_in_fn("an inclusive range end check", code, "size_t upto(", "__sc_bounds(", false);
    // A counter of stride 2 from 0 below 16 is at most 14: `i + 1` is in bounds; from 1 it is not.
    check_in_fn("a stride rounds the bound down", code, "int32_t even(", "__sc_bounds(", false);
    check_in_fn("an unknown phase keeps the check", code, "int32_t odd(", "__sc_bounds(", true);
    // A signed index clamped on two branches: each literal lands at the index's width.
    check_in_fn("a signed clamp", code, "int32_t bce_clamp(", "__sc_bounds(", false);
}

// Std guards a debug build proves: where overflow traps a computed `i + 1` is exact (`i + 1 < len`
// bounds `i`), `n - 1 - k` is at most `n - 1` below `len`, `1 <= len - 1` after `4 <= len`, and the
// minimum with `len - 1` after a non-empty test.
@test
fn removal_slice_offsets() {
    let SRC: str = M"(fn bce_pairs(a: []i32) i32 {
    let mut s = 0;
    let mut i: usize = 0;
    while i + 1 < a.len() {
        s += a[i] * a[i + 1];
        i += 2;
    }
    return s;
}
fn bce_rev(a: []i32) i32 {
    let n = a.len();
    let mut s = 0;
    for k in 0..n {
        s += a[n - 1 - k];
    }
    return s;
}
fn bce_inner(a: []i32) usize {
    if a.len() < 4 {
        return 0;
    }
    return a[1..a.len() - 1].len();
}
fn bce_lastmin(a: []i32, i: usize) i32 {
    if a.len() == 0 {
        return 0;
    }
    return a[i.min(a.len() - 1)];
}
fn bce_minif(a: []i32, i: usize) i32 {
    if a.len() == 0 {
        return 0;
    }
    let j = if i < a.len() - 1 {
        i
    } else {
        a.len() - 1
    };
    return a[j];
}
fn bce_minlen(a: []i32, i: usize) i32 {
    if a.len() == 0 {
        return 0;
    }
    let j = if i < a.len() - 1 {
        i
    } else {
        a.len()
    };
    return a[j];
}
fn bce_rows(m: &Vector<Vector<i32>>) i32 {
    let mut s: i32 = 0;
    for i in 0..m.len() {
        for j in 0..m[i].len() {
            s += m[i][j];
        }
    }
    return s;
}
fn bce_moved(m: &Vector<Vector<i32>>, d: usize) i32 {
    let mut s: i32 = 0;
    for i0 in 0..m.len() {
        let mut i = i0;
        let n = m[i].len();
        i = (i + d) % m.len();
        for j in 0..n {
            s += m[i][j];
        }
    }
    return s;
}
fn bce_win(a: []i32, k: usize) i32 {
    let mut s: i32 = 0;
    if k > a.len() {
        return 0;
    }
    for i in 0..(a.len() - k + 1) {
        s += a[i + k - 1];
    }
    return s;
}
fn bce_winend(a: []i32, k: usize) i32 {
    let mut s: i32 = 0;
    if k > a.len() {
        return 0;
    }
    for i in 0..(a.len() - k + 1) {
        s += a[i + k];
    }
    return s;
}
fn bce_winmoved(a: []i32, k0: usize, d: usize) i32 {
    let mut k = k0;
    if k > a.len() {
        return 0;
    }
    let n = a.len() - k + 1;
    k = k + d;
    let mut s: i32 = 0;
    for i in 0..n {
        s += a[i + k - 1];
    }
    return s;
}
fn bce_bs(a: []i32, x: i32) usize {
    let mut lo: usize = 0;
    let mut hi: usize = a.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if a[mid] < x {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return lo;
}
fn bce_bsa(a: &[i32; 16], x: i32) usize {
    let mut lo: usize = 0;
    let mut hi: usize = 16;
    while lo < hi {
        let mid = lo + ((hi - lo) >> 1);
        if a[mid] < x {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return lo;
}
fn bce_bslo(a: []i32, x: i32, d: usize) usize {
    let mut lo: usize = 0;
    let mut hi: usize = a.len();
    while lo < hi {
        lo = lo + d;
        let mid = (lo + hi) / 2;
        if a[mid] < x {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return lo;
}
fn bce_bsle(a: []i32, x: i32) usize {
    let mut lo: usize = 0;
    let mut hi: usize = a.len();
    while lo <= hi {
        let mid = lo + (hi - lo) / 2;
        if a[mid] < x {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return lo;
}
fn bce_bsgap(a: []i32, lo0: usize) i32 {
    let mut lo = lo0;
    let hi: usize = a.len();
    if lo + 1 < hi {
        let d = hi - lo;
        lo = lo + 1;
        let mid = lo + d / 2;
        return a[mid];
    }
    return 0;
}
fn bce_win_strict(a: []i32, i: usize) i32 {
    let n = a.len();
    let mut s: i32 = 0;
    if i < n {
        for k in 0..n - i {
            s += a[i + k];
        }
    }
    return s;
}
fn bce_win_sym(a: []i32, b: []i32) i32 {
    let al = a.len();
    let bl = b.len();
    if bl > al {
        return 0;
    }
    let off = al - bl;
    let mut s: i32 = 0;
    for i in 0..bl {
        s += a[off + i] + b[i];
    }
    return s;
}
fn bce_win_off(a: []i32) i32 {
    let n = a.len();
    let mut i: usize = 0;
    let mut s: i32 = 0;
    while i + 8 <= n {
        for k in 0..8usize {
            s += a[i + k];
        }
        i += 8;
    }
    return s;
}
fn bce_win_off_oob(a: []i32) i32 {
    let n = a.len();
    let mut i: usize = 0;
    let mut s: i32 = 0;
    while i + 8 <= n {
        for k in 0..9usize {
            s += a[i + k];
        }
        i += 8;
    }
    return s;
}
fn bce_eq_len_field(a: []i32, b: []i32) i32 {
    if a.len() != b.len() {
        return 0;
    }
    let mut s: i32 = 0;
    for i in 0..a.len() {
        s += a[i] + b[i];
    }
    return s;
}
)";
    let c = h::compile_c_user(SRC);
    assert(c.ok(), "slice offset cases compile");
    let code = unsafe str::from_cstr(c.code);
    check_in_fn("a step-2 pair loop", code, "int32_t bce_pairs(", "__sc_bounds(", false);
    check_in_fn("a step-2 pair loop needs no widened guard", code, "int32_t bce_pairs(", "__sc_bounds_group(", false);
    check_in_fn("a reverse index", code, "int32_t bce_rev(", "__sc_bounds(", false);
    check_in_fn("an inner range", code, "size_t bce_inner(", "__sc_range(", false);
    check_in_fn("a minimum with the last index", code, "int32_t bce_lastmin(", "__sc_bounds(", false);
    check_in_fn("a minimum with two length reads", code, "int32_t bce_minif(", "__sc_bounds(", false);
    check_in_fn("a length on the false side keeps the check", code, "int32_t bce_minlen(", "__sc_bounds(", true);
    check_in_fn("the rows of a vector of vectors", code, "int32_t bce_rows(", "__sc_bounds(", false);
    check_in_fn("a row index written between keeps the check", code, "int32_t bce_moved(", "__sc_bounds(", true);
    check_in_fn("a window's last element", code, "int32_t bce_win(", "__sc_bounds(", false);
    check_in_fn("one past a window keeps the check", code, "int32_t bce_winend(", "__sc_bounds(", true);
    check_in_fn(
        "a width written after the difference keeps the check",
        code,
        "int32_t bce_winmoved(",
        "__sc_bounds(",
        true,
    );
    check_in_fn("a binary search", code, "size_t bce_bs(", "__sc_bounds(", false);
    check_in_fn("a binary search of an array", code, "size_t bce_bsa(", "__sc_bounds(", false);
    check_in_fn("a write of `lo` before the midpoint keeps the check", code, "size_t bce_bslo(", "__sc_bounds(", true);
    check_in_fn("an inclusive search keeps the check", code, "size_t bce_bsle(", "__sc_bounds(", true);
    check_in_fn(
        "a write of `lo` between the midpoint's parts keeps the check",
        code,
        "int32_t bce_bsgap(",
        "__sc_bounds(",
        true,
    );
    check_in_fn("strict window tail loop", code, "int32_t bce_win_strict(", "__sc_bounds(", false);
    check_in_fn("symmetric window suffix loop", code, "int32_t bce_win_sym(", "__sc_bounds(", false);
    check_in_fn("bounded-offset window chunk loop", code, "int32_t bce_win_off(", "__sc_bounds(", false);
    check_in_fn(
        "bounded-offset past chunk width keeps the check",
        code,
        "int32_t bce_win_off_oob(",
        "__sc_bounds(",
        true,
    );
    check_in_fn("equal slice len fields propagate", code, "int32_t bce_eq_len_field(", "__sc_bounds(", false);
}

@test
fn removal_canonical_loops() {
    let SRC: str = M"(pub struct T { pub c: Array<u8, 256> }
fn sum_in(s: []i32) i32 {
    let mut t = 0;
    for v in s { t += v; }
    return t;
}
fn sum_range(s: []i32) i32 {
    let mut t = 0;
    for i in 0..s.len() { t += s[i]; }
    return t;
}
fn get_guard(s: []i32, i: usize) i32 {
    if i < s.len() {
        return s[i];
    }
    return 0;
}
fn all_slice(s: []i32) []i32 { return s[0..s.len()]; }
@noinline
pub fn at_byte(t: &T, b: u8) u8 {
    return t.c[b as usize];
}
@noinline
pub fn add7(a: &mut [i32; 1024]) {
    for i in 0..1024 {
        a[i] = a[i] + 7;
    }
}
)";
    let c = h::compile_c_user(SRC);
    assert(c.ok(), "canonical loops compile");
    let code = unsafe str::from_cstr(c.code);
    check_in_fn("for-in-slice loop has no bounds call", code, "int32_t sum_in(", "__sc_bounds(", false);
    check_in_fn("indexed range loop has no bounds call", code, "int32_t sum_range(", "__sc_bounds(", false);
    check_in_fn("dominating guard proves access", code, "int32_t get_guard(", "__sc_bounds(", false);
    check_in_fn("full-view slice has no range call", code, "Slice__i32 all_slice(", "__sc_range(", false);
    check_in_fn("a byte index into 256 elements", code, "at_byte(", "__sc_bounds(", false);
    check_in_fn("an i32 counter from 0 into 1024 elements", code, "add7(", "__sc_bounds(", false);
}

@test
fn removal_keeps_unproved() {
    let SRC: str = M"(struct W<'a> { pub s: []'a i32 }
fn poke() {}
fn get_dyn(s: []i32, i: usize) i32 { return s[i]; }
fn get_mut(v: &mut Vector<i32>, i: usize) i32 {
    if i < v.len() {
        v.push(0);
        return (*v)[i];
    }
    return 0;
}
fn get_fn_ref(w: &mut W, i: usize) i32 {
    if i < w.s.len() {
        let f: fn() = poke;
        f();
        return w.s[i];
    }
    return 0;
}
fn get_fn_local(s: []i32, i: usize) i32 {
    if i < s.len() {
        let f: fn() = poke;
        f();
        return s[i];
    }
    return 0;
}
@noinline
pub fn at_signed(a: &[i32; 8], i: i32) i32 {
    if i < 8 {
        return a[i];
    }
    return 0;
}
@noinline
pub fn at_signed_neg1(a: &[i32; 8], i: i32) i32 {
    if i >= -1 && i < 8 {
        return a[i];
    }
    return 0;
}
fn cut_dyn(s: []i32, a: usize, b: usize) []i32 { return s[a..b]; }
fn cut_hi_only(s: []i32, lo: usize, hi: usize) []i32 {
    if hi <= s.len() {
        return s[lo..hi];
    }
    return s;
}
)";
    let c = h::compile_c_user(SRC);
    assert(c.ok(), "unproved cases compile");
    let code = unsafe str::from_cstr(c.code);
    check_in_fn("unproved index keeps its check", code, "int32_t get_dyn(", "__sc_bounds(", true);
    check_in_fn(
        "mutating call between guard and access keeps the check",
        code,
        "int32_t get_mut(",
        "__sc_bounds(",
        true,
    );
    check_in_fn(
        "a fn-value call between guard and access keeps the check",
        code,
        "int32_t get_fn_ref(",
        "__sc_bounds(",
        true,
    );
    check_in_fn("a fn-value call cannot reach a local view", code, "int32_t get_fn_local(", "__sc_bounds(", false);
    check_in_fn("a signed index that may be negative keeps its check", code, "at_signed(", "__sc_bounds(", true);
    check_in_fn("off-by-one signed lower bound (-1) keeps its check", code, "at_signed_neg1(", "__sc_bounds(", true);
    check_in_fn("dynamic range keeps its check", code, "Slice__i32 cut_dyn(", "__sc_range(", true);
    check_in_fn(
        "range with hi <= len but unknown lo <= hi keeps its check",
        code,
        "Slice__i32 cut_hi_only(",
        "__sc_range(",
        true,
    );
}

fn check_body(opers: u32) ir::CoreBody {
    let mut b = ir::CoreBody::new(DefId { module: 0, node: 0 }, 0);
    let mut bt = b.unseal();
    let ut = Ast::builtin(BuiltinType::BT_USIZE);
    let l = bt.add_local(
        ir::LocalDecl {
            ty: ut,
            storage: ir::LS_TEMP,
            is_mutable: false,
            span: tok_span(),
            decl: NODE_NONE,
            item: DefId { module: 0, node: NODE_NONE },
            name_off: 0,
            name_len: 0,
            dkind: ir::LK_NONE,
        },
    );
    bt.places.push(ir::Place { base: l, proj_start: 0, proj_len: 0, ty: ut });
    bt.constants.push(
        ir::Constant { kind: ir::CK_INT, ty: ut, val: 0, raw: tok_span(), item: DefId { module: 0, node: NODE_NONE } },
    );
    bt.operands.push(ir::Operand { kind: ir::OP_CONST, data: 0, ty: ut });
    bt.oper_pool.push(0);
    bt.oper_pool.push(0);
    bt.rvalues.push(
        ir::Rvalue {
            kind: ir::RV_INTRINSIC,
            a: 0,
            b: opers,
            c: ir::IN_BOUNDS,
            target: ut,
            item: DefId { module: 0, node: NODE_NONE },
        },
    );
    bt.statements.push(ir::Statement { kind: ir::ST_ASSIGN, place: 0, rvalue: 0, a: 0, span: tok_span() });
    let blk = bt.add_block();
    bt.blocks[blk as usize].stmt_start = 0;
    bt.blocks[blk as usize].stmt_len = 1;
    bt.blocks[blk as usize].term.kind = ir::TM_RETURN;
    bt.blocks[blk as usize].sealed = true;
    b.seal(bt);
    return b;
}

const fn tok_span() tok::Span {
    return tok::Span { start: 0, end: 0 };
}

@test
fn verifier_rejects_malformed_checks() {
    // Wrong operand count.
    let bad = check_body(1);
    assert_eq(irv::verify(&bad, 4096, null), "check-operand-count");
    // Operand range past the pool.
    let mut bad2 = check_body(2);
    let mut bt = bad2.unseal();
    bt.oper_pool.truncate(1);
    assert_eq(irv::verify_tables(&bt), "check-operand-out-of-range");
    // A well-formed check verifies.
    let good = check_body(2);
    assert_eq(irv::verify(&good, 4096, null), "");
}

fn expect_c_user_present(label: str, src: str, needle: str) {
    let c = h::compile_c_user(src);
    assert(c.ok(), label);
    if !spelled(&c, needle) {
        eprintln("{}", unsafe str::from_cstr(c.code));
    }
    assert(spelled(&c, needle), label);
}

fn affine_guard_removes_check(b: &mut h::ExitBatch) {
    // the exact `k + 1` value proven by the dominating guard re-proves at the access.
    let SRC: str = "fn main(argv: Vector<str>) i32 {\n    let mut v = Vector::<i32>::new();\n    for i in 0..64 {\n        v.push(i);\n    }\n    let k = argv.len() + 20;\n    let mut s = 0;\n    if k + 1 < v.len() {\n        s += v[k + 1];\n    }\n    return s - 22;\n}\n";
    expect_c_user_absent("affine guard removes the body check", SRC, "__sc_bounds(");
    b.add("affine guard behavior", SRC, 0);
}

fn coalescing_groups_adjacent_checks(b: &mut h::ExitBatch) {
    // Three adjacent accesses collapse to ONE group check at the first site.
    let SRC: str = "fn main(argv: Vector<str>) i32 {\n    let mut v = Vector::<i32>::new();\n    for i in 0..64 {\n        v.push(i);\n    }\n    let j = argv.len() + 40;\n    let x = v[j];\n    let y = v[j + 1];\n    let z = v[j + 2];\n    return x + y + z - 126;\n}\n";
    let c = h::compile_c_user(SRC);
    assert(c.ok(), "coalescing snippet compiles");
    assert(spelled(&c, "__sc_bounds_group("), "group check emitted");
    assert(!spelled(&c, "__sc_bounds("), "no per-element checks in the group");
    b.add("group behavior", SRC, 0);
    // Where overflow traps (opt-level 0 and 1), a sum between two members panics first when it
    // overflows: the group stops before it, and the program traps on the overflow.
    let SUM: str = "fn main(argv: Vector<str>) i32 {\n    let a: [i32; 4] = [1, 2, 3, 2147483647];\n    let j = argv.len() + 2; // == 3: a[j + 1] is out of bounds\n    let x = a[j];\n    let t = x + 1;\n    return t + a[j + 1];\n}\n";
    b.add_trap("an overflow between two members traps first", SUM, "attempt to add with overflow");
}

const COALESCING_PANIC_PARITY_SRC: str = "fn main(argv: Vector<str>) i32 {\n    let mut v = Vector::<i32>::new();\n    for i in 0..64 {\n        v.push(i);\n    }\n    let j = argv.len() + 61; // == 62: j + 2 is out of bounds\n    let mut s = 0;\n    s += v[j] + v[j + 1] + v[j + 2];\n    return s;\n}\n";

fn coalescing_panic_parity_cases(b: &mut h::ExitBatch) {
    // A failing group panics (earlier site, same panic class); disabled BCE panics too.
    b.add_trap("group check panics", COALESCING_PANIC_PARITY_SRC, "index out of bounds");
}

// A program's own container: its `index` checks its own length field, as std's do.
const BUF: str = M"(struct Buf {
    pub ptr: *const i32,
    pub n: usize,
}
extend Buf as Index<i32, []i32> {
    pub fn index(self: &Self, i: usize) &i32 {
        if i >= self.n {
            panic("Buf[i]: index out of bounds");
        }
        return &unsafe self.ptr[i];
    }
    pub fn index_range(self: &Self, r: Range<usize>) []i32 {
        return unsafe Slice::<i32> { ptr: self.ptr + r.start, len: r.end - r.start };
    }
}
)";

@test
fn guard_widening_groups_any_container() {
    // Three guards over one root and one length, with pure code between: one group test at the first,
    // and the member guards fold, for std's Vector and for the program's own container alike.
    let SRC = format(
        "{}fn tri_user(b: &Buf, j: usize) i32 {{\n    let x = b[j];\n    let y = b[j + 1];\n    let z = b[j + 2];\n    return x + y + z;\n}}\nfn tri_vec(v: &Vector<i32>, j: usize) i32 {{\n    let x = v[j];\n    let y = v[j + 1];\n    let z = v[j + 2];\n    return x + y + z;\n}}\nfn tri_sum(v: &Vector<i32>, j: usize) i32 {{\n    return v[j] + v[j + 1] + v[j + 2];\n}}\nfn sum_user(b: &Buf) i32 {{\n    let mut s = 0;\n    for i in 0..b.n {{\n        s += b[i];\n    }}\n    return s;\n}}\n",
        BUF,
    );
    let c = h::compile_c_user(&SRC);
    assert(c.ok(), "guard widening cases compile");
    let code = unsafe str::from_cstr(c.code);
    check_in_fn("a user container's guards widen", code, "int32_t tri_user(", "__sc_bounds_group(", true);
    check_in_fn("no member guard of a user container", code, "int32_t tri_user(", "__sc_bounds(", false);
    check_in_fn("a Vector's guards widen", code, "int32_t tri_vec(", "__sc_bounds_group(", true);
    check_in_fn("no member guard of a Vector", code, "int32_t tri_vec(", "__sc_bounds(", false);
    // Where overflow traps, the sum `v[j] + v[j + 1]` can panic before the third guard: it keeps its own.
    check_in_fn("a trapping sum stops the widening", code, "int32_t tri_sum(", "__sc_bounds(", true);
    // A loop bounded by the container's own length field proves its guard.
    check_in_fn("a user container's loop guard folds", code, "int32_t sum_user(", "__sc_bounds(", false);
}

fn guard_widening_keeps_its_panic(b: &mut h::ExitBatch) {
    // The widened test fails with the guards' own panic, and only where a member would.
    let SRC = format(
        "{}fn tri(b: &Buf, j: usize) i32 {{\n    return b[j] + b[j + 1] + b[j + 2];\n}}\nfn main(argv: Vector<str>) i32 {{\n    let mut v = Vector::<i32>::new();\n    for i in 0..64 {{\n        v.push(i);\n    }}\n    let b = Buf {{ ptr: v.as_ptr(), n: v.len() }};\n    return tri(&b, argv.len() + 60) - 186;\n}}\n",
        BUF,
    );
    b.add("the last member in range", &SRC, 0);
    let BAD = SRC.replace("argv.len() + 60", "argv.len() + 61");
    b.add_trap("the last member out of range", &BAD, "panic: Buf[i]: index out of bounds");
}

@test
fn guard_widening_stops_at_effects_and_other_panics() {
    let SRC = format(
        "{}fn f_store(b: &Buf, j: usize, out: &mut i32) i32 {{\n    let x = b[j];\n    *out = x;\n    return x + b[j + 1];\n}}\nfn g_same(s: []i32, j: usize) i32 {{\n    if j >= s.len() {{\n        panic(\"out\");\n    }}\n    if j + 1 >= s.len() {{\n        panic(\"out\");\n    }}\n    return 0;\n}}\nfn g_differ(s: []i32, j: usize) i32 {{\n    if j >= s.len() {{\n        panic(\"first\");\n    }}\n    if j + 1 >= s.len() {{\n        panic(\"second\");\n    }}\n    return 0;\n}}\n",
        BUF,
    );
    let c = h::compile_c_user(&SRC);
    assert(c.ok(), "guard widening effect cases compile");
    let code = unsafe str::from_cstr(c.code);
    check_in_fn("no group across a store", code, "int32_t f_store(", "__sc_bounds_group(", false);
    check_in_fn("each guard stays across a store", code, "int32_t f_store(", "__sc_bounds(", true);
    check_in_fn("one panic: the guards widen", code, "int32_t g_same(", "__sc_fits(", true);
    check_in_fn("two panics: no widening", code, "int32_t g_differ(", "__sc_fits(", false);
}

fn coalescing_blocked_by_mutation(b: &mut h::ExitBatch) {
    // A growth call between the accesses invalidates the group: per-element checks stay.
    let SRC: str = "fn main(argv: Vector<str>) i32 {\n    let mut v = Vector::<i32>::new();\n    for i in 0..64 {\n        v.push(i);\n    }\n    let j = argv.len() + 40;\n    let mut s = 0;\n    s += v[j];\n    v.push(64);\n    s += v[j + 1];\n    return s - 83;\n}\n";
    let c = h::compile_c_user(SRC);
    assert(c.ok(), "blocked group snippet compiles");
    assert(!spelled(&c, "__sc_bounds_group("), "no group across a mutating call");
    assert(spelled(&c, "__sc_bounds("), "per-element checks retained");
    b.add("blocked group behavior", SRC, 0);
}

fn t_resolve(p: &mut loader::Package, i: usize) bool {
    let pkg = p as *const loader::Package;
    let m = &mut p.modules[i];
    let src = m.source.as_str().ptr() as *const char;
    let len = m.source.len();
    let mut r = res::Resolver::new(
        unsafe &mut *(m.ast.get_mut() as *mut Ast),
        unsafe str::from_raw(src as *const u8, len),
        pkg,
    );
    r.resolve();
    let had = r.has_errors();
    if had {
        r.log_errors();
    }
    return !had;
}

fn t_typecheck(p: &mut loader::Package, i: usize) bool {
    let pkg = p as *mut loader::Package;
    let m = &mut p.modules[i];
    let src = m.source.as_str().ptr() as *const char;
    let len = m.source.len();
    let mut t = tc::TypeChecker::new(m.ast.get_mut(), unsafe str::from_raw(src as *const u8, len), pkg);
    t.check();
    let had = t.has_errors();
    if had {
        t.log_errors();
    }
    return !had;
}

fn typed_package(src: str) loader::Package {
    let mut p = loader::package_from_source(src, "std", unsafe shim::sc_host_platform());
    assert(p.ok, "snippet parses");
    let pkg = (&mut p) as *mut loader::Package;
    let mut cirv = iri::interp_new(pkg);
    p.cir = &mut cirv;
    let n = p.modules.len();
    let mut ok = true;
    for i in 0..n {
        ok = t_resolve(&mut p, i) && ok;
    }
    assert(ok, "snippet resolves");
    for i in 0..n {
        ok = t_typecheck(&mut p, i) && ok;
    }
    assert(ok, "snippet typechecks");
    p.cir = null;
    return p;
}

fn find_fn(p: &loader::Package, name: str) NodeId {
    let u = p.modules.len() - 1;
    let a = p.module_ast_const(u as ModuleId);
    let src = p.modules.at(u).source.as_str();
    let items = a.at_const(a.root).as_data.program.items;
    for i in 0..items.len {
        let nid = a.list(items)[i as usize];
        if a.at_const(nid).kind != NodeKind::NODE_FUNCTION {
            continue;
        }
        let sp = a.at_const(a.ext(nid).function.name).as_data.name.text;
        if src.slice(sp.start as usize, sp.end as usize) == name {
            return nid;
        }
    }
    return NODE_NONE;
}

@test
fn verifier_rejects_unchecked_projection() {
    let p = typed_package("pub fn f(v: Simd<i32, 4>, i: usize) i32 {\n    return v[i];\n}\n");
    let node = find_fn(&p, "f");
    assert(node != NODE_NONE, "f found");
    let u = (p.modules.len() - 1) as ModuleId;
    let mut lw = irl::Lowerer::new(&p, u, node);
    assert(lw.lower_fn(node), "body lowers");
    let tp = p.module_ast_const(u).type_bound();
    assert_eq(irv::verify(&lw.body, tp, &p), "");
    // corrupt: route the projection operand through the raw `i` parameter, not the check result.
    let mut hit = false;
    let mut bt = lw.body.unseal();
    for j in 0..bt.projections.len() {
        if bt.projections.at(j).kind != ir::PJ_INDEX_OP {
            continue;
        }
        let old = *bt.operands.at(bt.projections.at(j).data as usize);
        let il = lw.body.returns + 1; // locals: return slots, then params v, i
        bt.places.push(ir::Place { base: il, proj_start: 0, proj_len: 0, ty: old.ty });
        bt.operands.push(ir::Operand { kind: ir::OP_COPY, data: bt.places.len() as u32 - 1, ty: old.ty });
        bt.projections[j].data = bt.operands.len() as u32 - 1;
        hit = true;
    }
    lw.body.seal(bt);
    assert(hit, "an indexed projection exists");
    assert_eq(irv::verify(&lw.body, tp, &p), "index-not-checked");
}

@test
fn verifier_rejects_unvalidated_slice_end() {
    let p = typed_package(
        "pub fn g(v: [i32; 4], a2: usize, b2: usize) usize {\n    let t: []i32 = unsafe v[a2..b2];\n    return t.len();\n}\n",
    );
    let node = find_fn(&p, "g");
    assert(node != NODE_NONE, "g found");
    let u = (p.modules.len() - 1) as ModuleId;
    let mut lw = irl::Lowerer::new(&p, u, node);
    assert(lw.lower_fn(node), "body lowers");
    let tp = p.module_ast_const(u).type_bound();
    assert_eq(irv::verify(&lw.body, tp, &p), "");
    // corrupt: hand RV_SLICE the raw `b2` parameter instead of the validated exclusive end.
    let mut hit = false;
    let mut bt = lw.body.unseal();
    for j in 0..bt.rvalues.len() {
        if bt.rvalues.at(j).kind != ir::RV_SLICE {
            continue;
        }
        let old = *bt.operands.at(bt.rvalues.at(j).item.node as usize);
        let bl = lw.body.returns + 2; // locals: return slots, then params v, a2, b2
        bt.places.push(ir::Place { base: bl, proj_start: 0, proj_len: 0, ty: old.ty });
        bt.operands.push(ir::Operand { kind: ir::OP_COPY, data: bt.places.len() as u32 - 1, ty: old.ty });
        bt.rvalues[j].item.node = bt.operands.len() as u32 - 1;
        hit = true;
    }
    lw.body.seal(bt);
    assert(hit, "a slice rvalue exists");
    assert_eq(irv::verify(&lw.body, tp, &p), "slice-end-not-validated");
}

@test
fn inline_fold_canonical_at_loop() {
    // The inlined Vector::at guard folds against the cached loop bound: the inlined element load
    // stays in `sum`, no call to `Vector::at` remains, and no panic branch survives.
    let c = h::compile_c_user(
        "@noinline\nfn sum(v: &Vector<i32>) i32 {\n    let mut t = 0;\n    for i in 0..v.len() {\n        t += *v.at(i);\n    }\n    return t;\n}\nfn main(argv: Vector<str>) i32 {\n    let mut v = Vector::<i32>::new();\n    v.push(1);\n    v.push(2);\n    return sum(&v) - 3 - (argv.len() as i32 - 1);\n}\n",
    );
    assert(c.ok(), "canonical at() loop compiles");
    let body = h::c_fn(unsafe str::from_cstr(c.code), "int32_t sum(");
    assert(!body.contains("__at("), "Vector::at is inlined into sum");
    assert(body.contains("ptr["), "inlined Vector::at element read is present in sum");
    assert(!body.contains("Vector::at: index out of bounds"), "canonical at() loop folds its guard");
}

@test
fn inline_unproven_and_mutated_at_keep_guard() {
    let c = h::compile_c_user(
        "fn get(v: &Vector<i32>, k: usize) i32 {\n    return *v.at(k);\n}\nfn poke(v: &mut Vector<i32>) i32 {\n    let mut t = 0;\n    for i in 0..v.len() {\n        v.push(0);\n        t += *v.at(i);\n    }\n    return t;\n}\n",
    );
    assert(c.ok(), "unproven and mutating at() compile");
    let code = unsafe str::from_cstr(c.code);
    assert(
        h::c_fn(code, "int32_t get(").contains("Vector::at: index out of bounds"),
        "inlined guard keeps the panic message",
    );
    assert(h::c_fn(code, "int32_t poke(").contains("Vector::at: index out of bounds"), "mutation keeps the guard");
}

const INLINE_PARITY_SRC: str = "fn main(argv: Vector<str>) i32 {\n    let mut v = Vector::<i32>::new();\n    for k in 0..10 {\n        v.push(k);\n    }\n    let mut t = 0;\n    for i in 0..v.len() {\n        t += *v.at(i);\n    }\n    let mut s = String::new();\n    s.push_str(\"ab\");\n    t += s.len() as i32;\n    return t - 47 - (argv.len() as i32 - 1);\n}\n";
const INLINE_PARITY_BAD: str = "fn main(argv: Vector<str>) i32 {\n    let mut v = Vector::<i32>::new();\n    v.push(1);\n    return *v.at(argv.len() + 5);\n}\n";
const SIG_PARITY_SRC: str = "@noinline\nfn peek(v: &Vector<i32>) i32 {\n    if v.len() > 2 {\n        return *v.at(0);\n    }\n    return 0;\n}\nfn main(argv: Vector<str>) i32 {\n    let mut v = Vector::<i32>::new();\n    for i in 0..8 {\n        v.push(i);\n    }\n    let mut s = 0;\n    let k = argv.len() + 3;\n    if k < v.len() {\n        s += peek(&v);\n        s += v[k];\n    }\n    return s - 4 - (argv.len() as i32 - 1);\n}\n";
const SIG_PARITY_BAD: str = "@noinline\nfn peek(v: &Vector<i32>) i32 {\n    return v.len() as i32;\n}\nfn main(argv: Vector<str>) i32 {\n    let mut v = Vector::<i32>::new();\n    v.push(1);\n    let k = argv.len() + 4;\n    let _ = peek(&v);\n    return v[k];\n}\n";

fn default_mode_parity_cases(b: &mut h::ExitBatch) {
    b.add("inline+fold on", INLINE_PARITY_SRC, 0);
    b.add_trap("oob panics (inline+fold on)", INLINE_PARITY_BAD, "index out of bounds");
    b.add("sig on", SIG_PARITY_SRC, 0);
    b.add_trap("sig on, oob panics", SIG_PARITY_BAD, "index out of bounds");
}

// Batched parity under each BCE/inliner disable switch: passes env flags directly to child builds
// via `h::diff_build_in` without mutating process env.
@test
fn env_flag_parity() {
    run_env_batch(
        ["SC_BCE=0"],
        [
            ("coalescing: SC_BCE=0 panics identically", COALESCING_PANIC_PARITY_SRC, 0, "index out of bounds"),
            ("inline: SC_BCE=0", INLINE_PARITY_SRC, 0, ""),
            ("sig: SC_BCE=0", SIG_PARITY_SRC, 0, ""),
        ],
    );
    run_env_batch(
        ["SC_BCE_DISABLE=fold"],
        [("fold off", INLINE_PARITY_SRC, 0, ""), ("oob panics (fold off)", INLINE_PARITY_BAD, 0, "index out of bounds")],
    );
    run_env_batch(
        ["SC_BCE_DISABLE=sig"],
        [("sig off", SIG_PARITY_SRC, 0, ""), ("sig off, oob panics", SIG_PARITY_BAD, 0, "index out of bounds")],
    );
    run_env_batch(
        ["SC_INLINE=0"],
        [
            ("inline off", INLINE_PARITY_SRC, 0, ""),
            ("inline off, oob panics", INLINE_PARITY_BAD, 0, "index out of bounds"),
            ("sig on, inline off", SIG_PARITY_SRC, 0, ""),
            ("sig on, inline off, oob panics", SIG_PARITY_BAD, 0, "index out of bounds"),
        ],
    );
    run_env_batch(
        ["SC_INLINE=0", "SC_BCE_DISABLE=fold"],
        [
            ("inline off, fold off", INLINE_PARITY_SRC, 0, ""),
            ("oob panics (inline off, fold off)", INLINE_PARITY_BAD, 0, "index out of bounds"),
        ],
    );
    run_env_batch(
        ["SC_INLINE=0", "SC_BCE_DISABLE=sig"],
        [
            ("sig off, inline off", SIG_PARITY_SRC, 0, ""),
            ("sig off, inline off, oob panics", SIG_PARITY_BAD, 0, "index out of bounds"),
        ],
    );
}

fn inline_omitted_aggregate_members(b: &mut h::ExitBatch) {
    // Spelled-count array literals carry IR_NONE oper-pool entries: the splice must keep them.
    b.add(
        "inlined callee with omitted aggregate members",
        "fn mk(x: i32) [i32; 4] {\n    let a: [i32; 4] = [[0] = x];\n    return a;\n}\nfn main(argv: Vector<str>) i32 {\n    let a = mk(argv.len() as i32);\n    return a[0] + a[1] + a[2] + a[3] - 1;\n}\n",
        0,
    );
}

@test
fn sig_fact_survives_readonly_call() {
    // A shared-reference helper between the guard and the access cannot resize the vector, so the
    // guard fact survives and the check proves away.
    expect_c_user_absent(
        "read-only call keeps the guard fact",
        "@noinline\nfn peek(v: &Vector<i32>) i32 {\n    if v.len() > 2 {\n        return *v.at(0);\n    }\n    return 0;\n}\nfn main(argv: Vector<str>) i32 {\n    let mut v = Vector::<i32>::new();\n    for i in 0..8 {\n        v.push(i);\n    }\n    let mut s = 0;\n    let k = argv.len() + 3;\n    if k < v.len() {\n        s += peek(&v);\n        s += v[k];\n    }\n    return s - 4 - (argv.len() as i32 - 1);\n}\n",
        "__sc_bounds(",
    );
}

@test
fn sig_mut_call_kills() {
    // A &mut argument names the vector: its facts die at the call and the check stays.
    let c = h::compile_c_user(
        "@noinline\nfn grow(v: &mut Vector<i32>) {\n    v.push(9);\n}\nfn main(argv: Vector<str>) i32 {\n    let mut v = Vector::<i32>::new();\n    v.push(1);\n    v.push(2);\n    let k = argv.len() - 1;\n    if k < v.len() {\n        grow(&mut v);\n        return v[k] - 1;\n    }\n    return 1;\n}\n",
    );
    assert(c.ok(), "mut-call snippet compiles");
    assert(spelled(&c, "__sc_bounds("), "a &mut call kills the guard fact");
}

@test
fn sig_raw_arg_kills() {
    // A raw-pointer argument is unclassifiable: the call writes anything the pointer reaches. A
    // pointer to the vector itself reaches its length.
    let c = h::compile_c_user(
        "@noinline\nfn taker(p: *mut Vector<i32>) i32 {\n    return unsafe (*p).len() as i32;\n}\nfn main(argv: Vector<str>) i32 {\n    let mut v = Vector::<i32>::new();\n    v.push(1);\n    v.push(2);\n    let q = &mut v as *mut Vector<i32>;\n    let k = argv.len() - 1;\n    if k < v.len() {\n        let t = taker(q);\n        return v[k] - t;\n    }\n    return 1;\n}\n",
    );
    assert(c.ok(), "raw-arg snippet compiles");
    assert(spelled(&c, "__sc_bounds("), "a raw-pointer argument keeps the check");
}

@test
fn sig_static_kills() {
    // A static collection is reachable from any callee: transparency never keeps its facts.
    let c = h::compile_c_user(
        "static mut G: str = \"abcd\";\n@noinline\nfn shrink() {\n    unsafe {\n        G = \"a\";\n    }\n}\nfn main(argv: Vector<str>) i32 {\n    let k = argv.len() + 1;\n    if k < unsafe G.len() {\n        shrink();\n        return unsafe G[k] as i32 - 99;\n    }\n    return 1;\n}\n",
    );
    assert(c.ok(), "static snippet compiles");
    assert(spelled(&c, "__sc_bounds("), "a static collection keeps its check across calls");
}

@test
fn sig_escaped_ref_kills() {
    // A &mut stored into memory escapes: later calls kill the escaped root even when their own
    // arguments are harmless.
    let c = h::compile_c_user(
        "struct Slot<'a> {\n    pub m: &'a mut Vector<i32>,\n}\n@noinline\nfn touch() i32 {\n    return 1;\n}\n@noinline\nfn use_slot(s: &Slot) i32 {\n    return s.m.len() as i32;\n}\nfn main(argv: Vector<str>) i32 {\n    let mut v = Vector::<i32>::new();\n    v.push(1);\n    v.push(2);\n    let k = argv.len() - 1;\n    let mut out = 0;\n    {\n        let s = Slot { m: &mut v };\n        out += use_slot(&s);\n    }\n    if k < v.len() {\n        let t = touch();\n        return v[k] + out - t - 2;\n    }\n    return 1;\n}\n",
    );
    assert(c.ok(), "escaped-ref snippet compiles");
    assert(spelled(&c, "__sc_bounds("), "an escaped &mut keeps the check across later calls");
}

@test
fn sig_held_target_kills() {
    let SRC: str = M"(struct G<'a> {
    v: &'a mut Vector<i32>,
}
extend<'a> G<'a> as Free {
    fn free(self: &mut Self) {
        self.v.clear();
    }
}
struct H {
    p: *mut Vector<i32>,
}
struct P {
    a: i32,
    b: i32,
}
struct W {
    p: *mut Vector<i32>,
}
@noinline
fn clear(h: &H) {
    unsafe {
        (*h.p).clear();
    }
}
@noinline
fn peek(v: &mut Vector<i32>) P {
    return P { a: v[0], b: 1 };
}
@noinline
fn wrap(v: &mut Vector<i32>) W {
    return W { p: v as *mut Vector<i32> };
}
@noinline
fn other() {
}
fn f_drop(v: &mut Vector<i32>, i: usize) i32 {
    if i < v.len() {
        {
            let _g = G { v: v };
        }
        return v[i];
    }
    return 0;
}
fn f_ptr(p: *mut Vector<i32>, i: usize) i32 {
    let h = H { p: p };
    if i < unsafe (*p).len() {
        clear(&h);
        return unsafe (*p)[i];
    }
    return 0;
}
fn bce_peek(v: &mut Vector<i32>, i: usize) i32 {
    let p = peek(v);
    if i < v.len() {
        other();
        return v[i] + p.a;
    }
    return 0;
}
fn bce_wrap(v: &mut Vector<i32>, i: usize) i32 {
    let w = wrap(v);
    if i < v.len() {
        other();
        return v[i] + unsafe (*w.p).len() as i32;
    }
    return 0;
}
fn bce_cmp(p: *mut Vector<i32>, i: usize) i32 {
    if p != null && i < unsafe (*p).len() {
        other();
        return unsafe (*p)[i];
    }
    return 0;
}
fn bce_cast(p: *mut Vector<i32>, i: usize) i32 {
    let q = p as *mut u8;
    if q != null && i < unsafe (*p).len() {
        other();
        return unsafe (*p)[i];
    }
    return 0;
}
fn bce_off(p: *mut Vector<i32>, i: usize) i32 {
    let q = unsafe (p + 0);
    if q != null && i < unsafe (*p).len() {
        other();
        return unsafe (*p)[i];
    }
    return 0;
}
fn bce_addr(w: &mut Vector<i32>, i: usize) i32 {
    let mut v = Vector::<i32>::new();
    let p = &mut v as *mut Vector<i32>;
    let h = H { p: p };
    if i < w.len() {
        other();
        return w[i] + unsafe (*h.p).len() as i32;
    }
    return 0;
}
)";
    let c = h::compile_c_user(SRC);
    assert(c.ok(), "sig_held_target_kills compiles");
    let code = unsafe str::from_cstr(c.code);
    check_in_fn("a guard's drop kills its target's length", code, "int32_t f_drop(", "__sc_bounds(", true);
    check_in_fn("a held pointer's callee kills its target's length", code, "int32_t f_ptr(", "__sc_bounds(", true);
    check_in_fn("a callee that keeps nothing keeps the facts", code, "int32_t bce_peek(", "__sc_bounds(", false);
    check_in_fn("a callee whose result holds the pointer kills them", code, "int32_t bce_wrap(", "__sc_bounds(", true);
    check_in_fn("a compared pointer stays", code, "int32_t bce_cmp(", "__sc_bounds(", false);
    check_in_fn("a compared cast stays", code, "int32_t bce_cast(", "__sc_bounds(", false);
    check_in_fn("a compared offset stays", code, "int32_t bce_off(", "__sc_bounds(", false);
    check_in_fn("a held raw address escapes its place only", code, "int32_t bce_addr(", "__sc_bounds(", false);
}

@test
fn asm_write_kills_bounds_facts() {
    let c = h::compile_c_user(
        M"(fn get_idx(s: []i32, k0: usize) i32 {
    let mut k = k0 * 2;
    if k < s.len() {
        unsafe { asm("" : "=r"(k) : "0"(100usize)); }
        return s[k];
    }
    return 0;
}
fn get_mem(argv: Vector<str>) i32 {
    let mut v = Vector::<i32>::new();
    for i in 0..8 {
        v.push(i);
    }
    let k = argv.len() + 3;
    let p = &mut v as *mut Vector<i32>;
    if k < v.len() {
        unsafe { asm("" : : "r"(p) : "memory"); }
        return v[k];
    }
    return 0;
}
)",
    );
    assert(c.ok(), "asm kill cases compile");
    let code = unsafe str::from_cstr(c.code);
    check_in_fn("asm output rewrites the index", code, "int32_t get_idx(", "__sc_bounds(", true);
    check_in_fn("asm writes the length through a pointer", code, "int32_t get_mem(", "__sc_bounds(", true);
}

const JOIN_VERSIONS_ARE_PATH_SOUND_SRC: str = "fn get(v: []i32, s0: usize, c: bool) i32 {\n    let big = s0 + 100;\n    let mut x = s0;\n    if c {\n        x = s0;\n    } else {\n        x = big;\n    }\n    if x < v.len() {\n        return v[big];\n    }\n    return 7;\n}\nfn main(argv: Vector<str>) i32 {\n    let mut w = Vector::<i32>::new();\n    w.push(1);\n    w.push(2);\n    return get(w[0..2], argv.len() - 1, true);\n}\n";

@test
fn join_versions_are_path_sound() {
    // After a join, the guard on `x` says nothing about `big`, whatever branch the walk saw last.
    expect_c_user_present("the unrelated access keeps its check", JOIN_VERSIONS_ARE_PATH_SOUND_SRC, "__sc_bounds(");
    let c = h::compile_c_user(
        "fn get_or(s: []i32, i: usize, c: bool) i32 {\n    if c || i < s.len() {\n        return s[i];\n    }\n    return 0;\n}\nfn get_and(s: []i32, i: usize, c: bool) i32 {\n    if c && i < s.len() {\n        return s[i];\n    }\n    return 0;\n}\n",
    );
    assert(c.ok(), "or/and guard cases compile");
    let code = unsafe str::from_cstr(c.code);
    check_in_fn("an or-condition keeps the check", code, "int32_t get_or(", "__sc_bounds(", true);
    check_in_fn("an and-condition proves the access", code, "int32_t get_and(", "__sc_bounds(", false);
}

fn join_versions_are_path_sound_cases(b: &mut h::ExitBatch) {
    b.add_trap("the unrelated access panics", JOIN_VERSIONS_ARE_PATH_SOUND_SRC, "index out of bounds");
}

const LOOP_HEADER_KILLS_LENGTHS_THE_LOOP_WRITES_SRC: str = "fn main(argv: Vector<str>) i32 {\n    let mut v = Vector::<i32>::new();\n    for k in 0..argv.len() + 2 {\n        v.push(k as i32);\n    }\n    let n = v.len();\n    let mut i: usize = 0;\n    let mut x = 0;\n    while i < n {\n        x += v[i];\n        let _ = v.pop();\n        i += 1;\n    }\n    return x;\n}\n";

@test
fn loop_header_kills_lengths_the_loop_writes() {
    // The bound read before the loop is stale on the second iteration once the body pops.
    expect_c_user_present(
        "the popped vector keeps its check",
        LOOP_HEADER_KILLS_LENGTHS_THE_LOOP_WRITES_SRC,
        "__sc_bounds(",
    );
}

fn loop_header_kills_lengths_the_loop_writes_cases(b: &mut h::ExitBatch) {
    b.add_trap("the stale bound panics", LOOP_HEADER_KILLS_LENGTHS_THE_LOOP_WRITES_SRC, "index out of bounds");
    // A call that is not inlined changes what its elided `&mut` receiver borrows (`w.drop_last()`).
    b.add_trap(
        "an elided mutable receiver kills the bound",
        "struct W { pub v: Vector<i32> }\nextend W {\n    @noinline\n    fn drop_last(self: &mut W) {\n        let _ = self.v.pop();\n    }\n}\nfn main(argv: Vector<str>) i32 {\n    let mut w = W { v: Vector::<i32>::new() };\n    for k in 0..argv.len() + 2 {\n        w.v.push(k as i32);\n    }\n    let n = w.v.len();\n    let mut i: usize = 0;\n    let mut x = 0;\n    while i < n {\n        x += w.v[i];\n        w.drop_last();\n        i += 1;\n    }\n    return x;\n}\n",
        "index out of bounds",
    );
}

fn interval_facts_remove_strided_checks(b: &mut h::ExitBatch) {
    // `n = len - len % 4` is a multiple of 4 below the length and `i` steps by 4 from 0, so
    // `i + 3 < n <= len` for every access of the unrolled body.
    let SRC: str = "fn sum4(s: []i32) i32 {\n    let n = s.len() - s.len() % 4;\n    let mut t = 0;\n    let mut i: usize = 0;\n    while i < n {\n        t += s[i] + s[i + 1] + s[i + 2] + s[i + 3];\n        i += 4;\n    }\n    return t;\n}\nfn main(argv: Vector<str>) i32 {\n    let mut v = Vector::<i32>::new();\n    for k in 0..argv.len() + 9 {\n        v.push(k as i32);\n    }\n    return sum4(v[0..v.len()]) - 28;\n}\n";
    let c = h::compile_c_user(SRC);
    assert(c.ok(), "strided sum compiles");
    assert(!spelled(&c, "__sc_bounds("), "no element check");
    assert(!spelled(&c, "__sc_bounds_group("), "no group check");
    b.add("strided sum", SRC, 0);
}

fn interval_join_keeps_the_hull(b: &mut h::ExitBatch) {
    // `k` is 2 or 5 after the join and the length is at least 8 past the guard.
    let SRC: str = "fn hull(s: []i32, c: bool) i32 {\n    if s.len() < 8 {\n        return 0;\n    }\n    let k: usize = if c {\n        2\n    } else {\n        5\n    };\n    return s[k];\n}\nfn masked(s: []i32, k: usize) i32 {\n    if s.len() >= 8 {\n        return s[k & 7] + s[k % 8];\n    }\n    return 0;\n}\nfn main(argv: Vector<str>) i32 {\n    let mut v = Vector::<i32>::new();\n    for k in 0..8 {\n        v.push(k);\n    }\n    let s: []i32 = v[0..8];\n    return hull(s, argv.len() == 1) + masked(s, argv.len() + 8) - 4;\n}\n";
    expect_c_user_absent("hull and mask bounds prove the accesses", SRC, "__sc_bounds(");
    b.add("hull behavior", SRC, 0);
}

// `for i in iter::rev(s..e)` counts down from `e` while `i > s`: the values, empty and reversed ranges,
// a signed range, `break` and `continue`, and the evaluation of each bound once, start first.
fn reverse_range_loops(b: &mut h::ExitBatch) {
    let SRC: str = "import std::iter;\n@noinline\nfn bce_revsum(a: []i32) i32 {\n    let mut s: i32 = 0;\n    for i in iter::rev(0..a.len()) {\n        s = s * 3 + a[i];\n    }\n    return s;\n}\nfn bound(g: &mut i64, v: i64, w: i64) i64 {\n    *g = *g * 10 + w;\n    return v;\n}\nfn main(argv: Vector<str>) i32 {\n    let z = argv.len() - 1;\n    let v: [i32; 4] = [1, 2, 3, 4];\n    if bce_revsum(v[0..4]) != 142 {\n        return 1;\n    }\n    let mut t: i64 = 0;\n    for i in iter::rev((3 + z)..(3 + z)) {\n        t += i as i64 + 1;\n    }\n    for i in iter::rev((5 + z)..(2 + z)) {\n        t += i as i64 + 1;\n    }\n    if t != 0 {\n        return 2;\n    }\n    for i in iter::rev((-3 + z as i64)..(2 + z as i64)) {\n        if i == 0 {\n            continue;\n        }\n        if i == -3 {\n            break;\n        }\n        t = t * 10 + i + 5;\n    }\n    if t != 643 {\n        return 3;\n    }\n    let mut g: i64 = 0;\n    t = 0;\n    for i in iter::rev(bound(&mut g, 1, 1)..bound(&mut g, 4, 2)) {\n        t = t * 10 + i;\n    }\n    if t != 321 || g != 12 {\n        return 4;\n    }\n    return 0;\n}\n";
    // the in-process C emission sees no std module: a project build emits the C
    let cb = h::diff_build(SRC, ["--emit-c"]);
    assert(cb.built, "a reverse range loop builds");
    let c = cli::read_text(format("{}/build/debug/raw/main.c", cb.proj.dir()).as_str());
    assert(check_count(h::c_fn(&c, "(noinline)) int32_t bce_revsum("), "__sc_bounds(") == 0, "a reverse range loop");
    b.add("reverse range loop behavior", SRC, 0);
}

fn interval_widening_terminates_on_nested_loops(b: &mut h::ExitBatch) {
    // Both headers widen; the branch bounds `j < i < 64` still prove the inner access.
    let SRC: str = "fn nested(s: []i32) i32 {\n    if s.len() < 64 {\n        return 0;\n    }\n    let mut t = 0;\n    let mut i: usize = 0;\n    while i < 64 {\n        let mut j: usize = 0;\n        while j < i {\n            t += s[j];\n            j += 1;\n        }\n        i += 1;\n    }\n    return t;\n}\nfn main(argv: Vector<str>) i32 {\n    let mut v = Vector::<i32>::new();\n    for _k in 0..64 {\n        v.push(1);\n    }\n    return nested(v[0..64]) - 2016 + argv.len() as i32 - 1;\n}\n";
    expect_c_user_absent("the inner access is proven", SRC, "__sc_bounds(");
    b.add("nested behavior", SRC, 0);
}

// Project program `src` (it imports std::simd) calls the vector range check in its C (`--emit-c`) when
// `present`, and its run exits 0, or traps with `trap` when that is not empty.
fn vec_check(label: str, src: str, present: bool, trap: str) {
    let cb = h::diff_build(src, ["--emit-c"]);
    assert(cb.built, label);
    let c = cli::read_text(format("{}/build/debug/raw/main.c", cb.proj.dir()).as_str());
    assert(c.len() != 0, label);
    assert(c.contains("__sc_bounds_vec(") == present, label);
    // a proven vector access leaves no element check either
    assert(present || !c.contains("__sc_bounds("), label);
    let b = h::diff_build(src, []);
    assert(b.built, label);
    let r = h::diff_run(&b, "");
    let ok = if trap.len() == 0 {
        r.exit == 0
    } else {
        r.exit != 0 && r.err.contains(trap)
    };
    if !ok {
        eprintln("{}: exit {}: {}", label, r.exit, r.err.as_str());
    }
    assert(ok, label);
}

// `vec_check` for several programs in one project, built twice: case k is module `case_k`
// (`case_module`) under `case_root`, its C (`--emit-c`) is `build/debug/raw/case_k.c`, and each case runs
// in its own process. On the vector conformance lane (a wasm32 run) or when a build fails, each case
// builds alone.
struct VecProgs {
    labels: Vector<String>,
    srcs: Vector<String>,
    present: Vector<bool>,
    traps: Vector<String>,
}

extend VecProgs {
    fn new() VecProgs {
        return VecProgs {
            labels: Vector::<String>::new(),
            srcs: Vector::<String>::new(),
            present: Vector::<bool>::new(),
            traps: Vector::<String>::new(),
        };
    }

    fn add(self: &mut VecProgs, label: str, src: str, present: bool, trap: str) {
        self.labels.push(String::from_str(label));
        self.srcs.push(String::from_str(src));
        self.present.push(present);
        self.traps.push(String::from_str(trap));
    }

    fn check(self: &VecProgs) {
        let p = h::diff_proj();
        let q = h::diff_proj();
        for k in 0..self.srcs.len() {
            let m = case_module(self.srcs.at(k).as_str());
            p.mkfile(format("case_{}.spc", k).as_str(), &m);
            q.mkfile(format("case_{}.spc", k).as_str(), &m);
        }
        p.mkfile("main.spc", case_root(self.srcs.len()).as_str());
        q.mkfile("main.spc", case_root(self.srcs.len()).as_str());
        let cb = h::diff_build_in(p, ["--emit-c"]);
        let b = h::diff_build_in(q, []);
        for k in 0..self.srcs.len() {
            let label = self.labels.at(k).as_str();
            let c = cli::read_text(format("{}/build/debug/raw/case_{}.c", cb.proj.dir(), k).as_str());
            if !cb.built || !b.built || !c.contains("case_main(") {
                eprintln("--- case {} builds alone", k);
                vec_check(label, self.srcs.at(k).as_str(), *self.present.at(k), self.traps.at(k).as_str());
                continue;
            }
            let present = *self.present.at(k);
            assert(c.contains("__sc_bounds_vec(") == present, label);
            // a proven vector access leaves no element check either
            assert(present || !c.contains("__sc_bounds("), label);
            let arg = format("{}", k);
            let r = h::diff_run(&b, &arg);
            let trap = self.traps.at(k).as_str();
            let ok = if trap.len() == 0 {
                r.exit == 0
            } else {
                r.exit != 0 && r.err.contains(trap)
            };
            if !ok {
                eprintln("{}: exit {}: {}", label, r.exit, r.err.as_str());
            }
            assert(ok, label);
        }
    }
}

// A vector load or store checks `start <= len && N <= len - start` once (IN_BOUNDS_GROUP): in a loop
// over `len - len % N` stepping by N the interval and stride facts prove it; against the bare length,
// or after the slice's owner shrinks, the check stays.
@test
fn vector_access_group_checks() {
    let mut vp = VecProgs::new();
    let STRIDED: str = "import std::simd;\nfn sum(s: []i32, d: []mut i32) i32 {\n    let n = s.len() - s.len() % 4;\n    let mut acc = Simd::<i32, 4>::splat(0);\n    let mut i: usize = 0;\n    while i < n {\n        let v = simd::load::<i32, 4>(s, i);\n        acc = acc.wrapping_add(v);\n        i += 4;\n    }\n    return acc[0] + acc[3] + d.len() as i32;\n}\nfn main(argv: Vector<str>) i32 {\n    let mut v = Vector::<i32>::new();\n    for k in 0..argv.len() + 9 {\n        v.push(k as i32);\n    }\n    let mut d = [0; 4];\n    return sum(v[0..v.len()], d) - 18;\n}\n";
    vp.add("the strided load is proven", STRIDED, false, "");
    let BARE: str = "import std::simd;\nfn sum(s: []i32) i32 {\n    let mut acc = Simd::<i32, 4>::splat(0);\n    let mut i: usize = 0;\n    while i < s.len() {\n        acc = acc.wrapping_add(simd::load::<i32, 4>(s, i));\n        i += 4;\n    }\n    return acc[0];\n}\nfn main(argv: Vector<str>) i32 {\n    let mut v = Vector::<i32>::new();\n    for k in 0..argv.len() + 8 {\n        v.push(k as i32);\n    }\n    return sum(v[0..v.len()]);\n}\n";
    vp.add(
        "the bare length keeps the check: the last partial load traps",
        BARE,
        true,
        "4 lanes from 8 but the length is 9",
    );
    let SHRINK: str = "import std::simd;\nfn main(argv: Vector<str>) i32 {\n    let mut v = Vector::<i32>::new();\n    for k in 0..argv.len() + 7 {\n        v.push(k as i32);\n    }\n    let n = v.len() - v.len() % 4;\n    let mut t = 0;\n    let mut i: usize = 0;\n    while i < n {\n        t += simd::load::<i32, 4>(v[0..v.len()], i)[0];\n        let _ = v.pop();\n        let _ = v.pop();\n        let _ = v.pop();\n        i += 4;\n    }\n    return t;\n}\n";
    vp.add(
        "a pop in the loop keeps the check: the load past the shrunk length traps",
        SHRINK,
        true,
        "4 lanes from 4 but the length is 5",
    );
    let BETWEEN: str = "import std::simd;\nfn main(argv: Vector<str>) i32 {\n    let mut v = Vector::<i32>::new();\n    for k in 0..argv.len() + 7 {\n        v.push(k as i32);\n    }\n    let i = argv.len() + 3; // == 4\n    if i + 4 > v.len() {\n        return 9;\n    }\n    let a = simd::load::<i32, 4>(v[0..v.len()], i);\n    let _ = v.pop();\n    let b = simd::load::<i32, 4>(v[0..v.len()], i);\n    return a[0] + b[0];\n}\n";
    vp.add(
        "a store to the length's base keeps the second check, which traps",
        BETWEEN,
        true,
        "4 lanes from 4 but the length is 7",
    );
    // A slice built by a struct literal: its length is the value of its `len` operand, so the loop
    // over that value's aligned part is proven; a later write to the field keeps the check.
    let VIEW: str = "import std::simd;\nfn sum(p: *const i32, n: usize) i32 {\n    let s = unsafe Slice::<i32> { ptr: p, len: n };\n    let m = n - n % 4;\n    let mut acc = Simd::<i32, 4>::splat(0);\n    let mut i: usize = 0;\n    while i < m {\n        acc = acc.wrapping_add(simd::load::<i32, 4>(s, i));\n        i += 4;\n    }\n    return acc[0];\n}\nfn main(argv: Vector<str>) i32 {\n    let mut v = Vector::<i32>::new();\n    for k in 0..argv.len() + 9 {\n        v.push(k as i32);\n    }\n    let s = v[0..v.len()];\n    return sum(s.ptr, s.len) - 4;\n}\n";
    vp.add("a view literal's length is its len operand", VIEW, false, "");
    let VIEW_SET: str = "import std::simd;\nfn sum(p: *const i32, n: usize) i32 {\n    let mut s = unsafe Slice::<i32> { ptr: p, len: n };\n    unsafe s.len = n - 3;\n    let m = n - n % 4;\n    let mut acc = Simd::<i32, 4>::splat(0);\n    let mut i: usize = 0;\n    while i < m {\n        acc = acc.wrapping_add(simd::load::<i32, 4>(s, i));\n        i += 4;\n    }\n    return acc[0];\n}\nfn main(argv: Vector<str>) i32 {\n    let mut v = Vector::<i32>::new();\n    for k in 0..argv.len() + 9 {\n        v.push(k as i32);\n    }\n    let s = v[0..v.len()];\n    return sum(s.ptr, s.len) - 4;\n}\n";
    vp.add(
        "a write to the view's len keeps the check: the second load traps",
        VIEW_SET,
        true,
        "4 lanes from 4 but the length is 7",
    );
    // A function that returns a view of its parameter's length (`ir::capture`): its call's result has
    // the argument's length, as the literal has; a function that returns another length keeps the check.
    let VIEW_GENERIC: str = "import std::simd;\nfn view<'a, T>(p: *const T, n: usize) []'a T {\n    return unsafe Slice::<T> { ptr: p, len: n };\n}\nfn sum(p: *const i32, n: usize) i32 {\n    let s = view(p, n);\n    let m = n - n % 4;\n    let mut acc = Simd::<i32, 4>::splat(0);\n    let mut i: usize = 0;\n    while i < m {\n        acc = acc.wrapping_add(simd::load::<i32, 4>(s, i));\n        i += 4;\n    }\n    return acc[0];\n}\nfn main(argv: Vector<str>) i32 {\n    let mut v = Vector::<i32>::new();\n    for k in 0..argv.len() + 9 {\n        v.push(k as i32);\n    }\n    let s = v[0..v.len()];\n    return sum(s.ptr, s.len) - 4;\n}\n";
    vp.add("a call that returns a view of its argument's length", VIEW_GENERIC, false, "");
    let VIEW_CALL_SHORT: str = "import std::simd;\nfn view<'a, T>(p: *const T, n: usize) []'a T {\n    return unsafe Slice::<T> { ptr: p, len: n - 3 };\n}\nfn sum(p: *const i32, n: usize) i32 {\n    let s = view(p, n);\n    let m = n - n % 4;\n    let mut acc = Simd::<i32, 4>::splat(0);\n    let mut i: usize = 0;\n    while i < m {\n        acc = acc.wrapping_add(simd::load::<i32, 4>(s, i));\n        i += 4;\n    }\n    return acc[0];\n}\nfn main(argv: Vector<str>) i32 {\n    let mut v = Vector::<i32>::new();\n    for k in 0..argv.len() + 9 {\n        v.push(k as i32);\n    }\n    let s = v[0..v.len()];\n    return sum(s.ptr, s.len) - 4;\n}\n";
    vp.add(
        "a call that returns a view of another length keeps the check",
        VIEW_CALL_SHORT,
        true,
        "4 lanes from 4 but the length is 7",
    );
    // A view a call returns has the length of the argument its callee builds the view from, through a
    // chain of such calls, called or inlined (the inlined result moves through the callee's result
    // slots); a callee that changes that parameter first gives no length.
    let VIEW_CALL: str = "import std::simd;\n@noinline\nfn view<'a>(p: *const i32, n: usize) []'a i32 {\n    return unsafe Slice::<i32> { ptr: p, len: n };\n}\nfn sum(p: *const i32, n: usize) i32 {\n    let s = view(p, n);\n    let m = n - n % 4;\n    let mut acc = Simd::<i32, 4>::splat(0);\n    let mut i: usize = 0;\n    while i < m {\n        acc = acc.wrapping_add(simd::load::<i32, 4>(s, i));\n        i += 4;\n    }\n    return acc[0];\n}\nfn main(argv: Vector<str>) i32 {\n    let mut v = Vector::<i32>::new();\n    for k in 0..argv.len() + 9 {\n        v.push(k as i32);\n    }\n    let s = v[0..v.len()];\n    return sum(s.ptr, s.len) - 4;\n}\n";
    vp.add("a call's view has its argument's length", VIEW_CALL, false, "");
    let VIEW_CHAIN: str = "import std::simd;\nfn view<'a>(p: *const i32, n: usize) []'a i32 {\n    return unsafe Slice::<i32> { ptr: p, len: n };\n}\nfn outer<'a>(p: *const i32, k: usize) []'a i32 {\n    let s = view(p, k);\n    return s;\n}\nfn sum(p: *const i32, n: usize) i32 {\n    let s = outer(p, n);\n    let m = n - n % 4;\n    let mut acc = Simd::<i32, 4>::splat(0);\n    let mut i: usize = 0;\n    while i < m {\n        acc = acc.wrapping_add(simd::load::<i32, 4>(s, i));\n        i += 4;\n    }\n    return acc[0];\n}\nfn main(argv: Vector<str>) i32 {\n    let mut v = Vector::<i32>::new();\n    for k in 0..argv.len() + 9 {\n        v.push(k as i32);\n    }\n    let s = v[0..v.len()];\n    return sum(s.ptr, s.len) - 4;\n}\n";
    vp.add("a chain of inlined calls keeps the view's length", VIEW_CHAIN, false, "");
    let VIEW_CHAIN_CALLS: str = "import std::simd;\n@noinline\nfn view<'a>(p: *const i32, n: usize) []'a i32 {\n    return unsafe Slice::<i32> { ptr: p, len: n };\n}\n@noinline\nfn outer<'a>(p: *const i32, k: usize) []'a i32 {\n    let s = view(p, k);\n    return s;\n}\nfn sum(p: *const i32, n: usize) i32 {\n    let s = outer(p, n);\n    let m = n - n % 4;\n    let mut acc = Simd::<i32, 4>::splat(0);\n    let mut i: usize = 0;\n    while i < m {\n        acc = acc.wrapping_add(simd::load::<i32, 4>(s, i));\n        i += 4;\n    }\n    return acc[0];\n}\nfn main(argv: Vector<str>) i32 {\n    let mut v = Vector::<i32>::new();\n    for k in 0..argv.len() + 9 {\n        v.push(k as i32);\n    }\n    let s = v[0..v.len()];\n    return sum(s.ptr, s.len) - 4;\n}\n";
    vp.add("a chain of calls keeps the view's length", VIEW_CHAIN_CALLS, false, "");
    let VIEW_CUT: str = "import std::simd;\n@noinline\nfn view<'a>(p: *const i32, mut n: usize) []'a i32 {\n    n = n - 3;\n    return unsafe Slice::<i32> { ptr: p, len: n };\n}\nfn sum(p: *const i32, n: usize) i32 {\n    let s = view(p, n);\n    let m = n - n % 4;\n    let mut acc = Simd::<i32, 4>::splat(0);\n    let mut i: usize = 0;\n    while i < m {\n        acc = acc.wrapping_add(simd::load::<i32, 4>(s, i));\n        i += 4;\n    }\n    return acc[0];\n}\nfn main(argv: Vector<str>) i32 {\n    let mut v = Vector::<i32>::new();\n    for k in 0..argv.len() + 9 {\n        v.push(k as i32);\n    }\n    let s = v[0..v.len()];\n    return sum(s.ptr, s.len) - 4;\n}\n";
    vp.add(
        "a callee that changes the length parameter keeps the check: the second load traps",
        VIEW_CUT,
        true,
        "4 lanes from 4 but the length is 7",
    );
    // A callee that writes the caller's length variable (through a reference argument; through a pointer
    // in a static, behind a chain of calls) gives no length: the view has the argument's value from
    // before the call, the variable another one after it.
    let VIEW_WRITES_ARG: str = "import std::simd;\n@noinline\nfn view<'a>(p: *const i32, n: usize, q: &mut usize) []'a i32 {\n    *q = 4000;\n    return unsafe Slice::<i32> { ptr: p, len: n };\n}\nfn sum(p: *const i32, n0: usize) i32 {\n    let mut n = n0;\n    let s = view(p, n, &mut n);\n    let m = n - n % 4;\n    let mut acc = Simd::<i32, 4>::splat(0);\n    let mut i: usize = 0;\n    while i < m {\n        acc = acc.wrapping_add(simd::load::<i32, 4>(s, i));\n        i += 4;\n    }\n    return acc[0];\n}\n\nfn main(argv: Vector<str>) i32 {\n    let mut v = Vector::<i32>::new();\n    for k in 0..argv.len() + 9 {\n        v.push(k as i32);\n    }\n    let s = v[0..v.len()];\n    return sum(s.ptr, 8) - 12;\n}\n";
    vp.add(
        "a callee that writes the length variable through a reference keeps the check",
        VIEW_WRITES_ARG,
        true,
        "4 lanes from 8 but the length is 8",
    );
    let VIEW_WRITES_STATIC: str = "import std::simd;\nstatic mut G: *mut usize = null;\n@noinline\nfn view<'a>(p: *const i32, n: usize) []'a i32 {\n    unsafe {\n        *G = 4000;\n    }\n    return unsafe Slice::<i32> { ptr: p, len: n };\n}\n@noinline\nfn outer<'a>(p: *const i32, k: usize) []'a i32 {\n    return view(p, k);\n}\nfn sum(p: *const i32, n0: usize) i32 {\n    let mut n = n0;\n    unsafe {\n        G = &mut n as *mut usize;\n    }\n    let s = outer(p, n);\n    let m = n - n % 4;\n    let mut acc = Simd::<i32, 4>::splat(0);\n    let mut i: usize = 0;\n    while i < m {\n        acc = acc.wrapping_add(simd::load::<i32, 4>(s, i));\n        i += 4;\n    }\n    return acc[0];\n}\n\nfn main(argv: Vector<str>) i32 {\n    let mut v = Vector::<i32>::new();\n    for k in 0..argv.len() + 9 {\n        v.push(k as i32);\n    }\n    let s = v[0..v.len()];\n    return sum(s.ptr, 8) - 12;\n}\n";
    vp.add(
        "a chain whose callee writes the length variable through a static's pointer keeps the check",
        VIEW_WRITES_STATIC,
        true,
        "4 lanes from 8 but the length is 8",
    );
    // An early-return guard bounds the loop's limit by the other slice's length: both accesses are
    // proven (`i < m <= n <= y.len()`).
    let GUARD: str = "import std::simd;\nfn sum(x: []f32, y: []f32) f32 {\n    let n = x.len();\n    if y.len() < n {\n        return 0.0;\n    }\n    let m = n - n % 4;\n    let mut acc = Simd::<f32, 4>::splat(0.0);\n    let mut i: usize = 0;\n    while i < m {\n        acc = acc + simd::load::<f32, 4>(x, i) * simd::load::<f32, 4>(y, i);\n        i += 4;\n    }\n    let mut s = acc[0] + acc[1] + acc[2] + acc[3];\n    for k in m..n {\n        s = s + x[k] * y[k];\n    }\n    return s;\n}\nfn main(argv: Vector<str>) i32 {\n    let mut v = Vector::<f32>::new();\n    for k in 0..argv.len() + 8 {\n        v.push(k as f32);\n    }\n    return sum(v[0..v.len()], v[0..v.len()]) as i32 - 204;\n}\n";
    vp.add("a guard proves the other slice and the scalar tail", GUARD, false, "");
    vp.check();
}

// Where sums wrap (`overflow-checks = false`), a counter stepping by `k` under `i + d < n` (`d >= k - 1`) stays at
// most `n` when `n` is a constant or the length of nonzero-sized elements (at most isize::MAX), so
// `i + d` is exact. Any other bound, or a zero-sized view as long as usize::MAX, keeps the checks.
@test
fn removal_step_counters_where_sums_wrap() {
    let SRC: str = "struct Z {}\n@noinline\nfn bce_pair(a: []i32) i32 {\n    let mut s: i32 = 0;\n    let mut i: usize = 0;\n    while i + 1 < a.len() {\n        s += a[i] * a[i + 1];\n        i += 2;\n    }\n    return s;\n}\n@noinline\nfn bce_three(a: []i32) i32 {\n    let mut s: i32 = 0;\n    let mut i: usize = 0;\n    while i + 3 <= a.len() {\n        s += a[i] + a[i + 1] + a[i + 2];\n        i += 3;\n    }\n    return s;\n}\n@noinline\nfn bce_big(a: []i32, i0: usize, n: usize) i32 {\n    let mut s: i32 = 0;\n    let mut i = i0;\n    while i + 1 < n {\n        s += a[i];\n        i += 2;\n    }\n    return s;\n}\n@noinline\nfn bce_zst(s: []Z, i0: usize) i32 {\n    let mut c: i32 = 0;\n    if i0 > s.len() {\n        return -1;\n    }\n    let mut i = i0;\n    while i + 1 < s.len() {\n        let _ = &s[i];\n        c += 1;\n        i += 2;\n    }\n    return c;\n}\nfn main(argv: Vector<str>) i32 {\n    let v: [i32; 6] = [1, 2, 3, 4, 5, 6];\n    let zs = Z {};\n    let big = unsafe Slice::<Z> { ptr: &zs, len: argv.len() };\n    return bce_pair(v[0..6]) + bce_three(v[0..6]) + bce_big(v[0..6], 0, 6) + bce_zst(big, 0) - 65;\n}\n";
    let cb = h::diff_build(SRC, ["--emit-c", "--profile=wrap"]);
    assert(cb.built, "step counters build under wrap");
    let c = cli::read_text(format("{}/build/wrap/raw/main.c", cb.proj.dir()).as_str());
    let pair = h::c_fn(&c, "(noinline)) int32_t bce_pair(");
    assert(check_count(pair, "__sc_bounds(") + check_count(pair, "__sc_bounds_group(") == 0, "a pair loop");
    let three = h::c_fn(&c, "(noinline)) int32_t bce_three(");
    assert(check_count(three, "__sc_bounds(") + check_count(three, "__sc_bounds_group(") == 0, "a loop of three");
    assert(
        check_count(h::c_fn(&c, "(noinline)) int32_t bce_big("), "__sc_bounds(") != 0,
        "an unknown bound keeps the check",
    );
    assert(
        check_count(h::c_fn(&c, "(noinline)) int32_t bce_zst("), "__sc_bounds(") != 0,
        "a zero-sized view keeps the check",
    );
}

// A guard `start + 3 < len` bounds a 4-lane access only where `start + 3` cannot wrap. Under
// `overflow-checks = false`, with start = usize::MAX - 1 the sum is 1, the guard passes, and the load must still trap.
@test
fn vector_group_needs_an_unwrapped_last_lane() {
    let SRC: str = "import std::simd;\n@noinline\nfn get(a: []i32, i: usize) i32 {\n    let j = i + 3;\n    if j >= a.len() {\n        return -1;\n    }\n    return simd::load::<i32, 4>(a, i)[0];\n}\nfn main(argv: Vector<str>) i32 {\n    let mut v = Vector::<i32>::new();\n    for k in 0..argv.len() + 15 {\n        v.push(k as i32);\n    }\n    return get(v[0..v.len()], usize::MAX - argv.len());\n}\n";
    let b = h::diff_build(SRC, ["--profile=wrap"]);
    assert(b.built, "builds under wrap");
    let r = h::diff_run(&b, "");
    // `usize::MAX - 1` of the target: wasm32's usize is 32 bits.
    let want = if h::target_lane() {
        "4 lanes from 4294967294"
    } else {
        "4 lanes from 18446744073709551614"
    };
    if r.exit == 0 || !r.err.contains(want) {
        eprintln("exit {}: {}", r.exit, r.err.as_str());
    }
    assert(r.exit != 0 && r.err.contains(want), "the wrapped guard keeps the load's check");
}

// A whole reassignment of a view kills the length facts of its old value: the next access checks
// the new length, in straight-line code, in a loop, and after an index operand that reassigns the
// indexed view.
fn safety_reassigned_view(b: &mut h::ExitBatch) {
    b.add_trap(
        "reassigned view",
        M"(@noinline
fn f(mut x: []u32, y: []u32) u32 {
    let a = x[0];
    x = y;
    return a + x[0];
}
fn main(argv: Vector<str>) i32 {
    let a0: [u32; 1] = [7];
    let mut v = Vector::<u32>::new();
    if argv.len() > 5 {
        v.push(1);
    }
    return f(a0, v[0..v.len()]) as i32;
}
)",
        "index out of bounds",
    );
    b.add_trap(
        "view reassigned in a loop",
        M"(@noinline
fn f(mut x: []u32, y: []u32, n: usize) u32 {
    let mut s = x[0];
    for _ in 0..n {
        s += x[0];
        x = y;
    }
    return s;
}
fn main(argv: Vector<str>) i32 {
    let a0: [u32; 1] = [7];
    let mut v = Vector::<u32>::new();
    if argv.len() > 5 {
        v.push(1);
    }
    return f(a0, v[0..v.len()], argv.len() + 1) as i32;
}
)",
        "index out of bounds",
    );
    // The object `x[0]` is read before the index operand empties `x`: its element is still there.
    b.add(
        "view reassigned by an index operand",
        M"(fn pick(mut x: [][]u32, go: bool) u32 {
    if !go {
        return 0;
    }
    let y = x[1..1];
    return x[0][switch 0 { _ => { x = y; 0 } }];
}
fn main(argv: Vector<str>) i32 {
    let a0: []u32 = [7];
    let x: [][]u32 = [a0];
    return pick(x, argv.len() < 5) as i32;
}
)",
        7,
    );
}

// A callee handed `&mut v` that returns nothing may still keep a raw pointer to `v` (the borrow ends at
// the cast, the pointer stays valid): a later call that shrinks `v` through it, with no reference to `v`
// live, invalidates a length fact from before that call, for a vector and for an index read from an
// array.
fn safety_escaped_through_callee(b: &mut h::ExitBatch) {
    // A raw address held in a struct a callee reads through a shared reference: the callee writes the
    // vector through the held address, which kills the vector's length fact.
    b.add_trap(
        "a held raw address written through by a callee",
        M"(struct H {
    p: *mut Vector<i32>,
}
@noinline
fn shrink(h: &H) {
    unsafe {
        (*h.p).truncate(1);
    }
}
fn main(argv: Vector<str>) i32 {
    let mut v = Vector::<i32>::new();
    for k in 0..10 {
        v.push(k);
    }
    let p = &mut v as *mut Vector<i32>;
    let h = H { p: p };
    let i = argv.len() + 4;
    if i < v.len() {
        shrink(&h);
        return v[i];
    }
    return 0;
}
)",
        "index out of bounds",
    );
    // A raw pointer a callee returning nothing keeps (itself, a cast of it, `p + 0`, each written on two
    // paths): the later call that shrinks the vector through the kept copy kills the length fact.
    b.add_trap(
        "a raw pointer kept by a callee",
        M"(static mut G: *mut Vector<i32> = null;
@noinline
fn keep(p: *mut Vector<i32>) {
    unsafe {
        G = p;
    }
}
@noinline
fn keep_bytes(p: *mut u8) {
    unsafe {
        G = p as *mut Vector<i32>;
    }
}
@noinline
fn poke() {
    unsafe {
        (*G).truncate(1);
    }
}
@noinline
fn f(p: *mut Vector<i32>, i: usize) i32 {
    keep(p);
    if i < unsafe (*p).len() {
        poke();
        return unsafe (*p)[i];
    }
    return 0;
}
fn main(argv: Vector<str>) i32 {
    let mut v = Vector::<i32>::new();
    for k in 0..10 {
        v.push(k);
    }
    return f(&mut v as *mut Vector<i32>, argv.len() + 4);
}
)",
        "index out of bounds",
    );
    b.add_trap(
        "a cast of a raw pointer kept by a callee",
        M"(static mut G: *mut Vector<i32> = null;
@noinline
fn keep(p: *mut Vector<i32>) {
    unsafe {
        G = p;
    }
}
@noinline
fn keep_bytes(p: *mut u8) {
    unsafe {
        G = p as *mut Vector<i32>;
    }
}
@noinline
fn poke() {
    unsafe {
        (*G).truncate(1);
    }
}
@noinline
fn f(p: *mut Vector<i32>, i: usize) i32 {
    let mut q = p as *mut u8;
    if i == 99 {
        q = p as *mut u8;
    }
    keep_bytes(q);
    if i < unsafe (*p).len() {
        poke();
        return unsafe (*p)[i];
    }
    return 0;
}
fn main(argv: Vector<str>) i32 {
    let mut v = Vector::<i32>::new();
    for k in 0..10 {
        v.push(k);
    }
    return f(&mut v as *mut Vector<i32>, argv.len() + 4);
}
)",
        "index out of bounds",
    );
    b.add_trap(
        "an offset raw pointer kept by a callee",
        M"(static mut G: *mut Vector<i32> = null;
@noinline
fn keep(p: *mut Vector<i32>) {
    unsafe {
        G = p;
    }
}
@noinline
fn keep_bytes(p: *mut u8) {
    unsafe {
        G = p as *mut Vector<i32>;
    }
}
@noinline
fn poke() {
    unsafe {
        (*G).truncate(1);
    }
}
@noinline
fn f(p: *mut Vector<i32>, i: usize) i32 {
    let mut q = unsafe (p + 0);
    if i == 99 {
        q = unsafe (p + 1);
    }
    keep(q);
    if i < unsafe (*p).len() {
        poke();
        return unsafe (*p)[i];
    }
    return 0;
}
fn main(argv: Vector<str>) i32 {
    let mut v = Vector::<i32>::new();
    for k in 0..10 {
        v.push(k);
    }
    return f(&mut v as *mut Vector<i32>, argv.len() + 4);
}
)",
        "index out of bounds",
    );
    // A callee whose result holds the pointer hands it back: the holder's later call shrinks `v`.
    b.add_trap(
        "vector handed back in a callee's result, shrunk through it",
        M"(struct W {
    p: *mut Vector<i32>,
}
@noinline
fn wrap(v: &mut Vector<i32>) W {
    return W { p: v as *mut Vector<i32> };
}
@noinline
fn shrink(w: &W) {
    unsafe {
        (*w.p).truncate(1);
    }
}
fn main(argv: Vector<str>) i32 {
    let mut v = Vector::<i32>::new();
    for k in 0..10 {
        v.push(k);
    }
    let w = wrap(&mut v);
    let i = argv.len() + 4;
    if i < v.len() {
        shrink(&w);
        return v[i];
    }
    return 0;
}
)",
        "index out of bounds",
    );
    b.add_trap(
        "vector kept by a callee, shrunk by a later call",
        M"(static mut G: *mut Vector<i32> = null;
@noinline
fn keep(v: &mut Vector<i32>) {
    unsafe {
        G = v as *mut Vector<i32>;
    }
}
@noinline
fn poke() {
    unsafe {
        (*G).truncate(1);
    }
}
fn main(argv: Vector<str>) i32 {
    let mut v = Vector::<i32>::new();
    for k in 0..10 {
        v.push(k);
    }
    keep(&mut v);
    let i = argv.len() + 4;
    if i < v.len() {
        poke();
        return v[i];
    }
    return 0;
}
)",
        "index out of bounds",
    );
    b.add_trap(
        "array element kept by a callee, rewritten by a later call",
        M"(static mut A: *mut [usize; 2] = null;
@noinline
fn keep(a: &mut [usize; 2]) {
    unsafe {
        A = a as *mut [usize; 2];
    }
}
@noinline
fn poke() {
    unsafe {
        (*A)[0] = 9;
    }
}
fn main(argv: Vector<str>) i32 {
    let mut t = Vector::<i32>::new();
    for k in 0..4 {
        t.push(k);
    }
    let mut a: [usize; 2] = [argv.len(), 0];
    keep(&mut a);
    let k = a[0];
    if k < t.len() {
        poke();
        return t[a[0]];
    }
    return 0;
}
)",
        "index out of bounds",
    );
    b.add_trap(
        "integer index kept by a callee, rewritten by a later call",
        M"(static mut N: *mut usize = null;
@noinline
fn keep(n: &mut usize) {
    unsafe {
        N = n as *mut usize;
    }
}
@noinline
fn poke() {
    unsafe {
        *N = 99;
    }
}
fn main(argv: Vector<str>) i32 {
    let mut t = Vector::<i32>::new();
    for k in 0..4 {
        t.push(k);
    }
    let mut n = argv.len();
    keep(&mut n);
    if n < t.len() {
        poke();
        return t[n];
    }
    return 0;
}
)",
        "index out of bounds",
    );
    // The callee summaries (`ir::capture`): a store by index through a raw pointer is a store to memory,
    // a pointer a callee returns is the caller's to keep, and an interface method runs any conformance.
    let labels: [str; 3] = [
        "vector kept through an index of a raw pointer",
        "vector kept through a callee's result",
        "vector kept by one conformance of an interface method",
    ];
    let keeps: [str; 3] = [
        "keep_at(&mut v, unsafe &mut G as *mut *mut Vector<i32>)",
        "keep_ret(&mut v)",
        "through(&Stash { n: 1 }, &mut v)",
    ];
    for c in 0..3usize {
        let src = format("{}{}{}{}", KEEPERS, KEEP_HEAD, keeps[c], KEEP_TAIL);
        b.add_trap(labels[c], &src, "index out of bounds");
    }
}

// The main of a callee summary case (`safety_escaped_through_callee`): its call between `KEEP_HEAD` and
// `KEEP_TAIL` hands the vector to a keeper; a later call shrinks it through the static.
const KEEP_HEAD: str = "fn main(argv: Vector<str>) i32 {\n    let mut v = Vector::<i32>::new();\n    for k in 0..10 {\n        v.push(k);\n    }\n    ";
const KEEP_TAIL: str = ";\n    let i = argv.len() + 4;\n    if i < v.len() {\n        poke();\n        return v[i];\n    }\n    return 0;\n}\n";

// The keepers of the callee summary cases: one through an index of a raw pointer, one through a
// callee's result, one through an interface method (of two conformances, one keeps it).
const KEEPERS: str = M"(static mut G: *mut Vector<i32> = null;
@noinline
fn keep_at(v: &mut Vector<i32>, slot: *mut *mut Vector<i32>) {
    unsafe {
        slot[0] = v as *mut Vector<i32>;
    }
}
@noinline
fn as_raw(v: &mut Vector<i32>) *mut Vector<i32> {
    return v as *mut Vector<i32>;
}
@noinline
fn keep_ret(v: &mut Vector<i32>) {
    unsafe {
        G = as_raw(v);
    }
}
interface Keeper {
    fn put(self: &Self, v: &mut Vector<i32>);
}
struct Pass {
    n: i32,
}
struct Stash {
    n: i32,
}
extend Pass as Keeper {
    fn put(self: &Pass, v: &mut Vector<i32>) {
        v.push(self.n);
    }
}
extend Stash as Keeper {
    fn put(self: &Stash, v: &mut Vector<i32>) {
        unsafe {
            G = v as *mut Vector<i32>;
        }
    }
}
@noinline
fn through<K: Keeper>(k: &K, v: &mut Vector<i32>) {
    k.put(v);
}
@noinline
fn poke() {
    unsafe {
        (*G).truncate(1);
    }
}
)";

// The exit-code and trap cases of the provider functions above, one program per group
// (`h::ExitBatch`): a group builds once where each case built alone.
@test
fn exit_cases_00() {
    let mut b = h::ExitBatch::new();
    safety_element_checks(&mut b);
    safety_range_checks(&mut b);
    safety_mutation_and_zst(&mut b);
    affine_guard_removes_check(&mut b);
    coalescing_groups_adjacent_checks(&mut b);
    coalescing_blocked_by_mutation(&mut b);
    b.run();
}

@test
fn exit_cases_01() {
    let mut b = h::ExitBatch::new();
    inline_omitted_aggregate_members(&mut b);
    interval_facts_remove_strided_checks(&mut b);
    interval_join_keeps_the_hull(&mut b);
    interval_widening_terminates_on_nested_loops(&mut b);
    reverse_range_loops(&mut b);
    safety_reassigned_view(&mut b);
    safety_escaped_through_callee(&mut b);
    b.run();
}

// The proof rules over joins, comparison kinds, constant bounds, bounded values, value numbering,
// offsets and loop counters: each function `removal_by_rule` lists proves every check (the others
// before `keep_` hold the shapes it does not prove), each `keep_` function keeps its own (a check
// the program needs).
const RULES: str = M"(pub struct Cur {
    pub buf: Vector<u8>,
    pub pos: usize,
}
@noinline
pub fn bump(c: &mut Cur) {
    c.pos += 1;
}
@noinline
pub fn shrink(v: &mut Vector<i32>) {
    let _ = v.pop();
}
@used @noinline
pub fn join_access(xs: []i32) i32 {
    let mut t = 0;
    for i in 0..xs.len() {
        if t > 100 {
            t = 0;
        }
        t += xs[i];
    }
    return t;
}
@used @noinline
pub fn eq_len(a: []i32, b: []i32) i32 {
    if a.len() != b.len() {
        return 0;
    }
    let mut t = 0;
    for i in 0..a.len() {
        t += a[i] * b[i];
    }
    return t;
}
@used @noinline
pub fn last_nonempty(xs: []i32) i32 {
    if xs.is_empty() {
        return 0;
    }
    return xs[0] + xs[xs.len() - 1];
}
@used @noinline
pub fn assert_guard(xs: []i32, i: usize) i32 {
    assert(i < xs.len());
    return xs[i];
}
@used @noinline
pub fn array_const(a: &Array<i32, 8>, i: usize) i32 {
    let mut t = a[i & 7] + a[i % 8];
    for k in 0..8usize {
        t += a[k];
    }
    return t;
}
@used @noinline
pub fn derived_index(xs: []i32, i: usize) i32 {
    if xs.len() == 0 {
        return 0;
    }
    let mut t = xs[i % xs.len()];
    for k in 0..xs.len() {
        t += xs[k / 2];
    }
    return t;
}
@used @noinline
pub fn cursor(c: &Cur) u8 {
    if c.pos < c.buf.len() {
        return c.buf[c.pos];
    }
    return 0;
}
@used @noinline
pub fn sub_views(xs: []i32, n: usize) i32 {
    if n > xs.len() || xs.len() < 3 {
        return 0;
    }
    let s = xs[..n];
    let mut t = 0;
    for i in 0..n {
        t += s[i];
    }
    for i in 0..xs.len() - 2 {
        let w = xs[i..i + 3];
        t += w[0] + w[1] + w[2];
    }
    return t;
}
@used @noinline
pub fn min_len(a: []i32, b: []i32) i32 {
    let n = a.len().min(b.len());
    let mut t = 0;
    for i in 0..n {
        t += a[i] * b[i];
    }
    return t;
}
@used @noinline
pub fn or_return(xs: []i32, i: usize, j: usize) i32 {
    if i >= xs.len() || j >= xs.len() {
        return 0;
    }
    return xs[i] + xs[j];
}
@used @noinline
pub fn pairs(xs: []i32) i32 {
    let mut t = 0;
    for i in 0..xs.len() / 2 {
        t += xs[2 * i] + xs[2 * i + 1];
    }
    for i in 1..xs.len() {
        t += xs[i - 1];
    }
    return t;
}
@used @noinline
pub fn loops(xs: []i32, start: usize) i32 {
    let mut t = 0;
    let mut i = xs.len();
    while i > 0 {
        i -= 1;
        t += xs[i];
    }
    let mut j: usize = 0;
    while j != xs.len() {
        t += xs[j];
        j += 1;
    }
    if xs.len() != 0 {
        let mut k = start % xs.len();
        for _r in 0..xs.len() {
            t += xs[k];
            k = (k + 1) % xs.len();
        }
    }
    return t;
}
@used @noinline
pub fn switches(xs: []i32, a: &Array<i32, 4>, i: usize) i32 {
    let x = switch xs.len() {
        0 => 0,
        1 => xs[0],
        _ => xs[1],
    };
    return x + switch i {
        0..=3 => a[i],
        _ => -1,
    };
}
@used @noinline
pub fn casts_and_bridges(xs: []i32, i: usize, i0: usize) i32 {
    let mut t = 0;
    for k in 0u32..xs.len() as u32 {
        t += xs[k as usize];
    }
    if i < 10 && xs.len() > 20 {
        t += xs[i];
    }
    if xs.is_empty() {
        return t;
    }
    let mut c = i0;
    if c >= xs.len() {
        c = 0;
    }
    return t + xs[c];
}
@used @noinline
pub fn counters(xs: []i32) i32 {
    let mut t = 0;
    let mut i = xs.len();
    while i > 0 {
        i -= 1;
        t += xs[i];
    }
    let mut j: usize = 0;
    while j != xs.len() {
        t += xs[j];
        j += 1;
    }
    for k in 1..xs.len() {
        t += xs[k - 1];
    }
    let n = xs.len();
    if n != 0 {
        let mut r = n / 2;
        for _s in 0..n {
            t += xs[r];
            r = (r + 1) % n;
        }
        let mut d: usize = 0;
        loop {
            t += xs[d];
            d += 1;
            if d >= n {
                break;
            }
        }
    }
    return t;
}
@used @noinline
pub fn bridges(xs: []i32, a: &mut Array<u32, 8>, i: usize, g: i32) i32 {
    let mut t = 0;
    if i < 10 && xs.len() > 20 {
        t += xs[i];
    }
    let mut cn: i32 = 0;
    for k in 0..g {
        if k % 2 == 0 && (cn as usize) < 8 {
            a[cn as usize] = 1;
            a[cn as usize] += 2;
            cn += 1;
        }
    }
    let hi = if i > xs.len() {
        xs.len()
    } else {
        i
    };
    for k in 0..hi {
        t += xs[k];
    }
    return t + cn;
}
@used @noinline
pub fn keep_closure(xs: []i32, start: usize) i32 {
    let mut i = start;
    if i < xs.len() {
        let bump = || {
            i += 1;
        };
        bump();
        return xs[i];
    }
    return 0;
}
@used @noinline
pub fn keep_raw_alias(c: &UnsafeCell<Vector<i32>>, i: usize) i32 {
    let p = c.get();
    let q = c.get();
    if i < unsafe (*p).len() {
        shrink(unsafe &mut *q);
        return unsafe (*p)[i];
    }
    return 0;
}
@used @noinline
pub fn keep_step2(xs: []i32) i32 {
    let mut t = 0;
    let mut i = xs.len();
    while i > 0 {
        i -= 2;
        t += xs[i];
    }
    return t;
}
@used @noinline
pub fn keep_wrapping(xs: []i32, i: usize) i32 {
    let j = i.wrapping_add(1);
    if j < xs.len() {
        return xs[i];
    }
    return 0;
}
@used @noinline
pub fn keep_offset(xs: []i32, i: usize) i32 {
    if i + 1 < xs.len() {
        return xs[i + 1];
    }
    return xs[i];
}
@used @noinline
pub fn keep_bumped_cursor(c: &mut Cur) u8 {
    if c.pos < c.buf.len() {
        bump(c);
        return c.buf[c.pos];
    }
    return 0;
}
@used @noinline
pub fn keep_pop_loop(v: &mut Vector<i32>) i32 {
    let mut t = 0;
    let mut i = v.len();
    while i > 0 {
        i -= 1;
        let _ = v.pop();
        let _ = v.pop();
        t += v[i];
    }
    return t;
}
)";

@test
fn removal_by_rule() {
    let c = h::compile_c_user(RULES);
    assert(c.ok(), "the rule cases compile");
    let code = unsafe str::from_cstr(c.code);
    let removed: []str = [
        "int32_t join_access(Slice__i32 xs) {",
        "int32_t eq_len(Slice__i32 a, Slice__i32 b) {",
        "int32_t last_nonempty(Slice__i32 xs) {",
        "int32_t assert_guard(Slice__i32 xs, size_t i) {",
        "int32_t array_const(const Array__i32__8 *a, size_t i) {",
        "int32_t derived_index(Slice__i32 xs, size_t i) {",
        "uint8_t cursor(const Cur *c) {",
        "int32_t min_len(Slice__i32 a, Slice__i32 b) {",
        "int32_t or_return(Slice__i32 xs, size_t i, size_t j) {",
        "int32_t counters(Slice__i32 xs) {",
        "int32_t bridges(Slice__i32 xs, Array__u32__8 *restrict a, size_t i, int32_t g) {",
    ];
    for def in removed {
        let body = h::c_fn(code, def);
        if check_count(body, "__sc_bounds(") + check_count(body, "__sc_range(") != 0 {
            eprintln("{}{}", def, body);
        }
        assert(check_count(body, "__sc_bounds(") + check_count(body, "__sc_range(") == 0, def);
    }
    let kept: []str = [
        // Unproved rule shapes (kept by design until BCE proves them):
        "int32_t sub_views(Slice__i32 xs, size_t n) {",
        "int32_t pairs(Slice__i32 xs) {",
        "int32_t loops(Slice__i32 xs, size_t start) {",
        "int32_t switches(Slice__i32 xs, const Array__i32__4 *a, size_t i) {",
        "int32_t casts_and_bridges(Slice__i32 xs, size_t i, size_t i0) {",
        // Must-keep safety checks:
        "int32_t keep_closure(Slice__i32 xs, size_t start) {",
        "int32_t keep_raw_alias(const UnsafeCell__Vector__i32 *c, size_t i) {",
        "int32_t keep_step2(Slice__i32 xs) {",
        "int32_t keep_wrapping(Slice__i32 xs, size_t i) {",
        "int32_t keep_offset(Slice__i32 xs, size_t i) {",
        "uint8_t keep_bumped_cursor(Cur *restrict c) {",
        "int32_t keep_pop_loop(Vector__i32 *restrict v) {",
    ];
    for def in kept {
        assert(check_count(h::c_fn(code, def), "__sc_bounds(") != 0, def);
    }
}

// The rules' programs run: the proved accesses give the same values, and each kept check fires.
fn rule_programs(b: &mut h::ExitBatch) {
    let sums = format(
        "{}fn main(argv: Vector<str>) i32 {{\n    let mut v = Vector::<i32>::new();\n    for k in 0..argv.len() + 23 {{\n        v.push(k as i32);\n    }}\n    let xs = v.as_slice();\n    let mut a = Array::<i32, 8>::new();\n    let mut a4 = Array::<i32, 4>::new();\n    for k in 0..8usize {{\n        a[k] = k as i32;\n    }}\n    for k in 0..4usize {{\n        a4[k] = k as i32 + 1;\n    }}\n    let i = argv.len() + 2;\n    let mut t = join_access(xs) + eq_len(xs, xs) + last_nonempty(xs) + assert_guard(xs, i) + array_const(&a, i);\n    t += derived_index(xs, i) + sub_views(xs, i) + min_len(xs, xs[..5]) + or_return(xs, i, i + 1) + pairs(xs);\n    t += loops(xs, i) + switches(xs, &a4, i) + casts_and_bridges(xs, i, 99);\n    return t - 7025;\n}}\n",
        RULES,
    );
    b.add("the proved accesses keep their values", &sums, 0);
    let counted = format(
        "{}fn main(argv: Vector<str>) i32 {{\n    let mut v = Vector::<i32>::new();\n    for k in 0..argv.len() + 23 {{\n        v.push(k as i32);\n    }}\n    let xs = v.as_slice();\n    let mut a = Array::<u32, 8>::new();\n    let i = argv.len() + 2;\n    let t = counters(xs) + bridges(xs, &mut a, i, 11) + bridges(xs, &mut a, 40, 3);\n    return t % 200 - 47;\n}}\n",
        RULES,
    );
    b.add("the counters, bridges and cast pairs keep their values", &counted, 0);
    let closure = format(
        "{}fn main(argv: Vector<str>) i32 {{\n    let mut v = Vector::<i32>::new();\n    v.push(1);\n    v.push(2);\n    return keep_closure(v.as_slice(), argv.len());\n}}\n",
        RULES,
    );
    b.add_trap("a closure's write to a captured index", &closure, "index out of bounds");
    let alias = format(
        "{}fn main(argv: Vector<str>) i32 {{\n    let mut v = Vector::<i32>::new();\n    v.push(5);\n    let c = UnsafeCell::<Vector<i32>>::new(v);\n    return keep_raw_alias(&c, argv.len() - 1);\n}}\n",
        RULES,
    );
    b.add_trap("a pop through an aliasing pointer", &alias, "index out of bounds");
    let pop = format(
        "{}fn main(argv: Vector<str>) i32 {{\n    let mut v = Vector::<i32>::new();\n    for k in 0..argv.len() + 3 {{\n        v.push(k as i32);\n    }}\n    return keep_pop_loop(&mut v);\n}}\n",
        RULES,
    );
    b.add_trap("a loop that shrinks its vector", &pop, "index out of bounds");
    let cur = format(
        "{}fn main(argv: Vector<str>) i32 {{\n    let mut v = Vector::<u8>::new();\n    v.push(1);\n    let mut c = Cur {{ buf: v, pos: argv.len() - 1 }};\n    return keep_bumped_cursor(&mut c) as i32;\n}}\n",
        RULES,
    );
    b.add_trap("a cursor a call bumps", &cur, "index out of bounds");
}

@test
fn exit_cases_02() {
    let mut b = h::ExitBatch::new();
    rule_programs(&mut b);
    coalescing_panic_parity_cases(&mut b);
    guard_widening_keeps_its_panic(&mut b);
    join_versions_are_path_sound_cases(&mut b);
    loop_header_kills_lengths_the_loop_writes_cases(&mut b);
    default_mode_parity_cases(&mut b);
    b.run();
}

// Every discharged arithmetic, slice-bounds, and SIMD obligation produces a prover stamp in `facts`
// (regression guard against lost stamps on `x + (b as u32)` or bodies with `forall` contracts).
@test
fn discharged_obligations_match_prover_stamps() {
    let src = M"(import std::simd;

pub fn check_all(xs: []u32, dst: []mut u32, arr: &[u32; 8], i: usize, k: usize, b: bool, a: u32, c: u32) u32
    requires xs.len() >= 4 && dst.len() >= 4 && i <= xs.len() - 4 && i <= dst.len() - 4 && k < 8
    requires forall m in 0..xs.len() { xs[m] <= 1000 }
    requires a <= 1000 && c <= 1000 && arr[k] <= 1000
{
    let s1 = xs[i] + (b as u32);
    let s2 = a + c;
    let s3 = arr[k] + (b as u32);
    let loaded = simd::load::<u32, 4>(xs, i);
    let va = u32x4::splat(a);
    let vc = u32x4::splat(c);
    let vsum = va + vc;
    simd::store(dst, i, vsum.min(loaded));
    return s1 + s2 + s3;
}
)";
    let p = typed_package(src);
    let u = (p.modules.len() - 1) as ModuleId;
    let node = find_fn(&p, "check_all");
    assert(node != NODE_NONE, "check_all found");
    let mut lw = irl::Lowerer::new(&p, u, node);
    assert(lw.lower_fn(node), "check_all lowers");
    let mut keep = irl::Keep::new();
    keep.put(&lw);
    let mut comp = Vector::<u32>::new();
    comp.push(0xFFFFFFFFu32);
    let mut skip = Vector::<bool>::new();
    for m in 0..p.modules.len() {
        skip.push(m != u as usize);
    }
    let mut held = Vector::<bool>::new();
    held.resize_default(p.modules.len());
    let mut facts = Vector::<u64>::new();
    let mut reads = Vector::<Vector<u64>>::new();
    let mut no_br = Vector::<Vector<u64>>::new();
    let mut no_bh = Vector::<bool>::new();
    let mut warned: u32 = 0;
    let mut lint = loader::ProofLint { spent: 0, hints: Vector::<loader::ProofHint>::new() };
    assert(
        prv::check_kept(
            &p,
            &keep,
            &comp,
            &skip,
            skip.as_slice()[0..0],
            None,
            &mut held,
            &mut facts,
            &mut reads,
            false,
            &mut no_br,
            &mut no_bh,
            &mut warned,
            &mut lint,
        ),
        "all obligations prove cleanly",
    );
    let mut cbits = Vector::<u64>::new();
    cbits.resize_default((lw.body.blocks_len() + 63) / 64);
    for cs in 0..lw.body.contracts.len() {
        ir::site_mark(&lw.body, lw.body.contracts[cs], &mut cbits);
    }
    let mut expected_checks: usize = 0;
    let mut expected_bounds: usize = 0;
    let mut expected_group: usize = 0;
    let mut expected_arith: usize = 0;
    for bi in 0..lw.body.blocks_len() {
        if ir::in_blocks(&cbits, bi as u32) {
            continue;
        }
        let blk = lw.body.block(bi as ir::BlockId);
        for si in blk.stmt_start..blk.stmt_start + blk.stmt_len {
            let st = lw.body.stmt(si);
            if st.kind == ir::ST_ASSIGN {
                let rv = lw.body.rvalue(st.rvalue);
                if rv.kind == ir::RV_INTRINSIC && rv.c == ir::IN_BOUNDS {
                    expected_bounds += 1;
                    expected_checks += 1;
                } else if rv.kind == ir::RV_INTRINSIC && rv.c == ir::IN_BOUNDS_GROUP {
                    expected_group += 1;
                    expected_checks += 1;
                } else if rv.kind == ir::RV_BINARY && (rv.c == tok::TokenType::Plus as u8 || rv.c == tok::TokenType::Minus as u8) {
                    expected_arith += 1;
                }
            }
        }
    }
    let mut stamped_checks: usize = 0;
    let mut stamped_arith: usize = 0;
    for fi in 0..facts.len() {
        let rid = (facts[fi] & 0xFFFFFFFFu64) as u32;
        let tag = rid & ir::FACT_TAG_MASK;
        if tag == ir::FACT_ARITH_NUW || tag == ir::FACT_ARITH_NSW {
            stamped_arith += 1;
        } else if tag == 0 {
            stamped_checks += 1;
        }
    }
    // 3 bounds checks (`arr[k]`, `simd::load`, `simd::store`) and 6 checked additions (`s1`, `s2`, `s3`, `vsum`, `s1 + s2`, `+ s3`).
    let msg = format(
        "checks={}/{} (bounds={} group={}) arith={}/{} facts={}",
        expected_checks,
        stamped_checks,
        expected_bounds,
        expected_group,
        expected_arith,
        stamped_arith,
        facts.len(),
    );
    assert(expected_bounds >= 1 && expected_group >= 2 && expected_arith >= 6, msg.as_str());
    assert_eq(stamped_checks, expected_checks);
    assert_eq(stamped_arith, expected_arith);
}

@test
fn prelude_view_length_tracking() {
    let src = M"(@noinline
fn shrink_slice(p: &mut []i32) {
    *p = (*p)[0..0];
}
@used @noinline
pub fn view_as_slice_before(v: &Vector<i32>) i32 {
    let n = v.len();
    let sp = v.as_slice();
    let mut sum: i32 = 0;
    for i in 0..n {
        sum = sum.wrapping_add(sp[i]);
    }
    return sum;
}
@used @noinline
pub fn view_as_slice_after(v: &Vector<i32>) i32 {
    let sp = v.as_slice();
    let n = v.len();
    let mut sum: i32 = 0;
    for i in 0..n {
        sum = sum.wrapping_add(sp[i]);
    }
    return sum;
}
@used @noinline
pub fn view_as_mut_slice_write(v: &mut Vector<i32>, x: i32) {
    let n = v.len();
    let sp = v.as_mut_slice();
    for i in 0..n {
        sp[i] = x;
    }
}
@used @noinline
pub fn view_as_str(s: &String) u8 {
    let sp = s.as_str();
    let n = s.len();
    let mut acc: u8 = 0;
    for i in 0..n {
        acc ^= sp.byte_at(i);
    }
    return acc;
}
@used @noinline
pub fn keep_view_reassign(v: &Vector<i32>, i: usize) i32 {
    let n = v.len();
    let mut sp = v.as_slice();
    if n > 0 {
        sp = sp[1..];
    }
    if i < n {
        return sp[i];
    }
    return 0;
}
@used @noinline
pub fn keep_view_field_write(v: &Vector<i32>, i: usize) i32 {
    let n = v.len();
    let mut sp = v.as_slice();
    unsafe sp.len = 0;
    if i < n {
        return sp[i];
    }
    return 0;
}
@used @noinline
pub fn keep_view_addr_taken(v: &Vector<i32>, i: usize) i32 {
    let n = v.len();
    let mut sp = v.as_slice();
    shrink_slice(&mut sp);
    if i < n {
        return sp[i];
    }
    return 0;
}
)";
    let c = h::compile_c_user(src);
    assert(c.ok(), "prelude view cases compile");
    let code = unsafe str::from_cstr(c.code);
    let removed: []str = [
        "int32_t view_as_slice_before(const Vector__i32 *v) {",
        "int32_t view_as_slice_after(const Vector__i32 *v) {",
        "void view_as_mut_slice_write(Vector__i32 *restrict v, int32_t x) {",
        "uint8_t view_as_str(const String *s) {",
    ];
    for def in removed {
        let body = h::c_fn(code, def);
        if check_count(body, "__sc_bounds(") + check_count(body, "__sc_range(") != 0 {
            eprintln("{}{}", def, body);
        }
        assert(check_count(body, "__sc_bounds(") + check_count(body, "__sc_range(") == 0, def);
    }
    let kept: []str = [
        "int32_t keep_view_reassign(const Vector__i32 *v, size_t i) {",
        "int32_t keep_view_field_write(const Vector__i32 *v, size_t i) {",
        "int32_t keep_view_addr_taken(const Vector__i32 *v, size_t i) {",
    ];
    for def in kept {
        let body = h::c_fn(code, def);
        if check_count(body, "__sc_bounds(") == 0 {
            eprintln("{}{}", def, body);
        }
        assert(check_count(body, "__sc_bounds(") != 0, def);
    }
}
