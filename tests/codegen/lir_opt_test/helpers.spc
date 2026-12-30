// Shared LIR optimizer test helpers for tests/codegen/lir_opt_test/.
import lir::ir as *;
import lir::verify as verify;
import lir::print as lprint;
import lir::parse as lparse;
import lir::eval as leval;
import lir::opt as lopt;
import lir::run as lrun;
import lir::inline as il;
import lir::loops as lu;

// Package text `text` read, then optimized: each body verifies before and after.
pub(module) fn optimized(text: str) (Package, Package) {
    return optimized_fm(text, 0, false);
}

// `optimized` with the float rewrites `fm` (`FM_*`) allowed, and a fused multiply-add when `fma`.
pub(module) fn optimized_fm(text: str, fm: u8, fma: bool) (Package, Package) {
    return optimized_with(text, fm, fma, 0);
}

// `optimized_fm` with `vector` vectors interleaved (`lu::Budgets`): straight-line values pack too.
pub(module) fn optimized_with(text: str, fm: u8, fma: bool, vector: u32) (Package, Package) {
    return optimized_loops(
        text,
        fm,
        fma,
        lu::Budgets {
            peel: 0,
            partial: 0,
            version: 0,
            version_checks: u32::MAX,
            unswitch: 0,
            rotate: 0,
            vector: vector,
            interleave: vector,
            fin: 0,
        },
    );
}

// `optimized_fm` with the loop transforms' budgets `bu`.
pub(module) fn optimized_loops(text: str, fm: u8, fma: bool, bu: lu::Budgets) (Package, Package) {
    return optimized_cfg(text, fm, fma, il::SPEED, bu);
}

pub(module) fn optimized_cfg(text: str, fm: u8, fma: bool, inl: il::Budget, bu: lu::Budgets) (Package, Package) {
    return optimized_split(text, fm, fma, inl, bu, false, false);
}

// `optimized_cfg` with each 128-bit integer split into its two words when `pairs` (`Package.pairs`), the
// switches lowered to compares and branches when `switches` (`Package.switch_tree`).
pub(module) fn optimized_split(
    text: str,
    fm: u8,
    fma: bool,
    inl: il::Budget,
    bu: lu::Budgets,
    pairs: bool,
    switches: bool,
) (Package, Package) {
    let mut err = String::new();
    let q = lparse::parse(text, &mut err);
    assert(q.is_some(), err.as_str());
    let before = q.unwrap();
    let mut after = lparse::parse(text, &mut err).unwrap();
    after.fmath = fm;
    after.cpu.fma = fma;
    after.pairs = pairs;
    after.switch_tree = switches;
    let none = Vector::<bool>::new();
    lrun::optimize(&mut after, &none, lopt::Config { inline: inl, loops: bu });
    verified(&after);
    return (before, after);
}

// `optimized` when the caller needs only the optimized package (parses once).
pub(module) fn optimized_only(text: str) Package {
    let mut err = String::new();
    let q = lparse::parse(text, &mut err);
    assert(q.is_some(), err.as_str());
    let mut after = q.unwrap();
    let none = Vector::<bool>::new();
    let bu = lu::Budgets {
        peel: 0,
        partial: 0,
        version: 0,
        version_checks: u32::MAX,
        unswitch: 0,
        rotate: 0,
        vector: 0,
        interleave: 0,
        fin: 0,
    };
    lrun::optimize(&mut after, &none, lopt::Config { inline: il::SPEED, loops: bu });
    verified(&after);
    return after;
}

// The body of function `name` of `pk`.
pub(module) const fn body_of<'a>(pk: &'a Package, name: str) &'a Body {
    return &pk.bodies[pk.syms[pk.find_symbol(name) as usize].def as usize];
}

// Each function of `p` verifies.
pub(module) fn verified(p: &Package) {
    let mut v = verify::Verifier::new();
    for i in 0..p.syms.len() {
        let s = p.syms[i];
        if s.def != NONE && s.kind == SK_FUNC {
            let b = &p.bodies[s.def as usize];
            assert(v.check(p, p.spell(s.name), b) && v.check_calls(p, p.spell(s.name), b), v.err.as_str());
        }
    }
}

// The text of function `name` of `p`.
pub(module) fn text_of(p: &Package, name: str) String {
    let si = p.find_symbol(name);
    assert(si != NONE, name);
    let s = p.syms[si as usize];
    assert(s.def != NONE && s.kind == SK_FUNC, name);
    let mut out = String::new();
    lprint::print_body(p, name, &p.bodies[s.def as usize], &mut out);
    let nl = out.as_str().find("\n");
    assert(nl >= 0, name);
    return String::from_str(out.as_str().slice(nl as usize + 1, out.len()));
}

// Function `name` of `before` and of `after` on arguments `args` end alike, with value `want`.
pub(module) fn same_result(before: &Package, after: &Package, name: str, args: []u64, want: u64) {
    let mut e = leval::Eval::new(before);
    let o = e.run(before.find_symbol(name), args);
    let mut e2 = leval::Eval::new(after);
    let o2 = e2.run(after.find_symbol(name), args);
    assert_eq(o.kind, leval::EV_OK);
    assert_eq(o2.kind, leval::EV_OK);
    assert_eq(o.value, want);
    assert_eq(o2.value, want);
}

// The text of function `name` in `SC_LIR_PRINT` output `out`: to the next function.
pub(module) fn printed<'a>(out: str<'a>, name: str) str<'a> {
    let head = format("fn @{}\n", name);
    let at = out.find(&head);
    if at < 0 {
        return "";
    }
    let rest = out.slice(at as usize, out.len());
    let end = rest.slice(1, rest.len()).find("\nfn @");
    return if end < 0 {
        rest
    } else {
        rest.slice(0, end as usize + 1)
    };
}

// The times `text` holds `pat`.
pub(module) const fn count_of(text: &String, pat: str) u32 {
    let mut n: u32 = 0;
    let mut rest = text.as_str();
    let mut at = rest.find(pat);
    // Each step moves past one match.
    while at >= 0 {
        n += 1;
        rest = rest.slice(at as usize + pat.len(), rest.len());
        at = rest.find(pat);
    }
    return n;
}

// Function `name` of `before` and of `after` on arguments `args` both panic.
pub(module) fn same_panic(before: &Package, after: &Package, name: str, args: []u64) {
    let mut e = leval::Eval::new(before);
    let o = e.run(before.find_symbol(name), args);
    let mut e2 = leval::Eval::new(after);
    let o2 = e2.run(after.find_symbol(name), args);
    assert(o.kind != leval::EV_OK, name);
    assert_eq(o2.kind, o.kind);
    assert(o.msg.as_str() == o2.msg.as_str(), o2.msg.as_str());
}

// What function `name` of `p` returns for `args`.
pub(module) fn run_of(p: &Package, name: str, args: []u64) u64 {
    let mut e = leval::Eval::new(p);
    let o = e.run(p.find_symbol(name), args);
    assert_eq(o.kind, leval::EV_OK);
    return o.value;
}

// Package text `text` read, then optimized for a target that copies each by-value aggregate argument of at
// most `arg_copy` bytes itself (`Package.arg_copy`): each body verifies after.
pub(module) fn optimized_copying(text: str, arg_copy: u32) (Package, Package) {
    let mut err = String::new();
    let q = lparse::parse(text, &mut err);
    assert(q.is_some(), err.as_str());
    let before = q.unwrap();
    let mut after = lparse::parse(text, &mut err).unwrap();
    after.arg_copy = arg_copy;
    let none = Vector::<bool>::new();
    let bu = lu::Budgets {
        peel: 0,
        partial: 0,
        version: 0,
        version_checks: u32::MAX,
        unswitch: 0,
        rotate: 0,
        vector: 0,
        interleave: 0,
        fin: 0,
    };
    lrun::optimize(&mut after, &none, lopt::Config { inline: il::SPEED, loops: bu });
    let mut v = verify::Verifier::new();
    for i in 0..after.syms.len() {
        let s = after.syms[i];
        if s.def != NONE && s.kind == SK_FUNC {
            assert(v.check(&after, after.spell(s.name), &after.bodies[s.def as usize]), v.err.as_str());
        }
    }
    return (before, after);
}

// `optimized` for a target of `vector`-byte vectors that chains conditional comparisons when `ccmp` and
// pairs no accesses.
pub(module) fn optimized_target(text: str, vector: u32, ccmp: bool) (Package, Package) {
    let mut err = String::new();
    let q = lparse::parse(text, &mut err);
    assert(q.is_some(), err.as_str());
    let before = q.unwrap();
    let mut after = lparse::parse(text, &mut err).unwrap();
    after.cpu.vector = vector;
    after.ccmp = ccmp;
    after.apairs = false;
    let none = Vector::<bool>::new();
    // Straight-line values pack where vectors interleave (`lir::slp`).
    let nv: u32 = if vector != 0 {
        2
    } else {
        0
    };
    lrun::optimize(
        &mut after,
        &none,
        lopt::Config {
            inline: il::SPEED,
            loops: lu::Budgets {
                peel: 0,
                partial: 0,
                version: 0,
                version_checks: u32::MAX,
                unswitch: 0,
                rotate: 0,
                vector: nv,
                interleave: nv,
                fin: 0,
            },
        },
    );
    verified(&after);
    return (before, after);
}
