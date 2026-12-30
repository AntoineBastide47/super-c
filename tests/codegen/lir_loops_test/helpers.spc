// Shared LIR loop-optimizer runners, equivalence helpers, and budget presets.
import lir::ir as *;
import lir::verify as verify;
import lir::print as lprint;
import lir::parse as lparse;
import lir::eval as leval;
import lir::opt as lopt;
import lir::run as lrun;
import lir::inline as il;
import lir::loops as lu;

// Package text `text` read, then optimized with loop budgets `bu`: each body verifies after.
pub(module) fn optimized(text: str, bu: lu::Budgets) (Package, Package) {
    return optimized_fma(text, bu, false);
}

// `optimized` for a processor with a fused multiply-add when `fma` (`Package.fma`).
pub(module) fn optimized_fma(text: str, bu: lu::Budgets, fma: bool) (Package, Package) {
    return optimized_fm(text, bu, fma, 0);
}

// `optimized_fma` with the float rewrites `fm` (`FM_*`, `Package.fmath`) allowed.
pub(module) fn optimized_fm(text: str, bu: lu::Budgets, fma: bool, fm: u8) (Package, Package) {
    return optimized_cpu(text, bu, fma, fm, false);
}

// `optimized_fm` for a processor that predicates vector loads and stores when `vpred` (`Cpu.vpred`).
pub(module) fn optimized_cpu(text: str, bu: lu::Budgets, fma: bool, fm: u8, vpred: bool) (Package, Package) {
    return optimized_sve(text, bu, fma, fm, vpred, false);
}

// `optimized_cpu` for a build whose start-up tests SVE when `rt` (`Package.sve_byte`).
pub(module) fn optimized_sve(text: str, bu: lu::Budgets, fma: bool, fm: u8, vpred: bool, rt: bool) (Package, Package) {
    let mut err = String::new();
    let q = lparse::parse(text, &mut err);
    assert(q.is_some(), err.as_str());
    let before = q.unwrap();
    let mut after = lparse::parse(text, &mut err).unwrap();
    after.cpu.fma = fma;
    after.cpu.vpred = vpred;
    after.sve_byte = rt;
    after.fmath = fm;
    let none = Vector::<bool>::new();
    lrun::optimize(&mut after, &none, lopt::Config { inline: il::SPEED, loops: bu });
    let mut v = verify::Verifier::new();
    for i in 0..after.syms.len() {
        let s = after.syms[i];
        if s.def != NONE && s.kind == SK_FUNC {
            let b = &after.bodies[s.def as usize];
            assert(v.check(&after, after.spell(s.name), b), v.err.as_str());
        }
    }
    return (before, after);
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

// The times `text` holds `pat`.
pub(module) const fn count(text: &String, pat: str) u32 {
    let mut n: u32 = 0;
    let mut s = text.as_str();
    let mut at = s.find(pat);
    // Each step moves past one match.
    while at >= 0 {
        n += 1;
        s = s.slice(at as usize + pat.len(), s.len());
        at = s.find(pat);
    }
    return n;
}

// Function `name` of `before` and of `after` on arguments `args` end alike: both return `want`, or with
// `panics` both panic with the same message.
pub(module) fn same_outcome(before: &Package, after: &Package, name: str, args: []u64, want: u64, panics: bool) {
    let mut e = leval::Eval::new(before);
    let o = e.run(before.find_symbol(name), args);
    let mut e2 = leval::Eval::new(after);
    let o2 = e2.run(after.find_symbol(name), args);
    assert_eq(o.kind, o2.kind);
    assert(o.msg.as_str() == o2.msg.as_str(), o2.msg.as_str());
    assert(panics == (o.kind != leval::EV_OK), o.msg.as_str());
    if !panics {
        assert_eq(o.value, want);
        assert_eq(o2.value, want);
    }
}

// Function `name` of `before` and of `after` on arguments `args` return the same value.
pub(module) fn same_as(before: &Package, after: &Package, name: str, args: []u64) {
    let mut e = leval::Eval::new(before);
    let o = e.run(before.find_symbol(name), args);
    assert(o.kind == leval::EV_OK, o.msg.as_str());
    let mut e2 = leval::Eval::new(after);
    let o2 = e2.run(after.find_symbol(name), args);
    assert_eq(o.kind, o2.kind);
    assert(o.msg.as_str() == o2.msg.as_str(), o2.msg.as_str());
    assert_eq(o.value, o2.value);
}

pub(module) const NO_LOOPS: lu::Budgets = lu::Budgets {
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
pub(module) const PEEL: lu::Budgets = lu::Budgets {
    peel: 200,
    partial: 0,
    version: 0,
    version_checks: u32::MAX,
    unswitch: 0,
    rotate: 0,
    vector: 0,
    interleave: 0,
    fin: 0,
};
pub(module) const VERSION: lu::Budgets = lu::Budgets {
    peel: 0,
    partial: 0,
    version: 200,
    version_checks: u32::MAX,
    unswitch: 0,
    rotate: 0,
    vector: 0,
    interleave: 0,
    fin: 0,
};
pub(module) const UNSWITCH: lu::Budgets = lu::Budgets {
    peel: 0,
    partial: 0,
    version: 0,
    version_checks: u32::MAX,
    unswitch: 50,
    rotate: 0,
    vector: 0,
    interleave: 0,
    fin: 0,
};
pub(module) const ROTATE: lu::Budgets = lu::Budgets {
    peel: 0,
    partial: 0,
    version: 0,
    version_checks: u32::MAX,
    unswitch: 0,
    rotate: 8,
    vector: 0,
    interleave: 0,
    fin: 0,
};
pub(module) const VECTOR: lu::Budgets = lu::Budgets {
    peel: 0,
    partial: 0,
    version: 0,
    version_checks: u32::MAX,
    unswitch: 0,
    rotate: 0,
    vector: 2,
    interleave: 2,
    fin: 0,
};
pub(module) const PARTIAL: lu::Budgets = lu::Budgets {
    peel: 0,
    partial: 32,
    version: 0,
    version_checks: u32::MAX,
    unswitch: 0,
    rotate: 0,
    vector: 0,
    interleave: 0,
    fin: 0,
};

// The value function `name` of `p` returns on `args`.
pub(module) fn run_value(p: &Package, name: str, args: []u64) u64 {
    let mut e = leval::Eval::new(p);
    let o = e.run(p.find_symbol(name), args);
    assert_eq(o.kind, leval::EV_OK);
    return o.value;
}

pub(module) const FIN: lu::Budgets = lu::Budgets {
    peel: 0,
    partial: 0,
    version: 0,
    version_checks: u32::MAX,
    unswitch: 0,
    rotate: 0,
    vector: 0,
    interleave: 0,
    fin: 512,
};

// A loop whose final values are polynomials of the iteration goes: its body copied for iterations 0 to
// the degree, the copies' differences times the binomials of the trip count.
pub(module) fn closed(text: str, name: str) (Package, Package) {
    let (b, a) = optimized(text, FIN);
    let t = text_of(&a, name);
    assert(!t.contains("br ") && !t.contains("jmp "), t.as_str());
    return (b, a);
}

// Package text `text` read, then optimized with loop budgets `bu` for a target whose accesses step their
// base (`Package.postinc`): each body verifies after.
pub(module) fn optimized_stepping(text: str, bu: lu::Budgets) (Package, Package) {
    return optimized_flagged(text, bu, true, false);
}

// `optimized_stepping` for a target whose accesses step their base when `postinc`, whose loops carry
// 32-bit counters extended when `wide` (`Package.wide_ivs`).
pub(module) fn optimized_flagged(text: str, bu: lu::Budgets, postinc: bool, wide: bool) (Package, Package) {
    let mut err = String::new();
    let q = lparse::parse(text, &mut err);
    assert(q.is_some(), err.as_str());
    let before = q.unwrap();
    let mut after = lparse::parse(text, &mut err).unwrap();
    after.postinc = postinc;
    after.wide_ivs = wide;
    let none = Vector::<bool>::new();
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

// `optimized_for` for a target with hardware predicated masked vector loads/stores (`Cpu.vpred`).
pub(module) fn optimized_pred(text: str, bu: lu::Budgets, vector: u32, vops: u8, accs: u32) (Package, Package) {
    let mut err = String::new();
    let q = lparse::parse(text, &mut err);
    assert(q.is_some(), err.as_str());
    let before = q.unwrap();
    let mut after = lparse::parse(text, &mut err).unwrap();
    after.cpu.vector = vector;
    after.cpu.vpred = true;
    after.vops = vops;
    after.vec_accs = accs;
    let none = Vector::<bool>::new();
    lrun::optimize(&mut after, &none, lopt::Config { inline: il::SPEED, loops: bu });
    let mut v = verify::Verifier::new();
    for i in 0..after.syms.len() {
        let s = after.syms[i];
        if s.def != NONE && s.kind == SK_FUNC {
            let b = &after.bodies[s.def as usize];
            assert(v.check(&after, after.spell(s.name), b), v.err.as_str());
        }
    }
    return (before, after);
}

// Package text `text` read, then optimized with loop budgets `bu` for a target of `vector`-byte registers
// that converts vectors and shifts their lanes as `vops` says (`Package.vops`): each body verifies after.
pub(module) fn optimized_for(text: str, bu: lu::Budgets, vector: u32, vops: u8) (Package, Package) {
    return optimized_with(text, bu, vector, vops, 0, false);
}

// `optimized_for` with `accs` vector registers for a loop's reductions (`Package.vec_accs`), and with no
// widening sums when `no_sumw` (`Package.vec_sumw`: a target that widens a count's lanes as masks).
pub(module) fn optimized_with(text: str, bu: lu::Budgets, vector: u32, vops: u8, accs: u32, no_sumw: bool) (
    Package,
    Package
) {
    return optimized_min(text, bu, vector, vops, accs, no_sumw, VMIN_EXACT);
}

// `optimized_with` for a target that computes a minimumNumber of float vectors as `vminnum` gives
// (`Package.vminnum`).
pub(module) fn optimized_min(text: str, bu: lu::Budgets, vector: u32, vops: u8, accs: u32, no_sumw: bool, vminnum: u8) (
    Package,
    Package
) {
    return optimized_regs(text, bu, vector, vops, accs, no_sumw, vminnum, 0, 0, 0);
}

// `optimized_min` for a target whose generator gives the vector values that live past their block `homes`
// registers, `calls` in a body that calls, and keeps `temps` for a block's own values (`Package.vec_homes`,
// `vec_homes_call`, `vec_temps`).
pub(module) fn optimized_regs(
    text: str,
    bu: lu::Budgets,
    vector: u32,
    vops: u8,
    accs: u32,
    no_sumw: bool,
    vminnum: u8,
    homes: u32,
    calls: u32,
    temps: u32,
) (Package, Package) {
    let mut err = String::new();
    let q = lparse::parse(text, &mut err);
    assert(q.is_some(), err.as_str());
    let before = q.unwrap();
    let mut after = lparse::parse(text, &mut err).unwrap();
    after.cpu.vector = vector;
    after.vops = vops;
    after.vec_accs = accs;
    after.vec_homes = homes;
    after.vec_homes_call = calls;
    after.vec_temps = temps;
    after.vminnum = vminnum;
    if no_sumw {
        after.vec_sumw = 0;
    }
    let none = Vector::<bool>::new();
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

pub(module) const FIN_ONLY: lu::Budgets = lu::Budgets {
    peel: 0,
    partial: 0,
    version: 0,
    version_checks: u32::MAX,
    unswitch: 0,
    rotate: 0,
    vector: 0,
    interleave: 0,
    fin: 1,
};
