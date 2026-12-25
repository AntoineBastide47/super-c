// Core IR memory-effect, value-version, and integer-interval fact service over one elaborated `CoreBody`.
// Provides three layers consumed by `ir::bce` and `ir::h2s`: pure per-op memory effects (`stmt_effect`,
// `term_effect`), RPO forward-walk version/generation tracking (`Facts`), and a bounded on-demand
// intraprocedural interval/stride/known-bits solver (`IFact`). Tables have fixed bounds and degrade to unknown.
import ast::ast as *;
import lexer::token_type as tt;
import ir::core as ir;
import ir::layout as lay;
import ir::capture as cap;
import module::loader as loader;

/// Memory effect kinds returned by `stmt_effect` and `term_effect`.
pub(package) const EF_NONE: u8 = 0; /// reads at most
pub(package) const EF_WRITE: u8 = 1; /// writes place `a`
pub(package) const EF_PTR: u8 = 2; /// writes through pointer operand `a` (memory/atomic/vector/volatile store)
pub(package) const EF_SYNC: u8 = 3; /// ordered atomic synchronization without local write
pub(package) const EF_CALL: u8 = 4; /// opaque call writing heap, statics, escaped roots, and `roots`
pub(package) const EF_DROP: u8 = 5; /// drops place `a`
pub(package) const EF_ASM: u8 = 6; /// inline assembly: opaque heap write plus output `roots`

const ROOTS_MAX: u32 = 16;

/// Memory effect of one statement or terminator; `over` flags overflow past `roots[16]`.
pub(package) struct Effect {
    pub(package) roots: [u32; 16],
    pub(package) a: u32,
    pub(package) n: u32,
    pub(package) kind: u8,
    pub(package) over: bool,
}

const fn effect(kind: u8, a: u32) Effect {
    return Effect { roots: [[0] = 0u32], a: a, n: 0, kind: kind, over: false };
}

const fn push_root(e: &mut Effect, l: u32) {
    for i in 0..e.n {
        if e.roots[i as usize] == l {
            return;
        }
    }
    if e.n >= ROOTS_MAX {
        e.over = true;
        return;
    }
    e.roots[e.n as usize] = l;
    e.n += 1;
}

/// Compute the pure memory effect of statement `s` in `b`.
pub(package) fn stmt_effect(b: &ir::CoreBody, s: &ir::Statement) Effect {
    if s.kind != ir::ST_ASSIGN {
        return effect(EF_NONE, ir::IR_NONE);
    }
    let rv = b.rvalue(s.rvalue);
    if rv.kind == ir::RV_SIMD {
        assert(rv.c as usize < ir::SIMD_CODES, "an RV_SIMD code without a table row");
        if ir::simd_writes(rv.c) {
            return effect(EF_PTR, b.oper_arg(rv.a as usize));
        }
    }
    if rv.kind == ir::RV_INTRINSIC && (rv.c == ir::IN_VOLATILE_STORE || rv.c == ir::IN_NT_STORE || rv.c == ir::IN_SIMD_STORE_NT || rv.c == ir::IN_SIMD_STORE_INTERLEAVED) {
        return effect(EF_PTR, b.oper_arg(rv.a as usize));
    }
    if rv.kind == ir::RV_INTRINSIC && rv.c == ir::IN_ASM {
        let mut e = effect(EF_ASM, s.place);
        let nout = b.asms.at(rv.item.node as usize).nout;
        for i in 0..nout {
            let op = b.operand(b.oper_arg((rv.a + i) as usize));
            push_root(&mut e, b.place(op.data).base);
        }
        return e;
    }
    return effect(EF_WRITE, s.place);
}

const fn relaxed(b: &ir::CoreBody, opid: u32) bool {
    let op = b.operand(opid);
    if op.kind != ir::OP_CONST {
        return false;
    }
    let c = b.constant(op.data);
    return c.kind == ir::CK_INT && c.val == 0;
}

const fn prelude_single_arg_name<'a>(pkg: &'a loader::Package, b: &ir::CoreBody, t: &ir::Terminator) str<'a> {
    if t.kind != ir::TM_CALL || t.callee.node == NODE_NONE || t.args_len != 1 || t.dests_len != 1 {
        return "";
    }
    let md = pkg.modules.at(t.callee.module as usize);
    if !md.prelude {
        return "";
    }
    let da = pkg.module_ast_const(t.callee.module);
    if da.at_const(t.callee.node).kind != NodeKind::NODE_FUNCTION {
        return "";
    }
    if b.operand(b.oper_arg(t.args_start as usize)).kind == ir::OP_CONST {
        return "";
    }
    let ns = da.at_const(da.ext_name(t.callee.node)).as_data.name.text;
    return md.source.as_str().slice(ns.start as usize, ns.end as usize);
}

pub(package) const fn is_prelude_len_call(pkg: &loader::Package, b: &ir::CoreBody, t: &ir::Terminator) bool {
    return prelude_single_arg_name(pkg, b, t) == "len";
}

pub(package) const VIEW_NONE: u8 = 0;
pub(package) const VIEW_SHARED: u8 = 1;
pub(package) const VIEW_MUT: u8 = 2;

pub(package) const fn is_prelude_view_call(pkg: *const loader::Package, b: &ir::CoreBody, t: &ir::Terminator) u8 {
    let pk = unsafe &*pkg;
    let name = prelude_single_arg_name(pk, b, t);
    if name.len() == 0 {
        return VIEW_NONE;
    }
    let mp = pk.modules.at(t.callee.module as usize).path.as_str();
    if name == "as_slice" {
        if mp == "__std::vector" || mp == "std::vector" || mp == "__std::slice" || mp == "std::slice" || mp == "__std::array" || mp == "std::array" || mp == "__std::static_vector" || mp == "std::static_vector" {
            return VIEW_SHARED;
        }
        return VIEW_NONE;
    }
    if name == "as_mut_slice" {
        if mp == "__std::vector" || mp == "std::vector" || mp == "__std::array" || mp == "std::array" || mp == "__std::static_vector" || mp == "std::static_vector" {
            return VIEW_MUT;
        }
        return VIEW_NONE;
    }
    if name == "as_str" {
        if mp == "__std::string" || mp == "std::string" {
            return VIEW_SHARED;
        }
        return VIEW_NONE;
    }
    return VIEW_NONE;
}

pub(package) const fn elided_mut(pkg: &loader::Package, b: &ir::CoreBody, t: &ir::Terminator, i: u32) bool {
    let op = b.operand(b.oper_arg((t.args_start + i) as usize));
    if op.kind == ir::OP_CONST || op.ty == TYPE_NONE || t.callee.node == NODE_NONE || Ast::in_body(t.callee.node) {
        return false;
    }
    let pk = pkg;
    let ok = pk.module_ast_const(b.module).type_at(op.ty).kind;
    if ok == TypeKind::TYPE_REFERENCE || ok == TypeKind::TYPE_POINTER {
        return false;
    }
    let a = pk.module_ast_const(t.callee.module);
    if a.at_const(t.callee.node).kind != NodeKind::NODE_FUNCTION {
        return false;
    }
    let ps = a.ext(t.callee.node).function.params;
    if i >= ps.len {
        return false;
    }
    let pt = a.type_of(a.list(ps)[i as usize]);
    if pt == TYPE_NONE {
        return false;
    }
    let py = a.type_at(pt);
    return py.kind == TypeKind::TYPE_REFERENCE && py.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8;
}

/// Compute the memory effect of terminator `t` in `b` (call destination writes apply afterwards).
pub(package) fn term_effect(pkg: &loader::Package, b: &ir::CoreBody, t: &ir::Terminator) Effect {
    if t.kind == ir::TM_DROP {
        let k = pkg.module_ast_const(b.module).type_at(b.place(t.a).ty).kind;
        if k == TypeKind::TYPE_BUILTIN || k == TypeKind::TYPE_POINTER || k == TypeKind::TYPE_REFERENCE {
            return effect(EF_NONE, ir::IR_NONE);
        }
        return effect(EF_DROP, t.a);
    }
    if t.kind != ir::TM_CALL {
        return effect(EF_NONE, ir::IR_NONE);
    }
    let k = t.intr;
    if k != ir::CI_NONE {
        let a0 = b.oper_arg(t.args_start as usize);
        if k == ir::CI_FENCE {
            if relaxed(b, a0) {
                return effect(EF_NONE, ir::IR_NONE);
            }
            return effect(EF_SYNC, ir::IR_NONE);
        }
        if k == ir::CI_ATOMIC_LOAD {
            if relaxed(b, b.oper_arg((t.args_start + 1) as usize)) {
                return effect(EF_NONE, ir::IR_NONE);
            }
            return effect(EF_SYNC, ir::IR_NONE);
        }
        return effect(EF_PTR, a0);
    }
    if is_prelude_len_call(pkg, b, t) {
        return effect(EF_NONE, ir::IR_NONE);
    }
    let ma = call_access(pkg, b, t);
    if ma.kind == MA_READ {
        return effect(EF_NONE, ir::IR_NONE);
    }
    if ma.kind == MA_WRITE {
        return effect(EF_PTR, ma.arg);
    }
    let mut e = effect(EF_CALL, ir::IR_NONE);
    let da = pkg.module_ast_const(b.module);
    for i in 0..t.args_len {
        let op = b.operand(b.oper_arg((t.args_start + i) as usize));
        if op.kind == ir::OP_CONST {
            continue;
        }
        let y = da.type_at(op.ty);
        if (y.kind == TypeKind::TYPE_REFERENCE && y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 || elided_mut(
            pkg,
            b,
            t,
            i,
        )) && !b.place_has_deref(op.data) {
            push_root(&mut e, b.place(op.data).base);
        }
    }
    return e;
}

pub(package) const MA_NONE: u8 = 0;
pub(package) const MA_READ: u8 = 1;
pub(package) const MA_WRITE: u8 = 2;
pub(package) const MA_LANES: u8 = 3;

/// Summary of a `@c_reads` / `@c_writes` / `@c_lane_access` memory-access attribute on a call terminator.
pub(package) struct MemAccess {
    pub(package) kind: u8, // `MA_*` access class
    pub(package) arg: u32, // pointer `OperandId` (`IR_NONE` for `MA_NONE`/`MA_LANES`)
    pub(package) bytes: u64, // constant byte count when static
    pub(package) bytes_node: NodeId, // symbolic byte-count AST node if non-constant
    pub(package) module: ModuleId,
}

pub(package) fn call_access(pkg: &loader::Package, b: &ir::CoreBody, t: &ir::Terminator) MemAccess {
    let mut ma = MemAccess { kind: MA_NONE, arg: ir::IR_NONE, bytes: 0, bytes_node: NODE_NONE, module: t.callee.module };
    if t.kind != ir::TM_CALL || t.callee.node == NODE_NONE || Ast::in_body(t.callee.node) {
        return ma;
    }
    let a = pkg.module_ast_const(t.callee.module);
    if a.at_const(t.callee.node).kind != NodeKind::NODE_FUNCTION {
        return ma;
    }
    if a.attr_of(t.callee.node, AttrKind::ATTR_C_LANE_ACCESS) != null {
        ma.kind = MA_LANES;
        return ma;
    }
    let ks: [AttrKind; 2] = [AttrKind::ATTR_C_WRITES, AttrKind::ATTR_C_READS];
    for k in ks {
        let at = switch a.attr_ref(t.callee.node, k) {
            Some(at) => at,
            None => {
                continue;
            },
        };
        let v = a.attr_value(t.callee.node, k);
        if !v.ok || v.v >= t.args_len as u64 {
            return ma;
        }
        ma.kind = pick(k == AttrKind::ATTR_C_READS, MA_READ, MA_WRITE);
        ma.arg = b.oper_arg((t.args_start + v.v as u32) as usize);
        ma.bytes = v.w[0];
        if v.w[1] != 0 {
            let es = a.at_const(at.arg).as_data.array_literal.elements;
            ma.bytes_node = a.list(es)[1];
        }
        return ma;
    }
    return ma;
}

/// Resolved value identity: a constant, `(local, version) + off`, or opaque.
/// Equal `(l, v, off)` keys denote identical runtime values (even under wrapping), but different
/// offsets imply no arithmetic order without overflow proof.
pub(package) struct VKey {
    pub(package) c: i64,
    pub(package) off: i64,
    pub(package) l: u32,
    pub(package) v: u32,
    pub(package) is_const: bool,
    pub(package) is_local: bool,
}

pub(package) const fn vkey_none() VKey {
    return VKey { is_const: false, c: 0, is_local: false, l: 0, v: 0, off: 0 };
}

/// Version-stamped local copy binding `dest(my_v) == src(src_v)`.
/// Valid only while `ver(dest) == my_v` and `ver(src) == src_v`.
pub(package) struct CopyBind {
    pub(package) src: u32,
    pub(package) src_v: u32,
    pub(package) my_v: u32,
    pub(package) ok: bool,
}
const READS_MAX: usize = 16;

/// Memoized numeric cast `(k as ty) == d(dv)` invalidated when `d` is reassigned.
pub(package) struct CastEnt {
    pub(package) k: VKey,
    pub(package) ty: TypeId,
    pub(package) d: u32,
    pub(package) dv: u32,
}

/// Cached load `l(v) = *pl` stamped with heap/base/place/field generations `(hg, bg, pg, fg)` for redundant-load reuse.
pub(package) struct ReadEnt {
    pub(package) pl: u32,
    pub(package) l: u32,
    pub(package) v: u32,
    pub(package) hg: u32, // heap generation at load
    pub(package) bg: u32, // base-local generation at load
    pub(package) pg: u32, // place-kill generation at load
    pub(package) fg: u32, // field-group generation at load
}

/// Version-stamped affine or constant binding `dest(my_v) == src(src_v) + c` (or constant `c` in `constof`).
pub(package) struct AffBind {
    pub(package) src: u32,
    pub(package) src_v: u32,
    pub(package) c: i64,
    pub(package) my_v: u32,
    pub(package) ok: bool,
}

/// Version-stamped reference provenance `dest(my_v) == &pl` used to resolve dereferenced slice/field places.
pub(package) struct RefBind {
    pub(package) pl: u32,
    pub(package) my_v: u32,
    pub(package) ok: bool,
}

/// High-bit tag marking a synthetic place identity (low bits hold the reference local of `[r, deref, .len]`).
pub(package) const SYNTH_PL: u32 = 0x80000000u32;

// Initial table capacity sized for a typical small body so each worker's ~70 tables avoid upfront bloat
// while growing once to the largest body seen.
pub(package) const TABLE_MIN: usize = 64;

const EXPOSED_MAX: usize = 64;
const ESC_MAX: usize = 16;
const IWIDTH_MAX: usize = 64;
const IPOOL_MAX: usize = 65536;
const PKILL_MAX: usize = 256;

/// Undo-log record for a single version/generation bump rolled back when leaving a dominator-tree scope.
pub(package) struct LOp {
    pub(package) a: u32, // local index or generation counter tag
    pub(package) p: u32, // previous version/generation value
    pub(package) k: u8, // log operation kind
}

/// Recorded write to a projected place `(base, pl)` at place-generation `pg`, used to invalidate `ReadEnt`s selectively.
pub(package) struct PKill {
    pub(package) base: u32,
    pub(package) pg: u32,
    pub(package) pl: u32,
}

/// Per-local integer abstract value: signed-magnitude interval `[lo, hi]` (`ln`/`hn` sign bits),
/// stride/phase `ph + k * st` (`st == 1` unstrided), and two's-complement known-zero/known-one masks `kz`/`ko`.
pub(package) struct IFact {
    pub(package) lo: u64,
    pub(package) hi: u64,
    pub(package) kz: u64,
    pub(package) ko: u64,
    pub(package) st: u64,
    pub(package) ph: u64,
    pub(package) ln: bool,
    pub(package) hn: bool,
    pub(package) wid: bool,
}

/// Sparse `(local, IFact)` entry stored inside per-block interval snapshots in `ipool`.
pub(package) struct IEnt {
    pub(package) f: IFact,
    pub(package) l: u32,
}

// Signed-magnitude 65-bit integer (`-2^64+1 .. 2^64-1`) used for exact overflow-free interval endpoint arithmetic.
struct Z {
    pub(package) m: u64,
    pub(package) n: bool, // true iff negative (`m != 0`)
}

const fn zk(m: u64, n: bool) Z {
    return Z { m: m, n: n && m != 0 };
}

const fn zlt(a: Z, b: Z) bool {
    if a.n != b.n {
        return a.n;
    }
    if a.n {
        return a.m > b.m;
    }
    return a.m < b.m;
}

const fn zle(a: Z, b: Z) bool {
    return !zlt(b, a);
}

const fn zadd(a: Z, b: Z, ok: &mut bool) Z {
    if a.n == b.n {
        let (s, o) = a.m.overflowing_add(b.m);
        if o {
            *ok = false;
        }
        return zk(s, a.n);
    }
    if a.m >= b.m {
        return zk(a.m - b.m, a.n);
    }
    return zk(b.m - a.m, b.n);
}

const fn zneg(a: Z) Z {
    return zk(a.m, !a.n);
}

const fn zmul(a: Z, b: Z, ok: &mut bool) Z {
    let (p, o) = a.m.overflowing_mul(b.m);
    if o {
        *ok = false;
    }
    return zk(p, a.n != b.n);
}

const fn zres(a: Z, m: u64) u64 {
    let r = a.m % m;
    if a.n && r != 0 {
        return m - r;
    }
    return r;
}

pub(package) const fn gcd(a0: u64, b0: u64) u64 {
    let mut a = a0;
    let mut b = b0;
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    return a;
}

const fn wmask(w: u32) u64 {
    if w >= 64 {
        return 0xFFFFFFFFFFFFFFFFu64;
    }
    return (1u64 << w as u64) - 1;
}

const fn tmin(w: u32, sg: bool) Z {
    if !sg {
        return zk(0, false);
    }
    return zk(1u64 << (w - 1) as u64, true);
}

const fn tmax(w: u32, sg: bool) Z {
    if !sg {
        return zk(wmask(w), false);
    }
    return zk((1u64 << (w - 1) as u64) - 1, false);
}

const fn flo(f: &IFact) Z {
    return zk(f.lo, f.ln);
}

const fn fhi(f: &IFact) Z {
    return zk(f.hi, f.hn);
}

pub(package) const fn itop(w: u32, sg: bool) IFact {
    let a = tmin(w, sg);
    let c = tmax(w, sg);
    return IFact { lo: a.m, ln: a.n, hi: c.m, hn: c.n, kz: 0, ko: 0, st: 1, ph: 0, wid: false };
}

const fn zbits(v: Z, w: u32) u64 {
    if v.n {
        return v.m.wrapping_neg() & wmask(w);
    }
    return v.m & wmask(w);
}

const fn iconst(v: Z, w: u32) IFact {
    let bits = zbits(v, w);
    return IFact { lo: v.m, ln: v.n, hi: v.m, hn: v.n, kz: ~bits & wmask(w), ko: bits, st: 1, ph: 0, wid: false };
}

pub(package) const fn iexact(f: &IFact) bool {
    return f.lo == f.hi && f.ln == f.hn;
}

const fn iis_top(f: &IFact, w: u32, sg: bool) bool {
    let a = tmin(w, sg);
    let c = tmax(w, sg);
    return f.lo == a.m && f.ln == a.n && f.hi == c.m && f.hn == c.n && ((f.kz | f.ko) & wmask(w)) == 0 && f.st <= 1;
}

const fn iset(f: &mut IFact, a: Z, c: Z) bool {
    f.lo = a.m;
    f.ln = a.n;
    f.hi = c.m;
    f.hn = c.n;
    return zle(a, c);
}

const fn known_low(f: &IFact, w: u32) u32 {
    let k = ~(f.kz | f.ko);
    let t = k.trailing_zeros() as u32;
    if t > w {
        return w;
    }
    return t;
}

const fn sres(f: &IFact, m: u64) u64 {
    if iexact(f) {
        return zres(flo(f), m);
    }
    return f.ph % m;
}

pub(package) const fn istride(f: &IFact) u64 {
    if iexact(f) {
        return 0;
    }
    return f.st;
}

const fn wrap_stride(f: &mut IFact, w: u32) {
    if f.st <= 1 {
        return;
    }
    if !f.st.is_power_of_two() || w < 64 && f.st > 1u64 << w as u64 {
        f.st = 1;
        f.ph = 0;
    }
}

const fn ifit(f: &mut IFact, a: Z, c: Z, ok: bool, w: u32, sg: bool) {
    if ok && zle(tmin(w, sg), a) && zle(c, tmax(w, sg)) {
        let _ = iset(f, a, c);
        return;
    }
    let _ = iset(f, tmin(w, sg), tmax(w, sg));
    wrap_stride(f, w);
}

const fn exact_bits(f: &mut IFact, w: u32) {
    if iexact(f) {
        let bits = zbits(flo(f), w);
        f.kz = ~bits & wmask(w);
        f.ko = bits;
    }
}

const fn add_bits(a: &IFact, b: &IFact, neg: bool, w: u32) IFact {
    let mut r = itop(w, false);
    let t = known_low(a, w).min(known_low(b, w));
    if t == 0 {
        return r;
    }
    let m = wmask(t);
    let v = if neg {
        a.ko.wrapping_sub(b.ko)
    } else {
        a.ko.wrapping_add(b.ko)
    } & m;
    r.kz = ~v & m;
    r.ko = v;
    return r;
}

const fn add_stride(r: &mut IFact, a: &IFact, b: &IFact, neg: bool) {
    let sa = istride(a);
    let sb = istride(b);
    let g = gcd(sa, sb);
    if g <= 1 || g > 0x4000000000000000u64 {
        r.st = 1;
        r.ph = 0;
        return;
    }
    let pa = sres(a, g);
    let pb = sres(b, g);
    r.st = g;
    r.ph = if neg {
        (pa + g - pb) % g
    } else {
        (pa + pb) % g
    };
}

const fn ijoin(a: &IFact, b: &IFact) IFact {
    let mut r = *a;
    let lo = if zlt(flo(b), flo(a)) {
        flo(b)
    } else {
        flo(a)
    };
    let hi = if zlt(fhi(a), fhi(b)) {
        fhi(b)
    } else {
        fhi(a)
    };
    let _ = iset(&mut r, lo, hi);
    r.kz = a.kz & b.kz;
    r.ko = a.ko & b.ko;
    r.wid = a.wid || b.wid;
    if iexact(&r) {
        return r;
    }
    let mut m: u64 = 0;
    if iexact(a) && iexact(b) {
        let mut ok = true;
        let d = zadd(flo(a), zneg(flo(b)), &mut ok);
        m = pick(ok, d.m, 1);
    } else {
        let g = gcd(istride(a), istride(b));
        if g == 0 {
            m = 1;
        } else {
            let pa = sres(a, g);
            let pb = sres(b, g);
            let d = if pa > pb {
                pa - pb
            } else {
                pb - pa
            };
            m = gcd(g, d);
        }
    }
    if m <= 1 {
        r.st = 1;
        r.ph = 0;
    } else {
        r.st = m;
        r.ph = sres(a, m);
    }
    return r;
}

const fn ieq(a: &IFact, b: &IFact) bool {
    return a.lo == b.lo && a.ln == b.ln && a.hi == b.hi && a.hn == b.hn && a.kz == b.kz && a.ko == b.ko && a.st == b.st && a.ph == b.ph && a.wid == b.wid;
}

/// Recorded integer comparison `t = (a op b)` (with optional resolved operand locals `la`, `lb`) used to narrow branch edges.
pub(package) struct CmpRec {
    pub(package) t: u32,
    pub(package) a: u32,
    pub(package) b: u32,
    pub(package) la: u32,
    pub(package) lb: u32,
    pub(package) op: u8,
}

/// Reusable per-worker CFG, version/generation, escape, and integer-interval analysis state.
/// Reset per body via `begin`; internal table capacities persist across bodies.
pub(package) struct Facts {
    pub(package) pkg: *const loader::Package,
    pub(package) pw: u32,
    pub(package) rpo: Vector<u32>,
    pub(package) rpo_of: Vector<u32>,
    pub(package) npred: Vector<u32>,
    pub(package) fwd: Vector<u32>,
    pub(package) pstart: Vector<u32>,
    pub(package) plist: Vector<u32>,
    pub(package) idom: Vector<u32>,
    pub(package) seen: Vector<u8>,
    pub(package) succs: Vector<u32>,
    pub(package) backs: Vector<u64>,
    pub(package) sstart: Vector<u32>,
    pub(package) stack: Vector<u64>,
    pub(package) lver: Vector<u32>,
    pub(package) vclock: u32,
    pub(package) vfloor: u32,
    pub(package) basegen: Vector<u32>,
    pub(package) heapgen: u32,
    pub(package) bufgen: u32,
    pub(package) pgen: Vector<u32>,
    pub(package) pkills: Vector<PKill>,
    pub(package) copyof: Vector<CopyBind>,
    pub(package) constof: Vector<AffBind>,
    pub(package) reads: Vector<ReadEnt>,
    pub(package) rd_next: usize,
    pub(package) casts: Vector<CastEnt>,
    pub(package) cs_next: usize,
    pub(package) cast_prev: u32,
    pub(package) cast_prev_v: u32,
    pub(package) lenval: Vector<CopyBind>,
    pub(package) views: bool,
    pub(package) affof: Vector<AffBind>,
    pub(package) refof: Vector<RefBind>,
    pub(package) wlog: Vector<u32>,
    pub(package) wold: Vector<u32>,
    pub(package) clk_end: Vector<u32>,
    pub(package) bst: Vector<u32>,
    pub(package) bstamp: u32,
    pub(package) lmark: Vector<u32>,
    pub(package) lstamp: u32,
    pub(package) lblocks: Vector<u32>,
    pub(package) lkilled: bool,
    pub(package) dpre: Vector<u32>,
    pub(package) dpost: Vector<u32>,
    pub(package) dhead: Vector<u32>,
    pub(package) dnext: Vector<u32>,
    pub(package) dstk: Vector<u32>,
    pub(package) dom_ok: bool,
    pub(package) dom_built: bool,
    pub(package) lops: Vector<LOp>,
    pub(package) lsum_s: Vector<u32>,
    pub(package) lsum_n: Vector<u32>,
    pub(package) lsum_f: Vector<u8>,
    pub(package) lfl: u8,
    pub(package) scan_left: i64,
    pub(package) def1: Vector<u32>,
    pub(package) ndef: Vector<u8>,
    pub(package) exposed: Vector<bool>,
    pub(package) explist: Vector<u32>,
    pub(package) expover: bool,
    pub(package) esc_use: Vector<bool>,
    pub(package) ecand: Vector<u32>,
    pub(package) gcand: Vector<u32>,
    pub(package) grem: bool,
    pub(package) gmark: Vector<u32>,
    pub(package) gstamp: u32,
    pub(package) gcount: u32,
    pub(package) clast: u32,
    pub(package) holds: Vector<bool>,
    pub(package) bufexp: Vector<bool>,
    pub(package) off_sig: bool,
    pub(package) escall: bool,
    pub(package) escroot: Vector<bool>,
    pub(package) esclist: Vector<u32>,
    pub(package) statics: Vector<u32>,
    pub(package) iw: Vector<u8>,
    pub(package) isg: Vector<bool>,

    pub(package) cur: Vector<IFact>,
    pub(package) cst: Vector<u32>,
    pub(package) stamp: u32,
    pub(package) live: Vector<u32>,
    pub(package) cmps: Vector<CmpRec>,
    pub(package) ent: Vector<IEnt>,
    pub(package) ent_start: Vector<u32>,
    pub(package) ent_len: Vector<u32>,
    pub(package) ent_set: Vector<bool>,
    pub(package) nar: Vector<IEnt>,
    pub(package) nar_start: Vector<u32>,
    pub(package) nar_len: Vector<u32>,
    pub(package) nar_set: Vector<bool>,
    pub(package) dirty: Vector<bool>,
    pub(package) nwide: Vector<u8>,
    pub(package) ebuf: Vector<IEnt>,
    pub(package) jbuf: Vector<IEnt>,
    pub(package) srel: Vector<bool>,
    pub(package) tk_start: Vector<u32>,
    pub(package) tkill: Vector<u32>,
    pub(package) cmpt: Vector<bool>,
    pub(package) irel: Vector<bool>,
    pub(package) ion: bool,
    pub(package) ilimited: bool,
}

extend Facts {
    pub(package) fn new(off_sig: bool) Facts {
        return Facts {
            pw: 64,
            rpo: Vector::<u32>::with_capacity(TABLE_MIN),
            rpo_of: Vector::<u32>::with_capacity(TABLE_MIN),
            npred: Vector::<u32>::with_capacity(TABLE_MIN),
            fwd: Vector::<u32>::with_capacity(TABLE_MIN),
            pstart: Vector::<u32>::with_capacity(TABLE_MIN),
            plist: Vector::<u32>::with_capacity(TABLE_MIN),
            idom: Vector::<u32>::with_capacity(TABLE_MIN),
            seen: Vector::<u8>::with_capacity(TABLE_MIN),
            succs: Vector::<u32>::with_capacity(TABLE_MIN),
            sstart: Vector::<u32>::with_capacity(TABLE_MIN),
            lver: Vector::<u32>::with_capacity(TABLE_MIN),
            basegen: Vector::<u32>::with_capacity(TABLE_MIN),
            pgen: Vector::<u32>::with_capacity(TABLE_MIN),
            copyof: Vector::<CopyBind>::with_capacity(TABLE_MIN),
            constof: Vector::<AffBind>::with_capacity(TABLE_MIN),
            reads: Vector::<ReadEnt>::with_capacity(READS_MAX),
            casts: Vector::<CastEnt>::with_capacity(READS_MAX),
            cast_prev: ir::IR_NONE,
            lenval: Vector::<CopyBind>::with_capacity(TABLE_MIN),
            affof: Vector::<AffBind>::with_capacity(TABLE_MIN),
            refof: Vector::<RefBind>::with_capacity(TABLE_MIN),
            wlog: Vector::<u32>::with_capacity(TABLE_MIN),
            wold: Vector::<u32>::with_capacity(TABLE_MIN),
            clk_end: Vector::<u32>::with_capacity(TABLE_MIN),
            bst: Vector::<u32>::with_capacity(TABLE_MIN),
            lmark: Vector::<u32>::with_capacity(TABLE_MIN),
            lblocks: Vector::<u32>::with_capacity(TABLE_MIN),
            dpre: Vector::<u32>::with_capacity(TABLE_MIN),
            dpost: Vector::<u32>::with_capacity(TABLE_MIN),
            dhead: Vector::<u32>::with_capacity(TABLE_MIN),
            dnext: Vector::<u32>::with_capacity(TABLE_MIN),
            dstk: Vector::<u32>::with_capacity(TABLE_MIN),
            lops: Vector::<LOp>::with_capacity(TABLE_MIN),
            lsum_s: Vector::<u32>::with_capacity(TABLE_MIN),
            lsum_n: Vector::<u32>::with_capacity(TABLE_MIN),
            lsum_f: Vector::<u8>::with_capacity(TABLE_MIN),
            def1: Vector::<u32>::with_capacity(TABLE_MIN),
            ndef: Vector::<u8>::with_capacity(TABLE_MIN),
            exposed: Vector::<bool>::with_capacity(TABLE_MIN),
            esc_use: Vector::<bool>::with_capacity(TABLE_MIN),
            clast: ir::IR_NONE,
            gmark: Vector::<u32>::with_capacity(TABLE_MIN),
            holds: Vector::<bool>::with_capacity(TABLE_MIN),
            bufexp: Vector::<bool>::with_capacity(TABLE_MIN),
            off_sig: off_sig,
            escroot: Vector::<bool>::with_capacity(TABLE_MIN),
        };
    }

    pub(package) const fn succ_count(self: &Self, b: &ir::CoreBody, blk: usize) u32 {
        let t = &b.block_ref(blk as u32).term;
        let mut n: u32 = 0;
        if t.kind == ir::TM_SWITCH {
            if ir::const_switch_edge(b, blk as u32) != ir::IR_NONE {
                return 1;
            }
            n = t.sw_len;
        }
        if t.kind == ir::TM_GOTO || t.kind == ir::TM_CALL || t.kind == ir::TM_DROP || t.kind == ir::TM_ASSERT || t.kind == ir::TM_SWITCH {
            n += 1;
        }
        return n;
    }

    const fn succ_at(self: &Self, b: &ir::CoreBody, blk: usize, i: u32) u32 {
        let t = &b.block_ref(blk as u32).term;
        let mut k = i;
        if t.kind == ir::TM_SWITCH {
            let ce = ir::const_switch_edge(b, blk as u32);
            if ce != ir::IR_NONE {
                k = ce;
            }
        }
        if t.kind == ir::TM_SWITCH && k < t.sw_len {
            return (b.switch_pair((t.sw_start + k) as usize) & 0xFFFFFFFFu64) as u32;
        }
        return t.t0;
    }

    pub(package) const fn p<'a>(self: &Self) &'a loader::Package {
        return unsafe &*self.pkg;
    }

    /// Reset all per-body tables for `b` and build RPO, CFG predecessors, escape sets, and def summaries.
    pub(package) fn begin(self: &mut Self, b: &ir::CoreBody, pkg: &loader::Package) {
        self.reads.clear();
        self.rd_next = 0;
        self.casts.clear();
        self.cs_next = 0;
        self.pkg = pkg;
        self.pw = lay::target_for(pkg.arch).ptr as u32 * 8;
        let nl = b.locals_len();
        let nb = b.blocks_len();
        self.build_cfg(b);
        if self.vclock > 0xC0000000u32 {
            self.lver.clear();
            self.basegen.clear();
            self.copyof.clear();
            self.constof.clear();
            self.lenval.clear();
            self.affof.clear();
            self.refof.clear();
            self.vclock = 0;
        }
        if self.lver.len() < nl {
            self.lver.resize_default(nl);
            self.basegen.resize_default(nl);
            self.pgen.resize_default(nl);
        }
        while self.copyof.len() < nl {
            self.copyof.push(CopyBind { src: 0, src_v: 0, my_v: 0, ok: false });
            self.constof.push(AffBind { src: 0, src_v: 0, c: 0, my_v: 0, ok: false });
            self.lenval.push(CopyBind { src: 0, src_v: 0, my_v: 0, ok: false });
            self.affof.push(AffBind { src: 0, src_v: 0, c: 0, my_v: 0, ok: false });
            self.refof.push(RefBind { pl: 0, my_v: 0, ok: false });
        }
        self.vclock += 1;
        self.vfloor = self.vclock;
        self.heapgen = 0;
        self.bufgen = 0;
        self.pkills.clear();
        self.wlog.clear();
        self.wold.clear();
        self.views = false;
        if self.clk_end.len() < nb {
            self.clk_end.resize_default(nb);
        }
        while self.bst.len() < nl {
            self.bst.push(0);
        }
        while self.lmark.len() < nb {
            self.lmark.push(0);
        }
        self.lops.clear();
        self.lsum_s.clear();
        self.lsum_s.resize_default(nb);
        self.lsum_n.clear();
        self.lsum_n.resize_default(nb);
        self.lsum_f.clear();
        self.lsum_f.resize_default(nb);
        self.scan_left = 8 * b.stmts_len() as i64 + 4096;
        self.escall = false;
        self.escroot.clear();
        self.escroot.resize_default(nl);
        self.esclist.clear();
        self.statics.clear();
        self.scan_defs(b);
        self.ion = false;
        self.ilimited = false;
    }

    fn build_cfg(self: &mut Self, b: &ir::CoreBody) {
        let nb = b.blocks_len();
        self.rpo.clear();
        self.seen.clear();
        self.seen.resize_default(nb);
        self.npred.clear();
        self.npred.resize_default(nb);
        self.succs.clear();
        self.sstart.clear();
        self.sstart.resize_default(nb);
        self.stack.clear();
        self.stack.push(b.entry as u64 << 1);
        self.seen.set(b.entry as usize, 1);
        while self.stack.len() != 0 {
            let top = self.stack[self.stack.len() - 1];
            let _ = self.stack.pop();
            let blk = (top >> 1) as usize;
            if (top & 1) != 0 {
                self.rpo.push(blk as u32);
                continue;
            }
            self.stack.push(top | 1);
            self.sstart.set(blk, self.succs.len() as u32);
            for i in 0..self.succ_count(b, blk) {
                let s = self.succ_at(b, blk, i);
                self.succs.push(s);
                self.npred.set(s as usize, self.npred[s as usize] + 1);
                if self.seen[s as usize] == 0 {
                    self.seen.set(s as usize, 1);
                    self.stack.push(s as u64 << 1);
                }
            }
        }
        self.rpo.reverse();
        if self.rpo_of.len() < nb {
            self.rpo_of.resize_default(nb);
        }
        for i in 0..self.rpo.len() {
            self.rpo_of.set(self.rpo[i] as usize, i as u32);
        }
        self.fwd.clear();
        self.fwd.resize_default(nb);
        self.pstart.clear();
        let mut acc: u32 = 0;
        for i in 0..nb {
            acc += self.npred[i];
            self.pstart.push(acc);
        }
        self.pstart.push(acc);
        self.plist.clear();
        self.plist.resize_default(acc as usize);
        self.backs.clear();
        if self.rpo.len() == 0 {
            return;
        }
        if self.idom.len() < nb {
            self.idom.resize_default(nb);
        }
        let e = self.rpo[0];
        self.idom.set(e as usize, e);
        for bi in 0..self.rpo.len() {
            let p = self.rpo[bi];
            let s0 = self.sstart[p as usize] as usize;
            for k in s0..s0 + self.succ_count(b, p as usize) as usize {
                let s = self.succs[k] as usize;
                let c = self.pstart[s] - 1;
                self.plist.set(c as usize, p);
                self.pstart.set(s, c);
                if self.rpo_of[s] > bi as u32 {
                    if self.fwd[s] == 0 {
                        self.idom.set(s, p);
                    } else {
                        self.idom.set(s, self.intersect(p, self.idom[s]));
                    }
                    self.fwd.set(s, self.fwd[s] + 1);
                } else {
                    self.backs.push(p as u64 << 32 | s as u64);
                }
            }
        }
        let mut reducible = true;
        for k in 0..self.backs.len() {
            let e9 = self.backs[k];
            let h = (e9 & 0xFFFFFFFFu64) as u32;
            let hr = self.rpo_of[h as usize];
            let mut p = (e9 >> 32) as u32;
            while self.rpo_of[p as usize] > hr {
                p = self.idom[p as usize];
            }
            if p != h {
                reducible = false;
            }
        }
        let mut changed = !reducible;
        let mut rounds = 0;
        while changed && rounds < 64 {
            changed = false;
            rounds += 1;
            for bi in 1..self.rpo.len() {
                let blk = self.rpo[bi] as usize;
                let mut nd = ir::IR_NONE;
                for k in self.pstart[blk]..self.pstart[blk + 1] {
                    let p = self.plist[k as usize];
                    if self.idom[p as usize] == ir::IR_NONE {
                        continue;
                    }
                    nd = if nd == ir::IR_NONE {
                        p
                    } else {
                        self.intersect(p, nd)
                    };
                }
                if nd != self.idom[blk] {
                    self.idom.set(blk, nd);
                    changed = true;
                }
            }
        }
        if changed {
            for i in 0..nb {
                if i != e as usize {
                    self.idom.set(i, ir::IR_NONE);
                }
            }
        }
        self.dom_ok = !changed;
        self.dom_built = false;
    }

    /// Compute dominator tree preorder/postorder numbers (`dpre`/`dpost`) for `dominates`, once per body.
    pub(package) fn build_doms(self: &mut Self, b: &ir::CoreBody) {
        if self.dom_built || !self.dom_ok {
            return;
        }
        self.dom_built = true;
        let nb = b.blocks_len();
        let e = self.rpo[0];
        self.dhead.clear();
        self.dnext.clear();
        for _i in 0..nb {
            self.dhead.push(ir::IR_NONE);
            self.dnext.push(ir::IR_NONE);
        }
        self.dpre.clear();
        self.dpre.resize_default(nb);
        self.dpost.clear();
        self.dpost.resize_default(nb);
        let mut bi = self.rpo.len();
        while bi > 1 {
            bi -= 1;
            let x = self.rpo[bi];
            let p = self.idom[x as usize];
            self.dnext.set(x as usize, self.dhead[p as usize]);
            self.dhead.set(p as usize, x);
        }
        let mut t: u32 = 0;
        self.dstk.clear();
        self.dstk.push(e);
        self.dpre.set(e as usize, t);
        t += 1;
        for _s in 0..2 * self.rpo.len() {
            if self.dstk.len() == 0 {
                break;
            }
            let x = self.dstk[self.dstk.len() - 1];
            let c = self.dhead[x as usize];
            if c == ir::IR_NONE {
                self.dpost.set(x as usize, t);
                t += 1;
                let _ = self.dstk.pop();
            } else {
                self.dhead.set(x as usize, self.dnext[c as usize]);
                self.dpre.set(c as usize, t);
                t += 1;
                self.dstk.push(c);
            }
        }
        assert(self.dstk.len() == 0, "the dominator tree numbering visits every block");
    }

    /// Return true if reachable block `a` dominates `x` (returns `a == x` when `dom_ok` is false).
    pub(package) const fn dominates(self: &Self, a: u32, x: u32) bool {
        if !self.dom_ok {
            return a == x;
        }
        return self.dpre[a as usize] <= self.dpre[x as usize] && self.dpost[x as usize] <= self.dpost[a as usize];
    }

    const fn intersect(self: &Self, a0: u32, b0: u32) u32 {
        let mut a = a0;
        let mut c = b0;
        while a != c {
            while self.rpo_of[a as usize] > self.rpo_of[c as usize] {
                a = self.idom[a as usize];
            }
            while self.rpo_of[c as usize] > self.rpo_of[a as usize] {
                c = self.idom[c as usize];
            }
        }
        return a;
    }

    pub(package) const fn is_header(self: &Self, blk: u32) bool {
        return self.npred[blk as usize] != self.fwd[blk as usize];
    }

    // Scan all reachable statements and call terminators in RPO to compute single-definition locals (`def1`),
    // address-exposed locals (`exposed`/`bufexp`), escape/holds flow (`esc_use`/`holds`), and interval-slicing seeds.
    // Termination: the copy/pointer-derivation propagation loop caps at 8 rounds and conservatively marks all
    // locals as escaped/holding if it has not converged.
    fn scan_defs(self: &mut Self, b: &ir::CoreBody) {
        // Phase 1: reset per-body tables and seed mutable `LS_STATIC_REF` locals as immediately address-exposed.
        let nl = b.locals_len();
        self.def1.clear();
        self.ndef.clear();
        self.ndef.resize_default(nl);
        self.exposed.clear();
        self.exposed.resize_default(nl);
        self.esc_use.clear();
        self.esc_use.resize_default(nl);
        self.holds.clear();
        self.holds.resize_default(nl);
        self.bufexp.clear();
        self.bufexp.resize_default(nl);
        let da = self.p().module_ast_const(b.module);
        self.explist.clear();
        self.expover = false;
        for i in 0..nl {
            self.def1.push(ir::IR_NONE);
            let ld = b.local(i as u32);
            if ld.storage == ir::LS_STATIC_REF && self.item_mutable(ld.item) {
                self.statics.push(i as u32);
                self.expose(da, b, i as u32);
            }
        }
        self.stack.clear();
        self.ecand.clear();
        self.gcand.clear();
        self.clast = ir::IR_NONE;
        self.grem = false;
        self.gstamp += 1;
        self.gcount = 0;
        while self.gmark.len() < b.locals_len() {
            self.gmark.push(0);
        }
        // Phase 2: walk RPO statements and calls to count defs, collect escape/check candidates, and build derivation edges.
        for bi in 0..self.rpo.len() {
            let bb = b.block_ref(self.rpo[bi]);
            for si in 0..bb.stmt_len {
                let sid = bb.stmt_start + si;
                let s = b.stmt_ref(sid);
                if s.kind != ir::ST_ASSIGN {
                    continue;
                }
                let p = b.place(s.place);
                let d = pick(p.proj_len == 0, p.base, ir::IR_NONE);
                if d != ir::IR_NONE {
                    let n = self.ndef[d as usize];
                    if n == 0 {
                        self.ndef.set(d as usize, 1);
                        self.def1.set(d as usize, sid);
                    } else if n == 1 {
                        self.ndef.set(d as usize, 2);
                        self.def1.set(d as usize, ir::IR_NONE);
                    }
                }
                let rv = b.rvalue_ref(s.rvalue);
                if rv.kind == ir::RV_ADDR || rv.kind == ir::RV_REF && rv.b == 1 || rv.kind == ir::RV_CLOSURE || rv.kind == ir::RV_CAST && da.type_at(
                    rv.target,
                ).kind == TypeKind::TYPE_POINTER {
                    self.ecand.push(sid);
                } else if rv.kind == ir::RV_INTRINSIC && ir::is_check(rv.c) {
                    self.gcand.push(sid);
                    self.clast = bi as u32;
                } else if rv.kind == ir::RV_BINARY {
                    let op = norm_op(rv.c);
                    if op >= tt::TokenType::EqualEqual as u8 && op <= tt::TokenType::GreaterThanEqual as u8 && (self.const_ge2(
                        b,
                        rv.a,
                    ) || self.const_ge2(b, rv.b)) {
                        self.gcand.push(sid);
                    } else if op == tt::TokenType::Percent as u8 && self.const_ge2(b, rv.b) {
                        self.grem = true;
                    }
                }
                if rv.kind == ir::RV_USE {
                    let op = b.operand(rv.a);
                    if op.kind != ir::OP_CONST && rv.b != 0 && !b.place_has_deref(op.data) {
                        self.bufexp.set(b.place(op.data).base as usize, true);
                    }
                    let src = if op.kind == ir::OP_CONST {
                        ir::IR_NONE
                    } else {
                        self.whole_local(b, op.data)
                    };
                    if src != ir::IR_NONE && d != ir::IR_NONE && b.local(d).storage != ir::LS_RET {
                        self.stack.push(d as u64 << 32 | src as u64);
                    } else {
                        self.esc_op(b, rv.a);
                    }
                } else if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR {
                    let rp = b.place(rv.a);
                    let deref = b.place_has_deref(rv.a);
                    if (rv.kind == ir::RV_ADDR || rv.b == 1) && !deref {
                        self.expose(da, b, rp.base);
                    }
                    if rp.proj_len == 0 {
                        self.esc_use.set(rp.base as usize, true);
                    }
                    if !deref && d != ir::IR_NONE {
                        self.holds.set(d as usize, true);
                    }
                } else if rv.kind == ir::RV_CAST && self.ptr_derive(b, da, d, rv.a, rv) {
                    self.stack.push(d as u64 << 32 | self.op_local(b, rv.a) as u64);
                } else if rv.kind == ir::RV_UNARY || rv.kind == ir::RV_CAST || rv.kind == ir::RV_DYN {
                    self.esc_op(b, rv.a);
                } else if rv.kind == ir::RV_BINARY && norm_op(rv.c) >= tt::TokenType::EqualEqual as u8 && norm_op(rv.c) <= tt::TokenType::GreaterThanEqual as u8 {} else if rv.kind == ir::RV_BINARY && (norm_op(
                    rv.c,
                ) == tt::TokenType::Plus as u8 || norm_op(rv.c) == tt::TokenType::Minus as u8) && self.ptr_derive(
                    b,
                    da,
                    d,
                    rv.a,
                    rv,
                ) {
                    self.stack.push(d as u64 << 32 | self.op_local(b, rv.a) as u64);
                    self.esc_op(b, rv.b);
                } else if rv.kind == ir::RV_BINARY || rv.kind == ir::RV_REPEAT {
                    self.esc_op(b, rv.a);
                    self.esc_op(b, rv.b);
                } else if rv.kind == ir::RV_CLOSURE {
                    for i in 0..rv.b {
                        let opid = b.oper_arg((rv.a + i) as usize);
                        self.esc_op(b, opid);
                        let op = b.operand(opid);
                        if op.kind != ir::OP_CONST && !b.place_has_deref(op.data) {
                            self.expose(da, b, b.place(op.data).base);
                            if d != ir::IR_NONE {
                                self.holds.set(d as usize, true);
                            }
                        }
                    }
                } else if ir::has_op_range(rv) {
                    for i in 0..rv.b {
                        self.esc_op(b, b.oper_arg((rv.a + i) as usize));
                    }
                } else if rv.kind == ir::RV_SLICE {
                    self.esc_use.set(rp_base(b, rv.a) as usize, true);
                    if !b.place_has_deref(rv.a) {
                        self.bufexp.set(rp_base(b, rv.a) as usize, true);
                    }
                }
            }
            let t = bb.term;
            if t.kind == ir::TM_CALL {
                let sd = self.scalar_dests(b, &t);
                for i in 0..t.args_len {
                    let opid = b.oper_arg((t.args_start + i) as usize);
                    let mr = self.mut_ref_op(b, opid) || self.raw_ptr_op(b, opid);
                    if !sd && !(mr && self.callee_keeps(&t, i) && self.callee_returns_none(&t, i)) || sd && mr && !self.callee_keeps(
                        &t,
                        i,
                    ) {
                        self.esc_op(b, opid);
                    }
                }
                for i in 0..t.dests_len {
                    let p = b.place(b.dest_arg((t.dests_start + i) as usize));
                    if p.proj_len == 0 {
                        self.ndef.set(p.base as usize, 2);
                        self.def1.set(p.base as usize, ir::IR_NONE);
                    }
                }
            }
        }
        // Phase 3: propagate `esc_use` backward and `holds` forward across derivation edges (bounded to 8 rounds).
        let mut changed = true;
        let mut rounds = 0;
        while changed && rounds < 8 {
            changed = false;
            rounds += 1;
            for i in 0..self.stack.len() {
                let e = self.stack[i];
                let d = (e >> 32) as usize;
                let src = (e & 0xFFFFFFFFu64) as usize;
                if self.esc_use[d] && !self.esc_use[src] {
                    self.esc_use.set(src, true);
                    changed = true;
                }
                if self.holds[src] && !self.holds[d] {
                    self.holds.set(d, true);
                    changed = true;
                }
            }
        }
        if changed {
            for i in 0..nl {
                self.esc_use.set(i, true);
                self.holds.set(i, true);
            }
        }
        // Phase 4: mark escape roots from raw addresses, escaping `&mut` refs, closures, ref-to-ptr casts, and pointer locals.
        for ci in 0..self.ecand.len() {
            {
                let s = b.stmt(self.ecand[ci]);
                let rv = b.rvalue(s.rvalue);
                let d = self.whole_local(b, s.place);
                if rv.kind == ir::RV_ADDR || rv.kind == ir::RV_REF && rv.b == 1 && (d == ir::IR_NONE || self.esc_use[d as usize]) {
                    self.escape_place(b, rv.a);
                } else if rv.kind == ir::RV_CLOSURE {
                    for i in 0..rv.b {
                        let op = b.operand(b.oper_arg((rv.a + i) as usize));
                        if op.kind != ir::OP_CONST {
                            self.escape_place(b, op.data);
                        }
                    }
                } else if rv.kind == ir::RV_CAST && self.is_ref_to_ptr_cast(b, &rv) {
                    self.escape_target(b, self.whole_local(b, b.operand(rv.a).data));
                }
            }
        }
        for i in 0..nl {
            if !self.esc_use[i] || b.local(i as u32).storage == ir::LS_STATIC_REF {
                continue;
            }
            let y = *da.type_at(b.local(i as u32).ty);
            if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE && y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 {
                self.escape_target(b, i as u32);
            }
        }
    }

    fn escape_target(self: &mut Self, b: &ir::CoreBody, cl: u32) {
        let r = if cl == ir::IR_NONE {
            ir::IR_NONE
        } else {
            self.def_src(b, cl)
        };
        if r == ir::IR_NONE {
            self.escall = true;
        } else if self.def1[r as usize] != ir::IR_NONE && (b.rvalue(b.stmt(self.def1[r as usize]).rvalue).kind == ir::RV_REF || b.rvalue(
            b.stmt(self.def1[r as usize]).rvalue,
        ).kind == ir::RV_ADDR) {
            self.escape_place(b, b.rvalue(b.stmt(self.def1[r as usize]).rvalue).a);
        } else if self.holds[r as usize] {
            self.escall = true;
        } else {
            self.mark_escaped(r);
        }
    }

    fn escape_place(self: &mut Self, b: &ir::CoreBody, pl0: u32) {
        if self.sbuf(b, pl0) {
            return;
        }
        let mut pl = pl0;
        for _g in 0..3 {
            let p = b.place(pl);
            let mut deref = false;
            for i in 0..p.proj_len {
                if b.proj(p.proj_start + i).kind == ir::PJ_DEREF {
                    if i != 0 {
                        self.escall = true;
                        return;
                    }
                    deref = true;
                }
            }
            if !deref {
                self.mark_escaped(p.base);
                return;
            }
            let r = self.def_src(b, p.base);
            if r == ir::IR_NONE {
                self.escall = true;
                return;
            }
            let d = self.def1[r as usize];
            if d != ir::IR_NONE && b.rvalue(b.stmt(d).rvalue).kind == ir::RV_REF {
                pl = b.rvalue(b.stmt(d).rvalue).a;
                continue;
            }
            if self.holds[r as usize] {
                self.escall = true;
                return;
            }
            self.mark_escaped(r);
            return;
        }
        self.escall = true;
    }

    const fn item_mutable(self: &Self, d: DefId) bool {
        let pk = self.p();
        if d.node == NODE_NONE || Ast::in_body(d.node) || d.module as usize >= pk.modules.len() || !pk.modules.at(
            d.module as usize,
        ).has_ast {
            return true;
        }
        let n = pk.module_ast_const(d.module).at_const(d.node);
        if n.kind == NodeKind::NODE_FUNCTION {
            return false;
        }
        return n.kind != NodeKind::NODE_CONST || n.as_const_def().is_static_mut || n.as_const_def().is_extern;
    }

    fn expose(self: &mut Self, da: &Ast, b: &ir::CoreBody, l: u32) {
        if self.exposed[l as usize] {
            return;
        }
        let k = da.type_at(b.local(l).ty).kind;
        if k != TypeKind::TYPE_BUILTIN && k != TypeKind::TYPE_POINTER && k != TypeKind::TYPE_REFERENCE {
            return;
        }
        self.exposed.set(l as usize, true);
        if self.explist.len() >= EXPOSED_MAX {
            self.expover = true;
            return;
        }
        self.explist.push(l);
    }

    const fn int_kind(self: &Self, da: &Ast, ty: TypeId, w: &mut u32, sg: &mut bool) bool {
        if ty == TYPE_NONE {
            return false;
        }
        let y = da.type_at(ty);
        if y.kind != TypeKind::TYPE_BUILTIN {
            return false;
        }
        let bt = y.builtin();
        *sg = bt == BuiltinType::BT_I8 || bt == BuiltinType::BT_I16 || bt == BuiltinType::BT_I32 || bt == BuiltinType::BT_I64 || bt == BuiltinType::BT_ISIZE;
        *w = (switch bt {
            BT_I8 | BT_U8 => 8,
            BT_I16 | BT_U16 => 16,
            BT_I32 | BT_U32 => 32,
            BT_I64 | BT_U64 => 64,
            BT_ISIZE | BT_USIZE => self.pw,
            _ => 0,
        });
        return *w != 0;
    }

    pub(package) const fn places_eq(self: &Self, b: &ir::CoreBody, p1: u32, p2: u32) bool {
        return p1 == p2 || self.places_eq_mode(b, p1, p2, false);
    }

    pub(package) const fn places_eq_index(self: &Self, b: &ir::CoreBody, p1: u32, p2: u32) bool {
        return self.places_eq_mode(b, p1, p2, true);
    }

    const fn places_eq_mode(self: &Self, b: &ir::CoreBody, p1: u32, p2: u32, by_index: bool) bool {
        if (p1 & SYNTH_PL) != 0 || (p2 & SYNTH_PL) != 0 {
            return false;
        }
        let a = b.place(p1);
        let c = b.place(p2);
        if a.base != c.base || a.proj_len != c.proj_len {
            return false;
        }
        for i in 0..a.proj_len {
            let x = b.proj(a.proj_start + i);
            let y = b.proj(c.proj_start + i);
            if x.kind != y.kind || x.sub != y.sub {
                return false;
            }
            if x.data != y.data {
                if !by_index || x.kind != ir::PJ_INDEX_OP {
                    return false;
                }
                let il = self.index_local(b, x.data);
                if il == ir::IR_NONE || il != self.index_local(b, y.data) {
                    return false;
                }
            }
        }
        return true;
    }

    const fn index_local(self: &Self, b: &ir::CoreBody, opid: u32) u32 {
        let o = b.operand(opid);
        if o.kind != ir::OP_COPY && o.kind != ir::OP_MOVE {
            return ir::IR_NONE;
        }
        return self.whole_local(b, o.data);
    }

    pub(package) const fn index_ver(self: &Self, b: &ir::CoreBody, pl: u32) u32 {
        if (pl & SYNTH_PL) != 0 {
            return ir::IR_NONE;
        }
        let p = b.place(pl);
        let mut x = ir::IR_NONE;
        for i in 0..p.proj_len {
            let pj = b.proj(p.proj_start + i);
            if pj.kind == ir::PJ_INDEX_OP {
                if x != ir::IR_NONE {
                    return ir::IR_NONE;
                }
                x = self.index_local(b, pj.data);
                if x == ir::IR_NONE {
                    return ir::IR_NONE;
                }
            }
        }
        if x == ir::IR_NONE || self.opaque(x) {
            return ir::IR_NONE;
        }
        return self.ver(x);
    }

    pub(package) const fn whole_local(self: &Self, b: &ir::CoreBody, pl: u32) u32 {
        let p = b.place(pl);
        if p.proj_len != 0 {
            return ir::IR_NONE;
        }
        return p.base;
    }

    pub(package) const fn opaque(self: &Self, l: u32) bool {
        return self.expover && self.exposed[l as usize];
    }

    pub(package) const fn vkey_w(self: &Self, b: &ir::CoreBody, opid: u32, cw: &Vector<u32>, cstamp: u32, clean: bool) VKey {
        let op = b.operand(opid);
        if op.kind == ir::OP_CONST {
            let cn = b.constant(op.data);
            if cn.kind == ir::CK_INT {
                return VKey { is_const: true, c: cn.val, is_local: false, l: 0, v: 0, off: 0 };
            }
            return vkey_none();
        }
        if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE {
            return vkey_none();
        }
        let l = self.whole_local(b, op.data);
        if l == ir::IR_NONE || clean && cw[l as usize] == cstamp || self.opaque(l) {
            return vkey_none();
        }
        return self.resolve(l, cw, cstamp, clean);
    }

    pub(package) const fn local_key(self: &Self, l0: u32) VKey {
        if self.opaque(l0) {
            return vkey_none();
        }
        return self.resolve(l0, &self.bst, 0, false);
    }

    const fn resolve(self: &Self, l0: u32, cw: &Vector<u32>, cstamp: u32, clean: bool) VKey {
        let mut l = l0;
        let mut off: i64 = 0;
        let mut v = self.ver(l);
        let mut guard = 0;
        while guard < 6 {
            let kb = *self.constof.at(l as usize);
            if kb.ok && kb.my_v == v {
                return VKey { is_const: true, c: kb.c + off, is_local: false, l: 0, v: 0, off: 0 };
            }
            let cb = *self.copyof.at(l as usize);
            if cb.ok && cb.my_v == v && self.ver(cb.src) == cb.src_v && (!clean || cw[cb.src as usize] != cstamp) {
                l = cb.src;
                v = cb.src_v;
                guard += 1;
                continue;
            }
            let ab = *self.affof.at(l as usize);
            if ab.ok && ab.my_v == v && (ab.src == l || self.ver(ab.src) == ab.src_v) && (!clean || cw[ab.src as usize] != cstamp) {
                off = off + ab.c;
                l = ab.src;
                v = ab.src_v;
                guard += 1;
                continue;
            }
            break;
        }
        return VKey { is_const: false, c: 0, is_local: true, l: l, v: v, off: off };
    }

    const fn int_place(self: &Self, b: &ir::CoreBody, pl: u32) bool {
        let t = b.place(pl).ty;
        if t == TYPE_NONE {
            return false;
        }
        let y = *self.p().module_ast_const(b.module).type_at(t);
        return y.kind == TypeKind::TYPE_BUILTIN && bt_int_width(y.builtin(), false) != 0;
    }

    fn read_copy(self: &mut Self, b: &ir::CoreBody, pl: u32, dest: u32, dpl: u32) {
        let base = b.place(pl).base;
        let e = ReadEnt {
            pl: pl,
            l: dest,
            v: 0,
            hg: self.heapgen,
            bg: self.bgen(base),
            pg: self.pgen[base as usize],
            fg: self.bufgen,
        };
        let mut src = ir::IR_NONE;
        for i in 0..self.reads.len() {
            let r = self.reads[i];
            if r.hg == e.hg && r.bg == e.bg && r.pg == e.pg && r.fg == e.fg && r.l != dest && self.ver(r.l) == r.v && self.places_eq(
                b,
                r.pl,
                pl,
            ) {
                src = r.l;
                break;
            }
        }
        self.write_place(b, dpl);
        if src != ir::IR_NONE {
            self.copyof.set(dest as usize, CopyBind { src: src, src_v: self.ver(src), my_v: self.ver(dest), ok: true });
            return;
        }
        let mut r = e;
        r.v = self.ver(dest);
        if self.reads.len() < READS_MAX {
            self.reads.push(r);
        } else {
            self.reads.set(self.rd_next, r);
            self.rd_next = (self.rd_next + 1) % READS_MAX;
        }
    }

    fn cast_copy(self: &mut Self, b: &ir::CoreBody, rv: &ir::Rvalue, dest: u32, dpl: u32) {
        let k = self.vkey(b, rv.a);
        let mut src = ir::IR_NONE;
        self.cast_prev = ir::IR_NONE;
        if k.is_local {
            for i in 0..self.casts.len() {
                let c = self.casts[i];
                if c.ty == rv.target && c.k.l == k.l && c.k.v == k.v && c.k.off == k.off && c.d != dest {
                    if self.ver(c.d) == c.dv {
                        src = c.d;
                    } else {
                        self.cast_prev = c.d;
                        self.cast_prev_v = c.dv;
                    }
                    break;
                }
            }
        }
        self.write_place(b, dpl);
        if src != ir::IR_NONE {
            self.copyof.set(dest as usize, CopyBind { src: src, src_v: self.ver(src), my_v: self.ver(dest), ok: true });
        } else if k.is_local && self.cast_prev == ir::IR_NONE {
            let c = CastEnt { k: k, ty: rv.target, d: dest, dv: self.ver(dest) };
            if self.casts.len() < READS_MAX {
                self.casts.push(c);
            } else {
                self.casts.set(self.cs_next, c);
                self.cs_next = (self.cs_next + 1) % READS_MAX;
            }
        }
    }

    pub(package) const fn copy_root(self: &Self, l0: u32) u32 {
        let mut l = l0;
        let mut guard = 0;
        while guard < 4 {
            let cb = *self.copyof.at(l as usize);
            if cb.ok && cb.my_v == self.ver(l) && self.ver(cb.src) == cb.src_v {
                l = cb.src;
                guard += 1;
                continue;
            }
            break;
        }
        return l;
    }

    pub(package) fn bump_local(self: &mut Self, l: u32) {
        self.wold.push(self.lver[l as usize]);
        self.vclock += 1;
        self.lver.set(l as usize, self.vclock);
        self.wlog.push(l);
    }

    pub(package) const fn ver(self: &Self, l: u32) u32 {
        let v = self.lver[l as usize];
        if v < self.vfloor {
            return self.vfloor;
        }
        return v;
    }

    pub(package) const fn bgen(self: &Self, l: u32) u32 {
        let g = self.basegen[l as usize];
        if g < self.vfloor {
            return self.vfloor;
        }
        return g;
    }

    const fn bump_base(self: &mut Self, l: u32) {
        self.vclock += 1;
        self.basegen.set(l as usize, self.vclock);
    }

    const fn rekey(self: &mut Self, l: u32) {
        self.vclock += 1;
        self.lver.set(l as usize, self.vclock);
    }

    pub(package) fn heap(self: &mut Self) {
        self.heapgen += 1;
        self.buf();
    }

    pub(package) fn buf(self: &mut Self) {
        self.bufgen += 1;
        for i in 0..self.explist.len() {
            self.bump_local(self.explist[i]);
        }
    }

    pub(package) const fn is_prelude_field(self: &Self, b: &ir::CoreBody, view_ty: TypeId, sub: NodeId, name: str) bool {
        return cap::prelude_field(self.p(), b, view_ty, sub, name);
    }

    pub(package) fn buf_place(self: &Self, b: &ir::CoreBody, pl: u32) bool {
        let p = b.place(pl);
        if p.proj_len < 2 {
            return false;
        }
        for i in 0..p.proj_len - 1 {
            let x = b.proj(p.proj_start + i);
            if x.kind != ir::PJ_FIELD || x.data == ir::PJ_UNION_FIELD {
                continue;
            }
            let nk = b.proj(p.proj_start + i + 1).kind;
            if nk != ir::PJ_INDEX_OP && nk != ir::PJ_INDEX_CONST && nk != ir::PJ_DEREF {
                continue;
            }
            let parent = if i == 0 {
                b.local(p.base).ty
            } else {
                b.proj(p.proj_start + i - 1).ty
            };
            if self.is_prelude_field(b, parent, x.sub, "ptr") {
                return true;
            }
        }
        return false;
    }

    pub(package) fn resident(self: &Self, b: &ir::CoreBody, pl: u32) bool {
        if (pl & SYNTH_PL) != 0 {
            return false;
        }
        let p = b.place(pl);
        if self.bufexp[p.base as usize] {
            return true;
        }
        for i in 1..p.proj_len {
            if b.proj(p.proj_start + i).kind == ir::PJ_DEREF {
                return true;
            }
        }
        return self.buf_place(b, pl);
    }

    pub(package) fn write_place(self: &mut Self, b: &ir::CoreBody, pl: u32) {
        let p = b.place(pl);
        if p.proj_len == 0 {
            self.kill_root(p.base);
            return;
        }
        if b.place_has_deref(pl) {
            self.deref_write(b, pl);
            return;
        }
        if self.buf_place(b, pl) {
            self.buf();
            return;
        }
        self.kill_path(b, p.base, pl);
    }

    fn deref_write(self: &mut Self, b: &ir::CoreBody, pl: u32) {
        let mut base: u32 = 0;
        let mut path: u32 = 0;
        if self.in_buffer(b, pl) {
            self.buf();
            return;
        }
        if self.ref_path(b, pl, &mut base, &mut path) {
            self.kill_path(b, base, path);
            return;
        }
        let p = b.place(pl);
        if b.proj(p.proj_start).kind == ir::PJ_DEREF {
            if self.holds[p.base as usize] {
                self.kill_all();
                return;
            }
        }
        self.heap();
    }

    fn leading_deref_base(self: &Self, b: &ir::CoreBody, pl: u32, allow_ptr: bool) u32 {
        let p = b.place(pl);
        if p.proj_len == 0 || b.proj(p.proj_start).kind != ir::PJ_DEREF {
            return ir::IR_NONE;
        }
        for i in 1..p.proj_len {
            if b.proj(p.proj_start + i).kind == ir::PJ_DEREF {
                return ir::IR_NONE;
            }
        }
        let da = self.p().module_ast_const(b.module);
        let bk = da.type_at(b.local(p.base).ty).kind;
        if bk != TypeKind::TYPE_REFERENCE && (!allow_ptr || bk != TypeKind::TYPE_POINTER) {
            return ir::IR_NONE;
        }
        return p.base;
    }

    fn ref_path(self: &Self, b: &ir::CoreBody, pl: u32, base: &mut u32, path: &mut u32) bool {
        let pbase = self.leading_deref_base(b, pl, true);
        if pbase == ir::IR_NONE {
            return false;
        }
        let r = self.copy_root(pbase);
        let rb = *self.refof.at(r as usize);
        if rb.ok && rb.my_v == self.ver(r) && (rb.pl & SYNTH_PL) == 0 {
            if b.place_has_deref(rb.pl) && !self.arg_deref(b, rb.pl, self.copy_root(b.place(rb.pl).base)) {
                return false;
            }
            *base = b.place(rb.pl).base;
            *path = rb.pl;
            return true;
        }
        if self.arg_deref(b, pl, r) {
            *base = r;
            *path = pl;
            return true;
        }
        return false;
    }

    fn arg_deref(self: &Self, b: &ir::CoreBody, pl: u32, root: u32) bool {
        let p = b.place(pl);
        if p.proj_len == 0 || b.proj(p.proj_start).kind != ir::PJ_DEREF {
            return false;
        }
        for i in 1..p.proj_len {
            if b.proj(p.proj_start + i).kind == ir::PJ_DEREF {
                return false;
            }
        }
        let ld = b.local(root);
        let da = self.p().module_ast_const(b.module);
        if ld.storage != ir::LS_ARG || da.type_at(ld.ty).kind != TypeKind::TYPE_REFERENCE || self.ndef[root as usize] != 0 {
            return false;
        }
        let rb = *self.refof.at(root as usize);
        return !(rb.ok && rb.my_v == self.ver(root));
    }

    pub(package) fn kill_path(self: &mut Self, b: &ir::CoreBody, base: u32, pl: u32) {
        if b.place(pl).proj_len == 0 || self.pkills.len() >= PKILL_MAX {
            self.kill_root(base);
            return;
        }
        self.pgen.set(base as usize, self.pgen[base as usize] + 1);
        self.pkills.push(PKill { base: base, pg: self.pgen[base as usize], pl: pl });
        self.bump_local(base);
    }

    pub(package) const fn path_alive(self: &Self, b: &ir::CoreBody, pl: u32, from: u32, to: u32) bool {
        if from == to || (pl & SYNTH_PL) != 0 {
            return true;
        }
        let lo = from.min(to);
        let hi = from.max(to);
        let base = b.place(pl).base;
        for i in 0..self.pkills.len() {
            let k = self.pkills[i];
            if k.base == base && k.pg > lo && k.pg <= hi && places_overlap(b, k.pl, pl) {
                return false;
            }
        }
        return true;
    }
    pub(package) fn kill_root(self: &mut Self, l: u32) {
        self.bump_local(l);
        self.bump_base(l);
    }

    pub(package) fn kill_roots(self: &mut Self, e: &Effect) {
        if e.over {
            self.kill_all();
            return;
        }
        for i in 0..e.n {
            self.kill_root(e.roots[i as usize]);
        }
    }

    const fn kill_all(self: &mut Self) {
        self.vclock += 1;
        self.vfloor = self.vclock;
        self.heapgen += 1;
    }

    pub(package) fn kill_ambient(self: &mut Self) {
        for i in 0..self.statics.len() {
            self.kill_root(self.statics[i]);
        }
        for i in 0..self.esclist.len() {
            self.kill_root(self.esclist[i]);
        }
    }

    /// Reconcile local versions upon entering `blk` in RPO walk: restores predecessor state on single-pred
    /// edges, bumps writes since `idom[blk]` at joins, and bumps loop-written state at loop headers.
    pub(package) const fn enter_block(self: &mut Self, blk: u32) {
        if self.rpo.len() != 0 && blk != self.rpo[0] {
            let d = self.idom[blk as usize];
            let from = if d == ir::IR_NONE {
                0
            } else {
                self.clk_end[d as usize]
            };
            if d != ir::IR_NONE && self.npred[blk as usize] == 1 {
                let mut k = self.wlog.len();
                while k > from as usize {
                    k -= 1;
                    self.lver.set(self.wlog[k] as usize, self.wold[k]);
                }
                return;
            }
            self.bstamp += 1;
            for k in from as usize..self.wlog.len() {
                let l = self.wlog[k];
                if self.bst[l as usize] != self.bstamp {
                    self.bst.set(l as usize, self.bstamp);
                    self.rekey(l);
                }
            }
        }
    }

    pub(package) const fn leave_block(self: &mut Self, blk: u32) {
        self.clk_end.set(blk as usize, self.wlog.len() as u32);
    }

    const fn def_root(self: &Self, b: &ir::CoreBody, l0: u32) u32 {
        let mut l = l0;
        let mut guard = 0;
        while guard < 8 {
            guard += 1;
            let d = self.def1[l as usize];
            if d == ir::IR_NONE {
                if self.holds[l as usize] {
                    return ir::IR_NONE;
                }
                return l;
            }
            let s = b.stmt(d);
            let rv = b.rvalue(s.rvalue);
            if rv.kind == ir::RV_USE {
                let op = b.operand(rv.a);
                if op.kind == ir::OP_CONST {
                    return l;
                }
                let w = self.whole_local(b, op.data);
                if w == ir::IR_NONE {
                    return l;
                }
                l = w;
                continue;
            }
            if rv.kind != ir::RV_REF && rv.kind != ir::RV_ADDR {
                return l;
            }
            let p = b.place(rv.a);
            let mut deref = false;
            for i in 0..p.proj_len {
                if b.proj(p.proj_start + i).kind == ir::PJ_DEREF {
                    if i != 0 {
                        return ir::IR_NONE;
                    }
                    deref = true;
                }
            }
            if !deref {
                return p.base;
            }
            l = p.base;
        }
        return ir::IR_NONE;
    }

    pub(package) fn loop_scan(self: &mut Self, h: u32) {
        self.lstamp += 1;
        self.lblocks.clear();
        self.lmark.set(h as usize, self.lstamp);
        self.lblocks.push(h);
        let r = self.rpo_of[h as usize];
        for k in self.pstart[h as usize]..self.pstart[h as usize + 1] {
            let p = self.plist[k as usize];
            if self.rpo_of[p as usize] >= r && self.lmark[p as usize] != self.lstamp {
                self.lmark.set(p as usize, self.lstamp);
                self.lblocks.push(p);
            }
        }
        let mut sp: usize = 1;
        while sp < self.lblocks.len() {
            let x = self.lblocks[sp];
            sp += 1;
            for k in self.pstart[x as usize]..self.pstart[x as usize + 1] {
                let q = self.plist[k as usize];
                if self.lmark[q as usize] != self.lstamp {
                    self.lmark.set(q as usize, self.lstamp);
                    self.lblocks.push(q);
                }
            }
        }
    }

    pub(package) fn loop_bump(self: &mut Self, b: &ir::CoreBody) {
        self.lkilled = false;
        self.bstamp += 1;
        let mut fl: u8 = 0;
        for i in 0..self.lblocks.len() {
            let blk = self.lblocks[i] as usize;
            if self.lsum_s[blk] == 0 {
                self.lsummarize(b, blk);
            }
            let s0 = self.lsum_s[blk] as usize - 1;
            let n = self.lsum_n[blk] as usize;
            self.scan_left -= n as i64 + 1;
            fl |= self.lsum_f[blk];
            if self.scan_left < 0 || (fl & 4) != 0 {
                self.kill_all();
                self.lkilled = true;
                return;
            }
            for k in s0..s0 + n {
                let o = self.lops[k];
                if o.k == 2 {
                    self.lpath(b, o.a, o.p);
                } else {
                    self.lbump(o.a, o.k == 1);
                }
            }
        }
        if (fl & 1) != 0 {
            self.heap();
        } else if (fl & 2) != 0 {
            self.buf();
        }
        if (fl & 8) != 0 {
            self.kill_ambient();
        }
    }

    fn lsummarize(self: &mut Self, b: &ir::CoreBody, blk: usize) {
        let s0 = self.lops.len() as u32;
        self.lfl = 0;
        self.lsum_one(b, blk);
        self.lsum_s.set(blk, s0 + 1);
        self.lsum_n.set(blk, self.lops.len() as u32 - s0);
        self.lsum_f.set(blk, self.lfl);
    }

    fn lsum_one(self: &mut Self, b: &ir::CoreBody, blk: usize) {
        let bb = b.block(blk as u32);
        let pkg = self.p();
        let da = pkg.module_ast_const(b.module);
        for si in 0..bb.stmt_len {
            let s = b.stmt(bb.stmt_start + si);
            if s.kind == ir::ST_STORAGE_DEAD {
                self.lop(0, s.a, 0);
                continue;
            }
            let e = stmt_effect(b, &s);
            if e.kind == EF_ASM {
                self.lfl |= 1;
                if e.over {
                    self.lfl |= 4;
                    return;
                }
                for k in 0..e.n {
                    self.lop(1, e.roots[k as usize], 0);
                }
                self.lwrite(b, s.place);
            } else if e.kind == EF_PTR {
                self.lfl |= 1;
                self.lwrite(b, s.place);
            } else if e.kind == EF_WRITE {
                self.lwrite(b, s.place);
            }
        }
        let t = bb.term;
        let e = term_effect(pkg, b, &t);
        if e.kind == EF_CALL {
            let mut ok = !self.off_sig && !self.escall && !t.is_variadic && self.callee_defined(t.callee);
            for k in 0..t.args_len {
                if !ok {
                    break;
                }
                let op = b.operand(b.oper_arg((t.args_start + k) as usize));
                if op.kind == ir::OP_CONST {
                    continue;
                }
                let y = *da.type_at(op.ty);
                if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_FUNCTION || y.kind == TypeKind::TYPE_DYN || y.kind == TypeKind::TYPE_OPAQUE {
                    ok = false;
                } else if elided_mut(pkg, b, &t, k) {
                    if b.place_has_deref(op.data) {
                        ok = false;
                    } else {
                        self.lop(2, b.place(op.data).base, op.data);
                    }
                } else if y.kind == TypeKind::TYPE_REFERENCE {
                    if y.qualifier != TypeQualifier::TYPE_QUAL_MUT as u8 {
                        continue;
                    }
                    let l = self.whole_local(b, op.data);
                    if l == ir::IR_NONE {
                        if self.sbuf(b, op.data) {
                            self.lfl |= 2;
                        } else if !b.place_has_deref(op.data) {
                            self.lop(2, b.place(op.data).base, op.data);
                        }
                        continue;
                    }
                    let mut pb: u32 = 0;
                    let mut pp: u32 = 0;
                    if self.sbuf_ref(b, l) {
                        self.lfl |= 2;
                        self.lop(0, l, 0);
                        continue;
                    }
                    if self.def_path(b, l, &mut pb, &mut pp) {
                        self.lop(2, pb, pp);
                        self.lop(0, l, 0);
                        continue;
                    }
                    let rt = self.def_root(b, l);
                    if rt == ir::IR_NONE {
                        ok = false;
                    } else {
                        self.lop(1, rt, 0);
                        self.lop(1, l, 0);
                    }
                } else if op.kind == ir::OP_MOVE {
                    if b.place_has_deref(op.data) {
                        ok = false;
                    } else {
                        self.lop(2, b.place(op.data).base, op.data);
                    }
                }
            }
            if ok {
                self.lfl |= 8;
            } else {
                self.lfl |= 1;
                if e.over {
                    self.lfl |= 4;
                    return;
                }
                for k in 0..e.n {
                    let l = e.roots[k as usize];
                    self.lop(1, l, 0);
                    let rt = self.def_root(b, l);
                    if rt == ir::IR_NONE {
                        self.lfl |= 4;
                        return;
                    }
                    self.lop(1, rt, 0);
                }
            }
        } else if e.kind == EF_DROP {
            let p = b.place(t.a);
            let mut pb: u32 = 0;
            let mut pp: u32 = 0;
            let ok = !self.off_sig && !self.escall;
            if ok && self.sbuf(b, t.a) {
                self.lfl |= 2;
                self.lfl |= 8;
            } else if ok && !b.place_has_deref(t.a) {
                self.lop(2, p.base, t.a);
                self.lfl |= 8;
            } else if ok && self.sref_path(b, t.a, &mut pb, &mut pp) {
                self.lop(2, pb, pp);
                self.lfl |= 8;
            } else {
                let rt = self.def_root(b, p.base);
                if ok && rt != ir::IR_NONE {
                    self.lop(1, rt, 0);
                    self.lfl |= 8;
                } else {
                    self.lfl |= 1;
                    if !b.place_has_deref(t.a) {
                        self.lop(1, p.base, 0);
                    }
                }
            }
        } else if e.kind != EF_NONE {
            self.lfl |= 1;
        }
        if t.kind == ir::TM_CALL {
            for k in 0..t.dests_len {
                self.lwrite(b, b.dest_arg((t.dests_start + k) as usize));
            }
        }
    }

    fn lop(self: &mut Self, k: u8, a: u32, p: u32) {
        self.lops.push(LOp { a: a, p: p, k: k });
    }

    const fn lbump(self: &mut Self, l: u32, root: bool) {
        if root {
            self.bump_base(l);
        }
        if self.bst[l as usize] != self.bstamp {
            self.bst.set(l as usize, self.bstamp);
            self.rekey(l);
        }
    }

    fn lwrite(self: &mut Self, b: &ir::CoreBody, pl: u32) {
        let p = b.place(pl);
        if p.proj_len == 0 {
            self.lop(1, p.base, 0);
        } else if b.place_has_deref(pl) {
            let mut pb: u32 = 0;
            let mut pp: u32 = 0;
            if self.sbuf(b, pl) {
                self.lfl |= 2;
            } else if self.sref_path(b, pl, &mut pb, &mut pp) {
                self.lop(2, pb, pp);
            } else if self.holds[p.base as usize] {
                self.lfl |= 4;
            } else {
                self.lfl |= 1;
            }
        } else if self.buf_place(b, pl) {
            self.lfl |= 2;
        } else {
            self.lop(2, p.base, pl);
        }
    }

    fn def1_rv(self: &Self, b: &ir::CoreBody, l0: u32, out: &mut ir::Rvalue) bool {
        let l = self.def_src(b, l0);
        if l == ir::IR_NONE || self.def1[l as usize] == ir::IR_NONE {
            return false;
        }
        *out = b.rvalue(b.stmt(self.def1[l as usize]).rvalue);
        return true;
    }

    fn sbuf_ref(self: &Self, b: &ir::CoreBody, l0: u32) bool {
        let mut rv = ir::rv(0, 0, 0, 0, TYPE_NONE);
        return self.def1_rv(b, l0, &mut rv) && (rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR) && self.sbuf(b, rv.a);
    }

    fn in_buf_walk(self: &Self, b: &ir::CoreBody, pl0: u32, from_def1: bool) bool {
        let mut pl = pl0;
        let mut guard = 0;
        while guard < 4 {
            guard += 1;
            if self.buf_place(b, pl) {
                return true;
            }
            let p = b.place(pl);
            if p.proj_len == 0 || b.proj(p.proj_start).kind != ir::PJ_DEREF {
                return false;
            }
            if from_def1 {
                let mut rv = ir::rv(0, 0, 0, 0, TYPE_NONE);
                if !self.def1_rv(b, p.base, &mut rv) || rv.kind != ir::RV_REF && rv.kind != ir::RV_ADDR {
                    return false;
                }
                pl = rv.a;
            } else {
                let r = self.copy_root(p.base);
                let rb = *self.refof.at(r as usize);
                if !(rb.ok && rb.my_v == self.ver(r) && (rb.pl & SYNTH_PL) == 0) {
                    return false;
                }
                pl = rb.pl;
            }
        }
        return false;
    }

    fn sbuf(self: &Self, b: &ir::CoreBody, pl0: u32) bool {
        return self.in_buf_walk(b, pl0, true);
    }

    fn lpath(self: &mut Self, b: &ir::CoreBody, base: u32, pl: u32) {
        if b.place(pl).proj_len == 0 {
            self.lbump(base, true);
            return;
        }
        self.kill_path(b, base, pl);
    }

    fn def_src(self: &Self, b: &ir::CoreBody, l0: u32) u32 {
        let mut l = l0;
        let mut guard = 0;
        while guard < 8 {
            guard += 1;
            let d = self.def1[l as usize];
            if d == ir::IR_NONE {
                return l;
            }
            let rv = b.rvalue(b.stmt(d).rvalue);
            if rv.kind != ir::RV_USE && !self.addr_cast(b, &rv) {
                return l;
            }
            let op = b.operand(rv.a);
            if op.kind == ir::OP_CONST || self.whole_local(b, op.data) == ir::IR_NONE {
                return l;
            }
            l = self.whole_local(b, op.data);
        }
        return ir::IR_NONE;
    }

    fn def_path(self: &Self, b: &ir::CoreBody, l0: u32, base: &mut u32, path: &mut u32) bool {
        let mut rv = ir::rv(0, 0, 0, 0, TYPE_NONE);
        if !self.def1_rv(b, l0, &mut rv) || rv.kind != ir::RV_REF {
            return false;
        }
        if !b.place_has_deref(rv.a) {
            *base = b.place(rv.a).base;
            *path = rv.a;
            return true;
        }
        return self.sref_path(b, rv.a, base, path);
    }

    fn sref_path(self: &Self, b: &ir::CoreBody, pl: u32, base: &mut u32, path: &mut u32) bool {
        let pbase = self.leading_deref_base(b, pl, false);
        if pbase == ir::IR_NONE {
            return false;
        }
        let l = self.def_src(b, pbase);
        if l == ir::IR_NONE {
            return false;
        }
        let d = self.def1[l as usize];
        if d == ir::IR_NONE {
            if self.arg_deref(b, pl, l) {
                *base = l;
                *path = pl;
                return true;
            }
            return false;
        }
        let rv = b.rvalue(b.stmt(d).rvalue);
        if rv.kind != ir::RV_REF {
            return false;
        }
        if b.place_has_deref(rv.a) {
            let ds = self.def_src(b, b.place(rv.a).base);
            if ds == ir::IR_NONE || !self.arg_deref(b, rv.a, ds) {
                return false;
            }
        }
        *base = b.place(rv.a).base;
        *path = rv.a;
        return true;
    }

    pub(package) const fn root_of_place(self: &Self, b: &ir::CoreBody, pl0: u32, out: &mut u32) bool {
        let mut pl = pl0;
        let mut guard = 0;
        while guard < 3 {
            guard += 1;
            let p = b.place(pl);
            let mut deref = false;
            for i in 0..p.proj_len {
                if b.proj(p.proj_start + i).kind == ir::PJ_DEREF {
                    if i != 0 {
                        return false;
                    }
                    deref = true;
                }
            }
            if !deref {
                *out = p.base;
                return true;
            }
            let r = self.copy_root(p.base);
            let rb = *self.refof.at(r as usize);
            if rb.ok && rb.my_v == self.ver(r) && (rb.pl & SYNTH_PL) == 0 {
                pl = rb.pl;
                continue;
            }
            *out = r;
            return true;
        }
        return false;
    }

    pub(package) fn mark_escaped(self: &mut Self, r: u32) {
        if self.escroot[r as usize] {
            return;
        }
        if self.esclist.len() >= ESC_MAX {
            self.escall = true;
            return;
        }
        self.escroot.set(r as usize, true);
        self.esclist.push(r);
    }

    pub(package) fn in_buffer(self: &Self, b: &ir::CoreBody, pl0: u32) bool {
        return self.in_buf_walk(b, pl0, false);
    }

    const fn scalar_dests(self: &Self, b: &ir::CoreBody, t: &ir::Terminator) bool {
        let da = self.p().module_ast_const(b.module);
        for i in 0..t.dests_len {
            let ty = b.place(b.dest_arg((t.dests_start + i) as usize)).ty;
            if ty != TYPE_NONE && da.type_at(ty).kind != TypeKind::TYPE_BUILTIN {
                return false;
            }
        }
        return true;
    }

    const fn esc_op(self: &mut Self, b: &ir::CoreBody, opid: u32) {
        if opid == ir::IR_NONE {
            return;
        }
        let op = b.operand(opid);
        if op.kind == ir::OP_CONST {
            return;
        }
        let l = self.whole_local(b, op.data);
        if l != ir::IR_NONE {
            self.esc_use.set(l as usize, true);
        }
    }

    const fn callee_keeps(self: &Self, t: &ir::Terminator, i: u32) bool {
        let cs = self.p().cap_store;
        return cs != null && unsafe (*(cs as *const cap::CaptureStore)).keeps_none(self.p(), t, i);
    }

    const fn callee_returns_none(self: &Self, t: &ir::Terminator, i: u32) bool {
        let cs = self.p().cap_store;
        return cs != null && unsafe (*(cs as *const cap::CaptureStore)).returns_none(self.p(), t, i);
    }

    const fn raw_ptr_op(self: &Self, b: &ir::CoreBody, opid: u32) bool {
        if opid == ir::IR_NONE {
            return false;
        }
        let op = b.operand(opid);
        if op.kind == ir::OP_CONST || self.whole_local(b, op.data) == ir::IR_NONE {
            return false;
        }
        let y = self.p().module_ast_const(b.module);
        return y.type_at(op.ty).kind == TypeKind::TYPE_POINTER;
    }

    const fn ptr_derive(self: &Self, b: &ir::CoreBody, da: &Ast, d: u32, src: u32, rv: &ir::Rvalue) bool {
        return d != ir::IR_NONE && b.local(d).storage != ir::LS_RET && self.raw_ptr_op(b, src) && da.type_at(rv.target).kind == TypeKind::TYPE_POINTER && da.type_at(
            b.local(d).ty,
        ).kind == TypeKind::TYPE_POINTER;
    }

    const fn mut_ref_op(self: &Self, b: &ir::CoreBody, opid: u32) bool {
        if opid == ir::IR_NONE {
            return false;
        }
        let op = b.operand(opid);
        if op.kind == ir::OP_CONST {
            return false;
        }
        let y = self.p().module_ast_const(b.module);
        let ty = y.type_at(op.ty);
        return ty.kind == TypeKind::TYPE_REFERENCE && ty.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8;
    }

    pub(package) const fn callee_defined(self: &Self, d: DefId) bool {
        let pk = self.p();
        if d.node == NODE_NONE || d.module as usize >= pk.modules.len() || !pk.modules.at(d.module as usize).has_ast {
            return false;
        }
        let a = pk.module_ast_const(d.module);
        let n = a.at_const(d.node);
        if n.kind != NodeKind::NODE_FUNCTION {
            return false;
        }
        return !a.ext(d.node).function.is_extern();
    }

    pub(package) const fn is_ref_to_ptr_cast(self: &Self, b: &ir::CoreBody, rv: &ir::Rvalue) bool {
        let op = b.operand(rv.a);
        if op.kind == ir::OP_CONST {
            return false;
        }
        let pk = self.p();
        let da = pk.module_ast_const(b.module);
        if da.type_at(op.ty).kind != TypeKind::TYPE_REFERENCE {
            return false;
        }
        return da.type_at(rv.target).kind == TypeKind::TYPE_POINTER;
    }

    /// Return true if call `t` can mutate only its `&mut`/moved arguments, statics, and escaped roots.
    pub(package) fn call_transparent(self: &mut Self, b: &ir::CoreBody, t: &ir::Terminator) bool {
        if self.off_sig || self.escall || t.is_variadic || !self.callee_defined(t.callee) {
            return false;
        }
        let pk = self.p();
        let da = pk.module_ast_const(b.module);
        let mut kills: [u32; 16] = [[0] = 0u32];
        let mut kpl: [u32; 16] = [[0] = ir::IR_NONE];
        let mut nk: usize = 0;
        let mut bufk = false;
        for i in 0..t.args_len {
            let op = b.operand(b.oper_arg((t.args_start + i) as usize));
            if op.kind == ir::OP_CONST {
                continue;
            }
            let y = *da.type_at(op.ty);
            if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_FUNCTION || y.kind == TypeKind::TYPE_DYN || y.kind == TypeKind::TYPE_OPAQUE {
                return false;
            }
            let mut victim = ir::IR_NONE;
            let mut victim2 = ir::IR_NONE;
            let mut vpl = ir::IR_NONE;
            if elided_mut(self.p(), b, t, i) {
                if b.place_has_deref(op.data) {
                    return false;
                }
                victim = b.place(op.data).base;
                vpl = op.data;
            } else if y.kind == TypeKind::TYPE_REFERENCE {
                if y.qualifier != TypeQualifier::TYPE_QUAL_MUT as u8 {
                    continue;
                }
                let l = self.whole_local(b, op.data);
                if l == ir::IR_NONE {
                    if self.in_buffer(b, op.data) {
                        bufk = true;
                    } else if !b.place_has_deref(op.data) {
                        victim = b.place(op.data).base;
                        vpl = op.data;
                    }
                } else {
                    let r = self.copy_root(l);
                    let rb = *self.refof.at(r as usize);
                    let mut rt: u32 = 0;
                    if rb.ok && rb.my_v == self.ver(r) && (rb.pl & SYNTH_PL) == 0 && self.in_buffer(b, rb.pl) {
                        bufk = true;
                    } else if rb.ok && rb.my_v == self.ver(r) && (rb.pl & SYNTH_PL) == 0 && self.borrow_path(
                        b,
                        rb.pl,
                        &mut rt,
                        &mut vpl,
                    ) {
                        victim = rt;
                    } else if rb.ok && rb.my_v == self.ver(r) && (rb.pl & SYNTH_PL) == 0 && self.root_of_place(
                        b,
                        rb.pl,
                        &mut rt,
                    ) {
                        if self.raw_target(b, rb.pl, rt) {
                            return false;
                        }
                        victim = rt;
                    } else {
                        if self.holds[l as usize] && y.kind == TypeKind::TYPE_REFERENCE && da.type_at(
                            b.place(op.data).ty,
                        ).kind == TypeKind::TYPE_REFERENCE {
                            return false;
                        }
                        victim = l;
                        victim2 = r;
                    }
                }
            } else if op.kind == ir::OP_MOVE {
                if b.place_has_deref(op.data) {
                    return false;
                }
                victim = b.place(op.data).base;
                vpl = op.data;
            }
            if victim != ir::IR_NONE {
                if nk >= 15 {
                    return false;
                }
                kills[nk] = victim;
                kpl[nk] = vpl;
                nk += 1;
                if victim2 != ir::IR_NONE && victim2 != victim {
                    kills[nk] = victim2;
                    nk += 1;
                }
            }
        }
        for i in 0..nk {
            if kpl[i] == ir::IR_NONE {
                self.kill_root(kills[i]);
            } else {
                self.kill_path(b, kills[i], kpl[i]);
            }
        }
        if bufk {
            self.buf();
        }
        self.kill_ambient();
        return true;
    }

    fn borrow_path(self: &Self, b: &ir::CoreBody, pl: u32, base: &mut u32, path: &mut u32) bool {
        if !b.place_has_deref(pl) {
            *base = b.place(pl).base;
            *path = pl;
            return true;
        }
        return self.ref_path(b, pl, base, path);
    }

    /// Return true if dropping `pl` can mutate only its ownership tree, statics, and escaped roots.
    pub(package) fn drop_transparent(self: &mut Self, b: &ir::CoreBody, pl: u32) bool {
        if self.off_sig || self.escall {
            return false;
        }
        let mut r: u32 = 0;
        let mut path: u32 = 0;
        if self.in_buffer(b, pl) {
            self.buf();
        } else if self.borrow_path(b, pl, &mut r, &mut path) {
            self.kill_path(b, r, path);
        } else if self.root_of_place(b, pl, &mut r) && !self.raw_target(b, pl, r) {
            self.kill_root(r);
        } else {
            return false;
        }
        self.kill_ambient();
        return true;
    }

    const fn raw_target(self: &Self, b: &ir::CoreBody, pl: u32, r: u32) bool {
        if !b.place_has_deref(pl) {
            return false;
        }
        let da = self.p().module_ast_const(b.module);
        return da.type_at(b.local(r).ty).kind == TypeKind::TYPE_POINTER;
    }

    /// Apply terminator `t`'s memory effect and destination writes; returns true if signature transparency
    /// preserved unrelated collection facts.
    pub(package) fn apply_term(self: &mut Self, b: &ir::CoreBody, t: &ir::Terminator, pure: bool) bool {
        let vk = self.call_view_len(b, t);
        if t.kind == ir::TM_CALL && t.intr == ir::CI_NONE && (pure || self.call_transparent(b, t)) {
            for i in 0..t.dests_len {
                self.write_place(b, b.dest_arg((t.dests_start + i) as usize));
            }
            self.bind_view_len(b, t, &vk);
            return !pure;
        }
        let e = term_effect(self.p(), b, t);
        if e.kind == EF_CALL {
            self.heap();
            self.kill_call_roots(b, &e);
        } else if e.kind == EF_DROP {
            if !self.drop_transparent(b, t.a) {
                self.heap();
                let mut r: u32 = 0;
                if self.root_of_place(b, t.a, &mut r) {
                    self.kill_root(r);
                }
            }
        } else if e.kind == EF_PTR || e.kind == EF_SYNC {
            self.heap();
        }
        if t.kind == ir::TM_CALL {
            for i in 0..t.dests_len {
                self.write_place(b, b.dest_arg((t.dests_start + i) as usize));
            }
            self.bind_view_len(b, t, &vk);
        }
        return false;
    }

    const fn call_view_len(self: &Self, b: &ir::CoreBody, t: &ir::Terminator) VKey {
        let cs = self.p().cap_store;
        if t.kind != ir::TM_CALL || t.dests_len != 1 || t.intr != ir::CI_NONE || cs == null {
            return vkey_none();
        }
        let j = unsafe (*(cs as *const cap::CaptureStore)).returns_len(self.p(), t);
        if j >= t.args_len {
            return vkey_none();
        }
        let k = self.vkey(b, b.oper_arg((t.args_start + j) as usize));
        return pick(k.is_local && k.off == 0, k, vkey_none());
    }

    const fn bind_view_len(self: &mut Self, b: &ir::CoreBody, t: &ir::Terminator, k: &VKey) {
        if !k.is_local || self.ver(k.l) != k.v {
            return;
        }
        let dest = self.whole_local(b, b.dest_arg(t.dests_start as usize));
        if dest != ir::IR_NONE {
            self.lenval.set(dest as usize, CopyBind { src: k.l, src_v: k.v, my_v: self.ver(dest), ok: true });
            self.views = true;
        }
    }

    fn kill_call_roots(self: &mut Self, b: &ir::CoreBody, e: &Effect) {
        self.kill_roots(e);
        for i in 0..e.n {
            let l = e.roots[i as usize];
            let r = self.copy_root(l);
            let rb = *self.refof.at(r as usize);
            let mut rt: u32 = 0;
            if rb.ok && rb.my_v == self.ver(r) && (rb.pl & SYNTH_PL) == 0 && self.root_of_place(b, rb.pl, &mut rt) {
                self.kill_root(rt);
            } else if self.holds[l as usize] {
                self.kill_all();
                return;
            }
            if r != l {
                self.kill_root(r);
            }
        }
    }

    pub(package) const fn reachable(self: &Self, b: &ir::CoreBody, pl: u32) bool {
        if self.escall || (pl & SYNTH_PL) != 0 || b.place_has_deref(pl) {
            return true;
        }
        let base = b.place(pl).base;
        return self.escroot[base as usize] || self.bufexp[base as usize] || b.local(base).storage == ir::LS_STATIC_REF;
    }

    /// Apply statement `s`'s escape notes, write effects, and copy/affine/reference bindings.
    ///
    /// Invalidates stale versions before recording new facts (`write_place` precedes binding insertion)
    /// so self-referential assignments (`x = x + 1`) never alias their pre-write version.
    pub(package) fn apply_stmt(self: &mut Self, b: &ir::CoreBody, s: &ir::Statement) {
        // Phase 1: handle storage death, non-assignments, and opaque asm/pointer writes that clobber the heap.
        self.cast_prev = ir::IR_NONE;
        if s.kind == ir::ST_STORAGE_DEAD {
            self.bump_local(s.a);
            return;
        }
        if s.kind != ir::ST_ASSIGN {
            return;
        }
        let rv = b.rvalue(s.rvalue);
        let dest = self.whole_local(b, s.place);
        let e = stmt_effect(b, s);
        if e.kind == EF_ASM || e.kind == EF_PTR {
            self.heap();
            self.kill_roots(&e);
            self.write_place(b, s.place);
            return;
        }
        // Phase 2: record specialized whole-local bindings (affine `usize` +/- const, const/copy/load, check pass-through, ref, view len).
        if dest != ir::IR_NONE {
            if rv.kind == ir::RV_BINARY && (rv.c == tt::TokenType::Plus as u8 || rv.c == tt::TokenType::Minus as u8) && rv.target == Ast::builtin(
                BuiltinType::BT_USIZE,
            ) {
                let ka = self.vkey(b, rv.a);
                let kb = self.vkey(b, rv.b);
                let mut srcl = ir::IR_NONE;
                let mut c0: i64 = 0;
                if ka.is_local && kb.is_const {
                    srcl = ka.l;
                    c0 = ka.off + if rv.c == tt::TokenType::Plus as u8 {
                        kb.c
                    } else {
                        0 - kb.c
                    };
                } else if kb.is_local && ka.is_const && rv.c == tt::TokenType::Plus as u8 {
                    srcl = kb.l;
                    c0 = kb.off + ka.c;
                }
                self.write_place(b, s.place);
                let srcv = pick(ka.is_local && kb.is_const, ka.v, kb.v);
                if srcl != ir::IR_NONE && c0 > 0 - 1048576 && c0 < 1048576 {
                    self.affof.set(
                        dest as usize,
                        AffBind { src: srcl, src_v: srcv, c: c0, my_v: self.ver(dest), ok: true },
                    );
                }
                return;
            }
            if rv.kind == ir::RV_USE {
                let op = b.operand(rv.a);
                if op.kind == ir::OP_CONST && b.constant(op.data).kind == ir::CK_INT {
                    let c = b.constant(op.data).val;
                    self.write_place(b, s.place);
                    if c > 0 - 1099511627776 && c < 1099511627776 {
                        self.constof.set(
                            dest as usize,
                            AffBind { src: 0, src_v: 0, c: c, my_v: self.ver(dest), ok: true },
                        );
                    }
                    return;
                }
                if op.kind == ir::OP_COPY && b.place(op.data).proj_len != 0 && self.int_place(b, op.data) {
                    self.read_copy(b, op.data, dest, s.place);
                    return;
                }
                if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
                    let srcl = self.whole_local(b, op.data);
                    if srcl != ir::IR_NONE {
                        let sv = self.ver(srcl);
                        let rs = self.copy_root(srcl);
                        let lb = *self.lenval.at(rs as usize);
                        let keep_len = lb.ok && lb.my_v == self.ver(rs) && self.ver(lb.src) == lb.src_v;
                        self.write_place(b, s.place);
                        self.copyof.set(
                            dest as usize,
                            CopyBind { src: srcl, src_v: sv, my_v: self.ver(dest), ok: true },
                        );
                        if keep_len && lb.src != dest {
                            self.lenval.set(
                                dest as usize,
                                CopyBind { src: lb.src, src_v: lb.src_v, my_v: self.ver(dest), ok: true },
                            );
                        }
                        for i in 0..self.reads.len() {
                            let r = self.reads[i];
                            if r.l == srcl && r.v == sv {
                                let mut r2 = r;
                                r2.l = dest;
                                r2.v = self.ver(dest);
                                self.reads.set(i, r2);
                            }
                        }
                        return;
                    }
                }
            }
            if rv.kind == ir::RV_INTRINSIC && ir::is_check(rv.c) {
                let at = pick(rv.c == ir::IN_RANGE_BOUNDS || rv.c == ir::IN_RANGE_BOUNDS_PROVEN, 1u32, 0u32);
                let op = b.operand(b.oper_arg((rv.a + at) as usize));
                let srcl = if (op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE) && op.ty == rv.target {
                    self.whole_local(b, op.data)
                } else {
                    ir::IR_NONE
                };
                let sv = if srcl == ir::IR_NONE {
                    0
                } else {
                    self.ver(srcl)
                };
                self.write_place(b, s.place);
                if srcl != ir::IR_NONE {
                    self.copyof.set(dest as usize, CopyBind { src: srcl, src_v: sv, my_v: self.ver(dest), ok: true });
                } else if op.kind == ir::OP_CONST && b.constant(op.data).kind == ir::CK_INT {
                    let c = b.constant(op.data).val;
                    if c >= 0 && c < 1099511627776 {
                        self.constof.set(
                            dest as usize,
                            AffBind { src: 0, src_v: 0, c: c, my_v: self.ver(dest), ok: true },
                        );
                    }
                }
                return;
            }
            if rv.kind == ir::RV_REF {
                self.write_place(b, s.place);
                self.refof.set(dest as usize, RefBind { pl: rv.a, my_v: self.ver(dest), ok: true });
                return;
            }
            if rv.kind == ir::RV_AGGREGATE && rv.c == ir::AGG_STRUCT {
                let k = self.view_len_key(b, &rv);
                self.write_place(b, s.place);
                if k.is_local && k.off == 0 {
                    self.lenval.set(dest as usize, CopyBind { src: k.l, src_v: k.v, my_v: self.ver(dest), ok: true });
                    self.views = true;
                }
                return;
            }
            if rv.kind == ir::RV_LEN {
                let mut x = self.whole_local(b, rv.a);
                self.write_place(b, s.place);
                if x != ir::IR_NONE {
                    x = self.copy_root(x);
                    let lb = *self.lenval.at(x as usize);
                    if lb.ok && lb.my_v == self.ver(x) && self.ver(lb.src) == lb.src_v {
                        self.lenval.set(
                            dest as usize,
                            CopyBind { src: lb.src, src_v: lb.src_v, my_v: self.ver(dest), ok: true },
                        );
                    }
                }
                return;
            }
        }
        // Phase 3: handle numeric narrowing casts via `cast_copy`, or fallback write + address/widening copy alias.
        if dest != ir::IR_NONE && rv.kind == ir::RV_CAST && rv.b == ir::CAST_NUMERIC as u32 && !self.addr_cast(b, &rv) && !self.widen_cast(
            b,
            &rv,
        ) {
            self.cast_copy(b, &rv, dest, s.place);
            return;
        }
        self.write_place(b, s.place);
        if dest != ir::IR_NONE && (self.addr_cast(b, &rv) || self.widen_cast(b, &rv)) {
            let src = self.whole_local(b, b.operand(rv.a).data);
            self.copyof.set(dest as usize, CopyBind { src: src, src_v: self.ver(src), my_v: self.ver(dest), ok: true });
        }
    }

    pub(package) const fn view_len(self: &Self, b: &ir::CoreBody, opid: u32) VKey {
        let k = self.vkey(b, opid);
        if !k.is_local || k.off != 0 {
            return vkey_none();
        }
        let lb = *self.lenval.at(k.l as usize);
        if !lb.ok || lb.my_v != self.ver(k.l) || self.ver(lb.src) != lb.src_v {
            return vkey_none();
        }
        return VKey { is_const: false, c: 0, is_local: true, l: lb.src, v: lb.src_v, off: 0 };
    }

    fn view_len_key(self: &Self, b: &ir::CoreBody, rv: &ir::Rvalue) VKey {
        let opid = cap::view_len_operand(self.p(), b, rv);
        return if opid == ir::IR_NONE {
            vkey_none()
        } else {
            self.vkey(b, opid)
        };
    }

    pub(package) const fn widen_cast(self: &Self, b: &ir::CoreBody, rv: &ir::Rvalue) bool {
        if rv.kind != ir::RV_CAST || rv.b != ir::CAST_NUMERIC as u32 {
            return false;
        }
        let op = b.operand(rv.a);
        if op.kind == ir::OP_CONST || self.whole_local(b, op.data) == ir::IR_NONE || op.ty == TYPE_NONE || rv.target == TYPE_NONE {
            return false;
        }
        let da = self.p().module_ast_const(b.module);
        let y1 = *da.type_at(op.ty);
        let y2 = *da.type_at(rv.target);
        if y1.kind != TypeKind::TYPE_BUILTIN || y2.kind != TypeKind::TYPE_BUILTIN || !bt_is_unsigned(y1.builtin()) || !bt_is_unsigned(
            y2.builtin(),
        ) {
            return false;
        }
        let w1 = bt_int_width(y1.builtin(), self.pw == 32);
        return w1 != 0 && w1 <= bt_int_width(y2.builtin(), self.pw == 32);
    }

    const fn addr_cast(self: &Self, b: &ir::CoreBody, rv: &ir::Rvalue) bool {
        if rv.kind != ir::RV_CAST || rv.b != ir::CAST_NUMERIC as u32 {
            return false;
        }
        let op = b.operand(rv.a);
        if op.kind == ir::OP_CONST || self.whole_local(b, op.data) == ir::IR_NONE {
            return false;
        }
        let da = self.p().module_ast_const(b.module);
        let k1 = da.type_at(op.ty).kind;
        let k2 = da.type_at(rv.target).kind;
        return (k1 == TypeKind::TYPE_POINTER || k1 == TypeKind::TYPE_REFERENCE) && (k2 == TypeKind::TYPE_POINTER || k2 == TypeKind::TYPE_REFERENCE);
    }

    pub(package) const fn vkey(self: &Self, b: &ir::CoreBody, opid: u32) VKey {
        return self.vkey_w(b, opid, &self.bst, 0, false);
    }

    pub(package) fn ival(self: &Self, b: &ir::CoreBody, opid: u32, w: &mut u32, sg: &mut bool) IFact {
        let op = b.operand(opid);
        let da = self.p().module_ast_const(b.module);
        if !self.int_kind(da, op.ty, w, sg) {
            *w = 0;
            return itop(64, false);
        }
        if !self.ion {
            return itop(*w, *sg);
        }
        if op.kind == ir::OP_CONST {
            let c = b.constant(op.data);
            if c.kind != ir::CK_INT {
                return itop(*w, *sg);
            }
            let m = pick(c.item.node != NODE_NONE, c.item.module, b.module);
            let mut v: i64 = 0;
            if !c.int_value(&self.p().modules.at(m as usize).source, &mut v) {
                return itop(*w, *sg);
            }
            let z = if *sg && v < 0 {
                zk((v as u64).wrapping_neg(), true)
            } else {
                zk(v as u64 & wmask(*w), false)
            };
            if !zle(tmin(*w, *sg), z) || !zle(z, tmax(*w, *sg)) {
                return itop(*w, *sg);
            }
            return iconst(z, *w);
        }
        let l = self.whole_local(b, op.data);
        if l == ir::IR_NONE || self.iw[l as usize] as u32 != *w || self.isg[l as usize] != *sg || self.cst[l as usize] != self.stamp {
            return itop(*w, *sg);
        }
        return self.cur[l as usize];
    }

    pub(package) const fn ilocal(self: &Self, l: u32) IFact {
        if !self.ion || self.iw[l as usize] == 0 {
            return itop(64, false);
        }
        if self.cst[l as usize] != self.stamp {
            return itop(self.iw[l as usize], self.isg[l as usize]);
        }
        return self.cur[l as usize];
    }

    fn iput(self: &mut Self, l: u32, f: IFact) {
        if self.iw[l as usize] == 0 {
            return;
        }
        if self.cst[l as usize] != self.stamp {
            self.cst.set(l as usize, self.stamp);
            self.live.push(l);
        }
        self.cur.set(l as usize, f);
    }

    fn itop_local(self: &mut Self, l: u32) {
        let w = self.iw[l as usize] as u32;
        if w != 0 {
            self.iput(l, itop(w, self.isg[l as usize]));
        }
    }

    const fn iwrote(self: &mut Self, l: u32) {
        let mut i: usize = 0;
        while i < self.cmps.len() {
            let c = self.cmps[i];
            if c.t == l || c.la == l || c.lb == l {
                let _ = self.cmps.swap_remove(i);
                continue;
            }
            i += 1;
        }
    }

    const fn op_local(self: &Self, b: &ir::CoreBody, opid: u32) u32 {
        let op = b.operand(opid);
        if op.kind == ir::OP_CONST {
            return ir::IR_NONE;
        }
        return self.whole_local(b, op.data);
    }

    fn itop_exposed(self: &mut Self) {
        for i in 0..self.explist.len() {
            let l = self.explist[i];
            self.itop_local(l);
            self.iwrote(l);
        }
    }

    fn ikill_roots(self: &mut Self, e: &Effect) {
        if e.over {
            for i in 0..self.live.len() {
                let l = self.live[i];
                self.itop_local(l);
            }
            self.cmps.clear();
            return;
        }
        for i in 0..e.n {
            let l = e.roots[i as usize];
            self.itop_local(l);
            self.iwrote(l);
        }
    }

    fn iload(self: &mut Self, nl: usize, blk: u32) {
        self.stamp += 1;
        while self.cur.len() < nl {
            self.cur.push(itop(64, false));
            self.cst.push(0);
        }
        self.live.clear();
        self.cmps.clear();
        if !self.ent_set[blk as usize] {
            return;
        }
        let s0 = self.ent_start[blk as usize] as usize;
        for i in s0..s0 + self.ent_len[blk as usize] as usize {
            let e = self.ent[i];
            self.iput(e.l, e.f);
        }
    }

    pub(package) fn want_ints(self: &Self, b: &ir::CoreBody) bool {
        if self.grem || self.gcount != 0 {
            return true;
        }
        for ci in 0..self.gcand.len() {
            let rv = b.rvalue(b.stmt(self.gcand[ci]).rvalue);
            if rv.kind == ir::RV_INTRINSIC {
                let lop = b.oper_arg(
                    (rv.a + if rv.c == ir::IN_BOUNDS_GROUP || rv.c == ir::IN_BOUNDS_GROUP_PROVEN {
                        1
                    } else {
                        rv.b - 1
                    }) as usize,
                );
                if self.fixed_len(b, lop) || self.const_ge2(b, lop) {
                    return true;
                }
            } else if self.len_read(b, rv.a) && self.const_ge2(b, rv.b) || self.len_read(b, rv.b) && self.const_ge2(
                b,
                rv.a,
            ) {
                return true;
            }
        }
        return false;
    }

    pub(package) fn ireplay(self: &mut Self, b: &ir::CoreBody, blk: u32, sid: u32) {
        self.iload(b.locals_len(), blk);
        for k in b.block(blk).stmt_start..sid {
            self.istep(b, k as usize);
        }
    }

    pub(package) fn ienter(self: &mut Self, b: &ir::CoreBody, blk: u32) {
        if self.ion {
            self.iload(b.locals_len(), blk);
        }
    }

    pub(package) fn istep(self: &mut Self, b: &ir::CoreBody, sid: usize) {
        if !self.ion || !self.srel[sid] {
            return;
        }
        let s = b.stmt(sid as u32);
        if s.kind == ir::ST_STORAGE_DEAD {
            self.itop_local(s.a);
            self.iwrote(s.a);
            return;
        }
        if s.kind != ir::ST_ASSIGN {
            return;
        }
        let rv = b.rvalue(s.rvalue);
        let e = stmt_effect(b, &s);
        if e.kind == EF_ASM || e.kind == EF_PTR {
            self.itop_exposed();
            self.ikill_roots(&e);
            return;
        }
        let p = b.place(s.place);
        if p.proj_len != 0 {
            if b.place_has_deref(s.place) {
                self.itop_exposed();
            }
            return;
        }
        let l = p.base;
        if rv.kind == ir::RV_BINARY && self.iw[l as usize] == 0 {
            let op = norm_op(rv.c);
            if op == tt::TokenType::LessThan as u8 || op == tt::TokenType::LessThanEqual as u8 || op == tt::TokenType::GreaterThan as u8 || op == tt::TokenType::GreaterThanEqual as u8 || op == tt::TokenType::EqualEqual as u8 || op == tt::TokenType::BangEqual as u8 {
                self.iwrote(l);
                if self.cmps.len() >= 4 {
                    let _ = self.cmps.swap_remove(0);
                }
                let la = self.op_local(b, rv.a);
                let lb = self.op_local(b, rv.b);
                self.cmps.push(CmpRec { t: l, a: rv.a, b: rv.b, la: la, lb: lb, op: op });
                return;
            }
        }
        if self.iw[l as usize] == 0 {
            self.iwrote(l);
            return;
        }
        let f = self.irvalue(b, &rv, l);
        self.iwrote(l);
        self.iput(l, f);
    }

    fn iterm(self: &mut Self, blk: u32) {
        for k in self.tk_start[blk as usize]..self.tk_start[blk as usize + 1] {
            let l = self.tkill[k as usize];
            self.itop_local(l);
        }
    }

    // Compute a demand-driven backward slice of integer locals (`iw`/`irel`), statements (`srel`), and
    // terminator kills (`tkill`) relevant to bounds/overflow checks, modulo guards, and length comparisons.
    // Returns false when no relevant integer locals exist, allowing callers to skip interval fixpoint entirely.
    fn islice(self: &mut Self, b: &ir::CoreBody) bool {
        // Phase 1: identify comparison-temp locals (`cmpt`) and record integer bit-width/signedness per local.
        let nl = b.locals_len();
        let da = self.p().module_ast_const(b.module);
        self.cmpt.clear();
        self.cmpt.resize_default(nl);
        self.irel.clear();
        self.irel.resize_default(nl);
        for i in 0..b.stmts_len() {
            let st = b.stmt(i as u32);
            if st.kind == ir::ST_ASSIGN && b.rvalue(st.rvalue).kind == ir::RV_BINARY {
                let op = norm_op(b.rvalue(st.rvalue).c);
                let d = self.whole_local(b, st.place);
                if op >= tt::TokenType::EqualEqual as u8 && op <= tt::TokenType::GreaterThanEqual as u8 && d != ir::IR_NONE {
                    self.cmpt.set(d as usize, true);
                }
            }
        }
        self.iw.clear();
        self.isg.clear();
        for i in 0..nl {
            let mut w: u32 = 0;
            let mut sg = false;
            let ld = b.local(i as u32);
            if ld.storage != ir::LS_STATIC_REF {
                let _ = self.int_kind(da, ld.ty, &mut w, &mut sg);
            }
            self.iw.push(w as u8);
            self.isg.push(sg);
        }
        // Phase 2: seed `irel` from check intrinsics, length-vs-const arithmetic, marked guard locals, and field compares.
        for i in 0..b.stmts_len() {
            let st = b.stmt(i as u32);
            if st.kind != ir::ST_ASSIGN {
                continue;
            }
            let rv = b.rvalue(st.rvalue);
            if rv.kind == ir::RV_INTRINSIC && ir::is_check(rv.c) {
                for k in 0..rv.b {
                    let _ = self.irel_op(b, b.oper_arg((rv.a + k) as usize));
                }
                let d = self.whole_local(b, st.place);
                if d != ir::IR_NONE && self.iw[d as usize] != 0 {
                    self.irel.set(d as usize, true);
                }
            } else if rv.kind == ir::RV_BINARY && (self.len_read(b, rv.a) && self.const_ge2(b, rv.b) || self.len_read(
                b,
                rv.b,
            ) && self.const_ge2(b, rv.a)) {
                let _ = self.irel_op(b, rv.a);
                let _ = self.irel_op(b, rv.b);
            } else if rv.kind == ir::RV_BINARY && self.gcount != 0 && self.whole_local(b, st.place) != ir::IR_NONE && self.gmark[self.whole_local(
                b,
                st.place,
            ) as usize] == self.gstamp {
                let _ = self.irel_op(b, rv.a);
                let _ = self.irel_op(b, rv.b);
            } else if rv.kind == ir::RV_BINARY && norm_op(rv.c) >= tt::TokenType::EqualEqual as u8 && norm_op(rv.c) <= tt::TokenType::GreaterThanEqual as u8 && (field_read(
                b,
                rv.a,
            ) || field_read(b, rv.b)) {
                let _ = self.irel_op(b, rv.a);
                let _ = self.irel_op(b, rv.b);
            }
        }
        // Phase 3: propagate relevance backward across assignments and comparisons (bounded to 4 passes).
        let mut changed = true;
        let mut rounds = 0;
        while changed && rounds < 4 {
            changed = false;
            rounds += 1;
            let mut i = b.stmts_len();
            while i > 0 {
                i -= 1;
                let st = b.stmt(i as u32);
                if st.kind != ir::ST_ASSIGN {
                    continue;
                }
                let d = self.whole_local(b, st.place);
                if d == ir::IR_NONE {
                    continue;
                }
                let rv = b.rvalue(st.rvalue);
                if self.cmpt[d as usize] && rv.kind == ir::RV_BINARY {
                    let la = self.op_local(b, rv.a);
                    let lb = self.op_local(b, rv.b);
                    if la != ir::IR_NONE && self.irel[la as usize] || lb != ir::IR_NONE && self.irel[lb as usize] {
                        changed = self.irel_op(b, rv.a) || changed;
                        changed = self.irel_op(b, rv.b) || changed;
                    }
                    continue;
                }
                if !self.irel[d as usize] {
                    continue;
                }
                if rv.kind == ir::RV_USE || rv.kind == ir::RV_CAST {
                    changed = self.irel_op(b, rv.a) || changed;
                } else if rv.kind == ir::RV_BINARY {
                    changed = self.irel_op(b, rv.a) || changed;
                    changed = self.irel_op(b, rv.b) || changed;
                } else if rv.kind == ir::RV_INTRINSIC && (ir::is_check(rv.c) || rv.c == ir::IN_CHUNK) {
                    for k in 0..rv.b {
                        changed = self.irel_op(b, b.oper_arg((rv.a + k) as usize)) || changed;
                    }
                }
            }
        }
        let mut any = false;
        let mut exp = false;
        for l in 0..nl {
            if !self.irel[l] {
                self.iw.set(l, 0);
            } else if self.iw[l] != 0 {
                any = true;
                exp = exp || self.exposed[l];
            }
        }
        if !any {
            return false;
        }
        // Phase 4: build statement relevance mask (`srel`) and per-block terminator kill lists (`tkill`) for the fixpoint.
        self.srel.clear();
        self.srel.resize_default(b.stmts_len());
        for i in 0..b.stmts_len() {
            let st = b.stmt(i as u32);
            let mut r = false;
            if st.kind == ir::ST_STORAGE_DEAD {
                r = self.iw[st.a as usize] != 0 || self.cmpt[st.a as usize];
            } else if st.kind == ir::ST_ASSIGN {
                let e = stmt_effect(b, &st);
                let p = b.place(st.place);
                if e.kind == EF_ASM || exp && e.kind == EF_PTR {
                    r = true;
                } else if p.proj_len == 0 {
                    r = self.iw[p.base as usize] != 0 || self.cmpt[p.base as usize];
                } else {
                    r = exp && b.place_has_deref(st.place);
                }
            }
            self.srel.set(i, r);
        }
        self.tk_start.clear();
        self.tkill.clear();
        for blk in 0..b.blocks_len() {
            self.tk_start.push(self.tkill.len() as u32);
            if self.seen[blk] == 0 {
                continue;
            }
            let t = b.block(blk as u32).term;
            if t.kind != ir::TM_CALL && t.kind != ir::TM_DROP {
                continue;
            }
            if exp && term_effect(self.p(), b, &t).kind != EF_NONE {
                for k in 0..self.explist.len() {
                    if self.iw[self.explist[k] as usize] != 0 {
                        self.tkill.push(self.explist[k]);
                    }
                }
            }
            if t.kind == ir::TM_CALL && t.intr == ir::CI_NONE {
                for k in 0..t.args_len {
                    let opid = b.oper_arg((t.args_start + k) as usize);
                    let l = self.op_local(b, opid);
                    if l != ir::IR_NONE && self.iw[l as usize] != 0 {
                        let y = da.type_at(b.operand(opid).ty);
                        if y.kind == TypeKind::TYPE_REFERENCE && y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 {
                            self.tkill.push(l);
                        }
                    }
                }
            }
            if t.kind == ir::TM_CALL {
                for k in 0..t.dests_len {
                    let p = b.place(b.dest_arg((t.dests_start + k) as usize));
                    if p.proj_len == 0 && self.iw[p.base as usize] != 0 {
                        self.tkill.push(p.base);
                    }
                }
            }
        }
        self.tk_start.push(self.tkill.len() as u32);
        return true;
    }

    pub(package) const fn const_ge2(self: &Self, b: &ir::CoreBody, opid: u32) bool {
        let op = b.operand(opid);
        if op.kind != ir::OP_CONST {
            return false;
        }
        let c = b.constant(op.data);
        if c.kind != ir::CK_INT {
            return false;
        }
        let m = pick(c.item.node != NODE_NONE, c.item.module, b.module);
        let mut v: i64 = 0;
        return c.int_value(&self.p().modules.at(m as usize).source, &mut v) && v >= 2;
    }

    pub(package) fn fixed_len(self: &Self, b: &ir::CoreBody, opid: u32) bool {
        let l0 = self.op_local(b, opid);
        let mut rv = ir::rv(0, 0, 0, 0, TYPE_NONE);
        if l0 == ir::IR_NONE || !self.def1_rv(b, l0, &mut rv) || rv.kind != ir::RV_LEN {
            return false;
        }
        let ty = b.place(rv.a).ty;
        if ty == TYPE_NONE {
            return false;
        }
        let y = self.p().module_ast_const(b.module).type_at(ty);
        return y.kind == TypeKind::TYPE_ARRAY && !y.arr_sym();
    }

    pub(package) fn len_read(self: &Self, b: &ir::CoreBody, opid: u32) bool {
        let l0 = self.op_local(b, opid);
        let mut rv = ir::rv(0, 0, 0, 0, TYPE_NONE);
        if l0 == ir::IR_NONE || !self.def1_rv(b, l0, &mut rv) {
            return false;
        }
        return rv.kind == ir::RV_LEN || rv.kind == ir::RV_USE && field_read(b, rv.a);
    }

    const fn irel_op(self: &mut Self, b: &ir::CoreBody, opid: u32) bool {
        if opid == ir::IR_NONE {
            return false;
        }
        let l = self.op_local(b, opid);
        if l == ir::IR_NONE || self.irel[l as usize] || self.iw[l as usize] == 0 {
            return false;
        }
        self.irel.set(l as usize, true);
        return true;
    }

    fn irvalue(self: &mut Self, b: &ir::CoreBody, rv: &ir::Rvalue, l: u32) IFact {
        let w = self.iw[l as usize] as u32;
        let sg = self.isg[l as usize];
        let top = itop(w, sg);
        let mut aw: u32 = 0;
        let mut asg = false;
        if rv.kind == ir::RV_USE {
            let f = self.ival(b, rv.a, &mut aw, &mut asg);
            if aw == w && asg == sg {
                return f;
            }
            if aw != 0 && b.operand(rv.a).kind == ir::OP_CONST && iexact(&f) {
                return icast(&f, aw, w, sg);
            }
            return top;
        }
        if rv.kind == ir::RV_CAST {
            if rv.b != ir::CAST_NUMERIC as u32 {
                return top;
            }
            let f = self.ival(b, rv.a, &mut aw, &mut asg);
            if aw == 0 {
                return top;
            }
            return icast(&f, aw, w, sg);
        }
        if rv.kind == ir::RV_LEN {
            let da = self.p().module_ast_const(b.module);
            let ty = b.place(rv.a).ty;
            if ty != TYPE_NONE {
                let y = *da.type_at(ty);
                if y.kind == TypeKind::TYPE_ARRAY && !y.arr_sym() && y.as_data.arr.len >= 0 {
                    return iconst(zk(y.as_data.arr.len, false), w);
                }
            }
            return top;
        }
        if rv.kind == ir::RV_BINARY {
            let a = self.ival(b, rv.a, &mut aw, &mut asg);
            let mut bw: u32 = 0;
            let mut bsg = false;
            let c = self.ival(b, rv.b, &mut bw, &mut bsg);
            if aw == 0 || bw == 0 {
                return top;
            }
            return ibinary(norm_op(rv.c), &a, &c, aw, w, sg);
        }
        if rv.kind == ir::RV_INTRINSIC && (rv.c == ir::IN_BOUNDS || rv.c == ir::IN_BOUNDS_PROVEN || rv.c == ir::IN_BOUNDS_GROUP || rv.c == ir::IN_BOUNDS_GROUP_PROVEN) {
            let iop = b.oper_arg(rv.a as usize);
            let mut f = self.ival(b, iop, &mut aw, &mut asg);
            let mut lw: u32 = 0;
            let mut lsg = false;
            let lf = self.ival(b, b.oper_arg((rv.a + 1) as usize), &mut lw, &mut lsg);
            if aw != w || asg || lw == 0 {
                return top;
            }
            let mut cap = fhi(&lf);
            let mut ok = true;
            if rv.c == ir::IN_BOUNDS_GROUP || rv.c == ir::IN_BOUNDS_GROUP_PROVEN {
                let mut gw: u32 = 0;
                let mut gsg = false;
                let gf = self.ival(b, b.oper_arg((rv.a + 2) as usize), &mut gw, &mut gsg);
                cap = zadd(cap, zneg(flo(&gf)), &mut ok);
            }
            cap = zadd(cap, zk(1, true), &mut ok);
            if ok && zlt(cap, fhi(&f)) {
                let lo = flo(&f);
                if !iset(&mut f, lo, cap) {
                    return f;
                }
            }
            let il = self.op_local(b, iop);
            if il != ir::IR_NONE && self.iw[il as usize] as u32 == w {
                self.iput(il, f);
            }
            return f;
        }
        if rv.kind == ir::RV_INTRINSIC && rv.c == ir::IN_CHUNK {
            let f = self.ival(b, b.oper_arg(rv.a as usize), &mut aw, &mut asg);
            let mut ew: u32 = 0;
            let mut esg = false;
            let ef = self.ival(b, b.oper_arg((rv.a + 1) as usize), &mut ew, &mut esg);
            if aw != w || ew != w {
                return top;
            }
            let mut ok = true;
            let lo = zadd(flo(&f), zk(1, false), &mut ok);
            let mut r = top;
            if ok && iset(&mut r, lo, fhi(&ef)) {
                return r;
            }
            return top;
        }
        return top;
    }

    /// Solve intraprocedural integer facts (`IFact`) for `b` via widened RPO fixpoint plus one narrowing pass.
    pub(package) fn solve(self: &mut Self, b: &ir::CoreBody) {
        let nb = b.blocks_len();
        let sl = self.rpo.len() != 0 && self.islice(b);
        if !sl {
            return;
        }
        self.ent.clear();
        self.ent_start.clear();
        self.ent_start.resize_default(nb);
        self.ent_len.clear();
        self.ent_len.resize_default(nb);
        self.ent_set.clear();
        self.ent_set.resize_default(nb);
        self.dirty.clear();
        self.dirty.resize_default(nb);
        self.nwide.clear();
        self.nwide.resize_default(nb);
        self.ion = true;
        let e0 = self.rpo[0] as usize;
        self.ent_set.set(e0, true);
        self.dirty.set(e0, true);
        let mut visits: usize = 0;
        let cap = 8 * self.rpo.len() + 64;
        let mut changed = true;
        while changed {
            changed = false;
            for bi in 0..self.rpo.len() {
                let blk = self.rpo[bi];
                if !self.dirty[blk as usize] {
                    continue;
                }
                self.dirty.set(blk as usize, false);
                changed = true;
                visits += 1;
                if visits > cap || self.ent.len() > IPOOL_MAX {
                    self.ilimited = true;
                    self.ent_set.clear();
                    self.ent_set.resize_default(nb);
                    return;
                }
                self.visit(b, blk, false);
            }
        }

        self.nar.clear();
        self.nar_start.clear();
        self.nar_start.resize_default(nb);
        self.nar_len.clear();
        self.nar_len.resize_default(nb);
        self.nar_set.clear();
        self.nar_set.resize_default(nb);
        self.nar_set.set(e0, true);
        for bi in 0..self.rpo.len() {
            let blk = self.rpo[bi];
            if self.ent_set[blk as usize] {
                self.visit(b, blk, true);
            }
        }
        if self.nar.len() <= IPOOL_MAX {
            for bi in 0..self.rpo.len() {
                let blk = self.rpo[bi] as usize;
                if self.nar_set[blk] && self.ent_set[blk] {
                    self.ent_start.set(blk, self.ent.len() as u32);
                    let s0 = self.nar_start[blk] as usize;
                    for i in s0..s0 + self.nar_len[blk] as usize {
                        let x = self.nar[i];
                        self.ent.push(x);
                    }
                    self.ent_len.set(blk, self.nar_len[blk]);
                }
            }
        }
    }

    fn visit(self: &mut Self, b: &ir::CoreBody, blk: u32, narrow: bool) {
        self.iload(b.locals_len(), blk);
        let bb = b.block(blk);
        for si in 0..bb.stmt_len {
            self.istep(b, (bb.stmt_start + si) as usize);
        }
        let t = bb.term;
        self.iterm(blk);
        self.jbuf.clear();
        self.live.sort();
        for i in 0..self.live.len() {
            let l = self.live[i];
            if i > 0 && self.live[i - 1] == l {
                continue;
            }
            let f = self.cur[l as usize];
            if iis_top(&f, self.iw[l as usize], self.isg[l as usize]) {
                continue;
            }
            if self.jbuf.len() >= IWIDTH_MAX {
                self.ilimited = true;
                break;
            }
            self.jbuf.push(IEnt { f: f, l: l });
        }
        let mut cmp = ir::IR_NONE;
        let mut tval: u64 = 0;
        if t.kind == ir::TM_SWITCH && t.sw_len == 1 || t.kind == ir::TM_ASSERT {
            let cl = self.op_local(b, t.a);
            for i in 0..self.cmps.len() {
                if self.cmps[i].t == cl && cl != ir::IR_NONE {
                    cmp = i as u32;
                }
            }
            if t.kind == ir::TM_SWITCH {
                tval = b.switch_pair(t.sw_start as usize) >> 32;
            }
        }
        for i in 0..self.succ_count(b, blk as usize) {
            let s = self.succ_at(b, blk as usize, i);
            self.ebuf.clear();
            for k in 0..self.jbuf.len() {
                let x = self.jbuf[k];
                self.ebuf.push(x);
            }
            if cmp != ir::IR_NONE && (tval == 0 || tval == 1) {
                let holds = if t.kind == ir::TM_ASSERT {
                    true
                } else {
                    i == 0 == (tval == 1)
                };
                if !self.refine(b, self.cmps[cmp as usize], holds) {
                    continue;
                }
            }
            self.join_into(s, blk, narrow);
        }
    }

    fn refine(self: &mut Self, b: &ir::CoreBody, c: CmpRec, holds: bool) bool {
        let mut aw: u32 = 0;
        let mut asg = false;
        let mut bw: u32 = 0;
        let mut bsg = false;
        let mut fa = self.ival(b, c.a, &mut aw, &mut asg);
        let mut fb = self.ival(b, c.b, &mut bw, &mut bsg);
        if aw == 0 || bw == 0 {
            return true;
        }
        let mut op = c.op;
        let mut swap = false;
        if op == tt::TokenType::GreaterThan as u8 {
            op = tt::TokenType::LessThan as u8;
            swap = true;
        } else if op == tt::TokenType::GreaterThanEqual as u8 {
            op = tt::TokenType::LessThanEqual as u8;
            swap = true;
        }
        if op == tt::TokenType::EqualEqual as u8 || op == tt::TokenType::BangEqual as u8 {
            if op == tt::TokenType::EqualEqual as u8 != holds {
                return true;
            }
            let lo = if zlt(flo(&fa), flo(&fb)) {
                flo(&fb)
            } else {
                flo(&fa)
            };
            let hi = if zlt(fhi(&fa), fhi(&fb)) {
                fhi(&fa)
            } else {
                fhi(&fb)
            };
            if !iset(&mut fa, lo, hi) || !iset(&mut fb, lo, hi) {
                return false;
            }
        } else {
            let mut x = fa;
            let mut y = fb;
            if swap {
                x = fb;
                y = fa;
            }
            let mut strict = op == tt::TokenType::LessThan as u8;
            if !holds {
                let t = x;
                x = y;
                y = t;
                strict = !strict;
            }
            let mut ok = true;
            let d = if strict {
                zk(1, false)
            } else {
                zk(0, false)
            };
            let xhi = zadd(fhi(&y), zneg(d), &mut ok);
            let ylo = zadd(flo(&x), d, &mut ok);
            if !ok {
                return true;
            }
            if zlt(xhi, fhi(&x)) {
                let lo = flo(&x);
                if !iset(&mut x, lo, xhi) {
                    return false;
                }
            }
            if zlt(flo(&y), ylo) {
                let hi = fhi(&y);
                if !iset(&mut y, ylo, hi) {
                    return false;
                }
            }
            if !holds {
                let t = x;
                x = y;
                y = t;
            }
            if swap {
                fa = y;
                fb = x;
            } else {
                fa = x;
                fb = y;
            }
        }
        self.ebuf_put(b, c.a, fa);
        self.ebuf_put(b, c.b, fb);
        return true;
    }

    fn ebuf_put(self: &mut Self, b: &ir::CoreBody, opid: u32, f: IFact) {
        let l = self.op_local(b, opid);
        if l == ir::IR_NONE || self.iw[l as usize] == 0 {
            return;
        }
        let mut i: usize = 0;
        while i < self.ebuf.len() && self.ebuf[i].l < l {
            i += 1;
        }
        if i < self.ebuf.len() && self.ebuf[i].l == l {
            self.ebuf[i].f = f;
            return;
        }
        if self.ebuf.len() >= IWIDTH_MAX {
            self.ilimited = true;
            return;
        }
        self.ebuf.insert(i, IEnt { f: f, l: l });
    }

    fn join_into(self: &mut Self, s: u32, from: u32, narrow: bool) {
        let su = s as usize;
        if narrow {
            if !self.nar_set[su] {
                self.nar_set.set(su, true);
                self.nar_start.set(su, self.nar.len() as u32);
                for k in 0..self.ebuf.len() {
                    let x = self.ebuf[k];
                    self.nar.push(x);
                }
                self.nar_len.set(su, self.ebuf.len() as u32);
                return;
            }
            let s0 = self.nar_start[su] as usize;
            let n0 = self.nar_len[su] as usize;
            let st = self.nar.len();
            self.merge(true, s0, n0, false);
            self.nar_start.set(su, st as u32);
            self.nar_len.set(su, (self.nar.len() - st) as u32);
            return;
        }
        if !self.ent_set[su] {
            self.ent_set.set(su, true);
            self.ent_start.set(su, self.ent.len() as u32);
            for k in 0..self.ebuf.len() {
                let x = self.ebuf[k];
                self.ent.push(x);
            }
            self.ent_len.set(su, self.ebuf.len() as u32);
            self.dirty.set(su, true);
            return;
        }
        let s0 = self.ent_start[su] as usize;
        let n0 = self.ent_len[su] as usize;
        let back = self.rpo_of[from as usize] >= self.rpo_of[su];
        let mut widen = false;
        if back && self.nwide[su] >= 2 {
            widen = true;
        }
        let st = self.ent.len();
        self.merge(false, s0, n0, widen);
        let n1 = self.ent.len() - st;
        let mut same = n1 == n0;
        if same {
            for k in 0..n0 {
                let x = self.ent[s0 + k];
                let y = self.ent[st + k];
                if x.l != y.l || !ieq(&x.f, &y.f) {
                    same = false;
                    break;
                }
            }
        }
        if same {
            self.ent.truncate(st);
            return;
        }
        if back && self.nwide[su] < 2 {
            self.nwide.set(su, self.nwide[su] + 1);
        }
        self.ent_start.set(su, st as u32);
        self.ent_len.set(su, n1 as u32);
        self.dirty.set(su, true);
    }

    fn merge(self: &mut Self, nar: bool, s0: usize, n0: usize, widen: bool) {
        let mut i: usize = 0;
        let mut j: usize = 0;
        while i < n0 && j < self.ebuf.len() {
            let x = if nar {
                self.nar[s0 + i]
            } else {
                self.ent[s0 + i]
            };
            let y = self.ebuf[j];
            if x.l < y.l {
                i += 1;
                continue;
            }
            if y.l < x.l {
                j += 1;
                continue;
            }
            let w = self.iw[x.l as usize] as u32;
            let sg = self.isg[x.l as usize];
            let mut f = ijoin(&x.f, &y.f);
            if widen {
                if zlt(flo(&f), flo(&x.f)) {
                    let hi = fhi(&f);
                    let _ = iset(&mut f, tmin(w, sg), hi);
                    f.wid = true;
                }
                if zlt(fhi(&x.f), fhi(&f)) {
                    let lo = flo(&f);
                    let _ = iset(&mut f, lo, tmax(w, sg));
                    f.wid = true;
                }
            }
            if !iis_top(&f, w, sg) {
                if nar {
                    self.nar.push(IEnt { f: f, l: x.l });
                } else {
                    self.ent.push(IEnt { f: f, l: x.l });
                }
            }
            i += 1;
            j += 1;
        }
    }
}

/// Return true if writes to place `p1`'s subtree may alias `p2` (caller ensures shared root);
/// distinct struct fields or distinct constant indices prove disjointness.
pub(package) const fn places_overlap(b: &ir::CoreBody, p1: u32, p2: u32) bool {
    let a = b.place(p1);
    let c = b.place(p2);
    let n = a.proj_len.min(c.proj_len);
    for i in 0..n {
        let x = b.proj(a.proj_start + i);
        let y = b.proj(c.proj_start + i);
        if x.kind != y.kind {
            return true;
        }
        if x.kind == ir::PJ_FIELD && (x.data == ir::PJ_UNION_FIELD || y.data == ir::PJ_UNION_FIELD) {
            return true;
        }
        if x.kind == ir::PJ_FIELD && ir::fields_differ(&x, &y) {
            return false;
        }
        if x.kind == ir::PJ_INDEX_CONST && x.data != y.data {
            return false;
        }
    }
    return true;
}

const fn rp_base(b: &ir::CoreBody, pl: u32) u32 {
    return b.place(pl).base;
}

const fn field_read(b: &ir::CoreBody, opid: u32) bool {
    let op = b.operand(opid);
    if op.kind == ir::OP_CONST {
        return false;
    }
    let p = b.place(op.data);
    return p.proj_len != 0 && b.proj(p.proj_start + p.proj_len - 1).kind == ir::PJ_FIELD;
}

pub(package) const fn norm_op(c: u8) u8 {
    let t = c as tt::TokenType;
    let r = switch t {
        PlusEqual => tt::TokenType::Plus,
        MinusEqual => tt::TokenType::Minus,
        StarEqual => tt::TokenType::Star,
        SlashEqual => tt::TokenType::Slash,
        PercentEqual => tt::TokenType::Percent,
        AmpersandEqual => tt::TokenType::Ampersand,
        PipeEqual => tt::TokenType::Pipe,
        CaretEqual => tt::TokenType::Caret,
        LeftShiftEqual => tt::TokenType::LeftShift,
        RightShiftEqual => tt::TokenType::RightShift,
        _ => t,
    };
    return r as u8;
}

const fn icast(f: &IFact, fw: u32, w: u32, sg: bool) IFact {
    let mut r = itop(w, sg);
    let a = flo(f);
    let c = fhi(f);
    if zle(tmin(w, sg), a) && zle(c, tmax(w, sg)) {
        let _ = iset(&mut r, a, c);
        r.st = f.st;
        r.ph = f.ph;
        r.wid = f.wid;
    } else {
        r.st = f.st;
        r.ph = f.ph;
        wrap_stride(&mut r, w);
    }
    let keep = wmask(fw.min(w));
    r.kz = f.kz & keep;
    r.ko = f.ko & keep;
    if w > fw && !f.ln {
        r.kz |= wmask(w) & ~wmask(fw);
    }
    exact_bits(&mut r, w);
    return r;
}

const fn ibinary(op: u8, a: &IFact, b: &IFact, aw: u32, w: u32, sg: bool) IFact {
    let t = op as tt::TokenType;
    let mut r = itop(w, sg);
    let mut ok = true;
    if t == tt::TokenType::Plus || t == tt::TokenType::Minus {
        let neg = t == tt::TokenType::Minus;
        let lo = if neg {
            zadd(flo(a), zneg(fhi(b)), &mut ok)
        } else {
            zadd(flo(a), flo(b), &mut ok)
        };
        let hi = if neg {
            zadd(fhi(a), zneg(flo(b)), &mut ok)
        } else {
            zadd(fhi(a), fhi(b), &mut ok)
        };
        let kb = add_bits(a, b, neg, w);
        r.kz = kb.kz;
        r.ko = kb.ko;
        add_stride(&mut r, a, b, neg);
        ifit(&mut r, lo, hi, ok, w, sg);
    } else if t == tt::TokenType::Star {
        let p1 = zmul(flo(a), flo(b), &mut ok);
        let p2 = zmul(flo(a), fhi(b), &mut ok);
        let p3 = zmul(fhi(a), flo(b), &mut ok);
        let p4 = zmul(fhi(a), fhi(b), &mut ok);
        let mut lo = p1;
        let mut hi = p1;
        if zlt(p2, lo) {
            lo = p2;
        }
        if zlt(hi, p2) {
            hi = p2;
        }
        if zlt(p3, lo) {
            lo = p3;
        }
        if zlt(hi, p3) {
            hi = p3;
        }
        if zlt(p4, lo) {
            lo = p4;
        }
        if zlt(hi, p4) {
            hi = p4;
        }
        let kt = known_low(a, w).min(known_low(b, w));
        if kt > 0 {
            let v = a.ko.wrapping_mul(b.ko) & wmask(kt);
            r.kz = ~v & wmask(kt);
            r.ko = v;
        }
        let mut ce = a;
        let mut sv = b;
        if iexact(b) {
            ce = b;
            sv = a;
        }
        if iexact(ce) && !iexact(sv) && sv.st > 1 {
            let (m, o1) = sv.st.overflowing_mul(ce.lo);
            if !o1 && m > 1 && m <= 0x4000000000000000u64 {
                let mut ok2 = true;
                let ph = zmul(zk(sv.ph, false), flo(ce), &mut ok2);
                if ok2 {
                    r.st = m;
                    r.ph = zres(ph, m);
                }
            }
        }
        ifit(&mut r, lo, hi, ok, w, sg);
    } else if t == tt::TokenType::Slash {
        if !a.ln && !b.ln && !(b.lo == 0) {
            let _ = iset(&mut r, zk(a.lo / b.hi, false), zk(a.hi / b.lo, false));
        }
    } else if t == tt::TokenType::Percent {
        if !a.ln && !b.ln && b.lo > 0 {
            let mut hi = b.hi - 1;
            if a.hi < hi {
                hi = a.hi;
            }
            let mut lo: u64 = 0;
            if a.hi < b.lo {
                lo = a.lo;
            }
            let _ = iset(&mut r, zk(lo, false), zk(hi, false));
            if iexact(b) && b.lo.is_power_of_two() {
                let m = b.lo - 1;
                r.kz = a.kz & m | wmask(w) & ~m;
                r.ko = a.ko & m;
            }
        }
    } else if t == tt::TokenType::Ampersand || t == tt::TokenType::Pipe || t == tt::TokenType::Caret {
        if t == tt::TokenType::Ampersand {
            r.kz = (a.kz | b.kz) & wmask(w);
            r.ko = a.ko & b.ko;
            if !a.ln && !b.ln {
                let _ = iset(&mut r, zk(0, false), zk(a.hi.min(b.hi), false));
            } else if !a.ln {
                let _ = iset(&mut r, zk(0, false), zk(a.hi, false));
            } else if !b.ln {
                let _ = iset(&mut r, zk(0, false), zk(b.hi, false));
            }
        } else {
            if t == tt::TokenType::Pipe {
                r.ko = a.ko | b.ko;
                r.kz = a.kz & b.kz;
            } else {
                r.ko = a.ko & b.kz | a.kz & b.ko;
                r.kz = a.kz & b.kz | a.ko & b.ko;
            }
            if !a.ln && !b.ln {
                let top = a.hi.max(b.hi);
                let bits = 64 - top.leading_zeros() as u32;
                let _ = iset(&mut r, zk(0, false), zk(wmask(bits), false));
            }
        }
    } else if t == tt::TokenType::LeftShift || t == tt::TokenType::RightShift {
        if !iexact(b) || b.ln || b.lo >= aw as u64 {
            return r;
        }
        let k = b.lo as u32;
        if t == tt::TokenType::LeftShift {
            let p = zk(1u64 << k as u64, false);
            let lo = zmul(flo(a), p, &mut ok);
            let hi = zmul(fhi(a), p, &mut ok);
            r.kz = (a.kz << k as u64 | wmask(k)) & wmask(w);
            r.ko = a.ko << k as u64 & wmask(w);
            if !iexact(a) && a.st > 1 {
                let (m, o1) = a.st.overflowing_mul(1u64 << k as u64);
                if !o1 && m <= 0x4000000000000000u64 {
                    r.st = m;
                    r.ph = (a.ph << k as u64) % m;
                }
            }
            ifit(&mut r, lo, hi, ok, w, sg);
        } else if !a.ln {
            let _ = iset(&mut r, zk(a.lo >> k as u64, false), zk(a.hi >> k as u64, false));
            r.kz = (a.kz & wmask(aw)) >> k as u64 | wmask(w) & ~wmask(aw - k);
            r.ko = (a.ko & wmask(aw)) >> k as u64;
        }
    } else {
        return r;
    }
    exact_bits(&mut r, w);
    return r;
}
