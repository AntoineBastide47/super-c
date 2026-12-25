// The target layout service: one pure implementation of size, alignment, field
// offsets, and enum shape for every stage (constant evaluation today, C planning later). Layout is a
// function of the type, the declaration attributes, and the TARGET data record -- never of host
// `sizeof`. Results for concrete env-free types cache per (module, type); an active-query mark turns
// a recursive by-value cycle into a clean not-layoutable answer instead of a runaway.
import ast::ast as *;
import module::loader as loader;
import ir::interp as iri;
import target::table as tgt;
import std::spec::arith as arith;

/// Immutable target data. Every supported target currently shares the flat C data model except for
/// pointer width; new axes (endianness, aggregate rules) join here, not at call sites.
pub(package) struct Target {
    pub(package) ptr: u64, // pointer size == alignment
}

/// The target record for a package's instruction set (a `target::table::ISAS` index; -1, unknown,
/// lays out as 64-bit).
pub(package) const fn target_for(arch: i32) Target {
    return Target { ptr: tgt::isa(arch).ptr_bytes };
}

pub(package) struct Layout {
    pub(package) ok: bool,
    pub(package) size: u64,
    pub(package) align: u64,
    /// A failure because a generic parameter had no binding in the env: the query was asked
    /// under an incomplete substitution, as opposed to a type no env can lay out.
    pub(package) unbound: bool,
    /// A failure because the size exceeds the target's `isize::MAX`: no object can be that large.
    pub(package) big: bool,
}

/// One substitution frame for generic-parameter layout: parameter decls of `pmod` bound to argument
/// types of `argm`. A lookup that misses this frame continues at `parent`; a bound argument is read
/// under `penv`, the env it was written in (the emitter's substitution stack hides a binding's own
/// group from its payload, so the two chains can differ).
pub(package) struct LayoutEnv {
    pub(package) parent: *const LayoutEnv,
    pub(package) penv: *const LayoutEnv,
    pub(package) pmod: ModuleId,
    pub(package) params: [NodeId; 8],
    pub(package) argm: ModuleId,
    pub(package) args: [TypeId; 8],
    pub(package) n: u8,
}

struct LayoutAcc {
    pub(package) size: u64,
    pub(package) align: u64,
    pub(package) packed: bool,
    pub(package) is_union: bool,
    pub(package) unbound: bool, // set by `ordered` on a failing member (see Layout.unbound)
    pub(package) big: bool, // set by `ordered` on a member too large, or `acc_members` on a sum past u64 (see Layout.big)
}

/// A payload-carrying enum's C shape: `{ tag; union payload; }`, with a one-byte tag when
/// `Ast::enum_tag_is_byte` holds and a 4-byte C enum tag otherwise. A niche enum (`niche`) is
/// `{ union payload; }`: no tag, the payload at offset 0.
pub(package) struct EnumLayout {
    pub(package) unbound: bool, // see Layout.unbound
    pub(package) ok: bool,
    pub(package) payload_off: u64, // tag sits at 0
    pub(package) size: u64,
    pub(package) align: u64,
    pub(package) niche: bool,
}

// The niche of a payload enum of `Ast::niche_shape`: its `some` variant's payload keeps the
// discriminant, and one value no payload holds of a word of the payload (`niche_word`) is `none`. Every
// stage that lays out, reads or writes an enum (this service, the C emitter, the LIR lowering) decides it
// the same way.
/// No niche: the enum keeps its tag.
pub(package) const NK_NONE: u8 = 0;
/// The payload is a reference: never null.
pub(package) const NK_REF: u8 = 1;
/// The payload is a std `Box` of a value that is not `dyn`: its pointer is null only when it owns
/// nothing (a `zeroed` seed or a box freed in place), and such a value reads as `none`.
pub(package) const NK_BOX: u8 = 2;
/// The payload is a `bool`: its byte is 0 or 1, and 2 is `none`.
pub(package) const NK_BOOL: u8 = 3;
/// The payload is a payload-less enum of implicit discriminants 0 to n - 1 that no C code reads, n below
/// its integer's range: n is `none`.
pub(package) const NK_ENUM: u8 = 4;
/// The payload is a `str`, a `[]T` or a `[]mut T`: no view is `usize::MAX` elements long, and that
/// length is `none`.
pub(package) const NK_VIEW: u8 = 5;
/// The payload is an integer pattern type (`u32 is 1..`) with a value outside its range (`pat_free`):
/// that value is `none`. NK_IRANGE for a signed integer, whose `none` is sign-extended.
pub(package) const NK_RANGE: u8 = 6;
pub(package) const NK_IRANGE: u8 = 7;
/// The payload is a variant pattern type (`Shape is Circle(..)`) of an enum with a tag: its value's tag
/// is always the variant's, so another variant's tag is `none` (`variant_none`). NK_TAG for an enum
/// with payloads (its tag member), NK_DISC for one without (the value itself).
pub(package) const NK_TAG: u8 = 8;
pub(package) const NK_DISC: u8 = 9;
/// The payload is a variant pattern type of a niche enum (`Option<&T> is Some(_)`): the enum's niche
/// word never holds its `none` (the `some` variant) or always does (the other one), so that value, or
/// that value with its lowest bit flipped, is `none`. `Niche.pm`, `pt`: the payload's type.
pub(package) const NK_NEST: u8 = 10;

/// The declarations whose values keep a niche (`niche_kind`): the prelude `Box`, `Slice`, `SliceMut`
/// and `str`.
pub(package) struct NicheDecls {
    pub(package) boxd: loader::LookupHit,
    pub(package) slice: loader::LookupHit,
    pub(package) slice_mut: loader::LookupHit,
    pub(package) strd: loader::LookupHit,
}

extend NicheDecls as Copy {}

/// `NicheDecls` of package `p`.
pub(package) fn niche_decls(p: &loader::Package) NicheDecls {
    return NicheDecls {
        boxd: p.prelude_lookup("Box", true),
        slice: p.prelude_lookup("Slice", true),
        slice_mut: p.prelude_lookup("SliceMut", true),
        strd: p.prelude_lookup("str", true),
    };
}

// Whether declaration `(m, n)` is `h`.
const fn is_decl(h: loader::LookupHit, m: ModuleId, n: NodeId) bool {
    return h.node != NODE_NONE && h.mid == m && h.node == n;
}

/// The niche kind of a payload of concrete type `t` of `a` in package `p`. For NK_BOX the caller checks,
/// under its own substitution, that the box's value is not `dyn`.
/// `niche_kind` for a reader whose substitution folds a range pattern's const parameter bounds
/// (`usize is 0..N`): such a type's kind is its range kind, and the folded niche (`range_niche`) may be
/// none.
pub(package) fn niche_kind_of(p: &loader::Package, a: &Ast, d: NicheDecls, t: TypeId) u8 {
    let y = *a.type_at(t);
    if y.kind == TypeKind::TYPE_BUILTIN && y.has_pat() && !a.type_concrete(y.pat()) {
        return if bt_is_unsigned(y.builtin()) {
            NK_RANGE
        } else {
            NK_IRANGE
        };
    }
    return niche_kind(p, a, d, t);
}

/// The niche of integer type `bt` limited to `lo..=hi` (each end open unless `has_lo`, `has_hi`):
/// the value `range_free` finds, NO_NICHE when the range leaves none.
pub(package) const fn range_niche(p: &loader::Package, bt: BuiltinType, lo: i128, hi: i128, has_lo: bool, has_hi: bool) Niche {
    let ptr32 = target_for(p.arch).ptr == 4;
    let mut v = i128::zero();
    if !range_free(lo, hi, has_lo, has_hi, bt, ptr32, &mut v) {
        return NO_NICHE;
    }
    return Niche {
        kind: pick(bt_is_unsigned(bt), NK_RANGE, NK_IRANGE),
        off: 0,
        bytes: bt_int_width(bt, ptr32) / 8,
        none: v.limb(0),
    };
}

pub(package) fn niche_kind(p: &loader::Package, a: &Ast, d: NicheDecls, t: TypeId) u8 {
    let y = *a.type_at(t);
    if y.kind == TypeKind::TYPE_REFERENCE {
        return NK_REF;
    }
    if y.kind == TypeKind::TYPE_BUILTIN {
        let bt = y.builtin();
        let mut v = i128::zero();
        if y.has_pat() && pat_free(a, y.pat(), bt, target_for(p.arch).ptr == 4, &mut v) {
            return if bt_is_unsigned(bt) {
                NK_RANGE
            } else {
                NK_IRANGE
            };
        }
        return if bt == BuiltinType::BT_BOOL {
            NK_BOOL
        } else {
            NK_NONE
        };
    }
    if y.kind == TypeKind::TYPE_ENUM {
        let ea = p.module_ast_const(y.module);
        let dn = y.as_data.decl;
        let n = ea.ext(dn).aggregate.members.len as u64;
        if ea.enum_has_payload(dn) || ea.enum_explicit(dn) || c_enum(p, y.module, dn) {
            return NK_NONE;
        }
        let w = (ea.enum_int(dn) & ~ENUM_INT_SIGNED) as u64;
        return if w >= 8 || n < 1u64 << 8 * w {
            NK_ENUM
        } else {
            NK_NONE
        };
    }
    if y.kind == TypeKind::TYPE_STRUCT {
        return if is_decl(d.strd, y.module, y.as_data.decl) {
            NK_VIEW
        } else {
            NK_NONE
        };
    }
    if y.kind != TypeKind::TYPE_INSTANCE {
        return NK_NONE;
    }
    let it = *a.instance(y.as_data.inst);
    if is_decl(d.strd, it.module, it.decl) || is_decl(d.slice, it.module, it.decl) || is_decl(
        d.slice_mut,
        it.module,
        it.decl,
    ) {
        return NK_VIEW;
    }
    if !is_decl(d.boxd, it.module, it.decl) || it.n == 0 {
        return NK_NONE;
    }
    return NK_BOX;
}

/// A niche enum's niche (`niche_kind`): its kind, and the word of the payload that keeps the
/// discriminant, its offset and size in bytes and the value of it that is `none` (every other value is
/// `some`).
pub(package) struct Niche {
    pub(package) kind: u8,
    pub(package) off: u32,
    pub(package) bytes: u32,
    pub(package) none: u64,
    // NK_NEST: the payload's type and its pool, whose own niche word this one is.
    pub(package) pm: ModuleId,
    pub(package) pt: TypeId,
}

extend Niche as Copy {}

/// No niche: the enum keeps its tag.
pub(package) const NO_NICHE: Niche = Niche { kind: NK_NONE, off: 0, bytes: 0, none: 0 };

/// The niche of kind `k` (`niche_kind`) of a payload of concrete type `t` of `a` in package `p`.
pub(package) fn niche_of(p: &loader::Package, a: &Ast, k: u8, t: TypeId) Niche {
    let ptr = target_for(p.arch).ptr as u32;
    if k == NK_BOOL {
        return Niche { kind: k, off: 0, bytes: 1, none: 2 };
    }
    if k == NK_ENUM {
        let y = *a.type_at(t);
        let ea = p.module_ast_const(y.module);
        let dn = y.as_data.decl;
        return Niche {
            kind: k,
            off: 0,
            bytes: ea.enum_int(dn) & ~ENUM_INT_SIGNED,
            none: ea.ext(dn).aggregate.members.len,
        };
    }
    if k == NK_VIEW {
        return Niche { kind: k, off: ptr, bytes: ptr, none: ~0u64 >> (64 - 8 * ptr) as u64 };
    }
    if k == NK_RANGE || k == NK_IRANGE {
        let y = *a.type_at(t);
        let (mut lo, mut hi, mut has_lo, mut has_hi) = (i128::zero(), i128::zero(), false, false);
        let _ = pat_range(a, y.pat(), &mut lo, &mut hi, &mut has_lo, &mut has_hi);
        return range_niche(p, y.builtin(), lo, hi, has_lo, has_hi);
    }
    return Niche { kind: k, off: 0, bytes: ptr, none: 0 };
}

/// The tag variant `idx` of enum declaration `dn` of module `dm` carries (an `RV_DISCRIMINANT` read):
/// its discriminant, an explicit value or the previous one's plus one, into `tag`; `neg` when one of
/// the enum's tags is negative, so that a discriminant reads as i32, else u32. False when an explicit
/// value does not fold.
pub(package) fn variant_tag(p: &loader::Package, dm: ModuleId, dn: NodeId, idx: i64, tag: &mut i64, neg: &mut bool) bool {
    let da = p.module_ast_const(dm);
    let ms = da.ext(dn).aggregate.members;
    let cev = p.cir as *mut iri::Interp;
    let mut cur: i64 = 0 - 1;
    *neg = false;
    for i in 0..ms.len {
        let vid = da.list(ms)[i as usize];
        if da.at_const(vid).as_data.variant.value == NODE_NONE {
            cur += 1;
        } else {
            let mut v: i64 = 0;
            if cev == null || !unsafe (*cev).discr(dm, vid, cur, &mut v) {
                return false;
            }
            cur = v;
        }
        *neg = *neg || cur < 0;
        if i as i64 == idx {
            *tag = cur;
        }
    }
    return true;
}

/// The `none` of a value of enum `(dm, dn)` whose tag is always variant `v`'s, `bytes` wide: the tag
/// of the first other variant, else `v`'s plus one where the width holds it, as the bits the tag's
/// store writes (sign-extended to 64). False when no value is free or a discriminant does not fold.
pub(package) fn variant_none(p: &loader::Package, dm: ModuleId, dn: NodeId, v: i64, bytes: u32, out: &mut u64) bool {
    let n = p.module_ast_const(dm).ext(dn).aggregate.members.len as i64;
    let mut tag: i64 = 0;
    let mut neg = false;
    if n > 1 {
        if !variant_tag(p, dm, dn, pick(v == 0, 1i64, 0i64), &mut tag, &mut neg) {
            return false;
        }
        *out = tag as u64;
        return true;
    }
    if !variant_tag(p, dm, dn, v, &mut tag, &mut neg) {
        return false;
    }
    let top = if bytes >= 8 {
        i64::MAX
    } else {
        ((1u64 << (8 * bytes - pick(neg, 1u32, 0u32)) as u64) - 1) as i64
    };
    if tag >= top {
        return false;
    }
    *out = (tag + 1) as u64;
    return true;
}

/// The integer a value of payload-less enum `dn` of module `dm` is (`Ast::enum_int`): the C enum, an
/// `int`, for an `extern` enum and one C code reads (`Package::c_shaped`), else the smallest integer
/// that holds its discriminants. 0 while an explicit discriminant is not checked yet. Every stage that
/// lays out, reads or writes such an enum (this service, the C emitter, the LIR lowering) asks here.
pub(package) fn bare_int(p: &loader::Package, dm: ModuleId, dn: NodeId) u8 {
    if c_enum(p, dm, dn) {
        return 4 | ENUM_INT_SIGNED;
    }
    return p.module_ast_const(dm).enum_int(dn);
}

// Whether enum `dn` of module `dm` keeps the C shape: it is `extern`, or C code reads it.
fn c_enum(p: &loader::Package, dm: ModuleId, dn: NodeId) bool {
    return p.module_ast_const(dm).ext_agg(dn).is_extern || p.c_shaped.contains(&(dm as u64 << 32 | dn as u64));
}

const NONE: u32 = 0xFFFFFFFF;

/// `Svc::ordered_prefix` of a type whose whole field list keeps its declared order.
pub(package) const ORDER_ALL: u32 = 0xFFFFFFFF;

/// One member in layout order (`Svc::ordered`): its position in the declaration's member list, its
/// size and its alignment (1 in a `@packed` struct), and its offset (`place_members`).
pub(package) struct MemberAt {
    pub(package) pos: u32,
    pub(package) size: u64,
    pub(package) align: u64,
    pub(package) off: u64,
}

extend MemberAt as Copy {}

// Recursion guard. A finite type stays far below it: instance arguments nest at most 256 levels
// (the instance graph and the emitter refuse deeper ones) and a declaration holds at most 64 nested
// aggregates by value (the checker's BYVAL_MAX_DEPTH), each level costing two steps here. Only a
// type the checker already reported as infinite (a generic holding itself with a growing
// argument) reaches it; the walk then fails instead of exhausting the stack.
const MAX_DEPTH: i32 = 1024;

/// Put members `ms[from..]` (in declared order, each with its size and alignment) in layout order: the
/// first `prefix` stay, the rest follow stable by alignment, largest first. Every stage that lays out a
/// struct's fields or a variant's payload orders them here (`Svc::ordered_prefix` gives `prefix`).
pub(package) fn sort_members(ms: &mut Vector<MemberAt>, from: usize, prefix: u32) {
    let end = ms.len();
    let first = from + pick(prefix as usize > end - from, end - from, prefix as usize);
    if end - first < 2 {
        return;
    }
    // One pass per power of two, at most 64.
    let mut hi: u64 = 1;
    for k in first..end {
        hi = hi.max(ms[k].align);
    }
    let mut a = hi;
    while a != 0 {
        for k in first..end {
            if ms[k].align == a {
                ms.push(ms[k]);
            }
        }
        a /= 2;
    }
    assert(ms.len() - end == end - first, "layout: an alignment that is not a power of two");
    for k in 0..end - first {
        ms.set(first + k, ms[end + k]);
    }
    ms.truncate(end);
}

// The size of members `ms[from..]` placed in their order, each at the next multiple of its alignment, rounded
// up to the largest alignment; u64::MAX when it passes u64.
const fn extent(ms: &Vector<MemberAt>, from: usize) u64 {
    let mut size: u64 = 0;
    let mut align: u64 = 1;
    for k in from..ms.len() {
        if size > 0xFFFFFFFFFFFFFFFFu64 - ms[k].align - ms[k].size {
            return 0xFFFFFFFFFFFFFFFFu64;
        }
        size = round_up(size, ms[k].align) + ms[k].size;
        align = align.max(ms[k].align);
    }
    if size > 0xFFFFFFFFFFFFFFFFu64 - align {
        return 0xFFFFFFFFFFFFFFFFu64;
    }
    return round_up(size, align);
}

/// Place members `ms[from..]`, in layout order (`sort_members`), at their offsets: each at the next
/// multiple of its alignment, or at 0 in a union; their extent and largest alignment into `size` and
/// `align`. False when the size passes u64.
pub(package) fn place_members(ms: &mut Vector<MemberAt>, from: usize, is_union: bool, size: &mut u64, align: &mut u64) bool {
    for k in from..ms.len() {
        let f = ms[k];
        if is_union {
            *size = size.max(f.size);
        } else {
            // Each member is below isize::MAX, so only the running sum can pass u64.
            if *size > 0xFFFFFFFFFFFFFFFFu64 - f.align - f.size {
                return false;
            }
            *size = round_up(*size, f.align);
            ms.index_mut(k).off = *size;
            *size += f.size;
        }
        *align = align.max(f.align);
    }
    return true;
}

// How many leading fields of `list` (struct members or a variant's payload) are `@ordered`.
const fn field_prefix(ast: &Ast, list: NodeList) u32 {
    let mut n: u32 = 0;
    for i in 0..list.len {
        let mid = ast.list(list)[i as usize];
        if ast.at_const(mid).kind != NodeKind::NODE_FIELD {
            continue;
        }
        if ast.attr_of(mid, AttrKind::ATTR_ORDERED) == null {
            return n;
        }
        n += 1;
    }
    return n;
}

/// `v` rounded up to a multiple of `a` (`a` <= 1: `v`).
pub(package) const fn round_up(v: u64, a: u64) u64 {
    if a <= 1 {
        return v;
    }
    return (v + a - 1) / a * a;
}

// `round_up`: the least multiple of `a` at or above `v`.
lemma round_up_holds(v: u64, a: u64)
    requires a >= 1 && v <= 0xFFFFFFFFFFFFFFFF - a
    ensures round_up(v, a) % a == 0 && v <= round_up(v, a) && round_up(v, a) < v + a
{
    if a > 1 {
        let n = v + a - 1;
        let q = n / a;
        assert q as int * a as int <= n as int && n as int < q as int * a as int + a as int by {};
        arith::mod_unique(q as int * a as int, q as int, 0, a as int);
    }
}

// `place_members`: a member of size `sz` and alignment `al` after `s` bytes starts at or past them, at a
// multiple of its alignment, and the check against u64::MAX keeps its end in u64.
lemma place_step(s: u64, al: u64, sz: u64)
    requires al >= 1 && al < 0x8000000000000000 && sz < 0x8000000000000000 && s <= 0xFFFFFFFFFFFFFFFF - al - sz
    ensures s <= round_up(s, al) && round_up(s, al) % al == 0 && round_up(s, al) <= 0xFFFFFFFFFFFFFFFF - sz
{
    round_up_holds(s, al);
}

// A power of two at most another divides it: a member's alignment divides its aggregate's, so each element
// of an array of the aggregate (its size a multiple of that alignment) keeps every member aligned.
@prove_exhaustive
lemma pow2_divides(i: u32, j: u32)
    requires i <= j && j < 64
    ensures (1u64 << j) % (1u64 << i) == 0
{}

/// The frame that binds instance `it`'s arguments (types of module `argm`) to the generic
/// parameters of its declaration in `da`, below `parent`.
pub(package) fn inst_frame(da: &Ast, it: &TyInstance, argm: ModuleId, parent: *const LayoutEnv) LayoutEnv {
    let gens = da.ext(it.decl).aggregate.generics;
    let gl = da.list(gens);
    let mut frame = LayoutEnv {
        parent: parent,
        penv: parent,
        pmod: it.module,
        params: [NODE_NONE; 8],
        argm: argm,
        args: [TYPE_NONE; 8],
        n: 0,
    };
    let mut i: u32 = 0;
    while i < gens.len && i as u8 < it.n && frame.n < 8 {
        frame.params[frame.n as usize] = gl[i as usize];
        frame.args[frame.n as usize] = it.args[i as usize];
        frame.n = frame.n + 1;
        i = i + 1;
    }
    return frame;
}

fn closure_inst_frame(da: &Ast, it: &TyInstance, argm: ModuleId, parent: *const LayoutEnv) LayoutEnv {
    let mut frame = LayoutEnv {
        parent: parent,
        penv: parent,
        pmod: it.module,
        params: [NODE_NONE; 8],
        argm: argm,
        args: [TYPE_NONE; 8],
        n: 0,
    };
    let np = da.fn_enclosing_generics(it.decl, &mut frame.params);
    let mut i: u32 = 0;
    while i < np && i as u8 < it.n && frame.n < 8 {
        frame.args[frame.n as usize] = it.args[i as usize];
        frame.n = frame.n + 1;
        i = i + 1;
    }
    return frame;
}

// `enum_shape`: the tag (a byte for at most 256 variants numbered in order, `ast::enum_tag_is_byte`, which
// it holds; else 4 bytes) ends at or before the payload, which starts at a multiple of its alignment; the
// size covers both and is a multiple of the enum's alignment.
lemma enum_holds(tag: u64, n: u64, ua: u64, us: u64)
    requires (tag == 1 && n <= 256 || tag == 4) && ua >= 1 && ua < 0x100000000 && us < 0x100000000
    ensures tag != 1 || n == 0 || n - 1 <= 0xFF
    ensures tag <= round_up(tag, ua) && round_up(tag, ua) % ua == 0
    ensures round_up(
        round_up(tag, ua) + us,
        if ua > tag {
            ua
        } else {
            tag
        },
    ) >= round_up(tag, ua) + us
    ensures round_up(
        round_up(tag, ua) + us,
        if ua > tag {
            ua
        } else {
            tag
        },
    ) % if ua > tag {
        ua
    } else {
        tag
    } == 0
{
    round_up_holds(tag, ua);
    let sa = if ua > tag {
        ua
    } else {
        tag
    };
    round_up_holds(round_up(tag, ua) + us, sa);
}

// Two multiples of `a` in `[v, v + a)` are equal.
lemma multiple_unique(v: u64, a: u64, r: u64, m: u64)
    requires a >= 1 && v <= 0xFFFFFFFFFFFFFFFF - a
    requires v <= r && r < v + a && r % a == 0
    requires v <= m && m < v + a && m % a == 0
    ensures r == m
{
    let qr = r / a;
    let qm = m / a;
    assert qr as int * a as int == r as int && qm as int * a as int == m as int by {};
    if qr > qm {
        arith::mul_le(qm as int + 1, qr as int, a as int);
    } else if qm > qr {
        arith::mul_le(qr as int + 1, qm as int, a as int);
    }
}

// Divisibility is transitive on positive `u64`s.
lemma divides_trans(r: u64, m: u64, d: u64)
    requires m >= 1 && d >= 1 && r % m == 0 && m % d == 0
    ensures r % d == 0
{
    let q = r / m;
    let k = m / d;
    assert r as int == q as int * m as int && m as int == k as int * d as int by {};
    arith::mul_eq(q as int, m as int, k as int * d as int);
    arith::mod_unique(r as int, q as int * k as int, 0, d as int);
}

// `round_up` is idempotent on multiples of `a`.
lemma round_up_idempotent(v: u64, a: u64)
    requires a >= 1 && v <= 0xFFFFFFFFFFFFFFFF - a && v % a == 0
    ensures round_up(v, a) == v
{
    round_up_holds(v, a);
    multiple_unique(v, a, round_up(v, a), v);
}

// `round_up` is monotone in `v`.
lemma round_up_monotone(v1: u64, v2: u64, a: u64)
    requires a >= 1 && v1 <= v2 && v2 <= 0xFFFFFFFFFFFFFFFF - a
    ensures round_up(v1, a) <= round_up(v2, a)
{
    if a > 1 {
        let n1 = v1 + a - 1;
        let n2 = v2 + a - 1;
        assert n1 <= n2 by {};
        assert n1 / a <= n2 / a by {};
    }
}

// Power-of-two bit-mask rounding yields a multiple of `2^k` in `[v, v + 2^k)`.
lemma mask_round_holds(v: u64, k: u32)
    requires k < 64 && v <= 0xFFFFFFFFFFFFFFFF - (1u64 << k)
    ensures (v + (1u64 << k) - 1 & ~((1u64 << k) - 1)) % (1u64 << k) == 0
    ensures v <= (v + (1u64 << k) - 1 & ~((1u64 << k) - 1)) && (v + (1u64 << k) - 1 & ~((1u64 << k) - 1)) < v + (1u64 << k)
{
    let a = 1u64 << k;
    let n = v + a - 1;
    let m = n & ~(a - 1);
    let lo = n & a - 1;
    assert m + lo == n && lo < a by {};
    assert m >> k << k == m by {};
    assert (m >> k) * a == m >> k << k by {};
    arith::mod_unique(m as int, (m >> k) as int, 0, a as int);
}

// `round_up` for a power-of-two alignment equals the bit-mask rounding formula `(v + a - 1) & ~(a - 1)`.
lemma round_up_pow2_eq(v: u64, k: u32)
    requires k < 64 && v <= 0xFFFFFFFFFFFFFFFF - (1u64 << k)
    ensures round_up(v, 1u64 << k) == (v + (1u64 << k) - 1 & ~((1u64 << k) - 1))
{
    let a = 1u64 << k;
    round_up_holds(v, a);
    mask_round_holds(v, k);
    multiple_unique(v, a, round_up(v, a), v + a - 1 & ~(a - 1));
}

// The maximum of two power-of-two alignments is a power of two divisible by both.
@prove_exhaustive
lemma pow2_max_divides(i: u32, j: u32)
    requires i < 64 && j < 64
    ensures ((1u64 << i).max(1u64 << j) & (1u64 << i).max(1u64 << j) - 1) == 0
    ensures (1u64 << i).max(1u64 << j) % (1u64 << i) == 0
    ensures (1u64 << i).max(1u64 << j) % (1u64 << j) == 0
{}

// Two consecutive struct fields placed by `place_members` have aligned, monotone, non-overlapping spans,
// and the tail-padded aggregate size covers both and is a multiple of the aggregate alignment.
lemma struct_fields_nonoverlap(s: u64, al1: u64, sz1: u64, al2: u64, sz2: u64, agg_al: u64)
    requires al1 >= 1 && al2 >= 1 && agg_al >= 1
    requires al1 < 0x100000000 && al2 < 0x100000000 && agg_al < 0x100000000
    requires sz1 < 0x100000000 && sz2 < 0x100000000 && s < 0x100000000
    ensures s <= round_up(s, al1) && round_up(s, al1) % al1 == 0
    ensures round_up(s, al1) + sz1 <= round_up(round_up(s, al1) + sz1, al2)
    ensures round_up(round_up(s, al1) + sz1, al2) % al2 == 0
    ensures round_up(round_up(round_up(s, al1) + sz1, al2) + sz2, agg_al) >= round_up(round_up(s, al1) + sz1, al2) + sz2
    ensures round_up(round_up(round_up(s, al1) + sz1, al2) + sz2, agg_al) % agg_al == 0
{
    round_up_holds(s, al1);
    let end1 = round_up(s, al1) + sz1;
    round_up_holds(end1, al2);
    let end2 = round_up(end1, al2) + sz2;
    round_up_holds(end2, agg_al);
}

// Union layout: `round_up(max(sz1, sz2), max(2^i, 2^j))` covers both variants and is divisible by both
// variants' alignments.
lemma union_layout_holds(sz1: u64, i: u32, sz2: u64, j: u32)
    requires i < 32 && j < 32 && sz1 < 0x100000000 && sz2 < 0x100000000
    ensures round_up(sz1.max(sz2), (1u64 << i).max(1u64 << j)) >= sz1
    ensures round_up(sz1.max(sz2), (1u64 << i).max(1u64 << j)) >= sz2
    ensures round_up(sz1.max(sz2), (1u64 << i).max(1u64 << j)) % (1u64 << i) == 0
    ensures round_up(sz1.max(sz2), (1u64 << i).max(1u64 << j)) % (1u64 << j) == 0
{
    let a1 = 1u64 << i;
    let a2 = 1u64 << j;
    let ma = a1.max(a2);
    let sz = sz1.max(sz2);
    pow2_max_divides(i, j);
    round_up_holds(sz, ma);
    let r = round_up(sz, ma);
    let q = r / ma;
    let d1 = ma / a1;
    let d2 = ma / a2;
    assert r as int == q as int * ma as int by {};
    assert ma as int == d1 as int * a1 as int && ma as int == d2 as int * a2 as int by {};
    arith::mod_unique(r as int, q as int * d1 as int, 0, a1 as int);
    arith::mod_unique(r as int, q as int * d2 as int, 0, a2 as int);
}

// Array layout (`TYPE_ARRAY`): under the `n <= u64::MAX / elem_sz` guard, `n * elem_sz` does not overflow
// `u64`, every element `idx < n` starts at a multiple of `elem_al`, consecutive elements do not overlap,
// and total array size is a multiple of `elem_al`.
lemma array_layout_holds(elem_sz: u64, elem_al: u64, n: u64, idx: u64)
    requires elem_al >= 1 && elem_sz >= 1 && elem_sz % elem_al == 0
    requires n <= 0xFFFFFFFFFFFFFFFFu64 / elem_sz && idx < n
    ensures n as int * elem_sz as int <= 0xFFFFFFFFFFFFFFFF
    ensures n * elem_sz % elem_al == 0
    ensures idx * elem_sz % elem_al == 0
    ensures idx * elem_sz + elem_sz <= n * elem_sz
{
    assert n as int * elem_sz as int <= 0xFFFFFFFFFFFFFFFF by {};
    let q = elem_sz / elem_al;
    assert elem_sz as int == q as int * elem_al as int by {};
    arith::mod_unique((n * elem_sz) as int, n as int * q as int, 0, elem_al as int);
    arith::mod_unique((idx * elem_sz) as int, idx as int * q as int, 0, elem_al as int);
    arith::mul_le(idx as int + 1, n as int, elem_sz as int);
}

// Tagged enum alignment divisibility: for a power-of-two payload alignment `2^k` and tag size 1 or 4,
// the enum's alignment `max(tag, 2^k)` is divisible by both `tag` and `2^k`, and the total enum size is
// divisible by both.
lemma enum_align_divides(tag: u64, k: u32, us: u64)
    requires (tag == 1 || tag == 4) && k < 32 && us < 0x100000000
    ensures round_up(round_up(tag, 1u64 << k) + us, tag.max(1u64 << k)) % tag == 0
    ensures round_up(round_up(tag, 1u64 << k) + us, tag.max(1u64 << k)) % (1u64 << k) == 0
{
    let ua = 1u64 << k;
    let ti: u32 = if tag == 1 {
        0
    } else {
        2
    };
    assert 1u64 << ti == tag by {};
    round_up_holds(tag, ua);
    let end = round_up(tag, ua) + us;
    let sa = tag.max(ua);
    pow2_max_divides(ti, k);
    round_up_holds(end, sa);
    let r = round_up(end, sa);
    divides_trans(r, sa, tag);
    divides_trans(r, sa, ua);
}

pub(package) struct Svc {
    pub(package) pkg: *const loader::Package,
    cache: Map<u64, Layout>, // (module << 32 | type) -> layout (env-free concrete only)
    active: Vector<u64>, // aggregate instantiations under query (declaration and arguments): cycle mark
    steps: Vector<ConstStep>, // `steps_hold` scratch
    // `ordered`'s members, a stack: each query appends its own above its callers' and truncates back.
    ms: Vector<MemberAt>,
    pending: u32, // answers that read a constant-expression attribute not evaluated yet: never cached
    /// The declarations (`module << 32 | node`) whose members a layout of this service put in another order
    /// than the declared one (`moved`), those of them whose size the order changed (`resized`), and those
    /// whose field offsets a query read (`offsets`): what may no longer change (`driver::emit::mark_c_reads`).
    pub(package) moved: Set<u64>,
    pub(package) resized: Set<u64>,
    pub(package) offsets: Set<u64>,
    /// The compile-time evaluation this service answers for (null: none). A member of an item the
    /// reader does not see checked (`Interp::visible_node`) is pending.
    pub(package) ev: *const iri::Interp,
    nd: NicheDecls, // looked up on the first niche query (`box_on`)
    box_on: bool,
    /// Lay out a generic parameter no env binds as its default, when that names a struct or enum without
    /// generic parameters: the layout of a generic declaration's default instance (LSP hover).
    pub(package) defaults: bool,
}

extend Svc {
    pub(package) fn new(pkg: *const loader::Package) Svc {
        if unsafe TS_ON {
            ts_add(TS_LAY_SVC, 1);
        }
        return Svc {
            pkg: pkg,
            cache: Map::<u64, Layout>::new(),
            active: Vector::<u64>::new(),
            steps: Vector::<ConstStep>::new(),
            ms: Vector::<MemberAt>::new(),
            nd: NicheDecls {
                boxd: loader::LookupHit { node: NODE_NONE, mid: 0 },
                slice: loader::LookupHit { node: NODE_NONE, mid: 0 },
                slice_mut: loader::LookupHit { node: NODE_NONE, mid: 0 },
                strd: loader::LookupHit { node: NODE_NONE, mid: 0 },
            },
        };
    }

    // `t` of `m` with its generic parameters followed through `env` (as `layout_raw` binds them):
    // the type and the env its own parameters resolve under.
    fn ground(
        self: &Self,
        m: ModuleId,
        t: TypeId,
        env: *const LayoutEnv,
        depth: i32,
        rm: &mut ModuleId,
        rt: &mut TypeId,
        renv: &mut *const LayoutEnv,
    ) bool {
        let y = *self.a(m).type_at(t);
        if y.kind != TypeKind::TYPE_GENERIC {
            *rm = m;
            *rt = t;
            *renv = env;
            return true;
        }
        if depth > MAX_DEPTH {
            return false;
        }
        let mut e = env;
        while e != null {
            let ev = unsafe &*e;
            for i in 0..ev.n {
                if ev.pmod == y.module && ev.params[i as usize] == y.as_data.decl {
                    if self.ground(ev.argm, ev.args[i as usize], ev.penv, depth + 1, rm, rt, renv) {
                        return true;
                    }
                }
            }
            e = ev.parent;
        }
        return false;
    }

    // Whether a payload of type `t` of `m` under `env` keeps a niche (`niche_kind`).
    fn niche_on(self: &mut Self, m: ModuleId, t: TypeId, env: *const LayoutEnv, depth: i32) bool {
        let mut rm: ModuleId = 0;
        let mut rt = TYPE_NONE;
        let mut renv: *const LayoutEnv = null;
        if t == TYPE_NONE || !self.ground(m, t, env, depth, &mut rm, &mut rt, &mut renv) {
            return false;
        }
        if !self.box_on {
            self.nd = niche_decls(self.p());
            self.box_on = true;
        }
        // A range pattern type whose const parameter bounds `renv` folds (`usize is 0..N`).
        let ry = *self.a(rm).type_at(rt);
        if ry.has_pat() && (self.a(rm).type_at(ry.pat()).qualifier & PK_VARIANT) != 0 && niche_kind(
            self.p(),
            self.a(rm),
            self.nd,
            rt,
        ) == NK_NONE {
            return self.variant_niche_on(rm, rt, renv, depth);
        }
        if ry.kind == TypeKind::TYPE_BUILTIN && ry.has_pat() && !self.a(rm).type_concrete(ry.pat()) {
            let py = *self.a(rm).type_at(ry.pat());
            let (mut lo, mut hi) = (i128::zero(), i128::zero());
            let (has_lo, has_hi) = (py.as_data.arr.elem != TYPE_NONE, py.as_data.arr.len != TYPE_NONE);
            if has_lo && !self.cval_of(rm, py.as_data.arr.elem, renv, depth + 1, &mut lo) || has_hi && !self.cval_of(
                rm,
                py.as_data.arr.len,
                renv,
                depth + 1,
                &mut hi,
            ) {
                return false;
            }
            if has_hi && (py.qualifier & PK_HI_EXCL) != 0 {
                hi = hi - i128::one();
            }
            return range_niche(self.p(), ry.builtin(), lo, hi, has_lo, has_hi).kind != NK_NONE;
        }
        let k = niche_kind(self.p(), self.a(rm), self.nd, rt);
        if k != NK_BOX {
            return k != NK_NONE;
        }
        let it = *self.a(rm).instance(self.a(rm).type_at(rt).as_data.inst);
        let mut vm: ModuleId = 0;
        let mut vt = TYPE_NONE;
        let mut venv: *const LayoutEnv = null;
        return self.ground(rm, it.args[0], renv, depth + 1, &mut vm, &mut vt, &mut venv) && self.a(vm).type_at(vt).kind != TypeKind::TYPE_DYN;
    }

    // Whether variant pattern type `(m, t)` under `env` keeps a niche (`NK_TAG`, `NK_DISC`, `NK_NEST`): an
    // enum whose own niche word or tag has a free value.
    fn variant_niche_on(self: &mut Self, m: ModuleId, t: TypeId, env: *const LayoutEnv, depth: i32) bool {
        let y = *self.a(m).type_at(t);
        let v = self.a(m).type_at(self.a(m).type_at(y.pat()).as_data.arr.elem).as_data.value;
        let mut dm = y.module;
        let mut dn = y.as_data.decl;
        let mut frame = LayoutEnv { parent: env, penv: env, pmod: 0, argm: m, n: 0 };
        let mut fp: *const LayoutEnv = null;
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.a(m).instance(y.as_data.inst);
            dm = it.module;
            dn = it.decl;
            frame = inst_frame(self.a(dm), &it, m, env);
            fp = &frame;
        }
        let mut none: u64 = 0;
        if !self.a(dm).enum_has_payload(dn) {
            let b = if !c_enum(self.p(), dm, dn) && self.a(dm).enum_explicit(dn) && self.ev != null && !unsafe (&*self.ev).visible_node(
                dm,
                dn,
            ) {
                0u8
            } else {
                bare_int(self.p(), dm, dn) & ~ENUM_INT_SIGNED
            };
            if b == 0 {
                self.pending += 1;
                return false;
            }
            return variant_none(self.p(), dm, dn, v, b, &mut none);
        }
        let el = self.enum_shape(dm, dn, fp, depth + 1);
        if el.ok && el.niche {
            return true;
        }
        return el.ok && variant_none(self.p(), dm, dn, v, pick(self.a(dm).enum_tag_is_byte(dn), 1u32, 4u32), &mut none);
    }

    /// Drop every cached answer: the keys name type ids of one publication, so a checkpoint that
    /// renumbers them (and restarts every module's provisional ids) invalidates the whole cache.
    pub(package) fn reset(self: &mut Self) {
        self.cache.clear();
    }

    const fn p<'a>(self: &Self) &'a loader::Package {
        return unsafe &*self.pkg;
    }

    const fn tgt(self: &Self) Target {
        return target_for(self.p().arch);
    }

    const fn has_ast(self: &Self, m: ModuleId) bool {
        return m as usize < self.p().modules.len() && self.p().modules.at(m as usize).has_ast;
    }

    const fn a(self: &Self, m: ModuleId) &Ast {
        return self.p().module_ast_const(m);
    }

    fn attr(self: &Self, m: ModuleId, decl: NodeId, kind: AttrKind) *const Attr {
        return self.a(m).attr_of(decl, kind);
    }

    // The layout of aggregate or payload member `mid` (a field, or a tuple member's type node), from
    // its recorded type (`Ast::member_ty`): a field's own record is what the declaration's check
    // writes, while its annotation's type is recorded only when something resolves the annotation.
    fn member_layout(self: &mut Self, m: ModuleId, mid: NodeId, env: *const LayoutEnv, depth: i32) Layout {
        let ast = self.a(m);
        if !ast.valid(mid) {
            return Layout { ok: false };
        }
        if self.ev != null && !unsafe (&*self.ev).visible_node(m, mid) {
            self.pending += 1;
            return Layout { ok: false };
        }
        let t = ast.member_ty(mid);
        if t == TYPE_NONE {
            // The declaration's check has not recorded the member yet: the layout is not known yet.
            self.pending += 1;
            return Layout { ok: false };
        }
        return self.layout_of(m, t, env, depth);
    }

    // The element count of array length type `lt` (pool `m`) under `env`: a count, a const
    // parameter's bound argument, or a linear form over such arguments; -1 when a parameter is
    // unbound, the form names a module constant, or the value is no array length.
    fn len_of(self: &Self, m: ModuleId, lt: TypeId, env: *const LayoutEnv, depth: i32) i64 {
        let mut v = i128::zero();
        if !self.cval_of(m, lt, env, depth, &mut v) {
            return -1;
        }
        return len_count(v);
    }

    // The exact value of const type `lt` (pool `m`) under `env` (`len_of`); false when it does not fold.
    fn cval_of(self: &Self, m: ModuleId, lt: TypeId, env: *const LayoutEnv, depth: i32, out: &mut i128) bool {
        if depth > MAX_DEPTH {
            return false;
        }
        let ly = *self.a(m).type_at(lt);
        if ly.kind == TypeKind::TYPE_CONST {
            *out = ly.cval();
            return true;
        }
        if ly.kind == TypeKind::TYPE_GENERIC {
            return self.param_val(ly.module, ly.as_data.decl, env, depth, out);
        }
        if ly.kind != TypeKind::TYPE_CONST_EXPR {
            return false;
        }
        let l = *self.a(m).const_lin_at(ly.as_data.inst);
        let mut sum = l.k;
        for i in 0..l.n {
            let pd = l.p[i as usize];
            let mut v = i128::zero();
            if self.a(pd.module).at_const(pd.node).kind != NodeKind::NODE_GENERIC_PARAM || !self.param_val(
                pd.module,
                pd.node,
                env,
                depth,
                &mut v,
            ) || !lin_acc(&mut sum, l.c[i as usize], v) {
                return false;
            }
        }
        // A value outside the form's types is no value: the instantiation is an error.
        return l.finish(sum, self.tgt().ptr == 4, out);
    }

    // Whether the const-generic steps of aggregate `dn` (module `dm`, `Ast::steps_of`) hold under
    // `env`: the written member types compute each of them.
    fn steps_hold(self: &mut Self, dm: ModuleId, dn: NodeId, env: *const LayoutEnv) bool {
        let mut ss = replace(&mut self.steps, Vector::<ConstStep>::new());
        unsafe (*self.p().module_ast_ptr(dm)).steps_of(dn, &mut ss);
        let mut ok = true;
        for i in 0..ss.len() {
            let s = ss.at(i);
            let mut sum = s.lin.k;
            let mut bound = true;
            for t in 0..s.lin.n {
                let c = s.lin.c[t as usize];
                if c.is_zero() {
                    continue;
                }
                let pd = s.lin.p[t as usize];
                let mut v = i128::zero();
                if !self.param_val(pd.module, pd.node, env, 0, &mut v) || !lin_acc(&mut sum, c, v) {
                    bound = false;
                    break;
                }
            }
            if bound && !s.holds(sum, self.tgt().ptr == 4) {
                ok = false;
                break;
            }
        }
        self.steps = ss;
        return ok;
    }

    // The value of const parameter `pd` (module `pm`) under `env`, innermost frame first; an
    // argument reads under the env it was written in, and one unbound there falls back to the
    // next-outer binding of the same parameter (as `layout_of` resolves a type parameter).
    fn param_val(self: &Self, pm: ModuleId, pd: NodeId, env: *const LayoutEnv, depth: i32, out: &mut i128) bool {
        let mut e = env;
        while e != null {
            let ev = unsafe &*e;
            for i in 0..ev.n {
                if ev.pmod == pm && ev.params[i as usize] == pd && self.cval_of(
                    ev.argm,
                    ev.args[i as usize],
                    ev.penv,
                    depth + 1,
                    out,
                ) {
                    return true;
                }
            }
            e = ev.parent;
        }
        return false;
    }

    /// Size/align of `(m, t)` under the target data model; not-ok = not layoutable (opaque, header
    /// struct or union, unbound generic, recursive by-value cycle).
    pub(package) fn layout(self: &mut Self, m: ModuleId, t: TypeId) Layout {
        return self.layout_of(m, t, null, 0);
    }

    pub(package) fn layout_of(self: &mut Self, m: ModuleId, t: TypeId, env: *const LayoutEnv, depth: i32) Layout {
        if depth > MAX_DEPTH || t == TYPE_NONE {
            return Layout { ok: false };
        }
        if !self.has_ast(m) {
            return Layout { ok: false };
        }
        let cacheable = env == null && self.a(m).type_concrete(t);
        // mixed: unmixed (module << 32 | type) keys collide across modules under the identity
        // u64 hash, and this cache sits on the emitter's storage-elision hot path
        let key = skey_mix(0, m as u64 << 32 | t as u64);
        if cacheable {
            let hit = self.cache.get(&key);
            if unsafe TS_ON {
                ts_add(TS_LAY, 1);
                if hit.is_some() {
                    ts_add(TS_LAY_HIT, 1);
                }
            }
            switch hit {
                Some(v) => {
                    return *v;
                },
                None => {},
            }
        }
        let mut t0: u64 = 0;
        if unsafe TS_ON && depth == 0 {
            ts_add(TS_LAY_RAW, 1);
            t0 = ts_now();
        }
        let pending = self.pending;
        let mut r = self.layout_raw(m, t, env, depth);
        if r.ok && r.size > (1u64 << self.tgt().ptr * 8 - 1) - 1 {
            r = Layout { ok: false, big: true };
        }
        if t0 != 0 {
            ts_add(TS_LAY_NS, ts_now() - t0);
        }
        if cacheable && self.pending == pending {
            self.cache.insert(key, r);
            if unsafe TS_ON {
                ts_add(TS_LAY_INS, 1);
            }
        }
        return r;
    }

    fn layout_raw(self: &mut Self, m: ModuleId, t: TypeId, env: *const LayoutEnv, depth: i32) Layout {
        let y = *self.a(m).type_at(t);
        if y.kind == TypeKind::TYPE_BUILTIN {
            let b = y.builtin();
            if b == BuiltinType::BT_BOOL || b == BuiltinType::BT_CHAR || b == BuiltinType::BT_I8 || b == BuiltinType::BT_U8 {
                return Layout { ok: true, size: 1, align: 1 };
            }
            if b == BuiltinType::BT_I16 || b == BuiltinType::BT_U16 {
                return Layout { ok: true, size: 2, align: 2 };
            }
            if b == BuiltinType::BT_I32 || b == BuiltinType::BT_U32 || b == BuiltinType::BT_F32 {
                return Layout { ok: true, size: 4, align: 4 };
            }
            if b == BuiltinType::BT_ISIZE || b == BuiltinType::BT_USIZE {
                let w = self.tgt().ptr;
                return Layout { ok: true, size: w, align: w };
            }
            if b == BuiltinType::BT_I64 || b == BuiltinType::BT_U64 || b == BuiltinType::BT_F64 {
                return Layout { ok: true, size: 8, align: 8 };
            }
            if b == BuiltinType::BT_C32 {
                return Layout { ok: true, size: 8, align: 4 };
            }
            if b == BuiltinType::BT_C64 {
                return Layout { ok: true, size: 16, align: 8 };
            }
            return Layout { ok: false };
        }
        if y.kind == TypeKind::TYPE_FUNCTION && self.has_ast(y.module) {
            let mut tys = Vector::<TypeId>::new();
            let mut by_ref: u64 = 0;
            if self.a(y.module).closure_env(y.as_data.decl, &mut tys, &mut by_ref) {
                if y.fn_inst() {
                    let it = *self.a(m).instance(y.as_data.fnp.sig);
                    let frame = closure_inst_frame(self.a(y.module), &it, m, env);
                    return self.env_layout(y.module, &tys, by_ref, &frame, depth);
                }
                return self.env_layout(y.module, &tys, by_ref, env, depth);
            }
        }
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_FUNCTION {
            let w = self.tgt().ptr;
            return Layout { ok: true, size: w, align: w };
        }
        if y.kind == TypeKind::TYPE_DYN {
            // `&dyn I`, `&mut dyn I` and `Box<dyn I>`: the data pointer and the vtable pointer.
            let w = self.tgt().ptr;
            return Layout { ok: true, size: 2 * w, align: w };
        }
        if y.kind == TypeKind::TYPE_OPAQUE {
            // A register type (`@value(size, align)`) and a C value (`@layout(size, align)`) state
            // their layout; any other opaque type has none the compiler knows.
            if !self.has_ast(y.module) {
                return Layout { ok: false };
            }
            let k = if self.attr(y.module, y.as_data.decl, AttrKind::ATTR_C_VALUE) != null {
                AttrKind::ATTR_C_VALUE
            } else {
                AttrKind::ATTR_LAYOUT
            };
            if self.attr(y.module, y.as_data.decl, k) == null {
                return Layout { ok: false };
            }
            let av = self.a(y.module).attr_value(y.as_data.decl, k);
            if !av.ok {
                self.pending += 1;
                return Layout { ok: false };
            }
            return Layout { ok: true, size: av.v, align: av.w[0] };
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            let el = self.layout_of(m, y.as_data.arr.elem, env, depth + 1);
            if !el.ok {
                return Layout { ok: false, unbound: el.unbound, big: el.big };
            }
            if el.size == 0 {
                // A zero-sized element gives size 0 for every length (and keeps the element
                // alignment for enclosing aggregates).
                return Layout { ok: true, size: 0, align: el.align };
            }
            let mut n = y.as_data.arr.len as i64;
            if y.arr_sym() {
                n = self.len_of(m, y.as_data.arr.len, env, depth + 1);
                if n < 0 {
                    return Layout { ok: false, unbound: true };
                }
            }
            if n as u64 > 0xFFFFFFFFFFFFFFFFu64 / el.size {
                return Layout { ok: false, big: true }; // length * element overflow: unrepresentable
            }
            return Layout { ok: true, size: el.size * n as u64, align: el.align };
        }
        if y.is_vec() {
            // A mask is the smallest unsigned integer holding its lane bits; a vector its lanes,
            // aligned to `max(alignof(T), min(size, 16))` on every target and feature set.
            let n = self.len_of(m, y.as_data.arr.len, env, depth + 1);
            let el = self.layout_of(m, y.as_data.arr.elem, env, depth + 1);
            if n < 0 || !el.ok {
                return Layout { ok: false, unbound: n < 0 || el.unbound };
            }
            if y.kind == TypeKind::TYPE_MASK {
                let w: u64 = if n <= 8 {
                    1
                } else if n <= 16 {
                    2
                } else if n <= 32 {
                    4
                } else {
                    8
                };
                return Layout { ok: true, size: w, align: w };
            }
            let size = el.size * n as u64;
            return Layout { ok: true, size: size, align: el.align.max(size.min(16)) };
        }
        if y.kind == TypeKind::TYPE_GENERIC {
            let mut e = env;
            while e != null {
                let ev = unsafe &*e;
                for i in 0..ev.n {
                    if ev.pmod == y.module && ev.params[i as usize] == y.as_data.decl {
                        // An argument unbound in its own env falls back to the next-outer binding
                        // of the same parameter, as the emitter's substitution lookup does.
                        let r = self.layout_of(ev.argm, ev.args[i as usize], ev.penv, depth + 1);
                        if r.ok || !r.unbound {
                            return r;
                        }
                    }
                }
                e = ev.parent;
            }
            if self.defaults {
                let dft = self.a(y.module).ext(y.as_data.decl).generic_param.default_type;
                let d = if dft == NODE_NONE {
                    DefId { module: 0, node: NODE_NONE }
                } else {
                    self.a(y.module).resolution_def(dft)
                };
                if d.node != NODE_NONE && self.has_ast(d.module) {
                    let k = self.a(d.module).at_const(d.node).kind;
                    if (k == NodeKind::NODE_STRUCT || k == NodeKind::NODE_ENUM) && self.a(d.module).ext(d.node).aggregate.generics.len == 0 {
                        return self.aggregate_layout(d.module, d.node, null, depth + 1);
                    }
                }
            }
            return Layout { ok: false, unbound: true };
        }
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            return self.aggregate_layout(y.module, y.as_data.decl, null, depth + 1);
        }
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.a(m).instance(y.as_data.inst);
            if !self.has_ast(it.module) {
                return Layout { ok: false };
            }
            let frame = inst_frame(self.a(it.module), &it, m, env);
            return self.aggregate_layout(it.module, it.decl, &frame, depth + 1);
        }
        return Layout { ok: false };
    }

    // A closure with captures is its env struct, by value (`Mangler::env_field`): a field per capture
    // of nonzero size, a pointer for one the body mutates or borrows; one byte when every capture is
    // zero-sized.
    fn env_layout(self: &mut Self, m: ModuleId, tys: &Vector<TypeId>, by_ref: u64, env: *const LayoutEnv, depth: i32) Layout {
        let w = self.tgt().ptr;
        let mut size: u64 = 0;
        let mut align: u64 = 1;
        for k in 0..tys.len() {
            let mut fl = self.layout_of(m, tys[k], env, depth + 1);
            if !fl.ok {
                return fl;
            }
            if fl.size == 0 {
                continue;
            }
            if (by_ref >> k as u64 & 1u64) != 0 {
                fl = Layout { ok: true, size: w, align: w };
            }
            // Each capture is below isize::MAX, so only the running sum can pass u64.
            if size > 0xFFFFFFFFFFFFFFFFu64 - fl.align - fl.size {
                return Layout { ok: false, big: true };
            }
            size = round_up(size, fl.align) + fl.size;
            align = align.max(fl.align);
        }
        if size == 0 {
            return Layout { ok: true, size: 1, align: 1 };
        }
        return Layout { ok: true, size: round_up(size, align), align: align };
    }

    /// How many leading fields of struct `dn` (module `dm`) keep their declared positions: ORDER_ALL for a
    /// union, a header type, a `@packed` or `@ordered` struct and one C code reads (`Package::c_shaped`),
    /// else its leading `@ordered` fields. The others follow by alignment, largest first.
    pub(package) fn ordered_prefix(self: &Self, dm: ModuleId, dn: NodeId) u32 {
        let ast = self.a(dm);
        let agg = ast.ext_agg(dn);
        if agg.is_union || agg.is_extern || self.attr(dm, dn, AttrKind::ATTR_PACKED) != null || self.attr(
            dm,
            dn,
            AttrKind::ATTR_ORDERED,
        ) != null || self.p().c_shaped.contains(&(dm as u64 << 32 | dn as u64)) {
            return ORDER_ALL;
        }
        return field_prefix(ast, agg.members);
    }

    /// `ordered_prefix` of payload `pl` of a variant of enum `dn` (module `dm`).
    pub(package) fn payload_prefix(self: &Self, dm: ModuleId, dn: NodeId, pl: NodeList) u32 {
        if self.p().c_shaped.contains(&(dm as u64 << 32 | dn as u64)) {
            return ORDER_ALL;
        }
        return field_prefix(self.a(dm), pl);
    }

    // The members of `list` (of declaration `dn` of module `dm`; fields alone unless `all`, a tuple's or a
    // payload's type nodes) in layout order under `env`, appended to `ms` from the returned base: the first
    // `prefix` in declared order, the rest stable by alignment, largest first; alignment 1 when `packed`.
    // NONE when a member has no layout (its flags in `acc`). The caller truncates `ms` to the base.
    fn ordered(
        self: &mut Self,
        dm: ModuleId,
        dn: NodeId,
        list: NodeList,
        all: bool,
        prefix: u32,
        packed: bool,
        env: *const LayoutEnv,
        depth: i32,
        acc: &mut LayoutAcc,
    ) u32 {
        let base = self.ms.len();
        for i in 0..list.len {
            let mid = self.a(dm).list(list)[i as usize];
            if !all && self.a(dm).at_const(mid).kind != NodeKind::NODE_FIELD {
                continue;
            }
            // A member's own query stacks its members above these and truncates back before returning.
            let fl = self.member_layout(dm, mid, env, depth);
            if !fl.ok {
                acc.unbound = fl.unbound;
                acc.big = fl.big;
                self.ms.truncate(base);
                return NONE;
            }
            self.ms.push(MemberAt { pos: i, size: fl.size, align: pick(packed, 1u64, fl.align), off: 0 });
        }
        let declared = extent(&self.ms, base);
        sort_members(&mut self.ms, base, prefix);
        for k in base + 1..self.ms.len() {
            if self.ms[k].pos < self.ms[k - 1].pos {
                self.moved.insert(dm as u64 << 32 | dn as u64);
                if extent(&self.ms, base) != declared {
                    self.resized.insert(dm as u64 << 32 | dn as u64);
                }
                break;
            }
        }
        return base as u32;
    }

    // Accumulate the members `ordered` stacked from `base` into `acc`, each member's offset into its
    // entry; false (`acc.big`) when the size passes u64.
    fn acc_members(self: &mut Self, acc: &mut LayoutAcc, base: u32) bool {
        if !place_members(&mut self.ms, base as usize, acc.is_union, &mut acc.size, &mut acc.align) {
            acc.big = true;
            return false;
        }
        return true;
    }

    fn aggregate_layout(self: &mut Self, dm: ModuleId, dn: NodeId, env: *const LayoutEnv, depth: i32) Layout {
        // The mark names the instantiation, not the declaration: `W<W<i32>>` holds `W<i32>`, which
        // is no cycle. A repeated argument list re-entered under the same declaration is one.
        let mut key = skey_mix(0, dm as u64 << 32 | dn as u64);
        if env != null {
            let ev = unsafe &*env;
            key = skey_mix(key, ev.argm);
            for i in 0..ev.n {
                key = skey_mix(key, ev.args[i as usize]);
            }
        }
        for i in 0..self.active.len() {
            if self.active[i] == key {
                return Layout { ok: false }; // recursive by-value cycle
            }
        }
        self.active.push(key);
        let r = self.aggregate_layout_raw(dm, dn, env, depth);
        let _ = self.active.pop();
        return r;
    }

    fn aggregate_layout_raw(self: &mut Self, dm: ModuleId, dn: NodeId, env: *const LayoutEnv, depth: i32) Layout {
        let ap = self.p().module_ast_const(dm);
        let ast = ap;
        let dkind = ast.at_const(dn).kind;
        if env != null && !self.steps_hold(dm, dn, env) {
            return Layout { ok: false };
        }
        if dkind == NodeKind::NODE_ENUM {
            let e = self.enum_shape(dm, dn, env, depth);
            return Layout { ok: e.ok, size: e.size, align: e.align, unbound: e.unbound };
        }
        if dkind != NodeKind::NODE_STRUCT {
            return Layout { ok: false };
        }
        if ast.ext_agg(dn).is_generative {
            self.pending += 1;
            return Layout { ok: false };
        }
        let is_union = ast.ext_agg(dn).is_union;
        let is_tuple = ast.ext_agg(dn).is_tuple;
        let mut acc = LayoutAcc { is_union: is_union };
        acc.packed = self.attr(dm, dn, AttrKind::ATTR_PACKED) != null;
        let fs = ast.ext(dn).aggregate.members;
        let base = self.ordered(dm, dn, fs, is_tuple, self.ordered_prefix(dm, dn), acc.packed, env, depth, &mut acc);
        if base == NONE {
            return Layout { ok: false, unbound: acc.unbound, big: acc.big };
        }
        let ok = self.acc_members(&mut acc, base);
        self.ms.truncate(base as usize);
        if !ok {
            return Layout { ok: false, unbound: acc.unbound, big: acc.big };
        }
        // `std::int::Int<128>` and `UInt<128>` match C's `__int128` 16-byte natural alignment.
        if !acc.packed && env != null {
            let ev = unsafe &*env;
            if ev.n == 1 {
                let pth = self.p().modules.at(dm as usize).path.as_str();
                if pth == "__std::int" || pth == "std::int" {
                    let sp = ast.at_const(ast.ext_name(dn)).as_data.name.text;
                    let nm = self.p().modules.at(dm as usize).source.as_str().slice(sp.start as usize, sp.end as usize);
                    if nm == "Int" || nm == "UInt" {
                        let mut bits = i128::zero();
                        if self.cval_of(ev.argm, ev.args[0], ev.penv, depth + 1, &mut bits) && len_count(bits) == 128 && acc.align < 16 {
                            acc.align = 16;
                        }
                    }
                }
            }
        }
        if let Some(al) = ast.attr_ref(dn, AttrKind::ATTR_ALIGN) {
            let mut v = al.arg as u64;
            if al.expr {
                // Evaluated by the declaration's own check: before it, the layout is not known yet.
                let av = ast.attr_value(dn, AttrKind::ATTR_ALIGN);
                if !av.ok {
                    self.pending += 1;
                    return Layout { ok: false };
                }
                v = av.v;
            }
            if v > acc.align {
                acc.align = v;
            }
        }
        if acc.align == 0 {
            acc.align = 1;
        }
        return Layout { ok: true, size: round_up(acc.size, acc.align), align: acc.align };
    }

    // A payload enum's shape under `env` (a payload-less enum is its integer, `bare_int`).
    fn enum_shape(self: &mut Self, dm: ModuleId, dn: NodeId, env: *const LayoutEnv, depth: i32) EnumLayout {
        let ap = self.p().module_ast_const(dm);
        let ast = ap;
        let ms = ast.ext(dn).aggregate.members;
        if !ast.enum_has_payload(dn) {
            // An explicit discriminant's integer is known once the enum's check recorded it.
            let b = if !c_enum(self.p(), dm, dn) && ast.enum_explicit(dn) && self.ev != null && !unsafe (&*self.ev).visible_node(
                dm,
                dn,
            ) {
                0u64
            } else {
                (bare_int(self.p(), dm, dn) & ~ENUM_INT_SIGNED) as u64
            };
            if b == 0 {
                self.pending += 1;
                return EnumLayout { ok: false };
            }
            return EnumLayout { ok: true, payload_off: 0, size: b, align: b };
        }
        let mut sv = NODE_NONE;
        let mut nv = NODE_NONE;
        if ast.niche_shape(dn, &mut sv, &mut nv) {
            let pid = ast.list(ast.at_const(sv).as_data.variant.payload)[0];
            if self.niche_on(dm, ast.member_ty(pid), env, depth) {
                let pl = self.member_layout(dm, pid, env, depth);
                if !pl.ok {
                    return EnumLayout { ok: false, unbound: pl.unbound };
                }
                return EnumLayout { ok: true, payload_off: 0, size: pl.size, align: pl.align, niche: true };
            }
        }
        let mut un = LayoutAcc { is_union: true };
        for i in 0..ms.len {
            let mid = ast.list(ms)[i as usize];
            let pl = ast.at_const(mid).as_data.variant.payload;
            if pl.len == 0 {
                continue;
            }
            let mut vs = LayoutAcc {};
            let base = self.ordered(dm, dn, pl, true, self.payload_prefix(dm, dn, pl), false, env, depth, &mut vs);
            if base == NONE {
                return EnumLayout { ok: false, unbound: vs.unbound };
            }
            let ok = self.acc_members(&mut vs, base);
            self.ms.truncate(base as usize);
            if !ok {
                return EnumLayout { ok: false, unbound: vs.unbound };
            }
            vs.size = round_up(vs.size, vs.align);
            if vs.size > un.size {
                un.size = vs.size;
            }
            if vs.align > un.align {
                un.align = vs.align;
            }
        }
        let tag: u64 = if ast.enum_tag_is_byte(dn) {
            1
        } else {
            4
        };
        let poff = round_up(tag, un.align);
        let ssize = poff + un.size;
        let mut salign: u64 = tag;
        if un.align > salign {
            salign = un.align;
        }
        return EnumLayout { ok: true, payload_off: poff, size: round_up(ssize, salign), align: salign };
    }

    /// The byte offset of field decl `fdecl` inside `(m, t)` (structs and struct instances), or -1.
    pub(package) fn field_offset(self: &mut Self, m: ModuleId, t: TypeId, fdecl: NodeId) i64 {
        let y = *self.a(m).type_at(t);
        let mut dm: ModuleId = 0;
        let mut dn = NODE_NONE;
        let mut frame = LayoutEnv { parent: null, pmod: 0, argm: m, n: 0 };
        let mut env: *const LayoutEnv = null;
        if y.kind == TypeKind::TYPE_STRUCT {
            dm = y.module;
            dn = y.as_data.decl;
        } else if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.a(m).instance(y.as_data.inst);
            dm = it.module;
            dn = it.decl;
            frame = inst_frame(self.a(dm), &it, m, null);
            env = &frame;
        } else {
            return -1;
        }
        return self.offset_in(dm, dn, env, fdecl);
    }

    /// The layout of the struct or union `dn` of module `dm`, which has no generic parameters (`defaults`:
    /// none without a default that decides the layout).
    pub(package) fn decl_layout(self: &mut Self, dm: ModuleId, dn: NodeId) Layout {
        return self.aggregate_layout(dm, dn, null, 0);
    }

    /// The byte offset of field `fdecl` of the struct or union `dn` of module `dm`, which has no
    /// generic parameters (`defaults`: none without a default that decides the layout); -1 when it has
    /// no layout.
    pub(package) fn decl_field_offset(self: &mut Self, dm: ModuleId, dn: NodeId, fdecl: NodeId) i64 {
        return self.offset_in(dm, dn, null, fdecl);
    }

    // The byte offset of field `fdecl` of declaration `(dm, dn)` under `env`, or -1.
    fn offset_in(self: &mut Self, dm: ModuleId, dn: NodeId, env: *const LayoutEnv, fdecl: NodeId) i64 {
        let ast = self.p().module_ast_const(dm);
        if ast.at_const(dn).kind != NodeKind::NODE_STRUCT {
            return -1;
        }
        let fs = ast.ext(dn).aggregate.members;
        let mut r: i64 = -1;
        let base = self.members(dm, dn, env);
        if base != NONE {
            for k in base as usize..self.ms.len() {
                if ast.list(fs)[self.ms[k].pos as usize] == fdecl {
                    r = self.ms[k].off as i64;
                }
            }
            self.ms.truncate(base as usize);
        }
        return r;
    }

    // The fields of struct or union `(dm, dn)` under `env` in layout order with their offsets, stacked on
    // `ms` from the returned base (NONE without a layout); the caller truncates.
    fn members(self: &mut Self, dm: ModuleId, dn: NodeId, env: *const LayoutEnv) u32 {
        self.offsets.insert(dm as u64 << 32 | dn as u64);
        let agg = self.a(dm).ext_agg(dn);
        let mut acc = LayoutAcc { is_union: agg.is_union };
        acc.packed = self.attr(dm, dn, AttrKind::ATTR_PACKED) != null;
        let base = self.ordered(
            dm,
            dn,
            agg.members,
            agg.is_tuple,
            self.ordered_prefix(dm, dn),
            acc.packed,
            env,
            1,
            &mut acc,
        );
        if base != NONE && !self.acc_members(&mut acc, base) {
            self.ms.truncate(base as usize);
            return NONE;
        }
        return base;
    }

    /// `decl_members` of struct, union or tuple type `(m, t)`. False when it has no layout.
    pub(package) fn struct_members(self: &mut Self, m: ModuleId, t: TypeId, out: &mut Vector<MemberAt>) bool {
        let y = *self.a(m).type_at(t);
        if y.kind == TypeKind::TYPE_STRUCT {
            return self.decl_members(y.module, y.as_data.decl, null, out);
        }
        if y.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let it = *self.a(m).instance(y.as_data.inst);
        if self.a(it.module).at_const(it.decl).kind != NodeKind::NODE_STRUCT {
            return false;
        }
        let frame = inst_frame(self.a(it.module), &it, m, null);
        return self.decl_members(it.module, it.decl, &frame, out);
    }

    /// The members of struct, union or tuple declaration `(dm, dn)` under `env` in layout order into `out`:
    /// each one's position in the declaration's member list, size, alignment and offset. False when it
    /// has no layout.
    pub(package) fn decl_members(
        self: &mut Self,
        dm: ModuleId,
        dn: NodeId,
        env: *const LayoutEnv,
        out: &mut Vector<MemberAt>,
    ) bool {
        let base = self.members(dm, dn, env);
        if base == NONE {
            return false;
        }
        for k in base as usize..self.ms.len() {
            out.push(self.ms[k]);
        }
        self.ms.truncate(base as usize);
        return true;
    }

    /// The C shape of a payload enum `(m, t)`; `ok` false for non-enums or unlayoutable payloads.
    pub(package) fn enum_layout(self: &mut Self, m: ModuleId, t: TypeId) EnumLayout {
        let y = *self.a(m).type_at(t);
        if y.kind == TypeKind::TYPE_ENUM {
            return self.enum_shape(y.module, y.as_data.decl, null, 0);
        }
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.a(m).instance(y.as_data.inst);
            let da = self.a(it.module);
            if da.at_const(it.decl).kind != NodeKind::NODE_ENUM {
                return EnumLayout { ok: false };
            }
            let frame = inst_frame(da, &it, m, null);
            if !self.steps_hold(it.module, it.decl, &frame) {
                return EnumLayout { ok: false };
            }
            return self.enum_shape(it.module, it.decl, &frame, 0);
        }
        return EnumLayout { ok: false };
    }

    /// The bytes a value of variant `vdecl` of enum `(m, t)` occupies from the value's start: its
    /// tag and its own payload. The whole value for a niche enum (the payload holds the discriminant)
    /// and for an enum without payloads; -1 when `(m, t)` has no layout.
    pub(package) fn variant_extent(self: &mut Self, m: ModuleId, t: TypeId, vdecl: NodeId) i64 {
        let y = *self.a(m).type_at(t);
        let mut frame = LayoutEnv { parent: null, pmod: 0, argm: m, n: 0 };
        let mut env: *const LayoutEnv = null;
        let mut dm: ModuleId = y.module;
        let mut dn = NODE_NONE;
        if y.kind == TypeKind::TYPE_ENUM {
            dn = y.as_data.decl;
        } else if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.a(m).instance(y.as_data.inst);
            dm = it.module;
            dn = it.decl;
            if self.a(dm).at_const(dn).kind != NodeKind::NODE_ENUM {
                return -1;
            }
            frame = inst_frame(self.a(dm), &it, m, null);
            if !self.steps_hold(dm, dn, &frame) {
                return -1;
            }
            env = &frame;
        } else {
            return -1;
        }
        let el = self.enum_shape(dm, dn, env, 0);
        if !el.ok {
            return -1;
        }
        let ast = self.p().module_ast_const(dm);
        if el.niche || !ast.enum_has_payload(dn) {
            return el.size as i64;
        }
        let tag: i64 = if ast.enum_tag_is_byte(dn) {
            1
        } else {
            4
        };
        let pl = ast.at_const(vdecl).as_data.variant.payload;
        let mut vs = LayoutAcc {};
        let base = self.ordered(dm, dn, pl, true, self.payload_prefix(dm, dn, pl), false, env, 0, &mut vs);
        if base == NONE {
            return -1;
        }
        let ok = self.acc_members(&mut vs, base);
        self.ms.truncate(base as usize);
        if !ok {
            return -1;
        }
        if vs.size == 0 {
            return tag;
        }
        return el.payload_off as i64 + vs.size as i64;
    }
}
