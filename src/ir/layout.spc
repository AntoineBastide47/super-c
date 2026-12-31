// Target-driven type layout service: computes size, alignment, field offsets, and enum/niche
// shapes from types, declaration attributes, and `Target` (never host `sizeof`), shared by CTFE,
// C emission, and LIR lowering. Caches env-free concrete queries per `(module, type)` and breaks
// recursive by-value cycles via an active-instantiation stack.
import ast::ast as *;
import module::loader as loader;
import ir::interp as iri;
import target::table as tgt;
import std::spec::arith as arith;

/// Immutable target ABI parameters; pointer width is the only varying axis across current targets.
pub(package) struct Target {
    pub(package) ptr: u64, /// pointer size and alignment in bytes
}

/// Return the target layout parameters for `target::table::ISAS` index `arch` (`-1` defaults to 64-bit).
pub(package) const fn target_for(arch: i32) Target {
    return Target { ptr: tgt::isa(arch).ptr_bytes };
}

/// Layout result: `unbound` marks an incomplete generic env; `big` marks overflow past target `isize::MAX`.
pub(package) struct Layout {
    pub(package) ok: bool,
    pub(package) size: u64,
    pub(package) align: u64,
    pub(package) unbound: bool,
    pub(package) big: bool,
}

/// Generic substitution frame binding `pmod` parameters to `argm` argument types.
/// Missing parameters walk `parent`; bound arguments evaluate under `penv`, which can differ when
/// a substitution stack hides a binding's own group from its payload.
pub(package) struct LayoutEnv {
    pub(package) parent: *const LayoutEnv,
    pub(package) penv: *const LayoutEnv,
    pub(package) pmod: ModuleId,
    pub(package) params: [NodeId; 8],
    pub(package) argm: ModuleId,
    pub(package) args: [TypeId; 8],
    pub(package) n: u8,
}

// Running size/alignment accumulator threaded across struct and union field layout placement.
struct LayoutAcc {
    pub(package) size: u64,
    pub(package) align: u64,
    pub(package) packed: bool,
    pub(package) is_union: bool,
    pub(package) unbound: bool, // hit an unresolved generic parameter or symbolic array length
    pub(package) big: bool, // size exceeded `u64::MAX`
}

/// Payload-carrying enum ABI shape: `{ tag; union payload; }` with 1-byte or 4-byte tag,
/// or `{ union payload; }` at offset 0 when `niche` is true.
pub(package) struct EnumLayout {
    pub(package) unbound: bool,
    pub(package) ok: bool,
    pub(package) payload_off: u64,
    pub(package) size: u64,
    pub(package) align: u64,
    pub(package) niche: bool,
}

/// Niche classification shared identically by layout, C emission, and LIR lowering.
pub(package) const NK_NONE: u8 = 0; /// no niche; explicit tag required
pub(package) const NK_REF: u8 = 1; /// non-null reference (`0` is `none`)
pub(package) const NK_BOX: u8 = 2; /// non-`dyn` `Box` pointer (`null` is `none`)
pub(package) const NK_BOOL: u8 = 3; /// `bool` byte (`2` is `none`)
pub(package) const NK_ENUM: u8 = 4; /// non-C payload-less enum (`variant_count` is `none`)
pub(package) const NK_VIEW: u8 = 5; /// `str`/`[]T`/`[]mut T` length (`usize::MAX` is `none`)
pub(package) const NK_RANGE: u8 = 6; /// unsigned integer range pattern with a free value
pub(package) const NK_IRANGE: u8 = 7; /// signed integer range pattern (`none` sign-extended)
pub(package) const NK_TAG: u8 = 8; /// variant pattern on tagged payload enum
pub(package) const NK_DISC: u8 = 9; /// variant pattern on payload-less enum
pub(package) const NK_NEST: u8 = 10; /// variant pattern on niche enum (`Niche.pm`/`pt` names payload)

/// Cached prelude declaration lookups (`Box`, `Slice`, `SliceMut`, `str`) used to detect built-in niches.
pub(package) struct NicheDecls {
    pub(package) boxd: loader::LookupHit,
    pub(package) slice: loader::LookupHit,
    pub(package) slice_mut: loader::LookupHit,
    pub(package) strd: loader::LookupHit,
}

extend NicheDecls as Copy {}

pub(package) fn niche_decls(p: &loader::Package) NicheDecls {
    return NicheDecls {
        boxd: p.prelude_lookup("Box", true),
        slice: p.prelude_lookup("Slice", true),
        slice_mut: p.prelude_lookup("SliceMut", true),
        strd: p.prelude_lookup("str", true),
    };
}

const fn is_decl(h: loader::LookupHit, m: ModuleId, n: NodeId) bool {
    return h.node != NODE_NONE && h.mid == m && h.node == n;
}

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

/// Discriminant niche descriptor: payload byte offset, width, and sentinel bit pattern for `none`.
pub(package) struct Niche {
    pub(package) kind: u8,
    pub(package) off: u32,
    pub(package) bytes: u32,
    pub(package) none: u64,
    pub(package) pm: ModuleId,
    pub(package) pt: TypeId,
}

extend Niche as Copy {}

pub(package) const NO_NICHE: Niche = Niche { kind: NK_NONE, off: 0, bytes: 0, none: 0 };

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

/// Compute the discriminant tag of variant `idx` in enum `(dm, dn)` into `tag` (`neg` set if any
/// tag is negative, making reads `i32` rather than `u32`); returns false if an explicit value fails to fold.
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

/// Return the integer width encoding for payload-less enum `(dm, dn)` (`0` if explicit discriminants
/// are not yet checked); `extern` and C-read enums stay C `int`, others use the tightest integer.
pub(package) fn bare_int(p: &loader::Package, dm: ModuleId, dn: NodeId) u8 {
    if c_enum(p, dm, dn) {
        return 4 | ENUM_INT_SIGNED;
    }
    return p.module_ast_const(dm).enum_int(dn);
}

fn c_enum(p: &loader::Package, dm: ModuleId, dn: NodeId) bool {
    return p.module_ast_const(dm).ext_agg(dn).is_extern || p.c_shaped.contains(&(dm as u64 << 32 | dn as u64));
}

const NONE: u32 = 0xFFFFFFFF;

/// Sentinel from `ordered_prefix` indicating all fields retain their declared order.
pub(package) const ORDER_ALL: u32 = 0xFFFFFFFF;

/// Laid-out aggregate member record pairing original declaration index `pos` with its computed size, alignment, and byte offset.
pub(package) struct MemberAt {
    pub(package) pos: u32,
    pub(package) size: u64,
    pub(package) align: u64,
    pub(package) off: u64,
}

extend MemberAt as Copy {}

// Depth bound against checker-reported infinite generic instantiations; finite types stay far below
// (`256` max instance nesting and `64` max by-value aggregate nesting).
const MAX_DEPTH: i32 = 1024;

/// Reorder `ms[from..]` into canonical layout order: keep the first `prefix` fields in place, then
/// sort remaining fields stably by descending alignment.
pub(package) fn sort_members(ms: &mut Vector<MemberAt>, from: usize, prefix: u32) {
    let end = ms.len();
    let first = from + pick(prefix as usize > end - from, end - from, prefix as usize);
    if end - first < 2 {
        return;
    }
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

/// Assign byte offsets to `ms[from..]` (all `0` for a union) and write total `size` and `align`;
/// returns false on `u64` size overflow.
pub(package) fn place_members(ms: &mut Vector<MemberAt>, from: usize, is_union: bool, size: &mut u64, align: &mut u64) bool {
    for k in from..ms.len() {
        let f = ms[k];
        if is_union {
            *size = size.max(f.size);
        } else {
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

pub(package) const fn round_up(v: u64, a: u64) u64 {
    if a <= 1 {
        return v;
    }
    return (v + a - 1) / a * a;
}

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

lemma place_step(s: u64, al: u64, sz: u64)
    requires al >= 1 && al < 0x8000000000000000 && sz < 0x8000000000000000 && s <= 0xFFFFFFFFFFFFFFFF - al - sz
    ensures s <= round_up(s, al) && round_up(s, al) % al == 0 && round_up(s, al) <= 0xFFFFFFFFFFFFFFFF - sz
{
    round_up_holds(s, al);
}

@prove_exhaustive
lemma pow2_divides(i: u32, j: u32)
    requires i <= j && j < 64
    ensures (1u64 << j) % (1u64 << i) == 0
{}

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

lemma round_up_idempotent(v: u64, a: u64)
    requires a >= 1 && v <= 0xFFFFFFFFFFFFFFFF - a && v % a == 0
    ensures round_up(v, a) == v
{
    round_up_holds(v, a);
    multiple_unique(v, a, round_up(v, a), v);
}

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

lemma round_up_pow2_eq(v: u64, k: u32)
    requires k < 64 && v <= 0xFFFFFFFFFFFFFFFF - (1u64 << k)
    ensures round_up(v, 1u64 << k) == (v + (1u64 << k) - 1 & ~((1u64 << k) - 1))
{
    let a = 1u64 << k;
    round_up_holds(v, a);
    mask_round_holds(v, k);
    multiple_unique(v, a, round_up(v, a), v + a - 1 & ~(a - 1));
}

@prove_exhaustive
lemma pow2_max_divides(i: u32, j: u32)
    requires i < 64 && j < 64
    ensures ((1u64 << i).max(1u64 << j) & (1u64 << i).max(1u64 << j) - 1) == 0
    ensures (1u64 << i).max(1u64 << j) % (1u64 << i) == 0
    ensures (1u64 << i).max(1u64 << j) % (1u64 << j) == 0
{}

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

/// Stateful layout cache and query service bound to one `Package`.
/// `moved`, `resized`, and `offsets` record `(module << 32 | node)` declarations whose layout order
/// changed or whose offsets were observed (freezing them against later C-layout changes).
pub(package) struct Svc {
    pub(package) pkg: *const loader::Package,
    cache: Map<u64, Layout>,
    active: Vector<u64>,
    steps: Vector<ConstStep>,
    ms: Vector<MemberAt>,
    pending: u32,
    pub(package) moved: Set<u64>,
    pub(package) resized: Set<u64>,
    pub(package) offsets: Set<u64>,
    pub(package) ev: *const iri::Interp,
    nd: NicheDecls,
    box_on: bool,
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

    /// Clear the layout cache after a checkpoint that renumbers provisional `TypeId`s.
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
            self.pending += 1;
            return Layout { ok: false };
        }
        return self.layout_of(m, t, env, depth);
    }

    fn len_of(self: &Self, m: ModuleId, lt: TypeId, env: *const LayoutEnv, depth: i32) i64 {
        let mut v = i128::zero();
        if !self.cval_of(m, lt, env, depth, &mut v) {
            return -1;
        }
        return len_count(v);
    }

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
        return l.finish(sum, self.tgt().ptr == 4, out);
    }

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

    /// Compute size and alignment of `(m, t)` under the target ABI (`ok == false` if opaque, header,
    /// unbound generic, or recursive by-value cycle).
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
        // Mix `(module << 32 | type)` because unmixed keys collide across modules under identity u64 hashing.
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

    // Compute uncached ABI size and alignment for type `(m, t)` under generic substitution chain `env`.
    // Termination: bounded by `MAX_DEPTH` in `layout_of`; sets `unbound` for open generic params/lengths,
    // `big` on `u64` overflow, and increments `self.pending` when `@layout`/`@c_value` attrs are not yet evaluated.
    fn layout_raw(self: &mut Self, m: ModuleId, t: TypeId, env: *const LayoutEnv, depth: i32) Layout {
        // Phase 1: scalar builtins, closures, pointers/references, `dyn` fat pointers, and `@layout`/`@c_value` opaques.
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
            let w = self.tgt().ptr;
            return Layout { ok: true, size: 2 * w, align: w };
        }
        if y.kind == TypeKind::TYPE_OPAQUE {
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
        // Phase 2: fixed/symbolic arrays and SIMD vectors/masks (checked against `u64` size overflow).
        if y.kind == TypeKind::TYPE_ARRAY {
            let el = self.layout_of(m, y.as_data.arr.elem, env, depth + 1);
            if !el.ok {
                return Layout { ok: false, unbound: el.unbound, big: el.big };
            }
            if el.size == 0 {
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
                return Layout { ok: false, big: true };
            }
            return Layout { ok: true, size: el.size * n as u64, align: el.align };
        }
        if y.is_vec() {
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
        // Phase 3: generic parameters (walk `env` chain, then optional concrete defaults) and aggregates/instances.
        if y.kind == TypeKind::TYPE_GENERIC {
            let mut e = env;
            while e != null {
                let ev = unsafe &*e;
                for i in 0..ev.n {
                    if ev.pmod == y.module && ev.params[i as usize] == y.as_data.decl {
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
            if self.p().has_gen_syntax && y.kind == TypeKind::TYPE_STRUCT && (t & TYPE_PROV) == 0 {
                let gm = self.p().gen_ty_of(t);
                if gm != TYPE_NONE && gm != t {
                    return self.layout_of(m, gm, null, depth + 1);
                }
            }
            return self.aggregate_layout(y.module, y.as_data.decl, null, depth + 1);
        }
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.a(m).instance(y.as_data.inst);
            if !self.has_ast(it.module) {
                return Layout { ok: false };
            }
            if self.p().has_gen_syntax && self.a(it.module).at_const(it.decl).kind == NodeKind::NODE_STRUCT && self.a(
                it.module,
            ).ext_agg(it.decl).is_generative {
                let gm = self.resolve_gen_inst(m, t, &it, env, depth + 1);
                if gm != TYPE_NONE && gm != t {
                    return self.layout_of(m, gm, null, depth + 1);
                }
            }
            let frame = inst_frame(self.a(it.module), &it, m, env);
            return self.aggregate_layout(it.module, it.decl, &frame, depth + 1);
        }
        return Layout { ok: false };
    }

    // Read-only lookup of a synthesized generative struct (`gen_ty_map`) by grounding `it`'s type
    // arguments under `env` against the frozen package `TypePool` without mutating it.
    fn resolve_gen_inst(self: &Self, m: ModuleId, t: TypeId, it: &TyInstance, env: *const LayoutEnv, depth: i32) TypeId {
        if (t & TYPE_PROV) == 0 {
            let direct = self.p().gen_ty_of(t);
            if direct != TYPE_NONE {
                return direct;
            }
        }
        let mut git = TyInstance { module: it.module, decl: it.decl, n: it.n };
        for i in 0..it.n {
            let g = self.ground_ty_ro(m, it.args[i as usize], env, depth + 1);
            if g == TYPE_NONE {
                return TYPE_NONE;
            }
            git.args[i as usize] = g;
        }
        let tt = self.p().tt.deref().get_ref();
        let idx = tt.find_inst(&git);
        if idx < 0 {
            return TYPE_NONE;
        }
        let ny = Ast::ty_canon(
            &Ty { kind: TYPE_INSTANCE, concrete: true, module: git.module, as_data: TyAs { inst: idx as u32 } },
        );
        let hit = tt.find_ty(&ny);
        if hit < 0 {
            return TYPE_NONE;
        }
        return self.p().gen_ty_of(hit as TypeId);
    }

    fn ground_ty_ro(self: &Self, m: ModuleId, t: TypeId, env: *const LayoutEnv, depth: i32) TypeId {
        if depth > MAX_DEPTH || t == TYPE_NONE {
            return TYPE_NONE;
        }
        let tt = self.p().tt.deref().get_ref();
        if (t & TYPE_PROV) == 0 && self.a(m).type_concrete(t) {
            let gm = self.p().gen_ty_of(t);
            return pick(gm != TYPE_NONE, gm, t);
        }
        let y = *self.a(m).type_at(t);
        if y.kind == TypeKind::TYPE_GENERIC {
            let mut e = env;
            while e != null {
                let ev = unsafe &*e;
                for i in 0..ev.n {
                    if ev.pmod == y.module && ev.params[i as usize] == y.as_data.decl {
                        let r = self.ground_ty_ro(ev.argm, ev.args[i as usize], ev.penv, depth + 1);
                        if r != TYPE_NONE {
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
                        let tk = pick(k == NodeKind::NODE_STRUCT, TypeKind::TYPE_STRUCT, TypeKind::TYPE_ENUM);
                        let ny = Ast::ty_canon(
                            &Ty { kind: tk, concrete: true, module: d.module, as_data: TyAs { decl: d.node } },
                        );
                        let hit = tt.find_ty(&ny);
                        return pick(hit >= 0, hit as TypeId, TYPE_NONE);
                    }
                }
            }
            return TYPE_NONE;
        }
        if y.kind == TypeKind::TYPE_CONST_EXPR {
            let mut v = i128::zero();
            if !self.cval_of(m, t, env, depth + 1, &mut v) {
                return TYPE_NONE;
            }
            let l = *self.a(m).const_lin_at(y.as_data.inst);
            let ny = Ast::ty_canon(
                &Ty {
                    kind: TYPE_CONST,
                    qualifier: l.to as u8,
                    concrete: true,
                    module: 0,
                    as_data: TyAs { value: cval_bits(v) },
                },
            );
            let hit = tt.find_ty(&ny);
            return pick(hit >= 0, hit as TypeId, TYPE_NONE);
        }
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_SLICE {
            let ne = self.ground_ty_ro(m, y.as_data.elem, env, depth + 1);
            if ne == TYPE_NONE {
                return TYPE_NONE;
            }
            let mut ny = y;
            ny.as_data.elem = ne;
            ny.concrete = true;
            let cy = Ast::ty_canon(&ny);
            let hit = tt.find_ty(&cy);
            return pick(hit >= 0, hit as TypeId, TYPE_NONE);
        }
        if y.arr_like() {
            let ne = self.ground_ty_ro(m, y.as_data.arr.elem, env, depth + 1);
            if ne == TYPE_NONE {
                return TYPE_NONE;
            }
            let mut ny = y;
            if y.arr_sym() || y.is_vec() {
                let nl = self.ground_ty_ro(m, y.as_data.arr.len, env, depth + 1);
                if nl == TYPE_NONE {
                    return TYPE_NONE;
                }
                let ly = *tt.at(nl as usize);
                ny = array_ty(y.kind, ne, nl, &ly);
            } else {
                ny.as_data.arr.elem = ne;
            }
            ny.concrete = true;
            let cy = Ast::ty_canon(&ny);
            let hit = tt.find_ty(&cy);
            return pick(hit >= 0, hit as TypeId, TYPE_NONE);
        }
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.a(m).instance(y.as_data.inst);
            let mut git = TyInstance { module: it.module, decl: it.decl, n: it.n };
            for i in 0..it.n {
                let g = self.ground_ty_ro(m, it.args[i as usize], env, depth + 1);
                if g == TYPE_NONE {
                    return TYPE_NONE;
                }
                git.args[i as usize] = g;
            }
            let mut v = tt.vec_of(git.module, git.decl, git.args[0..git.n as usize]);
            if v.kind != TypeKind::TYPE_ERROR {
                v.concrete = true;
                let cv = Ast::ty_canon(&v);
                let hit = tt.find_ty(&cv);
                return pick(hit >= 0, hit as TypeId, TYPE_NONE);
            }
            let idx = tt.find_inst(&git);
            if idx < 0 {
                return TYPE_NONE;
            }
            let ny = Ast::ty_canon(
                &Ty { kind: TYPE_INSTANCE, concrete: true, module: git.module, as_data: TyAs { inst: idx as u32 } },
            );
            let hit = tt.find_ty(&ny);
            if hit < 0 {
                return TYPE_NONE;
            }
            let tid = hit as TypeId;
            let gm = self.p().gen_ty_of(tid);
            return pick(gm != TYPE_NONE, gm, tid);
        }
        if y.kind == TypeKind::TYPE_BUILTIN || y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM || y.kind == TypeKind::TYPE_CONST {
            let mut ny = y;
            ny.concrete = true;
            let cy = Ast::ty_canon(&ny);
            let hit = tt.find_ty(&cy);
            return pick(hit >= 0, hit as TypeId, TYPE_NONE);
        }
        return TYPE_NONE;
    }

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

    /// Return the leading field count of `(dm, dn)` that keeps declared order (`ORDER_ALL` for unions,
    /// header types, `@packed`/`@ordered` structs, and C-read types).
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

    pub(package) fn payload_prefix(self: &Self, dm: ModuleId, dn: NodeId, pl: NodeList) u32 {
        if self.p().c_shaped.contains(&(dm as u64 << 32 | dn as u64)) {
            return ORDER_ALL;
        }
        return field_prefix(self.a(dm), pl);
    }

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

    fn acc_members(self: &mut Self, acc: &mut LayoutAcc, base: u32) bool {
        if !place_members(&mut self.ms, base as usize, acc.is_union, &mut acc.size, &mut acc.align) {
            acc.big = true;
            return false;
        }
        return true;
    }

    fn aggregate_layout(self: &mut Self, dm: ModuleId, dn: NodeId, env: *const LayoutEnv, depth: i32) Layout {
        // Key cycles by instantiation `(dm, dn, args)`, not declaration alone, so finite nesting like `W<W<i32>>` succeeds.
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
                return Layout { ok: false };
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
        if !acc.packed && env != null {
            // `std::int::Int<128>` and `UInt<128>` match C `__int128` 16-byte natural alignment.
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

    fn enum_shape(self: &mut Self, dm: ModuleId, dn: NodeId, env: *const LayoutEnv, depth: i32) EnumLayout {
        let ap = self.p().module_ast_const(dm);
        let ast = ap;
        let ms = ast.ext(dn).aggregate.members;
        if !ast.enum_has_payload(dn) {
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

    /// Return byte offset of field `fdecl` in struct `(m, t)`, or `-1` if unlayoutable or absent.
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

    pub(package) fn decl_layout(self: &mut Self, dm: ModuleId, dn: NodeId) Layout {
        return self.aggregate_layout(dm, dn, null, 0);
    }

    /// Return byte offset of field `fdecl` in non-generic aggregate `(dm, dn)`, or `-1` on failure.
    pub(package) fn decl_field_offset(self: &mut Self, dm: ModuleId, dn: NodeId, fdecl: NodeId) i64 {
        return self.offset_in(dm, dn, null, fdecl);
    }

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

    /// Return the bytes occupied by variant `vdecl` from the start of enum `(m, t)` (full enum size for
    /// niche or payload-less enums), or `-1` when `(m, t)` has no layout.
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
