// Switch lowering for the native backends (LLVM's SwitchLowering). A dense switch (`switch_span`) whose
// edges all pass one block constants, or of at least TABLE_MIN clusters, stays: the backends read the
// constants from a table in memory (`switch_lookup`) or branch through a table. A switch whose
// edges all pass one block a constant each, the constants packed into 64 bits, is a table in a register
// (LLVM's bitmap lookup table): `x - lo <=u span` selects the constant shifted out of it, else the
// default's. Else the cases, sorted by value, form clusters of consecutive values that leave by one edge,
// each a range `x - lo <=u n`; a group of clusters within 64 values, of at most 3 edges that would take
// enough comparisons (`bit_testable`), is a bit test (`(mask >> (x - lo)) & 1` per edge, one block for one
// edge); more than LEAF clusters split by a comparison
// with the middle one's low value, a binary search. The tests are branches between new blocks. A switch of
// at most LEAF values that forms no range nor bit test stays: the backends' compare chain mispredicts less
// than a search on unpredictable values.
import lir::ir as *;
import ast::ast as ast;

// A bit test spans fewer than BT_SPAN values.
const BT_SPAN: u64 = 64;
// At most LEAF clusters are tested one after another.
const LEAF: usize = 8;

// The values `lo` to `hi` (unsigned in the switched type) that leave by edge `e`.
struct Cl {
    lo: u64,
    hi: u64,
    e: u32,
}

/// Lower each `switch` of body `b` (pointers of `ptr` bytes) that has a range or more than LEAF values, for a
/// backend that reads tables of constants and branches through tables whose entries pass arguments when
/// `tables` (`Package.switch_tables`). Whether any.
pub(package) fn lower(b: &mut Body, ptr: u32, tables: bool) bool {
    let nb = b.blocks.len();
    let mut any = false;
    for k in 0..nb {
        let bk = b.blocks[k];
        if bk.len != 0 && b.insts[(bk.start + bk.len - 1) as usize].op == O_SWITCH {
            any = lower_one(b, k as u32, ptr, tables) || any;
        }
    }
    return any;
}

// The switch ending block `k` as a tree of tests (the module comment), when it has a range or more than
// LEAF values. Whether it did.
fn lower_one(b: &mut Body, k: u32, ptr: u32, tables: bool) bool {
    let bk = b.blocks[k as usize];
    let at = bk.start + bk.len - 1;
    let t = b.insts[at as usize];
    let ty = b.type_of(t.a);
    if !is_int(ty) || ty == T_I128 {
        return false;
    }
    let bits = type_bits(ty, ptr);
    let all = if bits >= 64 {
        u64::MAX
    } else {
        (1u64 << bits as u64) - 1
    };
    let n = t.aux as u32;
    let dflt = b.switch_edge(t, n);
    // A case past the greatest value the switched one takes never runs.
    let top = top_of(b, t.a, all, ptr, 2, true);
    // Per value its first case's edge; a case that leaves as the default does needs no test.
    let mut first = Map::<u64, u32>::new();
    let mut vals = Vector::<u64>::new();
    for q in 0..n {
        let v = b.words[(t.b + q) as usize] & all;
        if v <= top && first.get(&v).is_none() {
            first.insert(v, b.switch_edge(t, q));
            vals.push(v);
        }
    }
    vals.sort();
    let mut cls = Vector::<Cl>::new();
    let mut nv: usize = 0;
    for q in 0..vals.len() {
        let v = vals[q];
        let e = *first.get(&v).unwrap();
        if same_edge(b, e, dflt) {
            continue;
        }
        nv += 1;
        let m = cls.len();
        if m != 0 && cls[m - 1].hi + 1 == v && same_edge(b, cls[m - 1].e, e) {
            cls.index_mut(m - 1).hi = v;
        } else {
            cls.push(Cl { lo: v, hi: v, e: e });
        }
    }
    let sw = Sw {
        x: t.a,
        ty: ty,
        loc: b.locs[at as usize],
        inl: inl_of(b, at),
        flags: bk.flags & BLOCK_RARE,
        dflt: dflt,
        top: top,
    };
    let lin = linear_table(b, &sw, &vals, &first, ptr);
    if lin != NONE {
        b.insts[at as usize] = Inst { op: O_JMP, ty: T_NONE, aux: 0, a: lin, b: 0, c: 0 };
        return true;
    }
    // Sub-byte bitmaps (1/2/4-bit entries packed in one u64) beat a memory lookup table; wider tables
    // (8..64-bit entries) defer to `switch_lookup` so dense byte/word tables stay in rodata.
    let sub_tab = table(b, &sw, &vals, &first, ptr, 4);
    if sub_tab != NONE {
        b.insts[at as usize] = Inst { op: O_JMP, ty: T_NONE, aux: 0, a: sub_tab, b: 0, c: 0 };
        return true;
    }
    // A dense switch the backends lower to a table stays: one of values (`switch_lookup`), or one of
    // branches for TABLE_MIN or more clusters; without `tables`, one of branches whose cases pass nothing.
    let mut lk = Lookup::new();
    let mut lo: u64 = 0;
    let mut span: u32 = 0;
    let mut bare = true;
    for q in 0..n + 1 {
        bare = bare && b.edge_nargs(b.switch_edge(t, q)) == 0;
    }
    if cls.len() >= TABLE_MIN as usize && (tables || bare) && switch_span(b, t, bits, &mut lo, &mut span) || tables && switch_lookup(
        b,
        t,
        bits,
        ptr,
        true,
        &mut lk,
    ) {
        return false;
    }
    let tab = table(b, &sw, &vals, &first, ptr, 64);
    if tab != NONE {
        b.insts[at as usize] = Inst { op: O_JMP, ty: T_NONE, aux: 0, a: tab, b: 0, c: 0 };
        return true;
    }
    if cls.len() == nv && nv <= LEAF && nv != 0 && !bit_testable(b, &cls, 0, cls.len()) {
        return false;
    }
    let root = build(b, &sw, &cls, 0, cls.len(), 0, top);
    b.insts[at as usize] = Inst { op: O_JMP, ty: T_NONE, aux: 0, a: root, b: 0, c: 0 };
    return true;
}

/// The entries of a table of symbol addresses (`symbol_table`): per entry its package symbol and addend;
/// the block whose one parameter takes the entry, NONE when the entry returns.
pub(package) struct SymTable {
    pub(package) min: u64,
    pub(package) span: u32,
    pub(package) to: u32,
    pub(package) syms: Vector<u32>,
    pub(package) adds: Vector<i64>,
}

extend SymTable {
    pub(package) fn new() SymTable {
        return SymTable { min: 0, span: 0, to: NONE, syms: Vector::<u32>::new(), adds: Vector::<i64>::new() };
    }
}

/// Whether switch `t` of `b` (its value `bits` wide) takes table `st` of symbol addresses (LLVM's switch
/// to lookup table): dense cases (`switch_span`) that all give a `symaddr` one way (`sym_arg`); an entry
/// no case takes holds the default's when the default gives one so too, else the switch takes no table.
/// Values past the table take the default's edge.
pub(package) fn symbol_table(b: &Body, t: Inst, bits: u32, st: &mut SymTable) bool {
    if !switch_span(b, t, bits, &mut st.min, &mut st.span) {
        return false;
    }
    let n = t.aux as u32;
    let (_, to) = sym_arg(b, b.switch_edge(t, 0));
    let m = if bits == 64 {
        ~0u64
    } else {
        (1u64 << bits as u64) - 1
    };
    let (dv, dto) = sym_arg(b, b.switch_edge(t, n));
    let mut at = Vector::<Value>::with_capacity(st.span as usize);
    for _ in 0..st.span {
        at.push(ast::pick(dto == to, dv, VNONE));
    }
    for k in 0..n {
        let (v, kto) = sym_arg(b, b.switch_edge(t, k));
        if v == VNONE || kto != to {
            return false;
        }
        at[(b.words[(t.b + k) as usize].wrapping_sub(st.min) & m) as usize] = v;
    }
    st.to = to;
    st.syms.truncate(0);
    st.adds.truncate(0);
    for x in 0..st.span {
        let v = at[x as usize];
        if v == VNONE {
            return false;
        }
        let s = b.insts[v as usize];
        st.syms.push(b.syms[s.a as usize]);
        st.adds.push(s.b as i32);
    }
    return true;
}

// The `symaddr` edge `e` of `b` gives and how: the one argument it passes a block of one pointer parameter
// (that block), or the value its block of that one instruction returns (NONE); (VNONE, NONE) else.
const fn sym_arg(b: &Body, e: u32) (Value, u32) {
    let j = b.edge_target(e);
    let jb = b.blocks[j as usize];
    if b.edge_nargs(e) == 1 && jb.param_len == 1 && b.params[jb.param_start as usize] == T_PTR {
        let v = b.edge_arg(e, 0);
        if (v & (VPARAM | VFLAG)) == 0 && v != VNONE && b.insts[v as usize].op == O_SYMADDR {
            return (v, j);
        }
    }
    if b.edge_nargs(e) == 0 && jb.param_len == 0 && jb.len == 2 && b.insts[jb.start as usize].op == O_SYMADDR {
        let r = b.insts[(jb.start + 1) as usize];
        if r.op == O_RET && r.a == jb.start {
            return (jb.start, NONE);
        }
    }
    return (VNONE, NONE);
}

/// Switch ending block `k` of `b` as table `st` (data symbol `tab` of the package, pointers of `ptr`
/// bytes): the switched value less the table's least case, compared with the entries in its type, then
/// below them its entry loaded for the parameter or returned; else the default's edge.
pub(package) fn use_symbol_table(b: &mut Body, k: u32, st: &SymTable, tab: u32, ptr: u32) {
    let bk = b.blocks[k as usize];
    let at = bk.start + bk.len - 1;
    let t = b.insts[at as usize];
    let ty = b.type_of(t.a);
    let bits = type_bits(ty, ptr);
    let all = if bits >= 64 {
        u64::MAX
    } else {
        (1u64 << bits as u64) - 1
    };
    let top = top_of(b, t.a, all, ptr, 2, false);
    let sw = Sw {
        x: t.a,
        ty: ty,
        loc: b.locs[at as usize],
        inl: inl_of(b, at),
        flags: bk.flags & BLOCK_RARE,
        dflt: b.switch_edge(t, t.aux),
        top: top,
    };
    let it = ast::pick(ptr == 8, T_I64, T_I32);
    let covered = st.min == 0 && top < st.span as u64 || edge_unreachable(b, sw.dflt);
    let ld = b.add_block([]);
    b.blocks.index_mut(ld as usize).flags = sw.flags;
    let mut x = sw.x;
    let entry = if covered {
        ld
    } else {
        let ck = b.add_block([]);
        b.blocks.index_mut(ck as usize).flags = sw.flags;
        b.begin(ck);
        if st.min != 0 {
            let lo = konst(b, &sw, ty, st.min);
            x = emit(b, &sw, Inst { op: O_SUB, ty: ty, aux: 0, a: x, b: lo, c: VNONE });
        }
        let n = konst(b, &sw, ty, st.span);
        let inb = emit(b, &sw, Inst { op: O_ICMP, ty: T_I8, aux: C_ULT, a: x, b: n, c: VNONE });
        let el = b.edge(ld, []);
        let _ = emit(b, &sw, Inst { op: O_BR, ty: T_NONE, aux: 0, a: inb, b: el, c: sw.dflt });
        ck
    };
    b.begin(ld);
    if type_bits(ty, ptr) < type_bits(it, ptr) {
        x = emit(b, &sw, Inst { op: O_ZEXT, ty: it, aux: 0, a: x, b: VNONE, c: VNONE });
    } else if type_bits(ty, ptr) > type_bits(it, ptr) {
        x = emit(b, &sw, Inst { op: O_TRUNC, ty: it, aux: 0, a: x, b: VNONE, c: VNONE });
    }
    let r = b.ref_sym(tab);
    let base = emit(b, &sw, Inst { op: O_SYMADDR, ty: T_PTR, aux: 0, a: r, b: 0, c: VNONE });
    let p = emit(b, &sw, Inst { op: O_PTRADD, ty: T_PTR, aux: ptr as u16, a: base, b: x, c: 0 });
    let v = emit(b, &sw, Inst { op: O_LOAD, ty: T_PTR, aux: ptr.trailing_zeros() as u16, a: p, b: VNONE, c: 0 });
    if st.to == NONE {
        let _ = emit(b, &sw, Inst { op: O_RET, ty: T_NONE, aux: 0, a: v, b: VNONE, c: VNONE });
    } else {
        let args = [v];
        let et = b.edge(st.to, args[0..1]);
        let _ = emit(b, &sw, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: et, b: VNONE, c: VNONE });
    }
    b.insts[at as usize] = Inst { op: O_JMP, ty: T_NONE, aux: 0, a: b.edge(entry, []), b: VNONE, c: VNONE };
}

/// A switch takes a table (`switch_span`) from this many cases.
pub(package) const TABLE_MIN: u32 = 4;
/// A table holds at most this many entries.
pub(package) const TABLE_MAX: u32 = 4096;

/// The least case `min` of switch `t` of `b` (its value `bits` wide) and the entries `span` a table from it
/// takes, when its cases are dense: at least TABLE_MIN of them, at least 40% of the entries (LLVM's
/// density for jump tables), at most TABLE_MAX entries. The cases order as unsigned or as signed values,
/// whichever spans fewer; value `v`'s entry is `v - min` wrapped at `bits`.
pub(package) const fn switch_span(b: &Body, t: Inst, bits: u32, min: &mut u64, span: &mut u32) bool {
    let n = t.aux as u32;
    if n < TABLE_MIN {
        return false;
    }
    let m = if bits == 64 {
        ~0u64
    } else {
        (1u64 << bits as u64) - 1
    };
    // The signed order is the unsigned one of the values with their sign bits flipped.
    let sb = 1u64 << (bits - 1) as u64;
    let mut ulo = ~0u64;
    let mut uhi: u64 = 0;
    let mut slo = ~0u64;
    let mut shi: u64 = 0;
    for k in 0..n {
        let c = b.words[(t.b + k) as usize] & m;
        let s = c ^ sb;
        if c < ulo {
            ulo = c;
        }
        if c > uhi {
            uhi = c;
        }
        if s < slo {
            slo = s;
        }
        if s > shi {
            shi = s;
        }
    }
    let (lo, d) = if uhi - ulo <= shi - slo {
        (ulo, uhi - ulo)
    } else {
        (slo ^ sb, shi - slo)
    };
    let dense = 2 * (d + 1) <= 5 * n as u64;
    let compact_byte = b.insts.len() <= 240 && d < 256 && n >= 8 && 3 * (d + 1) <= 20 * n as u64;
    if d >= TABLE_MAX as u64 || !dense && !compact_byte {
        return false;
    }
    *min = lo;
    *span = (d + 1) as u32;
    return true;
}

/// The entries of a table from 0 (`switch_span` gave `min` 0 and `span`) for switch `t` of `b` (its value
/// `bits` wide, pointers `ptr` bytes) that hold every value the switched one takes (`top_of`): an entry
/// past `span` is the default's. 0 when that would double the entries or pass TABLE_MAX, or the values are
/// unknown: the table then needs its bound test.
/// Whether edge `e` of `b` targets a block that immediately terminates with `O_UNREACHABLE`.
pub(package) const fn edge_unreachable(b: &Body, e: u32) bool {
    let tgt = b.edge_target(e);
    if tgt as usize >= b.blocks.len() {
        return false;
    }
    let bk = b.blocks[tgt as usize];
    return bk.len == 1 && b.insts[bk.start as usize].op == O_UNREACHABLE;
}

/// Whether switch `t`'s default edge immediately terminates with `O_UNREACHABLE` (proved covered).
pub(package) const fn default_unreachable(b: &Body, t: Inst) bool {
    return t.op == O_SWITCH && edge_unreachable(b, b.switch_edge(t, t.aux));
}

pub(package) fn covering_span(b: &Body, t: Inst, bits: u32, ptr: u32, min: u64, span: u32) u32 {
    if default_unreachable(b, t) {
        return span;
    }
    if min != 0 {
        return 0;
    }
    let all = if bits >= 64 {
        u64::MAX
    } else {
        (1u64 << bits as u64) - 1
    };
    let top = top_of(b, t.a, all, ptr, 2, false);
    return if top < span as u64 {
        span
    } else if top < 2 * span as u64 && top < TABLE_MAX as u64 {
        (top + 1) as u32
    } else {
        0
    };
}

/// A switch's lookup table (`switch_lookup`): entry `k` for the case `min + k`, `span` entries; per
/// parameter of the block the cases enter, a column of its constants at `off[q]` of `bytes`, aligned to
/// `1 << align_log2`. `holes`: bit `k` set when entry `k` is no case and the default takes it.
pub(package) struct Lookup {
    pub(package) min: u64,
    pub(package) span: u32,
    pub(package) holes: u64,
    pub(package) off: Vector<u32>,
    pub(package) bytes: Vector<u8>,
    pub(package) align_log2: u8,
}

extend Lookup {
    pub(package) fn new() Lookup {
        return Lookup {
            min: 0,
            span: 0,
            holes: 0,
            off: Vector::<u32>::new(),
            bytes: Vector::<u8>::new(),
            align_log2: 0,
        };
    }
}

// Whether edge `e` of `b` enters block `to` passing a constant to each of its `np` parameters.
const fn consts_to(b: &Body, e: u32, to: u32, np: u32) bool {
    if b.edge_target(e) != to || b.edge_nargs(e) != np {
        return false;
    }
    for q in 0..np {
        if const_bits(b, b.edge_arg(e, q)).is_none() {
            return false;
        }
    }
    return true;
}

/// Whether switch `t` of `b` (its value `bits` wide, pointers `ptr` bytes) takes lookup table `lk`: dense
/// cases (`switch_span`) that all enter one block passing constants (integers to 8 bytes, pointers,
/// floats); with `fwd`, an edge into a block that only jumps on is that jump's (`forward`). An entry no
/// case takes holds the default's constants when the default enters that block passing constants too;
/// else the default takes it (`holes`, at most 64 entries).
pub(package) fn switch_lookup(b: &Body, t: Inst, bits: u32, ptr: u32, fwd: bool, lk: &mut Lookup) bool {
    if !switch_span(b, t, bits, &mut lk.min, &mut lk.span) {
        return false;
    }
    let n = t.aux as u32;
    // Edge `k` of the switch, forwarded with `fwd`.
    let edge = |k: u32| if fwd {
        forward(b, b.switch_edge(t, k))
    } else {
        b.switch_edge(t, k)
    };
    let to = b.edge_target(edge(0));
    let bk = b.blocks[to as usize];
    let np = bk.param_len as u32;
    if np == 0 {
        return false;
    }
    for q in 0..np {
        let ty = b.type_of(VPARAM | bk.param_start + q);
        if !(ty >= T_I8 && ty <= T_I64 || ty == T_F32 || ty == T_F64 || ty == T_PTR) {
            return false;
        }
    }
    for k in 0..n {
        if !consts_to(b, edge(k), to, np) {
            return false;
        }
    }
    let d = edge(n);
    let d_unreach = edge_unreachable(b, d);
    let fill = consts_to(b, d, to, np);
    let span = lk.span;
    if !fill && !d_unreach && span > n && span > 64 {
        return false;
    }
    let m = if bits == 64 {
        ~0u64
    } else {
        (1u64 << bits as u64) - 1
    };
    // The case of each entry (NONE: none).
    let mut at = Vector::<u32>::with_capacity(span as usize);
    for _ in 0..span {
        at.push(NONE);
    }
    for k in 0..n {
        at[(b.words[(t.b + k) as usize].wrapping_sub(lk.min) & m) as usize] = k;
    }
    lk.holes = 0;
    if !fill && !d_unreach {
        for x in 0..span {
            if at[x as usize] == NONE {
                lk.holes |= 1u64 << x as u64;
            }
        }
    }
    lk.off.truncate(0);
    lk.bytes.truncate(0);
    lk.align_log2 = 0;
    for q in 0..np {
        let e = type_bytes(b.type_of(VPARAM | bk.param_start + q), ptr);
        while lk.bytes.len() as u32 % e != 0 {
            lk.bytes.push(0);
        }
        lk.off.push(lk.bytes.len() as u32);
        for x in 0..span {
            let k = at[x as usize];
            let mut v: u64 = 0;
            if k != NONE {
                v = const_bits(b, b.edge_arg(edge(k), q)).unwrap_or(0);
            } else if fill {
                v = const_bits(b, b.edge_arg(d, q)).unwrap_or(0);
            }
            for y in 0..e {
                lk.bytes.push((v >> (8 * y) as u64) as u8);
            }
        }
        if e.trailing_zeros() as u8 > lk.align_log2 {
            lk.align_log2 = e.trailing_zeros() as u8;
        }
    }
    return true;
}

// The edge into a register table for the switch `sw` of values `vals` (sorted), each leaving by edge
// `first[v]` (the module comment): every edge goes to one block of one integer parameter (directly, or
// through a block that only jumps there) and passes a constant, each case's in `w` bits (8, 16, 32), the
// cases from `base` (0 when it fits, else the least) packed into 64 bits. NONE when not.
fn table(b: &mut Body, sw: &Sw, vals: &Vector<u64>, first: &Map<u64, u32>, ptr: u32, max_w: u64) u32 {
    let de = forward(b, sw.dflt);
    let d_unreach = edge_unreachable(b, de);
    let n = vals.len();
    if n < 2 {
        return NONE;
    }
    let ref_e = if d_unreach {
        forward(b, *first.get(&vals[0]).unwrap())
    } else {
        de
    };
    let j = b.edge_target(ref_e);
    if b.blocks[j as usize].param_len != 1 || b.edge_nargs(ref_e) != 1 {
        return NONE;
    }
    let rt = b.params[b.blocks[j as usize].param_start as usize];
    let dv = if d_unreach {
        Some(0u64)
    } else {
        konst_of(b, b.edge_arg(de, 0))
    };
    if !is_int(rt) || rt == T_I128 || dv.is_none() {
        return NONE;
    }
    let rbits = type_bits(rt, ptr);
    let rmask = if rbits >= 64 {
        u64::MAX
    } else {
        (1u64 << rbits as u64) - 1
    };
    let d = dv.unwrap() & rmask;
    let mut top = d;
    for q in 0..n {
        let e = forward(b, *first.get(&vals[q]).unwrap());
        if b.edge_target(e) != j {
            return NONE;
        }
        let c = konst_of(b, b.edge_arg(e, 0));
        if c.is_none() {
            return NONE;
        }
        top |= c.unwrap() & rmask;
    }
    let w: u64 = if top < 2 {
        1
    } else if top < 4 {
        2
    } else if top < 16 {
        4
    } else if top < 256 {
        8
    } else if top < 65536 {
        16
    } else if top >> 32 == 0 {
        32
    } else {
        64
    };
    if w > max_w {
        return NONE;
    }
    // A table up to the greatest value the switched one takes needs no range test.
    let hi = if sw.top > vals[n - 1] && sw.top < 64 && (sw.top + 1) * w <= 64 {
        sw.top
    } else {
        vals[n - 1]
    };
    let base = if (hi + 1) * w <= 64 {
        0u64
    } else {
        vals[0]
    };
    if (hi - base + 1) * w > 64 {
        return NONE;
    }
    // Each value of the span holds its case's constant, a hole the default's.
    let mut tab: u64 = 0;
    let mut q: usize = 0;
    for v in base..hi + 1 {
        let mut c = d;
        if q < n && vals[q] == v {
            c = konst_of(b, b.edge_arg(forward(b, *first.get(&v).unwrap()), 0)).unwrap() & rmask;
            q += 1;
        }
        tab |= c << (v - base) * w;
    }
    let covered = base == 0 && sw.top <= hi || d_unreach;
    let k = open(b, sw);
    let mut x = sw.x;
    if base != 0 {
        let kb = konst(b, sw, sw.ty, base);
        x = emit(b, sw, Inst { op: O_SUB, ty: sw.ty, aux: 0, a: x, b: kb, c: 0 });
    }
    let mut x64 = x;
    if sw.ty != T_I64 {
        x64 = emit(b, sw, Inst { op: O_ZEXT, ty: T_I64, aux: 0, a: x, b: VNONE, c: VNONE });
    }
    let amt = if w == 1 {
        x64
    } else {
        let lw = konst(b, sw, T_I64, w.trailing_zeros() as u64);
        emit(b, sw, Inst { op: O_SHL, ty: T_I64, aux: 0, a: x64, b: lw, c: 0 })
    };
    // The amount within the width: omitted when `covered` guarantees `amt < 64`.
    let am = if covered {
        amt
    } else {
        let k63 = konst(b, sw, T_I64, 63);
        emit(b, sw, Inst { op: O_AND, ty: T_I64, aux: 0, a: amt, b: k63, c: 0 })
    };
    let kt = konst(b, sw, T_I64, tab);
    let mut r = emit(b, sw, Inst { op: O_LSHR, ty: T_I64, aux: 0, a: kt, b: am, c: 0 });
    if w < 64 && w < rbits as u64 {
        let km = konst(b, sw, T_I64, (1u64 << w) - 1);
        r = emit(b, sw, Inst { op: O_AND, ty: T_I64, aux: 0, a: r, b: km, c: 0 });
    }
    if rt != T_I64 {
        r = emit(b, sw, Inst { op: O_TRUNC, ty: rt, aux: 0, a: r, b: VNONE, c: VNONE });
    }
    let s = if covered {
        r
    } else {
        let ks = konst(b, sw, sw.ty, hi - base);
        let inr = emit(b, sw, Inst { op: O_ICMP, ty: T_I8, aux: C_ULE, a: x, b: ks, c: 0 });
        let kd = b.edge_arg(de, 0);
        emit(b, sw, Inst { op: O_SELECT, ty: rt, aux: 0, a: inr, b: r, c: kd })
    };
    let out = b.edge(j, [s]);
    let _ = emit(b, sw, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: out, b: 0, c: 0 });
    return b.edge(k, []);
}

// The edge into a branchless affine dispatch for `sw` when `n >= 3` contiguous cases all enter one block
// of one integer parameter passing constants `c0 + step * (v - base)` modulo `rt`'s width (`step != 0`),
// and the default enters that block passing a constant too. NONE when not.
fn linear_table(b: &mut Body, sw: &Sw, vals: &Vector<u64>, first: &Map<u64, u32>, ptr: u32) u32 {
    let de = forward(b, sw.dflt);
    let d_unreach = edge_unreachable(b, de);
    let n = vals.len();
    if n < 3 {
        return NONE;
    }
    let ref_e = if d_unreach {
        forward(b, *first.get(&vals[0]).unwrap())
    } else {
        de
    };
    let j = b.edge_target(ref_e);
    if b.blocks[j as usize].param_len != 1 || b.edge_nargs(ref_e) != 1 {
        return NONE;
    }
    let base = vals[0];
    let hi = vals[n - 1];
    if hi - base + 1 != n as u64 {
        return NONE;
    }
    let rt = b.params[b.blocks[j as usize].param_start as usize];
    let dv = if d_unreach {
        Some(0u64)
    } else {
        konst_of(b, b.edge_arg(de, 0))
    };
    if !is_int(rt) || rt == T_I128 || dv.is_none() {
        return NONE;
    }
    let rbits = type_bits(rt, ptr);
    let rmask = if rbits >= 64 {
        u64::MAX
    } else {
        (1u64 << rbits as u64) - 1
    };
    let mut c0: u64 = 0;
    let mut step: u64 = 0;
    for q in 0..n {
        let e = forward(b, *first.get(&vals[q]).unwrap());
        if b.edge_target(e) != j {
            return NONE;
        }
        let ck = konst_of(b, b.edge_arg(e, 0));
        if ck.is_none() {
            return NONE;
        }
        let cv = ck.unwrap() & rmask;
        if q == 0 {
            c0 = cv;
        } else if q == 1 {
            step = cv.wrapping_sub(c0) & rmask;
            if step == 0 {
                return NONE;
            }
        } else if (c0.wrapping_add(step.wrapping_mul(q as u64)) & rmask) != cv {
            return NONE;
        }
    }
    let covered = base == 0 && sw.top <= hi || d_unreach;
    let k = open(b, sw);
    let mut d = sw.x;
    if base != 0 {
        let kb = konst(b, sw, sw.ty, base);
        d = emit(b, sw, Inst { op: O_SUB, ty: sw.ty, aux: 0, a: d, b: kb, c: 0 });
    }
    let sbits = type_bits(sw.ty, ptr);
    let mut dr = d;
    if sbits < rbits {
        dr = emit(b, sw, Inst { op: O_ZEXT, ty: rt, aux: 0, a: d, b: VNONE, c: VNONE });
    } else if sbits > rbits {
        dr = emit(b, sw, Inst { op: O_TRUNC, ty: rt, aux: 0, a: d, b: VNONE, c: VNONE });
    }
    let r = if step == 1 {
        if c0 == 0 {
            dr
        } else {
            let kc = konst(b, sw, rt, c0);
            emit(b, sw, Inst { op: O_ADD, ty: rt, aux: 0, a: dr, b: kc, c: 0 })
        }
    } else if step == rmask {
        let kc = konst(b, sw, rt, c0);
        emit(b, sw, Inst { op: O_SUB, ty: rt, aux: 0, a: kc, b: dr, c: 0 })
    } else {
        let scaled = if (step & step - 1) == 0 {
            let ks = konst(b, sw, rt, step.trailing_zeros() as u64);
            emit(b, sw, Inst { op: O_SHL, ty: rt, aux: 0, a: dr, b: ks, c: 0 })
        } else {
            let ks = konst(b, sw, rt, step);
            emit(b, sw, Inst { op: O_MUL, ty: rt, aux: 0, a: dr, b: ks, c: 0 })
        };
        if c0 == 0 {
            scaled
        } else {
            let kc = konst(b, sw, rt, c0);
            emit(b, sw, Inst { op: O_ADD, ty: rt, aux: 0, a: scaled, b: kc, c: 0 })
        }
    };
    let s = if covered {
        r
    } else {
        let ks = konst(b, sw, sw.ty, hi - base);
        let inr = emit(b, sw, Inst { op: O_ICMP, ty: T_I8, aux: C_ULE, a: d, b: ks, c: 0 });
        let kd = b.edge_arg(de, 0);
        emit(b, sw, Inst { op: O_SELECT, ty: rt, aux: 0, a: inr, b: r, c: kd })
    };
    let out = b.edge(j, [s]);
    let _ = emit(b, sw, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: out, b: 0, c: 0 });
    return b.edge(k, []);
}

// Edge `e` of `b`, or the jump of the block it enters when that block holds the jump alone and has no
// parameters.
const fn forward(b: &Body, e: u32) u32 {
    let bk = b.blocks[b.edge_target(e) as usize];
    let t = b.insts[(bk.start + bk.len - 1) as usize];
    return ast::pick(bk.len == 1 && bk.param_len == 0 && b.edge_nargs(e) == 0 && t.op == O_JMP, t.a, e);
}

// The bits of integer constant `v` of `b`, if it is one.
const fn konst_of(b: &Body, v: Value) Option<u64> {
    if (v & (VPARAM | VFLAG)) != 0 || b.insts[v as usize].op != O_ICONST || b.insts[v as usize].ty == T_I128 {
        return None;
    }
    let t = b.insts[v as usize];
    return Some(t.b as u64 << 32 | t.a as u64);
}

// What every test of one switch reads: the switched value and its type, the switch's location and inline
// mark, the flags its blocks take, its default edge.
struct Sw {
    x: Value,
    ty: u8,
    loc: u32,
    inl: u32,
    flags: u16,
    dflt: u32,
    top: u64, // the greatest value `x` takes (`top_of`)
}

// The greatest value `v` of `b` takes by the loads' flags (`load_bound`) through `depth` zero extensions,
// and truncations when `trunc`; `all`, its type's mask, when unknown. Without `trunc` the value's register
// holds no bits past it.
fn top_of(b: &Body, v: Value, all: u64, ptr: u32, depth: u32, trunc: bool) u64 {
    if v == VNONE {
        return all;
    }
    if (v & VFLAG) != 0 {
        return ast::pick(1u64 < all, 1u64, all);
    }
    if (v & VPARAM) != 0 {
        let e = b.blocks[0];
        let p = v & ~VPARAM;
        if p >= e.param_start && p < e.param_start + e.param_len as u32 {
            let k = p - e.param_start;
            if k < 64 && (b.bools >> k as u64 & 1) != 0 {
                return ast::pick(1u64 < all, 1u64, all);
            }
            for x in 0..b.ranges.len() / 3 {
                let head = b.ranges[3 * x];
                if head >> 1 == k as u64 {
                    let sg = (head & 1) != 0;
                    let lo = b.ranges[3 * x + 1];
                    let hi = b.ranges[3 * x + 2];
                    if !sg || lo as i64 >= 0 {
                        let u = hi & all;
                        return ast::pick(u < all, u, all);
                    }
                    break;
                }
            }
        }
        return all;
    }
    let t = b.insts[v as usize];
    if (t.op == O_CALL || t.op == O_CALLIND) && (b.pool[t.b as usize + 2] & (AGG | SIG_BOOL)) == SIG_BOOL {
        return ast::pick(1u64 < all, 1u64, all);
    }
    let lb = load_bound(t, all);
    if lb.is_some() {
        return lb.unwrap();
    }
    if depth == 0 || t.op != O_ZEXT && (t.op != O_TRUNC || !trunc) {
        return all;
    }
    let at = b.type_of(t.a);
    if !is_int(at) || at == T_PTR || at == T_I128 {
        return all;
    }
    let bits = type_bits(at, ptr);
    let inner = top_of(
        b,
        t.a,
        if bits >= 64 {
            u64::MAX
        } else {
            (1u64 << bits as u64) - 1
        },
        ptr,
        depth - 1,
        trunc,
    );
    return ast::pick(inner < all, inner, all);
}

// The inline mark of instruction `i` of `b`, 0 when the body has none.
const fn inl_of(b: &Body, i: u32) u32 {
    return if b.inl.len() != 0 {
        b.inl[i as usize]
    } else {
        0
    };
}

// The edge into the tests of clusters `l` to `r` of `cls`, the switched value known to lie in `lo` to `hi`:
// the default's when there is none, a cluster's own when it covers that range, else a new block's.
fn build(b: &mut Body, sw: &Sw, cls: &Vector<Cl>, l: usize, r: usize, lo: u64, hi: u64) u32 {
    if l == r {
        return sw.dflt;
    }
    if r - l == 1 && cls[l].lo == lo && cls[l].hi == hi {
        return cls[l].e;
    }
    if bit_testable(b, cls, l, r) {
        return bit_test(b, sw, cls, l, r, lo, hi);
    }
    if r - l > LEAF {
        // Each step halves the clusters: at most 64 levels.
        let mid = l + (r - l) / 2;
        let pivot = cls[mid].lo;
        let left = build(b, sw, cls, l, mid, lo, pivot - 1);
        let right = build(b, sw, cls, mid, r, pivot, hi);
        let k = open(b, sw);
        let c = konst(b, sw, sw.ty, pivot);
        let lt = emit(b, sw, Inst { op: O_ICMP, ty: T_I8, aux: C_ULT, a: sw.x, b: c, c: 0 });
        let _ = emit(b, sw, Inst { op: O_BR, ty: T_NONE, aux: 0, a: lt, b: left, c: right });
        return b.edge(k, []);
    }
    // Two clusters of one edge and one width whose values differ in one bit `m` alone, which neither
    // crosses, are one test of the value without that bit (`x & ~m`; LLVM's InstCombine of two such
    // ranges): its mask in `mk`, the other cluster gone.
    let mut mk: [u64; LEAF] = [0; LEAF];
    let mut gone: [bool; LEAF] = [false; LEAF];
    for p in l..r {
        for q in p + 1..r {
            let (a, c) = (cls[p], cls[q]);
            let m = a.lo ^ c.lo;
            if !gone[p - l] && !gone[q - l] && mk[p - l] == 0 && m.count_ones() == 1 && (c.hi ^ a.hi) == m && (a.lo ^ a.hi) < m && same_edge(
                b,
                a.e,
                c.e,
            ) {
                mk[p - l] = m;
                gone[q - l] = true;
            }
        }
    }
    // One test per cluster, the widest first (the likeliest on spread values), the last falling to the
    // default.
    let mut order = StaticVector::<usize, LEAF>::new();
    for j in l..r {
        if !gone[j - l] {
            order.push(j);
        }
    }
    order.as_mut_slice().sort_stable_by(
        |x: &usize, y: &usize| {
            // A merged cluster's width counts both (each below its bit: no overflow).
            let wx = if mk[*x - l] != 0 {
                2 * (cls[*x].hi - cls[*x].lo) + 1
            } else {
                cls[*x].hi - cls[*x].lo
            };
            let wy = if mk[*y - l] != 0 {
                2 * (cls[*y].hi - cls[*y].lo) + 1
            } else {
                cls[*y].hi - cls[*y].lo
            };
            return if wx > wy {
                -1
            } else if wx < wy {
                1
            } else {
                0
            };
        },
    );
    let bits = type_bits(sw.ty, 8);
    let all = if bits >= 64 {
        u64::MAX
    } else {
        (1u64 << bits as u64) - 1
    };
    let mut next = sw.dflt;
    let mut j = order.len();
    while j > 0 {
        j -= 1;
        let c = cls[order[j]];
        let m = mk[order[j] - l];
        let k = open(b, sw);
        let ok = if m != 0 {
            let km = konst(b, sw, sw.ty, all & ~m);
            let xm = emit(b, sw, Inst { op: O_AND, ty: sw.ty, aux: 0, a: sw.x, b: km, c: 0 });
            let kl = konst(b, sw, sw.ty, c.lo & ~m);
            if c.lo == c.hi {
                emit(b, sw, Inst { op: O_ICMP, ty: T_I8, aux: C_EQ, a: xm, b: kl, c: 0 })
            } else {
                let d = emit(b, sw, Inst { op: O_SUB, ty: sw.ty, aux: 0, a: xm, b: kl, c: 0 });
                let kn = konst(b, sw, sw.ty, c.hi - c.lo);
                emit(b, sw, Inst { op: O_ICMP, ty: T_I8, aux: C_ULE, a: d, b: kn, c: 0 })
            }
        } else if c.lo == c.hi {
            let kv = konst(b, sw, sw.ty, c.lo);
            emit(b, sw, Inst { op: O_ICMP, ty: T_I8, aux: C_EQ, a: sw.x, b: kv, c: 0 })
        } else if c.lo == lo {
            let kv = konst(b, sw, sw.ty, c.hi);
            emit(b, sw, Inst { op: O_ICMP, ty: T_I8, aux: C_ULE, a: sw.x, b: kv, c: 0 })
        } else if c.hi == hi {
            let kv = konst(b, sw, sw.ty, c.lo);
            emit(b, sw, Inst { op: O_ICMP, ty: T_I8, aux: C_UGE, a: sw.x, b: kv, c: 0 })
        } else {
            let kl = konst(b, sw, sw.ty, c.lo);
            let d = emit(b, sw, Inst { op: O_SUB, ty: sw.ty, aux: 0, a: sw.x, b: kl, c: 0 });
            let kn = konst(b, sw, sw.ty, c.hi - c.lo);
            emit(b, sw, Inst { op: O_ICMP, ty: T_I8, aux: C_ULE, a: d, b: kn, c: 0 })
        };
        let _ = emit(b, sw, Inst { op: O_BR, ty: T_NONE, aux: 0, a: ok, b: c.e, c: next });
        next = b.edge(k, []);
    }
    return next;
}

// Whether clusters `l` to `r` of `cls` are one bit test: more than one, spanning fewer than BT_SPAN values,
// whose tests one after another would take at least 3 comparisons for one edge, 5 for two, 6 for three
// (a range 2; LLVM's `isSuitableForBitTests`).
const fn bit_testable(b: &Body, cls: &Vector<Cl>, l: usize, r: usize) bool {
    if r - l < 2 || cls[r - 1].hi - cls[l].lo >= BT_SPAN {
        return false;
    }
    let mut es = StaticVector::<u32, 4>::new();
    let mut ncmp: u32 = 0;
    for j in l..r {
        ncmp += ast::pick(cls[j].lo == cls[j].hi, 1u32, 2u32);
        let mut seen = false;
        for q in 0..es.len() {
            seen = seen || same_edge(b, es[q], cls[j].e);
        }
        if !seen {
            if es.len() == 3 {
                return false;
            }
            es.push(cls[j].e);
        }
    }
    let n = es.len();
    return n == 1 && ncmp >= 3 || n == 2 && ncmp >= 5 || n == 3 && ncmp >= 6;
}

// The index in `es` of an edge the same as `e`, `es.len()` when none.
const fn edge_index(b: &Body, es: &Vector<u32>, e: u32) usize {
    for q in 0..es.len() {
        if same_edge(b, es[q], e) {
            return q;
        }
    }
    return es.len();
}

// Clusters `l` to `r` of `cls` as a bit test: the offset from the first cluster's low value (from 0 when
// every value is below BT_SPAN), checked within the span (unless `lo` to `hi` is the span), then per edge a
// test of its bit in the edge's mask, the last edge none when the clusters cover the span.
fn bit_test(b: &mut Body, sw: &Sw, cls: &Vector<Cl>, l: usize, r: usize, lo: u64, hi: u64) u32 {
    let base = if cls[r - 1].hi < BT_SPAN {
        0u64
    } else {
        cls[l].lo
    };
    let span = cls[r - 1].hi - base;
    let mut es = Vector::<u32>::new();
    let mut masks = Vector::<u64>::new();
    let mut full = base == cls[l].lo;
    for j in l..r {
        let q = edge_index(b, &es, cls[j].e);
        if q == es.len() {
            es.push(cls[j].e);
            masks.push(0);
        }
        for v in cls[j].lo..cls[j].hi + 1 {
            masks[q] = masks[q] | 1u64 << v - base;
        }
        full = full && (j == l || cls[j - 1].hi + 1 == cls[j].lo);
    }
    let ranged = !(base == lo && base + span == hi);
    // One edge, not every value of the span: one block. When `base == 0 && hi < BT_SPAN`, `sw.x` is
    // already below 64 and bits above `span` in `masks[0]` are 0, so no range test or `& 63` is needed.
    if es.len() == 1 && !full && (ranged || base == 0 && hi < BT_SPAN) {
        let k = open(b, sw);
        let no_range = base == 0 && hi < BT_SPAN;
        let d = if base == 0 {
            sw.x
        } else {
            let kb = konst(b, sw, sw.ty, base);
            emit(b, sw, Inst { op: O_SUB, ty: sw.ty, aux: 0, a: sw.x, b: kb, c: 0 })
        };
        let mut d64 = d;
        if sw.ty != T_I64 {
            d64 = emit(b, sw, Inst { op: O_ZEXT, ty: T_I64, aux: 0, a: d, b: VNONE, c: VNONE });
        }
        let am = if no_range {
            d64
        } else {
            let k63 = konst(b, sw, T_I64, 63);
            emit(b, sw, Inst { op: O_AND, ty: T_I64, aux: 0, a: d64, b: k63, c: 0 })
        };
        let km = konst(b, sw, T_I64, masks[0]);
        let sh = emit(b, sw, Inst { op: O_LSHR, ty: T_I64, aux: 0, a: km, b: am, c: 0 });
        let tr = emit(b, sw, Inst { op: O_TRUNC, ty: T_I8, aux: 0, a: sh, b: VNONE, c: VNONE });
        let one = konst(b, sw, T_I8, 1);
        let bit = emit(b, sw, Inst { op: O_AND, ty: T_I8, aux: 0, a: tr, b: one, c: 0 });
        let ok = if no_range {
            bit
        } else {
            let ks = konst(b, sw, sw.ty, span);
            let inr = emit(b, sw, Inst { op: O_ICMP, ty: T_I8, aux: C_ULE, a: d, b: ks, c: 0 });
            emit(b, sw, Inst { op: O_AND, ty: T_I8, aux: 0, a: inr, b: bit, c: 0 })
        };
        let _ = emit(b, sw, Inst { op: O_BR, ty: T_NONE, aux: 0, a: ok, b: es[0], c: sw.dflt });
        return b.edge(k, []);
    }
    // The tests' blocks, the last first; each reads the offset the entry block computes.
    let entry = b.add_block([]);
    let mut next = sw.dflt;
    let mut ne = es.len();
    if full {
        ne -= 1;
        next = es[ne];
    }
    let mut tests = Vector::<u32>::new();
    for _ in 0..ne {
        tests.push(b.add_block([]));
    }
    b.blocks.index_mut(entry as usize).flags = sw.flags;
    b.begin(entry);
    let d = if base == 0 {
        sw.x
    } else {
        let kb = konst(b, sw, sw.ty, base);
        emit(b, sw, Inst { op: O_SUB, ty: sw.ty, aux: 0, a: sw.x, b: kb, c: 0 })
    };
    let d64 = if sw.ty == T_I64 {
        d
    } else {
        emit(b, sw, Inst { op: O_ZEXT, ty: T_I64, aux: 0, a: d, b: VNONE, c: VNONE })
    };
    let first = if ne == 0 {
        next
    } else {
        b.edge(tests[0], [])
    };
    if !ranged {
        let _ = emit(b, sw, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: first, b: 0, c: 0 });
    } else {
        let ks = konst(b, sw, sw.ty, span);
        let inr = emit(b, sw, Inst { op: O_ICMP, ty: T_I8, aux: C_ULE, a: d, b: ks, c: 0 });
        let _ = emit(b, sw, Inst { op: O_BR, ty: T_NONE, aux: 0, a: inr, b: first, c: sw.dflt });
    }
    for q in 0..ne {
        b.blocks.index_mut(tests[q] as usize).flags = sw.flags;
        b.begin(tests[q]);
        let km = konst(b, sw, T_I64, masks[q]);
        let sh = emit(b, sw, Inst { op: O_LSHR, ty: T_I64, aux: 0, a: km, b: d64, c: 0 });
        let one = konst(b, sw, T_I64, 1);
        let bit = emit(b, sw, Inst { op: O_AND, ty: T_I64, aux: 0, a: sh, b: one, c: 0 });
        let zero = konst(b, sw, T_I64, 0);
        let c = emit(b, sw, Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: bit, b: zero, c: 0 });
        let after = if q + 1 < ne {
            b.edge(tests[q + 1], [])
        } else {
            next
        };
        let _ = emit(b, sw, Inst { op: O_BR, ty: T_NONE, aux: 0, a: c, b: es[q], c: after });
    }
    return b.edge(entry, []);
}

// A new block without parameters, begun, of the switch's flags.
fn open(b: &mut Body, sw: &Sw) u32 {
    let k = b.add_block([]);
    b.blocks.index_mut(k as usize).flags = sw.flags;
    b.begin(k);
    return k;
}

// Instruction `i` appended to the block begun last, at the switch's location and inline mark.
fn emit(b: &mut Body, sw: &Sw, i: Inst) Value {
    let v = b.emit(i, sw.loc);
    if b.inl.len() != 0 {
        b.inl.push(sw.inl);
    }
    return v;
}

// The integer constant `v` of type `ty`.
fn konst(b: &mut Body, sw: &Sw, ty: u8, v: u64) Value {
    return emit(b, sw, Inst { op: O_ICONST, ty: ty, aux: 0, a: v as u32, b: (v >> 32) as u32, c: VNONE });
}

// ---- Switch lowering rules, proved ----

// `switch_span`: flipping the sign bit `sb = 1 << (bits - 1)` turns signed order into unsigned order,
// and subtracting the unflipped signed minimum `slo ^ sb` modulo `2^bits` equals subtracting `slo` from
// the flipped value, so `v - lo <=u span - 1` tests exact signed membership without wraparound.
lemma switch_span_signed_order(v: u64, slo: u64, shi: u64, bits: u32)
    requires bits == 8 || bits == 16 || bits == 32 || bits == 64
    requires v <= trunc_bits(~0u64, bits) && slo <= shi && shi <= trunc_bits(~0u64, bits)
    ensures (v.wrapping_sub(slo ^ 1u64 << (bits - 1) as u64) & trunc_bits(~0u64, bits)) == ((v ^ 1u64 << (bits - 1) as u64).wrapping_sub(
        slo,
    ) & trunc_bits(~0u64, bits))
    ensures (v.wrapping_sub(slo ^ 1u64 << (bits - 1) as u64) & trunc_bits(~0u64, bits)) <= shi - slo == (sign_extend(
        v,
        bits,
    ) >= sign_extend(slo ^ 1u64 << (bits - 1) as u64, bits) && sign_extend(v, bits) <= sign_extend(
        shi ^ 1u64 << (bits - 1) as u64,
        bits,
    ))
{
    if bits == 8 || bits == 16 || bits == 32 {} else {}
}

// `build`: two ranges `[alo, ahi]` and `[alo ^ m, ahi ^ m]` differing in one bit `m` above `alo ^ ahi`
// match `x` iff `(x & ~m) - (alo & ~m) <=u ahi - alo` (and `(x & ~m) == (alo & ~m)` when `alo == ahi`).
lemma bit_mask_merge(x: u64, alo: u64, ahi: u64, m: u64)
    requires m != 0 && (m & m - 1) == 0 && alo <= ahi && (alo ^ ahi) < m
    ensures (x >= alo && x <= ahi || x >= (alo ^ m) && x <= (ahi ^ m)) == (x & ~m).wrapping_sub(alo & ~m) <= ahi - alo
    ensures alo != ahi || (x == alo || x == (alo ^ m)) == ((x & ~m) == (alo & ~m))
{
    assert (alo & m) == (ahi & m) && (alo & ~m) <= (ahi & ~m) && (ahi & ~m) - (alo & ~m) == ahi - alo by {};
    let xm = x & ~m;
    let al = alo & ~m;
    let ah = ahi & ~m;
    assert xm.wrapping_sub(al) <= ah - al == (xm >= al && xm <= ah) by {};
    if (x & m) == (alo & m) {
        assert (x >= alo && x <= ahi) == (xm >= al && xm <= ah) by {};
        assert !(x >= (alo ^ m) && x <= (ahi ^ m)) by {};
    } else {
        assert (x >= (alo ^ m) && x <= (ahi ^ m)) == (xm >= al && xm <= ah) by {};
        assert !(x >= alo && x <= ahi) by {};
    }
}

// `bit_test`: when `base == 0 && hi < 64` and `mask` has no bits set above `span`, `x <= hi` guarantees
// `x < 64` and `((mask >> x) & 1) != 0` equals `(x <= span) && ((mask >> (x & 63)) & 1) != 0`.
lemma bit_test_uncovered_no_range(x: u64, span: u64, mask: u64)
    requires span < 64 && x < 64 && (span == 63 || mask >> span + 1 == 0)
    ensures (mask >> x & 1) != 0 == (x <= span && (mask >> (x & 63) & 1) != 0)
{}

// `table`: for every power-of-two lane width `w` in {1, 2, 4, 8, 16, 32, 64}, packing `c` at
// `(v - base) * w` and reading `(tab >> (((x - base) << log2(w)) & 63)) & mask_w` recovers `c` for
// `x == v`, leaves other slots untouched, and needs no range check or `& 63` when `base == 0 && x <= hi`.
lemma reg_table_pack_1(tab: u64, idx: u64, c: u64)
    requires idx < 64 && c <= 1 && (tab >> idx & 1) == 0
    ensures ((tab | c << idx) >> idx & 1) == c
    ensures idx == (idx & 63)
{}

lemma reg_table_pack_2(tab: u64, idx: u64, c: u64)
    requires idx < 32 && c <= 3 && (tab >> (idx << 1) & 3) == 0
    ensures ((tab | c << (idx << 1)) >> (idx << 1) & 3) == c
    ensures idx << 1 < 64 && idx << 1 == (idx << 1 & 63)
{}

lemma reg_table_pack_4(tab: u64, idx: u64, c: u64)
    requires idx < 16 && c <= 15 && (tab >> (idx << 2) & 15) == 0
    ensures ((tab | c << (idx << 2)) >> (idx << 2) & 15) == c
    ensures idx << 2 < 64 && idx << 2 == (idx << 2 & 63)
{}

lemma reg_table_pack_8_16_32(tab: u64, idx: u64, c: u64, lw: u64)
    requires lw == 3 && idx < 8 && c <= 0xFF || lw == 4 && idx < 4 && c <= 0xFFFF || lw == 5 && idx < 2 && c <= 0xFFFFFFFF
    requires (tab >> (idx << lw) & (1u64 << (1u64 << lw)) - 1) == 0
    ensures ((tab | c << (idx << lw)) >> (idx << lw) & (1u64 << (1u64 << lw)) - 1) == c
    ensures idx << lw < 64 && idx << lw == (idx << lw & 63)
{
    if lw == 3 {} else if lw == 4 {} else {}
}

// `linear_table`: affine specializations (`step == 1`, `step == -1`, `step == 2^k`) match
// `(c0 + step * q) & rmask` modulo `2^rbits`.
lemma linear_table_neg1(c0: u64, q: u64, rbits: u32)
    requires rbits == 8 || rbits == 16 || rbits == 32 || rbits == 64
    ensures (c0.wrapping_add(trunc_bits(~0u64, rbits).wrapping_mul(q)) & trunc_bits(~0u64, rbits)) == (c0.wrapping_sub(
        q,
    ) & trunc_bits(~0u64, rbits))
{
    if rbits == 8 {
        assert 0xFFu64.wrapping_mul(q) == (q << 8).wrapping_sub(q) by {};
    } else if rbits == 16 {
        assert 0xFFFFu64.wrapping_mul(q) == (q << 16).wrapping_sub(q) by {};
    } else if rbits == 32 {
        assert 0xFFFFFFFFu64.wrapping_mul(q) == (q << 32).wrapping_sub(q) by {};
    } else {
        assert 0xFFFFFFFFFFFFFFFFu64.wrapping_mul(q) == 0u64.wrapping_sub(q) by {};
    }
}

lemma shl_step(x: u64, k: u64)
    requires k >= 1 && k < 64
    ensures (x << k - 1).wrapping_mul(2) == x << k
{
    let y = x << k - 1;
    assert y.wrapping_mul(2) == y << 1 by {};
    assert x << k - 1 << 1 == x << k by {};
}

lemma wmul_assoc2(a: u64, q: u64)
    ensures a.wrapping_mul(2).wrapping_mul(q) == a.wrapping_mul(q).wrapping_mul(2)
{}

lemma mul_pow2_shl(q: u64, k: u64)
    requires k < 64
    decreases k
    ensures (1u64 << k).wrapping_mul(q) == q << k
{
    if k > 0 {
        let p = 1u64 << k - 1;
        mul_pow2_shl(q, k - 1);
        shl_step(1u64, k);
        wmul_assoc2(p, q);
        shl_step(q, k);
    }
}

lemma linear_table_pow2(c0: u64, q: u64, k: u64, rbits: u32)
    requires (rbits == 8 || rbits == 16 || rbits == 32 || rbits == 64) && k < rbits as u64
    ensures (c0.wrapping_add((1u64 << k).wrapping_mul(q)) & trunc_bits(~0u64, rbits)) == (c0.wrapping_add(q << k) & trunc_bits(
        ~0u64,
        rbits,
    ))
{
    mul_pow2_shl(q, k);
}

lemma linear_table_unit(c0: u64, q: u64, rbits: u32)
    requires rbits == 8 || rbits == 16 || rbits == 32 || rbits == 64
    ensures (c0.wrapping_add(1u64.wrapping_mul(q)) & trunc_bits(~0u64, rbits)) == (c0.wrapping_add(q) & trunc_bits(
        ~0u64,
        rbits,
    ))
{}

// Covering range check elimination (`use_symbol_table`, `table`, `linear_table`).
lemma covering_range_no_check(x: u64, top: u64, hi: u64)
    requires x <= top && top <= hi
    ensures x <= hi
{}
