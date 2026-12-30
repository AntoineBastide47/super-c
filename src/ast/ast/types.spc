// Interned types, pools, split vectors, and builtin type helpers.
import ast::ast::core as *;
import ast::ast::arena as *;
import atomic;
import sc_runtime;
import std::spec::seq as *;
import lexer::token as tok;
import utils::persist as *;

pub(package) type TypeId = u32;
pub(package) const TYPE_NONE: TypeId = 0;
/// Poison type for rejected constructs; absorbs parent types so one root error yields one diagnostic.
pub(package) const TYPE_ERROR: TypeId = BuiltinType::BT_COUNT as TypeId + 1;

pub(package) const fn rec_has_error(it: &TyInstance) bool {
    for j in 0..it.n {
        if it.args[j] == TYPE_ERROR {
            return true;
        }
    }
    return false;
}

/// Primitive scalar, complex, ghost-integer (`int`/`nat`), `va_list`, and `void` type tags.
/// `BT_COUNT` is the exclusive sentinel used for table bounds.
pub(package) enum BuiltinType {
    BT_BOOL,
    BT_CHAR,
    BT_I8,
    BT_I16,
    BT_I32,
    BT_I64,
    BT_ISIZE,
    BT_U8,
    BT_U16,
    BT_U32,
    BT_U64,
    BT_USIZE,
    BT_F32,
    BT_F64,
    BT_C32,
    BT_C64,
    BT_INT,
    BT_NAT,
    BT_VALIST,
    BT_VOID,
    BT_COUNT,
}

/// Structural kind discriminant for interned `Ty` values in `TypePool`.
pub(package) enum TypeKind {
    TYPE_ERROR,
    TYPE_BUILTIN,
    TYPE_POINTER,
    TYPE_REFERENCE,
    TYPE_SLICE,
    TYPE_ARRAY,
    TYPE_FUNCTION,
    TYPE_STRUCT,
    TYPE_ENUM,
    TYPE_GENERIC,
    TYPE_INSTANCE,
    TYPE_OPAQUE,
    TYPE_DYN,
    TYPE_NEVER,
    TYPE_CONST,
    TYPE_CONST_EXPR,
    TYPE_FIELD_PROJECTION,
    TYPE_ASSOC,
    TYPE_SIMD,
    TYPE_MASK,
    TYPE_PATTERN,
}

/// Canonical linear const-generic expression `floor((k + sum(c_i * P_i)) / div)` over exact `i128`
/// coefficients; comparing canonical forms unifies equivalent spellings. A divided form (`div > 1`)
/// refuses further addition or scaling because floor division does not distribute.
pub(package) struct ConstLin {
    pub(package) k: i128,
    pub(package) n: i32,
    pub(package) p: [DefId; 4],
    pub(package) c: [i128; 4],
    pub(package) div: i128,
    pub(package) ty: BuiltinType,
    pub(package) to: BuiltinType,
}

extend ConstLin {
    pub(package) const fn new(ty: BuiltinType) ConstLin {
        return ConstLin { k: i128::zero(), n: 0, div: i128::zero(), ty: ty, to: ty };
    }

    pub(package) const fn div_of(self: &Self) i128 {
        let one = i128::one();
        if self.div <= one {
            return one;
        }
        return self.div;
    }

    pub(package) const fn is_concrete(self: &Self) bool {
        for i in 0..self.n {
            if !self.c[i as usize].is_zero() {
                return false;
            }
        }
        return true;
    }

    pub(package) fn value(self: &Self) i128 {
        return self.floor_of(self.k);
    }

    pub(package) fn floor_of(self: &Self, sum: i128) i128 {
        let d = self.div_of();
        if d == i128::one() {
            return sum;
        }
        return sum.div_euclid(&d);
    }

    pub(package) fn finish(self: &Self, sum: i128, ptr32: bool, out: &mut i128) bool {
        let v = self.floor_of(sum);
        if !bt_holds(self.ty, v, ptr32) || !bt_holds(self.to, v, ptr32) {
            return false;
        }
        *out = v;
        return true;
    }

    pub(package) fn add_term(self: &mut Self, d: DefId, coeff: i128) bool {
        if coeff.is_zero() {
            return true;
        }
        if self.div_of() != i128::one() {
            return false;
        }
        for i in 0..self.n {
            if self.p[i as usize].module == d.module && self.p[i as usize].node == d.node {
                let mut sum = self.c[i as usize];
                if !lin_acc(&mut sum, i128::one(), coeff) {
                    return false;
                }
                self.c[i as usize] = sum;
                return true;
            }
        }
        if self.n >= 4 {
            return false;
        }
        self.p[self.n as usize] = d;
        self.c[self.n as usize] = coeff;
        self.n = self.n + 1;
        return true;
    }

    pub(package) fn scale(self: &Self, f: i128, out: &mut ConstLin) bool {
        if self.div_of() != i128::one() || out.div_of() != i128::one() {
            return false;
        }
        if !lin_acc(&mut out.k, self.k, f) {
            return false;
        }
        for i in 0..self.n {
            let mut cf = i128::zero();
            if !lin_acc(&mut cf, self.c[i as usize], f) || !out.add_term(self.p[i as usize], cf) {
                return false;
            }
        }
        return true;
    }
}

/// Intermediate overflow/division/index check dropped by `ConstLin` canonicalization (e.g.
/// `{N * 2 - N}`), verified per concrete instantiation.
pub(package) struct ConstStep {
    pub(package) lin: ConstLin,
    pub(package) div: i128,
    pub(package) key: NodeId,
    pub(package) owner: NodeId,
    pub(package) module: ModuleId,
    pub(package) span: tok::Span,
    pub(package) root: bool,
    pub(package) canon: bool,
    pub(package) idx: bool,
}

extend ConstStep {
    pub(package) fn holds(self: &Self, sum: i128, ptr32: bool) bool {
        if self.idx {
            let mut n = i128::zero();
            return !self.lin.finish(sum, ptr32, &mut n) || self.div < n;
        }
        if self.div.is_zero() {
            let mut v = i128::zero();
            return self.lin.finish(sum, ptr32, &mut v);
        }
        return !sum.is_negative() || sum.rem_euclid(&self.div).is_zero();
    }

    pub(package) const fn same(self: &Self, o: &ConstStep) bool {
        return self.key == o.key && self.owner == o.owner && self.div == o.div && self.module == o.module && self.span.start == o.span.start && self.span.end == o.span.end && self.root == o.root && self.canon == o.canon && self.idx == o.idx && const_lin_eq(
            &self.lin,
            &o.lin,
        );
    }
}

pub(package) fn lin_acc(acc: &mut i128, c: i128, x: i128) bool {
    if let Some(p) = c.checked_mul(&x) {
        if let Some(s) = acc.checked_add(&p) {
            *acc = s;
            return true;
        }
    }
    return false;
}

pub(package) fn pat_range(a: &Ast, p: TypeId, lo: &mut i128, hi: &mut i128, has_lo: &mut bool, has_hi: &mut bool) bool {
    let y = *a.type_at(p);
    if y.kind != TypeKind::TYPE_PATTERN || (y.qualifier & PK_VARIANT) != 0 {
        return false;
    }
    *has_lo = y.as_data.arr.elem != TYPE_NONE;
    *has_hi = y.as_data.arr.len != TYPE_NONE;
    if *has_lo {
        let l = *a.type_at(y.as_data.arr.elem);
        if l.kind != TypeKind::TYPE_CONST {
            return false;
        }
        *lo = l.cval();
    }
    if *has_hi {
        let h = *a.type_at(y.as_data.arr.len);
        if h.kind != TypeKind::TYPE_CONST {
            return false;
        }
        *hi = h.cval();
        if (y.qualifier & PK_HI_EXCL) != 0 {
            *hi = *hi - i128::one();
        }
    }
    return true;
}

pub(package) const fn pat_hi_incl(p: &Ty, hy: &Ty, ptr32: bool) Option<i128> {
    if (p.qualifier & (PK_HI_EXCL | PK_VARIANT)) != PK_HI_EXCL || hy.kind != TypeKind::TYPE_CONST {
        return None;
    }
    let v = hy.cval() - i128::one();
    return if bt_holds(hy.cbt(), v, ptr32) {
        Some(v)
    } else {
        None
    };
}

pub(package) fn pat_free(a: &Ast, p: TypeId, bt: BuiltinType, ptr32: bool, out: &mut i128) bool {
    let mut lo = i128::zero();
    let mut hi = i128::zero();
    let mut has_lo = false;
    let mut has_hi = false;
    if !pat_range(a, p, &mut lo, &mut hi, &mut has_lo, &mut has_hi) {
        return false;
    }
    return range_free(lo, hi, has_lo, has_hi, bt, ptr32, out);
}

pub(package) const fn range_free(
    lo: i128,
    hi: i128,
    has_lo: bool,
    has_hi: bool,
    bt: BuiltinType,
    ptr32: bool,
    out: &mut i128,
) bool {
    let zero = i128::zero();
    if (has_lo && zero < lo || has_hi && hi < zero) && bt_holds(bt, zero, ptr32) {
        *out = zero;
        return true;
    }
    if has_hi && bt_holds(bt, hi + i128::one(), ptr32) {
        *out = hi + i128::one();
        return true;
    }
    if has_lo && bt_holds(bt, lo - i128::one(), ptr32) {
        *out = lo - i128::one();
        return true;
    }
    return false;
}

pub(package) const fn cval_exact(bits: i64, bt: BuiltinType) i128 {
    if bt_is_unsigned(bt) {
        let mut r = i128::zero();
        r.set_limb(0, bits as u64);
        return r;
    }
    return i128::from_i64(bits);
}

pub(package) const fn cval_bits(v: i128) i64 {
    return v.limb(0) as i64;
}

pub(package) const fn len_count(v: i128) i64 {
    if v.is_negative() || v.limb(1) != 0 || v.limb(0) > 0xFFFFFFFFu64 {
        return -1;
    }
    return v.limb(0) as i64;
}

pub(package) const fn bt_is_unsigned(bt: BuiltinType) bool {
    return bt as u8 >= BuiltinType::BT_U8 as u8 && bt as u8 <= BuiltinType::BT_USIZE as u8;
}

pub(package) const fn bt_int_width(bt: BuiltinType, ptr32: bool) u32 {
    return switch bt {
        BT_I8 | BT_U8 => 8,
        BT_I16 | BT_U16 => 16,
        BT_I32 | BT_U32 => 32,
        BT_I64 | BT_U64 => 64,
        BT_ISIZE | BT_USIZE => pick(ptr32, 32u32, 64u32),
        _ => 0,
    };
}

pub(package) const fn bt_lane_bits(bt: BuiltinType) u32 {
    return switch bt {
        BT_ISIZE | BT_USIZE => 0,
        BT_F32 => 32,
        BT_F64 => 64,
        _ => bt_int_width(bt, false),
    };
}

pub(package) fn vec_err(mask: bool, bt: BuiltinType, tname: str, n: u64) String {
    let lb = pick(bt == BuiltinType::BT_COUNT, 0u32, bt_lane_bits(bt));
    let pow2 = n >= 2 && n <= 64 && (n & n - 1) == 0;
    if pow2 && (mask || lb != 0 && n * lb as u64 <= 512) {
        return String::new();
    }
    if !mask && lb == 0 {
        let help = switch bt {
            BT_USIZE => "; use `u32` or `u64`",
            BT_ISIZE => "; use `i32` or `i64`",
            BT_CHAR => "; use `u8`",
            BT_BOOL => "; use `Mask<N>`",
            _ => "",
        };
        return format("`{}` cannot be a SIMD lane type{}", tname, help);
    }
    let ty = if mask {
        format("Mask<{}>", n)
    } else {
        format("Simd<{}, {}>", tname, n)
    };
    if !pow2 {
        return format("`{}` needs a power-of-two lane count (2, 4, 8, 16, 32, or 64)", ty.as_str());
    }
    return format(
        "`{}` is {} bits wide; the limit is 512 bits\nuse `Simd<{}, {}>`",
        ty.as_str(),
        n * lb as u64,
        tname,
        512 / lb,
    );
}

pub(package) const fn bt_unbounded(bt: BuiltinType) bool {
    return bt == BuiltinType::BT_INT || bt == BuiltinType::BT_NAT;
}

pub(package) const fn bt_holds(bt: BuiltinType, v: i128, ptr32: bool) bool {
    if bt_unbounded(bt) {
        return bt == BuiltinType::BT_INT || !v.is_negative();
    }
    let w = bt_int_width(bt, ptr32);
    if w == 0 {
        return false;
    }
    if bt_is_unsigned(bt) {
        return !v.is_negative() && v.limb(1) == 0 && (w == 64 || v.limb(0) >> w as u64 == 0);
    }
    let lo = v.limb(0) as i64;
    if v.limb(1) != (lo >> 63) as u64 {
        return false;
    }
    let sh = (64 - w) as i64;
    return lo << sh >> sh == lo;
}

pub(package) const fn bt_range(bt: BuiltinType, ptr32: bool, lo: &mut i128, hi: &mut i128) {
    if bt_unbounded(bt) {
        *hi = i128::max();
        *lo = if bt == BuiltinType::BT_INT {
            i128::min()
        } else {
            i128::zero()
        };
        return;
    }
    let w = bt_int_width(bt, ptr32) as u64;
    if bt_is_unsigned(bt) {
        let mut m = i128::zero();
        if w == 64 {
            m.set_limb(0, 0xFFFFFFFFFFFFFFFFu64);
        } else {
            m.set_limb(0, (1u64 << w) - 1);
        }
        *lo = i128::zero();
        *hi = m;
        return;
    }
    let top = if w == 64 {
        0x7FFFFFFFFFFFFFFFi64
    } else {
        (1i64 << (w - 1) as i64) - 1
    };
    *lo = i128::from_i64(-top - 1);
    *hi = i128::from_i64(top);
}

pub(package) const XA_FIXED: u8 = 0;
pub(package) const XA_PARAM: u8 = 1;
pub(package) const XA_FORM: u8 = 2;
pub(package) const XA_BAD: u8 = 3;

/// Classified linear form `c * P + k` of a const-generic argument relative to an `extend` header's
/// generic parameter `par` (`XA_FIXED`, `XA_PARAM`, `XA_FORM`, or `XA_BAD`).
pub(package) struct XArg {
    pub(package) c: i128,
    pub(package) k: i128,
    pub(package) par: u32,
    pub(package) kind: u8,
}

pub(package) fn xarg_of(a: &Ast, t: TypeId, ea: &Ast, m: ModuleId, gens: NodeList) XArg {
    let mut x = XArg { c: i128::one(), k: i128::zero(), par: 0, kind: XA_BAD };
    if a.type_concrete(t) {
        x.kind = XA_FIXED;
        return x;
    }
    let y = *a.type_at(t);
    let mut d = DefId { module: y.module, node: y.as_data.decl };
    if y.kind == TypeKind::TYPE_CONST_EXPR {
        let l = a.const_lin_at(y.as_data.inst);
        if l.div_of() != i128::one() {
            return x;
        }
        let mut hit: i32 = -1;
        for i in 0..l.n {
            if !l.c[i as usize].is_zero() {
                if hit >= 0 {
                    return x;
                }
                hit = i;
            }
        }
        if hit < 0 {
            return x;
        }
        d = l.p[hit as usize];
        x.c = l.c[hit as usize];
        x.k = l.k;
    } else if y.kind != TypeKind::TYPE_GENERIC {
        return x;
    }
    for i in 0..gens.len {
        if d.module == m && ea.list(gens)[i as usize] == d.node {
            x.par = i;
            x.kind = pick(y.kind == TypeKind::TYPE_GENERIC, XA_PARAM, XA_FORM);
            return x;
        }
    }
    return x;
}

pub(package) fn xarg_solve(x: &XArg, v: i128, bt: BuiltinType, ptr32: bool, out: &mut i128) bool {
    let mut d = v;
    if !lin_acc(&mut d, i128::from_i64(-1), x.k) {
        return false;
    }
    let mut r = i128::zero();
    let q = d.divmod(&x.c, &mut r);
    if !r.is_zero() || !bt_holds(bt, q, ptr32) {
        return false;
    }
    *out = q;
    return true;
}

fn w_floor_div(n: Int<256>, d: Int<256>) Int<256> {
    let mut r = Int::<256>::zero();
    let q = n.divmod(&d, &mut r);
    if !r.is_zero() && r.is_negative() != d.is_negative() {
        return q - Int::<256>::one();
    }
    return q;
}

fn w_ceil_div(n: Int<256>, d: Int<256>) Int<256> {
    return w_floor_div(n.wrapping_neg(), d).wrapping_neg();
}

fn w_mod(n: Int<256>, m: Int<256>) Int<256> {
    return n - m * w_floor_div(n, m);
}

fn w_gcd(a: Int<256>, b: Int<256>) Int<256> {
    let mut x = a;
    let mut y = b;
    for _ in 0..512 {
        if y.is_zero() {
            return x;
        }
        let r = w_mod(x, y);
        x = y;
        y = r;
    }
    panic("w_gcd: Euclid's algorithm did not end");
}

fn w_inv(a: Int<256>, m: Int<256>) Int<256> {
    let mut r0 = m;
    let mut r1 = w_mod(a, m);
    let mut t0 = Int::<256>::zero();
    let mut t1 = Int::<256>::one();
    for _ in 0..512 {
        if r1.is_zero() {
            return w_mod(t0, m);
        }
        let q = w_floor_div(r0, r1);
        let r2 = r0 - q * r1;
        let t2 = t0 - q * t1;
        r0 = r1;
        r1 = r2;
        t0 = t1;
        t1 = t2;
    }
    panic("w_inv: extended Euclid did not end");
}

fn xarg_image(
    x: &XArg,
    bt: BuiltinType,
    ptr32: bool,
    vlo: Int<256>,
    vhi: Int<256>,
    lo: &mut Int<256>,
    hi: &mut Int<256>,
) bool {
    let mut al = i128::zero();
    let mut ah = i128::zero();
    bt_range(bt, ptr32, &mut al, &mut ah);
    let c = Int::<256>::widen(&x.c);
    let k = Int::<256>::widen(&x.k);
    let neg = c.is_negative();
    let mut amin = Int::<256>::widen(&al);
    let mut amax = Int::<256>::widen(&ah);
    let bmin = w_ceil_div(pick(neg, vhi, vlo) - k, c);
    let bmax = w_floor_div(pick(neg, vlo, vhi) - k, c);
    if bmin > amin {
        amin = bmin;
    }
    if bmax < amax {
        amax = bmax;
    }
    if amin > amax {
        return false;
    }
    let e1 = c * amin + k;
    let e2 = c * amax + k;
    *lo = pick(neg, e2, e1);
    *hi = pick(neg, e1, e2);
    return true;
}

pub(package) fn xarg_forms_meet(x1: &XArg, bt1: BuiltinType, x2: &XArg, bt2: BuiltinType, vbt: BuiltinType, ptr32: bool) bool {
    let mut vl = i128::zero();
    let mut vh = i128::zero();
    bt_range(vbt, ptr32, &mut vl, &mut vh);
    let vlo = Int::<256>::widen(&vl);
    let vhi = Int::<256>::widen(&vh);
    let mut l1 = Int::<256>::zero();
    let mut h1 = Int::<256>::zero();
    let mut l2 = Int::<256>::zero();
    let mut h2 = Int::<256>::zero();
    if !xarg_image(x1, bt1, ptr32, vlo, vhi, &mut l1, &mut h1) {
        return false;
    }
    if !xarg_image(x2, bt2, ptr32, vlo, vhi, &mut l2, &mut h2) {
        return false;
    }
    let lo = pick(l1 > l2, l1, l2);
    let hi = pick(h1 < h2, h1, h2);
    if lo > hi {
        return false;
    }
    let s1 = Int::<256>::widen(&x1.c).abs();
    let s2 = Int::<256>::widen(&x2.c).abs();
    let k1 = Int::<256>::widen(&x1.k);
    let d = Int::<256>::widen(&x2.k) - k1;
    let g = w_gcd(s1, s2);
    if !w_mod(d, g).is_zero() {
        return false;
    }
    let m2 = s2 / g;
    let mut t = Int::<256>::zero();
    if m2 > Int::<256>::one() {
        t = w_mod(w_mod(d / g, m2) * w_inv(s1 / g, m2), m2);
    }
    let v = k1 + s1 * t;
    let l = s1 * m2;
    return v + l * w_ceil_div(lo - v, l) <= hi;
}

pub(package) fn xarg_solve_lin(x: &XArg, r: &ConstLin, bt: BuiltinType, out: &mut ConstLin) bool {
    *out = ConstLin::new(bt);
    let mut k = r.k;
    if r.div_of() != i128::one() || !lin_acc(&mut k, i128::from_i64(-1), x.k) {
        return false;
    }
    let mut rem = i128::zero();
    out.k = k.divmod(&x.c, &mut rem);
    if !rem.is_zero() {
        return false;
    }
    for i in 0..r.n {
        let q = r.c[i as usize].divmod(&x.c, &mut rem);
        if !rem.is_zero() || !out.add_term(r.p[i as usize], q) {
            return false;
        }
    }
    return true;
}

pub(package) fn iface_of_member(a: &Ast, member: NodeId) NodeId {
    let items = a.at_const(a.root).as_data.program.items;
    for i in 0..items.len {
        let iid = a.list(items)[i as usize];
        if a.at_const(iid).kind != NodeKind::NODE_INTERFACE {
            continue;
        }
        let ms = a.ext(iid).interface_def.items;
        for j in 0..ms.len {
            if a.list(ms)[j as usize] == member {
                return iid;
            }
        }
    }
    return NODE_NONE;
}

pub(package) fn ext_arity(ea: &Ast, ext: NodeId, n: u32) u32 {
    let tt = ea.ext(ext).extend_def.target_type;
    if tt == NODE_NONE || ea.at_const(tt).kind != NodeKind::NODE_TYPE_PATH {
        return 0;
    }
    let targs = ea.at_const(tt).as_data.type_path.args;
    let mut w: u32 = 0;
    for j in 0..targs.len {
        if ea.at_const(ea.list(targs)[j as usize]).kind != NodeKind::NODE_LIFETIME {
            w += 1;
        }
    }
    if w == 0 || w > n {
        return n;
    }
    return w;
}

pub(package) fn ext_is_identity(a: &Ast, pat: TypeId, ea: &Ast, m: ModuleId, ext: NodeId) bool {
    let mut it = TyInstance {};
    if pat == TYPE_NONE || ext_blanket(a, pat, ea, m, ext) >= 0 {
        return pat == TYPE_NONE;
    }
    if !a.targs_of(pat, &mut it) {
        return true;
    }
    let gens = ea.ext(ext).extend_def.generics;
    if ext_arity(ea, ext, it.n) != gens.len {
        return false;
    }
    for j in 0..gens.len {
        let y = *a.type_at(it.args[j as usize]);
        if y.kind != TypeKind::TYPE_GENERIC || y.module != m || y.as_data.decl != ea.list(gens)[j as usize] {
            return false;
        }
    }
    return true;
}

pub(package) fn ext_blanket(a: &Ast, pat: TypeId, ea: &Ast, m: ModuleId, ext: NodeId) i32 {
    if pat == TYPE_NONE {
        return -1;
    }
    let y = *a.type_at(pat);
    if y.kind != TypeKind::TYPE_GENERIC || y.module != m {
        return -1;
    }
    let gens = ea.ext(ext).extend_def.generics;
    for i in 0..gens.len {
        if ea.list(gens)[i as usize] == y.as_data.decl {
            return i as i32;
        }
    }
    return -1;
}

pub(package) const fn ext_blanket_syn(ea: &Ast, m: ModuleId, ext: NodeId) i32 {
    let ed = ea.ext_extend(ext);
    let r = ea.resolution_def(ed.target_type);
    if r.module != m || r.node == NODE_NONE {
        return -1;
    }
    for i in 0..ed.generics.len {
        if ea.list(ed.generics)[i as usize] == r.node {
            return i as i32;
        }
    }
    return -1;
}

pub(package) fn ext_free_params(a: &Ast, pat: TypeId, ea: &Ast, m: ModuleId, ext: NodeId) u64 {
    let gens = ea.ext(ext).extend_def.generics;
    let all = pick(gens.len >= 64, ~0u64, (1u64 << gens.len as u64) - 1);
    let b = ext_blanket(a, pat, ea, m, ext);
    if b >= 0 {
        return all & ~(1u64 << b as u64);
    }
    let mut it = TyInstance {};
    if pat == TYPE_NONE || !a.targs_of(pat, &mut it) {
        return all;
    }
    if ext_is_identity(a, pat, ea, m, ext) {
        return 0;
    }
    let mut named: u64 = 0;
    for j in 0..ext_arity(ea, ext, it.n) {
        let x = xarg_of(a, it.args[j as usize], ea, m, gens);
        if (x.kind == XA_PARAM || x.kind == XA_FORM) && x.par < 64 {
            named = named | 1u64 << x.par as u64;
        }
    }
    return all & ~named;
}

pub(package) fn ext_keyed(ea: &Ast, ext: NodeId) bool {
    let pat = ea.type_of(ea.ext(ext).extend_def.target_type);
    return pat != TYPE_NONE && (ext_blanket(ea, pat, ea, ea.module, ext) >= 0 || ext_free_params(
        ea,
        pat,
        ea,
        ea.module,
        ext,
    ) != 0);
}

pub(package) fn lin_subst(
    dst: &Ast,
    src: &Ast,
    idx: u32,
    params: *const DefId,
    args: *const TypeId,
    n: i32,
    out: &mut ConstLin,
    ptr32: bool,
    depth: i32,
) bool {
    return lin_subst_form(dst, src.const_lin_at(idx), params, args, n, out, ptr32, depth);
}

pub(package) fn lin_subst_form(
    dst: &Ast,
    form: &ConstLin,
    params: *const DefId,
    args: *const TypeId,
    n: i32,
    out: &mut ConstLin,
    ptr32: bool,
    depth: i32,
) bool {
    if depth > 12 {
        return false;
    }
    let divided = form.div_of() != i128::one();
    if divided && (!out.k.is_zero() || out.n != 0 || out.div_of() != i128::one()) {
        return false;
    }
    if !lin_subst_terms(dst, form, params, args, n, out, ptr32, depth) {
        return false;
    }
    if divided {
        out.div = form.div;
    }
    return true;
}

fn lin_subst_terms(
    dst: &Ast,
    form: &ConstLin,
    params: *const DefId,
    args: *const TypeId,
    n: i32,
    out: &mut ConstLin,
    ptr32: bool,
    depth: i32,
) bool {
    if !lin_acc(&mut out.k, i128::one(), form.k) {
        return false;
    }
    for i in 0..form.n {
        let coeff = form.c[i as usize];
        if coeff.is_zero() {
            continue;
        }
        let d = form.p[i as usize];
        let mut bound = TYPE_NONE;
        for j in 0..n {
            if unsafe params[j as usize].module == d.module && unsafe params[j as usize].node == d.node {
                bound = unsafe args[j as usize];
            }
        }
        if bound == TYPE_NONE {
            if !out.add_term(d, coeff) {
                return false;
            }
            continue;
        }
        let by = *dst.type_at(bound);
        if by.kind == TypeKind::TYPE_CONST {
            if !lin_acc(&mut out.k, coeff, by.cval()) {
                return false;
            }
            continue;
        }
        if by.kind == TypeKind::TYPE_CONST_EXPR {
            let pf = *dst.const_lin_at(by.as_data.inst);
            let mut fp: [DefId; 4] = [[0] = DefId { module: 0, node: NODE_NONE }];
            let mut fa: [TypeId; 4] = [[0] = TYPE_NONE];
            let mut nbind: i32 = 0;
            for t in 0..pf.n {
                let q = pf.p[t as usize];
                if q.module == d.module && q.node == d.node {
                    continue;
                }
                let mut qa = TYPE_NONE;
                for j in 0..n {
                    if unsafe params[j as usize].module == q.module && unsafe params[j as usize].node == q.node {
                        qa = unsafe args[j as usize];
                    }
                }
                if qa != TYPE_NONE {
                    fp[nbind as usize] = q;
                    fa[nbind as usize] = qa;
                    nbind = nbind + 1;
                }
            }
            let mut inner = ConstLin::new(pf.ty);
            inner.to = pf.to;
            if !lin_subst(dst, dst, by.as_data.inst, &fp[0], &fa[0], nbind, &mut inner, ptr32, depth + 1) {
                return false;
            }
            if inner.is_concrete() {
                let mut iv = i128::zero();
                if !inner.finish(inner.k, ptr32, &mut iv) || !lin_acc(&mut out.k, coeff, iv) {
                    return false;
                }
                continue;
            }
            out.ty = inner.ty;
            if !inner.scale(coeff, out) {
                return false;
            }
            continue;
        }
        if by.kind == TypeKind::TYPE_GENERIC {
            if !out.add_term(DefId { module: by.module, node: by.as_data.decl }, coeff) {
                return false;
            }
            continue;
        }
        return false;
    }
    return true;
}

pub(package) static mut TS_ON: bool = false;
pub(package) static mut TS_COLLIDE: bool = false;
pub(package) static mut TS: [u64; TS_COUNT] = [[0] = 0u64];
pub(package) static mut TS_LAST: [u64; TS_COUNT] = [[0] = 0u64];
@thread_local
pub(package) static mut TS_DEPTH: u32 = 0;
pub(package) const TS_INTERN: usize = 0;
pub(package) const TS_INTERN_HIT: usize = 1;
pub(package) const TS_INTERN_PROBE: usize = 2;
pub(package) const TS_INTERN_REBUILD: usize = 3;
pub(package) const TS_INST: usize = 4;
pub(package) const TS_INST_HIT: usize = 5;
pub(package) const TS_INST_PROBE: usize = 6;
pub(package) const TS_REINTERN: usize = 14;
pub(package) const TS_REINTERN_NS: usize = 15;
pub(package) const TS_XTY: usize = 16;
pub(package) const TS_XTY_NS: usize = 17;
pub(package) const TS_XTY_HIT: usize = 18;
pub(package) const TS_LOWER: usize = 19;
pub(package) const TS_LOWER_HIT: usize = 20;
pub(package) const TS_LOWER_NS: usize = 21;
pub(package) const TS_LOWER_MEMO_N: usize = 22;
pub(package) const TS_IGADD: usize = 23;
pub(package) const TS_IGADD_HIT: usize = 24;
pub(package) const TS_IGADD_NS: usize = 25;
pub(package) const TS_IG_BYTES: usize = 26;
pub(package) const TS_LAY: usize = 27;
pub(package) const TS_LAY_HIT: usize = 28;
pub(package) const TS_LAY_SVC: usize = 29;
pub(package) const TS_XM_BYTES: usize = 30;
pub(package) const TS_FNSIG: usize = 31;
pub(package) const TS_LAY_RAW: usize = 32;
pub(package) const TS_LAY_NS: usize = 33;
pub(package) const TS_DECLIN: usize = 34;
pub(package) const TS_REBUILD_N: usize = 35;
pub(package) const TS_LOWER_SIG: usize = 36;
pub(package) const TS_LAY_INS: usize = 37;
pub(package) const TS_COUNT: usize = 40;

pub(package) fn ts_init() {
    unsafe TS_ON = stdlib::getenv("SC_TYPE_STATS") != null;
    unsafe TS_COLLIDE = stdlib::getenv("SC_TYPE_COLLIDE") != null;
}

pub(package) fn ts_add(i: usize, v: u64) {
    let _ = unsafe atomic::add_u64(&mut TS[i], v, 0);
}

pub(package) fn ts_get(i: usize) u64 {
    return unsafe TS[i];
}

pub(package) fn ts_now() u64 {
    return sc_runtime::sc_rt_now_ns();
}

pub(package) fn ts_phase(label: str) {
    if !unsafe TS_ON {
        return;
    }
    eprintln(
        "type-stats[{}]: intern {} inst {} | reintern {} ({} us) xty {} ({} us) lower {} ({} us) | ig-add {} ({} us) layout {}",
        label,
        ts_delta(TS_INTERN),
        ts_delta(TS_INST),
        ts_delta(TS_REINTERN),
        ts_delta(TS_REINTERN_NS) / 1000,
        ts_delta(TS_XTY),
        ts_delta(TS_XTY_NS) / 1000,
        ts_delta(TS_LOWER),
        ts_delta(TS_LOWER_NS) / 1000,
        ts_delta(TS_IGADD),
        ts_delta(TS_IGADD_NS) / 1000,
        ts_delta(TS_LAY),
    );
    eprintln(
        "type-stats[{}]: fn_sig {} foreign decl types {} foreign lowerings in signatures {} | layouts computed {} ({} us) cached {} | index rebuild entries {}",
        label,
        ts_delta(TS_FNSIG),
        ts_delta(TS_DECLIN),
        ts_delta(TS_LOWER_SIG),
        ts_delta(TS_LAY_RAW),
        ts_delta(TS_LAY_NS) / 1000,
        ts_delta(TS_LAY_INS),
        ts_delta(TS_REBUILD_N),
    );
    for i in 0..TS_COUNT {
        unsafe TS_LAST[i] = unsafe TS[i];
    }
}

fn ts_delta(i: usize) u64 {
    return unsafe TS[i] - unsafe TS_LAST[i];
}

pub(package) const fn fnv(s: str) u64 {
    let mut h: u64 = 0xcbf29ce484222325u64;
    for k in 0..s.len() {
        h = (h ^ s.byte_at(k) as u64).wrapping_mul(0x100000001b3u64);
    }
    return h;
}

pub(package) const fn skey_mix(h: u64, v: u64) u64 {
    let mut x = (h.wrapping_mul(0x9E3779B97F4A7C15u64) ^ v).wrapping_mul(1099511628211u64);
    x = (x ^ x >> 30).wrapping_mul(0xBF58476D1CE4E5B9u64);
    x = (x ^ x >> 27).wrapping_mul(0x94D049BB133111EBu64);
    return x ^ x >> 31;
}

pub(package) const fn const_lin_eq(a: &ConstLin, b: &ConstLin) bool {
    if a.k != b.k || a.div_of() != b.div_of() || a.ty != b.ty || a.to != b.to {
        return false;
    }
    let mut na: i32 = 0;
    for i in 0..a.n {
        if a.c[i as usize].is_zero() {
            continue;
        }
        na = na + 1;
        let mut found = false;
        for j in 0..b.n {
            if b.p[j as usize].module == a.p[i as usize].module && b.p[j as usize].node == a.p[i as usize].node && b.c[j as usize] == a.c[i as usize] {
                found = true;
            }
        }
        if !found {
            return false;
        }
    }
    let mut nb: i32 = 0;
    for j in 0..b.n {
        if !b.c[j as usize].is_zero() {
            nb = nb + 1;
        }
    }
    return na == nb;
}

/// Payload for `TYPE_ARRAY`, `TYPE_SIMD`, and `TYPE_MASK`. When `Ty.qualifier == ARR_SYM`, `len`
/// holds a symbolic `TypeId` (`TYPE_CONST`/`TYPE_CONST_EXPR`/`TYPE_GENERIC`) instead of a count.
pub(package) struct TyArr {
    pub(package) elem: TypeId,
    pub(package) len: u32,
}
pub(package) const ARR_SYM: u8 = 1;
/// `Ty.qualifier` bit marking a pattern type whose base overlays the low payload word and whose
/// `TYPE_PATTERN` sits in `as_data.pat.slot`.
pub(package) const TQ_PAT: u8 = 0x40;
pub(package) const PK_RANGE: u8 = 0;
pub(package) const PK_VARIANT: u8 = 1;
pub(package) const PK_HI_EXCL: u8 = 2;
/// Overlay payload for pattern-refined types (`TQ_PAT` set): `head` keeps the underlying builtin,
/// enum `NodeId`, or instance record, and `slot` points to the interned `TYPE_PATTERN`.
pub(package) struct TyPat {
    pub(package) head: u32,
    pub(package) slot: TypeId,
}
/// Payload for `TYPE_FIELD_PROJECTION` (field type of a generic `owner` at `binder`).
pub(package) struct TyProj {
    pub(package) owner: TypeId,
    pub(package) binder: NodeId,
}
/// `Ty.qualifier` bits on `TYPE_FUNCTION`: signature record (`FN_SIG`), `move fn` (`FN_MOVE`),
/// or generic-function closure instance (`FN_INST`).
pub(package) const FN_SIG: u8 = 1;
pub(package) const FN_MOVE: u8 = 2;
pub(package) const FN_INST: u8 = 4;
/// Packed lifetime-class encoding for `TyInstance.lts`: up to `LTS_MAX` 4-bit classes inline,
/// `LTS_EXT` spills 8 classes per trailing `TYPE_CONST` slot, and `LTS_WIDE` marks overflow.
pub(package) const LTS_MAX: u32 = 15;
pub(package) const LTS_WIDE: u64 = 0x10;
pub(package) const LTS_EXT: u64 = 0x20;
pub(package) const LC_FREE: u8 = 0;
pub(package) const LC_STATIC: u8 = 1;
pub(package) const LC_GROUP: u8 = 2;
pub(package) const LC_OUTER: u8 = 128;
pub(package) const LC_TOO_MANY: u8 = 255;
pub(package) const LP_OUTER: u8 = 9;
pub(package) const LP_GROUPS: u8 = 7;
pub(package) const LTF_INV: u8 = 1;
pub(package) const LTF_REF: u8 = 2;
pub(package) const LTF_BEHIND: u8 = 4;
pub(package) const LTF_CONTRA: u8 = 8;

/// 2-bit variance lattice (bit 0 covariant, bit 1 contravariant) so join is bitwise OR.
pub(package) const V_BIVARIANT: u32 = 0;
pub(package) const V_COVARIANT: u32 = 1;
pub(package) const V_CONTRAVARIANT: u32 = 2;
pub(package) const V_INVARIANT: u32 = 3;

pub(package) const fn lts_slots(lts: u64) u32 {
    if (lts & 255u64) != LTS_EXT {
        return 0;
    }
    return ((lts >> 8) as u32 + 7) / 8;
}

pub(package) const fn rec_len(it: &TyInstance) u32 {
    return it.module as u32 + it.decl + lts_slots(it.lts);
}

pub(package) const fn lt_default(cls: &Vector<u8>, nres: u32) bool {
    for k in 0..cls.len() {
        if cls[k] == LC_STATIC || cls[k] >= LC_OUTER || nres == 0 && cls[k] != LC_FREE || nres != 0 && cls[k] != LC_GROUP {
            return false;
        }
    }
    return nres == 0 || cls.len() as u32 == nres + 1;
}

pub(package) const fn lts_class(lts: u64, k: u32) u8 {
    if k >= (lts & 15u64) as u32 {
        return LC_FREE;
    }
    let c = (lts >> (4 + 4 * k) as u64 & 15u64) as u8;
    if c >= LP_OUTER {
        return c - LP_OUTER + LC_OUTER;
    }
    return c;
}
pub(package) const NO_REC: u32 = 0xFFFFFFFF;
/// Payload for `TYPE_FUNCTION`: `decl` is the function `NodeId` (`NODE_NONE` for bare fn types)
/// and `sig` indexes the parameter/return signature `TyInstance` (`NO_REC` if none).
pub(package) struct TyFn {
    pub(package) decl: NodeId,
    pub(package) sig: u32,
}
/// 8-byte payload union for `Ty`; `word` aliases every byte for single-word hashing and equality
/// (`static_assert(sizeof(TyAs) == 8)`).
pub(package) union TyAs {
    pub(package) builtin: BuiltinType,
    pub(package) elem: TypeId,
    pub(package) decl: NodeId,
    pub(package) inst: u32,
    pub(package) arr: TyArr,
    pub(package) value: i64,
    pub(package) proj: TyProj,
    pub(package) fnp: TyFn,
    pub(package) pat: TyPat,
    pub(package) word: u64,
}
/// Interned 16-byte canonical type descriptor stored in `TypePool`.
/// `concrete` is true iff the type contains no unsubstituted generic type/const parameters;
/// `qualifier` carries mutability, `ARR_SYM`, `TQ_PAT`, `FN_*`, or `BuiltinType` for `TYPE_CONST`.
@derive(Copy)
pub(package) struct Ty {
    pub(package) kind: TypeKind,
    pub(package) qualifier: u8,
    pub(package) concrete: bool,
    pub(package) module: ModuleId,
    pub(package) as_data: TyAs,
}

extend Ty {
    @always_inline
    pub(package) const fn builtin(self: &Self) BuiltinType {
        if self.kind != TypeKind::TYPE_BUILTIN {
            panic("Ty::builtin: non-builtin type");
        }
        return unsafe self.as_data.builtin;
    }

    pub(package) const fn cbt(self: &Self) BuiltinType {
        return self.qualifier as BuiltinType;
    }

    pub(package) const fn cval(self: &Self) i128 {
        return cval_exact(self.as_data.value, self.cbt());
    }

    pub(package) const fn arr_sym(self: &Self) bool {
        return self.qualifier == ARR_SYM && self.arr_like();
    }

    pub(package) const fn arr_like(self: &Self) bool {
        return self.kind == TypeKind::TYPE_ARRAY || self.is_vec();
    }

    pub(package) const fn is_vec(self: &Self) bool {
        return self.kind == TypeKind::TYPE_SIMD || self.kind == TypeKind::TYPE_MASK;
    }

    pub(package) const fn has_pat(self: &Self) bool {
        return (self.qualifier & TQ_PAT) != 0 && (self.kind == TypeKind::TYPE_BUILTIN || self.kind == TypeKind::TYPE_ENUM || self.kind == TypeKind::TYPE_INSTANCE);
    }

    pub(package) const fn pat(self: &Self) TypeId {
        return pick(self.has_pat(), self.as_data.pat.slot, TYPE_NONE);
    }

    pub(package) const fn dyn_owns(self: &Self) bool {
        return self.kind == TypeKind::TYPE_DYN && self.qualifier == TypeQualifier::TYPE_QUAL_NONE as u8;
    }

    pub(package) const fn fn_sig(self: &Self) bool {
        return self.kind == TypeKind::TYPE_FUNCTION && (self.qualifier & FN_SIG) != 0;
    }

    pub(package) const fn fn_inst(self: &Self) bool {
        return self.kind == TypeKind::TYPE_FUNCTION && (self.qualifier & FN_INST) != 0;
    }

    pub(package) const fn rec(self: &Self) u32 {
        if self.kind == TypeKind::TYPE_INSTANCE || self.kind == TypeKind::TYPE_DYN || self.kind == TypeKind::TYPE_ASSOC {
            return self.as_data.inst;
        }
        if self.fn_sig() || self.fn_inst() {
            return self.as_data.fnp.sig;
        }
        return NO_REC;
    }

    pub(package) const fn set_rec(self: &mut Self, r: u32) {
        if self.fn_sig() || self.fn_inst() {
            self.as_data.fnp.sig = r;
        } else {
            self.as_data.inst = r;
        }
    }
}

spec fn ty_mix(t: &Ty) u64 {
    return skey_mix(skey_mix(0xcbf29ce484222325u64, t.head()), t.as_data.word);
}

extend Ty as Hash {
    spec fn hash_chunks(self: &Self) Seq<Seq<u8>> {
        return Seq::<Seq<u8>>::empty().push(le_u64(ty_mix(self)));
    }

    lemma hash_equiv(a: &Self, b: &Self) {}

    pub fn hash_into<H: Hasher>(self: &Self, h: &mut H) {
        let x = skey_mix(skey_mix(0xcbf29ce484222325u64, self.head()), self.as_data.word);
        after_one(&*h, le_u64(x));
        h.write_u64(x);
    }
}

extend Ty as Eq {
    spec fn equiv(self: &Self, other: &Self) bool {
        return self.head() == other.head() && self.as_data.word == other.as_data.word;
    }

    pub fn eq(self: &Self, other: &Self) bool {
        return self.head() == other.head() && self.as_data.word == other.as_data.word;
    }

    lemma equiv_refl(a: &Self) {}

    lemma equiv_sym(a: &Self, b: &Self) {}

    lemma equiv_trans(a: &Self, b: &Self, c: &Self) {}
}

extend Ty {
    pub(module) const fn head(self: &Self) u64 {
        return self.kind as u64 | self.qualifier as u64 << 8 | self.concrete as u64 << 16 | self.module as u64 << 32;
    }
}

static_assert(sizeof(TyAs) == 8, "TyAs must be one word: `word` holds every byte");

pub(package) const fn array_ty(k: TypeKind, elem: TypeId, lt: TypeId, ly: &Ty) Ty {
    if k != TypeKind::TYPE_ARRAY {
        return Ty { kind: k, qualifier: ARR_SYM, as_data: TyAs { arr: TyArr { elem: elem, len: lt } } };
    }
    if ly.kind == TypeKind::TYPE_CONST && ly.as_data.value >= 0 && ly.as_data.value <= 0xFFFFFFFFi64 {
        return Ty { kind: TYPE_ARRAY, as_data: TyAs { arr: TyArr { elem: elem, len: ly.as_data.value as u32 } } };
    }
    return Ty { kind: TYPE_ARRAY, qualifier: ARR_SYM, as_data: TyAs { arr: TyArr { elem: elem, len: lt } } };
}

pub(package) const TUPLE_MAX: u32 = 8;

/// Instantiation or signature record stored in `TypePool.insts`.
/// For `TYPE_INSTANCE`/`TYPE_DYN`/`TYPE_ASSOC`, `(module, decl)` names the generic declaration and
/// `args[0..n]` hold its type/const arguments; for `TYPE_FUNCTION` signatures, `module` is param
/// count, `decl` is return count, and `lts` encodes packed lifetime classes (with `LTS_EXT` spill).
@derive(Copy)
pub(package) struct TyInstance {
    pub(package) module: ModuleId,
    pub(package) decl: NodeId,
    pub(package) n: u8,
    pub(package) args: [TypeId; 8],
    pub(package) lts: u64,
}
/// Recorded method call edge from `owner` (enclosing function) on receiver `recv` to `callee`,
/// sorted and deduplicated in `compact_closed` for package reachability.
pub(package) struct MethodRef {
    pub(package) owner: NodeId,
    pub(package) recv: TypeId,
    pub(package) callee: DefId,
}

/// Arbitrary-width integer literal (up to 1024-bit in `limbs`) attached to `node` with type `ty`.
pub(package) struct WideLit {
    pub(package) node: NodeId,
    pub(package) ty: TypeId,
    pub(package) limbs: [u64; 16],
}

/// Implicit coercion insertion recorded at `node`, converting to `target` via interface `method`.
pub(package) struct CoerceUse {
    pub(package) node: NodeId,
    pub(package) target: TypeId,
    pub(package) method: DefId,
}

/// Call at `node` dispatched through a generic interface bound (`iface`), resolved at monomorphization.
pub(package) struct BoundCall {
    pub(package) node: NodeId,
    pub(package) iface: TypeId,
}

/// Desugaring metadata for a sequence/slice pattern on a custom `SeqPattern` receiver at `node`.
pub(package) struct SeqPatUse {
    pub(package) node: NodeId,
    pub(package) recv_ty: TypeId,
    pub(package) elem_ty: TypeId,
    pub(package) rest_ty: TypeId,
    pub(package) range_ty: TypeId,
    pub(package) index_bc: TypeId,
    pub(package) len_md: DefId,
    pub(package) index_md: DefId,
    pub(package) range_md: DefId,
}

/// Desugaring metadata for a `MatchView` projection invoked before pattern matching at `node`.
pub(package) struct MatchViewUse {
    pub(package) node: NodeId,
    pub(package) recv_ty: TypeId,
    pub(package) view_ty: TypeId,
    pub(package) view_md: DefId,
}

/// Deferred trait/associated-type projection obligation emitted inside a generic function `fnd`.
/// Verified on each concrete instantiation when `guard` branch conditions hold (`demand` marks
/// conditional `if`/`match` obligations vs unconditional function-wide obligations).
pub(package) struct ProjOb {
    pub(package) fnd: NodeId,
    pub(package) owner: TypeId,
    pub(package) iface: DefId,
    pub(package) demand: bool,
    pub(package) n: u8,
    pub(package) args: [TypeId; 16],
    pub(package) guard: ObGuard,
    pub(package) mode: u8,
}

/// Branch-guard handle referencing a linked chain of `GuardEnt` conditions in `Ast.ob_guards`.
pub(package) struct ObGuard {
    pub(package) m: ModuleId,
    pub(package) binder: NodeId,
    pub(package) chain: u32, // Index into `Ast.ob_guards` (`UINT32_MAX` when unguarded)
}

/// Single branch condition node in an `ObGuard` parent-pointer chain (`taken` = true/false arm).
pub(package) struct GuardEnt {
    pub(package) cond: NodeId,
    pub(package) taken: bool,
    pub(package) parent: u32,
}

/// Generic frame argument snapshot recorded at `node` for reconstructing outer type arguments.
pub(package) struct FrameUse {
    pub(package) node: NodeId,
    pub(package) n: u8,
    pub(package) args: [TypeId; 8],
}

/// Concrete generic arguments (`args[0..n]`) bound at a call or path site `node` for monomorphization.
pub(package) struct MonoUse {
    pub(package) node: NodeId,
    pub(package) n: u8,
    pub(package) args: [TypeId; 8],
}

/// Before/after entry counts recorded when body-local side tables are released post-lowering.
@derive(Persist)
pub(package) struct Released {
    pub(package) on: bool,
    pub(package) pre: u32,
    pub(package) post: u32,
}
/// Unsizing coercion at `node` converting concrete `src` into fat pointer `dyn_ty` (with optional `alloc`).
pub(package) struct DynUse {
    pub(package) node: NodeId,
    pub(package) src: TypeId,
    pub(package) dyn_ty: TypeId,
    pub(package) alloc: TypeId,
}
/// Auto-deref chain (`n <= 8` hops) recorded at `node` from receiver types `recv` via `Deref` `method`s.
pub(package) struct DerefUse {
    pub(package) node: NodeId,
    pub(package) target: TypeId,
    pub(package) n: u8,
    pub(package) recv: [TypeId; 8],
    pub(package) method: [DefId; 8],
}

spec fn inst_mix(t: &TyInstance, i: u8) u64
    decreases i
{
    return if i == 0 {
        skey_mix(skey_mix(0xcbf29ce484222325u64, t.module as u64 << 32 | t.decl as u64), t.n)
    } else {
        skey_mix(inst_mix(t, i - 1), unsafe t.args[i - 1])
    };
}

lemma inst_mix_equiv(a: &TyInstance, b: &TyInstance, i: u8)
    requires a.module == b.module && a.decl == b.decl && a.n == b.n && forall k in 0..i {
        unsafe a.args[k] == unsafe b.args[k]
    }
    ensures inst_mix(a, i) == inst_mix(b, i)
    decreases i
{
    if i > 0 {
        inst_mix_equiv(a, b, i - 1);
    }
}

extend TyInstance as Hash {
    spec fn hash_chunks(self: &Self) Seq<Seq<u8>> {
        let x = inst_mix(self, self.n);
        return Seq::<Seq<u8>>::empty().push(
            le_u64(
                if self.lts != 0 {
                    skey_mix(x, self.lts)
                } else {
                    x
                },
            ),
        );
    }

    lemma hash_equiv(a: &Self, b: &Self) {
        inst_mix_equiv(a, b, a.n);
    }

    pub fn hash_into<H: Hasher>(self: &Self, h: &mut H) {
        let mut x = skey_mix(0xcbf29ce484222325u64, self.module as u64 << 32 | self.decl as u64);
        x = skey_mix(x, self.n);
        for i in 0..self.n
            invariant x == inst_mix(self, i)
        {
            x = skey_mix(x, unsafe self.args[i]);
        }
        if self.lts != 0 {
            x = skey_mix(x, self.lts);
        }
        after_one(&*h, le_u64(x));
        h.write_u64(x);
    }
}
extend TyInstance as Eq {
    spec fn equiv(self: &Self, other: &Self) bool {
        return self.module == other.module && self.decl == other.decl && self.n == other.n && self.lts == other.lts && forall k in 0..self.n {
            unsafe self.args[k] == unsafe other.args[k]
        };
    }

    pub fn eq(self: &Self, other: &Self) bool {
        if self.module != other.module || self.decl != other.decl || self.n != other.n || self.lts != other.lts {
            return false;
        }
        for i in 0..self.n
            invariant forall k in 0..i { unsafe self.args[k] == unsafe other.args[k] }
        {
            if unsafe self.args[i] != unsafe other.args[i] {
                return false;
            }
        }
        return true;
    }

    lemma equiv_refl(a: &Self) {}

    lemma equiv_sym(a: &Self, b: &Self) {}

    lemma equiv_trans(a: &Self, b: &Self, c: &Self) {}
}

/// Realloc-stable append-only chunked arena backing intern pools. Entries never move once pushed;
/// writers serialize externally while lock-free readers observe Release/Acquire `n`.
pub(package) const POOL_SHIFT: usize = 12;
pub(package) const POOL_CHUNK: usize = 1usize << 12;
pub(package) const POOL_SLOTS: usize = 512;

/// Fixed-chunk append-only storage (`POOL_CHUNK` elements per chunk, up to `POOL_SLOTS` chunks)
/// backing `TypePool` so existing `&T` references never invalidate during parallel growth.
pub(package) struct ChunkPool<T: Copy> {
    tab: Vector<Vector<T>>,
    nchunks: u32,
    pub(module) n: usize, // Atomic Release/Acquire element count observed by lock-free readers
}

extend<T: Copy> ChunkPool<T> {
    pub(package) const fn new() ChunkPool<T> {
        return ChunkPool::<T> { tab: Vector::<Vector<T>>::new(), nchunks: 0, n: 0 };
    }

    @always_inline
    const fn tab_ptr(self: &Self) *const Vector<T> {
        return self.tab.as_ptr();
    }

    @always_inline
    const fn tab_mut_ptr(self: &mut Self) *mut Vector<T> {
        return self.tab.as_mut_ptr();
    }

    const fn chunk(self: &Self, c: usize) *const T {
        return unsafe (*(self.tab_ptr() + c)).as_ptr();
    }

    const fn chunk_mut(self: &mut Self, c: usize) *mut T {
        return unsafe (*(self.tab_mut_ptr() + c)).as_mut_ptr();
    }

    pub(package) fn len(self: &Self) usize {
        return unsafe atomic::load_usize(&self.n, 1);
    }

    pub(package) const fn at(self: &Self, i: usize) &T {
        return unsafe &*(self.chunk(i >> POOL_SHIFT) + (i & POOL_CHUNK - 1));
    }

    pub(package) fn push(self: &mut Self, v: T) {
        let i = self.n;
        if i >> POOL_SHIFT >= self.nchunks as usize {
            if self.tab.capacity() == 0 {
                self.tab = Vector::<Vector<T>>::with_capacity(POOL_SLOTS);
            }
            if self.nchunks as usize >= POOL_SLOTS {
                panic("intern pool exceeded its fixed capacity");
            }
            self.tab.push(Vector::<T>::with_capacity(POOL_CHUNK));
            self.nchunks += 1;
        }
        unsafe self.chunk_mut(i >> POOL_SHIFT)[i & POOL_CHUNK - 1] = v;
        unsafe atomic::store_usize(&mut self.n, i + 1, 2);
    }

    pub(package) const fn index_mut(self: &mut Self, i: usize) &mut T {
        return unsafe &mut *(self.chunk_mut(i >> POOL_SHIFT) + (i & POOL_CHUNK - 1));
    }

    pub(package) const fn set(self: &mut Self, i: usize, v: T) {
        unsafe self.chunk_mut(i >> POOL_SHIFT)[i & POOL_CHUNK - 1] = v;
    }

    pub(package) fn run_start(self: &mut Self, need: usize, v: T) usize {
        if need > POOL_CHUNK {
            panic("node list exceeds one arena chunk");
        }
        while (self.n & POOL_CHUNK - 1) + need > POOL_CHUNK {
            self.push(v);
        }
        return self.n;
    }

    pub(package) const fn ptr_at(self: &Self, i: usize) *const T {
        if i >> POOL_SHIFT >= self.nchunks as usize {
            return self.tab.as_ptr() as *const T;
        }
        return unsafe (self.chunk(i >> POOL_SHIFT) + (i & POOL_CHUNK - 1));
    }

    pub(package) const fn slice_at(self: &Self, start: usize, len: usize) []T {
        if len == 0 {
            return unsafe Slice::<T> { ptr: self.tab.as_ptr() as *const T, len: 0 };
        }
        let c = start >> POOL_SHIFT;
        let off = start & POOL_CHUNK - 1;
        let total = unsafe atomic::load_usize(&self.n, 1);
        if c >= self.nchunks as usize || off + len > POOL_CHUNK || start + len > total {
            panic("ChunkPool::slice_at: range out of bounds");
        }
        return unsafe Slice::<T> { ptr: self.chunk(c) + off, len: len };
    }

    pub(package) fn clear(self: &mut Self) {
        unsafe atomic::store_usize(&mut self.n, 0, 2);
    }

    pub(package) const fn retained(self: &Self) usize {
        return self.nchunks as usize * POOL_CHUNK * sizeof(T);
    }
}

pub(package) fn repack_small_vec<T: Copy>(v: &mut Vector<T>) {
    let n = v.len();
    if n == 0 {
        if v.capacity() != 0 {
            *v = Vector::<T>::new();
        }
        return;
    }
    if n * sizeof(T) > 32640 {
        return;
    }
    let mut nv = Vector::<T>::with_capacity(n);
    for i in 0..n {
        nv.push(*v.at(i));
    }
    *v = nv;
}

pub(module) fn repack_small_map<K: Copy + Hash + Eq, V: Copy>(m: &mut Map<K, V>) {
    let n = m.len();
    if n == 0 {
        if m.capacity() != 0 {
            *m = Map::<K, V>::new();
        }
        return;
    }
    let mut nm = Map::<K, V>::new();
    nm.reserve(n);
    for k in m.keys() {
        nm.insert(*k, *m.get(k).unwrap());
    }
    *m = nm;
}

pub(module) const SV_UNFROZEN: usize = 0xFFFFFFFFFFFFFFFFu64 as usize;

/// Flat vector when unfrozen; `freeze()` pins base capacity so concurrent readers of pre-existing
/// entries avoid reallocations and atomic barriers (`fast_len`), spilling growth into `ChunkPool`.
pub(package) struct SplitVec<T: Copy> {
    pub(module) base: Vector<T>,
    pub(module) split: usize,
    pub(module) ovf: ChunkPool<T>,
    pub(module) blen: usize,
    pub(module) fast_len: usize,
}

extend<T: Copy> SplitVec<T> {
    pub(package) fn new() SplitVec<T> {
        return SplitVec::<T> {
            base: Vector::<T>::new(),
            split: SV_UNFROZEN,
            ovf: ChunkPool::<T>::new(),
            blen: 0,
            fast_len: 0,
        };
    }

    pub(package) fn len(self: &Self) usize {
        if self.split == SV_UNFROZEN {
            return self.base.len();
        }
        return unsafe atomic::load_usize(&self.blen, 1) + self.ovf.len();
    }

    @always_inline
    pub(package) const fn at(self: &Self, i: usize) &T {
        let n = if self.split == SV_UNFROZEN {
            self.base.len()
        } else {
            self.fast_len
        };
        if i < n {
            return unsafe &*(self.base_ptr() + i);
        }
        return self.at_slow(i);
    }

    @always_inline
    pub(package) const fn get_or(self: &Self, i: usize, def: T) T {
        let n = if self.split == SV_UNFROZEN {
            self.base.len()
        } else {
            self.fast_len
        };
        if i < n {
            return unsafe *(self.base_ptr() + i);
        }
        return self.get_or_slow(i, def);
    }

    @cold
    const fn at_slow(self: &Self, i: usize) &T {
        if self.split == SV_UNFROZEN {
            return self.base.at(i);
        }
        if i < self.split {
            if i >= unsafe atomic::load_usize(&self.blen, 1) {
                panic("SplitVec::at: index out of bounds");
            }
            return unsafe &*(self.base_ptr() + i);
        }
        return self.ovf.at(i - self.split);
    }

    @cold
    const fn get_or_slow(self: &Self, i: usize, def: T) T {
        if self.split == SV_UNFROZEN {
            return def;
        }
        if i < self.split {
            if i < unsafe atomic::load_usize(&self.blen, 1) {
                return unsafe *(self.base_ptr() + i);
            }
            return def;
        }
        if i - self.split < self.ovf.len() {
            return *self.ovf.at(i - self.split);
        }
        return def;
    }

    pub(package) const fn index_mut(self: &mut Self, i: usize) &mut T {
        if i < self.split {
            return self.base.index_mut(i);
        }
        return self.ovf.index_mut(i - self.split);
    }

    pub(package) const fn set(self: &mut Self, i: usize, v: T) {
        if i < self.split {
            self.base.set(i, v);
        } else {
            self.ovf.set(i - self.split, v);
        }
    }

    pub(package) fn shrink_to_fit(self: &mut Self) {
        if self.split != SV_UNFROZEN {
            return;
        }
        if self.ovf.len() == 0 && self.ovf.retained() != 0 {
            self.ovf = ChunkPool::<T>::new();
        }
        let n = self.base.len();
        if self.base.capacity() > n + 16 {
            self.base.shrink_to_fit();
        }
    }

    pub(package) fn repack_small(self: &mut Self) {
        if self.split != SV_UNFROZEN {
            return;
        }
        if self.ovf.len() == 0 && self.ovf.retained() != 0 {
            self.ovf = ChunkPool::<T>::new();
        }
        repack_small_vec(&mut self.base);
    }

    @always_inline
    pub(package) fn push(self: &mut Self, v: T) {
        if self.split == SV_UNFROZEN {
            self.base.push(v);
        } else if self.base.len() < self.split {
            self.base.push(v);
            unsafe atomic::store_usize(&mut self.blen, self.base.len(), 2);
        } else {
            self.ovf.push(v);
        }
    }

    @always_inline
    pub(package) fn push_idx(self: &mut Self, v: T) usize {
        if self.split == SV_UNFROZEN {
            let idx = self.base.len();
            self.base.push(v);
            return idx;
        }
        if self.base.len() < self.split {
            let idx = self.base.len();
            self.base.push(v);
            unsafe atomic::store_usize(&mut self.blen, idx + 1, 2);
            return idx;
        }
        let idx = self.split + self.ovf.len();
        self.ovf.push(v);
        return idx;
    }

    pub(package) fn reserve(self: &mut Self, n: usize) {
        if self.split == SV_UNFROZEN {
            self.base.reserve(n);
        }
    }

    pub(package) const fn base_len(self: &Self) usize {
        return self.base.len();
    }
    pub(package) const fn base_ptr(self: &Self) *const T {
        return self.base.as_ptr();
    }
    pub(package) const fn base_slice(self: &Self) []T {
        return self.base.as_slice();
    }

    pub(package) const fn ptr_at(self: &Self, i: usize) *const T {
        if i < self.split {
            return unsafe (self.base.as_ptr() + i);
        }
        return self.ovf.ptr_at(i - self.split);
    }

    @always_inline
    pub(package) const fn slice_at(self: &Self, start: usize, len: usize) []T {
        let p = if len == 0 {
            self.base.as_ptr()
        } else {
            let n = if self.split == SV_UNFROZEN {
                self.base.len()
            } else {
                self.fast_len
            };
            if start < n && len <= n - start {
                unsafe (self.base.as_ptr() + start)
            } else {
                self.slice_at_slow(start, len).as_ptr()
            }
        };
        return unsafe Slice::<T> { ptr: p, len: len };
    }

    @cold
    const fn slice_at_slow(self: &Self, start: usize, len: usize) []T {
        if self.split == SV_UNFROZEN {
            return self.base.as_slice()[start..start + len];
        }
        if start < self.split {
            let bl = unsafe atomic::load_usize(&self.blen, 1);
            if start > bl || len > bl - start {
                panic("SplitVec::slice_at: range out of bounds");
            }
            return unsafe Slice::<T> { ptr: self.base.as_ptr() + start, len: len };
        }
        return self.ovf.slice_at(start - self.split, len);
    }

    pub(package) fn run_start(self: &mut Self, need: usize, v: T) usize {
        if self.split == SV_UNFROZEN || self.base.len() + need <= self.split {
            return self.base.len();
        }
        while self.base.len() < self.split {
            self.base.push(v);
        }
        unsafe atomic::store_usize(&mut self.blen, self.base.len(), 2);
        return self.split + self.ovf.run_start(need, v);
    }

    pub(package) const fn frozen(self: &Self) bool {
        return self.split != SV_UNFROZEN;
    }

    pub(package) const fn freeze(self: &mut Self) {
        if self.split != SV_UNFROZEN {
            panic("SplitVec::freeze: the array is frozen already");
        }
        self.split = self.base.capacity();
        self.blen = self.base.len();
        self.fast_len = self.base.len();
    }

    pub(package) fn thaw(self: &mut Self) {
        if self.split == SV_UNFROZEN {
            return;
        }
        if self.ovf.len() != 0 {
            self.base.reserve_exact(self.ovf.len());
        }
        for i in 0..self.ovf.len() {
            self.base.push(*self.ovf.at(i));
        }
        self.ovf.clear();
        self.split = SV_UNFROZEN;
        self.fast_len = 0;
    }

    pub(package) const fn retained(self: &Self) usize {
        return self.base.capacity() * sizeof(T) + self.ovf.retained();
    }

    pub(package) fn clear(self: &mut Self) {
        self.base.clear();
        self.ovf.clear();
        self.split = SV_UNFROZEN;
        self.fast_len = 0;
    }
}

extend<T: Copy + Default> SplitVec<T> {
    pub(package) fn resize_default(self: &mut Self, n: usize) {
        self.base.resize_default(n);
    }

    pub(package) fn reset_default(self: &mut Self, n: usize) {
        self.clear();
        self.base.resize_default(n);
    }
}

pub(package) const fn pub_map1(map: &Vector<TypeId>, t: TypeId) TypeId {
    if (t & TYPE_PROV) == 0 {
        return t;
    }
    return map[(t & TYPE_PROV_MASK) as usize];
}

pub(module) const fn pub_map_ob(map: &Vector<TypeId>, o: &mut ProjOb) {
    o.owner = pub_map1(map, o.owner);
    for k in 0..o.n {
        o.args[k] = pub_map1(map, o.args[k]);
    }
}

/// Bit 29 tag for provisional module-local `TypeId`s created while the package table is closed,
/// remapped to final package ids by `publish_remap`. Bit 29 keeps `infer::it_pub`'s 30-bit payload.
pub(package) const TYPE_PROV: TypeId = 0x20000000;
pub(package) const TYPE_PROV_MASK: TypeId = 0x1FFFFFFF;

pub(package) const fn ty_dense(t: TypeId) usize {
    return (t & TYPE_PROV_MASK) as usize << 1 | (t >> 29 & 1) as usize;
}

pub(package) const fn memo2_get(v: &Vector<u64>, i: usize) i32 {
    let w = i >> 5;
    if w >= v.len() {
        return -1;
    }
    return (v[w] >> (i & 31) as u64 * 2 & 3) as i32 - 1;
}

pub(package) fn memo2_set(v: &mut Vector<u64>, i: usize, r: bool) {
    let w = i >> 5;
    if v.len() <= w {
        v.resize_default(w + 1);
    }
    let sh = (i & 31) as u64 * 2;
    let val: u64 = pick(r, 2u64, 1u64);
    v[w] = v[w] & ~(3u64 << sh) | val << sh;
}
@always_inline
const fn ix_home<T: Hash>(v: &T, mask: usize) usize {
    if unsafe TS_COLLIDE {
        return 0;
    }
    return hash(v) as usize & mask;
}

pub(module) fn ix_ready<T: Copy + Hash>(ix: &mut Vector<u32>, used: &mut u32, pool: &ChunkPool<T>) bool {
    if ix.len() != 0 && ((*used) as usize + 1) * 4 < ix.len() * 3 {
        return false;
    }
    let mut cap: usize = 16;
    while cap * 3 <= (pool.len() + 1) * 4 {
        cap = cap * 2;
    }
    ix.clear();
    ix.reserve(cap);
    for _ in 0..cap {
        ix.push(0xFFFFFFFFu32);
    }
    *used = pool.len() as u32;
    let mask = cap - 1;
    for id in 0..pool.len() {
        let mut i = ix_home(pool.at(id), mask);
        while ix[i] != 0xFFFFFFFFu32 {
            i = i + 1 & mask;
        }
        ix.set(i, id as u32);
    }
    return true;
}

@always_inline
fn ix_slot<T: Copy + Hash + Eq>(ix: &Vector<u32>, pool: &ChunkPool<T>, v: &T, hit: &mut bool, stat: usize) usize {
    let ts = unsafe TS_ON;
    let mask = ix.len() - 1;
    let ixp = ix.as_slice();
    let pn = pool.len();
    let mut i = ix_home(v, mask);
    loop {
        let idx = ixp[i];
        if idx == 0xFFFFFFFFu32 {
            *hit = false;
            return i;
        }
        if idx as usize < pn && *pool.at(idx as usize) == *v {
            if ts {
                ts_add(stat, 1);
            }
            *hit = true;
            return i;
        }
        if ts {
            ts_add(stat + 1, 1);
        }
        i = i + 1 & mask;
    }
}

const fn ix_find<T: Copy + Hash + Eq>(ix: &Vector<u32>, pool: &ChunkPool<T>, v: &T) i64 {
    if ix.len() == 0 {
        return -1;
    }
    let mask = ix.len() - 1;
    let ixp = ix.as_slice();
    let pn = pool.len();
    let mut i = ix_home(v, mask);
    loop {
        let idx = ixp[i];
        if idx == 0xFFFFFFFFu32 {
            return -1;
        }
        if idx as usize < pn && *pool.at(idx as usize) == *v {
            return idx;
        }
        i = i + 1 & mask;
    }
}

pub(package) const TYPE_MAX: TypeId = 0x1FFFFFF0;

/// Insertion-order type, instance, and `ConstLin` interning pool with open-addressing indexes
/// (`0xFFFFFFFF` = empty). `open` permits serial direct appends into the package table (`Package.tt`).
pub(package) struct TypePool {
    pub(package) tys: ChunkPool<Ty>,
    pub(module) tix: Vector<u32>,
    pub(module) tix_used: u32,
    pub(package) insts: ChunkPool<TyInstance>,
    pub(module) iix: Vector<u32>,
    pub(module) iix_used: u32,
    pub(package) clins: Vector<ConstLin>,
    pub(package) open: bool,
    pub(package) simd: DefId,
    pub(package) mask: DefId,
    pub(package) simd_op: DefId,
    pub(package) cpu_feature: DefId,
}

extend TypePool {
    pub(package) const fn new() TypePool {
        return TypePool { tys: ChunkPool::<Ty>::new(), insts: ChunkPool::<TyInstance>::new() };
    }

    pub(package) fn free(self: &mut Self) {
        self.tys.free();
        self.tix.free();
        self.insts.free();
        self.iix.free();
        self.clins.free();
    }

    pub(package) fn clear(self: &mut Self) {
        self.tys.clear();
        self.tix.clear();
        self.tix_used = 0;
        self.insts.clear();
        self.iix.clear();
        self.iix_used = 0;
        self.clins.clear();
    }

    pub(package) fn seed(self: &mut Self) {
        let _ = self.insert_ty(Ast::ty_canon(&Ty { kind: TypeKind::TYPE_ERROR, concrete: true }));
        for b in 0..BuiltinType::BT_COUNT as u8 {
            let _ = self.insert_ty(
                Ast::ty_canon(&Ty { kind: TYPE_BUILTIN, concrete: true, as_data: TyAs { builtin: b as BuiltinType } }),
            );
        }
        let e = self.insert_ty(Ast::ty_canon(&Ty { kind: TypeKind::TYPE_ERROR, qualifier: 1, concrete: true }));
        assert(e == TYPE_ERROR, "TYPE_ERROR follows the builtins");
    }

    pub(package) const fn len(self: &Self) usize {
        return self.tys.len();
    }

    pub(package) const fn at(self: &Self, i: usize) &Ty {
        return self.tys.at(i);
    }

    pub(package) const fn ninst(self: &Self) usize {
        return self.insts.len();
    }

    pub(package) const fn instance(self: &Self, i: usize) &TyInstance {
        return self.insts.at(i);
    }

    pub(package) const fn nclin(self: &Self) usize {
        return self.clins.len();
    }

    pub(package) const fn const_lin_at(self: &Self, i: usize) &ConstLin {
        return self.clins.at(i);
    }

    pub(package) const fn retained(self: &Self) usize {
        return self.tys.retained() + self.tix.capacity() * 4 + self.insts.retained() + self.iix.capacity() * 4 + self.clins.capacity() * sizeof(ConstLin);
    }

    fn tix_ready(self: &mut Self) {
        if ix_ready(&mut self.tix, &mut self.tix_used, &self.tys) && unsafe TS_ON {
            ts_add(TS_INTERN_REBUILD, 1);
            ts_add(TS_REBUILD_N, self.tys.len() as u64);
        }
    }

    pub(package) const fn vec_of(self: &Self, module: ModuleId, decl: NodeId, args: []TypeId) Ty {
        if decl == NODE_NONE {
            return Ty { kind: TypeKind::TYPE_ERROR };
        }
        if decl == self.simd.node && module == self.simd.module && args.len() >= 2 {
            return array_ty(TypeKind::TYPE_SIMD, args[0], args[1], self.at(0));
        }
        if decl == self.mask.node && module == self.mask.module && args.len() >= 1 {
            return array_ty(TypeKind::TYPE_MASK, Ast::builtin(BuiltinType::BT_BOOL), args[0], self.at(0));
        }
        return Ty { kind: TypeKind::TYPE_ERROR };
    }

    pub(package) const fn find_ty(self: &Self, nt: &Ty) i64 {
        return ix_find(&self.tix, &self.tys, nt);
    }

    pub(package) fn insert_ty(self: &mut Self, nt: Ty) TypeId {
        self.tix_ready();
        let mut hit = false;
        let i = ix_slot(&self.tix, &self.tys, &nt, &mut hit, TS_INTERN_HIT);
        if hit {
            return self.tix[i];
        }
        let id = self.tys.len() as TypeId;
        self.tys.push(nt);
        self.tix.set(i, id);
        self.tix_used = self.tix_used + 1;
        return id;
    }

    pub(package) const fn find_inst(self: &Self, it: &TyInstance) i64 {
        return ix_find(&self.iix, &self.insts, it);
    }

    pub(package) fn insert_inst(self: &mut Self, it: &TyInstance) u32 {
        let _ = ix_ready(&mut self.iix, &mut self.iix_used, &self.insts);
        let mut hit = false;
        let i = ix_slot(&self.iix, &self.insts, it, &mut hit, TS_INST_HIT);
        if hit {
            return self.iix[i];
        }
        let idx = self.insts.len() as u32;
        self.insts.push(*it);
        self.iix.set(i, idx);
        self.iix_used = self.iix_used + 1;
        return idx;
    }

    pub(package) const fn find_clin(self: &Self, l: &ConstLin) i64 {
        for i in 0..self.clins.len() {
            if const_lin_eq(self.clins.at(i), l) {
                return i as i64;
            }
        }
        return -1;
    }

    pub(package) fn insert_clin(self: &mut Self, l: &ConstLin) u32 {
        let hit = self.find_clin(l);
        if hit >= 0 {
            return hit as u32;
        }
        self.clins.push(*l);
        return self.clins.len() as u32 - 1;
    }

    const fn decide_g(self: &Self, ty: &Ty) bool {
        if ty.has_pat() && !self.at(ty.pat() as usize).concrete {
            return false;
        }
        return switch ty.kind {
            TYPE_GENERIC | TYPE_CONST_EXPR | TYPE_FIELD_PROJECTION | TYPE_ASSOC => false,
            TYPE_PATTERN => (ty.as_data.arr.elem == TYPE_NONE || self.at(ty.as_data.arr.elem as usize).concrete) && (ty.as_data.arr.len == TYPE_NONE || self.at(
                ty.as_data.arr.len as usize,
            ).concrete),
            TYPE_POINTER | TYPE_REFERENCE | TYPE_SLICE => self.at(ty.as_data.elem as usize).concrete,
            TYPE_ARRAY => !ty.arr_sym() && self.at(ty.as_data.arr.elem as usize).concrete,
            TYPE_SIMD | TYPE_MASK => self.at(ty.as_data.arr.elem as usize).concrete && self.at(
                ty.as_data.arr.len as usize,
            ).concrete,
            TYPE_INSTANCE | TYPE_FUNCTION | TYPE_DYN => {
                let r = ty.rec();
                let mut ok = true;
                if r != NO_REC {
                    let it = self.instance(r as usize);
                    for i in 0..it.n {
                        if !self.at(it.args[i as usize] as usize).concrete {
                            ok = false;
                        }
                    }
                }
                ok
            },
            _ => true,
        };
    }

    pub(package) fn intern_g(self: &mut Self, t: Ty) TypeId {
        let mut nt = Ast::ty_canon(&t);
        nt.concrete = self.decide_g(&t);
        return self.insert_ty(nt);
    }

    pub(package) fn intern_instance_g(self: &mut Self, module: ModuleId, decl: NodeId, args: []TypeId) TypeId {
        let mut m = args.len();
        if m > 8 {
            m = 8;
        }
        let mut it = TyInstance { module: module, decl: decl, n: m as u8 };
        for j in 0..m {
            it.args[j] = args[j];
        }
        let v = self.vec_of(module, decl, args);
        if v.kind != TypeKind::TYPE_ERROR {
            return self.intern_g(v);
        }
        let idx = self.insert_inst(&it);
        return self.intern_g(Ty { kind: TYPE_INSTANCE, module: module, as_data: TyAs { inst: idx } });
    }

    pub(package) fn intern_dyn_g(self: &mut Self, module: ModuleId, decl: NodeId, args: []TypeId, qual: u8) TypeId {
        if decl == NODE_NONE {
            let mut m = args.len();
            if m > 8 {
                m = 8;
            }
            let mut it = TyInstance { module: module, decl: decl, n: m as u8 };
            for j in 0..m {
                it.args[j] = args[j];
            }
            let di = self.insert_inst(&it);
            return self.intern_g(Ty { kind: TYPE_DYN, qualifier: qual, module: module, as_data: TyAs { inst: di } });
        }
        let ii = self.intern_instance_g(module, decl, args);
        let idx = self.at(ii as usize).as_data.inst;
        return self.intern_g(Ty { kind: TYPE_DYN, qualifier: qual, module: module, as_data: TyAs { inst: idx } });
    }

    pub(package) fn intern_assoc_g(self: &mut Self, module: ModuleId, decl: NodeId, args: []TypeId) TypeId {
        let mut m = args.len();
        if m > 8 {
            m = 8;
        }
        let mut it = TyInstance { module: module, decl: decl, n: m as u8 };
        for j in 0..m {
            it.args[j] = args[j];
        }
        let idx = self.insert_inst(&it);
        return self.intern_g(Ty { kind: TYPE_ASSOC, module: module, as_data: TyAs { inst: idx } });
    }

    pub(package) fn intern_closure_inst_g(
        self: &mut Self,
        module: ModuleId,
        decl: NodeId,
        owner: NodeId,
        args: []TypeId,
    ) TypeId {
        let mut m = args.len();
        if m > 8 {
            m = 8;
        }
        let mut it = TyInstance { module: module, decl: owner, n: m as u8 };
        for j in 0..m {
            it.args[j] = args[j];
        }
        let idx = self.insert_inst(&it);
        return self.intern_g(
            Ty {
                kind: TYPE_FUNCTION,
                qualifier: FN_INST,
                module: module,
                as_data: TyAs { fnp: TyFn { decl: decl, sig: idx } },
            },
        );
    }

    pub(package) fn intern_sig_g(self: &mut Self, it: &TyInstance, qual: u8) TypeId {
        let r0 = *self.at(it.args[0] as usize);
        if it.module == 1 && r0.kind == TypeKind::TYPE_BUILTIN && r0.builtin() == BuiltinType::BT_VOID {
            let mut ps = Vector::<TypeId>::with_capacity((rec_len(it) - 1) as usize);
            for i in 0..rec_len(it) - 1 {
                let mut c = *it;
                let mut k = i + 1;
                while k >= 7 && rec_len(&c) > 8 {
                    c = *self.instance(self.at(c.args[7] as usize).as_data.fnp.sig as usize);
                    k = k - 7;
                }
                ps.push(c.args[k as usize]);
            }
            return self.intern_sig_slots_g(&ps, 0, it.decl, qual, it.lts);
        }
        let idx = self.insert_inst(it);
        return self.intern_g(
            Ty { kind: TYPE_FUNCTION, qualifier: qual, as_data: TyAs { fnp: TyFn { decl: NODE_NONE, sig: idx } } },
        );
    }

    fn intern_sig_slots_g(self: &mut Self, slots: []TypeId, nret: u32, np: u32, q: u8, lts: u64) TypeId {
        let total = nret + np + lts_slots(lts);
        let mut it = TyInstance { module: nret as ModuleId, decl: np, n: 0, lts: lts };
        if total <= 8 {
            it.n = total as u8;
            for j in 0..total as usize {
                it.args[j] = slots[j];
            }
        } else {
            it.n = 8;
            for j in 0..7usize {
                it.args[j] = slots[j];
            }
            it.args[7] = self.intern_sig_slots_g(slots[7..slots.len()], 0, total - 7, FN_SIG, 0);
        }
        return self.intern_sig_g(&it, q);
    }

    pub(package) fn intern_array_g(self: &mut Self, k: TypeKind, elem: TypeId, lt: TypeId) TypeId {
        let ly = *self.at(lt as usize);
        return self.intern_g(array_ty(k, elem, lt, &ly));
    }

    pub(package) fn const_value_g(self: &mut Self, bits: i64, bt: BuiltinType) TypeId {
        return self.intern_g(Ty { kind: TYPE_CONST, qualifier: bt as u8, module: 0, as_data: TyAs { value: bits } });
    }

    pub(package) fn intern_clin_g(self: &mut Self, l: &ConstLin) TypeId {
        let ci = self.insert_clin(l);
        return self.intern_g(Ty { kind: TYPE_CONST_EXPR, module: 0, as_data: TyAs { inst: ci } });
    }
}
