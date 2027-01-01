// Wasm32 Basic C ABI classifier over LIR signatures, plus optional multi-value return promotion.
// Maps each parameter and return into `Pass` kinds and encodes the resulting wasm function type.
// Single-scalar aggregates pass directly as their leaf; `i128` passes as two `i64`s and returns
// via prepended sret pointer unless `classify_mv` promotes it to `P_MULTI`.
import lir::ir as *;
import target::wasm as w;
import ast::ast as ast;
import codegen::obj as ob;

pub(package) const P_SKIP: u8 = 0; /// empty aggregate or void return
pub(package) const P_DIRECT: u8 = 1; /// single scalar wasm value of type `ty`
pub(package) const P_I128: u8 = 2; /// two `i64` values, low half first
pub(package) const P_REF: u8 = 3; /// pointer to caller copy (or prepended sret pointer)
pub(package) const P_V128: u8 = 4; /// single `v128` value
pub(package) const P_MULTI: u8 = 5; /// 1–4 wasm values returned directly via `mret_*`

/// Classified passing mode (`P_*`) and Wasm value type for a single parameter or return value.
pub(package) struct Pass {
    pub(package) kind: u8,
    pub(package) ty: u8,
    pub(package) leaf: bool, /// scalar extracted from a single-leaf aggregate
    pub(package) sext: bool, /// `i8`/`i16` sign-extended to `i32`
}

extend Pass as Copy {}

/// Full Wasm32 calling-convention layout for a LIR signature, including optional multi-value parameter and return slots.
pub(package) struct WSig {
    pub(package) params: Vector<Pass>,
    pub(package) mpar_at: Vector<u32>,
    pub(package) mpar_n: Vector<u8>,
    pub(package) mpar_ty: Vector<u8>,
    pub(package) mpar_off: Vector<u32>,
    pub(package) ret: Pass,
    pub(package) mret_n: u8,
    pub(package) mret_ty: [u8; 4],
    pub(package) mret_off: [u32; 4],
    pub(package) nfixed: u32,
    pub(package) variadic: bool,
    pub(package) unknown: bool, /// true if an aggregate lacks leaf layout metadata
}

extend WSig {
    pub(package) fn new() WSig {
        return WSig {
            params: Vector::<Pass>::new(),
            mpar_at: Vector::<u32>::new(),
            mpar_n: Vector::<u8>::new(),
            mpar_ty: Vector::<u8>::new(),
            mpar_off: Vector::<u32>::new(),
            ret: Pass { kind: P_SKIP, ty: T_NONE, leaf: false, sext: false },
            mret_n: 0,
            mret_ty: [0; 4],
            mret_off: [0; 4],
            nfixed: 0,
            variadic: false,
            unknown: false,
        };
    }

    /// Return true when the result travels through a prepended pointer parameter.
    pub(package) const fn sret(self: &Self) bool {
        return self.ret.kind == P_REF || self.ret.kind == P_I128;
    }

    /// Return true when at least one fixed parameter is flattened into multi-value pieces.
    pub(package) const fn has_mpar(self: &Self) bool {
        return self.mpar_ty.len() != 0;
    }

    /// Return true when `self` and `other` have identical `P_MULTI` parameter and return layouts.
    pub(package) const fn same_mv(self: &Self, other: &Self) bool {
        if self.unknown || other.unknown || self.nfixed != other.nfixed || self.variadic != other.variadic || self.params.len() != other.params.len() {
            return false;
        }
        if self.ret.kind != other.ret.kind || self.ret.ty != other.ret.ty || self.ret.leaf != other.ret.leaf || self.ret.sext != other.ret.sext || self.mret_n != other.mret_n {
            return false;
        }
        for k in 0..self.mret_n as usize {
            if self.mret_ty[k] != other.mret_ty[k] || self.mret_off[k] != other.mret_off[k] {
                return false;
            }
        }
        for k in 0..self.nfixed as usize {
            let p0 = self.params[k];
            let p1 = other.params[k];
            if p0.kind != p1.kind || p0.leaf != p1.leaf || p0.sext != p1.sext {
                return false;
            }
            if p0.kind == P_MULTI {
                let n = self.mpar_n[k];
                if n != other.mpar_n[k] {
                    return false;
                }
                let a0 = self.mpar_at[k] as usize;
                let a1 = other.mpar_at[k] as usize;
                for q in 0..n as usize {
                    if self.mpar_ty[a0 + q] != other.mpar_ty[a1 + q] || self.mpar_off[a0 + q] != other.mpar_off[a1 + q] {
                        return false;
                    }
                }
            } else if p0.ty != p1.ty {
                return false;
            }
        }
        return true;
    }
}

pub(package) const fn wtype(t: u8) u8 {
    if t == T_I64 {
        return w::I64;
    }
    if t == T_F32 {
        return w::F32;
    }
    return ast::pick(t == T_F64, w::F64, w::I32);
}

pub(package) fn classify(b: &Body, sig: u32, vregs: u32, out: &mut WSig) {
    classify_mv(b, sig, vregs, false, out);
}

/// Classify `sig` into `out`; when `mv` is true (non-variadic internal ABI), promote `i128` and 1–16 byte
/// aggregate returns and fixed 1–16 byte aggregate parameters to `P_MULTI` direct wasm values.
pub(package) fn classify_mv(b: &Body, sig: u32, vregs: u32, mv: bool, out: &mut WSig) {
    let np = b.pool[sig as usize];
    let nf = b.pool[sig as usize + 1];
    out.params.truncate(0);
    out.mpar_at.truncate(0);
    out.mpar_n.truncate(0);
    out.mpar_ty.truncate(0);
    out.mpar_off.truncate(0);
    out.mret_n = 0;
    out.unknown = false;
    out.variadic = (nf & SIG_VARIADIC) != 0;
    out.nfixed = nf & ~SIG_FLAGS;
    for k in 0..np {
        let pt = b.pool[(sig + 3 + k) as usize];
        out.params.push(pass(b, pt, vregs, &mut out.unknown));
        out.mpar_at.push(0);
        out.mpar_n.push(0);
    }
    let rt = b.pool[sig as usize + 2];
    out.ret = if rt == T_NONE as u32 {
        Pass { kind: P_SKIP, ty: T_NONE, leaf: false, sext: false }
    } else {
        pass(b, rt, vregs, &mut out.unknown)
    };
    if mv && !out.unknown && !out.variadic {
        if out.sret() {
            if (rt & AGG) == 0 && out.ret.kind == P_I128 {
                out.ret = Pass { kind: P_MULTI, ty: T_I128, leaf: false, sext: false };
                out.mret_n = 2;
                out.mret_ty[0] = T_I64;
                out.mret_ty[1] = T_I64;
                out.mret_off[0] = 0;
                out.mret_off[1] = 8;
            } else if (rt & AGG) != 0 {
                let l = (rt & ~AGG) as usize;
                let n = pack_pieces(b.pool[l], &mut out.mret_ty, &mut out.mret_off);
                if n > 0 {
                    out.ret = Pass { kind: P_MULTI, ty: T_NONE, leaf: true, sext: false };
                    out.mret_n = n;
                }
            }
        }
        let mut ptys: [u8; 4] = [0; 4];
        let mut poffs: [u32; 4] = [0; 4];
        for k in 0..out.nfixed as usize {
            if out.params[k].kind != P_REF {
                continue;
            }
            let pt = b.pool[(sig + 3 + k as u32) as usize];
            if (pt & AGG) == 0 {
                continue;
            }
            let n = agg_par_pieces(b, pt, &mut ptys, &mut poffs);
            if n > 0 {
                out.params[k] = Pass { kind: P_MULTI, ty: T_NONE, leaf: true, sext: false };
                out.mpar_at[k] = out.mpar_ty.len() as u32;
                out.mpar_n[k] = n;
                for q in 0..n as usize {
                    out.mpar_ty.push(ptys[q]);
                    out.mpar_off.push(poffs[q]);
                }
            }
        }
    }
}

const fn pack_pieces(size: u32, tys: &mut [u8; 4], offs: &mut [u32; 4]) u8 {
    if size == 0 || size > 16 {
        return 0;
    }
    let mut n: u8 = 0;
    let mut off: u32 = 0;
    let mut rem = size;
    while rem >= 8 && n < 4 {
        tys[n as usize] = T_I64;
        offs[n as usize] = off;
        n += 1;
        off += 8;
        rem -= 8;
    }
    while rem >= 4 && n < 4 {
        tys[n as usize] = T_I32;
        offs[n as usize] = off;
        n += 1;
        off += 4;
        rem -= 4;
    }
    while rem >= 2 && n < 4 {
        tys[n as usize] = T_I16;
        offs[n as usize] = off;
        n += 1;
        off += 2;
        rem -= 2;
    }
    while rem >= 1 && n < 4 {
        tys[n as usize] = T_I8;
        offs[n as usize] = off;
        n += 1;
        off += 1;
        rem -= 1;
    }
    return ast::pick(rem == 0, n, 0u8);
}

const fn agg_par_pieces(b: &Body, pt: u32, tys: &mut [u8; 4], offs: &mut [u32; 4]) u8 {
    let l = (pt & ~AGG) as usize;
    let size = b.pool[l];
    let nleaf = b.pool[l + 2];
    if size == 0 || size > 16 || nleaf == 0 {
        return 0;
    }
    if nleaf <= 4 {
        let mut end: u32 = 0;
        let mut ok = true;
        for q in 0..nleaf as usize {
            let off = b.pool[l + 3 + 2 * q];
            let t = b.pool[l + 4 + 2 * q] as u8;
            let sz = type_bytes(t, 4);
            if is_vec(t) || t == T_I128 || t == T_NONE || sz == 0 || off < end || off + sz > size {
                ok = false;
                break;
            }
            tys[q] = t;
            offs[q] = off;
            end = off + sz;
        }
        if ok {
            return nleaf as u8;
        }
    }
    return pack_pieces(size, tys, offs);
}

const fn pass(b: &Body, pt: u32, vregs: u32, unknown: &mut bool) Pass {
    if (pt & AGG) == 0 {
        let t = pt as u8;
        if t == T_I128 {
            return Pass { kind: P_I128, ty: t, leaf: false, sext: false };
        }
        if is_vec(t) {
            let n = type_bytes(t, 4);
            if vregs >= 16 && n == 16 {
                return Pass { kind: P_V128, ty: t, leaf: false, sext: false };
            }
            return Pass { kind: P_REF, ty: t, leaf: false, sext: false };
        }
        return Pass { kind: P_DIRECT, ty: t, leaf: false, sext: (pt & SIG_SEXT) != 0 };
    }
    let l = (pt & ~AGG) as usize;
    let size = b.pool[l];
    let al = b.pool[l + 1];
    let nleaf = b.pool[l + 2];
    if size == 0 {
        return Pass { kind: P_SKIP, ty: T_NONE, leaf: false, sext: false };
    }
    if nleaf == 0 && size <= 64 {
        *unknown = true;
        return Pass { kind: P_REF, ty: T_NONE, leaf: false, sext: false };
    }
    if nleaf == 1 {
        let off = b.pool[l + 3];
        let t = b.pool[l + 4] as u8;
        if off == 0 && !is_vec(t) && type_bytes(t, 4) == size && 1u32 << al <= type_align(t, 4) {
            let k = ast::pick(t == T_I128, P_I128, P_DIRECT);
            return Pass { kind: k, ty: t, leaf: true, sext: false };
        }
    }
    return Pass { kind: P_REF, ty: T_NONE, leaf: false, sext: false };
}

/// Encode `s` as a binary wasm function type (param count + types, result count + types) into `out`.
pub(package) fn encode(s: &WSig, out: &mut Vector<u8>) {
    out.truncate(0);
    let mut ps = Vector::<u8>::new();
    if s.sret() {
        ps.push(w::I32);
    }
    for k in 0..s.nfixed as usize {
        let p = s.params[k];
        if p.kind == P_DIRECT {
            ps.push(wtype(p.ty));
        } else if p.kind == P_I128 {
            ps.push(w::I64);
            ps.push(w::I64);
        } else if p.kind == P_REF {
            ps.push(w::I32);
        } else if p.kind == P_V128 {
            ps.push(w::V128);
        } else if p.kind == P_MULTI {
            let at = s.mpar_at[k] as usize;
            let n = s.mpar_n[k] as usize;
            for q in 0..n {
                ps.push(wtype(s.mpar_ty[at + q]));
            }
        }
    }
    if s.variadic {
        ps.push(w::I32);
    }
    ob::uleb(out, ps.len() as u64);
    out.extend_copy(&ps);
    if s.ret.kind == P_DIRECT {
        out.push(1);
        out.push(wtype(s.ret.ty));
    } else if s.ret.kind == P_V128 {
        out.push(1);
        out.push(w::V128);
    } else if s.ret.kind == P_MULTI {
        out.push(s.mret_n);
        for k in 0..s.mret_n as usize {
            out.push(wtype(s.mret_ty[k]));
        }
    } else {
        out.push(0);
    }
}

/// Return `(size, align)` for variadic argument `pt` in the caller's varargs buffer.
pub(package) const fn va_slot(b: &Body, pt: u32, vregs: u32) (u32, u32) {
    let mut unk = false;
    let p = pass(b, pt, vregs, &mut unk);
    if p.kind == P_DIRECT || p.kind == P_I128 {
        let n = type_bytes(p.ty, 4);
        let a = type_align(p.ty, 4);
        return (n.max(4), a.max(4));
    }
    if p.kind == P_V128 {
        return (16, 16);
    }
    return (4, 4);
}
