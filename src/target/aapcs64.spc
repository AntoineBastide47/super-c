// AAPCS64 calling-convention classifier over LIR signatures, with Apple Darwin (`apple`) and
// Super-C wide-aggregate (`sc_ret`) variants. Writes register parts, stack slots, or by-ref
// locations into `CallLayout`; code generators perform the byte moves. Under `apple`, variadic
// arguments pass on the stack in 8-byte slots, scalars pack at natural alignment, and 16-byte
// aligned aggregates may start at an odd `x` register.
import lir::ir as *;
import codegen::abi as *;
import ast::ast as ast;

/// Classify `sig` of `b` into `out`; `vregs` is `Package.vec_regs`. When `sc_ret` is true on non-variadic calls, 17–32 byte non-HFA aggregates pass in `x0..x7` and return in `x0..x3`.
pub(package) fn classify(b: &Body, sig: u32, ptr: u32, apple: bool, vregs: u32, sc_ret: bool, out: &mut CallLayout) {
    out.locs.truncate(0);
    out.parts.truncate(0);
    let np = b.pool[sig as usize];
    out.unknown = unknown_class(b, b.pool[sig as usize + 2]);
    for k in 0..np {
        out.unknown = out.unknown || unknown_class(b, b.pool[(sig + 3 + k) as usize]);
    }
    let fixed = b.pool[sig as usize + 1];
    let nfixed = nfixed(fixed, np);
    let wide = sc_ret && (fixed & SIG_VARIADIC) == 0;
    let mut ngrn: u32 = 0;
    let mut nsrn: u32 = 0;
    let mut nsaa: u32 = 0;
    for k in 0..np {
        let pt = b.pool[(sig + 3 + k) as usize];
        let variadic = k >= nfixed;
        if variadic && k == nfixed {
            out.named_bytes = nsaa;
            out.named_gp = ngrn as u8;
            out.named_vr = nsrn as u8;
        }
        let mut loc = none();
        loc.p0 = out.parts.len() as u32;
        if variadic && apple {
            // Apple AAPCS64 places every variadic arg on the stack in 8-byte slots; non-HFA/HVA values over 16 bytes pass by reference.
            let (size, al) = size_align(b, pt, ptr);
            let hom = if (pt & AGG) != 0 {
                homogeneous(b, pt & ~AGG, ptr)
            } else {
                T_NONE
            };
            if size > 16 && hom == T_NONE {
                nsaa = align_up(nsaa, 8);
                loc.kind = L_REF_STACK;
                loc.off = nsaa;
                nsaa += 8;
            } else {
                nsaa = align_up(nsaa, ast::pick(al > 8, al, 8));
                loc.kind = L_STACK;
                loc.off = nsaa;
                loc.size = size;
                nsaa += align_up(size, 8);
            }
            out.locs.push(loc);
            continue;
        }
        place(b, pt, ptr, apple, vregs, wide, &mut ngrn, &mut nsrn, &mut nsaa, &mut loc, &mut out.parts);
        out.locs.push(loc);
    }
    if nfixed == np {
        out.named_bytes = nsaa;
        out.named_gp = ngrn as u8;
        out.named_vr = nsrn as u8;
    }
    out.stack_bytes = align_up(nsaa, 16);
    let rt = b.pool[sig as usize + 2];
    let mut r = none();
    r.p0 = out.parts.len() as u32;
    if rt != T_NONE as u32 {
        let mut g: u32 = 0;
        let mut s: u32 = 0;
        let mut a: u32 = 0;
        place(b, rt, ptr, apple, vregs, wide, &mut g, &mut s, &mut a, &mut r, &mut out.parts);
        if r.kind != L_REG {
            // Caller passes indirect return address in `x8`.
            out.parts.truncate(r.p0 as usize);
            r = none();
            r.p0 = out.parts.len() as u32;
            r.kind = L_SRET;
        }
        r.ext = 0;
    }
    out.ret = r;
}

/// Return true when `sc_ret` returns `sig`'s aggregate in registers where standard AAPCS64 uses `x8` sret.
pub(package) const fn sc_ret_differs(b: &Body, sig: u32, ptr: u32) bool {
    if (b.pool[sig as usize + 1] & SIG_VARIADIC) != 0 {
        return false;
    }
    let rt = b.pool[sig as usize + 2];
    if (rt & AGG) == 0 {
        return false;
    }
    let size = size_align(b, rt, ptr).0;
    return size > 16 && size <= 32 && homogeneous(b, rt & ~AGG, ptr) == T_NONE;
}

/// Return the homogeneous float/vector element type for `pt`, or `T_NONE` if not an HFA/HVA.
pub(package) const fn hom_elem(b: &Body, pt: u32, ptr: u32, size: u32, lanes_c: bool) u8 {
    let t = pt as u8;
    if (pt & AGG) != 0 {
        return homogeneous(b, pt & ~AGG, ptr);
    }
    if lanes_c {
        return if is_float(lane_type(t)) && lanes(t) <= 4 {
            lane_type(t)
        } else {
            T_NONE
        };
    }
    return if is_float(t) || is_vec(t) && (size == 8 || size == 16) {
        t
    } else {
        T_NONE
    };
}

const fn sc_arg_differs(b: &Body, sig: u32, ptr: u32, apple: bool, vregs: u32) bool {
    if (b.pool[sig as usize + 1] & SIG_VARIADIC) != 0 {
        return false;
    }
    let np = b.pool[sig as usize];
    let mut ngrn: u32 = 0;
    for k in 0..np {
        let pt = b.pool[(sig + 3 + k) as usize];
        let (size, al) = size_align(b, pt, ptr);
        let t = pt as u8;
        let lanes_c = (pt & AGG) == 0 && is_vec(t) && vregs == 0;
        let hom = hom_elem(b, pt, ptr, size, lanes_c);
        if hom != T_NONE {
            continue;
        }
        if (pt & AGG) != 0 && size > 16 && size <= 32 {
            let n = (size + 7) / 8;
            let g0 = ngrn + (al == 16 && !apple && (ngrn & 1) != 0) as u32;
            if g0 + n <= 8 {
                return true;
            }
        }
        if size > 16 {
            if ngrn < 8 {
                ngrn += 1;
            }
            continue;
        }
        let n = (size + 7) / 8;
        if al == 16 && !apple && (ngrn & 1) != 0 {
            ngrn += 1;
        }
        if ngrn + n <= 8 {
            ngrn += n;
        } else {
            ngrn = 8;
        }
    }
    return false;
}

/// Return true when Super-C's wide-aggregate convention differs from standard AAPCS64 in any parameter or return of `sig`.
pub(package) const fn sc_differs(b: &Body, sig: u32, ptr: u32, apple: bool, vregs: u32) bool {
    return sc_ret_differs(b, sig, ptr) || sc_arg_differs(b, sig, ptr, apple, vregs);
}

/// Classify a standard-AAPCS64 variadic argument of type `t` into `(is_vec, nregs, elem_bytes, by_ref)`.
pub(package) fn va_place(b: &Body, t: u8, ptr: u32, vregs: u32) (bool, u32, u32, bool) {
    let mut g: u32 = 0;
    let mut s: u32 = 0;
    let mut a: u32 = 0;
    let mut loc = none();
    let mut parts = Vector::<Part>::new();
    place(b, t, ptr, false, vregs, false, &mut g, &mut s, &mut a, &mut loc, &mut parts);
    if loc.kind == L_REF_REG {
        return (false, 1, 8, true);
    }
    let p = parts[0];
    let es: u32 = ast::pick(p.v, p.size, 8);
    return (p.v, loc.n, es, false);
}

fn place(
    b: &Body,
    pt: u32,
    ptr: u32,
    apple: bool,
    vregs: u32,
    sc_wide: bool,
    ngrn: &mut u32,
    nsrn: &mut u32,
    nsaa: &mut u32,
    loc: &mut ALoc,
    parts: &mut Vector<Part>,
) {
    let (size, al) = size_align(b, pt, ptr);
    let t = pt as u8;
    let lanes_c = (pt & AGG) == 0 && is_vec(t) && vregs == 0;
    let agg = (pt & AGG) != 0 || lanes_c;
    let hom = hom_elem(b, pt, ptr, size, lanes_c);
    if hom != T_NONE {
        let es = type_bytes(hom, ptr);
        let n = size / es;
        if *nsrn + n <= 8 {
            loc.kind = L_REG;
            loc.n = n as u8;
            for k in 0..n {
                parts.push(Part { reg: (*nsrn + k) as u8, v: true, size: es as u8, off: k * es });
            }
            *nsrn += n;
            return;
        }
        *nsrn = 8;
        let a = if apple {
            type_align(hom, ptr)
        } else if al > 8 {
            al
        } else {
            8
        };
        *nsaa = align_up(*nsaa, a);
        loc.kind = L_STACK;
        loc.off = *nsaa;
        loc.size = size;
        *nsaa += if apple {
            size
        } else {
            align_up(size, 8)
        };
        return;
    }
    if sc_wide && (pt & AGG) != 0 && size > 16 && size <= 32 {
        let n = (size + 7) / 8;
        let g0 = *ngrn + (al == 16 && !apple && (*ngrn & 1) != 0) as u32;
        if g0 + n <= 8 {
            loc.kind = L_REG;
            loc.n = n as u8;
            for k in 0..n {
                let s = if size - 8 * k < 8 {
                    size - 8 * k
                } else {
                    8
                };
                parts.push(Part { reg: (g0 + k) as u8, v: false, size: s as u8, off: 8 * k });
            }
            *ngrn = g0 + n;
            return;
        }
    }
    if size > 16 {
        if *ngrn < 8 {
            loc.kind = L_REF_REG;
            loc.n = 1;
            parts.push(Part { reg: (*ngrn) as u8, v: false, size: 8, off: 0 });
            *ngrn += 1;
        } else {
            *nsaa = align_up(*nsaa, 8);
            loc.kind = L_REF_STACK;
            loc.off = *nsaa;
            *nsaa += 8;
        }
        return;
    }
    let n = (size + 7) / 8;
    if al == 16 && !apple && (*ngrn & 1) != 0 {
        *ngrn += 1;
    }
    if *ngrn + n <= 8 {
        loc.kind = L_REG;
        loc.n = n as u8;
        for k in 0..n {
            let s = if size - 8 * k < 8 {
                size - 8 * k
            } else {
                8
            };
            parts.push(Part { reg: (*ngrn + k) as u8, v: false, size: s as u8, off: 8 * k });
        }
        *ngrn += n;
        if !agg && !is_vec(t) && size < 4 {
            loc.ext = ast::pick((pt & SIG_SEXT) != 0, 2, 1);
        }
        return;
    }
    *ngrn = 8;
    let a = ast::pick((agg || !apple) && al < 8, 8, al);
    *nsaa = align_up(*nsaa, a);
    loc.kind = L_STACK;
    loc.off = *nsaa;
    loc.size = size;
    *nsaa += if agg || !apple {
        align_up(size, 8)
    } else {
        size
    };
}
