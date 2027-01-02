// Microsoft x64 calling-convention classifier (mingw-w64 ABI) and cross-target C-ABI thunk
// generator. Maps LIR signatures into `CallLayout`, with Super-C internal extensions `sc` (1–16B
// aggregates in 1–2 GP regs) and `sc_wide` (17–32B aggregates in `rax/rdx/rcx/r8` or arg regs).
// `thunks` rewrites address-taken internal functions to local per-object C-ABI wrapper thunks.
import lir::ir as *;
import lir::rebuild as rb;
import codegen::abi as *;
import codegen::live as lv;
import codegen::place as pl;
import target::aapcs64 as a64;
import target::sysv as sv;
import target::wasmabi as wa;
import ast::ast as ast;

pub(package) const THUNK_WIN64: u8 = 0;
pub(package) const THUNK_SYSV: u8 = 1;
pub(package) const THUNK_AAPCS64: u8 = 2;
pub(package) const THUNK_APPLE_AAPCS64: u8 = 3;
pub(package) const THUNK_WASM: u8 = 4;

/// Return the x86-64 machine register number for Win64 GP argument slot `k` (`0..3`: rcx, rdx, r8, r9).
pub(package) const fn gp_arg(k: u32) u8 {
    return (0x09080201u32 >> 8 * k & 0xFF) as u8;
}

const fn gp_ret(k: u32) u8 {
    return (0x08010200u32 >> 8 * k & 0xFF) as u8;
}

const fn reg_size(n: u32) bool {
    return n == 1 || n == 2 || n == 4 || n == 8;
}

const fn pair_size(n: u32) bool {
    return n > 8 && n <= 16;
}

const fn sc_small_size(n: u32) bool {
    return n > 0 && n <= 16 && !reg_size(n);
}

// Classify each 8-byte chunk of aggregate `pt` (`<= 32` B) under Super-C's internal Win64 ABI:
// bit `e` is 1 when eightbyte `e` contains only aligned `f32`/`f64` leaves (and has size 4 or 8).
// Integer/pointer/vector/unaligned leaves dominate float within an eightbyte (matching SysV).
const fn agg_sse_mask(b: &Body, pt: u32, ptr: u32) u8 {
    if (pt & AGG) == 0 {
        return 0;
    }
    let l = (pt & ~AGG) as usize;
    let size = b.pool[l];
    if size == 0 || size > 32 {
        return 0;
    }
    let nl = b.pool[l + 2];
    let mut cls: [u8; 4] = [0; 4];
    for k in 0..nl {
        let off = b.pool[l + 3 + 2 * k as usize];
        let lt = b.pool[l + 4 + 2 * k as usize] as u8;
        if off % type_align(lt, ptr) != 0 {
            return 0;
        }
        let lb = type_bytes(lt, ptr);
        if is_float(lt) {
            let e = (off / 8) as usize;
            if e < 4 && cls[e] == 0 {
                cls[e] = 2;
            }
        } else {
            let n8 = (lb + 7) / 8;
            for j in 0..n8 {
                let e = ((off + 8 * j) / 8) as usize;
                if e < 4 {
                    cls[e] = 1;
                }
            }
        }
    }
    let nr = (size + 7) / 8;
    let mut mask: u8 = 0;
    for e in 0..nr {
        let s = if size - 8 * e < 8 {
            size - 8 * e
        } else {
            8
        };
        if cls[e as usize] == 2 && (s == 4 || s == 8) {
            mask |= 1u8 << e as u8;
        }
    }
    return mask;
}

/// Return true when `sig` passes or returns a non-power-of-two, 9–16 byte, or float aggregate that `sc` classifies differently from Microsoft x64 C ABI.
pub(package) const fn pairs_in(b: &Body, sig: u32) bool {
    if (b.pool[sig as usize + 1] & SIG_VARIADIC) != 0 {
        return false;
    }
    let np = b.pool[sig as usize];
    for k in 0..np + 1 {
        let pt = b.pool[(sig + 2 + k) as usize];
        if (pt & AGG) != 0 {
            let n = b.pool[(pt & ~AGG) as usize];
            if sc_small_size(n) || reg_size(n) && agg_sse_mask(b, pt, 8) != 0 {
                return true;
            }
        }
    }
    return false;
}

/// Return true when `sc_wide` returns `sig`'s 17–32 byte aggregate in registers instead of Win64 `rcx` sret.
pub(package) const fn wide_ret(b: &Body, sig: u32) bool {
    if (b.pool[sig as usize + 1] & SIG_VARIADIC) != 0 {
        return false;
    }
    let rt = b.pool[sig as usize + 2];
    if (rt & AGG) == 0 {
        return false;
    }
    let n = b.pool[(rt & ~AGG) as usize];
    return n > 16 && n <= 32;
}

/// Return true when `sc_wide` passes any 17–32 byte aggregate parameter of `sig` in GP registers instead of Win64 by-ref.
pub(package) const fn wide_arg(b: &Body, sig: u32) bool {
    if (b.pool[sig as usize + 1] & SIG_VARIADIC) != 0 {
        return false;
    }
    let mut at: u32 = 0;
    let rt = b.pool[sig as usize + 2];
    if rt != T_NONE as u32 {
        let n = size_align(b, rt, 8).0;
        let t = rt as u8;
        let reg_r = (rt & AGG) == 0 && is_float(t) || reg_size(n) || (rt & AGG) != 0 && n > 0 && n <= 32 || (rt & AGG) == 0 && t == T_I128 || (rt & AGG) != 0 && int128(
            b,
            (rt & ~AGG) as usize,
        );
        if !reg_r {
            at = 1;
        }
    }
    let np = b.pool[sig as usize];
    for k in 0..np {
        let pt = b.pool[(sig + 3 + k) as usize];
        let n = size_align(b, pt, 8).0;
        if (pt & AGG) != 0 && pair_size(n) && at + 1 < 4 {
            at += 2;
            continue;
        }
        if (pt & AGG) != 0 && n > 16 && n <= 32 {
            let nr = (n + 7) / 8;
            if at + nr <= 4 {
                return true;
            }
        }
        at += 1;
    }
    return false;
}

/// Classify `sig` of `b` into `out` under Microsoft x64 (or Super-C's `sc` / `sc_wide` extensions
/// on non-variadic calls). Reserves the 32-byte callee shadow space in `out.stack_bytes` and places
/// sret in RCX (slot 0) before shifting explicit parameters right.
pub(package) fn classify(b: &Body, sig: u32, ptr: u32, sc: bool, sc_wide: bool, out: &mut CallLayout) {
    out.locs.truncate(0);
    out.parts.truncate(0);
    let np = b.pool[sig as usize];
    out.unknown = false;
    let fixed = b.pool[sig as usize + 1];
    let nfixed = nfixed(fixed, np);
    let two = sc && (fixed & SIG_VARIADIC) == 0;
    let wide = sc_wide && (fixed & SIG_VARIADIC) == 0;
    let mut at: u32 = 0;
    // Return value: XMM0 for floats/`__int128`, RAX (plus RDX/R8/R9 under `sc`/`sc_wide`), or sret at slot 0.
    let rt = b.pool[sig as usize + 2];
    let mut r = none();
    if rt != T_NONE as u32 {
        let n = size_align(b, rt, ptr).0;
        let t = rt as u8;
        r.p0 = out.parts.len() as u32;
        if (rt & AGG) == 0 && is_float(t) {
            r.kind = L_REG;
            r.n = 1;
            out.parts.push(Part { reg: 0, v: true, size: n as u8, off: 0 });
        } else if (two && n > 0 && n <= 16 || wide && n > 16 && n <= 32) && (rt & AGG) != 0 {
            let nr = (n + 7) / 8;
            let raw_sm = agg_sse_mask(b, rt, ptr);
            let all_sse = (1u8 << nr as u8) - 1;
            let sm = if n <= 16 || raw_sm == all_sse {
                raw_sm
            } else {
                0u8
            };
            r.kind = L_REG;
            r.n = nr as u8;
            let mut rg: u32 = 0;
            let mut rv: u32 = 0;
            for k in 0..nr {
                let s = if n - 8 * k < 8 {
                    n - 8 * k
                } else {
                    8
                };
                if (sm >> k as u8 & 1) != 0 {
                    out.parts.push(Part { reg: rv as u8, v: true, size: s as u8, off: 8 * k });
                    rv += 1;
                } else {
                    out.parts.push(Part { reg: gp_ret(rg), v: false, size: s as u8, off: 8 * k });
                    rg += 1;
                }
            }
        } else if reg_size(n) {
            r.kind = L_REG;
            r.n = 1;
            out.parts.push(Part { reg: 0, v: false, size: n as u8, off: 0 });
        } else if (rt & AGG) == 0 && t == T_I128 || (rt & AGG) != 0 && int128(b, (rt & ~AGG) as usize) {
            // mingw-w64 returns `__int128` in `xmm0`.
            r.kind = L_REG;
            r.n = 1;
            out.parts.push(Part { reg: 0, v: true, size: 16, off: 0 });
        } else {
            r.kind = L_SRET;
            at = 1;
        }
    }
    // Parameters: slots 0..3 occupy RCX/RDX/R8/R9 or XMM0..3; oversized values pass by hidden pointer; slot >= 4 spills after the 32-byte shadow area.
    for k in 0..np {
        if k == nfixed {
            out.named_bytes = 8 * at;
        }
        let pt = b.pool[(sig + 3 + k) as usize];
        let t = pt as u8;
        let n = size_align(b, pt, ptr).0;
        let agg = (pt & AGG) != 0;
        let mut loc = none();
        loc.p0 = out.parts.len() as u32;
        let byref = if agg {
            !reg_size(n)
        } else {
            t == T_I128 || is_vec(t) && !reg_size(n)
        };
        let flt = !agg && is_float(t);
        if agg && (two && n > 0 && n <= 16 || wide && n > 16 && n <= 32) {
            let nr = (n + 7) / 8;
            if at + nr <= 4 {
                let raw_sm = agg_sse_mask(b, pt, ptr);
                let all_sse = (1u8 << nr as u8) - 1;
                let sm = if n <= 16 || raw_sm == all_sse {
                    raw_sm
                } else {
                    0u8
                };
                loc.kind = L_REG;
                loc.n = nr as u8;
                for j in 0..nr {
                    let s = if n - 8 * j < 8 {
                        n - 8 * j
                    } else {
                        8
                    };
                    if (sm >> j as u8 & 1) != 0 {
                        out.parts.push(Part { reg: (at + j) as u8, v: true, size: s as u8, off: 8 * j });
                    } else {
                        out.parts.push(Part { reg: gp_arg(at + j), v: false, size: s as u8, off: 8 * j });
                    }
                }
                at += nr;
                out.locs.push(loc);
                continue;
            }
        }
        if at < 4 {
            if byref {
                loc.kind = L_REF_REG;
                loc.n = 1;
                out.parts.push(Part { reg: gp_arg(at), v: false, size: 8, off: 0 });
            } else {
                loc.kind = L_REG;
                loc.n = 1;
                out.parts.push(
                    Part {
                        reg: if flt {
                            at as u8
                        } else {
                            gp_arg(at)
                        },
                        v: flt,
                        size: n as u8,
                        off: 0,
                    },
                );
                if flt && k >= nfixed {
                    // Win64 variadic floats travel in both their XMM slot and the matching GP register.
                    loc.n = 2;
                    out.parts.push(Part { reg: gp_arg(at), v: false, size: n as u8, off: 0 });
                }
                if !agg && !is_vec(t) && !flt && n < 4 {
                    loc.ext = ast::pick((pt & SIG_SEXT) != 0, 2, 1);
                }
            }
        } else {
            loc.kind = ast::pick(byref, L_REF_STACK, L_STACK);
            loc.off = 32 + 8 * (at - 4);
            loc.size = ast::pick(byref, 8, n);
        }
        at += 1;
        out.locs.push(loc);
    }
    if nfixed == np {
        out.named_bytes = 8 * at;
    }
    let stack = if at > 4 {
        32 + 8 * (at - 4)
    } else {
        32
    };
    out.stack_bytes = stack + 15 & ~15u32;
    out.ret = r;
}

fn copy_sig(src: &Body, sig: u32, dst: &mut Body) u32 {
    let np = src.pool[sig as usize];
    let mut ts = Vector::<u32>::with_capacity(np as usize + 1);
    let mut leaves = Vector::<(u32, u8)>::new();
    for k in 0..np + 1 {
        let pt = src.pool[(sig + 2 + k) as usize];
        if (pt & AGG) == 0 {
            ts.push(pt);
            continue;
        }
        let l = (pt & ~AGG) as usize;
        leaves.truncate(0);
        for q in 0..src.pool[l + 2] as usize {
            leaves.push((src.pool[l + 3 + 2 * q], src.pool[l + 4 + 2 * q] as u8));
        }
        ts.push(AGG | dst.layout(src.pool[l], src.pool[l + 1], leaves[0..leaves.len()]));
    }
    let fixed = src.pool[sig as usize + 1];
    return dst.signature(ts[1..ts.len()], fixed & ~SIG_FLAGS, (fixed & SIG_VARIADIC) != 0, ts[0]);
}

/// Return true when `p` takes the address of any internal-ABI function needing a C-ABI thunk under `kind` (`THUNK_*`).
pub(package) fn needs_thunks(p: &Package, kind: u8) bool {
    let nb = p.held_bodies();
    let nd = if p.held.data == NONE {
        p.data.len()
    } else {
        p.held.data as usize
    };
    for k in 0..nb {
        for i in 0..p.bodies[k].insts.len() {
            let t = p.bodies[k].insts[i];
            if t.op == O_SYMADDR && needs_thunk(p, p.bodies[k].syms[t.a as usize], kind) {
                return true;
            }
        }
    }
    for d in 0..nd {
        let dd = p.data[d];
        for q in dd.relocs..dd.relocs + dd.nrelocs {
            if needs_thunk(p, p.relocs[q as usize].sym, kind) {
                return true;
            }
        }
    }
    return false;
}

/// Generate local per-object C-ABI thunks for address-taken internal-ABI functions in `p` under `kind` (`THUNK_*`), rewriting `O_SYMADDR` and data relocs to them. Return false with `err` set if a required signature is missing or a thunk name collides.
pub(package) fn thunks(p: &mut Package, kind: u8, err: &mut String) bool {
    let nb = p.held_bodies();
    let nd = if p.held.data == NONE {
        p.data.len()
    } else {
        p.held.data as usize
    };
    let mut bpart = Vector::<u32>::with_capacity(p.bodies.len());
    for _ in 0..p.bodies.len() {
        bpart.push(NONE);
    }
    let mut dpart = Vector::<u32>::with_capacity(p.data.len());
    for _ in 0..p.data.len() {
        dpart.push(NONE);
    }
    for s in 0..p.syms.len() {
        let y = p.syms[s];
        if y.def == NONE || y.unit == NONE {
            continue;
        }
        // Object piece ID matches `driver::emit::native_plan`: `2 * unit` for own symbols, `+ 1` for non-own.
        let part = 2 * y.unit + (!y.own) as u32;
        if y.kind == SK_FUNC {
            bpart[y.def as usize] = part;
        } else {
            dpart[y.def as usize] = part;
        }
    }
    let mut made = Map::<u64, u32>::new();
    for k in 0..nb {
        for i in 0..p.bodies[k].insts.len() {
            let t = p.bodies[k].insts[i];
            if t.op != O_SYMADDR {
                continue;
            }
            let s = p.bodies[k].syms[t.a as usize];
            if !needs_thunk(p, s, kind) {
                continue;
            }
            let th = thunk(p, s, bpart[k], kind, &mut made, err);
            if th == NONE {
                return false;
            }
            let b = p.bodies.index_mut(k);
            let r = b.ref_sym(th);
            b.insts.index_mut(i).a = r;
        }
    }
    for d in 0..nd {
        let dd = p.data[d];
        for q in dd.relocs..dd.relocs + dd.nrelocs {
            let s = p.relocs[q as usize].sym;
            if !needs_thunk(p, s, kind) {
                continue;
            }
            let th = thunk(p, s, dpart[d], kind, &mut made, err);
            if th == NONE {
                return false;
            }
            p.relocs.index_mut(q as usize).sym = th;
        }
    }
    return true;
}

fn needs_thunk(p: &Package, s: u32, kind: u8) bool {
    if !pl::sc_conv(p, s) {
        return false;
    }
    let (k, sig) = sig_of(p, s);
    if k == NONE || sig == NONE {
        return false;
    }
    let b = body_at(p, k);
    if kind == THUNK_WASM {
        let y = p.syms[s as usize];
        if y.def != NONE && p.bodies[y.def as usize].naked {
            return false;
        }
        let mut sg = wa::WSig::new();
        wa::classify_mv(b, sig, p.vec_regs, true, &mut sg);
        return !sg.unknown && (sg.ret.kind == wa::P_MULTI || sg.has_mpar());
    }
    let wide = !pl::preserve_most(p, s, b.pool[sig as usize + 1]);
    if kind == THUNK_WIN64 {
        return pairs_in(b, sig) || wide && (wide_ret(b, sig) || wide_arg(b, sig));
    }
    if kind == THUNK_SYSV {
        return wide && sv::sc_differs(b, sig, p.ptr_bytes, p.vec_regs);
    }
    return wide && a64::sc_differs(b, sig, p.ptr_bytes, kind == THUNK_APPLE_AAPCS64, p.vec_regs);
}

const fn body_at<'a>(p: &'a Package, k: u32) &'a Body {
    if k >= p.bodies.len() as u32 {
        return &p.decls[(k - p.bodies.len() as u32) as usize];
    }
    return &p.bodies[k as usize];
}

const fn sig_of(p: &Package, s: u32) (u32, u32) {
    let y = p.syms[s as usize];
    if y.def != NONE {
        return (y.def, p.bodies[y.def as usize].sig);
    }
    if y.sig != NONE {
        return (p.bodies.len() as u32 + y.sig, p.decls[y.sig as usize].sig);
    }
    return (NONE, NONE);
}

fn thunk(p: &mut Package, s: u32, o: u32, kind: u8, made: &mut Map<u64, u32>, err: &mut String) u32 {
    let key = o as u64 << 32 | s as u64;
    if let Some(th) = made.get(&key) {
        return *th;
    }
    let (sb, sig) = sig_of(p, s);
    if sb == NONE {
        err.format_into("no signature of '{}' for its C ABI entry", p.spell(p.syms[s as usize].name));
        return NONE;
    }
    let mut b = Body::new();
    let ns = copy_sig(body_at(p, sb), sig, &mut b);
    let np = b.pool[ns as usize];
    let rt = b.pool[ns as usize + 2];
    let mut types = Vector::<u8>::new();
    for k in 0..np {
        let pt = b.pool[(ns + 3 + k) as usize];
        types.push(
            if (pt & AGG) != 0 {
                T_PTR
            } else {
                pt as u8
            },
        );
    }
    if (rt & AGG) != 0 {
        types.push(T_PTR);
    }
    let _ = b.add_block(types[0..types.len()]);
    b.begin(0);
    let mut args = Vector::<u32>::new();
    for k in 0..types.len() {
        args.push(VPARAM | k as u32);
    }
    let al = b.pool_list(args[0..args.len()]);
    let fs = b.ref_sym(s);
    let rty = if (rt & AGG) != 0 {
        T_NONE
    } else {
        rt as u8
    };
    let v = b.emit(Inst { op: O_CALL, ty: rty, aux: types.len() as u16, a: fs, b: ns, c: al }, 0);
    let _ = b.emit(Inst { op: O_RET, ty: T_NONE, aux: 0, a: ast::pick(rty == T_NONE, VNONE, v), b: VNONE, c: VNONE }, 0);
    b.sig = ns;
    let suf = ast::pick(kind == THUNK_WIN64, ".msabi", ".cabi");
    let mut name = format("{}{}", p.spell(p.syms[s as usize].name), suf);
    if o != NONE {
        name.format_into("{}", o);
    }
    let th = p.add_symbol(&name, SK_FUNC, SL_LOCAL);
    if th == NONE || !p.define(th, &b) {
        err.format_into("the symbol '{}' exists", name.as_str());
        return NONE;
    }
    let y = p.syms.index_mut(th as usize);
    if o != NONE {
        y.unit = o / 2;
        y.own = o % 2 == 0;
    }
    // Setting `used` forces the thunk itself to compile with C ABI (`place::sc_conv`).
    y.used = true;
    made.insert(key, th);
    return th;
}

const fn unwrap_ptradd0_w(b: &Body, mut v: Value) Value {
    for _ in 0..8 {
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
            break;
        }
        let t = b.insts[v as usize];
        if t.op == O_PTRADD && t.b == VNONE && t.c == 0 {
            v = t.a;
        } else {
            break;
        }
    }
    return v;
}

fn is_sret_tail_copy(
    b: &Body,
    ptr: u32,
    bk: Block,
    self_rt: u32,
    agg_sz: u32,
    sret_param: Value,
    uses: &mut Vector<Value>,
) (bool, u32, u32) {
    if bk.len < 3 {
        return (false, NONE, NONE);
    }
    let end = bk.start + bk.len - 1;
    let r = b.insts[end as usize];
    if r.op != O_RET || r.a != VNONE {
        return (false, NONE, NONE);
    }
    let mut ci = end;
    let mut found = false;
    let lo = if end > bk.start + 32 {
        end - 32
    } else {
        bk.start
    };
    while ci > lo {
        ci -= 1;
        let t = b.insts[ci as usize];
        if t.op == O_CALL || t.op == O_CALLIND {
            found = true;
            break;
        }
    }
    if !found {
        return (false, NONE, NONE);
    }
    let t = b.insts[ci as usize];
    if t.ty != T_NONE || t.b == NONE || b.pool[t.b as usize + 2] != self_rt {
        return (false, NONE, NONE);
    }
    let np = b.pool[t.b as usize];
    let v_dst = b.pool[(t.c + np) as usize];
    if v_dst == VNONE || (v_dst & (VPARAM | VFLAG)) != 0 || b.insts[v_dst as usize].op != O_SLOTADDR {
        return (false, NONE, NONE);
    }
    let s0 = b.insts[v_dst as usize].a;
    // Reject if `ci` passes `s0` as an explicit argument or indirect callee, or if `sret_param`
    // is passed/derived/escaped anywhere in the body (any use other than pure write-only sret copy).
    for q in 0..np {
        let av = b.pool[(t.c + q) as usize];
        if av != VNONE && (av & (VPARAM | VFLAG)) == 0 && b.insts[av as usize].op == O_SLOTADDR && b.insts[av as usize].a == s0 {
            return (false, NONE, NONE);
        }
        if av == sret_param {
            return (false, NONE, NONE);
        }
    }
    if t.op == O_CALLIND && t.a != VNONE && (t.a & (VPARAM | VFLAG)) == 0 && b.insts[t.a as usize].op == O_SLOTADDR && b.insts[t.a as usize].a == s0 {
        return (false, NONE, NONE);
    }
    for k in 0..b.insts.len() as u32 {
        if k > ci && k < end {
            continue;
        }
        let ik = b.insts[k as usize];
        lv::each_use(b, ik, uses);
        let mut uses_sret = false;
        for ui in 0..uses.len() {
            if uses[ui] == sret_param {
                uses_sret = true;
                break;
            }
        }
        if !uses_sret {
            continue;
        }
        if ik.op == O_STORE && ik.a == sret_param && ik.b != sret_param {
            continue;
        }
        if (ik.op == O_MEMCPY || ik.op == O_MEMSET) && ik.a == sret_param && ik.b != sret_param && ik.c != sret_param {
            continue;
        }
        if (ik.op == O_CALL || ik.op == O_CALLIND) && ik.ty == T_NONE && ik.b != NONE && (b.pool[ik.b as usize + 2] & AGG) != 0 {
            let unp = b.pool[ik.b as usize];
            let mut only_sret = b.pool[(ik.c + unp) as usize] == sret_param && (ik.op != O_CALLIND || ik.a != sret_param);
            for uq in 0..unp {
                if b.pool[(ik.c + uq) as usize] == sret_param {
                    only_sret = false;
                    break;
                }
            }
            if only_sret {
                continue;
            }
        }
        return (false, NONE, NONE);
    }
    // Check that `ci + 1 .. end` is exclusively a byte-for-byte copy from `v_dst` to `sret_param`.
    if end == ci + 2 {
        let u = b.insts[(ci + 1) as usize];
        let mut n: u64 = 0;
        if u.op == O_MEMCPY && (u.aux & MEM_VOLATILE) == 0 && u.a == sret_param && u.b == v_dst && lv::const_of(
            b,
            u.c,
            &mut n,
        ) && n == agg_sz as u64 {
            // Verify `s0` is not referenced anywhere outside `[ci .. end)`.
            for k in 0..b.insts.len() as u32 {
                if k == ci || k == ci + 1 {
                    continue;
                }
                let ik = b.insts[k as usize];
                if ik.op == O_SLOTADDR && ik.a == s0 {
                    continue;
                }
                lv::each_use(b, ik, uses);
                for ui in 0..uses.len() {
                    let uv = uses[ui];
                    if uv != VNONE && (uv & (VPARAM | VFLAG)) == 0 && b.insts[uv as usize].op == O_SLOTADDR && b.insts[uv as usize].a == s0 {
                        return (false, NONE, NONE);
                    }
                }
            }
            return (true, ci, s0);
        }
    }
    if agg_sz == 0 || agg_sz > 64 {
        return (false, NONE, NONE);
    }
    let want_mask: u64 = if agg_sz == 64 {
        ~0u64
    } else {
        (1u64 << agg_sz as u64) - 1
    };
    let mut cov: u64 = 0;
    let mut ld_used: u32 = 0;
    for j in ci + 1..end {
        let u = b.insts[j as usize];
        if u.op == O_LOAD && (u.aux & MEM_VOLATILE) == 0 && u.a == v_dst {
            let lsz = type_bytes(u.ty, ptr);
            if lsz == 0 || u.c + lsz > agg_sz {
                return (false, NONE, NONE);
            }
            continue;
        }
        if u.op == O_STORE && (u.aux & MEM_VOLATILE) == 0 && u.a == sret_param && u.b != VNONE && (u.b & (VPARAM | VFLAG)) == 0 && u.b > ci && u.b < j {
            let ld = b.insts[u.b as usize];
            if ld.op != O_LOAD || ld.a != v_dst || ld.c != u.c {
                return (false, NONE, NONE);
            }
            let lsz = type_bytes(ld.ty, ptr);
            let bmask: u64 = if lsz >= 64 {
                ~0u64
            } else {
                (1u64 << lsz as u64) - 1 << u.c as u64
            };
            if (cov & bmask) != 0 {
                return (false, NONE, NONE);
            }
            cov |= bmask;
            ld_used |= 1u32 << u.b - (ci + 1);
            continue;
        }
        return (false, NONE, NONE);
    }
    if cov != want_mask {
        return (false, NONE, NONE);
    }
    // Verify every load in `ci+1..end` is used only by its store and `s0` is unused outside `[ci..end)`.
    for k in 0..b.insts.len() as u32 {
        let ik = b.insts[k as usize];
        if k == ci || k > ci && k < end {
            continue;
        }
        if ik.op == O_SLOTADDR && ik.a == s0 {
            continue;
        }
        lv::each_use(b, ik, uses);
        for ui in 0..uses.len() {
            let uv = uses[ui];
            if uv != VNONE && (uv & (VPARAM | VFLAG)) == 0 {
                if uv > ci && uv < end {
                    return (false, NONE, NONE);
                }
                if b.insts[uv as usize].op == O_SLOTADDR && b.insts[uv as usize].a == s0 {
                    return (false, NONE, NONE);
                }
            }
        }
    }
    let _ = ld_used;
    return (true, ci, s0);
}

struct TailFoldRebuilder {
    ni: usize,
    vals: Vector<Value>,
    order: Vector<u32>,
    rpo: Vector<u32>,
    sc: rb::Scratch,
}

extend TailFoldRebuilder as rb::Rebuilder {
    fn is_split(self: &Self, _t: u8) bool {
        return false;
    }

    fn push_split_types(self: &Self, _t: u8, _types: &mut Vector<u8>) {}

    fn bind_param(self: &mut Self, x: usize, _t: u8, _split: bool, p: u32) u32 {
        self.vals[x] = VPARAM | p;
        return 1;
    }

    fn whole_val(self: &mut Self, _b: &Body, _out: &mut Body, _i: u32, v: Value) Value {
        if v == VNONE {
            return v;
        }
        let u = self.vals[rb::val_ix(self.ni, v)];
        return ast::pick((v & VPARAM) != 0, u, u | v & VFLAG);
    }

    fn push_edge_parts(self: &mut Self, _b: &Body, _out: &mut Body, _i: u32, _a: Value, _vs: &mut Vector<Value>) {}
}

fn body_fold_tail_sret(b: &Body, ptr: u32, uses: &mut Vector<Value>, out: &mut Body) bool {
    if b.naked || b.sig == NONE {
        return false;
    }
    let self_rt = b.pool[b.sig as usize + 2];
    if (self_rt & AGG) == 0 {
        return false;
    }
    let self_np = b.pool[b.sig as usize];
    let sret_param = VPARAM | b.blocks[0].param_start + self_np;
    let (agg_sz, _) = size_align(b, self_rt, ptr);
    let nb = b.blocks.len();
    let mut call_at = Vector::<u32>::new();
    let mut dead_slot = Vector::<bool>::new();
    fill(&mut call_at, nb, NONE);
    dead_slot.resize_default(b.slots.len());
    let mut any = false;
    for k in 0..nb {
        let (ok, ci, s0) = is_sret_tail_copy(b, ptr, b.blocks[k], self_rt, agg_sz, sret_param, uses);
        if ok {
            call_at[k] = ci;
            dead_slot[s0 as usize] = true;
            any = true;
        }
    }
    if !any {
        return false;
    }
    let mut r = TailFoldRebuilder {
        ni: b.insts.len(),
        vals: Vector::<Value>::new(),
        order: Vector::<u32>::new(),
        rpo: Vector::<u32>::new(),
        sc: rb::Scratch::new(),
    };
    fill(&mut r.vals, r.ni + b.params.len(), VNONE);
    fill(&mut r.rpo, nb, NONE);
    // Compute RPO order for `rb::init_blocks`.
    let mut vis = Vector::<bool>::new();
    vis.resize_default(nb);
    let mut st = Vector::<(u32, u32)>::with_capacity(nb);
    let mut post = Vector::<u32>::with_capacity(nb);
    let mut es = Vector::<u32>::new();
    if nb != 0 {
        vis[0] = true;
        st.push((0, 0));
    }
    while st.len() != 0 {
        let top = st.len() - 1;
        let (k, idx) = st[top];
        let bk = b.blocks[k as usize];
        es.truncate(0);
        if bk.len != 0 {
            b.succ_edges(b.insts[(bk.start + bk.len - 1) as usize], &mut es);
        }
        if idx as usize < es.len() {
            st[top] = (k, idx + 1);
            let tg = b.edge_target(es[idx as usize]);
            if !vis[tg as usize] {
                vis[tg as usize] = true;
                st.push((tg, 0));
            }
        } else {
            let _ = st.pop();
            post.push(k);
        }
    }
    let m = post.len();
    for q in 0..m {
        let k = post[m - 1 - q];
        r.rpo[k as usize] = q as u32;
        r.order.push(k);
    }
    let mut sc = replace(&mut r.sc, rb::Scratch::new());
    let rpo = replace(&mut r.rpo, Vector::<u32>::new());
    rb::init_blocks(&mut r, &mut sc, b, &rpo, out);
    r.rpo = rpo;
    let new_sret = r.vals[rb::val_ix(r.ni, sret_param)];
    for q in 0..r.order.len() {
        let k = r.order[q];
        let bk = b.blocks[k as usize];
        let ci = call_at[k as usize];
        let end = bk.start + bk.len - 1;
        out.begin(k);
        for i in bk.start..bk.start + bk.len {
            let t = b.insts[i as usize];
            if t.op == O_SLOTADDR && dead_slot[t.a as usize] {
                continue;
            }
            if ci != NONE && i > ci && i < end {
                continue;
            }
            if ci != NONE && i == ci {
                let np = b.pool[t.b as usize];
                let mut args = Vector::<Value>::with_capacity(np as usize + 1);
                for a_i in 0..np {
                    args.push(r.whole_val(b, out, i, b.pool[(t.c + a_i) as usize]));
                }
                args.push(new_sret);
                let nc = out.pool_list(args[0..args.len()]);
                let na = if t.op == O_CALLIND {
                    r.whole_val(b, out, i, t.a)
                } else {
                    t.a
                };
                let nt = Inst { op: t.op, ty: t.ty, aux: t.aux, a: na, b: t.b, c: nc };
                r.vals[i as usize] = rb::put(b, out, i, nt);
                continue;
            }
            r.vals[i as usize] = rb::rewrite_inst(&mut r, &mut sc, b, out, i, t);
        }
    }
    rb::remap_scopes(b, out, r.ni, &r.vals);
    return true;
}

fn ret_is_sret(p: &Package, s: u32, kind: u8) bool {
    let y = p.syms[s as usize];
    if y.kind != SK_FUNC || y.def == NONE {
        return false;
    }
    let b = &p.bodies[y.def as usize];
    if b.naked || b.sig == NONE || (b.pool[b.sig as usize + 2] & AGG) == 0 {
        return false;
    }
    let sc = pl::sc_conv(p, s);
    let wide = sc && !pl::preserve_most(p, s, b.pool[b.sig as usize + 1]);
    let mut lay = CallLayout::new();
    if kind == THUNK_WIN64 {
        classify(b, b.sig, p.ptr_bytes, sc, wide, &mut lay);
    } else if kind == THUNK_SYSV {
        sv::classify(b, b.sig, p.ptr_bytes, p.vec_regs, wide, &mut lay);
    } else if kind == THUNK_AAPCS64 || kind == THUNK_APPLE_AAPCS64 {
        a64::classify(b, b.sig, p.ptr_bytes, kind == THUNK_APPLE_AAPCS64, p.vec_regs, wide, &mut lay);
    } else {
        return false;
    }
    return lay.ret.kind == L_SRET;
}

const fn has_sc_caller(p: &Package, cs: u32) bool {
    for s in 0..p.syms.len() {
        if s as u32 == cs {
            continue;
        }
        let y = p.syms[s];
        if y.kind != SK_FUNC || y.def == NONE || !pl::sc_conv(p, s as u32) {
            continue;
        }
        let b = &p.bodies[y.def as usize];
        for i in 0..b.insts.len() {
            let t = b.insts[i];
            if t.op == O_CALL && b.syms[t.a as usize] == cs {
                return true;
            }
        }
    }
    return false;
}

/// Rewrite tail calls that copy an aggregate return from a private temp slot into `sret_param`
/// (`call @f(..., tmp); copy tmp -> sret_param; ret`) into direct `call @f(..., sret_param); ret`
/// for functions whose return layout under `kind` actually uses `L_SRET`.
pub(package) fn fold_tail_sret_copies(p: &mut Package, kind: u8) {
    let held = p.held_bodies();
    let mut uses = Vector::<Value>::new();
    for s in 0..p.syms.len() {
        let y = p.syms[s];
        if y.kind != SK_FUNC || y.def == NONE || y.def as usize >= held || !ret_is_sret(p, s as u32, kind) {
            continue;
        }
        let bi = y.def as usize;
        let mut o = Body::new();
        if body_fold_tail_sret(&p.bodies[bi], p.ptr_bytes, &mut uses, &mut o) {
            p.bodies.set(bi, o);
        }
    }
}

fn ret_abi_differs(p: &Package, s: u32, kind: u8) bool {
    if !pl::sc_conv(p, s) || kind == THUNK_WASM {
        return false;
    }
    let y = p.syms[s as usize];
    if y.kind != SK_FUNC || y.def == NONE {
        return false;
    }
    let b = &p.bodies[y.def as usize];
    if b.naked || b.sig == NONE || (b.pool[b.sig as usize + 2] & AGG) == 0 {
        return false;
    }
    let wide = !pl::preserve_most(p, s, b.pool[b.sig as usize + 1]);
    let mut c_lay = CallLayout::new();
    let mut sc_lay = CallLayout::new();
    if kind == THUNK_WIN64 {
        classify(b, b.sig, p.ptr_bytes, false, false, &mut c_lay);
        classify(b, b.sig, p.ptr_bytes, true, wide, &mut sc_lay);
    } else if kind == THUNK_SYSV {
        sv::classify(b, b.sig, p.ptr_bytes, p.vec_regs, false, &mut c_lay);
        sv::classify(b, b.sig, p.ptr_bytes, p.vec_regs, wide, &mut sc_lay);
    } else if kind == THUNK_AAPCS64 || kind == THUNK_APPLE_AAPCS64 {
        let apple = kind == THUNK_APPLE_AAPCS64;
        a64::classify(b, b.sig, p.ptr_bytes, apple, p.vec_regs, false, &mut c_lay);
        a64::classify(b, b.sig, p.ptr_bytes, apple, p.vec_regs, wide, &mut sc_lay);
    } else {
        return false;
    }
    if c_lay.ret.kind != sc_lay.ret.kind || c_lay.ret.n != sc_lay.ret.n {
        return true;
    }
    for i in 0..c_lay.ret.n as u32 {
        let a = c_lay.parts[(c_lay.ret.p0 + i) as usize];
        let c = sc_lay.parts[(sc_lay.ret.p0 + i) as usize];
        if a.reg != c.reg || a.v != c.v || a.size != c.size || a.off != c.off {
            return true;
        }
    }
    return false;
}

/// Propagate C-ABI (`used = true, no_retain = true`) transitively from C-ABI callers to
/// module-private (`SL_LOCAL`) callees invoked in tail position when their aggregate return ABI
/// differs from C-ABI under `kind` (`THUNK_*`) and no other `sc_conv` function calls them.
pub(package) fn align_cabi_tail_callees(p: &mut Package, kind: u8) {
    if kind == THUNK_WASM {
        return;
    }
    let held = p.held_bodies();
    let ns = p.syms.len();
    // Precompute `sc_conv` non-self call counts across all bodies (including `held`) in O(insts).
    let mut sc_calls = Vector::<u32>::new();
    sc_calls.resize_default(ns);
    for s in 0..ns {
        let y = p.syms[s];
        if y.kind != SK_FUNC || y.def == NONE || !pl::sc_conv(p, s as u32) {
            continue;
        }
        let b = &p.bodies[y.def as usize];
        for i in 0..b.insts.len() {
            let t = b.insts[i];
            if t.op == O_CALL {
                let cs = b.syms[t.a as usize];
                if cs != s as u32 {
                    sc_calls[cs as usize] += 1;
                }
            }
        }
    }
    let mut work = Vector::<u32>::new();
    for s in 0..ns {
        let y = p.syms[s];
        if y.kind == SK_FUNC && y.def != NONE && y.def as usize < held && !pl::sc_conv(p, s as u32) {
            work.push(s as u32);
        }
    }
    let mut wi: usize = 0;
    while wi < work.len() {
        let s = work[wi] as usize;
        wi += 1;
        let bi = p.syms[s].def as usize;
        if p.bodies[bi].naked || p.bodies[bi].sig == NONE {
            continue;
        }
        let self_rt = p.bodies[bi].pool[p.bodies[bi].sig as usize + 2];
        if (self_rt & AGG) == 0 {
            continue;
        }
        let self_np = p.bodies[bi].pool[p.bodies[bi].sig as usize];
        let sret_param = VPARAM | p.bodies[bi].blocks[0].param_start + self_np;
        let nb = p.bodies[bi].blocks.len();
        for k in 0..nb {
            let bk = p.bodies[bi].blocks[k];
            if bk.len < 2 {
                continue;
            }
            let end = bk.start + bk.len - 1;
            let r = p.bodies[bi].insts[end as usize];
            let t = p.bodies[bi].insts[(end - 1) as usize];
            if r.op != O_RET || t.op != O_CALL || t.b == NONE {
                continue;
            }
            let rt = p.bodies[bi].pool[t.b as usize + 2];
            if ((rt ^ self_rt) & ~SIG_BOOL) != 0 {
                continue;
            }
            let np = p.bodies[bi].pool[t.b as usize];
            if r.a != VNONE || t.ty != T_NONE || unwrap_ptradd0_w(&p.bodies[bi], p.bodies[bi].pool[(t.c + np) as usize]) != sret_param {
                continue;
            }
            let cs = p.bodies[bi].syms[t.a as usize];
            let cy = p.syms[cs as usize];
            if cy.kind != SK_FUNC || cy.def == NONE || cy.def as usize >= held || cy.linkage != SL_LOCAL || !pl::sc_conv(
                p,
                cs,
            ) {
                continue;
            }
            if sc_calls[cs as usize] != 0 || !ret_abi_differs(p, cs, kind) {
                continue;
            }
            p.syms.index_mut(cs as usize).used = true;
            p.syms.index_mut(cs as usize).no_retain = true;
            // `cs` is no longer `sc_conv`; decrement `sc_calls` for its callees before scanning `cs`.
            let cbi = cy.def as usize;
            let cni = p.bodies[cbi].insts.len();
            for ci in 0..cni {
                let ct = p.bodies[cbi].insts[ci];
                if ct.op == O_CALL {
                    let cal = p.bodies[cbi].syms[ct.a as usize];
                    if cal != cs && sc_calls[cal as usize] != 0 {
                        sc_calls[cal as usize] -= 1;
                    }
                }
            }
            work.push(cs);
        }
    }
}

pub(package) fn needs_tail_prepare(p: &Package, kind: u8) bool {
    if kind == THUNK_WASM {
        return false;
    }
    let held = p.held_bodies();
    let mut uses = Vector::<Value>::new();
    for s in 0..p.syms.len() {
        let y = p.syms[s];
        if y.kind != SK_FUNC || y.def == NONE || y.def as usize >= held || !ret_is_sret(p, s as u32, kind) {
            continue;
        }
        let b = &p.bodies[y.def as usize];
        let self_rt = b.pool[b.sig as usize + 2];
        let self_np = b.pool[b.sig as usize];
        let sret_param = VPARAM | b.blocks[0].param_start + self_np;
        let (agg_sz, _) = size_align(b, self_rt, p.ptr_bytes);
        for k in 0..b.blocks.len() {
            let (ok, _, _) = is_sret_tail_copy(b, p.ptr_bytes, b.blocks[k], self_rt, agg_sz, sret_param, &mut uses);
            if ok {
                return true;
            }
        }
    }
    for s in 0..p.syms.len() {
        let y = p.syms[s];
        if y.kind != SK_FUNC || y.def == NONE || y.def as usize >= held || pl::sc_conv(p, s as u32) {
            continue;
        }
        let b = &p.bodies[y.def as usize];
        if b.naked || b.sig == NONE {
            continue;
        }
        let self_rt = b.pool[b.sig as usize + 2];
        if (self_rt & AGG) == 0 {
            continue;
        }
        let self_np = b.pool[b.sig as usize];
        let sret_param = VPARAM | b.blocks[0].param_start + self_np;
        for k in 0..b.blocks.len() {
            let bk = b.blocks[k];
            if bk.len < 2 {
                continue;
            }
            let end = bk.start + bk.len - 1;
            let r = b.insts[end as usize];
            let t = b.insts[(end - 1) as usize];
            if r.op != O_RET || t.op != O_CALL || t.b == NONE {
                continue;
            }
            let rt = b.pool[t.b as usize + 2];
            if ((rt ^ self_rt) & ~SIG_BOOL) != 0 {
                continue;
            }
            let np = b.pool[t.b as usize];
            if r.a != VNONE || t.ty != T_NONE || unwrap_ptradd0_w(b, b.pool[(t.c + np) as usize]) != sret_param {
                continue;
            }
            let cs = b.syms[t.a as usize];
            let cy = p.syms[cs as usize];
            if cy.kind == SK_FUNC && cy.def != NONE && cy.def as usize < held && cy.linkage == SL_LOCAL && pl::sc_conv(
                p,
                cs,
            ) && ret_abi_differs(p, cs, kind) && !has_sc_caller(p, cs) {
                return true;
            }
        }
    }
    return false;
}
