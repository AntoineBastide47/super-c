// Shared ABI call-layout model populated by target calling conventions (SysV, Win64, AAPCS64,
// Wasm) and intrinsic lowering. Describes where each parameter and the return value travel
// (registers, stack offsets, or caller-provided indirect memory) without performing code emission.
// Callers reuse `CallLayout` buffers across calls; `unknown` flags aggregates without leaf metadata.

import lir::ir as *;
import ast::ast as ast;
import std::spec::arith as arith;

/// Parameter and return location kinds (`L_REF_*` pass a pointer to a caller copy; `L_SRET` uses
/// caller-provided return memory in the target's indirect-result register or first argument).
pub(package) const L_NONE: u8 = 0;
pub(package) const L_REG: u8 = 1;
pub(package) const L_STACK: u8 = 2;
pub(package) const L_REF_REG: u8 = 3;
pub(package) const L_REF_STACK: u8 = 4;
pub(package) const L_SRET: u8 = 5;

/// One register piece of a value: argument register `reg` in the vector file (`v`) or integer
/// file (`!v`) holds `size` bytes starting at byte offset `off` within the value.
pub(package) struct Part {
    pub(package) reg: u8,
    pub(package) v: bool,
    pub(package) size: u8,
    pub(package) off: u32,
}

extend Part as Copy {}

/// ABI passing location for one parameter or return value (`kind` selects `L_*` storage).
/// When `kind == L_REG`, `parts[p0..p0 + n]` lists its register slices in value-offset order.
pub(package) struct ALoc {
    pub(package) kind: u8,
    pub(package) n: u8, /// register part count in `CallLayout.parts`
    pub(package) p0: u32, /// first part index in `CallLayout.parts`
    pub(package) off: u32, /// stack byte offset for `L_STACK` and `L_REF_STACK`
    pub(package) size: u32, /// value byte size (0 for void/ZST)
    pub(package) ext: u8, /// narrow integer extension: 1 zero-extends, 2 sign-extends, 0 none
}

extend ALoc as Copy {}

/// Reusable per-call ABI classification buffer populated by target calling conventions.
/// Argument `Part` entries precede return-value `Part` entries in `parts` (split at `nargs()`).
pub(package) struct CallLayout {
    pub(package) locs: Vector<ALoc>,
    pub(package) parts: Vector<Part>,
    pub(package) ret: ALoc,
    pub(package) stack_bytes: u32, /// 16-byte aligned total stack argument area
    pub(package) named_bytes: u32, /// stack bytes of fixed parameters (variadic args follow, 8-aligned)
    pub(package) named_gp: u8, /// fixed-parameter GP register count (SysV/AAPCS64 `va_start`)
    pub(package) named_vr: u8, /// fixed-parameter vector register count (SysV/AAPCS64 `va_start`)
    pub(package) vr_used: u8, /// total vector register count across all args (SysV variadic `al`)
    pub(package) unknown: bool, /// true if any parameter or return is an aggregate lacking leaf types
    pub(package) wide: u32, /// widest single-register vector width (16, or 32/64 for AVX2/AVX-512 intrinsics)
}

extend CallLayout {
    pub(package) fn copy_from(self: &mut Self, o: &CallLayout) {
        self.locs.truncate(0);
        self.locs.extend_copy(&o.locs);
        self.parts.truncate(0);
        self.parts.extend_copy(&o.parts);
        self.ret = o.ret;
        self.stack_bytes = o.stack_bytes;
        self.named_bytes = o.named_bytes;
        self.named_gp = o.named_gp;
        self.named_vr = o.named_vr;
        self.vr_used = o.vr_used;
        self.unknown = o.unknown;
        self.wide = o.wide;
    }

    /// Return true when `loc` passes a vector of type `t` (8B, 16B, or up to `self.wide`) in one vector register.
    pub(package) const fn whole_vreg(self: &Self, loc: ALoc, t: u8) bool {
        let n = type_bytes(t, 8);
        if loc.kind != L_REG || loc.n != 1 || !is_vec(t) || n != 8 && n != 16 && !(n > 16 && n <= self.wide) {
            return false;
        }
        let pa = self.parts[loc.p0 as usize];
        return pa.v && pa.size as u32 == type_bytes(t, 8);
    }

    /// Return the part count consumed by arguments; return-value parts follow immediately in `parts`.
    pub(package) const fn nargs(self: &Self) usize {
        return ast::pick(self.ret.kind == L_REG, self.ret.p0 as usize, self.parts.len());
    }

    /// Return true when an intrinsic integer register argument sits outside `clob`, meaning the
    /// intrinsic encodes it as an immediate rather than consuming a register operand.
    pub(package) const fn imm_arg(self: &Self, loc: ALoc, clob: u64) bool {
        return loc.kind == L_REG && loc.n == 1 && !self.parts[loc.p0 as usize].v && (clob >> self.parts[loc.p0 as usize].reg as u64 & 1) == 0;
    }

    pub(package) const fn new() CallLayout {
        return CallLayout { ret: none(), wide: 16 };
    }
}

/// Return true for a 1..=64 byte aggregate whose lowering omitted leaf-type metadata.
pub(package) const fn unknown_class(b: &Body, pt: u32) bool {
    if (pt & AGG) == 0 {
        return false;
    }
    let l = (pt & ~AGG) as usize;
    return b.pool[l] != 0 && b.pool[l] <= 64 && b.pool[l + 2] == 0;
}

pub(package) const fn none() ALoc {
    return ALoc { kind: L_NONE, n: 0, p0: 0, off: 0, size: 0, ext: 0 };
}

/// Populate `out` with the register-only ABI layout used by `target::intrin` rows regardless of
/// the platform ABI: vector/float leaves fill consecutive vector registers from 0, and integer
/// leaves fill 8-byte chunks of `gp` (arguments) and `ret_gp` (return).
pub(package) fn intrinsic_layout(b: &Body, sig: u32, ptr: u32, gp: []u8, ret_gp: []u8, out: &mut CallLayout) {
    out.locs.truncate(0);
    out.parts.truncate(0);
    out.unknown = false;
    out.stack_bytes = 0;
    out.wide = 16;
    let np = b.pool[sig as usize];
    let mut ng: u32 = 0;
    let mut nv: u32 = 0;
    for k in 0..np {
        let mut loc = none();
        intrinsic_place(b, b.pool[(sig + 3 + k) as usize], ptr, gp, &mut ng, &mut nv, &mut loc, out);
        out.locs.push(loc);
    }
    let rt = b.pool[sig as usize + 2];
    out.ret = none();
    if rt != T_NONE as u32 {
        let mut loc = none();
        let (mut rg, mut rv): (u32, u32) = (0, 0);
        intrinsic_place(b, rt, ptr, ret_gp, &mut rg, &mut rv, &mut loc, out);
        out.ret = loc;
    }
}

fn intrinsic_place(
    b: &Body,
    pt: u32,
    ptr: u32,
    gp: []u8,
    ng: &mut u32,
    nv: &mut u32,
    loc: &mut ALoc,
    out: &mut CallLayout,
) {
    loc.kind = L_REG;
    loc.p0 = out.parts.len() as u32;
    if (pt & AGG) != 0 {
        let l = (pt & ~AGG) as usize;
        let nl = b.pool[l + 2];
        for q in 0..nl {
            intrinsic_part(b.pool[l + 4 + 2 * q as usize] as u8, b.pool[l + 3 + 2 * q as usize], ptr, gp, ng, nv, out);
        }
        out.unknown = out.unknown || nl == 0;
    } else {
        intrinsic_part(pt as u8, 0, ptr, gp, ng, nv, out);
    }
    loc.n = (out.parts.len() as u32 - loc.p0) as u8;
}

fn intrinsic_part(t: u8, off: u32, ptr: u32, gp: []u8, ng: &mut u32, nv: &mut u32, out: &mut CallLayout) {
    let size = type_bytes(t, ptr);
    if is_vec(t) || is_float(t) {
        out.parts.push(Part { reg: (*nv) as u8, v: true, size: size as u8, off: off });
        *nv += 1;
        return;
    }
    let mut k: u32 = 0;
    while k < size {
        out.parts.push(Part { reg: gp[(*ng) as usize], v: false, size: (size - k).min(8) as u8, off: off + k });
        *ng += 1;
        k += 8;
    }
}

pub(package) const fn align_up(x: u32, a: u32) u32 {
    return x + a - 1 & ~(a - 1);
}

lemma align_up_holds(x: u32, k: u32)
    requires k < 32 && x <= 0xFFFFFFFF - (1u32 << k)
    ensures align_up(x, 1u32 << k) % (1u32 << k) == 0
    ensures x <= align_up(x, 1u32 << k) && align_up(x, 1u32 << k) < x + (1u32 << k)
{
    let a = 1u32 << k;
    let n = x + a - 1;
    let r = n & ~(a - 1);
    let lo = n & a - 1;
    assert r + lo == n && lo < a by {};
    assert r >> k << k == r by {};
    assert (r >> k) * a == r >> k << k by {};
    arith::mod_unique(r as int, (r >> k) as int, 0, a as int);
}

/// Return true when aggregate layout `l` represents a 16-byte single-leaf `i128`/`u128`, which C
/// ABIs promote to 16-byte alignment (`__int128`).
pub(package) const fn int128(b: &Body, l: usize) bool {
    return b.pool[l] == 16 && b.pool[l + 1] >= 3 && b.pool[l + 2] == 1 && b.pool[l + 3] == 0 && b.pool[l + 4] == T_I128 as u32;
}

/// Return ABI `(size, align)` for signature entry `pt`, promoting `int128` aggregates to 16-byte alignment.
pub(package) const fn size_align(b: &Body, pt: u32, ptr: u32) (u32, u32) {
    if (pt & AGG) != 0 {
        let l = (pt & ~AGG) as usize;
        return (b.pool[l], ast::pick(int128(b, l), 16u32, 1u32 << b.pool[l + 1]));
    }
    return (type_bytes(pt as u8, ptr), type_align(pt as u8, ptr));
}

pub(package) const fn nfixed(fixed: u32, np: u32) u32 {
    return if (fixed & SIG_VARIADIC) != 0 {
        fixed & ~SIG_FLAGS
    } else {
        np
    };
}

lemma align_up_idempotent(x: u32, k: u32)
    requires k < 32 && x <= 0xFFFFFFFF - (1u32 << k) && (x & (1u32 << k) - 1) == 0
    ensures align_up(x, 1u32 << k) == x
{}

lemma align_up_monotone(x1: u32, x2: u32, k: u32)
    requires k < 32 && x1 <= x2 && x2 <= 0xFFFFFFFF - (1u32 << k)
    ensures align_up(x1, 1u32 << k) <= align_up(x2, 1u32 << k)
{
    align_up_holds(x1, k);
    align_up_holds(x2, k);
    let a = 1u32 << k;
    let r1 = align_up(x1, a);
    let r2 = align_up(x2, a);
    if r1 > r2 {
        let q1 = r1 / a;
        let q2 = r2 / a;
        assert q1 as int * a as int == r1 as int && q2 as int * a as int == r2 as int by {};
        arith::mul_le(q2 as int + 1, q1 as int, a as int);
    }
}

lemma stack_slots_nonoverlap(off: u32, sz1: u32, k1: u32, sz2: u32, k2: u32)
    requires k1 <= 4 && k2 <= 4 && off < 0x10000000 && sz1 < 0x10000000 && sz2 < 0x10000000
    ensures off <= align_up(off, 1u32 << k1) && align_up(off, 1u32 << k1) % (1u32 << k1) == 0
    ensures align_up(off, 1u32 << k1) + sz1 <= align_up(align_up(off, 1u32 << k1) + sz1, 1u32 << k2)
    ensures align_up(align_up(off, 1u32 << k1) + sz1, 1u32 << k2) % (1u32 << k2) == 0
    ensures align_up(align_up(align_up(off, 1u32 << k1) + sz1, 1u32 << k2) + sz2, 16) >= align_up(
        align_up(off, 1u32 << k1) + sz1,
        1u32 << k2,
    ) + sz2
    ensures align_up(align_up(align_up(off, 1u32 << k1) + sz1, 1u32 << k2) + sz2, 16) % 16 == 0
{
    align_up_holds(off, k1);
    let end1 = align_up(off, 1u32 << k1) + sz1;
    align_up_holds(end1, k2);
    let end2 = align_up(end1, 1u32 << k2) + sz2;
    align_up_holds(end2, 4);
}

// `nfixed`: strips `SIG_FLAGS` for variadic signatures and returns `np` for non-variadic ones.
lemma nfixed_holds(fixed: u32, np: u32)
    ensures (fixed & SIG_VARIADIC) != 0 || nfixed(fixed, np) == np
    ensures (fixed & SIG_VARIADIC) == 0 || (nfixed(fixed, np) & SIG_FLAGS) == 0 && (nfixed(fixed, np) | SIG_VARIADIC) == (fixed & ~SIG_NOINLINE)
{}

lemma intrinsic_chunk_holds(size: u32, k: u32)
    requires k < size
    ensures (size - k).min(8) >= 1 && (size - k).min(8) <= 8
    ensures k + (size - k).min(8) <= size
    ensures k + (size - k).min(8) == size || k + 8 <= size
{}

@prove_exhaustive
lemma scalar_align_pow2(t: u8, p64: bool)
    requires t >= T_I8 && t <= T_PTR
    ensures type_bytes(
        t,
        if p64 {
            8
        } else {
            4
        },
    ) >= 1
    ensures (type_align(
        t,
        if p64 {
            8
        } else {
            4
        },
    ) & type_align(
        t,
        if p64 {
            8
        } else {
            4
        },
    ) - 1) == 0
    ensures type_align(
        t,
        if p64 {
            8
        } else {
            4
        },
    ) >= 1 && type_align(
        t,
        if p64 {
            8
        } else {
            4
        },
    ) <= 16
    ensures type_bytes(
        t,
        if p64 {
            8
        } else {
            4
        },
    ) % type_align(
        t,
        if p64 {
            8
        } else {
            4
        },
    ) == 0
{}

lemma none_loc_holds()
    ensures none().kind == L_NONE && none().n == 0 && none().size == 0
{}
