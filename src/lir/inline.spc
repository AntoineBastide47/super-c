// The LIR inliner of an optimizing build: a direct call of a small function body becomes a copy of that
// body. The call's block ends with a jump to the copy's entry block, which takes the call's arguments as
// its parameters (an aggregate argument is a pointer to a copy the callee owns, an aggregate result a
// pointer the caller passes: both stay pointers), and each `ret` of the copy jumps to a new block that
// holds the rest of the caller's block, the result as its parameter. The optimizer then forwards the
// parameters of the blocks with one predecessor and merges the blocks a jump alone enters.
//
// `lir::run::optimize` inlines callees first: a body splices the bodies of its callees as they are after
// their own inlining and optimization.
import lir::ir as *;
import lir::eval as le;
import lir::verify as lv;
import lir::ocache as oc;
import ast::ast as ast;

/// A caller takes no more callees past CALLER_MAX instructions, but the ones no bigger than their call.
pub(package) const CALLER_MAX: u32 = 10000;
/// Bounded self-inlining (recursive peeling) limits: only tiny slot-free self-recursive bodies up to
/// `SELF_PEEL_INIT` instructions peel into their own warm self-calls, capped at `SELF_PEEL_CAP`.
pub(package) const SELF_PEEL_INIT: u32 = 48;
pub(package) const SELF_PEEL_CAP: u32 = 160;

/// The inline budgets: a callee inlines when it holds at most `warm` instructions outside rare blocks
/// (`BLOCK_RARE`) and `all` in all; a `@cold` one, within SHRINK; an `@always_inline` one (`Sym.always`)
/// whatever its size, up to CALLER_MAX. `optimize`'s levels: none, the callees
/// no bigger than their calls (`SHRINK`), and past them by optimization level (scaled as LLVM's and GCC's
/// thresholds: for size a fifth of the speed one, at the highest level half again).
pub(package) struct Budget {
    pub(package) warm: u32,
    pub(package) all: u32,
}

extend Budget as Copy {}

pub(package) const NONE_INLINES: Budget = Budget { warm: 0, all: 0 };
pub(package) const SHRINK: Budget = Budget { warm: 8, all: 24 };
pub(package) const SIZE: Budget = Budget { warm: 12, all: 48 };
pub(package) const X64_SPEED: Budget = Budget { warm: 40, all: 160 };
pub(package) const X64_FAST: Budget = Budget { warm: 60, all: 240 };
pub(package) const SPEED: Budget = Budget { warm: 40, all: 160 };
pub(package) const FAST: Budget = Budget { warm: 60, all: 240 };

pub(package) struct InlEvent {
    pub(package) loc: Loc,
    pub(package) callee: u32, // package symbol index
    pub(package) inlined: bool,
    pub(package) reason: str<'static>,
}

/// Whether `b`'s blocks appear contiguously in order in `b.insts` (as `Inliner::build` requires).
pub(package) const fn blocks_contiguous(b: &Body) bool {
    let mut at: u32 = 0;
    for k in 0..b.blocks.len() {
        if b.blocks[k].start != at {
            return false;
        }
        at += b.blocks[k].len;
    }
    return true;
}

/// Whether body `b` of function symbol `s` of `pk` may be copied into a caller: not `@noinline`, naked,
/// variadic or a routine whose calls must stay out of line (`le::keep_call`); no inline assembly,
/// variadic access, return address or call of itself. Block contiguity (`blocks_contiguous`) is checked
/// after optimization when publishing `IL_OK` so `.cp*` specialized bodies pass `shape_ok`.
pub(package) const fn shape_ok(pk: &Package, s: u32, b: &Body) bool {
    let sy = pk.syms[s as usize];
    if sy.noinline || b.naked || b.tail_call || b.sig == NONE || (b.pool[b.sig as usize + 1] & SIG_VARIADIC) != 0 || le::keep_call(
        pk.spell(sy.name),
    ) {
        return false;
    }
    for i in 0..b.insts.len() {
        let t = b.insts[i];
        if t.op == O_ASM || t.op == O_VASTART || t.op == O_RETADDR || t.op == O_CALL && b.syms[t.a as usize] == s {
            return false;
        }
    }
    return true;
}

// Machine-readable reason why a callee body `b` of symbol `s` did not pass `shape_ok` / `IL_OK`.
pub(package) const fn not_ok_reason(pk: &Package, s: u32, b: &Body) str<'static> {
    let sy = pk.syms[s as usize];
    if sy.noinline {
        return "noinline";
    }
    if b.naked {
        return "naked";
    }
    if b.tail_call {
        return "tail_call";
    }
    if b.sig == NONE || (b.pool[b.sig as usize + 1] & SIG_VARIADIC) != 0 {
        return "variadic";
    }
    if le::keep_call(pk.spell(sy.name)) {
        return "modeled_intrinsic";
    }
    for i in 0..b.insts.len() {
        let t = b.insts[i];
        if t.op == O_ASM {
            return "inline_asm";
        }
        if t.op == O_VASTART {
            return "variadic";
        }
        if t.op == O_RETADDR {
            return "retaddr";
        }
        if t.op == O_CALL && b.syms[t.a as usize] == s {
            return "recursive";
        }
    }
    return "callee_too_large";
}

/// Whether body `b` only forwards its parameters to one call: one block of loads of its parameters'
/// bytes, constants and the call, then `ret` or `unreachable` (`panic_parts`, which passes the parts of
/// two strings on). Inlined, its loads read what the caller stored, so it is no bigger than its call, on
/// a failure path too.
pub(package) const fn forwarder(b: &Body) bool {
    if b.blocks.len() != 1 {
        return false;
    }
    let n = b.insts.len();
    let mut calls: u32 = 0;
    for i in 0..n {
        let t = b.insts[i];
        let ok = t.op == O_LOAD && (t.a & VPARAM) != 0 && (t.aux & MEM_VOLATILE) == 0 || t.op == O_ICONST || (t.op == O_RET || t.op == O_UNREACHABLE) && i + 1 == n;
        calls += (t.op == O_CALL) as u32;
        if !ok && t.op != O_CALL {
            return false;
        }
    }
    return calls == 1;
}

/// Whether body `b` may fit budget `bu` at a call: at most `bu.all` instructions (`small`, or `folds_small`
/// for the call's constant arguments).
pub(package) const fn bounded(b: &Body, bu: Budget) bool {
    return b.insts.len() as u32 <= bu.all;
}

/// Whether body `b` may fit an expanded PGO hot-site budget (`2x`, capped at 384 instructions).
pub(package) const fn bounded_pgo(b: &Body, bu: Budget) bool {
    return bu.all >= X64_SPEED.all && b.insts.len() as u32 <= (bu.all * 2).min(384u32);
}

// Quick O(arity) check before `folds_small`: folding requires at least one integer constant or slot-derived
// address argument at call `t` of caller `c`.
const fn has_fold_arg(c: &Body, t: Inst) bool {
    let n = t.aux.min(64) as u32;
    for q in 0..n {
        let v = c.pool[(t.c + q) as usize];
        if v != VNONE && (v & (VPARAM | VFLAG)) == 0 {
            let op = c.insts[v as usize].op;
            if op == O_ICONST || op == O_SLOTADDR || op == O_PTRADD {
                return true;
            }
        }
    }
    return false;
}

/// Whether the blocks of body `e` that call `t` of `c` reaches fit budget `bu` (`small`): a branch or a
/// switch on an entry parameter whose argument is a constant, or on its comparison with a constant, takes
/// its one edge (`scale(x, 1)` reaches one arm of `switch mode`); a load or store through a parameter whose
/// argument is a slot's address (`slot_params`) counts for none, as the copy's promotion removes it.
/// `seen`, `work`, `der` and `us` are scratch.
fn folds_small(
    e: &Body,
    c: &Body,
    t: Inst,
    bu: Budget,
    seen: &mut Vector<bool>,
    work: &mut Vector<u32>,
    es: &mut Vector<u32>,
    der: &mut Vector<u32>,
    us: &mut Vector<Value>,
) bool {
    let free = slot_params(e, c, t, der, us);
    fill(seen, e.blocks.len(), false);
    work.truncate(0);
    work.push(0);
    seen[0] = true;
    let mut warm: u32 = 0;
    let mut all: u32 = 0;
    // Each block enters the walk once.
    while work.len() != 0 {
        let k = work.pop().unwrap();
        let bk = e.blocks[k as usize];
        let mut n = bk.len;
        if free != 0 {
            for i in bk.start..bk.start + bk.len {
                n -= slot_access(e, der, free, e.insts[i as usize], i) as u32;
            }
        }
        all += n;
        if (bk.flags & BLOCK_RARE) == 0 {
            warm += n;
        }
        let end = e.insts[(bk.start + bk.len - 1) as usize];
        e.succ_edges(end, es);
        let mut only = NONE;
        if end.op == O_BR && (end.a & (VPARAM | VFLAG)) == 0 && e.insts[end.a as usize].op == O_ICMP {
            let q = e.insts[end.a as usize];
            let x = known(e, c, t, q.a);
            let y = known(e, c, t, q.b);
            if x.is_some() && y.is_some() {
                only = ast::pick(le::icmp(q.aux, e.type_of(q.a), 8, x.unwrap(), y.unwrap()), end.b, end.c);
            }
        } else if end.op == O_SWITCH {
            let x = known(e, c, t, end.a);
            if x.is_some() {
                let m = mask_of(type_bits(e.type_of(end.a), 8));
                only = e.switch_edge(end, end.aux);
                for q in 0..end.aux as u32 {
                    if (e.words[(end.b + q) as usize] & m) == (x.unwrap() & m) {
                        only = e.switch_edge(end, q);
                    }
                }
            }
        }
        for q in 0..es.len() {
            let s = e.edge_target(es[q]);
            if (only == NONE || es[q] == only) && !seen[s as usize] {
                seen[s as usize] = true;
                work.push(s);
            }
        }
    }
    return warm <= bu.warm && all <= bu.all;
}

// The entry parameters of callee `e` (a bit each, the first 64) whose argument at call `t` of `c` is the
// address of a slot of `c` and whose every use in `e` is an access's address, a copy's or a fill's, or a
// constant offset from it with such uses (LLVM's SROA arguments, `InlineCost.cpp`): once inlined, those
// accesses address the caller's slot at constant offsets. Into `der`, per instruction of `e`, the
// parameter its value is a constant offset from (NONE: none).
fn slot_params(e: &Body, c: &Body, t: Inst, der: &mut Vector<u32>, us: &mut Vector<Value>) u64 {
    let np = (e.blocks[0].param_len as u32).min(t.aux).min(64);
    let mut m: u64 = 0;
    for q in 0..np {
        if slot_of(c, c.pool[(t.c + q) as usize]) != NONE {
            m |= 1u64 << q as u64;
        }
    }
    if m == 0 {
        return 0;
    }
    let ni = e.insts.len();
    fill(der, ni, NONE);
    // Each pass takes at least one more offset or ends: at most `ni + 1`.
    for _ in 0..ni + 1 {
        let mut changed = false;
        for i in 0..ni {
            let x = e.insts[i];
            if x.op == O_PTRADD && x.b == VNONE && der[i] == NONE {
                let q = param_from(e, der, x.a);
                if q != NONE {
                    der[i] = q;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    for i in 0..ni {
        let x = e.insts[i];
        lv::uses_edges(e, x, us);
        for u in 0..us.len() {
            let v = us[u];
            let q = param_from(e, der, v);
            if q == NONE {
                continue;
            }
            let simple = x.op == O_LOAD && x.a == v && u == 0 || x.op == O_STORE && x.a == v && x.b != v || x.op == O_MEMCPY && (x.a == v || x.b == v) && x.c != v || x.op == O_MEMSET && x.a == v && x.b != v && x.c != v || x.op == O_PTRADD && x.a == v && x.b == VNONE;
            if !simple || is_terminator(x.op) {
                m &= ~(1u64 << q as u64);
            }
        }
    }
    return m;
}

// The entry parameter of `e` value `v` is, or is a constant offset from (`der`), NONE for any other.
const fn param_from(e: &Body, der: &Vector<u32>, v: Value) u32 {
    if (v & VFLAG) != 0 || v == VNONE {
        return NONE;
    }
    if (v & VPARAM) != 0 {
        let k = (v & ~VPARAM) - e.blocks[0].param_start;
        return ast::pick(k < e.blocks[0].param_len as u32, k, NONE);
    }
    return der[v as usize];
}

// Whether instruction `x` (`i`) of `e` is a load, a store or an offset through a parameter of `free`
// (`slot_params`): a copy or a fill of the caller's slot stays one.
const fn slot_access(e: &Body, der: &Vector<u32>, free: u64, x: Inst, i: u32) bool {
    return if x.op == O_PTRADD {
        in_mask(free, der[i as usize])
    } else if x.op == O_LOAD || x.op == O_STORE {
        in_mask(free, param_from(e, der, x.a))
    } else {
        false
    };
}

// Whether parameter `q` (NONE: none) is one of `m`'s bits.
const fn in_mask(m: u64, q: u32) bool {
    return q < 64 && (m >> q as u64 & 1) != 0;
}

// The constant value `v` of callee `e` has at call `t` of `c`: an integer constant, or an entry parameter
// whose argument is one.
const fn known(e: &Body, c: &Body, t: Inst, v: Value) Option<u64> {
    let w = if (v & VPARAM) != 0 && (v & ~VPARAM) < e.blocks[0].param_len as u32 {
        c.pool[(t.c + (v & ~VPARAM)) as usize]
    } else if (v & (VPARAM | VFLAG)) == 0 {
        v
    } else {
        return None;
    };
    let b = ast::pick(w == v, e, c);
    if w == VNONE || (w & (VPARAM | VFLAG)) != 0 || b.insts[w as usize].op != O_ICONST || b.insts[w as usize].ty == T_I128 {
        return None;
    }
    let k = b.insts[w as usize];
    return Some(k.b as u64 << 32 | k.a as u64);
}

/// The facts of an inlinable body that each call of it reads (`Run.ok`, set once the body is final):
/// callers may inline it, it is `small` within SHRINK, `small` within the run's budget, a `forwarder`, it
/// computes with floats (`floats`), its warm path within SHRINK but for constants (`cheap`), its one call
/// is the package's only reference to it (`Run.sole`: any size).
pub(package) const IL_OK: u8 = 1;
pub(package) const IL_SHRINK: u8 = 2;
pub(package) const IL_SMALL: u8 = 4;
pub(package) const IL_FWD: u8 = 8;
pub(package) const IL_FLOAT: u8 = 16;
pub(package) const IL_CHEAP: u8 = 32;
pub(package) const IL_SOLE: u8 = 64;

/// The `IL_*` facts of inlinable body `b` under budget `bu`.
pub(package) const fn facts(b: &Body, bu: Budget) u8 {
    return IL_OK | small(b, SHRINK) as u8 * IL_SHRINK | small(b, bu) as u8 * IL_SMALL | forwarder(b) as u8 * IL_FWD | floats(
        b,
    ) as u8 * IL_FLOAT | cheap(b) as u8 * IL_CHEAP;
}

/// Whether body `b` has an instruction a float rewrite (`Body.fmath`) may change: a float result, scalar or
/// in lanes, or a float comparison.
const fn floats(b: &Body) bool {
    for i in 0..b.insts.len() {
        let t = b.insts[i];
        let ty = if is_vec(t.ty) {
            lane_type(t.ty)
        } else {
            t.ty
        };
        if is_float(ty) || t.op == O_FCMP {
            return true;
        }
    }
    return false;
}

/// Whether body `b` fits budget `bu`.
pub(package) const fn small(b: &Body, bu: Budget) bool {
    let ni = b.insts.len() as u32;
    if ni > bu.all {
        return false;
    }
    if ni <= bu.warm {
        return true;
    }
    if ni <= bu.warm + bu.warm / 2 {
        return warm_count(b, bu.warm) <= bu.warm;
    }
    let mut warm: u32 = 0;
    for k in 0..b.blocks.len() {
        if (b.blocks[k].flags & BLOCK_RARE) == 0 {
            warm += b.blocks[k].len;
        }
    }
    return warm <= bu.warm;
}

// Warm non-constant, non-`ret` operation count of a compact leaf body `b`: constants (`O_ICONST`,
// `O_FCONST`, `O_SYMADDR`, `O_SLOTADDR`) fold into immediates or cold messages and `O_RET` becomes
// a branch to the continuation once inlined.
const fn warm_ops(b: &Body) u32 {
    let mut ops: u32 = 0;
    for k in 0..b.blocks.len() {
        let bk = b.blocks[k];
        if (bk.flags & BLOCK_RARE) != 0 {
            continue;
        }
        for i in bk.start..bk.start + bk.len {
            let op = b.insts[i as usize].op;
            ops += (op != O_ICONST && op != O_FCONST && op != O_SYMADDR && op != O_SLOTADDR && op != O_RET) as u32;
        }
    }
    return ops;
}

// Whether `b` contains any backward CFG edge (a loop in RPO/body block order).
const fn has_backedge(b: &Body) bool {
    for k in 0..b.blocks.len() {
        let bk = b.blocks[k];
        if bk.len == 0 {
            continue;
        }
        let t = b.insts[(bk.start + bk.len - 1) as usize];
        if t.op == O_JMP {
            if b.edge_target(t.a) <= k as u32 {
                return true;
            }
        } else if t.op == O_BR {
            if b.edge_target(t.b) <= k as u32 || b.edge_target(t.c) <= k as u32 {
                return true;
            }
        } else if t.op == O_SWITCH {
            for j in 0..=t.aux as u32 {
                if b.edge_target(b.switch_edge(t, j)) <= k as u32 {
                    return true;
                }
            }
        }
    }
    return false;
}

// Whether `b` makes no non-trap call (`O_CALL`, `O_CALLIND`) in any non-`BLOCK_RARE` block:
// inlining a warm-leaf callee into a loop removes a call boundary and its caller-saved register
// clobbers. Trap/bounds-check hooks (`le::is_trap`) never return and are ignored even if their
// block has not been marked `BLOCK_RARE` yet.
const fn warm_leaf(pk: &Package, b: &Body) bool {
    let nb = b.blocks.len();
    if nb == 0 || (b.blocks[0].flags & BLOCK_RARE) != 0 {
        return false;
    }
    for k in 0..nb {
        let bk = b.blocks[k];
        if (bk.flags & BLOCK_RARE) != 0 {
            continue;
        }
        for i in bk.start..bk.start + bk.len {
            let t = b.insts[i as usize];
            if t.op == O_CALLIND {
                return false;
            }
            if t.op == O_CALL && !le::is_trap(pk.spell(pk.syms[b.syms[t.a as usize] as usize].name)) {
                return false;
            }
        }
    }
    return true;
}

// Whether callee `e` calls a heap allocator (`le::is_alloc`) outside `BLOCK_COLD` blocks or calls
// a `@cold` symbol outside `BLOCK_RARE` blocks: a slow-path routine that must not be pulled into a
// small fast-path wrapper on a bypassable conditional branch.
const fn calls_alloc_or_cold(pk: &Package, e: &Body) bool {
    for k in 0..e.blocks.len() {
        let bk = e.blocks[k];
        if (bk.flags & BLOCK_COLD) != 0 {
            continue;
        }
        let rare = (bk.flags & BLOCK_RARE) != 0;
        for i in bk.start..bk.start + bk.len {
            let t = e.insts[i as usize];
            if t.op == O_CALL {
                let sy = pk.syms[e.syms[t.a as usize] as usize];
                if le::is_alloc(pk.spell(sy.name)) || !rare && sy.cold {
                    return true;
                }
            }
        }
    }
    return false;
}

// Whether block 0 of `c` can reach a returning block (`O_RET`) without visiting `target`: when
// true, `target` lies on a conditional path that the caller's fast path can bypass.
fn bypassable(c: &Body, target: u32, seen: &mut Vector<bool>, work: &mut Vector<u32>, es: &mut Vector<u32>) bool {
    let nb = c.blocks.len();
    if nb == 0 || target == 0 || target as usize >= nb {
        return false;
    }
    fill(seen, nb, false);
    work.truncate(0);
    seen[0] = true;
    seen[target as usize] = true;
    work.push(0);
    // Each block enters `work` at most once.
    for _ in 0..nb {
        if work.len() == 0 {
            break;
        }
        let k = work.pop().unwrap();
        let bk = c.blocks[k as usize];
        let end = c.insts[(bk.start + bk.len - 1) as usize];
        if end.op == O_RET {
            return true;
        }
        c.succ_edges(end, es);
        for q in 0..es.len() {
            let s = c.edge_target(es[q]);
            if s as usize < nb && !seen[s as usize] {
                seen[s as usize] = true;
                work.push(s);
            }
        }
    }
    return false;
}

// Warm instruction count of `b`, ignoring blocks only reachable through `BLOCK_RARE` blocks (a body
// snapshotted before the final `estimate` pass can leave blocks dominated by an unlikely branch unmarked).
// Skips the walk when the plain count already fits `limit` or when `b` has no `BLOCK_RARE` block.
const fn warm_count(b: &Body, limit: u32) u32 {
    let nb = b.blocks.len();
    let mut has_rare = false;
    let mut naive: u32 = 0;
    for k in 0..nb {
        if (b.blocks[k].flags & BLOCK_RARE) != 0 {
            has_rare = true;
        } else {
            naive += b.blocks[k].len;
        }
    }
    if naive <= limit || !has_rare || nb == 0 || nb > 256 || (b.blocks[0].flags & BLOCK_RARE) != 0 {
        return naive;
    }
    let mut seen: [bool; 256] = [false; 256];
    let mut stk: [u32; 256] = [0; 256];
    seen[0] = true;
    stk[0] = 0;
    let mut sp: usize = 1;
    let mut warm: u32 = 0;
    for _ in 0..nb {
        if sp == 0 {
            break;
        }
        sp -= 1;
        let k = stk[sp];
        let bk = b.blocks[k as usize];
        warm += bk.len;
        let end = b.insts[(bk.start + bk.len - 1) as usize];
        if end.op == O_JMP {
            let s = b.edge_target(end.a);
            if s < nb as u32 && !seen[s as usize] && (b.blocks[s as usize].flags & BLOCK_RARE) == 0 {
                seen[s as usize] = true;
                stk[sp] = s;
                sp += 1;
            }
        } else if end.op == O_BR {
            let s0 = b.edge_target(end.b);
            if s0 < nb as u32 && !seen[s0 as usize] && (b.blocks[s0 as usize].flags & BLOCK_RARE) == 0 {
                seen[s0 as usize] = true;
                stk[sp] = s0;
                sp += 1;
            }
            let s1 = b.edge_target(end.c);
            if s1 < nb as u32 && !seen[s1 as usize] && (b.blocks[s1 as usize].flags & BLOCK_RARE) == 0 {
                seen[s1 as usize] = true;
                stk[sp] = s1;
                sp += 1;
            }
        } else if end.op == O_SWITCH {
            for q in 0..end.aux as u32 + 1 {
                let s = b.edge_target(b.switch_edge(end, q));
                if s < nb as u32 && !seen[s as usize] && (b.blocks[s as usize].flags & BLOCK_RARE) == 0 {
                    seen[s as usize] = true;
                    stk[sp] = s;
                    sp += 1;
                }
            }
        }
    }
    return warm;
}

/// Whether body `b`'s warm path is within SHRINK's but for its constants and addresses (a rare path's
/// message): a copy adds the caller no more than its call does there (`IL_CHEAP`).
pub(package) const fn cheap(b: &Body) bool {
    let mut warm: u32 = 0;
    let mut has_rare = false;
    for k in 0..b.blocks.len() {
        let bk = b.blocks[k];
        if (bk.flags & BLOCK_RARE) != 0 {
            has_rare = true;
            continue;
        }
        for i in bk.start..bk.start + bk.len {
            let op = b.insts[i as usize].op;
            warm += (op != O_ICONST && op != O_FCONST && op != O_SYMADDR && op != O_SLOTADDR && op != O_RET) as u32;
        }
    }
    let lim = if has_rare {
        12u32
    } else {
        SHRINK.warm
    };
    return warm <= lim && b.insts.len() as u32 <= SHRINK.all;
}

// A call to inline: its instruction, the callee's body and the bases of the copy's blocks, values and
// parameters, and the continuation block and its parameter (NONE: a call without a result).
struct Site {
    pub(package) inst: u32,
    pub(package) cold: u16, // the call's block's rare marks (`BLOCK_RARE`): the copy's blocks take them
    pub(package) callee: u32,
    pub(package) bbase: u32,
    pub(package) vbase: u32,
    pub(package) pbase: u32,
    pub(package) kblock: u32,
    pub(package) kparam: u32,
}

extend Site as Copy {}

/// The run-time copies that body `b` of `p` chooses before its own code (`lir::lower`'s CPU-level check:
/// the level byte `__sc_simd_lv` read in the entry block, then per copy, the highest first, `level >= k`
/// to a block that only calls the copy and returns its result; with `exact`, a call of the body's own
/// signature that passes the entry's parameters in order, which a stub can jump to): per copy, `k << 32 |
/// its body symbol` into `out`; the level byte's body symbol. `out` empty: no such check.
pub(package) fn dispatch_of(p: &Package, b: &Body, exact: bool, out: &mut Vector<u64>) u32 {
    out.truncate(0);
    let k0 = ast::pick(exact, 0u32, check_block(b));
    let b0 = b.blocks[k0 as usize];
    let mut lvl = VNONE;
    let mut sym: u32 = 0;
    for i in b0.start..b0.start + b0.len {
        let t = b.insts[i as usize];
        if t.op == O_ALOAD && t.ty == T_I8 && (t.a & (VPARAM | VFLAG)) == 0 && b.insts[t.a as usize].op == O_SYMADDR && b.insts[t.a as usize].b == 0 {
            let a = b.insts[t.a as usize].a;
            if p.spell(p.syms[b.syms[a as usize] as usize].name) == "__sc_simd_lv" {
                lvl = i;
                sym = a;
            }
        }
    }
    if lvl == VNONE {
        return 0;
    }
    let np = b0.param_len as u32;
    let mut k = k0;
    // One check per step.
    for _ in 0..b.blocks.len() {
        let bk = b.blocks[k as usize];
        let tm = b.insts[(bk.start + bk.len - 1) as usize];
        if tm.op != O_BR || (tm.a & (VPARAM | VFLAG)) != 0 || b.edge_nargs(tm.b) != 0 || b.edge_nargs(tm.c) != 0 {
            break;
        }
        let c = b.insts[tm.a as usize];
        if c.op != O_ICMP || c.aux != C_UGE || c.a != lvl {
            break;
        }
        let lev = int_bits(b, c.b).unwrap_or(0);
        if lev == 0 || lev > 255 {
            break;
        }
        let tb = b.blocks[b.edge_target(tm.b) as usize];
        if tb.len < 2 || exact && tb.len != 2 {
            break;
        }
        // Constants alone before the call (the arguments of a copy for constant arguments, `exact` aside).
        let ci = tb.start + tb.len - 2;
        let mut consts = true;
        for i in tb.start..ci {
            let o = b.insts[i as usize].op;
            consts = consts && (o == O_ICONST || o == O_FCONST || o == O_WCONST);
        }
        let call = b.insts[ci as usize];
        let r = b.insts[(ci + 1) as usize];
        if !consts || call.op != O_CALL || r.op != O_RET || !(r.a == ci && call.ty != T_NONE || r.a == VNONE && call.ty == T_NONE) {
            break;
        }
        // The body's own signature and parameters, in order (the result's address with them).
        if exact {
            let mut same = b.pool[call.b as usize] == b.pool[b.sig as usize];
            if same {
                for q in 0..b.pool[b.sig as usize] + 3 {
                    same = same && b.pool[(call.b + q) as usize] == b.pool[(b.sig + q) as usize];
                }
                let nops = b.pool[call.b as usize] + ((b.pool[call.b as usize + 2] & AGG) != 0) as u32;
                same = same && nops == np;
                if same {
                    for q in 0..np {
                        same = same && b.pool[(call.c + q) as usize] == (VPARAM | b0.param_start + q);
                    }
                }
            }
            if !same {
                break;
            }
        }
        out.push(lev << 32 | call.a as u64);
        k = b.edge_target(tm.c);
    }
    return sym;
}

/// The block a CPU-level check of body `b` starts in (`dispatch_of` without `exact`): the entry, or the
/// block the entry jumps to when it holds constants alone (a copy for constant arguments enters through
/// them, `lir::opt` `drop_params`).
pub(package) const fn check_block(b: &Body) u32 {
    let e = b.blocks[0];
    let tj = b.insts[(e.start + e.len - 1) as usize];
    if tj.op != O_JMP {
        return 0;
    }
    for i in e.start..e.start + e.len - 1 {
        let o = b.insts[i as usize].op;
        if o != O_ICONST && o != O_FCONST && o != O_WCONST {
            return 0;
        }
    }
    return b.edge_target(tj.a);
}

/// Body `b` without the first `n` steps of a CPU-level check (`dispatch_of`) that starts in block `k`:
/// each one's branch jumps to its other side, the level byte's read and the comparisons dead constants.
/// The block the last step leaves to. The check of the body itself (the native backend compiles it as a
/// stub before the body), or of a callee's copy in a caller that passed its own (`Inliner::run`).
pub(package) const fn strip_checks(b: &mut Body, k0: u32, n: usize) u32 {
    let mut k = k0;
    for _ in 0..n {
        let bk = b.blocks[k as usize];
        let at = bk.start + bk.len - 1;
        let tm = b.insts[at as usize];
        if tm.op != O_BR || (tm.a & (VPARAM | VFLAG)) != 0 || b.insts[tm.a as usize].op != O_ICMP {
            break;
        }
        let c = b.insts[tm.a as usize];
        if (c.a & (VPARAM | VFLAG)) == 0 && b.insts[c.a as usize].op == O_ALOAD {
            b.insts[c.a as usize] = Inst { op: O_ICONST, ty: T_I8, aux: 0, a: 0, b: 0, c: 0 };
        }
        b.insts[tm.a as usize] = Inst { op: O_ICONST, ty: T_I8, aux: 0, a: 0, b: 0, c: 0 };
        b.insts[at as usize] = Inst { op: O_JMP, ty: T_NONE, aux: 0, a: tm.c, b: 0, c: 0 };
        k = b.edge_target(tm.c);
    }
    return k;
}

/// The inliner's scratch, reused from body to body.
pub(package) struct Inliner {
    sites: Vector<Site>,
    disp: Vector<u64>, // `dispatch_of`'s copies
    cmap: Vector<u32>, // per caller instruction, its value in the new body
    cbmap: Vector<u32>, // per caller block, the new block that starts it
    done: Vector<bool>, // per pool word of the new body, whether it is rewritten
    smap: Map<u32, u32>, // package symbol -> the new body's symbol number
    mmap: Map<u32, u32>, // package message -> the new body's message number
    csym: Vector<u32>, // per callee symbol number, the new body's
    cmsg: Vector<u32>, // per callee message number, the new body's
    edges: Vector<u32>,
    seen: Vector<bool>, // `folds_small`'s scratch
    work: Vector<u32>,
    der: Vector<u32>,
    us: Vector<Value>,
    in_loop: Vector<bool>, // per caller block, whether it lies inside a warm loop (`mark_loops`)
    scc_idx: Vector<u32>,
    scc_low: Vector<u32>,
    scc_on: Vector<bool>,
    scc_stk: Vector<u32>,
    dfs_blk: Vector<u32>,
    dfs_ei: Vector<u32>,
    succ_at: Vector<u32>,
    succ_to: Vector<u32>,
    /// Per caller instruction, whether `run` may inline its call; empty: every call.
    pub(package) only: Vector<bool>,
    /// When true (`--opt-report`), `plan` records each call site's decision in `events`.
    pub(package) trace: bool,
    pub(package) pgo_hot: u64, // global PGO hot-site block count threshold (0: default 64)
    pub(package) shape_why: *const Vector<str<'static>>,
    pub(package) events: Vector<InlEvent>,
    pub(package) spare: Body, // the body `run` builds into (`build`)
    args: Vector<Value>, // an edge's arguments, before `Body::edge` copies them
    // The new body's instruction, block and parameter counts (`plan`).
    ni: u32,
    nb: u32,
    np: u32,
}

// The bases of one callee copy's tables in the new body.
struct Bases {
    pub(package) pool: u32,
    pub(package) words: u32,
    pub(package) slots: u32,
    pub(package) lines: u32,
}

extend Bases as Copy {}

extend Inliner {
    pub(package) const fn new() Inliner {
        return Inliner { spare: Body::empty() };
    }

    /// Inline into `c`, body `ci`, the calls of the bodies of a lower `level` whose inliner facts allow it
    /// (`IL_*` facts, `facts` under `bu`; read for those only: a body of another level may be in the works),
    /// a body with a `unit`
    /// (per body: its unit when the unit keeps its bodies, else NONE) into a body of that unit only. The
    /// other bodies and their facts come from `rd`, which notes each read (`oc::Reads`). Whether any inlined.
    pub(package) fn run(
        self: &mut Self,
        pk: &Package,
        rd: &oc::Reads,
        level: &Vector<u32>,
        unit: &Vector<u32>,
        ci: u32,
        ci_sole: bool,
        c_always: bool,
        known_acyclic: bool,
        bu: Budget,
        c: &mut Body,
    ) bool {
        if !self.plan(pk, rd, level, unit, ci, ci_sole, c_always, known_acyclic, bu, c) {
            return false;
        }
        for q in 0..self.sites.len() {
            rd.copied(self.sites[q].callee);
        }
        // Into the spare body, which then holds the caller's old tables for the next call: their buffers
        // are reused, not freed and grown again.
        let mut o = replace(&mut self.spare, Body::empty());
        self.build(rd, c, &mut o);
        // A caller that chooses its run-time copies before its own code runs that code for the build's
        // features: so does the copy of a callee with such a choice, without it.
        let _ = dispatch_of(pk, c, false, &mut self.disp);
        for q in 0..ast::pick(self.disp.len() != 0, self.sites.len(), 0) {
            let s = self.sites[q];
            let e = rd.body(s.callee);
            let _ = dispatch_of(pk, e, false, &mut self.disp);
            let _ = strip_checks(&mut o, s.bbase + check_block(e), self.disp.len());
        }
        self.spare = replace(c, o);
        return true;
    }

    /// Peel one level of warm direct self-calls in a small, slot-free, scalar-signature self-recursive
    /// body `c` (body index `ci`) under speed inline budget `bu`, capped at `SELF_PEEL_CAP` instructions.
    /// Returns whether any self-call was inlined.
    pub(package) fn peel_self(self: &mut Self, pk: &Package, ci: u32, bu: Budget, c: &mut Body) bool {
        if bu.all < X64_SPEED.all || c.naked || c.sig == NONE || c.slots.len() != 0 || c.blocks.len() == 0 {
            return false;
        }
        if (c.pool[c.sig as usize + 1] & SIG_VARIADIC) != 0 {
            return false;
        }
        let nsig = c.pool[c.sig as usize];
        for q in 0..nsig + 1 {
            if (c.pool[(c.sig + 2 + q) as usize] & AGG) != 0 {
                return false;
            }
        }
        let orig_size = c.insts.len() as u32;
        if orig_size == 0 || orig_size > SELF_PEEL_CAP {
            return false;
        }
        // Verify compact block layout and no disallowed instructions; count warm self-calls and base returns.
        let mut at: u32 = 0;
        let mut nsites: u32 = 0;
        let mut base_ret = false;
        let arity = c.blocks[0].param_len as u32;
        let rty = c.pool[(c.sig + 2) as usize] as u8;
        for k in 0..c.blocks.len() {
            let bk = c.blocks[k];
            if bk.start != at {
                return false;
            }
            at += bk.len;
            let end_op = c.insts[(bk.start + bk.len - 1) as usize].op;
            let warm = (bk.flags & BLOCK_COLD) == 0 && (bk.flags & BLOCK_RARE) == 0 && end_op != O_UNREACHABLE && end_op != O_PANIC;
            let mut blk_self = false;
            for i in bk.start..bk.start + bk.len {
                let t = c.insts[i as usize];
                if t.op == O_ASM || t.op == O_VASTART || t.op == O_RETADDR {
                    return false;
                }
                if t.op == O_CALL && callee_of(pk, c, t) == ci {
                    let sy = pk.syms[c.syms[t.a as usize] as usize];
                    if sy.noinline || le::keep_call(pk.spell(sy.name)) {
                        return false;
                    }
                    blk_self = true;
                    if warm && t.aux as u32 == arity && t.ty == rty && (c.pool[t.b as usize + 1] & SIG_NOINLINE) == 0 {
                        nsites += 1;
                    }
                }
            }
            if end_op == O_RET && !blk_self {
                base_ret = true;
            }
        }
        if nsites == 0 || !base_ret || orig_size + nsites * orig_size > SELF_PEEL_CAP {
            return false;
        }
        // Plan sites and new numbering (caller `c` and callee `c` share the same immutable snapshot).
        self.sites.truncate(0);
        let mut nb: u32 = 0;
        let mut ni: u32 = 0;
        let mut np = c.params.len() as u32;
        fill(&mut self.cmap, c.insts.len(), NONE);
        fill(&mut self.cbmap, c.blocks.len(), NONE);
        for k in 0..c.blocks.len() {
            let bk = c.blocks[k];
            self.cbmap[k] = nb;
            nb += 1;
            let end_op = c.insts[(bk.start + bk.len - 1) as usize].op;
            let warm = (bk.flags & BLOCK_COLD) == 0 && (bk.flags & BLOCK_RARE) == 0 && end_op != O_UNREACHABLE && end_op != O_PANIC;
            for i in bk.start..bk.start + bk.len {
                let t = c.insts[i as usize];
                if warm && t.op == O_CALL && callee_of(pk, c, t) == ci && t.aux as u32 == arity && t.ty == rty && (c.pool[t.b as usize + 1] & SIG_NOINLINE) == 0 {
                    ni += 1; // the jump to the copy
                    let s = Site {
                        inst: i,
                        cold: bk.flags & BLOCK_RARE,
                        callee: ci,
                        bbase: nb,
                        vbase: ni,
                        pbase: np,
                        kblock: nb + c.blocks.len() as u32,
                        kparam: if t.ty == T_NONE {
                            NONE
                        } else {
                            np + c.params.len() as u32
                        },
                    };
                    nb += c.blocks.len() as u32 + 1;
                    ni += orig_size;
                    np += c.params.len() as u32 + ast::pick(t.ty == T_NONE, 0u32, 1u32);
                    self.cmap[i as usize] = if s.kparam == NONE {
                        VNONE
                    } else {
                        VPARAM | s.kparam
                    };
                    self.sites.push(s);
                } else {
                    self.cmap[i as usize] = ni;
                    ni += 1;
                }
            }
        }
        self.ni = ni;
        self.nb = nb;
        self.np = np;
        let mut o = replace(&mut self.spare, Body::empty());
        o.clear();
        let pool_est = c.pool.len() + self.sites.len() * (c.pool.len() + 2 + arity as usize + 3 * c.blocks.len());
        let ni_res = grown(self.ni);
        o.insts.reserve(ni_res);
        o.locs.reserve(ni_res);
        o.inl.reserve(ni_res);
        o.blocks.reserve(grown(self.nb));
        let have_counts = c.counts.len() == c.blocks.len() && c.counts.len() != 0;
        if have_counts {
            o.counts.reserve(grown(self.nb));
        }
        o.params.reserve(grown(self.np));
        o.pool.reserve(grown(pool_est as u32));
        o.words.reserve(c.words.len() * (self.sites.len() + 1));
        o.lines.reserve(c.lines.len() * (self.sites.len() + 1));
        o.syms.reserve(c.syms.len());
        o.msgs.reserve(c.msgs.len());
        self.copy_caller_header(c, &mut o);
        self.smap.clear_keeping(KEEP_SLOTS);
        for k in 0..c.syms.len() {
            self.smap.insert(c.syms[k], k as u32);
        }
        self.mmap.clear_keeping(KEEP_SLOTS);
        for k in 0..c.msgs.len() {
            self.mmap.insert(c.msgs[k], k as u32);
        }
        fill(&mut self.done, c.pool.len(), false);
        let mut si: usize = 0;
        for k in 0..c.blocks.len() {
            let bk = c.blocks[k];
            let ck = if have_counts {
                c.counts[k]
            } else {
                0u64
            };
            let mut start = o.insts.len() as u32;
            let mut ps = bk.param_start;
            let mut pl = bk.param_len;
            for i in bk.start..bk.start + bk.len {
                if si < self.sites.len() && self.sites[si].inst == i {
                    let s = self.sites[si];
                    si += 1;
                    let t = c.insts[i as usize];
                    self.args.truncate(0);
                    for q in 0..t.aux as u32 {
                        let a = self.cval(c.pool[(t.c + q) as usize]);
                        self.args.push(a);
                    }
                    let edge = o.edge(s.bbase, &self.args);
                    o.insts.push(Inst { op: O_JMP, ty: T_NONE, aux: 0, a: edge, b: 0, c: 0 });
                    o.locs.push(c.locs[i as usize]);
                    o.inl.push(site_of(c, i, false));
                    o.blocks.push(
                        Block {
                            start: start,
                            len: o.insts.len() as u32 - start,
                            param_start: ps,
                            param_len: pl,
                            flags: bk.flags,
                        },
                    );
                    if have_counts {
                        o.counts.push(ck);
                    }
                    let site = site_of(c, i, true);
                    self.copy(c, &s, c.locs[i as usize], site, have_counts, ck, &mut o);
                    start = o.insts.len() as u32;
                    if s.kparam == NONE {
                        ps = 0;
                        pl = 0;
                    } else {
                        ps = s.kparam;
                        pl = 1;
                        o.params.push(t.ty);
                    }
                    continue;
                }
                let t = self.caller_inst(c, c.insts[i as usize], &mut o);
                o.insts.push(t);
                o.locs.push(c.locs[i as usize]);
                o.inl.push(site_of(c, i, false));
            }
            o.blocks.push(
                Block {
                    start: start,
                    len: o.insts.len() as u32 - start,
                    param_start: ps,
                    param_len: pl,
                    flags: bk.flags,
                },
            );
            if have_counts {
                o.counts.push(ck);
            }
        }
        self.spare = replace(c, o);
        return true;
    }

    // Mark every warm block of `c` reachable from block 0 that lies on a warm cycle (a self-loop or an
    // SCC of size >= 2 in the subgraph of non-`BLOCK_RARE` blocks), in O(V + E) via iterative Tarjan.
    fn mark_loops(self: &mut Self, c: &Body) {
        let nb = c.blocks.len();
        fill(&mut self.in_loop, nb, false);
        if nb == 0 || (c.blocks[0].flags & BLOCK_RARE) != 0 {
            return;
        }
        self.succ_at.truncate(0);
        self.succ_to.truncate(0);
        self.succ_at.push(0);
        let mut has_back = false;
        for k in 0..nb {
            let bk = c.blocks[k];
            if (bk.flags & BLOCK_RARE) == 0 {
                let end = c.insts[(bk.start + bk.len - 1) as usize];
                c.succ_edges(end, &mut self.edges);
                for q in 0..self.edges.len() {
                    let s = c.edge_target(self.edges[q]);
                    if s < nb as u32 && (c.blocks[s as usize].flags & BLOCK_RARE) == 0 {
                        self.succ_to.push(s);
                        if s <= k as u32 {
                            has_back = true;
                        }
                    }
                }
            }
            self.succ_at.push(self.succ_to.len() as u32);
        }
        if !has_back {
            return;
        }
        fill(&mut self.scc_idx, nb, NONE);
        fill(&mut self.scc_low, nb, 0u32);
        fill(&mut self.scc_on, nb, false);
        self.scc_stk.truncate(0);
        self.dfs_blk.truncate(0);
        self.dfs_ei.truncate(0);
        self.scc_idx[0] = 0;
        self.scc_low[0] = 0;
        let mut next_idx: u32 = 1;
        self.scc_stk.push(0);
        self.scc_on[0] = true;
        self.dfs_blk.push(0);
        self.dfs_ei.push(self.succ_at[0]);
        let bound = 2 * nb + self.succ_to.len() + 1;
        for _ in 0..bound {
            if self.dfs_blk.len() == 0 {
                break;
            }
            let top = self.dfs_blk.len() - 1;
            let v = self.dfs_blk[top];
            let ei = self.dfs_ei[top];
            if ei < self.succ_at[v as usize + 1] {
                self.dfs_ei[top] = ei + 1;
                let w = self.succ_to[ei as usize];
                if w == v {
                    self.in_loop[v as usize] = true;
                }
                if self.scc_idx[w as usize] == NONE {
                    self.scc_idx[w as usize] = next_idx;
                    self.scc_low[w as usize] = next_idx;
                    next_idx += 1;
                    self.scc_stk.push(w);
                    self.scc_on[w as usize] = true;
                    self.dfs_blk.push(w);
                    self.dfs_ei.push(self.succ_at[w as usize]);
                } else if self.scc_on[w as usize] && self.scc_idx[w as usize] < self.scc_low[v as usize] {
                    self.scc_low[v as usize] = self.scc_idx[w as usize];
                }
            } else {
                let _ = self.dfs_blk.pop();
                let _ = self.dfs_ei.pop();
                if self.dfs_blk.len() != 0 {
                    let p = self.dfs_blk[self.dfs_blk.len() - 1];
                    if self.scc_low[v as usize] < self.scc_low[p as usize] {
                        self.scc_low[p as usize] = self.scc_low[v as usize];
                    }
                }
                if self.scc_low[v as usize] == self.scc_idx[v as usize] {
                    let top_s = self.scc_stk[self.scc_stk.len() - 1];
                    if top_s == v {
                        let _ = self.scc_stk.pop();
                        self.scc_on[v as usize] = false;
                    } else {
                        for _ in 0..nb {
                            let w = self.scc_stk.pop().unwrap();
                            self.scc_on[w as usize] = false;
                            self.in_loop[w as usize] = true;
                            if w == v {
                                break;
                            }
                        }
                    }
                }
            }
        }
    }

    // The sites, and the numbering of the new body: per caller block its first part, a call's part ending
    // in a jump to the copy, the copy's blocks, then the continuation that holds the rest.
    fn plan(
        self: &mut Self,
        pk: &Package,
        rd: &oc::Reads,
        level: &Vector<u32>,
        unit: &Vector<u32>,
        ci: u32,
        ci_sole: bool,
        c_always: bool,
        known_acyclic: bool,
        bu: Budget,
        c: &Body,
    ) bool {
        self.sites.truncate(0);
        let mut size = c.insts.len() as u32;
        let c_multi_always = c_always && !ci_sole;
        let c_small = small(c, bu) || c_multi_always;
        let c_fwd = !c_multi_always && c_small && forwarder(c);
        // Compute warm loop membership lazily: skipped completely when `Opt::cfg` already proved the
        // body acyclic, or when no eligible `IL_OK` call site exists in `c`.
        let mut loops_done = false;
        let mut nb: u32 = 0;
        let mut ni: u32 = 0;
        let mut np = c.params.len() as u32;
        fill(&mut self.cmap, c.insts.len(), NONE);
        fill(&mut self.cbmap, c.blocks.len(), NONE);
        for k in 0..c.blocks.len() {
            let bk = c.blocks[k];
            self.cbmap[k] = nb;
            nb += 1;
            // A failure path (a cold block, or one that ends the program) keeps its calls but forwarders.
            let end = c.insts[(bk.start + bk.len - 1) as usize].op;
            let warm = (bk.flags & BLOCK_COLD) == 0 && end != O_UNREACHABLE && end != O_PANIC;
            for i in bk.start..bk.start + bk.len {
                let t = c.insts[i as usize];
                let callee = if t.op == O_CALL {
                    callee_of(pk, c, t)
                } else {
                    NONE
                };
                if callee != NONE && (self.only.len() == 0 || self.only[i as usize]) {
                    rd.call(c.syms[t.a as usize]);
                }
                let site_noinline = t.op == O_CALL && (c.pool[t.b as usize + 1] & SIG_NOINLINE) != 0;
                if callee == NONE || site_noinline || self.only.len() != 0 && !self.only[i as usize] || level[callee as usize] >= level[ci as usize] || (rd.facts(
                    callee,
                ) & IL_OK) == 0 || unit[callee as usize] != NONE && unit[callee as usize] != unit[ci as usize] {
                    if self.trace && callee != NONE && (self.only.len() == 0 || self.only[i as usize]) {
                        let csym = c.syms[t.a as usize];
                        let sw = if self.shape_why != null && callee as usize < unsafe (*self.shape_why).len() {
                            unsafe (*self.shape_why)[callee as usize]
                        } else {
                            ""
                        };
                        let why = if site_noinline || pk.syms[csym as usize].noinline {
                            "noinline"
                        } else if sw.len() != 0 {
                            sw
                        } else if unit[callee as usize] != NONE && unit[callee as usize] != unit[ci as usize] {
                            "sealed_unit"
                        } else if level[callee as usize] >= level[ci as usize] {
                            "recursive"
                        } else {
                            not_ok_reason(pk, csym, rd.body(callee))
                        };
                        self.events.push(
                            InlEvent {
                                loc: c.lines[c.locs[i as usize] as usize],
                                callee: csym,
                                inlined: false,
                                reason: why,
                            },
                        );
                    }
                    self.cmap[i as usize] = ni;
                    ni += 1;
                    continue;
                }
                if !loops_done {
                    if !known_acyclic && bu.all >= X64_SPEED.all {
                        self.mark_loops(c);
                    } else {
                        fill(&mut self.in_loop, c.blocks.len(), false);
                    }
                    loops_done = true;
                }
                let e = rd.body(callee);
                let f = rd.facts(callee);
                // An `@always_inline` callee passes the size, cold and rare-path gates (the Core IR's
                // inliner, which a native build skips, did as much: `ir::inline::always_native`).
                let csym = pk.syms[c.syms[t.a as usize] as usize];
                let always = csym.always;
                let hint = csym.inline_hint;
                // A callee no bigger than its call (a field read, a checked index whose failure path is
                // rare: `IL_CHEAP`, or a small `@always_inline` warm-leaf helper) adds at most a small
                // fixed cost per call site: CALLER_MAX does not stop it. A failure path takes forwarders alone.
                let sole_n = e.insts.len() as u32;
                let sole_fast = bu.warm >= X64_FAST.warm;
                let e_sb = slot_bytes(e);
                let low_frame = e_sb <= 2048 && slot_bytes(c) + e_sb <= 8192;
                let e_has_loop = has_backedge(e);
                let tiny = e.blocks.len() == 1 && (e.insts.len() <= 3 || e.insts.len() <= 16 && warm_leaf(pk, e)) || (f & IL_CHEAP) != 0 || always && e.insts.len() <= 512 || bu.warm >= X64_FAST.warm && (bk.flags & BLOCK_RARE) == 0 && (sole_n <= 64 && warm_count(
                    e,
                    32,
                ) <= 32 && !e_has_loop && warm_leaf(pk, e) || size < 14000 && (sole_n <= 120 && warm_count(e, 60) <= 60 && !e_has_loop && warm_leaf(
                    pk,
                    e,
                ) || (f & IL_SOLE) != 0 && sole_n <= 180 && low_frame && !c_multi_always && site_of(c, i, false) == 0));
                // The only reference to a callee internal to its unit or package (`IL_SOLE`): only at the original
                // call site (`site_of == 0`, not a copy duplicated by inlining its wrapper); either it reads
                // or writes an aggregate through a slot of the caller (`slot_params`: capped to avoid merging
                // multi-thousand-instruction pipeline stages into giant quadratic callers), or at `-O2`/`-O3`
                // on any warm non-slow call site (net neutral on code size because the callee disappears),
                // or on a warm loop call site with a higher ceiling.
                let loop_bloat = e_has_loop && (self.in_loop[k] && (sole_n > 4000 || sole_n > 1500 && size + sole_n > 6500 || size + sole_n > 15000) || !self.in_loop[k] && (sole_n > 2800 && size + sole_n > 9500 || sole_n > 1000 && size + sole_n > 15000) || sole_n > 1000 && !warm_leaf(
                    pk,
                    e,
                ));
                let sole_loop = !loop_bloat && self.in_loop[k] && bu.all >= X64_SPEED.all && (!c_small || ci_sole) && (sole_n <= ast::pick(
                    sole_fast,
                    800u32,
                    600u32,
                ) && size + sole_n <= 3000 || sole_n <= ast::pick(sole_fast, 400u32, 300u32) && size + sole_n <= 6000 || sole_fast && low_frame && (sole_n <= 4000 && size + sole_n <= 6500 || sole_n <= 1800 && size + sole_n <= 9500 || sole_n <= 1000 && size + sole_n <= 15000));
                let sole_gen = !loop_bloat && (!c_small || c_fwd || ci_sole) && (sole_n <= bu.all && size + sole_n <= 2800 || sole_fast && low_frame && (sole_n <= ast::pick(
                    bu.all >= FAST.all,
                    3000u32,
                    1500u32,
                ) && size + sole_n <= ast::pick(bu.all >= FAST.all, 9500u32, 4800u32) || bu.all >= FAST.all && sole_n <= 1200 && size + sole_n <= 15000));
                let sole_slot = sole_n <= bu.all * 2 && size + sole_n <= 3000 && slot_params(
                    e,
                    c,
                    t,
                    &mut self.der,
                    &mut self.us,
                ) != 0 && (!c_small || c_fwd || ci_sole || sole_n <= bu.all);
                let pgo_have = c.counts.len() == c.blocks.len() && c.counts.len() != 0 && c.counts[0] != 0;
                let pgo_cnt = if pgo_have {
                    c.counts[k]
                } else {
                    0u64
                };
                let pgo_cold = pgo_have && pgo_cnt == 0;
                // A `@cold` callee stays a call unless it is no bigger than one: its callers' code stays small.
                let cold = pk.syms[c.syms[t.a as usize] as usize].cold && (f & IL_SHRINK) == 0 && !always;
                // A call in a rare block (`BLOCK_RARE`) takes the callees no bigger than it: a copy there grows the
                // code for a path that seldom runs (a caller's second round takes it once that path is the
                // caller's warm one, `Run::warm_copies`). On non-entry, non-loop blocks of larger callers
                // (`size > 200`), step a `-O3` (`FAST`) site down to `SPEED` so large dispatch switches do not bloat
                // with medium callees. Inside warm loops, give a bounded bonus to compact warm-leaf helpers, and
                // at `-O3` allow compact warm-leaf helpers whose non-constant/non-ret ops fit `bu.warm`.
                // Under PGO, hot call sites (`pgo_cnt >= hot_thresh`) get a 2.5x-3x budget boost while
                // never-executed sites (`pgo_cold`) allow only tiny `<= 6`-inst `SHRINK` callees.
                let hot_thresh = if self.pgo_hot != 0 {
                    self.pgo_hot
                } else {
                    64u64
                };
                let super_hot = self.in_loop[k] || pgo_cnt >= hot_thresh.saturating_mul(8);
                let hot_all = if super_hot {
                    (bu.all * 2).min(384u32)
                } else {
                    (bu.all * 3 / 2).min(300u32)
                };
                let hot_warm = if super_hot {
                    (bu.warm * 2).min(128u32)
                } else {
                    (bu.warm * 3 / 2).min(96u32)
                };
                let pgo_hot = pgo_have && !cold && (bk.flags & BLOCK_RARE) == 0 && pgo_cnt >= hot_thresh && bu.all >= X64_SPEED.all && e.insts.len() as u32 <= hot_all && warm_count(
                    e,
                    hot_warm,
                ) <= hot_warm;
                // Protect small fast-path wrappers (e.g. `Vector::push`) from absorbing allocating or
                // non-leaf slow-path callees (`Vector::reserve`) on a bypassable conditional branch,
                // even when `BLOCK_RARE` is absent: keeping the wrapper small lets callers inline it.
                let slow_site = c_small && !c_fwd && k != 0 && !self.in_loop[k] && (bk.flags & BLOCK_RARE) == 0 && !always && !pgo_hot && (f & IL_SHRINK) == 0 && (calls_alloc_or_cold(
                    pk,
                    e,
                ) || !warm_leaf(pk, e) && e.insts.len() as u32 > SPEED.warm && size + e.insts.len() as u32 > bu.warm) && bypassable(
                    c,
                    k as u32,
                    &mut self.seen,
                    &mut self.work,
                    &mut self.edges,
                );
                let sole = !c_multi_always && !pgo_cold && !slow_site && (bk.flags & BLOCK_RARE) == 0 && (f & IL_SOLE) != 0 && site_of(
                    c,
                    i,
                    false,
                ) == 0 && (sole_slot || bu.all >= X64_SPEED.all && (sole_gen || sole_loop));
                let (cb, cf, cap_large) = if (bk.flags & BLOCK_RARE) != 0 || pgo_cold || slow_site {
                    (SHRINK, IL_SHRINK, false)
                } else if k != 0 && !self.in_loop[k] && size > 200 && bu.warm > SPEED.warm && !super_hot {
                    (ast::pick(bu.all < FAST.all, X64_SPEED, SPEED), 0u8, true)
                } else {
                    (bu, IL_SMALL, false)
                };
                let lwarm = bu.warm + bu.warm / 2;
                let lall = bu.warm + bu.warm / 2;
                let loop_all = bu.all + bu.all / 4;
                let nl_all = ast::pick(bu.all >= FAST.all, 140u32, 100u32);
                let nl_warm = ast::pick(bu.all >= FAST.all, 80u32, 56u32);
                let leaf_ok = !pgo_cold && !slow_site && (bk.flags & BLOCK_RARE) == 0 && bu.all >= X64_SPEED.all && (warm_leaf(
                    pk,
                    e,
                ) && (self.in_loop[k] && size <= 5000 && e.insts.len() as u32 <= loop_all && warm_count(e, lwarm) <= lwarm || e.insts.len() as u32 <= lall && (bu.warm >= FAST.warm && (e.insts.len() as u32 <= 64 && warm_ops(
                    e,
                ) <= SPEED.warm || (k == 0 || size <= 700) && e.insts.len() as u32 <= 80 && warm_ops(e) <= bu.warm) || bu.warm >= X64_FAST.warm && (e.insts.len() as u32 <= 48 && warm_ops(
                    e,
                ) <= SPEED.warm || (k == 0 || size <= 300) && e.insts.len() as u32 <= 56 && warm_ops(e) <= 28))) || self.in_loop[k] && bu.all >= SPEED.all && size <= 5000 && !calls_alloc_or_cold(
                    pk,
                    e,
                ) && e.insts.len() as u32 <= nl_all && warm_count(e, nl_warm) <= nl_warm);
                let multi_loop_bloat = !pgo_hot && !always && (f & IL_SOLE) == 0 && e_has_loop && e.insts.len() as u32 > 160 && size > 3000 && !self.in_loop[k] && !warm_leaf(
                    pk,
                    e,
                );
                let hint_in_loop = self.in_loop[k] && warm_leaf(pk, e);
                let hint_all = if hint_in_loop {
                    (cb.all * 5 / 2).min(420u32)
                } else {
                    (cb.all * 7 / 4).min(380u32)
                };
                let hint_warm = if hint_in_loop {
                    (cb.warm * 3).min(140u32)
                } else {
                    (cb.warm * 7 / 4).min(96u32)
                };
                let hint_allow = hint && !cold && !pgo_cold && !slow_site && !multi_loop_bloat && (bk.flags & BLOCK_RARE) == 0 && bu.all >= X64_SPEED.all;
                let hint_ok = hint_allow && e.insts.len() as u32 <= hint_all && warm_count(e, hint_warm) <= hint_warm;
                let fold_bu = if hint_allow {
                    Budget { all: hint_all, warm: hint_warm }
                } else {
                    cb
                };
                let fits_base = if pgo_cold {
                    (f & IL_SHRINK) != 0 && e.insts.len() as u32 <= 6
                } else if pgo_hot {
                    true
                } else if multi_loop_bloat {
                    false
                } else if cap_large {
                    (f & IL_SHRINK) != 0 || small(e, cb)
                } else {
                    (f & cf) != 0 || cf == IL_SHRINK && (f & IL_CHEAP) != 0 && warm_leaf(pk, e)
                };
                // A float rewrite the caller allows and the callee does not would apply to the copy (of a
                // callee that computes with floats). A constant-time callee's copy runs unchecked in a caller
                // that is not. A callee compiled for processor features the caller's lack keeps its own
                // registers and instructions.
                if (c.fmath & ~e.fmath) != 0 && (f & IL_FLOAT) != 0 || e.ct && !c.ct || !pk.cpu_of(e).within(
                    pk.cpu_of(c),
                ) || !warm && (f & IL_FWD) == 0 && !always || cold || size + e.insts.len() as u32 > ast::pick(
                    sole,
                    15000u32,
                    CALLER_MAX,
                ) && !tiny || e.blocks[0].param_len as u32 != t.aux as u32 || !fits_base && !always && !sole && !leaf_ok && !hint_ok && (pgo_cold || !has_fold_arg(
                    c,
                    t,
                ) || !folds_small(
                    e,
                    c,
                    t,
                    fold_bu,
                    &mut self.seen,
                    &mut self.work,
                    &mut self.edges,
                    &mut self.der,
                    &mut self.us,
                )) {
                    if self.trace {
                        let why = if (c.fmath & ~e.fmath) != 0 && (f & IL_FLOAT) != 0 {
                            "fast_math_mismatch"
                        } else if e.ct && !c.ct {
                            "constant_time"
                        } else if !pk.cpu_of(e).within(pk.cpu_of(c)) {
                            "target_feature_mismatch"
                        } else if !warm && (f & IL_FWD) == 0 && !always {
                            "cold_call_site"
                        } else if cold {
                            "cold_callee"
                        } else if size + e.insts.len() as u32 > CALLER_MAX && !tiny {
                            "caller_size_limit"
                        } else if e.blocks[0].param_len as u32 != t.aux as u32 {
                            "arity_mismatch"
                        } else if (bk.flags & BLOCK_RARE) != 0 || slow_site {
                            "rare_block_budget"
                        } else {
                            "callee_too_large"
                        };
                        self.events.push(
                            InlEvent {
                                loc: c.lines[c.locs[i as usize] as usize],
                                callee: c.syms[t.a as usize],
                                inlined: false,
                                reason: why,
                            },
                        );
                    }
                    self.cmap[i as usize] = ni;
                    ni += 1;
                    continue;
                }
                if self.trace {
                    self.events.push(
                        InlEvent {
                            loc: c.lines[c.locs[i as usize] as usize],
                            callee: c.syms[t.a as usize],
                            inlined: true,
                            reason: "",
                        },
                    );
                }
                let extra = Inliner::site_assumes(c, e, k, i, t, [], Option::<&mut Body>::None);
                size += e.insts.len() as u32 + extra;
                ni += extra + 1; // emitted entry-contract assumes + the jump to the copy
                let s = Site {
                    inst: i,
                    cold: bk.flags & BLOCK_RARE,
                    callee: callee,
                    bbase: nb,
                    vbase: ni,
                    pbase: np,
                    kblock: nb + e.blocks.len() as u32,
                    kparam: if t.ty == T_NONE {
                        NONE
                    } else {
                        np + e.params.len() as u32
                    },
                };
                nb += e.blocks.len() as u32 + 1;
                ni += e.insts.len() as u32;
                np += e.params.len() as u32 + ast::pick(t.ty == T_NONE, 0u32, 1u32);
                self.cmap[i as usize] = if s.kparam == NONE {
                    VNONE
                } else {
                    VPARAM | s.kparam
                };
                self.sites.push(s);
            }
        }
        self.ni = ni;
        self.nb = nb;
        self.np = np;
        return self.sites.len() != 0;
    }

    fn copy_caller_header(self: &Self, c: &Body, o: &mut Body) {
        o.pool.extend_copy(&c.pool);
        o.words.extend_copy(&c.words);
        o.slots.extend_copy(&c.slots);
        o.syms.extend_copy(&c.syms);
        o.msgs.extend_copy(&c.msgs);
        o.lines.truncate(0);
        o.lines.extend_copy(&c.lines);
        o.params.extend_copy(&c.params);
        o.sig = c.sig;
        o.refs.extend_copy(&c.refs);
        o.owned.extend_copy(&c.owned);
        o.bools = c.bools;
        o.ranges.extend_copy(&c.ranges);
        o.rels.extend_copy(&c.rels);
        o.field_ranges.extend_copy(&c.field_ranges);
        o.field_rels.extend_copy(&c.field_rels);
        o.fmath = c.fmath;
        o.ct = c.ct;
        o.sec_params = c.sec_params;
        o.tail_call = c.tail_call;
        o.cpu = c.cpu;
        o.pflags = c.pflags;
        o.seed_ret_flags = c.seed_ret_flags;
        o.seed_ret_rel = c.seed_ret_rel;
        o.seed_ret_lo = c.seed_ret_lo;
        o.seed_ret_hi = c.seed_ret_hi;
        for x in 0..c.scopes.len() {
            let sc = c.scopes[x];
            o.scopes.push(Scope { site: sc.site, group: sc.group, root: self.cval(sc.root) });
        }
    }

    // The new body into `o`, in the numbering `plan` chose.
    fn build(self: &mut Self, rd: &oc::Reads, c: &Body, o: &mut Body) {
        o.clear();
        self.reserve(rd, c, o);
        self.copy_caller_header(c, o);
        let mut need_sym = false;
        let mut need_msg = false;
        for x in 0..self.sites.len() {
            let e = rd.body(self.sites[x].callee);
            need_sym = need_sym || e.syms.len() != 0;
            need_msg = need_msg || e.msgs.len() != 0;
        }
        if need_sym {
            self.smap.clear_keeping(KEEP_SLOTS);
            for k in 0..c.syms.len() {
                self.smap.insert(c.syms[k], k as u32);
            }
        }
        if need_msg {
            self.mmap.clear_keeping(KEEP_SLOTS);
            for k in 0..c.msgs.len() {
                self.mmap.insert(c.msgs[k], k as u32);
            }
        }
        fill(&mut self.done, c.pool.len(), false);
        let have_counts = c.counts.len() == c.blocks.len() && c.counts.len() != 0;
        let mut si: usize = 0;
        for k in 0..c.blocks.len() {
            let bk = c.blocks[k];
            let ck = if have_counts {
                c.counts[k]
            } else {
                0u64
            };
            let mut start = o.insts.len() as u32;
            let mut ps = bk.param_start;
            let mut pl = bk.param_len;
            for i in bk.start..bk.start + bk.len {
                if si < self.sites.len() && self.sites[si].inst == i {
                    let s = self.sites[si];
                    si += 1;
                    let t = c.insts[i as usize];
                    let e = rd.body(s.callee);
                    // The part before the call jumps to the copy's entry with the call's arguments.
                    self.args.truncate(0);
                    for q in 0..t.aux as u32 {
                        let a = self.cval(c.pool[(t.c + q) as usize]);
                        self.args.push(a);
                    }
                    if e.ranges.len() != 0 || e.rels.len() != 0 {
                        Inliner::emit_site_assumes(c, e, k, i, t, &self.args, o);
                    }
                    let edge = o.edge(s.bbase, &self.args);
                    o.insts.push(Inst { op: O_JMP, ty: T_NONE, aux: 0, a: edge, b: 0, c: 0 });
                    o.locs.push(c.locs[i as usize]);
                    o.inl.push(site_of(c, i, false));
                    o.blocks.push(
                        Block {
                            start: start,
                            len: o.insts.len() as u32 - start,
                            param_start: ps,
                            param_len: pl,
                            flags: bk.flags,
                        },
                    );
                    if have_counts {
                        o.counts.push(ck);
                    }
                    let cur_site = site_of(c, i, false);
                    let mut site = site_of(c, i, true);
                    if (cur_site == 0 || !Inliner::site_has_scope(c, cur_site)) && site != 0 && Inliner::exclusive(e) {
                        // A site of its own: the copy's instructions alone hold it (`Scope`).
                        o.lines.push(c.lines[site as usize]);
                        site = o.lines.len() as u32 - 1;
                        Inliner::scopes(e, &s, site, o);
                    }
                    // When an inlined call executes unconditionally in the caller's entry block (no earlier
                    // instruction in block 0 may trap or diverge), its parameter bool/range facts transfer.
                    if k == 0 && (e.bools != 0 || e.ranges.len() != 0 || e.rels.len() != 0 || e.field_ranges.len() != 0 || e.field_rels.len() != 0) {
                        let c0 = c.blocks[0];
                        let mut any_ep = false;
                        for qa in 0..self.args.len() {
                            let av = self.args[qa];
                            if (av & (VPARAM | VFLAG)) == VPARAM {
                                let pv = av & ~VPARAM;
                                if pv >= c0.param_start && pv < c0.param_start + c0.param_len as u32 {
                                    any_ep = true;
                                    break;
                                }
                            }
                        }
                        if any_ep && Inliner::entry_reaches(c, i) {
                            Inliner::merge_facts(c, e, &self.args, o);
                        }
                    }
                    self.copy(e, &s, c.locs[i as usize], site, have_counts, ck, o);
                    // The continuation: the call's result as its parameter.
                    start = o.insts.len() as u32;
                    if s.kparam == NONE {
                        ps = 0;
                        pl = 0;
                    } else {
                        ps = s.kparam;
                        pl = 1;
                        o.params.push(t.ty);
                    }
                    continue;
                }
                let t = self.caller_inst(c, c.insts[i as usize], o);
                o.insts.push(t);
                o.locs.push(c.locs[i as usize]);
                o.inl.push(site_of(c, i, false));
            }
            o.blocks.push(
                Block {
                    start: start,
                    len: o.insts.len() as u32 - start,
                    param_start: ps,
                    param_len: pl,
                    flags: bk.flags,
                },
            );
            if have_counts {
                o.counts.push(ck);
            }
        }
    }

    // Each table of the new body `o` at its size (the instructions, blocks and parameters `plan` numbered,
    // the copies' tables), or at a bound (the jumps' and returns' edges, the symbols and messages, the
    // sites' own `lines` entries), so that no copy grows a table by doubling. The instruction, block,
    // parameter and pool tables take a quarter more: the first walk adds constants and hoisted copies, the
    // loop passes preheaders, and a full table would double for those few.
    @noinline
    fn reserve(self: &Self, rd: &oc::Reads, c: &Body, o: &mut Body) {
        let mut pool = c.pool.len();
        let mut words = c.words.len();
        let mut slots = c.slots.len();
        let mut lines = c.lines.len();
        let mut syms = c.syms.len();
        let mut msgs = c.msgs.len();
        for x in 0..self.sites.len() {
            let s = self.sites[x];
            let e = rd.body(s.callee);
            // The jump's edge passes the call's arguments; a `ret`, a block's terminator, passes one value.
            pool += e.pool.len() + 2 + c.insts[s.inst as usize].aux as usize + 3 * e.blocks.len();
            words += e.words.len();
            slots += e.slots.len();
            lines += e.lines.len(); // entry 0 is the caller's own; one for the site's scopes
            syms += e.syms.len();
            msgs += e.msgs.len();
        }
        let ni = grown(self.ni);
        o.insts.reserve(ni);
        o.locs.reserve(ni);
        o.inl.reserve(ni);
        o.blocks.reserve(grown(self.nb));
        if c.counts.len() == c.blocks.len() && c.counts.len() != 0 {
            o.counts.reserve(grown(self.nb));
        }
        o.params.reserve(grown(self.np));
        o.pool.reserve(grown(pool as u32));
        o.words.reserve(words);
        o.slots.reserve(slots);
        o.lines.reserve(lines);
        o.syms.reserve(syms);
        o.msgs.reserve(msgs);
    }

    // The new value of caller value `v`.
    const fn cval(self: &Self, v: Value) Value {
        if v == VNONE || (v & VPARAM) != 0 {
            return v;
        }
        return self.cmap[(v & ~VFLAG) as usize] | v & VFLAG;
    }

    @noinline
    const fn cedge(self: &mut Self, o: &mut Body, e: u32) {
        if !self.done[e as usize] {
            self.done[e as usize] = true;
            o.pool[e as usize] = self.cbmap[o.pool[e as usize] as usize];
            for q in 0..o.pool[e as usize + 1] {
                self.cpool(o, e + 2 + q);
            }
        }
    }

    // Caller instruction `t` with its values, blocks and pool lists in the new numbering.
    @always_inline
    const fn caller_inst(self: &mut Self, c: &Body, t0: Inst, o: &mut Body) Inst {
        let mut t = t0;
        let m = lv::op_use_mask(t.op);
        if (m & lv::U_A) != 0 {
            t.a = self.cval(t.a);
        }
        if (m & lv::U_B) != 0 {
            t.b = self.cval(t.b);
        }
        if (m & lv::U_C) != 0 {
            t.c = self.cval(t.c);
        }
        if unlikely((m & (lv::U_POOL | lv::U_EDGE)) != 0) {
            self.caller_inst_pool_edge(c, m, t, o);
        }
        return t;
    }

    @noinline
    const fn caller_inst_pool_edge(self: &mut Self, c: &Body, m: u8, t: Inst, o: &mut Body) {
        if (m & lv::U_POOL) != 0 {
            if t.op == O_CALL || t.op == O_CALLIND {
                for q in 0..t.aux as u32 {
                    self.cpool(o, t.c + q);
                }
            } else {
                for q in 0..t.b {
                    self.cpool(o, t.a + q);
                }
            }
        }
        if (m & lv::U_EDGE) != 0 {
            if t.op == O_JMP {
                self.cedge(o, t.a);
            } else if t.op == O_BR {
                self.cedge(o, t.b);
                self.cedge(o, t.c);
            } else if t.op == O_SWITCH {
                for q in 0..t.aux as u32 + 1 {
                    self.cedge(o, c.pool[(t.c + q) as usize]);
                }
            }
        }
    }

    const fn cpool(self: &mut Self, o: &mut Body, at: u32) {
        if !self.done[at as usize] {
            self.done[at as usize] = true;
            o.pool[at as usize] = self.cval(o.pool[at as usize]);
        }
    }

    // Whether instruction `i` in entry block 0 of `c` is reached unconditionally on every call:
    // no earlier instruction in block 0 may trap, call, or diverge.
    const fn entry_reaches(c: &Body, i: u32) bool {
        let b0 = c.blocks[0];
        for j in b0.start..i {
            let op = c.insts[j as usize].op;
            if op == O_CALL || op == O_CALLIND || op == O_ASM || op == O_SYS || op == O_UNREACHABLE || op == O_SDIV || op == O_SREM || op == O_UDIV || op == O_UREM {
                return false;
            }
        }
        return true;
    }

    // Whether raw caller value `v` in `c` is an entry parameter of `c`.
    const fn is_entry_param(c: &Body, v: Value) bool {
        if (v & VPARAM) == 0 || (v & VFLAG) != 0 || c.blocks.len() == 0 {
            return false;
        }
        let c0 = c.blocks[0];
        let p = v & ~VPARAM;
        return p >= c0.param_start && p < c0.param_start + c0.param_len as u32;
    }

    // Count (when `emit == false`) or emit (when `emit == true`) zero-cost `O_ASSUME` instructions
    // right before an inlined call's jump so proved callee `ranges`/`rels` survive inlining at
    // non-entry sites and on non-entry-param arguments (slice lengths, struct fields, captures).
    fn site_assumes(c: &Body, e: &Body, k: usize, i: u32, t: Inst, args: []Value, o: Option<&mut Body>) u32 {
        if c.ct || e.ct || e.ranges.len() == 0 && e.rels.len() == 0 || e.blocks.len() == 0 {
            return 0;
        }
        let na = t.aux as u32;
        let e0 = e.blocks[0];
        let at_entry = k == 0 && Inliner::entry_reaches(c, i);
        let loc = c.locs[i as usize];
        let inl_s = site_of(c, i, false);
        let mut nfacts: u32 = 0;
        let mut ninsts: u32 = 0;
        let mut ob = o;
        for r in 0..e.ranges.len() / 3 {
            if nfacts >= 4 {
                break;
            }
            let head = e.ranges[3 * r];
            if head >> 1 == RET_RANGE_PARAM {
                continue;
            }
            let q = (head >> 1) as u32;
            if q >= na || q >= e0.param_len as u32 {
                continue;
            }
            let raw_a = c.pool[(t.c + q) as usize];
            if raw_a == VNONE || (raw_a & VFLAG) != 0 || int_bits(c, raw_a).is_some() {
                continue;
            }
            if at_entry && Inliner::is_entry_param(c, raw_a) {
                continue;
            }
            let ty = e.params[(e0.param_start + q) as usize];
            if ty != T_I8 && ty != T_I16 && ty != T_I32 && ty != T_I64 {
                continue;
            }
            let w = type_bits(ty, 8);
            let um = mask_of(w);
            let sg = (head & 1) != 0;
            let lo = e.ranges[3 * r + 1];
            let hi = e.ranges[3 * r + 2];
            let need_lo = if sg {
                let smin = if w >= 64 {
                    i64::MIN
                } else {
                    -(1i64 << w - 1)
                };
                lo as i64 > smin
            } else {
                (lo & um) > 0
            };
            let need_hi = if sg {
                let smax = if w >= 64 {
                    i64::MAX
                } else {
                    (1i64 << w - 1) - 1
                };
                hi as i64 < smax
            } else {
                (hi & um) < um
            };
            if need_lo && nfacts < 4 {
                nfacts += 1;
                ninsts += 3;
                if let Some(out) = &mut ob {
                    let av = args[q as usize];
                    let kv = out.insts.len() as u32;
                    out.insts.push(iconst(ty, lo & um));
                    out.locs.push(loc);
                    out.inl.push(inl_s);
                    let cv = out.insts.len() as u32;
                    out.insts.push(Inst { op: O_ICMP, ty: T_I8, aux: ast::pick(sg, C_SGE, C_UGE), a: av, b: kv, c: 0 });
                    out.locs.push(loc);
                    out.inl.push(inl_s);
                    out.insts.push(Inst { op: O_ASSUME, ty: T_NONE, aux: AK_COND, a: cv, b: VNONE, c: VNONE });
                    out.locs.push(loc);
                    out.inl.push(inl_s);
                }
            }
            if need_hi && nfacts < 4 {
                nfacts += 1;
                ninsts += 3;
                if let Some(out) = &mut ob {
                    let av = args[q as usize];
                    let kv = out.insts.len() as u32;
                    out.insts.push(iconst(ty, hi & um));
                    out.locs.push(loc);
                    out.inl.push(inl_s);
                    let cv = out.insts.len() as u32;
                    out.insts.push(Inst { op: O_ICMP, ty: T_I8, aux: ast::pick(sg, C_SLE, C_ULE), a: av, b: kv, c: 0 });
                    out.locs.push(loc);
                    out.inl.push(inl_s);
                    out.insts.push(Inst { op: O_ASSUME, ty: T_NONE, aux: AK_COND, a: cv, b: VNONE, c: VNONE });
                    out.locs.push(loc);
                    out.inl.push(inl_s);
                }
            }
        }
        for r in 0..e.rels.len() {
            if nfacts >= 4 {
                break;
            }
            let rec = e.rels[r];
            let q1 = (rec >> 36 & 0xFFFFFF) as u32;
            let q2 = (rec >> 12 & 0xFFFFFF) as u32;
            if q1 as u64 == REL_RET_PARAM || q2 as u64 == REL_RET_PARAM || q1 >= na || q2 >= na || q1 >= e0.param_len as u32 || q2 >= e0.param_len as u32 {
                continue;
            }
            let raw1 = c.pool[(t.c + q1) as usize];
            let raw2 = c.pool[(t.c + q2) as usize];
            if raw1 == VNONE || raw2 == VNONE || raw1 == raw2 || (raw1 & VFLAG) != 0 || (raw2 & VFLAG) != 0 {
                continue;
            }
            if at_entry && Inliner::is_entry_param(c, raw1) && Inliner::is_entry_param(c, raw2) {
                continue;
            }
            let sg = (rec >> 8 & 1) != 0;
            let op = rec & 0xFF;
            let cc: u16 = if op == REL_EQ {
                C_EQ
            } else if op == REL_LT {
                ast::pick(sg, C_SLT, C_ULT)
            } else if op == REL_LE {
                ast::pick(sg, C_SLE, C_ULE)
            } else {
                continue;
            };
            nfacts += 1;
            ninsts += 2;
            if let Some(out) = &mut ob {
                let cv = out.insts.len() as u32;
                out.insts.push(Inst { op: O_ICMP, ty: T_I8, aux: cc, a: args[q1 as usize], b: args[q2 as usize], c: 0 });
                out.locs.push(loc);
                out.inl.push(inl_s);
                out.insts.push(Inst { op: O_ASSUME, ty: T_NONE, aux: AK_COND, a: cv, b: VNONE, c: VNONE });
                out.locs.push(loc);
                out.inl.push(inl_s);
            }
        }
        return ninsts;
    }

    @noinline
    fn emit_site_assumes(c: &Body, e: &Body, k: usize, i: u32, t: Inst, args: &Vector<Value>, o: &mut Body) {
        let _ = Inliner::site_assumes(c, e, k, i, t, args.as_slice(), Some(o));
    }

    // Transfer callee `e`'s `bools` and `ranges` for parameters passed directly from caller `c`'s entry
    // parameters at an unconditional entry-block call site.
    @noinline
    fn merge_facts(c: &Body, e: &Body, args: &Vector<Value>, o: &mut Body) {
        if e.bools == 0 && e.ranges.len() == 0 && e.rels.len() == 0 && e.field_ranges.len() == 0 && e.field_rels.len() == 0 {
            return;
        }
        let c0 = c.blocks[0];
        let na = args.len() as u32;
        if e.bools != 0 {
            for q in 0..na.min(64) {
                if (e.bools >> q as u64 & 1) == 0 {
                    continue;
                }
                let a = args[q as usize];
                if (a & VPARAM) != 0 && (a & VFLAG) == 0 {
                    let p = a & ~VPARAM;
                    if p >= c0.param_start && p < c0.param_start + c0.param_len as u32 {
                        let cp = p - c0.param_start;
                        if cp < 64 {
                            o.bools |= 1u64 << cp as u64;
                        }
                    }
                }
            }
        }
        for r in 0..e.ranges.len() / 3 {
            let head = e.ranges[3 * r];
            if head >> 1 == RET_RANGE_PARAM {
                continue;
            }
            let q = (head >> 1) as u32;
            if q >= na {
                continue;
            }
            let a = args[q as usize];
            if (a & VPARAM) == 0 || (a & VFLAG) != 0 {
                continue;
            }
            let p = a & ~VPARAM;
            if p < c0.param_start || p >= c0.param_start + c0.param_len as u32 {
                continue;
            }
            let cp = (p - c0.param_start) as u64;
            let sg = (head & 1) != 0;
            let lo = e.ranges[3 * r + 1];
            let hi = e.ranges[3 * r + 2];
            let mut merged = false;
            for x in 0..o.ranges.len() / 3 {
                if o.ranges[3 * x] >> 1 == cp {
                    if (o.ranges[3 * x] & 1) == (head & 1) {
                        let ol = o.ranges[3 * x + 1];
                        let oh = o.ranges[3 * x + 2];
                        let nl = if sg {
                            ast::pick(ol as i64 < lo as i64, lo, ol)
                        } else {
                            ast::pick(ol < lo, lo, ol)
                        };
                        let nh = if sg {
                            ast::pick(hi as i64 < oh as i64, hi, oh)
                        } else {
                            ast::pick(hi < oh, hi, oh)
                        };
                        let ok = if sg {
                            nl as i64 <= nh as i64
                        } else {
                            nl <= nh
                        };
                        if ok {
                            o.ranges[3 * x + 1] = nl;
                            o.ranges[3 * x + 2] = nh;
                        }
                    }
                    merged = true;
                    break;
                }
            }
            if !merged {
                o.ranges.push(cp << 1 | head & 1);
                o.ranges.push(lo);
                o.ranges.push(hi);
            }
        }
        for r in 0..e.rels.len() {
            let rec = e.rels[r];
            let q1 = (rec >> 36 & 0xFFFFFF) as u32;
            let q2 = (rec >> 12 & 0xFFFFFF) as u32;
            if q1 as u64 == REL_RET_PARAM || q2 as u64 == REL_RET_PARAM || q1 >= na || q2 >= na {
                continue;
            }
            let a1 = args[q1 as usize];
            let a2 = args[q2 as usize];
            if (a1 & VPARAM) == 0 || (a1 & VFLAG) != 0 || (a2 & VPARAM) == 0 || (a2 & VFLAG) != 0 {
                continue;
            }
            let p1 = a1 & ~VPARAM;
            let p2 = a2 & ~VPARAM;
            if p1 < c0.param_start || p1 >= c0.param_start + c0.param_len as u32 || p2 < c0.param_start || p2 >= c0.param_start + c0.param_len as u32 {
                continue;
            }
            let cp1 = (p1 - c0.param_start) as u64;
            let cp2 = (p2 - c0.param_start) as u64;
            if cp1 != cp2 && cp1 < 0xFFFFFF && cp2 < 0xFFFFFF {
                let nrec = cp1 << 36 | cp2 << 12 | rec & 0xFFF;
                let mut dup = false;
                for x in 0..o.rels.len() {
                    if o.rels[x] == nrec {
                        dup = true;
                        break;
                    }
                }
                if !dup {
                    o.rels.push(nrec);
                }
            }
        }
        for r in 0..e.field_ranges.len() / 3 {
            let head = e.field_ranges[3 * r];
            let q = (head >> 40) as u32;
            if q >= na {
                continue;
            }
            let a = args[q as usize];
            if (a & VPARAM) == 0 || (a & VFLAG) != 0 {
                continue;
            }
            let p = a & ~VPARAM;
            if p < c0.param_start || p >= c0.param_start + c0.param_len as u32 {
                continue;
            }
            let cp = (p - c0.param_start) as u64;
            let nhead = cp << 40 | head & 0xFFFFFFFFFFu64;
            let lo = e.field_ranges[3 * r + 1];
            let hi = e.field_ranges[3 * r + 2];
            let mut dup = false;
            for x in 0..o.field_ranges.len() / 3 {
                if o.field_ranges[3 * x] == nhead && o.field_ranges[3 * x + 1] == lo && o.field_ranges[3 * x + 2] == hi {
                    dup = true;
                    break;
                }
            }
            if !dup {
                o.field_ranges.push(nhead);
                o.field_ranges.push(lo);
                o.field_ranges.push(hi);
            }
        }
        for r in 0..e.field_rels.len() / 2 {
            let w0 = e.field_rels[2 * r];
            let w1 = e.field_rels[2 * r + 1];
            let f1 = (w0 & FREL_IS_FIELD) != 0;
            let f2 = (w1 & FREL_IS_FIELD) != 0;
            let q1 = (w0 >> FREL_K_SHIFT & FREL_K_MASK) as u32;
            let q2 = (w1 >> FREL_K_SHIFT & FREL_K_MASK) as u32;
            if !f1 && q1 == FREL_RET || !f2 && q2 == FREL_RET || q1 >= na || q2 >= na {
                continue;
            }
            let a1 = args[q1 as usize];
            let a2 = args[q2 as usize];
            if (a1 & VPARAM) == 0 || (a1 & VFLAG) != 0 || (a2 & VPARAM) == 0 || (a2 & VFLAG) != 0 {
                continue;
            }
            let p1 = a1 & ~VPARAM;
            let p2 = a2 & ~VPARAM;
            if p1 < c0.param_start || p1 >= c0.param_start + c0.param_len as u32 || p2 < c0.param_start || p2 >= c0.param_start + c0.param_len as u32 {
                continue;
            }
            let cp1 = (p1 - c0.param_start) as u64;
            let cp2 = (p2 - c0.param_start) as u64;
            if cp1 < FREL_K_MASK && cp2 < FREL_K_MASK {
                let nw0 = w0 & ~(FREL_K_MASK << FREL_K_SHIFT) | cp1 << FREL_K_SHIFT;
                let nw1 = w1 & ~(FREL_K_MASK << FREL_K_SHIFT) | cp2 << FREL_K_SHIFT;
                let mut dup = false;
                for x in 0..o.field_rels.len() / 2 {
                    if o.field_rels[2 * x] == nw0 && o.field_rels[2 * x + 1] == nw1 {
                        dup = true;
                        break;
                    }
                }
                if !dup {
                    o.field_rels.push(nw0);
                    o.field_rels.push(nw1);
                }
            }
        }
    }

    // Whether caller `c` already attaches any `Scope` to inlined site `site`.
    const fn site_has_scope(c: &Body, site: u32) bool {
        for x in 0..c.scopes.len() {
            if c.scopes[x].site == site {
                return true;
            }
        }
        return false;
    }

    // Whether callee `e` has an exclusive reference or view parameter (`REF_NOALIAS`; plain by-value
    // aggregate copies already arrive in private caller slots and need no inline scope).
    const fn exclusive(e: &Body) bool {
        let np = e.pool[e.sig as usize];
        for k in 0..e.refs.len() {
            let r = e.refs[k];
            if (r & REF_NOALIAS) != 0 && ((r & REF_INNER) != 0 || k as u32 >= np || (e.pool[e.sig as usize + 3 + k] & AGG) == 0) {
                return true;
            }
        }
        return false;
    }

    // The scopes of callee `e`'s exclusive parameters and their `@owned` pointer fields in its copy for
    // site `s` at `lines` entry `site`: a reference's root is the copy's parameter; a view's (`REF_INNER`)
    // are the copies of the loads of its element pointer, when the callee reads the parameter only as
    // loads' address; an `@owned` field's are its pointer loads when the parameter does not escape and
    // the field is not overwritten in `e`.
    @noinline
    fn scopes(e: &Body, s: &Site, site: u32, o: &mut Body) {
        if e.refs.len() == 0 && e.owned.len() == 0 {
            return;
        }
        let e0 = e.blocks[0];
        let np = e.pool[e.sig as usize];
        for k in 0..e.refs.len() as u32 {
            let r = e.refs[k as usize];
            if (r & REF_NOALIAS) == 0 || k >= e0.param_len as u32 {
                continue;
            }
            if (r & REF_INNER) == 0 && k < np && (e.pool[e.sig as usize + 3 + k as usize] & AGG) != 0 {
                continue;
            }
            let p = VPARAM | e0.param_start + k;
            if (r & REF_INNER) == 0 {
                o.scopes.push(Scope { site: site, group: k, root: VPARAM | s.pbase + e0.param_start + k });
                continue;
            }
            if !Inliner::loads_only(e, p) {
                continue;
            }
            for x in 0..e.insts.len() as u32 {
                let t = e.insts[x as usize];
                if t.op == O_LOAD && t.a == p && t.c == 0 && t.ty == T_PTR {
                    o.scopes.push(Scope { site: site, group: k, root: s.vbase + x });
                }
            }
        }
        if e.owned.len() != 0 {
            Inliner::scopes_owned(e, s, site, o);
        }
    }

    @noinline
    fn scopes_owned(e: &Body, s: &Site, site: u32, o: &mut Body) {
        let e0 = e.blocks[0];
        // Preserve `@owned` fields of exclusive non-view parameters when `e` uses the parameter only for
        // loads/stores/ptradd/icmp (no escape) and never overwrites the `@owned` field.
        let mut loads = Vector::<u32>::new();
        let insts = e.insts.as_slice();
        let pool = e.pool.as_slice();
        for oi in 0..e.owned.len() as u32 {
            let k = (e.owned[oi as usize] >> 32) as u32;
            let off = e.owned[oi as usize] as u32;
            if k >= e.refs.len() as u32 || k >= e0.param_len as u32 || (e.refs[k as usize] & (REF_NOALIAS | REF_INNER)) != REF_NOALIAS {
                continue;
            }
            let p = VPARAM | e0.param_start + k;
            let mut safe = true;
            let mut blk = NONE;
            loads.truncate(0);
            for bk in 0..e.blocks.len() as u32 {
                let b = e.blocks[bk as usize];
                for x in b.start..b.start + b.len {
                    let t = insts[x as usize];
                    let m = lv::op_use_mask(t.op);
                    if (m & (lv::U_POOL | lv::U_EDGE)) == 0 {
                        let hit_a = (m & lv::U_A) != 0 && t.a == p;
                        let hit_b = (m & lv::U_B) != 0 && t.b == p;
                        let hit_c = (m & lv::U_C) != 0 && t.c == p;
                        if !hit_a && !hit_b && !hit_c {
                            continue;
                        }
                        if t.op == O_LOAD && hit_a && !hit_b && !hit_c {
                            if t.ty == T_PTR && t.c == off {
                                if blk == NONE {
                                    blk = bk;
                                } else if blk != bk {
                                    safe = false;
                                }
                                loads.push(x);
                            } else if (t.c as i32) as i64 < off as i64 + 8 && off as i64 < (t.c as i32) as i64 + type_bytes(
                                t.ty,
                                8,
                            ) as i64 {
                                safe = false;
                            }
                        } else if t.op == O_STORE && hit_a && !hit_b && !hit_c {
                            let n = type_bytes(e.type_of(t.b), 8) as i64;
                            if (t.c as i32) as i64 < off as i64 + 8 && off as i64 < (t.c as i32) as i64 + n {
                                safe = false;
                            }
                        } else if t.op != O_ICMP {
                            safe = false;
                        }
                        if !safe {
                            break;
                        }
                        continue;
                    }
                    // No `O_LOAD`, `O_STORE`, or `O_ICMP` has `U_POOL` or `U_EDGE`, so any hit escapes `p`.
                    if (m & lv::U_A) != 0 && t.a == p || (m & lv::U_B) != 0 && t.b == p || (m & lv::U_C) != 0 && t.c == p {
                        safe = false;
                        break;
                    }
                    if (m & lv::U_POOL) != 0 {
                        let (ps, pn) = if t.op == O_CALL || t.op == O_CALLIND {
                            (t.c as usize, t.aux as usize)
                        } else {
                            (t.a as usize, t.b as usize)
                        };
                        for q in ps..ps + pn {
                            if pool[q] == p {
                                safe = false;
                                break;
                            }
                        }
                        if !safe {
                            break;
                        }
                    }
                    if (m & lv::U_EDGE) != 0 {
                        let nec = edge_count(t);
                        for ei in 0..nec {
                            let ed = edge_of(e, t, ei);
                            let na = e.edge_nargs(ed) as usize;
                            let es = ed as usize + 2;
                            for q in es..es + na {
                                if pool[q] == p {
                                    safe = false;
                                    break;
                                }
                            }
                            if !safe {
                                break;
                            }
                        }
                        if !safe {
                            break;
                        }
                    }
                }
                if !safe {
                    break;
                }
            }
            if safe && loads.len() != 0 {
                let grp = e0.param_len as u32 + oi;
                for j in 0..loads.len() {
                    o.scopes.push(Scope { site: site, group: grp, root: s.vbase + loads[j] });
                }
            }
        }
    }

    // Whether body `e` uses value `p` only as a load's address.
    fn loads_only(e: &Body, p: Value) bool {
        let mut uses = Vector::<Value>::new();
        for x in 0..e.insts.len() {
            let t = e.insts[x];
            let m = lv::op_use_mask(t.op);
            if (m & (lv::U_POOL | lv::U_EDGE)) == 0 {
                if (m & lv::U_A) != 0 && t.a == p && t.op != O_LOAD || (m & lv::U_B) != 0 && t.b == p || (m & lv::U_C) != 0 && t.c == p {
                    return false;
                }
                continue;
            }
            lv::uses_edges(e, t, &mut uses);
            for u in 0..uses.len() {
                if uses[u] == p && !(t.op == O_LOAD && u == 0) {
                    return false;
                }
            }
        }
        return true;
    }

    // Copy callee `e` into `o` for site `s` (the call at location `loc`, inlined from the caller's statement
    // at `site`): its tables appended, its blocks and values at the site's bases, each `ret` a jump to
    // the continuation.
    @noinline
    fn copy(self: &mut Self, e: &Body, s: &Site, loc: u32, site: u32, have_counts: bool, ck: u64, o: &mut Body) {
        let bs = Bases {
            pool: o.pool.len() as u32,
            words: o.words.len() as u32,
            slots: o.slots.len() as u32,
            lines: o.lines.len() as u32,
        };
        o.pool.extend_copy(&e.pool);
        o.words.extend_copy(&e.words);
        o.slots.extend_copy(&e.slots);
        // Entry 0, "no location", is the caller's own.
        if e.lines.len() > 1 {
            o.lines.extend_from_slice(e.lines[1..e.lines.len()]);
        }
        o.params.extend_copy(&e.params);
        self.done.resize_default(o.pool.len());
        if e.syms.len() != 0 {
            fill(&mut self.csym, e.syms.len(), 0);
            for q in 0..e.syms.len() {
                self.csym[q] = Inliner::ref_in(&mut self.smap, &mut o.syms, e.syms[q]);
            }
        }
        if e.msgs.len() != 0 {
            fill(&mut self.cmsg, e.msgs.len(), 0);
            for q in 0..e.msgs.len() {
                self.cmsg[q] = Inliner::ref_in(&mut self.mmap, &mut o.msgs, e.msgs[q]);
            }
        }
        let e_have = have_counts && e.counts.len() == e.blocks.len() && e.counts.len() != 0 && e.counts[0] != 0;
        let e0 = if e_have {
            e.counts[0] as u128
        } else {
            1u128
        };
        for k in 0..e.blocks.len() {
            let bk = e.blocks[k];
            let start = o.insts.len() as u32;
            for i in bk.start..bk.start + bk.len {
                let t = self.callee_inst(e.insts[i as usize], s, &bs, o);
                o.insts.push(t);
                let l = e.locs[i as usize];
                o.locs.push(
                    if l == 0 {
                        loc
                    } else {
                        bs.lines + l - 1
                    },
                );
                o.inl.push(site);
            }
            o.blocks.push(
                Block {
                    start: start,
                    len: o.insts.len() as u32 - start,
                    param_start: s.pbase + bk.param_start,
                    param_len: bk.param_len,
                    flags: bk.flags | s.cold,
                },
            );
            if have_counts {
                let cnt = if ck == 0 {
                    0u64
                } else if e_have {
                    let ec = e.counts[k];
                    if ec == 0 {
                        0u64
                    } else {
                        let sc = ck as u128 * ec / e0;
                        if sc == 0 {
                            1u64
                        } else if sc > u64::MAX {
                            u64::MAX
                        } else {
                            sc as u64
                        }
                    }
                } else if (bk.flags & (BLOCK_RARE | BLOCK_UNLIKELY)) != 0 {
                    0u64
                } else {
                    ck
                };
                o.counts.push(cnt);
            }
        }
    }

    // The body number in `syms` of package entry `x` (a symbol or a message), added when new.
    fn ref_in(m: &mut Map<u32, u32>, syms: &mut Vector<u32>, x: u32) u32 {
        let found = switch m.get(&x) {
            Some(k) => *k,
            None => NONE,
        };
        if found != NONE {
            return found;
        }
        syms.push(x);
        m.insert(x, syms.len() as u32 - 1);
        return syms.len() as u32 - 1;
    }

    @noinline
    const fn eedge(self: &mut Self, o: &mut Body, ed: u32, s: Site) {
        if !self.done[ed as usize] {
            self.done[ed as usize] = true;
            o.pool[ed as usize] += s.bbase;
            for q in 0..o.pool[ed as usize + 1] {
                self.epool(o, ed + 2 + q, s);
            }
        }
    }

    // Callee instruction `t0`, copied for site `s` with table bases `bs` into `o`.
    @always_inline
    fn callee_inst(self: &mut Self, t0: Inst, s: &Site, bs: &Bases, o: &mut Body) Inst {
        let mut t = t0;
        if unlikely(t.op == O_RET) {
            // A jump to the continuation, with the result.
            self.args.truncate(0);
            if s.kparam != NONE {
                self.args.push(ev(*s, t.a));
            }
            return Inst { op: O_JMP, ty: T_NONE, aux: 0, a: o.edge(s.kblock, &self.args), b: 0, c: 0 };
        }
        let m = lv::op_use_mask(t.op);
        if (m & lv::U_A) != 0 {
            t.a = ev(*s, t.a);
        }
        if (m & lv::U_B) != 0 {
            t.b = ev(*s, t.b);
        }
        if (m & lv::U_C) != 0 {
            t.c = ev(*s, t.c);
        }
        let f = op_form(t.op);
        if unlikely(
            (m & (lv::U_POOL | lv::U_EDGE)) != 0 || f == F_SYM || f == F_CALL || f == F_SLOT || f == F_WIDE || f == F_PANIC,
        ) {
            return self.callee_inst_extra(t, f, m, s, bs, o);
        }
        return t;
    }

    @noinline
    const fn callee_inst_extra(self: &mut Self, t0: Inst, f: u8, m: u8, s: &Site, bs: &Bases, o: &mut Body) Inst {
        let mut t = t0;
        if f == F_SYM || f == F_CALL {
            t.a = self.csym[t.a as usize];
        } else if f == F_SLOT {
            t.a += bs.slots;
        } else if f == F_WIDE {
            t.a += bs.words;
        } else if f == F_PANIC {
            t.a = self.cmsg[t.a as usize];
        }
        if (m & (lv::U_POOL | lv::U_EDGE)) != 0 {
            if f == F_CALL || f == F_CALLIND {
                t.b += bs.pool;
                t.c += bs.pool;
                self.sig_fix(o, t.b, bs.pool);
                for q in 0..t.aux as u32 {
                    self.epool(o, t.c + q, *s);
                }
            } else if f == F_VOP {
                t.a += bs.pool;
                for q in 0..t.b {
                    self.epool(o, t.a + q, *s);
                }
                if t.c != VNONE {
                    t.c += bs.pool;
                }
            } else if f == F_JMP {
                t.a += bs.pool;
                self.eedge(o, t.a, *s);
            } else if f == F_BR {
                t.b += bs.pool;
                t.c += bs.pool;
                self.eedge(o, t.b, *s);
                self.eedge(o, t.c, *s);
            } else if f == F_SWITCH {
                t.b += bs.words;
                t.c += bs.pool;
                for q in 0..t.aux as u32 + 1 {
                    if !self.done[(t.c + q) as usize] {
                        self.done[(t.c + q) as usize] = true;
                        o.pool[(t.c + q) as usize] += bs.pool;
                    }
                    self.eedge(o, o.pool[(t.c + q) as usize], *s);
                }
            }
        }
        return t;
    }

    const fn epool(self: &mut Self, o: &mut Body, at: u32, s: Site) {
        if !self.done[at as usize] {
            self.done[at as usize] = true;
            o.pool[at as usize] = ev(s, o.pool[at as usize]);
        }
    }

    // A signature record at `sig` of the copy: its aggregate layouts moved by `base`.
    const fn sig_fix(self: &mut Self, o: &mut Body, sig: u32, base: u32) {
        if self.done[sig as usize] {
            return;
        }
        self.done[sig as usize] = true;
        let n = o.pool[sig as usize];
        for q in sig + 2..sig + 3 + n {
            if (o.pool[q as usize] & AGG) != 0 {
                o.pool[q as usize] += base;
            }
        }
    }
}

// The body index of the function direct call `t` of `c` calls (NONE: none defined).
const fn callee_of(pk: &Package, c: &Body, t: Inst) u32 {
    let sy = pk.syms[c.syms[t.a as usize] as usize];
    return ast::pick(sy.kind == SK_FUNC && sy.def != NONE, sy.def, NONE);
}

// The inline site of caller instruction `i` of `c`: the call it came from, 0 for the caller's own; with
// `copy`, that of an instruction inlined from it: its own location when it is the caller's.
const fn site_of(c: &Body, i: u32, copy: bool) u32 {
    let s = if c.inl.len() != 0 {
        c.inl[i as usize]
    } else {
        0u32
    };
    return if copy && s == 0 {
        c.locs[i as usize]
    } else {
        s
    };
}

// Total bytes of the stack slots of body `b`.
const fn slot_bytes(b: &Body) u64 {
    let mut sum: u64 = 0;
    for s in 0..b.slots.len() {
        sum += b.slots[s].size;
    }
    return sum;
}

// The new value of callee value `v` at site `s`.
const fn ev(s: Site, v: Value) Value {
    if v == VNONE {
        return v;
    }
    if (v & VPARAM) != 0 {
        return VPARAM | s.pbase + (v & ~VPARAM);
    }
    return s.vbase + (v & ~VFLAG) | v & VFLAG;
}
