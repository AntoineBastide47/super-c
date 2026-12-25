// The constant-time check: in each `@constant_time` body (`Body.ct`) of the LIR the code generators
// receive, no branch, memory address or variable-time operation depends on a secret. A value is secret
// when it is an `O_SECRET` (a read from inside a `std::crypto::secret::Secret`), a parameter some caller
// passes a secret, or an operand, argument or edge argument of it is, except an `O_PUBLIC` (`declassify`).
// Only a constant-time body reads a secret. A secret passes to a function with a body, which is then
// checked under the same rules with that parameter secret (`Check::masks`, a fixpoint over the calls), or
// to an intrinsic whose instructions the vendor lists as data-independent (`intrin::constant_time`); a
// body returns only the secrets of its parameters, so a secret the program read leaves a constant-time
// body only inside a `Secret`. No body calls a C function
// that takes a `Secret` or takes its address. Then every `O_SECRET` and `O_PUBLIC` of every body is
// replaced by its operand, so the generators see the code the program has without them.
import lir::ir as *;
import lir::verify as lv;
import module::loader as loader;
import utils::errors as diag;
import utils::diag_codes as dc;
import ast::ast as ast;
import ir::core as core;
import target::intrin as intrin;
import target::table as tgt;

/// The rules a secret breaks (`Check::violations`), one message each.
pub(package) const R_BRANCH: u8 = 0;
pub(package) const R_ADDR: u8 = 1;
pub(package) const R_DIV: u8 = 2;
pub(package) const R_FLOAT: u8 = 3;
pub(package) const R_ATOMIC: u8 = 4;
pub(package) const R_VOP: u8 = 5;
pub(package) const R_SYS: u8 = 6;
pub(package) const R_SELECT: u8 = 7;
pub(package) const R_INDIRECT: u8 = 8;
pub(package) const R_CALL: u8 = 9;
pub(package) const R_CALL_SEC: u8 = 10;
pub(package) const R_RET: u8 = 11;
pub(package) const R_OUTSIDE: u8 = 12;
pub(package) const R_ASM: u8 = 13;
pub(package) const R_BIT: u8 = 14;
pub(package) const RULE_COUNT: u8 = 15;

// Per rule, its message (`message`).
const MESSAGES: [str<'static>; 15] = [
    "a branch depends on a secret value",
    "a memory address depends on a secret value",
    "a division or remainder of a secret value: its time depends on the operands",
    "a float operation on a secret value: its time may depend on the operands",
    "an atomic operation on a secret value",
    "a vector operation on a secret value other than an integer cast, a wrapping add, subtract or multiply, a shift by a public count, a fixed lane move or a masked load or store by a public mask: its code may branch on the lanes",
    "a system call with a secret value",
    "a select on a secret condition of a value that is not an integer of at most 64 bits or a pointer: its code may branch",
    "an indirect call with a secret target or argument",
    "a call passes a secret value to a C function that is not an intrinsic of data-independent instructions",
    "a call or the address of a C function that takes a 'Secret'",
    "a function returns a secret value: a secret leaves a function only inside a 'Secret'",
    "a secret is read outside a '@constant_time' function",
    "inline assembly with a secret value",
    "a bit-count operation on a secret value: its code may branch or vary in time on this target",
];

/// The message of rule `r`.
pub(package) const fn message(r: u8) str<'static> {
    return MESSAGES[r as usize];
}

/// Check every body of `pk`, the LIR of `p` (`Check::violations`), and report each violation at its source;
/// then remove the secret marks of every body. Whether no body broke a rule. A package that does not load
/// `std::crypto::secret` holds no secret and no mark.
pub(package) fn run(p: &mut loader::Package, pk: &mut Package) bool {
    if !loaded(p) {
        return true;
    }
    let mut c = Check::new();
    c.masks(pk);
    let mut ok = true;
    for s in 0..pk.syms.len() {
        let sy = pk.syms[s];
        if sy.kind != SK_FUNC || sy.def == NONE {
            continue;
        }
        let mut found = replace(&mut c.found, Vector::<u64>::new());
        found.truncate(0);
        c.violations(pk, sy.def, &mut found);
        if found.len() != 0 && ok {
            ok = false;
            c.map_files(p, pk);
        }
        for q in 0..found.len() {
            c.report(p, pk, s as u32, (found[q] >> 8) as usize, found[q] as u8);
        }
        c.found = found;
    }
    for k in 0..c.errs.len() {
        let m = c.errs_mod[k] as usize;
        let e = c.errs.index_mut(k);
        e.finalize(&p.modules.at(m).source, &p.modules.at(m).file);
        e.log();
    }
    for k in 0..pk.bodies.len() {
        c.strip(pk.bodies.index_mut(k));
    }
    return ok;
}

// The rules body `b` of `pk`, which is not constant-time, breaks: R_OUTSIDE at each read of a secret, and
// R_CALL_SEC at each call or address of a C function that takes a `Secret`.
fn outside(pk: &Package, b: &Body, out: &mut Vector<u64>) {
    for i in 0..b.insts.len() {
        let t = b.insts[i];
        if t.op == O_SECRET {
            out.push(i as u64 << 8 | R_OUTSIDE as u64);
        } else if takes_secret(pk, b, t) {
            out.push(i as u64 << 8 | R_CALL_SEC as u64);
        }
    }
}

// Whether instruction `t` of `b` calls or takes the address of a C function that takes a `Secret`
// (`Sym.sec`), which may read the secret with any operation.
const fn takes_secret(pk: &Package, b: &Body, t: Inst) bool {
    return (t.op == O_CALL || t.op == O_SYMADDR) && pk.syms[b.syms[t.a as usize] as usize].sec;
}

/// Whether package `p` loads `std::crypto::secret`: its LIR may hold secrets, and the check reports at the
/// sources, so the line tables and the source text stay to the end (`driver::emit::syntax_done`).
pub(package) fn loaded(p: &loader::Package) bool {
    return p.find("std::crypto::secret") >= 0;
}

/// The check's tables, reused from body to body.
pub(package) struct Check {
    taint: Vector<bool>, // per instruction, then per block parameter: the value is secret
    own: Vector<bool>, // the same for the secrets the body reads itself (`O_SECRET`), not its parameters'
    slot_taint: Vector<bool>, // per stack slot: the slot holds a secret value
    slot_own: Vector<bool>, // per stack slot: the slot holds an owned secret
    slot_ptr_sec: Vector<bool>, // per stack slot: the slot holds a pointer to secret memory
    slot_ptr_own: Vector<bool>, // per stack slot: the slot holds a pointer to owned secret memory
    ptr_sec: Vector<bool>, // per instruction, then per block parameter: pointer to secret memory
    ptr_own: Vector<bool>, // per instruction, then per block parameter: pointer to owned secret memory
    sp: Vector<u64>, // per body, the parameters (below 64) some caller passes a secret (`masks`)
    sp_ptr: Vector<u64>, // per body, the pointer parameters (below 64) some caller passes pointing to secret memory
    us: Vector<Value>,
    rep: Vector<Value>, // `strip`: per instruction, the value that replaces it
    fmod: Map<u32, u32>, // file id to module
    seen: Set<u64>, // the rule and location of each violation reported
    errs: Vector<diag::Errors>, // one per module with an error, in order of first error
    errs_mod: Vector<u32>,
    found: Vector<u64>, // `violations` of the body `run` checks
}

extend Check {
    pub(package) const fn new() Check {
        return Check {};
    }

    const fn secret(self: &Self, n: usize, v: Value) bool {
        if v == VNONE {
            return false;
        }
        if (v & VPARAM) != 0 {
            return self.taint[n + (v & ~VPARAM) as usize];
        }
        return self.taint[(v & ~VFLAG) as usize];
    }

    const fn owned(self: &Self, n: usize, v: Value) bool {
        if v == VNONE {
            return false;
        }
        if (v & VPARAM) != 0 {
            return self.own[n + (v & ~VPARAM) as usize];
        }
        return self.own[(v & ~VFLAG) as usize];
    }

    const fn ptr_is_sec(self: &Self, n: usize, v: Value) bool {
        if v == VNONE {
            return false;
        }
        if (v & VPARAM) != 0 {
            return self.ptr_sec[n + (v & ~VPARAM) as usize];
        }
        return self.ptr_sec[(v & ~VFLAG) as usize];
    }

    const fn ptr_is_own(self: &Self, n: usize, v: Value) bool {
        if v == VNONE {
            return false;
        }
        if (v & VPARAM) != 0 {
            return self.ptr_own[n + (v & ~VPARAM) as usize];
        }
        return self.ptr_own[(v & ~VFLAG) as usize];
    }

    // Stack slot index that pointer value `v` derives from (`O_SLOTADDR` through `O_PTRADD`/`O_BITCAST`),
    // or NONE when `v` does not trace to a single stack slot.
    const fn ptr_slot(b: &Body, v0: Value) u32 {
        let mut v = v0;
        for _ in 0..32u32 {
            if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
                return NONE;
            }
            let t = b.insts[v as usize];
            if t.op == O_SLOTADDR {
                return t.a;
            }
            if t.op == O_PTRADD || t.op == O_BITCAST {
                v = t.a;
                continue;
            }
            return NONE;
        }
        return NONE;
    }

    // Root SSA index in `[0, n + params.len())` for pointer value `v` through `O_PTRADD`/`O_BITCAST`,
    // or `usize::MAX` if `v == VNONE`.
    const fn ptr_root_idx(b: &Body, n: usize, v0: Value) usize {
        let mut v = v0;
        for _ in 0..32u32 {
            if v == VNONE {
                return usize::MAX;
            }
            if (v & VPARAM) != 0 {
                return n + (v & ~VPARAM) as usize;
            }
            if (v & VFLAG) != 0 {
                return (v & ~VFLAG) as usize;
            }
            let t = b.insts[v as usize];
            if t.op == O_PTRADD || t.op == O_BITCAST {
                v = t.a;
                continue;
            }
            return v as usize;
        }
        return if (v & VPARAM) != 0 {
            n + (v & ~VPARAM) as usize
        } else {
            (v & ~VFLAG) as usize
        };
    }

    // Whether a value instruction `t` of `b` uses (its edges' arguments aside) is secret.
    fn any_secret(self: &mut Self, b: &Body, n: usize, t: Inst) bool {
        lv::uses(b, t, &mut self.us);
        for q in 0..self.us.len() {
            if self.secret(n, self.us[q]) {
                return true;
            }
        }
        return false;
    }

    // Whether a value instruction `t` of `b` uses is a secret the body read itself.
    fn any_owned(self: &mut Self, b: &Body, n: usize, t: Inst) bool {
        lv::uses(b, t, &mut self.us);
        for q in 0..self.us.len() {
            if self.owned(n, self.us[q]) {
                return true;
            }
        }
        return false;
    }

    // The body a call `t` of `b` calls, NONE for a C function or another instruction.
    const fn callee(pk: &Package, b: &Body, t: Inst) u32 {
        if t.op != O_CALL {
            return NONE;
        }
        return pk.syms[b.syms[t.a as usize] as usize].def;
    }

    /// Per body of `pk` (`sp`, `sp_ptr`), the parameters (the first 64) some checked caller passes a secret
    /// (or a pointer to secret memory): each call of a body with a secret argument marks that parameter, and
    /// the callee is then checked with it secret; repeated until no mark changes (each sweep that changes one
    /// marks one more bit).
    pub(package) fn masks(self: &mut Self, pk: &Package) {
        fill(&mut self.sp, pk.bodies.len(), 0);
        fill(&mut self.sp_ptr, pk.bodies.len(), 0);
        let mut changed = true;
        let mut sweeps: usize = 0;
        while changed {
            assert(sweeps <= 128 * pk.bodies.len() + 1, "ct: the secret parameters do not settle");
            sweeps += 1;
            changed = false;
            for k in 0..pk.bodies.len() {
                let b = &pk.bodies[k];
                if !b.ct && self.sp[k] == 0 && self.sp_ptr[k] == 0 {
                    continue;
                }
                self.settle(b, self.sp[k], self.sp_ptr[k]);
                let n = b.insts.len();
                for i in 0..n {
                    let t = b.insts[i];
                    let d = Check::callee(pk, b, t);
                    if d == NONE {
                        continue;
                    }
                    let mut m = self.sp[d as usize];
                    let mut mp = self.sp_ptr[d as usize];
                    for q in 0..(t.aux as u32).min(64) {
                        let av = b.pool[(t.c + q) as usize];
                        if self.secret(n, av) {
                            m |= 1u64 << q as u64;
                        }
                        if self.ptr_is_sec(n, av) {
                            mp |= 1u64 << q as u64;
                        }
                    }
                    if m != self.sp[d as usize] {
                        self.sp.set(d as usize, m);
                        changed = true;
                    }
                    if mp != self.sp_ptr[d as usize] {
                        self.sp_ptr.set(d as usize, mp);
                        changed = true;
                    }
                }
            }
        }
    }

    // The secret values and tainted memory locations of constant-time body `b` (`taint`, `own`,
    // `slot_taint`, `slot_own`, `ptr_sec`, `ptr_own`), its entry's parameters of `mask` secret and
    // `pmask` pointing to secret memory.
    fn settle(self: &mut Self, b: &Body, mask: u64, pmask: u64) {
        let n = b.insts.len();
        let total = n + b.params.len();
        let ns = b.slots.len();
        fill(&mut self.taint, total, false);
        fill(&mut self.own, total, false);
        fill(&mut self.slot_taint, ns, false);
        fill(&mut self.slot_own, ns, false);
        fill(&mut self.slot_ptr_sec, ns, false);
        fill(&mut self.slot_ptr_own, ns, false);
        fill(&mut self.ptr_sec, total, false);
        fill(&mut self.ptr_own, total, false);
        let e = b.blocks[0];
        for q in 0..(e.param_len as u32).min(64) {
            let pidx = (e.param_start + q) as usize;
            if (mask >> q as u64 & 1) != 0 {
                self.taint[n + pidx] = true;
            }
            if (pmask >> q as u64 & 1) != 0 {
                self.ptr_sec[n + pidx] = true;
            }
            if b.ct && (b.sec_params >> q as u64 & 1) != 0 {
                if b.params[pidx] == T_PTR {
                    self.ptr_sec[n + pidx] = true;
                    self.ptr_own[n + pidx] = true;
                } else {
                    self.taint[n + pidx] = true;
                    self.own[n + pidx] = true;
                }
            }
        }
        // Each sweep that changes marks at least one more bit across taint/own/ptr/slot lattices.
        let mut changed = true;
        let mut sweeps: usize = 0;
        let cap = 4 * total + 4 * ns + 1;
        while changed {
            assert(sweeps <= cap, "ct: the secret values do not settle");
            sweeps += 1;
            changed = false;
            for i in 0..n {
                let t = b.insts[i];
                let mut any_s = if !self.taint[i] && t.op != O_SECRET && t.op != O_PUBLIC {
                    self.any_secret(b, n, t)
                } else {
                    false
                };
                let mut any_o = if !self.own[i] && t.op != O_SECRET && t.op != O_PUBLIC {
                    self.any_owned(b, n, t)
                } else {
                    false
                };
                if t.op == O_LOAD {
                    let sl = Check::ptr_slot(b, t.a);
                    if self.ptr_is_sec(n, t.a) || sl != NONE && sl as usize < ns && self.slot_taint[sl as usize] {
                        any_s = true;
                    }
                    if self.ptr_is_own(n, t.a) || sl != NONE && sl as usize < ns && self.slot_own[sl as usize] {
                        any_o = true;
                    }
                }
                let nt = inst_taint_next(t.op, self.taint[i], any_s);
                if nt != self.taint[i] {
                    self.taint[i] = nt;
                    changed = true;
                }
                let no = inst_own_next(t.op, self.own[i], any_o);
                if no != self.own[i] {
                    self.own[i] = no;
                    changed = true;
                }
                // Pointer-to-secret propagation across slot addresses, pointer arithmetic, bitcasts, selects,
                // and pointer loads from slots that hold pointers to secret memory (e.g. slice headers).
                let mut ps = self.ptr_sec[i];
                let mut po = self.ptr_own[i];
                if t.op == O_SLOTADDR && t.a as usize < ns {
                    ps = ps || self.slot_taint[t.a as usize];
                    po = po || self.slot_own[t.a as usize];
                } else if t.op == O_LOAD && t.ty == T_PTR {
                    let sl = Check::ptr_slot(b, t.a);
                    if sl != NONE && sl as usize < ns {
                        ps = ps || self.slot_ptr_sec[sl as usize];
                        po = po || self.slot_ptr_own[sl as usize];
                    }
                } else if t.op == O_PTRADD || t.op == O_BITCAST {
                    ps = ps || self.ptr_is_sec(n, t.a);
                    po = po || self.ptr_is_own(n, t.a);
                } else if t.op == O_SELECT {
                    ps = ps || self.ptr_is_sec(n, t.b) || self.ptr_is_sec(n, t.c);
                    po = po || self.ptr_is_own(n, t.b) || self.ptr_is_own(n, t.c);
                }
                if ps != self.ptr_sec[i] {
                    self.ptr_sec[i] = ps;
                    changed = true;
                }
                if po != self.ptr_own[i] {
                    self.ptr_own[i] = po;
                    changed = true;
                }
                // Propagate secrets written into stack slots or pointer-addressed memory. Storing a public
                // pointer that points to secret memory marks `slot_ptr_sec`, never `slot_taint`, so loading
                // that pointer back preserves pointee taint without tainting the pointer address itself.
                if t.op == O_STORE || t.op == O_MEMSET {
                    if self.secret(n, t.b) {
                        let wo = self.owned(n, t.b);
                        let sl = Check::ptr_slot(b, t.a);
                        if sl != NONE && sl as usize < ns {
                            if !self.slot_taint[sl as usize] {
                                self.slot_taint[sl as usize] = true;
                                changed = true;
                            }
                            if wo && !self.slot_own[sl as usize] {
                                self.slot_own[sl as usize] = true;
                                changed = true;
                            }
                        } else {
                            let r = Check::ptr_root_idx(b, n, t.a);
                            if r < total {
                                if !self.ptr_sec[r] {
                                    self.ptr_sec[r] = true;
                                    changed = true;
                                }
                                if wo && !self.ptr_own[r] {
                                    self.ptr_own[r] = true;
                                    changed = true;
                                }
                            }
                        }
                    } else if t.op == O_STORE && self.ptr_is_sec(n, t.b) {
                        let sl = Check::ptr_slot(b, t.a);
                        if sl != NONE && sl as usize < ns {
                            if !self.slot_ptr_sec[sl as usize] {
                                self.slot_ptr_sec[sl as usize] = true;
                                changed = true;
                            }
                            if self.ptr_is_own(n, t.b) && !self.slot_ptr_own[sl as usize] {
                                self.slot_ptr_own[sl as usize] = true;
                                changed = true;
                            }
                        }
                    }
                } else if t.op == O_MEMCPY {
                    let s_sl = Check::ptr_slot(b, t.b);
                    let src_s = self.ptr_is_sec(n, t.b) || s_sl != NONE && s_sl as usize < ns && self.slot_taint[s_sl as usize];
                    let d_sl = Check::ptr_slot(b, t.a);
                    if src_s {
                        let src_o = self.ptr_is_own(n, t.b) || s_sl != NONE && s_sl as usize < ns && self.slot_own[s_sl as usize];
                        if d_sl != NONE && d_sl as usize < ns {
                            if !self.slot_taint[d_sl as usize] {
                                self.slot_taint[d_sl as usize] = true;
                                changed = true;
                            }
                            if src_o && !self.slot_own[d_sl as usize] {
                                self.slot_own[d_sl as usize] = true;
                                changed = true;
                            }
                        } else {
                            let r = Check::ptr_root_idx(b, n, t.a);
                            if r < total {
                                if !self.ptr_sec[r] {
                                    self.ptr_sec[r] = true;
                                    changed = true;
                                }
                                if src_o && !self.ptr_own[r] {
                                    self.ptr_own[r] = true;
                                    changed = true;
                                }
                            }
                        }
                    }
                    if s_sl != NONE && s_sl as usize < ns && self.slot_ptr_sec[s_sl as usize] && d_sl != NONE && d_sl as usize < ns {
                        if !self.slot_ptr_sec[d_sl as usize] {
                            self.slot_ptr_sec[d_sl as usize] = true;
                            changed = true;
                        }
                        if self.slot_ptr_own[s_sl as usize] && !self.slot_ptr_own[d_sl as usize] {
                            self.slot_ptr_own[d_sl as usize] = true;
                            changed = true;
                        }
                    }
                }
                for e2 in 0..edge_count(t) {
                    let ed = edge_of(b, t, e2);
                    let to = b.blocks[b.edge_target(ed) as usize].param_start as usize;
                    for x in 0..b.edge_nargs(ed) {
                        let a = b.edge_arg(ed, x);
                        let pidx = n + to + x as usize;
                        let pt = edge_taint_next(self.taint[pidx], self.secret(n, a));
                        if pt != self.taint[pidx] {
                            self.taint[pidx] = pt;
                            changed = true;
                        }
                        let po2 = edge_taint_next(self.own[pidx], self.owned(n, a));
                        if po2 != self.own[pidx] {
                            self.own[pidx] = po2;
                            changed = true;
                        }
                        let pps = edge_taint_next(self.ptr_sec[pidx], self.ptr_is_sec(n, a));
                        if pps != self.ptr_sec[pidx] {
                            self.ptr_sec[pidx] = pps;
                            changed = true;
                        }
                        let ppo = edge_taint_next(self.ptr_own[pidx], self.ptr_is_own(n, a));
                        if ppo != self.ptr_own[pidx] {
                            self.ptr_own[pidx] = ppo;
                            changed = true;
                        }
                    }
                }
            }
        }
    }

    /// The rules body `k` of `pk` breaks, appended to `out` in instruction order: `i << 8 | rule` for
    /// instruction `i`. A body that is not constant-time and receives no secret breaks R_OUTSIDE and
    /// R_CALL_SEC alone (`outside`).
    pub(package) fn violations(self: &mut Self, pk: &Package, k: u32, out: &mut Vector<u64>) {
        let b = &pk.bodies[k as usize];
        let mask = if k as usize < self.sp.len() {
            self.sp[k as usize]
        } else {
            0
        };
        let pmask = if k as usize < self.sp_ptr.len() {
            self.sp_ptr[k as usize]
        } else {
            0
        };
        if !b.ct && mask == 0 && pmask == 0 {
            outside(pk, b, out);
            return;
        }
        let n = b.insts.len();
        self.settle(b, mask, pmask);
        for i in 0..n {
            let r = self.rule(pk, b, n, b.insts[i]);
            if r != NONE {
                out.push(i as u64 << 8 | r as u64);
            }
        }
    }

    // The rule instruction `t` of `b` breaks, NONE for none.
    fn rule(self: &mut Self, pk: &Package, b: &Body, n: usize, t: Inst) u32 {
        let op = t.op;
        let f = op_form(op);
        let sec_a = lv::operand_a(f) && self.secret(n, t.a);
        let sec_b = lv::operand_b(f) && self.secret(n, t.b);
        let sec_c = lv::operand_c(f) && self.secret(n, t.c);
        let own_a = op == O_RET && self.owned(n, t.a);
        let takes_sec = takes_secret(pk, b, t);
        let any_sec = if op == O_CALL || op == O_CALLIND || op == O_VOP || op == O_ASM || op == O_SYS || op >= O_SDIV && op <= O_UREM || op == O_FCMP || op >= O_FADD && op <= O_FDIV || op >= O_FPEXT && op <= O_UITOFP || op == O_FMA || op == O_HTOF || op == O_FTOH || op == O_FSQRT || op == O_VCMP || op >= O_ALOAD && op <= O_ACAS {
            self.any_secret(b, n, t)
        } else {
            sec_a || sec_b || sec_c
        };
        let tracked = op == O_CALL && any_sec && self.tracked(pk, b, n, t);
        let intrin_ct = op == O_CALL && any_sec && !tracked && intrin::constant_time(
            pk.isa,
            tgt::isa(tgt::axis_index(pk.isa, true)).const_time,
            pk.spell(pk.syms[b.syms[t.a as usize] as usize].name),
        );
        let pvop = op == O_VOP && self.plain_vop(b, n, t);
        let vcmp_fl = op == O_VCMP && is_vec(b.type_of(t.a)) && is_float(lane_type(b.type_of(t.a)));
        let call_ok = tracked || intrin_ct;
        let narrow = is_int(t.ty) && t.ty != T_I128 || t.ty == T_PTR;
        // On ISAs whose `O_CLZ`/`O_CTZ` lower to secret-dependent branches (e.g. `bsr`/`bsf` zero checks)
        // or are not documented constant-time, reject secret bit counts.
        let bit_ct = tgt::isa(tgt::axis_index(pk.isa, true)).bit_ct;
        return op_rule(op, narrow, b.ct, sec_a, sec_b, sec_c, any_sec, own_a, takes_sec, call_ok, pvop, vcmp_fl, bit_ct);
    }

    // Whether call `t` of `b` calls a body and passes a secret in none of its arguments past the 64th.
    const fn tracked(self: &Self, pk: &Package, b: &Body, n: usize, t: Inst) bool {
        if Check::callee(pk, b, t) == NONE {
            return false;
        }
        for q in 64..t.aux as u32 {
            if self.secret(n, b.pool[(t.c + q) as usize]) {
                return false;
            }
        }
        return true;
    }

    // Whether `vop` `t` of `b` is constant-time on every target: a cast between integer lanes or a bitcast,
    // a wrapping integer add, subtract, multiply or negation, a shift by a public count, or a fixed lane
    // move (a half, a concatenation, a shuffle or swizzle by its constant index list). The plain vector
    // operations are instructions of their own, which the rules take as they take scalars.
    const fn plain_vop(self: &Self, b: &Body, n: usize, t: Inst) bool {
        let code = (t.aux & VOP_CODE) as u32;
        let ints = is_vec(t.ty) && is_int(lane_type(t.ty));
        if code == core::OP_CAST {
            let s = b.type_of(b.pool[t.a as usize]);
            return ints && is_vec(s) && is_int(lane_type(s));
        }
        if code == core::OP_SHL_SCALAR || code == core::OP_SHR_SCALAR {
            return ints && !self.secret(n, b.pool[(t.a + 1) as usize]);
        }
        if code < core::OP_SIMD {
            return false;
        }
        let c = code - core::OP_SIMD;
        if c == core::SIMD_WRAP_ADD as u32 || c == core::SIMD_WRAP_SUB as u32 || c == core::SIMD_WRAP_MUL as u32 || c == core::SIMD_WRAP_NEG as u32 {
            return ints;
        }
        if c == core::SIMD_WRAP_SHL as u32 || c == core::SIMD_WRAP_SHR as u32 {
            return ints && !self.secret(n, b.pool[(t.a + 1) as usize]);
        }
        if c == core::SIMD_BITCAST as u32 || c == core::SIMD_LOW_HALF as u32 || c == core::SIMD_HIGH_HALF as u32 || c == core::SIMD_CONCAT as u32 {
            return true;
        }
        if (c == core::SIMD_LOAD_MASKED_PTR as u32 || c == core::SIMD_STORE_MASKED_PTR as u32) && t.b == 3 {
            // Its code branches on the mask's lanes alone (or sets a predicate from them), and its address
            // is the pointer's: a public mask and pointer keep it constant-time.
            return !self.secret(n, b.pool[t.a as usize]) && !self.secret(n, b.pool[(t.a + 1) as usize]);
        }
        return c == core::SIMD_SHUFFLE as u32 || c == core::SIMD_SWIZZLE as u32;
    }

    // Each file of `pk` that is a module's source, to that module (`offset`).
    fn map_files(self: &mut Self, p: &loader::Package, pk: &Package) {
        let mut by_path = Map::<str, u32>::new();
        for m in 0..p.modules.len() {
            by_path.insert(&p.modules.at(m).file, m as u32);
        }
        for f in 0..pk.files.len() {
            let nm = pk.spell(pk.files[f]);
            if let Some(m) = by_path.get(&nm) {
                self.fmod.insert(f as u32, *m);
            }
        }
    }

    // Report rule `r` at instruction `i` of the body of symbol `s`, once per rule and location; without a
    // location, by the symbol's name.
    fn report(self: &mut Self, p: &loader::Package, pk: &Package, s: u32, i: usize, r: u8) {
        let b = &pk.bodies[pk.syms[s as usize].def as usize];
        let mut li = b.locs[i];
        let site = if b.inl.len() != 0 {
            b.inl[i]
        } else {
            0
        };
        if li == 0 {
            li = site;
        }
        if li == 0 {
            // No location: the body's first one.
            for j in 0..b.locs.len() {
                if b.locs[j] != 0 {
                    li = b.locs[j];
                    break;
                }
            }
        }
        let key = r as u64 << 32 | li as u64;
        if self.seen.contains(&key) {
            return;
        }
        self.seen.insert(key);
        let (m, at) = if li == 0 {
            (NONE, 0u32)
        } else {
            self.offset(p, b.lines[li as usize])
        };
        if m == NONE {
            eprintln("error: {} in '@constant_time' function '{}'", message(r), pk.spell(pk.syms[s as usize].name));
            return;
        }
        let mut k: usize = 0;
        while k < self.errs_mod.len() && self.errs_mod[k] != m {
            k += 1;
        }
        if k == self.errs_mod.len() {
            self.errs.push(diag::Errors::new());
            self.errs_mod.push(m);
        }
        let ix = self.errs.index_mut(k).emit_ordered(dc::NOT_CONSTANT_TIME, 0, at, 1, String::from_str(message(r)));
        if site != 0 && site != li && ix < diag::ERRORS_MAX {
            let l = b.lines[site as usize];
            let (sm, _) = self.offset(p, l);
            let note = if sm == NONE {
                format("in the '@constant_time' function, inlined from its call at line {}", l.line)
            } else {
                format(
                    "in the '@constant_time' function, inlined from its call at {}:{}:{}",
                    p.modules.at(sm as usize).file.as_str(),
                    l.line,
                    l.col,
                )
            };
            self.errs.index_mut(k).note_at(ix, note);
        }
    }

    // The module and byte offset of location `l`; NONE for a file no module has.
    const fn offset(self: &Self, p: &loader::Package, l: Loc) (u32, u32) {
        let m = switch self.fmod.get(&l.file) {
            Some(x) => *x,
            None => NONE,
        };
        if m == NONE || m as usize >= p.lines.len() || l.line == 0 || l.line as usize > p.lines[m as usize].len() {
            return (NONE, 0);
        }
        return (m, p.lines[m as usize][(l.line - 1) as usize] + l.col - 1);
    }

    /// Replace each `O_SECRET` and `O_PUBLIC` of `b` by its operand, then make it a constant nothing reads,
    /// which no generator emits.
    pub(package) fn strip(self: &mut Self, b: &mut Body) {
        let n = b.insts.len();
        let mut any = false;
        for i in 0..n {
            any = any || b.insts[i].op == O_SECRET || b.insts[i].op == O_PUBLIC;
        }
        if !any {
            return;
        }
        self.rep.truncate(0);
        for i in 0..n {
            self.rep.push(i as Value);
        }
        // A mark's operand is defined before it in a dominator, not always at a lower index: chains of
        // marks resolve in at most `n` steps each.
        for i in 0..n {
            let mut v = i as Value;
            let mut steps: usize = 0;
            while (v & (VPARAM | VFLAG)) == 0 && v != VNONE && (b.insts[v as usize].op == O_SECRET || b.insts[v as usize].op == O_PUBLIC) {
                assert(steps < n, "ct: a cycle of secret marks");
                v = b.insts[v as usize].a;
                steps += 1;
            }
            self.rep[i] = v;
        }
        for i in 0..n {
            let t = b.insts[i];
            let f = op_info(t.op).form;
            let mut u = t;
            if lv::operand_a(f) {
                u.a = self.re(t.a);
            }
            if lv::operand_b(f) {
                u.b = self.re(t.b);
            }
            if lv::operand_c(f) {
                u.c = self.re(t.c);
            }
            b.insts[i] = u;
            if f == F_CALL || f == F_CALLIND {
                for q in 0..t.aux as u32 {
                    b.pool[(t.c + q) as usize] = self.re(b.pool[(t.c + q) as usize]);
                }
            } else if f == F_VOP || f == F_ASM {
                for q in 0..t.b {
                    b.pool[(t.a + q) as usize] = self.re(b.pool[(t.a + q) as usize]);
                }
            }
            for e in 0..edge_count(t) {
                let ed = edge_of(b, t, e);
                for x in 0..b.edge_nargs(ed) {
                    b.pool[(ed + 2 + x) as usize] = self.re(b.pool[(ed + 2 + x) as usize]);
                }
            }
        }
        for x in 0..b.scopes.len() {
            b.scopes.index_mut(x).root = self.re(b.scopes[x].root);
        }
        clear_marks(&mut b.insts);
    }

    // The value that replaces value `v` (`strip`).
    const fn re(self: &Self, v: Value) Value {
        if v == VNONE || (v & VPARAM) != 0 {
            return v;
        }
        if (v & VFLAG) != 0 {
            return v;
        }
        return self.rep[v as usize];
    }
}

// Replace every remaining `O_SECRET` and `O_PUBLIC` instruction with a dead `iconst.i8 0`.
const fn clear_marks(insts: &mut Vector<Inst>)
    ensures insts.view().len() == old(insts.view()).len()
    ensures forall i in 0..insts.view().len() { insts.view()[i].op != O_SECRET && insts.view()[i].op != O_PUBLIC }
    ensures forall i in 0..insts.view().len() {
        old(insts.view())[i].op == O_SECRET || old(insts.view())[i].op == O_PUBLIC || insts.view()[i].op == old(insts.view())[i].op
    }
{
    let n = insts.len();
    for i in 0..n
        invariant insts.view().len() == n as int
        invariant forall j in 0..i as int { insts.view()[j].op != O_SECRET && insts.view()[j].op != O_PUBLIC }
        invariant forall j in 0..i as int {
            old(insts.view())[j].op == O_SECRET || old(insts.view())[j].op == O_PUBLIC || insts.view()[j].op == old(insts.view())[j].op
        }
        invariant forall j in i as int..n as int { insts.view()[j].op == old(insts.view())[j].op }
    {
        if insts[i].op == O_SECRET || insts[i].op == O_PUBLIC {
            insts[i] = Inst { op: O_ICONST, ty: T_I8, aux: 0, a: 0, b: 0, c: 0 };
        }
    }
}

// Per-instruction taint transfer in `settle`: `O_SECRET` introduces taint, `O_PUBLIC` introduces none,
// and every other op propagates taint from any secret operand.
const fn inst_taint_next(op: u8, prev: bool, any_u: bool) bool {
    if prev {
        return true;
    }
    if op == O_SECRET {
        return true;
    }
    if op == O_PUBLIC {
        return false;
    }
    return any_u;
}

// Per-instruction body-owned secret transfer in `settle`.
const fn inst_own_next(op: u8, prev: bool, any_u: bool) bool {
    if prev {
        return true;
    }
    if op == O_PUBLIC {
        return false;
    }
    return op == O_SECRET || any_u;
}

// Per-edge-argument taint transfer into a block parameter.
const fn edge_taint_next(prev: bool, arg_sec: bool) bool {
    return prev || arg_sec;
}

// Pure constant-time rule decision for one instruction (`Check::rule`).
// Exhaustively proved across all LIR opcodes and flag combinations by `op_rule_any_sec_complete`
// and `op_rule_operand_positions` below.
const fn op_rule(
    op: u8,
    narrow: bool,
    ct: bool,
    sec_a: bool,
    sec_b: bool,
    sec_c: bool,
    any_sec: bool,
    own_a: bool,
    takes_sec: bool,
    call_ok: bool,
    plain_vop: bool,
    vcmp_fl: bool,
    bit_ct: bool,
) u32 {
    if op == O_BR || op == O_SWITCH {
        return if sec_a {
            R_BRANCH
        } else {
            NONE
        };
    }
    if op == O_LOAD || op == O_STORE || op == O_VASTART || op == O_VAARG || op == O_VAEND {
        return if sec_a {
            R_ADDR
        } else {
            NONE
        };
    }
    if op == O_MEMCPY || op == O_MEMSET {
        let s = sec_a || sec_c || op == O_MEMCPY && sec_b;
        return if s {
            R_ADDR
        } else {
            NONE
        };
    }
    // The generators lower a lane select (`O_VSEL`) to bitwise operations, and a select of an integer
    // of up to 64 bits or of a pointer to a conditional move; another select may branch.
    if op == O_SELECT {
        return if sec_a && !narrow {
            R_SELECT
        } else {
            NONE
        };
    }
    if op == O_SECRET && !ct {
        return R_OUTSIDE;
    }
    // A secret argument goes to a body (checked with that parameter secret; past the 64th, untracked)
    // or to an intrinsic of data-independent instructions, whose result is secret.
    if op == O_CALL && any_sec && !call_ok {
        return R_CALL;
    }
    if takes_sec {
        return R_CALL_SEC;
    }
    if op == O_CALL {
        return NONE;
    }
    // A secret of a parameter returns to the caller, which passed it; one the body read itself would
    // leave it outside a `Secret`.
    if op == O_RET {
        return if own_a {
            R_RET
        } else {
            NONE
        };
    }
    if op == O_PANIC {
        return if sec_b {
            R_CALL
        } else {
            NONE
        };
    }
    let r = if op >= O_SDIV && op <= O_UREM {
        R_DIV as u32
    } else if op == O_FCMP || op >= O_FADD && op <= O_FDIV || op >= O_FPEXT && op <= O_UITOFP || op == O_FMA || op == O_HTOF || op == O_FTOH || op == O_FSQRT || vcmp_fl && op == O_VCMP {
        R_FLOAT as u32
    } else if op >= O_ALOAD && op <= O_ACAS {
        R_ATOMIC as u32
    } else if op == O_VOP && !plain_vop {
        R_VOP as u32
    } else if op == O_SYS {
        R_SYS as u32
    } else if op == O_CALLIND {
        R_INDIRECT as u32
    } else if op == O_ASM {
        R_ASM as u32
    } else if (op == O_CLZ || op == O_CTZ) && !bit_ct {
        R_BIT as u32
    } else {
        return NONE;
    };
    return if any_sec {
        r
    } else {
        NONE
    };
}

// --- Taint-propagation lattice specifications and proofs ---

spec fn taint_le(a: bool, b: bool) bool {
    return !a || b;
}

spec fn taint_join(a: bool, b: bool) bool {
    return a || b;
}

spec fn mask_le(a: u64, b: u64) bool {
    return (a & ~b) == 0;
}

spec fn mask_join(a: u64, b: u64) u64 {
    return a | b;
}

// Pure integer/bitwise/vector-lane ops that are always data-independent on secret operands.
const fn ct_pure_op(op: u8, vcmp_fl: bool, bit_ct: bool) bool {
    return op >= O_ADD && op <= O_MUL || op >= O_AND && op <= O_ICMP || op >= O_FNEG && op <= O_TRUNC || op >= O_BITCAST && op <= O_PTRADD || (op == O_CLZ || op == O_CTZ) && bit_ct || op == O_POPCNT || op >= O_MULHU && op <= O_VUNZIP && !(op == O_VCMP && vcmp_fl) || op >= O_VZIPLO && op <= O_VMULW || op >= O_PUBLIC && op <= O_ASSUME;
}

// Exhaustive rule soundness and completeness across all 93 LIR opcodes and flag combinations.
@prove_exhaustive
lemma op_rule_any_sec_complete(
    op: u8,
    narrow: bool,
    ct: bool,
    own_a: bool,
    takes_sec: bool,
    call_ok: bool,
    plain_vop: bool,
    vcmp_fl: bool,
    bit_ct: bool,
)
    requires op >= 1 && op < OP_COUNT
    requires !takes_sec || op == O_CALL || op == O_SYMADDR
    ensures op_rule_check_all(op, narrow, ct, own_a, takes_sec, call_ok, plain_vop, vcmp_fl, bit_ct)
{}

const fn op_rule_check_all(
    op: u8,
    narrow: bool,
    ct: bool,
    own_a: bool,
    takes_sec: bool,
    call_ok: bool,
    plain_vop: bool,
    vcmp_fl: bool,
    bit_ct: bool,
) bool {
    let sec_a = op == O_BR || op == O_SWITCH || op == O_LOAD || op == O_VASTART || op == O_VAARG || op == O_VAEND || op == O_MEMCPY || op == O_MEMSET || op == O_SELECT;
    let sec_b = op == O_PANIC;
    let r = op_rule(op, narrow, ct, sec_a, sec_b, false, true, own_a, takes_sec, call_ok, plain_vop, vcmp_fl, bit_ct);
    let mut ok = r == NONE || r < RULE_COUNT as u32;
    if op == O_BR || op == O_SWITCH {
        ok = ok && r == R_BRANCH as u32;
    }
    if op == O_LOAD || op == O_VASTART || op == O_VAARG || op == O_VAEND || op == O_MEMCPY || op == O_MEMSET {
        ok = ok && r == R_ADDR as u32;
    }
    if op == O_SELECT && !narrow {
        ok = ok && r == R_SELECT as u32;
    }
    if op == O_SECRET && !ct {
        ok = ok && r == R_OUTSIDE as u32;
    }
    if op == O_CALL && !call_ok {
        ok = ok && r == R_CALL as u32;
    }
    if op == O_RET && own_a {
        ok = ok && r == R_RET as u32;
    }
    if op == O_PANIC {
        ok = ok && r == R_CALL as u32;
    }
    if op >= O_SDIV && op <= O_UREM {
        ok = ok && r == R_DIV as u32;
    }
    if op == O_FCMP || op >= O_FADD && op <= O_FDIV || op >= O_FPEXT && op <= O_UITOFP || op == O_FMA || op == O_HTOF || op == O_FTOH || op == O_FSQRT || op == O_VCMP && vcmp_fl {
        ok = ok && r == R_FLOAT as u32;
    }
    if op >= O_ALOAD && op <= O_ACAS {
        ok = ok && r == R_ATOMIC as u32;
    }
    if op == O_VOP && !plain_vop {
        ok = ok && r == R_VOP as u32;
    }
    if op == O_SYS {
        ok = ok && r == R_SYS as u32;
    }
    if op == O_CALLIND {
        ok = ok && r == R_INDIRECT as u32;
    }
    if op == O_ASM {
        ok = ok && r == R_ASM as u32;
    }
    if (op == O_CLZ || op == O_CTZ) && !bit_ct {
        ok = ok && r == R_BIT as u32;
    }
    let no_val_op = op <= O_SLOTADDR || op == O_FENCE || op == O_RETADDR || op == O_JMP || op == O_UNREACHABLE;
    let cond_ok = op == O_SECRET && ct || op == O_STORE || op == O_SELECT && narrow || op == O_CALL && !takes_sec && call_ok || op == O_RET && !own_a || op == O_VOP && plain_vop;
    if r == NONE && !no_val_op {
        ok = ok && (ct_pure_op(op, vcmp_fl, bit_ct) || cond_ok);
    }
    return ok;
}

// Exhaustive operand-position check for branch, memory, select, and panic rules over all `(sec_a, sec_b, sec_c)`.
@prove_exhaustive
lemma op_rule_operand_positions(op: u8, narrow: bool, sec_a: bool, sec_b: bool, sec_c: bool)
    requires op == O_LOAD || op == O_STORE || op == O_MEMCPY || op == O_MEMSET || op == O_SELECT || op == O_VASTART || op == O_VAARG || op == O_VAEND || op == O_BR || op == O_SWITCH || op == O_PANIC
    ensures op_rule_check_pos(op, narrow, sec_a, sec_b, sec_c)
{}

const fn op_rule_check_pos(op: u8, narrow: bool, sec_a: bool, sec_b: bool, sec_c: bool) bool {
    let any_sec = sec_a || sec_b || sec_c;
    let r = op_rule(op, narrow, true, sec_a, sec_b, sec_c, any_sec, false, false, true, true, false, true);
    let mut ok = r == NONE || r < RULE_COUNT as u32;
    if (op == O_BR || op == O_SWITCH) && sec_a {
        ok = ok && r == R_BRANCH as u32;
    }
    if (op == O_LOAD || op == O_STORE || op == O_VASTART || op == O_VAARG || op == O_VAEND) && sec_a {
        ok = ok && r == R_ADDR as u32;
    }
    if op == O_MEMCPY && (sec_a || sec_b || sec_c) {
        ok = ok && r == R_ADDR as u32;
    }
    if op == O_MEMSET && (sec_a || sec_c) {
        ok = ok && r == R_ADDR as u32;
    }
    if op == O_SELECT && sec_a && !narrow {
        ok = ok && r == R_SELECT as u32;
    }
    if op == O_PANIC && sec_b {
        ok = ok && r == R_CALL as u32;
    }
    return ok;
}

// The boolean taint lattice is a bounded join-semilattice with monotone join.
lemma taint_lattice_laws(a: bool, b: bool, c: bool, d: bool)
    ensures taint_le(a, a)
    ensures !(taint_le(a, b) && taint_le(b, a)) || a == b
    ensures !(taint_le(a, b) && taint_le(b, c)) || taint_le(a, c)
    ensures taint_le(false, a) && taint_le(a, true)
    ensures taint_le(a, taint_join(a, b)) && taint_le(b, taint_join(a, b))
    ensures !(taint_le(a, c) && taint_le(b, c)) || taint_le(taint_join(a, b), c)
    ensures taint_join(a, a) == a
    ensures taint_join(a, b) == taint_join(b, a)
    ensures taint_join(taint_join(a, b), c) == taint_join(a, taint_join(b, c))
    ensures !(taint_le(a, b) && taint_le(c, d)) || taint_le(taint_join(a, c), taint_join(b, d))
{}

// The 64-bit interprocedural parameter-mask lattice (`Check.sp`) is a bounded join-semilattice,
// and setting any tracked parameter bit `q < 64` is inflationary and sets that bit.
lemma mask_lattice_laws(a: u64, b: u64, c: u64, q: u64)
    requires q < 64
    ensures mask_le(a, a)
    ensures !(mask_le(a, b) && mask_le(b, a)) || a == b
    ensures !(mask_le(a, b) && mask_le(b, c)) || mask_le(a, c)
    ensures mask_le(0, a) && mask_le(a, 0xFFFFFFFFFFFFFFFF)
    ensures mask_le(a, mask_join(a, b)) && mask_le(b, mask_join(a, b))
    ensures mask_join(a, a) == a && mask_join(a, b) == mask_join(b, a)
    ensures mask_le(a, mask_join(a, 1u64 << q))
    ensures (mask_join(a, 1u64 << q) >> q & 1) == 1
{}

// Per-instruction and per-edge transfer soundness: monotone, inflationary, preserves `own <= taint`,
// taints `O_SECRET`, propagates across edges, and keeps every non-`O_PUBLIC` op tainted whenever
// any operand is tainted.
lemma inst_taint_transfer_laws(op: u8, t0: bool, t1: bool, u0: bool, u1: bool, o0: bool, ou0: bool)
    ensures taint_le(t0, inst_taint_next(op, t0, u0))
    ensures taint_le(o0, inst_own_next(op, o0, ou0))
    ensures taint_le(t0, edge_taint_next(t0, u0))
    ensures !u0 || edge_taint_next(t0, u0)
    ensures !(taint_le(t0, t1) && taint_le(u0, u1)) || taint_le(
        inst_taint_next(op, t0, u0),
        inst_taint_next(op, t1, u1),
    )
    ensures !(taint_le(t0, t1) && taint_le(u0, u1)) || taint_le(edge_taint_next(t0, u0), edge_taint_next(t1, u1))
    ensures !(taint_le(o0, t0) && taint_le(ou0, u0)) || taint_le(
        inst_own_next(op, o0, ou0),
        inst_taint_next(op, t0, u0),
    )
    ensures !(taint_le(o0, t0) && taint_le(ou0, u0)) || taint_le(edge_taint_next(o0, ou0), edge_taint_next(t0, u0))
    ensures op != O_SECRET || inst_taint_next(op, t0, u0) && inst_own_next(op, o0, ou0)
    ensures op == O_PUBLIC || !u0 || inst_taint_next(op, t0, u0)
    ensures op == O_PUBLIC || !ou0 || inst_own_next(op, o0, ou0)
    ensures op != O_PUBLIC || inst_taint_next(op, false, u0) == false && inst_own_next(op, false, ou0) == false
{}

// Fixpoint termination bound: on a finite lattice of height `cap`, if each changing sweep increases
// the rank by at least 1, at most `cap` changing sweeps occur before a final unchanged sweep.
lemma fixpoint_sweep_bound(sweeps: nat, rank: nat, cap: nat)
    requires rank <= cap && sweeps <= rank
    ensures sweeps <= cap
    ensures sweeps + 1 <= cap + 1
{}
