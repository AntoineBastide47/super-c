// CTFE register bytecode compiler (`bc_compile`), threaded VM dispatch handlers (`vm_*`),
// and bytecode execution entrypoints (`bc_run`, `run`).
import ir::interp::core as *;
import ir::interp::calls as *;
import ir::interp::exec as *;
import std::spec::seq as *;
import ast::ast as *;
import module::loader as loader;
import ir::core as ir;
import ir::ctfe_vm as vm;
import ir::contracts as ir_ct;
import lexer::token_type as *;
import utils::persist as *;

extend Interp {
    pub(package) fn run(self: &mut Self, b: &ir::CoreBody, args: &Vector<IVal>) IVal {
        if self.bc_can_run(b) && bc_has_back_edge(b) {
            let mut prog = self.bc_compile(b, false);
            return self.bc_run(b, &mut prog, args);
        }
        return self.run_interp(b, args);
    }
}

pub(module) const VM_MAX_LOCALS: usize = 250;
const VM_SCRATCH2: u8 = 252;
const VM_SCRATCH0: u8 = 253;
const VM_SCRATCH1: u8 = 254;

const fn bt_fixed_int(b: BuiltinType) bool {
    return bt_signed(b) || bt_unsigned(b);
}

const fn vm_val_to_u64(kind: u8, v: IVal, out: &mut u64) bool {
    if kind == vm::RK_INT {
        if v.kind != IV_INT {
            return false;
        }
        *out = v.i as u64;
        return true;
    }
    if kind == vm::RK_BOOL {
        if v.kind != IV_BOOL {
            return false;
        }
        *out = (v.i != 0) as u64;
        return true;
    }
    if kind == vm::RK_F64 {
        if v.kind != IV_FLOAT {
            return false;
        }
        *out = v.f.to_bits();
        return true;
    }
    if kind == vm::RK_F32 {
        if v.kind != IV_FLOAT {
            return false;
        }
        if v.f != v.f && v.i >> 32 == 1 {
            *out = v.i as u64 & 0xFFFFFFFF;
        } else {
            *out = f32_bits(v.f as f32);
        }
        return true;
    }
    return false;
}

const fn vm_u64_to_val(m: ModuleId, kind: u8, ty: TypeId, raw: u64) IVal {
    if kind == vm::RK_INT {
        return iv_int(m, ty, raw as i64);
    }
    if kind == vm::RK_BOOL {
        return iv_bool(m, ty, raw != 0);
    }
    if kind == vm::RK_F64 {
        return iv_float(m, ty, f64::from_bits(raw));
    }
    if kind == vm::RK_F32 {
        let mut v = iv_float(m, ty, f32_from_bits(raw as u32));
        if v.f != v.f {
            v.i = 1i64 << 32 | (raw & 0xFFFFFFFF) as i64;
        }
        return v;
    }
    return none();
}

// Safety invariant shared by the `vm_*` threaded-VM callbacks below: `bc_run` keeps `Interp`, `CoreBody`,
// `BcProg`, and the 256-slot `regs` array alive across dispatch; `vm_refresh_env` refreshes `vm.env_slots`
// after any fallback that may grow `Interp.objs`.
const fn vm_refresh_env(vm: *mut vm::VmState, interp: &Interp) {
    let env = unsafe (*vm).env;
    if env != 0 {
        unsafe {
            (*vm).env_slots = (*interp.obj_ptr(env)).slots.as_mut_ptr();
        }
    }
}

const fn vm_sync_reg_out(vm: *mut vm::VmState, regs: *mut u64, r: usize) {
    let prog = unsafe &*(*vm).prog;
    if r >= prog.n_locals as usize {
        return;
    }
    let rm = *prog.meta.at(r);
    if rm.kind == vm::RK_BOXED {
        return;
    }
    let b = unsafe &*((*vm).body as *const ir::CoreBody);
    let slots = (unsafe (*vm).env_slots) as *mut IVal;
    unsafe {
        slots[r] = vm_u64_to_val(b.module, rm.kind, rm.ty, regs[r]);
    }
}

const fn vm_sync_reg_in(vm: *mut vm::VmState, regs: *mut u64, r: usize) bool {
    let prog = unsafe &*(*vm).prog;
    if r >= prog.n_locals as usize {
        return true;
    }
    let rm = *prog.meta.at(r);
    if rm.kind == vm::RK_BOXED {
        return true;
    }
    let slots = (unsafe (*vm).env_slots) as *mut IVal;
    let mut u: u64 = 0;
    if !vm_val_to_u64(rm.kind, unsafe slots[r], &mut u) {
        let interp = unsafe &mut *((*vm).ctx as *mut Interp);
        let _ = interp.bail();
        return false;
    }
    unsafe {
        regs[r] = u;
    }
    return true;
}

@cold
fn vm_exec_fb_stmt(vm: *mut vm::VmState, stmt_idx: u32) bool {
    let interp = unsafe &mut *((*vm).ctx as *mut Interp);
    let b = unsafe &*((*vm).body as *const ir::CoreBody);
    let env = unsafe (*vm).env;
    let s = b.stmt(stmt_idx);
    let v = interp.rvalue(b, env, s.rvalue);
    if interp.failed {
        interp.note_unsup(
            b.module,
            s.span,
            b.rvalue(s.rvalue).kind,
            ir::IR_NONE as u8,
            DefId { module: 0, node: NODE_NONE },
        );
        vm_refresh_env(vm, interp);
        return false;
    }
    interp.write_place(b, env, s.place, v);
    vm_refresh_env(vm, interp);
    return !interp.failed;
}

const fn bc_bt_kind(bt: BuiltinType) u8 {
    if bt_fixed_int(bt) {
        return vm::RK_INT;
    }
    if bt == BuiltinType::BT_BOOL {
        return vm::RK_BOOL;
    }
    if bt == BuiltinType::BT_F32 {
        return vm::RK_F32;
    }
    if bt == BuiltinType::BT_F64 {
        return vm::RK_F64;
    }
    return vm::RK_BOXED;
}

@cold
fn vm_idx_get_slow(vm: *mut vm::VmState, regs: *mut u64, dst: usize, dst_kind: u8, idx_r: usize, opid: u32) bool {
    vm_sync_reg_out(vm, regs, idx_r);
    return vm_field_get_slow(vm, regs, dst, dst_kind, opid);
}

@cold
fn vm_idx_set_slow(vm: *mut vm::VmState, regs: *mut u64, idx_r: usize, val_r: usize, val_kind: u8, pid: u32) bool {
    vm_sync_reg_out(vm, regs, idx_r);
    return vm_field_set_slow(vm, regs, val_r, val_kind, pid);
}

@cold
fn vm_field_get_slow(vm: *mut vm::VmState, regs: *mut u64, dst: usize, dst_kind: u8, opid: u32) bool {
    let interp = unsafe &mut *((*vm).ctx as *mut Interp);
    let b = unsafe &*((*vm).body as *const ir::CoreBody);
    let env = unsafe (*vm).env;
    let v = interp.operand(b, env, opid);
    vm_refresh_env(vm, interp);
    if interp.failed {
        return false;
    }
    let mut u: u64 = 0;
    if !vm_val_to_u64(dst_kind, v, &mut u) {
        let _ = interp.bail();
        return false;
    }
    unsafe {
        regs[dst] = u;
    }
    return true;
}

@cold
fn vm_field_set_slow(vm: *mut vm::VmState, regs: *mut u64, val_r: usize, val_kind: u8, pid: u32) bool {
    let interp = unsafe &mut *((*vm).ctx as *mut Interp);
    let b = unsafe &*((*vm).body as *const ir::CoreBody);
    let env = unsafe (*vm).env;
    let v = vm_u64_to_val(b.module, val_kind, b.place(pid).ty, unsafe regs[val_r]);
    interp.write_place(b, env, pid, v);
    vm_refresh_env(vm, interp);
    return !interp.failed;
}

@cold
fn vm_exec_fb_term(vm: *mut vm::VmState, blk: u32, next_blk: &mut u32) u32 {
    let interp = unsafe &mut *((*vm).ctx as *mut Interp);
    let b = unsafe &*((*vm).body as *const ir::CoreBody);
    let env = unsafe (*vm).env;
    let t = b.block(blk).term;
    if t.kind == ir::TM_GOTO || t.kind == ir::TM_DROP {
        *next_blk = t.t0;
        if (*next_blk) as usize >= b.blocks_len() {
            let _ = interp.bail();
            return 2;
        }
        return 0;
    }
    if t.kind == ir::TM_SWITCH {
        let d = interp.operand(b, env, t.a);
        vm_refresh_env(vm, interp);
        if interp.failed || d.kind != IV_INT && d.kind != IV_BOOL {
            let _ = interp.bail();
            interp.note_unsup(b.module, t.span, ir::IR_NONE as u8, t.kind, t.callee);
            return 2;
        }
        let mut target = t.t0;
        for k in 0..t.sw_len {
            let pair = b.switch_pair((t.sw_start + k) as usize);
            if (pair >> 32) as i64 == (d.i & 0xFFFFFFFF) {
                target = (pair & 0xFFFFFFFFu64) as u32;
                break;
            }
        }
        if target as usize >= b.blocks_len() {
            let _ = interp.bail();
            return 2;
        }
        *next_blk = target;
        return 0;
    }
    if t.kind == ir::TM_ASSERT {
        if t.proved == ir::CP_ASSUME {
            *next_blk = t.t0;
            return 0;
        }
        let c = interp.operand(b, env, t.a);
        vm_refresh_env(vm, interp);
        if c.kind != IV_BOOL || c.i == 0 {
            if interp.pa_on && !interp.failed && c.kind == IV_BOOL {
                interp.assert_failed(b, blk, t.span);
            }
            let _ = interp.bail();
            return 2;
        }
        *next_blk = t.t0;
        return 0;
    }
    if t.kind == ir::TM_CALL {
        if !interp.call(b, env, &t) {
            interp.note_unsup(b.module, t.span, ir::IR_NONE as u8, t.kind, t.callee);
            vm_refresh_env(vm, interp);
            return 2;
        }
        vm_refresh_env(vm, interp);
        *next_blk = t.t0;
        return 0;
    }
    if t.kind == ir::TM_RETURN {
        let prog = unsafe &*(*vm).prog;
        interp.rets.truncate(0);
        let slots = (unsafe (*vm).env_slots) as *mut IVal;
        for ri in 0..prog.n_returns {
            interp.rets.push(unsafe slots[ri as usize]);
        }
        return 1;
    }
    let _ = interp.bail();
    interp.note_unsup(b.module, t.span, ir::IR_NONE as u8, t.kind, t.callee);
    return 2;
}

@cold
fn vm_call_direct_fallback(vm: *mut vm::VmState, regs: *mut u64, ci: usize) u32 {
    let interp = unsafe &mut *((*vm).ctx as *mut Interp);
    let b = unsafe &*((*vm).body as *const ir::CoreBody);
    let prog = unsafe &*(*vm).prog;
    let site = *prog.calls.at(ci);
    let mut args = Vector::<IVal>::new();
    switch interp.argpool.pop() {
        Some(v) => {
            args = v;
        },
        None => {},
    }
    args.clear();
    for k in 0..site.argc as usize {
        let raw = unsafe regs[site.args[k] as usize];
        args.push(vm_u64_to_val(b.module, site.arg_kinds[k], site.arg_tys[k], raw));
    }
    let mkey = memo_key(site.fm, site.fnode, &args);
    let mut hv = none();
    if interp.call_memo.find(mkey, site.fm, site.fnode, &args, &mut hv) {
        if interp.reads != null || interp.rd_cap != 0 {
            interp.note_read(site.fm, site.fnode);
        }
        if interp.dyn_rec && interp.cur_item != loader::ITEM_NONE {
            interp.note_body_edge(site.fm, site.fnode);
        }
        interp.argpool.push(args);
        if site.has_dst {
            let mut u: u64 = 0;
            if !vm_val_to_u64(site.dst_kind, hv, &mut u) {
                let _ = interp.bail();
                return 2;
            }
            unsafe {
                regs[site.dst_reg as usize] = u;
            }
        }
        return 0;
    }
    let empty = Vector::<ISub>::new();
    let bidx = interp.body_of(site.fm, site.fnode, &empty, false);
    if bidx < 0 {
        interp.argpool.push(args);
        if site.is_constfn {
            interp.constfn_fail();
        }
        let _ = interp.fail();
        let t = b.block(site.blk).term;
        interp.note_unsup(b.module, t.span, ir::IR_NONE as u8, t.kind, t.callee);
        return 2;
    }
    if interp.nframes >= IT_MAX_FRAMES {
        interp.argpool.push(args);
        interp.it_trap(IT_TRAP_BUDGET_DEPTH, "const-eval call depth exceeded");
        return 2;
    }
    let bb = interp.body_at(bidx);
    let sb0 = interp.subst.len();
    let prev_base = interp.sub_base;
    interp.sub_base = sb0;
    interp.fstack[interp.nframes as usize] = DefId { module: site.fm, node: site.fnode };
    interp.nframes += 1;
    let l0 = interp.lvl;
    let a0 = interp.alog.len();
    interp.lvl = interp.nframes as u8;
    interp.ndepth += 1;
    let r = interp.run_bidx(bidx, unsafe &*bb, &args);
    interp.ndepth -= 1;
    interp.lvl = l0;
    interp.region_close(a0, interp.nframes as u8, l0);
    interp.nframes -= 1;
    interp.sub_base = prev_base;
    interp.subst.truncate(sb0);
    vm_refresh_env(vm, interp);
    if interp.failed {
        interp.argpool.push(args);
        if site.is_constfn {
            interp.constfn_fail();
        } else if interp.trap_kind != IT_TRAP_PANIC && !it_trap_is_ub(interp.trap_kind) {
            interp.trap_in_constfn = false;
        }
        let t = b.block(site.blk).term;
        interp.note_unsup(b.module, t.span, ir::IR_NONE as u8, t.kind, t.callee);
        return 2;
    }
    if args.len() == 0 && !interp.deferred {
        interp.ran0.insert(site.fm as u64 << 32 | site.fnode as u64);
    }
    if r.kind != IV_OBJ && r.kind != IV_PTR && !interp.deferred {
        interp.call_memo.put(mkey, site.fm, site.fnode, &args, r);
    }
    interp.argpool.push(args);
    if site.has_dst {
        let mut u: u64 = 0;
        if !vm_val_to_u64(site.dst_kind, r, &mut u) {
            let _ = interp.bail();
            return 2;
        }
        unsafe {
            regs[site.dst_reg as usize] = u;
        }
    }
    if interp.max_steps <= interp.steps || interp.max_steps - interp.steps < (unsafe (*vm).steps_left) as u32 {
        return 1;
    }
    return 0;
}

// Fast-path VM-to-VM direct call handler invoked by `OP_CALL_DIRECT` for compiled `CallSite` `ci`.
// Enforces `IT_MAX_FRAMES` and step budgets, marshals scalar/inline-ref arguments straight into the callee's
// register file (falling back to `vm_call_direct_fallback` if the callee cannot run as bytecode), and copies
// return registers back to caller destinations.
fn vm_exec_call_direct(vm: *mut vm::VmState, regs: *mut u64, tab: *const vm::OpTab, ci: u32) u32 {
    // Phase 1: resolve/lower callee `BcProg` (falling back to interpreter call if uncompilable) and check depth budget.
    let interp = unsafe &mut *((*vm).ctx as *mut Interp);
    let prog = unsafe &mut *(*vm).prog;
    let mut site = *prog.calls.at(ci as usize);
    if site.bidx == -1 {
        let empty = Vector::<ISub>::new();
        let bidx = interp.body_of(site.fm, site.fnode, &empty, false);
        if bidx < 0 {
            return vm_call_direct_fallback(vm, regs, ci as usize);
        }
        let bb = interp.body_at(bidx);
        let cp = interp.bc_ensure_bidx(bidx, unsafe &*bb);
        let mut ok_direct = cp != null && unsafe (*cp).pure_scalar && unsafe (*cp).n_args == site.argc as u32;
        if ok_direct {
            let cpr = unsafe &*cp;
            for k in 0..site.argc as usize {
                if cpr.meta[cpr.n_returns as usize + k].kind != site.arg_kinds[k] {
                    ok_direct = false;
                }
            }
            if site.has_dst {
                if cpr.n_returns != 1 || cpr.meta[0].kind != site.dst_kind {
                    ok_direct = false;
                }
            } else if cpr.n_returns > 1 {
                ok_direct = false;
            }
        }
        if ok_direct {
            site.bidx = bidx;
            prog.calls.index_mut(ci as usize).bidx = bidx;
        } else {
            site.bidx = -2;
            prog.calls.index_mut(ci as usize).bidx = -2;
            return vm_call_direct_fallback(vm, regs, ci as usize);
        }
    } else if site.bidx < 0 {
        return vm_call_direct_fallback(vm, regs, ci as usize);
    }
    let bidx = site.bidx;
    if interp.reads != null || interp.rd_cap != 0 {
        interp.note_read(site.fm, site.fnode);
    }
    if interp.dyn_rec && interp.cur_item != loader::ITEM_NONE {
        interp.note_body_edge(site.fm, site.fnode);
    }
    let si = bidx as usize;
    if interp.copy_kept && (interp.body_slot[si] & BODY_KEPT) != 0 {
        let owned = interp.own_kept(interp.body_slot[si] & BODY_MASK);
        interp.body_slot.set(si, owned);
    }
    // Phase 2: initialize callee registers/constants/flat slabs and execute `vm::enter` in step-budget slices.
    let cp = interp.bc_get_bidx(bidx);
    if cp == null {
        return vm_call_direct_fallback(vm, regs, ci as usize);
    }
    let cpr = unsafe &*cp;
    if !cpr.is_leaf || cpr.has_loop {
        return vm_call_direct_fallback(vm, regs, ci as usize);
    }
    if interp.nframes >= IT_MAX_FRAMES {
        interp.it_trap(IT_TRAP_BUDGET_DEPTH, "const-eval call depth exceeded");
        return 2;
    }
    let cb = interp.body_at(bidx);
    let mut cregs: [u64; 64] = [0u64; 64];
    let nret = cpr.n_returns as usize;
    for k in 0..site.argc as usize {
        cregs[nret + k] = unsafe regs[site.args[k] as usize];
    }
    let nl = cpr.n_regs as usize;
    for k in 0..cpr.init_consts.len() {
        cregs[nl + k] = *cpr.init_consts.at(k);
    }
    let sb0 = interp.subst.len();
    let prev_base = interp.sub_base;
    interp.sub_base = sb0;
    interp.fstack[interp.nframes as usize] = DefId { module: site.fm, node: site.fnode };
    interp.nframes += 1;
    interp.ndepth += 1;
    interp.in_run += 1;
    let rem0 = unsafe (*vm).steps_left;
    let base_ip = cpr.code.as_ptr();
    let entry_pc = cpr.blk_pc[(unsafe (*cb).entry) as usize] as usize;
    let mut cvm = vm::VmState {
        ctx: unsafe (*vm).ctx,
        body: cb,
        env: 0,
        env_slots: null,
        consts: cpr.consts.as_ptr(),
        ip_base: base_ip,
        ip_out: base_ip,
        steps_left: rem0,
        aux_u32: 0,
        ref_mask: 0,
        prog: cp,
        fm_refused: unsafe (*vm).fm_refused,
        flat_arrs: [vm::FlatArr { ptr: null, len: 0 }; 4],
        flat_base: [null as *mut u64; 4],
    };
    let mut st = vm::enter(
        &mut cvm,
        unsafe {
            base_ip + entry_pc
        },
        &mut cregs[0],
        tab,
    );
    let mut yielded = false;
    while st == vm::VM_YIELD {
        let used = if !yielded {
            rem0 - cvm.steps_left
        } else {
            vm::VM_SLICE - cvm.steps_left
        } as u32;
        yielded = true;
        interp.steps += used;
        interp.ticks += used;
        if interp.steps > interp.max_steps {
            interp.it_trap(IT_TRAP_BUDGET_STEPS, "const-eval step budget exceeded");
            st = vm::VM_FAIL;
            break;
        }
        if loader::stop_now() {
            interp.it_trap(IT_TRAP_BUDGET_STEPS, "the API request that runs the evaluation stopped it");
            st = vm::VM_FAIL;
            break;
        }
        let rem_budget = interp.max_steps - interp.steps;
        let next_slice = if rem_budget < vm::VM_SLICE as u32 {
            if rem_budget == 0 {
                1
            } else {
                rem_budget as i32
            }
        } else {
            vm::VM_SLICE
        };
        cvm.steps_left = next_slice;
        st = vm::enter(&mut cvm, cvm.ip_out, &mut cregs[0], tab);
        if st != vm::VM_YIELD {
            let tail = (next_slice - cvm.steps_left) as u32;
            interp.steps += tail;
            interp.ticks += tail;
            break;
        }
    }
    if !yielded {
        if st == vm::VM_RET {
            unsafe (*vm).steps_left = cvm.steps_left;
        } else {
            let used = (rem0 - cvm.steps_left) as u32;
            interp.steps += used;
            interp.ticks += used;
        }
    }
    interp.bc_flush_inline_refs(cpr, cvm.ref_mask);
    if st != vm::VM_RET {
        interp.bc_finish_trap(unsafe &*cb, &cvm, st);
    }
    interp.in_run -= 1;
    interp.ndepth -= 1;
    interp.nframes -= 1;
    interp.sub_base = prev_base;
    interp.subst.truncate(sb0);
    if interp.failed {
        if site.is_constfn {
            interp.constfn_fail();
        } else if interp.trap_kind != IT_TRAP_PANIC && !it_trap_is_ub(interp.trap_kind) {
            interp.trap_in_constfn = false;
        }
        let pb = unsafe &*((*vm).body as *const ir::CoreBody);
        let t = pb.block(site.blk).term;
        interp.note_unsup(pb.module, t.span, ir::IR_NONE as u8, t.kind, t.callee);
        return 2;
    }
    if site.argc == 0 && !interp.deferred {
        interp.ran0.insert(site.fm as u64 << 32 | site.fnode as u64);
    }
    if site.has_dst {
        unsafe {
            regs[site.dst_reg as usize] = cregs[0];
        }
    }
    if yielded && (interp.max_steps <= interp.steps || interp.max_steps - interp.steps < (unsafe (*vm).steps_left) as u32) {
        return 1;
    }
    return 0;
}

fn vm_ret_full(vm: *mut vm::VmState, _ip: *const u64, regs: *mut u64, _tab: *const vm::OpTab, _ins: u64) u32 {
    let interp = unsafe &mut *((*vm).ctx as *mut Interp);
    let b = unsafe &*((*vm).body as *const ir::CoreBody);
    let prog = unsafe &*(*vm).prog;
    let slots = (unsafe (*vm).env_slots) as *mut IVal;
    interp.rets.truncate(0);
    for ri in 0..prog.n_returns as usize {
        let rm = *prog.meta.at(ri);
        if rm.kind != vm::RK_BOXED {
            interp.rets.push(vm_u64_to_val(b.module, rm.kind, rm.ty, unsafe regs[ri]));
        } else {
            interp.rets.push(unsafe slots[ri]);
        }
    }
    return vm::VM_RET;
}

fn vm_sync_out(vm: *mut vm::VmState, ip: *const u64, regs: *mut u64, tab: *const vm::OpTab, ins: u64) u32 {
    let sub = (ins >> 6 & 3) as u8;
    let r = (ins >> 8 & 0xFF) as usize;
    if sub == 0 {
        let prog = unsafe &*(*vm).prog;
        let rm = *prog.meta.at(r);
        let b = unsafe &*((*vm).body as *const ir::CoreBody);
        let slots = (unsafe (*vm).env_slots) as *mut IVal;
        unsafe {
            slots[r] = vm_u64_to_val(b.module, rm.kind, rm.ty, regs[r]);
        }
    } else if sub == 1 {
        let val_r = (ins >> 16 & 0xFF) as usize;
        let cnt_r = (ins >> 24 & 0xFF) as usize;
        let n = ins >> 32;
        if unsafe regs[cnt_r] != n {
            return vm::VM_FAIL;
        }
        let ptr = unsafe (*vm).flat_base[r];
        let v = unsafe regs[val_r];
        for i in 0..n as usize {
            unsafe {
                ptr[i] = v;
            }
        }
        unsafe {
            (*vm).flat_arrs[r] = vm::FlatArr { ptr: ptr, len: n };
        }
    } else {
        let n = ins >> 32;
        let ptr = unsafe (*vm).flat_base[r];
        for i in 0..n as usize {
            unsafe {
                ptr[i] = 0;
            }
        }
        unsafe {
            (*vm).flat_arrs[r] = vm::FlatArr { ptr: ptr, len: n };
        }
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn vm_sync_in(vm: *mut vm::VmState, ip: *const u64, regs: *mut u64, tab: *const vm::OpTab, ins: u64) u32 {
    let r = (ins >> 8 & 0xFF) as usize;
    if !vm_sync_reg_in(vm, regs, r) {
        return vm::VM_FAIL;
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn vm_idx_get(vm: *mut vm::VmState, ip: *const u64, regs: *mut u64, tab: *const vm::OpTab, ins: u64) u32 {
    let dst_kind = (ins >> 6 & 3) as u8 + 1;
    let dst = (ins >> 8 & 0xFF) as usize;
    let base = (ins >> 16 & 0xFF) as usize;
    let idx_r = (ins >> 24 & 0xFF) as usize;
    let opid = (ins >> 32) as u32;
    let slots = (unsafe (*vm).env_slots) as *mut IVal;
    let av = unsafe slots[base];
    let mut done = false;
    if av.kind == IV_OBJ {
        let interp = unsafe &*((*vm).ctx as *const Interp);
        let op = interp.obj_ptr(av.i as u32);
        let idx = unsafe regs[idx_r];
        if op != null && unsafe (*op).dead == 0 && unsafe (*op).dn == NODE_NONE && unsafe (*op).uactive < 0 && idx < (unsafe (*op).slots.len()) as u64 {
            let ev = unsafe (*op).slots[idx as usize];
            if dst_kind == vm::RK_INT && ev.kind == IV_INT {
                unsafe {
                    regs[dst] = ev.i as u64;
                }
                done = true;
            } else {
                let mut u: u64 = 0;
                if vm_val_to_u64(dst_kind, ev, &mut u) {
                    unsafe {
                        regs[dst] = u;
                    }
                    done = true;
                }
            }
        }
    }
    if !done && !vm_idx_get_slow(vm, regs, dst, dst_kind, idx_r, opid) {
        return vm::VM_FAIL;
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn vm_idx_set(vm: *mut vm::VmState, ip: *const u64, regs: *mut u64, tab: *const vm::OpTab, ins: u64) u32 {
    let val_kind = (ins >> 6 & 3) as u8 + 1;
    let base = (ins >> 8 & 0xFF) as usize;
    let idx_r = (ins >> 16 & 0xFF) as usize;
    let val_r = (ins >> 24 & 0xFF) as usize;
    let pid = (ins >> 32) as u32;
    let slots = (unsafe (*vm).env_slots) as *mut IVal;
    let av = unsafe slots[base];
    let mut done = false;
    if av.kind == IV_OBJ {
        let interp = unsafe &*((*vm).ctx as *const Interp);
        let op = interp.obj_ptr(av.i as u32);
        let idx = unsafe regs[idx_r];
        if op != null && unsafe (*op).dead == 0 && unsafe (*op).dn == NODE_NONE && unsafe (*op).uactive < 0 && idx < (unsafe (*op).slots.len()) as u64 {
            let b = unsafe &*((*vm).body as *const ir::CoreBody);
            let pty = b.place(pid).ty;
            let iv = if val_kind == vm::RK_INT {
                iv_int(b.module, pty, (unsafe regs[val_r]) as i64)
            } else {
                vm_u64_to_val(b.module, val_kind, pty, unsafe regs[val_r])
            };
            unsafe (*op).slots.set(idx as usize, iv);
            done = true;
        }
    }
    if !done && !vm_idx_set_slow(vm, regs, idx_r, val_r, val_kind, pid) {
        return vm::VM_FAIL;
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn vm_field_get(vm: *mut vm::VmState, ip: *const u64, regs: *mut u64, tab: *const vm::OpTab, ins: u64) u32 {
    let dst_kind = (ins >> 6 & 3) as u8 + 1;
    let dst = (ins >> 8 & 0xFF) as usize;
    let base = (ins >> 16 & 0xFF) as usize;
    let fld = (ins >> 24 & 0xFF) as usize;
    let opid = (ins >> 32) as u32;
    let slots = (unsafe (*vm).env_slots) as *mut IVal;
    let sv = unsafe slots[base];
    let mut done = false;
    if sv.kind == IV_OBJ {
        let interp = unsafe &*((*vm).ctx as *const Interp);
        let op = interp.obj_ptr(sv.i as u32);
        if op != null && unsafe (*op).dead == 0 && unsafe (*op).uactive < 0 && unsafe (*op).is_enum == 0 && fld < unsafe (*op).slots.len() {
            let ev = unsafe (*op).slots[fld];
            if dst_kind == vm::RK_INT && ev.kind == IV_INT {
                unsafe {
                    regs[dst] = ev.i as u64;
                }
                done = true;
            } else {
                let mut u: u64 = 0;
                if vm_val_to_u64(dst_kind, ev, &mut u) {
                    unsafe {
                        regs[dst] = u;
                    }
                    done = true;
                }
            }
        }
    }
    if !done && !vm_field_get_slow(vm, regs, dst, dst_kind, opid) {
        return vm::VM_FAIL;
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn vm_field_set(vm: *mut vm::VmState, ip: *const u64, regs: *mut u64, tab: *const vm::OpTab, ins: u64) u32 {
    let val_kind = (ins >> 6 & 3) as u8 + 1;
    let base = (ins >> 8 & 0xFF) as usize;
    let fld = (ins >> 16 & 0xFF) as usize;
    let val_r = (ins >> 24 & 0xFF) as usize;
    let pid = (ins >> 32) as u32;
    let slots = (unsafe (*vm).env_slots) as *mut IVal;
    let sv = unsafe slots[base];
    let mut done = false;
    if sv.kind == IV_OBJ {
        let interp = unsafe &*((*vm).ctx as *const Interp);
        let op = interp.obj_ptr(sv.i as u32);
        if op != null && unsafe (*op).dead == 0 && unsafe (*op).uactive < 0 && unsafe (*op).is_enum == 0 && fld < unsafe (*op).slots.len() {
            let b = unsafe &*((*vm).body as *const ir::CoreBody);
            let pty = b.place(pid).ty;
            let iv = if val_kind == vm::RK_INT {
                iv_int(b.module, pty, (unsafe regs[val_r]) as i64)
            } else {
                vm_u64_to_val(b.module, val_kind, pty, unsafe regs[val_r])
            };
            unsafe (*op).slots.set(fld, iv);
            done = true;
        }
    }
    if !done && !vm_field_set_slow(vm, regs, val_r, val_kind, pid) {
        return vm::VM_FAIL;
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn vm_fb_stmt(vm: *mut vm::VmState, ip: *const u64, regs: *mut u64, tab: *const vm::OpTab, ins: u64) u32 {
    if !vm_exec_fb_stmt(vm, (ins >> 32) as u32) {
        return vm::VM_FAIL;
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn vm_fb_term(vm: *mut vm::VmState, ip: *const u64, regs: *mut u64, tab: *const vm::OpTab, ins: u64) u32 {
    let sub = (ins >> 6 & 3) as u8;
    let blk = (ins >> 32) as u32;
    let mut next_blk: u32 = 0;
    let rc = vm_exec_fb_term(vm, blk, &mut next_blk);
    if rc == 1 {
        return vm::VM_RET;
    }
    if rc == 2 {
        return vm::VM_FAIL;
    }
    let nip = if sub == 1 {
        unsafe {
            ip + 1
        }
    } else {
        let prog = unsafe &*(*vm).prog;
        unsafe {
            (*vm).ip_base + prog.blk_pc[next_blk as usize] as usize
        }
    };
    let interp = unsafe &*((*vm).ctx as *const Interp);
    if interp.max_steps <= interp.steps || interp.max_steps - interp.steps < (unsafe (*vm).steps_left) as u32 {
        unsafe (*vm).ip_out = nip;
        return vm::VM_YIELD;
    }
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn vm_call_direct(vm: *mut vm::VmState, ip: *const u64, regs: *mut u64, tab: *const vm::OpTab, ins: u64) u32 {
    let rc = vm_exec_call_direct(vm, regs, tab, (ins >> 32) as u32);
    if rc == 2 {
        return vm::VM_FAIL;
    }
    let nip = unsafe {
        ip + 1
    };
    if rc == 1 {
        unsafe (*vm).ip_out = nip;
        return vm::VM_YIELD;
    }
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

pub(module) const fn vm_dispatch_tab() vm::OpTab {
    return vm::make_tab(
        vm_ret_full,
        vm_sync_out,
        vm_sync_in,
        vm_idx_get,
        vm_idx_set,
        vm_field_get,
        vm_field_set,
        vm_fb_stmt,
        vm_fb_term,
        vm_call_direct,
    );
}

fn bc_has_back_edge(b: &ir::CoreBody) bool {
    let nb = b.blocks_len() as u32;
    if nb == 0 || b.entry >= nb {
        return false;
    }
    let mut maybe = false;
    for bi in 0..nb {
        let t = b.block(bi).term;
        if t.kind == ir::TM_GOTO || t.kind == ir::TM_DROP || t.kind == ir::TM_ASSERT || t.kind == ir::TM_CALL {
            if t.t0 < nb && t.t0 <= bi {
                maybe = true;
                break;
            }
        } else if t.kind == ir::TM_SWITCH {
            if t.t0 < nb && t.t0 <= bi {
                maybe = true;
                break;
            }
            for k in 0..t.sw_len {
                let target = (b.switch_pair((t.sw_start + k) as usize) & 0xFFFFFFFFu64) as u32;
                if target < nb && target <= bi {
                    maybe = true;
                    break;
                }
            }
            if maybe {
                break;
            }
        }
    }
    if !maybe {
        return false;
    }
    let mut color = Vector::<u8>::new();
    color.resize_default(nb as usize);
    let mut stack_b = Vector::<u32>::new();
    let mut stack_i = Vector::<u32>::new();
    color.set(b.entry as usize, 1);
    stack_b.push(b.entry);
    stack_i.push(0);
    while stack_b.len() != 0 {
        let top = stack_b.len() - 1;
        let u = stack_b[top];
        let ei = stack_i[top];
        let t = b.block(u).term;
        let mut next: u32 = ir::IR_NONE;
        if t.kind == ir::TM_GOTO || t.kind == ir::TM_DROP || t.kind == ir::TM_ASSERT || t.kind == ir::TM_CALL {
            if ei == 0 {
                stack_i.set(top, 1);
                if t.t0 < nb {
                    next = t.t0;
                }
            }
        } else if t.kind == ir::TM_SWITCH {
            if ei == 0 {
                stack_i.set(top, 1);
                if t.t0 < nb {
                    next = t.t0;
                }
            } else if ei - 1 < t.sw_len {
                stack_i.set(top, ei + 1);
                let target = (b.switch_pair((t.sw_start + ei - 1) as usize) & 0xFFFFFFFFu64) as u32;
                if target < nb {
                    next = target;
                }
            }
        }
        if next == ir::IR_NONE {
            color.set(u as usize, 2);
            let _ = stack_b.pop();
            let _ = stack_i.pop();
            continue;
        }
        let c = color[next as usize];
        if c == 1 {
            return true;
        }
        if c == 0 {
            color.set(next as usize, 1);
            stack_b.push(next);
            stack_i.push(0);
        }
    }
    return false;
}

// Per-function CTFE bytecode unboxing plan: maps scalar-replaceable struct locals (`sroa_base`/`sroa_nf`)
// and up to 4 fixed-size flat arrays (`flat_slot`/`flat_kind`/`flat_bt`/`flat_len`) onto VM register slots.
struct BcUnbox {
    sroa_base: [u8; 256],
    sroa_nf: [u8; 256],
    flat_slot: [i8; 256], // `-1` if not flattened, else `0..4`
    flat_kind: [u8; 4],
    flat_bt: [BuiltinType; 4],
    flat_len: [u32; 4],
}

extend Interp {
    const fn bc_can_run(self: &Self, b: &ir::CoreBody) bool {
        if self.lint_on && self.in_run == 0 {
            return false;
        }
        if b.contracts.len() != 0 {
            return false;
        }
        let nl = b.locals_len();
        if nl == 0 || nl > VM_MAX_LOCALS || b.blocks_len() == 0 {
            return false;
        }
        if self.max_steps <= self.steps || self.max_steps - self.steps < 1024 {
            return false;
        }
        return true;
    }

    const fn bc_get_bidx(self: &mut Self, bidx: i64) *mut vm::BcProg {
        let bi = bidx as usize;
        if bi >= self.bc_idx.len() {
            return null;
        }
        let pi = self.bc_idx[bi];
        if pi < 0 {
            return null;
        }
        return self.bc_progs.index_mut(pi as usize).deref_mut();
    }

    fn bc_ensure_bidx(self: &mut Self, bidx: i64, b: &ir::CoreBody) *mut vm::BcProg {
        let bi = bidx as usize;
        while self.bc_idx.len() <= bi {
            self.bc_idx.push(-1);
        }
        let cur = self.bc_idx[bi];
        if cur >= 0 {
            return self.bc_progs.index_mut(cur as usize).deref_mut();
        }
        if cur == -3 {
            return null;
        }
        if b.contracts.len() != 0 || b.locals_len() == 0 || b.locals_len() > VM_MAX_LOCALS || b.blocks_len() == 0 {
            self.bc_idx.set(bi, -3);
            return null;
        }
        let pi = self.bc_progs.len() as i32;
        self.bc_progs.push(Box::new(self.bc_compile(b, false)));
        self.bc_idx.set(bi, pi);
        return self.bc_progs.index_mut(pi as usize).deref_mut();
    }

    pub(module) fn run_bidx(self: &mut Self, bidx: i64, b: &ir::CoreBody, args: &Vector<IVal>) IVal {
        if !self.bc_can_run(b) {
            return self.run_interp(b, args);
        }
        let bi = bidx as usize;
        while self.bc_idx.len() <= bi {
            self.bc_idx.push(-1);
        }
        let cur = self.bc_idx[bi];
        if cur >= 0 {
            let pp = self.bc_progs.index_mut(cur as usize).deref_mut() as *mut vm::BcProg;
            return self.bc_run(b, pp, args);
        }
        if cur == -2 || cur == -3 {
            return self.run_interp(b, args);
        }
        if !bc_has_back_edge(b) {
            self.bc_idx.set(bi, -2);
            return self.run_interp(b, args);
        }
        let pi = self.bc_progs.len() as i32;
        self.bc_progs.push(Box::new(self.bc_compile(b, false)));
        self.bc_idx.set(bi, pi);
        let pp = self.bc_progs.index_mut(pi as usize).deref_mut() as *mut vm::BcProg;
        return self.bc_run(b, pp, args);
    }

    fn bc_const_reg(prog: &mut vm::BcProg, bits: u64, scratch: u8) u8 {
        let nr = prog.n_regs as usize;
        for i in 0..prog.init_consts.len() {
            if *prog.init_consts.at(i) == bits {
                return (nr + i) as u8;
            }
        }
        if nr + prog.init_consts.len() < VM_SCRATCH2 as usize {
            let reg = (nr + prog.init_consts.len()) as u8;
            prog.init_consts.push(bits);
            return reg;
        }
        let ci = prog.consts.len() as u32;
        prog.consts.push(bits);
        prog.code.push(vm::enc(vm::OP_CONST_POOL, 0, scratch, 0, 0, ci));
        return scratch;
    }

    // Lower a Core IR scalar `OperandId` into a VM register index (`out_reg`) and type metadata (`out_kind`/`out_bt`/`out_ty`).
    // Supports direct scalar locals, SROA struct fields, flat array element loads, and integer/bool/float constants
    // materialized into `scratch` or the constant tail; returns false for boxed/unsupported operands.
    fn bc_scalar_op(
        self: &Self,
        b: &ir::CoreBody,
        prog: &mut vm::BcProg,
        unbox: &BcUnbox,
        opid: ir::OperandId,
        scratch: u8,
        allow_proj: bool,
        out_reg: &mut u8,
        out_kind: &mut u8,
        out_bt: &mut BuiltinType,
        out_ty: &mut TypeId,
    ) bool {
        // Phase 1: handle `OP_COPY`/`OP_MOVE` from scalar locals, SROA fields, and flat array projections.
        let op = b.operand(opid);
        if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
            let pl = b.place(op.data);
            if pl.proj_len == 0 {
                let rm = *prog.meta.at(pl.base as usize);
                if rm.kind == vm::RK_BOXED {
                    return false;
                }
                *out_reg = pl.base as u8;
                *out_kind = rm.kind;
                *out_bt = rm.bt;
                *out_ty = rm.ty;
                return true;
            }
            if pl.proj_len != 1 || b.local(pl.base).storage == ir::LS_STATIC_REF {
                return false;
            }
            let pj = b.proj(pl.proj_start);
            if pj.kind == ir::PJ_FIELD && unbox.sroa_base[pl.base as usize] != 0 {
                let ord = self.bc_struct_field(b, &pl, &pj);
                if ord >= 0 && ord < unbox.sroa_nf[pl.base as usize] as i32 {
                    let freg = unbox.sroa_base[pl.base as usize] + ord as u8;
                    let rm = *prog.meta.at(freg as usize);
                    *out_reg = freg;
                    *out_kind = rm.kind;
                    *out_bt = rm.bt;
                    *out_ty = rm.ty;
                    return true;
                }
                return false;
            }
            if !allow_proj {
                return false;
            }
            let mut bt = BuiltinType::BT_COUNT;
            let kind: u8 = if pl.ty != TYPE_NONE && !self.ref_like(b.module, pl.ty) && self.bt_of(
                b.module,
                pl.ty,
                &mut bt,
            ) {
                bc_bt_kind(bt)
            } else {
                vm::RK_BOXED
            };
            if kind == vm::RK_BOXED {
                return false;
            }
            if pj.kind == ir::PJ_INDEX_CONST || pj.kind == ir::PJ_INDEX_OP {
                let idx_r = if pj.kind == ir::PJ_INDEX_CONST {
                    Interp::bc_const_reg(prog, pj.data, VM_SCRATCH2)
                } else {
                    let mut ir0: u8 = 0;
                    let mut ik0: u8 = 0;
                    let mut ibt0 = BuiltinType::BT_COUNT;
                    let mut ity0 = TYPE_NONE;
                    if !self.bc_scalar_op(
                        b,
                        prog,
                        unbox,
                        pj.data,
                        VM_SCRATCH2,
                        false,
                        &mut ir0,
                        &mut ik0,
                        &mut ibt0,
                        &mut ity0,
                    ) || ik0 != vm::RK_INT {
                        return false;
                    }
                    ir0
                };
                let fslot = unbox.flat_slot[pl.base as usize];
                if fslot >= 0 && unbox.flat_kind[fslot as usize] == kind {
                    prog.code.push(vm::enc(vm::OP_FLAT_GET, fslot as u8, scratch, idx_r, 0, 0));
                } else {
                    prog.needs_env = true;
                    prog.code.push(vm::enc(vm::OP_IDX_GET, kind - 1, scratch, pl.base as u8, idx_r, opid));
                }
                *out_reg = scratch;
                *out_kind = kind;
                *out_bt = bt;
                *out_ty = pl.ty;
                return true;
            }
            if pj.kind == ir::PJ_FIELD {
                let ord = self.bc_struct_field(b, &pl, &pj);
                if ord >= 0 {
                    prog.needs_env = true;
                    prog.code.push(vm::enc(vm::OP_FIELD_GET, kind - 1, scratch, pl.base as u8, ord as u8, opid));
                    *out_reg = scratch;
                    *out_kind = kind;
                    *out_bt = bt;
                    *out_ty = pl.ty;
                    return true;
                }
            }
            return false;
        }
        if op.kind != ir::OP_CONST {
            return false;
        }
        // Phase 2: materialize `OP_CONST` integer, boolean, and floating-point literals into constant registers.
        let c = b.constant(op.data);
        if c.kind == ir::CK_INT {
            let mut bt = BuiltinType::BT_COUNT;
            if !self.bt_of(b.module, c.ty, &mut bt) || !bt_fixed_int(bt) {
                return false;
            }
            let mut iv: i64 = 0;
            if !self.bc_const_i64(b.module, &c, &mut iv) {
                return false;
            }
            *out_reg = Interp::bc_const_reg(prog, iv as u64, scratch);
            *out_kind = vm::RK_INT;
            *out_bt = bt;
            *out_ty = c.ty;
            return true;
        }
        if c.kind == ir::CK_BOOL {
            *out_reg = Interp::bc_const_reg(prog, (c.val != 0) as u64, scratch);
            *out_kind = vm::RK_BOOL;
            *out_bt = BT_BOOL;
            *out_ty = c.ty;
            return true;
        }
        if c.kind == ir::CK_FLOAT {
            let sp = c.raw;
            let s0 = self.src_of(b.module);
            if sp.end <= sp.start || sp.end as usize > s0.len() {
                return false;
            }
            let mut bt = BuiltinType::BT_F64;
            let _ = self.bt_of(b.module, c.ty, &mut bt);
            if bt != BuiltinType::BT_F32 && bt != BuiltinType::BT_F64 {
                return false;
            }
            let fv = switch float_literal_value(s0, sp, bt == BuiltinType::BT_F32) {
                Some(v) => v,
                None => {
                    return false;
                },
            };
            let bits: u64 = if bt == BuiltinType::BT_F32 {
                f32_bits(fv as f32)
            } else {
                fv.to_bits()
            };
            *out_reg = Interp::bc_const_reg(prog, bits, scratch);
            *out_kind = pick(bt == BuiltinType::BT_F32, vm::RK_F32, vm::RK_F64);
            *out_bt = bt;
            *out_ty = c.ty;
            return true;
        }
        if c.kind == ir::CK_FBITS {
            let mut bt = BuiltinType::BT_F64;
            let _ = self.bt_of(b.module, c.ty, &mut bt);
            if bt != BuiltinType::BT_F32 && bt != BuiltinType::BT_F64 {
                return false;
            }
            let bits = if bt == BuiltinType::BT_F32 {
                c.val as u64 & 0xFFFFFFFF
            } else {
                c.val as u64
            };
            *out_reg = Interp::bc_const_reg(prog, bits, scratch);
            *out_kind = pick(bt == BuiltinType::BT_F32, vm::RK_F32, vm::RK_F64);
            *out_bt = bt;
            *out_ty = c.ty;
            return true;
        }
        return false;
    }

    fn bc_struct_field(self: &Self, b: &ir::CoreBody, pl: &ir::Place, pj: &ir::Projection) i32 {
        if pj.kind != ir::PJ_FIELD || pj.data == ir::PJ_UNION_FIELD {
            return -1;
        }
        let lty = b.local(pl.base).ty;
        let mut rm: ModuleId = 0;
        let mut rt = TYPE_NONE;
        if lty == TYPE_NONE || !self.rty(b.module, lty, &mut rm, &mut rt) {
            return -1;
        }
        let y = *self.p().module_ast_const(rm).type_at(rt);
        let mut dm: ModuleId = 0;
        let mut dn = NODE_NONE;
        if y.kind == TypeKind::TYPE_STRUCT {
            dm = y.module;
            dn = y.as_data.decl;
        } else if y.kind == TypeKind::TYPE_INSTANCE {
            let it2 = *self.p().module_ast_const(rm).instance(y.as_data.inst);
            dm = it2.module;
            dn = it2.decl;
        } else {
            return -1;
        }
        let da = self.p().module_ast_const(dm);
        if da.at_const(dn).kind != NodeKind::NODE_STRUCT || da.ext_agg(dn).is_union {
            return -1;
        }
        let ord = if pj.sub != NODE_NONE {
            self.field_ordinal(dm, dn, pj.sub)
        } else if pj.data != ir::IR_NONE {
            pj.data as i64
        } else {
            -1i64
        };
        if ord < 0 || ord > 255 {
            return -1;
        }
        return ord as i32;
    }

    fn bc_place_reads(b: &ir::CoreBody, prog: &vm::BcProg, pid: ir::PlaceId, incl_base: bool, out: &mut Vector<u8>) {
        let pl = b.place(pid);
        if incl_base && pl.base as usize < prog.meta.len() && prog.meta[pl.base as usize].kind != vm::RK_BOXED {
            let r = pl.base as u8;
            let mut seen = false;
            for i in 0..out.len() {
                if out[i] == r {
                    seen = true;
                    break;
                }
            }
            if !seen {
                out.push(r);
            }
        }
        for i in 0..pl.proj_len {
            let pj = b.proj(pl.proj_start + i);
            if pj.kind == ir::PJ_INDEX_OP {
                Interp::bc_op_reads(b, prog, pj.data, out);
            }
        }
    }

    fn bc_op_reads(b: &ir::CoreBody, prog: &vm::BcProg, opid: ir::OperandId, out: &mut Vector<u8>) {
        if opid == ir::IR_NONE {
            return;
        }
        let op = b.operand(opid);
        if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
            Interp::bc_place_reads(b, prog, op.data, true, out);
        }
    }

    fn bc_rv_reads(b: &ir::CoreBody, prog: &vm::BcProg, rid: ir::RvalueId, out: &mut Vector<u8>) {
        let rv = b.rvalue(rid);
        if rv.kind == ir::RV_USE || rv.kind == ir::RV_UNARY || rv.kind == ir::RV_CAST || rv.kind == ir::RV_DYN {
            Interp::bc_op_reads(b, prog, rv.a, out);
        } else if rv.kind == ir::RV_BINARY || rv.kind == ir::RV_REPEAT {
            Interp::bc_op_reads(b, prog, rv.a, out);
            Interp::bc_op_reads(b, prog, rv.b, out);
        } else if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR || rv.kind == ir::RV_LEN || rv.kind == ir::RV_DISCRIMINANT {
            Interp::bc_place_reads(b, prog, rv.a, false, out);
        } else if rv.kind == ir::RV_SLICE {
            Interp::bc_place_reads(b, prog, rv.a, false, out);
            Interp::bc_op_reads(b, prog, rv.b, out);
            if rv.item.node != ir::IR_NONE {
                Interp::bc_op_reads(b, prog, rv.item.node, out);
            }
        } else if ir::has_op_range(&rv) {
            for k in 0..rv.b {
                Interp::bc_op_reads(b, prog, b.oper_arg((rv.a + k) as usize), out);
            }
        }
    }

    fn bc_emit_sync_out(prog: &mut vm::BcProg, reads: &Vector<u8>) {
        for i in 0..reads.len() {
            prog.code.push(vm::enc(vm::OP_SYNC_OUT, 0, reads[i], 0, 0, 0));
        }
    }

    fn bc_emit_jmp(prog: &mut vm::BcProg, fixups: &mut Vector<u64>, target: u32, fallthrough: u32) {
        if target == fallthrough {
            return;
        }
        let pc = prog.code.len() as u32;
        prog.code.push(vm::enc(vm::OP_JMP, 0, 0, 0, 0, 0));
        fixups.push(pc as u64 << 32 | target as u64);
    }

    // Lower a Core IR `TM_CALL` to a whitelisted core/extern scalar fast-op (wrapping/saturating arithmetic,
    // rotates, bit counts) directly into VM instructions without pushing a call frame.
    // Supports direct scalar destinations, SROA fields, and flat-array element stores; rolls back `prog.code` on bailout.
    fn bc_try_fast_op(
        self: &mut Self,
        b: &ir::CoreBody,
        prog: &mut vm::BcProg,
        unbox: &BcUnbox,
        t: &ir::Terminator,
        read_cnt: &[u32; 256],
        chunk_first_pc: usize,
        fixups: &mut Vector<u64>,
        fallthrough: u32,
    ) bool {
        // Phase 1: validate callee fast-op tag, arity, and destination place (scalar local, SROA field, or flat-array element).
        if t.callee.node == NODE_NONE || t.is_variadic || t.targs_len != 0 || t.iface != TYPE_NONE || t.dests_len > 1 || Ast::in_body(
            t.callee.node,
        ) {
            return false;
        }
        let fm = t.callee.module;
        let fnode = t.callee.node;
        let da = self.p().module_ast_const(fm);
        if da.at_const(fnode).kind != NodeKind::NODE_FUNCTION {
            return false;
        }
        let fd = da.ext(fnode).function;
        if fd.needs_features() {
            return false;
        }
        let is_extern = fd.is_extern() && fd.body == NODE_NONE;
        if !is_extern && fm != self.p().core_module {
            return false;
        }
        if !is_extern && (self.p().icost_on || b.module == self.p().core_module) {
            return false;
        }
        let tag = self.fast_op_of(fm, fnode, is_extern);
        let op = (tag & 0xFF) as u8;
        if op == FO_NONE || op == FO_EX_MULO_U64 || op == FO_EX_MULO_I64 {
            return false;
        }
        let unary = op == FO_WNEG || op == FO_CTZ || op == FO_CLZ || op == FO_POPCNT || op == FO_EX_CTZ64 || op == FO_EX_CLZ64 || op == FO_EX_POPCNT64;
        if unary && t.args_len != 1 || !unary && t.args_len != 2 {
            return false;
        }
        let mut dst: u8 = 0;
        let mut dp_id: ir::PlaceId = 0;
        let mut dp_proj_kind: u8 = 0;
        let mut dp_base: u8 = 0;
        let mut dp_fld: u8 = 0;
        let has_dst = t.dests_len == 1;
        if !is_extern && !has_dst {
            return false;
        }
        if has_dst {
            dp_id = b.dest_arg(t.dests_start as usize);
            let dp = b.place(dp_id);
            if dp.proj_len == 0 {
                if prog.meta[dp.base as usize].kind != vm::RK_INT {
                    return false;
                }
                dst = dp.base as u8;
            } else if dp.proj_len == 1 && b.local(dp.base).storage != ir::LS_STATIC_REF {
                let mut dbt = BuiltinType::BT_COUNT;
                if dp.ty == TYPE_NONE || self.ref_like(b.module, dp.ty) || !self.bt_of(b.module, dp.ty, &mut dbt) || !bt_fixed_int(
                    dbt,
                ) {
                    return false;
                }
                let pj = b.proj(dp.proj_start);
                if pj.kind == ir::PJ_INDEX_CONST || pj.kind == ir::PJ_INDEX_OP {
                    let fslot = unbox.flat_slot[dp.base as usize];
                    if fslot >= 0 && unbox.flat_kind[fslot as usize] == vm::RK_INT {
                        dp_proj_kind = 3;
                        dp_base = fslot as u8;
                    } else {
                        dp_proj_kind = 1;
                        dp_base = dp.base as u8;
                    }
                    dst = VM_SCRATCH0;
                } else if pj.kind == ir::PJ_FIELD {
                    let ord = self.bc_struct_field(b, &dp, &pj);
                    if ord < 0 {
                        return false;
                    }
                    if unbox.sroa_base[dp.base as usize] != 0 && ord < unbox.sroa_nf[dp.base as usize] as i32 {
                        let freg = unbox.sroa_base[dp.base as usize] + ord as u8;
                        if prog.meta[freg as usize].kind != vm::RK_INT {
                            return false;
                        }
                        dp_proj_kind = 0;
                        dst = freg;
                    } else {
                        dp_proj_kind = 2;
                        dp_base = dp.base as u8;
                        dp_fld = ord as u8;
                        dst = VM_SCRATCH0;
                    }
                } else {
                    return false;
                }
            } else {
                return false;
            }
        }
        let saved_code = prog.code.len();
        let saved_consts = prog.consts.len();
        let saved_ic = prog.init_consts.len();
        let mut r1: u8 = 0;
        let mut k1: u8 = 0;
        let mut bt1 = BuiltinType::BT_COUNT;
        let mut ty1 = TYPE_NONE;
        if !self.bc_scalar_op(
            b,
            prog,
            unbox,
            b.oper_arg(t.args_start as usize),
            VM_SCRATCH0,
            true,
            &mut r1,
            &mut k1,
            &mut bt1,
            &mut ty1,
        ) || k1 != vm::RK_INT {
            prog.code.truncate(saved_code);
            prog.consts.truncate(saved_consts);
            prog.init_consts.truncate(saved_ic);
            return false;
        }
        let mut r2: u8 = 0;
        if !unary {
            let mut k2: u8 = 0;
            let mut bt2 = BuiltinType::BT_COUNT;
            let mut ty2 = TYPE_NONE;
            if !self.bc_scalar_op(
                b,
                prog,
                unbox,
                b.oper_arg((t.args_start + 1) as usize),
                VM_SCRATCH1,
                true,
                &mut r2,
                &mut k2,
                &mut bt2,
                &mut ty2,
            ) || k2 != vm::RK_INT {
                prog.code.truncate(saved_code);
                prog.consts.truncate(saved_consts);
                prog.init_consts.truncate(saved_ic);
                return false;
            }
        }
        // Phase 2: lower operands and optional destination array index, emit the VM op + store, and jump to `t.t0`.
        let mut dp_idx_r: u8 = 0;
        if dp_proj_kind == 1 || dp_proj_kind == 3 {
            let dp = b.place(dp_id);
            let pj = b.proj(dp.proj_start);
            if pj.kind == ir::PJ_INDEX_CONST {
                dp_idx_r = Interp::bc_const_reg(prog, pj.data, VM_SCRATCH2);
            } else {
                let mut ik0: u8 = 0;
                let mut ibt0 = BuiltinType::BT_COUNT;
                let mut ity0 = TYPE_NONE;
                if !self.bc_scalar_op(
                    b,
                    prog,
                    unbox,
                    pj.data,
                    VM_SCRATCH2,
                    false,
                    &mut dp_idx_r,
                    &mut ik0,
                    &mut ibt0,
                    &mut ity0,
                ) || ik0 != vm::RK_INT {
                    prog.code.truncate(saved_code);
                    prog.consts.truncate(saved_consts);
                    prog.init_consts.truncate(saved_ic);
                    return false;
                }
            }
        }
        let mut ref_slot: u32 = 0;
        if !is_extern {
            let mut found: i32 = -1;
            for i in 0..prog.inline_refs.len() {
                let d = *prog.inline_refs.at(i);
                if d.module == fm && d.node == fnode {
                    found = i as i32;
                    break;
                }
            }
            if found >= 0 {
                ref_slot = (found + 1) as u32;
            } else {
                if prog.inline_refs.len() >= 63 {
                    prog.code.truncate(saved_code);
                    prog.consts.truncate(saved_consts);
                    prog.init_consts.truncate(saved_ic);
                    return false;
                }
                prog.inline_refs.push(DefId { module: fm, node: fnode });
                ref_slot = prog.inline_refs.len() as u32;
            }
        }
        let ref_hi = ref_slot << 24;
        let mut dp_flat_imm: u32 = 0;
        if has_dst && dp_proj_kind == 3 && prog.code.len() == saved_code && saved_code > chunk_first_pc && dp_idx_r as u32 >= b.returns + b.args && dp_idx_r as usize < prog.n_locals as usize && b.local(
            dp_idx_r,
        ).dkind == ir::LK_NONE && (*read_cnt)[dp_idx_r as usize] == 1 {
            let prev = prog.code[saved_code - 1];
            if (prev & 63) as u8 == vm::OP_ASSERT && (prev >> 6 & 3) as u8 == 3 && (prev >> 8 & 0xFF) as u8 == dp_idx_r && (prev >> 24 & 3) as u8 == dp_base {
                dp_idx_r = (prev >> 16 & 0xFF) as u8;
                dp_flat_imm = 1;
                prog.code.truncate(saved_code - 1);
            }
        }
        if has_dst {
            if op == FO_EX_WADD64 {
                prog.code.push(vm::enc(vm::OP_WADD_64, 0, dst, r1, r2, ref_hi));
            } else if op == FO_EX_WSUB64 {
                prog.code.push(vm::enc(vm::OP_WSUB_64, 0, dst, r1, r2, ref_hi));
            } else if op == FO_EX_WMUL64 {
                prog.code.push(vm::enc(vm::OP_WMUL_64, 0, dst, r1, r2, ref_hi));
            } else if op >= FO_EX_WADD64 {
                let (bo, sgn) = if op == FO_EX_WSHL64 {
                    (vm::BO_WSHL, 0u32)
                } else if op == FO_EX_WSHR64 {
                    (vm::BO_WSHR, 0u32)
                } else if op == FO_EX_WSAR64 {
                    (vm::BO_WSHR, 1u32)
                } else if op == FO_EX_CTZ64 {
                    (vm::BO_CTZ, 0u32)
                } else if op == FO_EX_CLZ64 {
                    (vm::BO_CLZ, 0u32)
                } else {
                    (vm::BO_POPCNT, 0u32)
                };
                prog.code.push(vm::enc(vm::OP_BITOP, 0, dst, r1, r2, bo as u32 | 64u32 << 8 | sgn << 16 | ref_hi));
            } else {
                let bt = (tag >> 8) as BuiltinType;
                let bits = bt_bits(bt, self.pw()) as u32;
                let sgn = bt_signed(bt) as u8;
                if op == FO_WADD && bits == 64 {
                    prog.code.push(vm::enc(vm::OP_WADD_64, 0, dst, r1, r2, ref_hi));
                } else if op == FO_WSUB && bits == 64 {
                    prog.code.push(vm::enc(vm::OP_WSUB_64, 0, dst, r1, r2, ref_hi));
                } else if op == FO_WMUL && bits == 64 {
                    prog.code.push(vm::enc(vm::OP_WMUL_64, 0, dst, r1, r2, ref_hi));
                } else if op == FO_WADD && bits == 32 {
                    prog.code.push(vm::enc(vm::OP_WADD_32, sgn, dst, r1, r2, ref_hi));
                } else if op == FO_WSUB && bits == 32 {
                    prog.code.push(vm::enc(vm::OP_WSUB_32, sgn, dst, r1, r2, ref_hi));
                } else if op == FO_WMUL && bits == 32 {
                    prog.code.push(vm::enc(vm::OP_WMUL_32, sgn, dst, r1, r2, ref_hi));
                } else if op == FO_ROTL {
                    prog.code.push(vm::enc(vm::OP_ROTL, sgn, dst, r1, r2, bits | ref_hi));
                } else if op == FO_ROTR {
                    prog.code.push(vm::enc(vm::OP_ROTR, sgn, dst, r1, r2, bits | ref_hi));
                } else {
                    let bo = if op == FO_WADD {
                        vm::BO_WADD
                    } else if op == FO_WSUB {
                        vm::BO_WSUB
                    } else if op == FO_WMUL {
                        vm::BO_WMUL
                    } else if op == FO_WNEG {
                        vm::BO_WNEG
                    } else if op == FO_WSHL {
                        vm::BO_WSHL
                    } else if op == FO_WSHR {
                        vm::BO_WSHR
                    } else if op == FO_SADD {
                        vm::BO_SADD
                    } else if op == FO_SSUB {
                        vm::BO_SSUB
                    } else if op == FO_SMUL {
                        vm::BO_SMUL
                    } else if op == FO_CTZ {
                        vm::BO_CTZ
                    } else if op == FO_CLZ {
                        vm::BO_CLZ
                    } else {
                        vm::BO_POPCNT
                    };
                    prog.code.push(
                        vm::enc(vm::OP_BITOP, 0, dst, r1, r2, bo as u32 | bits << 8 | sgn as u32 << 16 | ref_hi),
                    );
                }
            }
            if dp_proj_kind == 1 {
                prog.needs_env = true;
                prog.code.push(vm::enc(vm::OP_IDX_SET, vm::RK_INT - 1, dp_base, dp_idx_r, VM_SCRATCH0, dp_id));
            } else if dp_proj_kind == 2 {
                prog.needs_env = true;
                prog.code.push(vm::enc(vm::OP_FIELD_SET, vm::RK_INT - 1, dp_base, dp_fld, VM_SCRATCH0, dp_id));
            } else if dp_proj_kind == 3 {
                prog.code.push(vm::enc(vm::OP_FLAT_SET, dp_base, 0, dp_idx_r, VM_SCRATCH0, dp_flat_imm));
            }
        }
        Interp::bc_emit_jmp(prog, fixups, t.t0, fallthrough);
        return true;
    }

    fn bc_try_direct_call(
        self: &mut Self,
        b: &ir::CoreBody,
        prog: &mut vm::BcProg,
        unbox: &BcUnbox,
        bi: u32,
        t: &ir::Terminator,
        fixups: &mut Vector<u64>,
        fallthrough: u32,
    ) bool {
        if t.callee.node == NODE_NONE || t.is_variadic || t.targs_len != 0 || t.iface != TYPE_NONE || t.recv != TYPE_NONE || t.args_len > 4 || t.dests_len > 1 || Ast::in_body(
            t.callee.node,
        ) {
            return false;
        }
        let fm = t.callee.module;
        let fnode = t.callee.node;
        let probe = self.p().sugar_item(loader::SugarItem::SI_CANCEL_PROBE);
        if fnode == probe.node && fm == probe.module {
            return false;
        }
        let da = self.p().module_ast_const(fm);
        if da.at_const(fnode).kind != NodeKind::NODE_FUNCTION {
            return false;
        }
        let fd = da.ext(fnode).function;
        if fd.is_extern() || fd.body == NODE_NONE || fd.needs_features() || fd.generics.len != 0 {
            return false;
        }
        if fd.params.len != t.args_len {
            return false;
        }
        let mut cont = NODE_NONE;
        let ck = self.container_of(fm, fnode, &mut cont);
        if ck == 2 {
            return false;
        }
        if ck == 1 && da.ext(cont).extend_def.generics.len != 0 {
            return false;
        }
        for i in 0..t.args_len as usize {
            let pn = da.at_const(da.list(fd.params)[i]);
            if pn.kind == NodeKind::NODE_PARAMETER && pn.as_data.parameter.ty != NODE_NONE {
                let pty = self.tof(fm, da, pn.as_data.parameter.ty);
                if pty != TYPE_NONE && self.ref_like(fm, pty) {
                    return false;
                }
            }
        }
        let mut dst_reg: u8 = 0;
        let mut dst_kind: u8 = vm::RK_BOXED;
        let mut dst_ty = TYPE_NONE;
        let has_dst = t.dests_len == 1;
        if has_dst {
            let dp = b.place(b.dest_arg(t.dests_start as usize));
            if dp.proj_len == 0 {
                if prog.meta[dp.base as usize].kind == vm::RK_BOXED {
                    return false;
                }
                dst_reg = dp.base as u8;
                dst_kind = prog.meta[dp.base as usize].kind;
                dst_ty = dp.ty;
            } else if dp.proj_len == 1 && unbox.sroa_base[dp.base as usize] != 0 {
                let pj = b.proj(dp.proj_start);
                let ord = self.bc_struct_field(b, &dp, &pj);
                if ord < 0 || ord >= unbox.sroa_nf[dp.base as usize] as i32 {
                    return false;
                }
                let freg = unbox.sroa_base[dp.base as usize] + ord as u8;
                dst_reg = freg;
                dst_kind = prog.meta[freg as usize].kind;
                dst_ty = prog.meta[freg as usize].ty;
            } else {
                return false;
            }
        }
        let saved_code = prog.code.len();
        let saved_consts = prog.consts.len();
        let saved_ic = prog.init_consts.len();
        let mut site = vm::BcCallSite {
            blk: bi,
            fm: fm,
            fnode: fnode,
            dst_reg: dst_reg,
            dst_kind: dst_kind,
            argc: t.args_len as u8,
            has_dst: has_dst,
            is_constfn: fd.is_const(),
            args: [0u8; 4],
            arg_kinds: [0u8; 4],
            arg_tys: [TYPE_NONE; 4],
            dst_ty: dst_ty,
            bidx: -1,
        };
        for i in 0..t.args_len as usize {
            let mut ar: u8 = 0;
            let mut ak: u8 = 0;
            let mut abt = BuiltinType::BT_COUNT;
            let mut aty = TYPE_NONE;
            let pre_consts = prog.consts.len();
            if !self.bc_scalar_op(
                b,
                prog,
                unbox,
                b.oper_arg(t.args_start as usize + i),
                VM_SCRATCH0,
                false,
                &mut ar,
                &mut ak,
                &mut abt,
                &mut aty,
            ) || prog.consts.len() != pre_consts {
                prog.code.truncate(saved_code);
                prog.consts.truncate(saved_consts);
                prog.init_consts.truncate(saved_ic);
                return false;
            }
            site.args[i] = ar;
            site.arg_kinds[i] = ak;
            site.arg_tys[i] = aty;
        }
        let ci = prog.calls.len() as u32;
        prog.calls.push(site);
        prog.is_leaf = false;
        prog.code.push(vm::enc(vm::OP_CALL_DIRECT, 0, 0, 0, 0, ci));
        Interp::bc_emit_jmp(prog, fixups, t.t0, fallthrough);
        return true;
    }

    const fn bc_op_writes_dst(op: u8) bool {
        return op == vm::OP_MOV || op == vm::OP_CONST_32 || op == vm::OP_CONST_POOL || op >= vm::OP_BOOL_NOT && op <= vm::OP_FCMP && op != vm::OP_JGE_U && op != vm::OP_FLAT_SET || op == vm::OP_IDX_GET || op == vm::OP_FIELD_GET;
    }

    // Lower a single Core IR `ST_ASSIGN` statement (`stmt_idx`) into VM bytecode when all touched places
    // and rvalues stay unboxed (scalar registers, SROA struct fields, or flat arrays).
    // Returns false (leaving `prog.code` untouched) so `bc_compile_inner` can emit a `VM_YIELD` interpreter fallback.
    fn bc_try_stmt(
        self: &Self,
        b: &ir::CoreBody,
        prog: &mut vm::BcProg,
        unbox: &BcUnbox,
        stmt_idx: u32,
        read_cnt: &[u32; 256],
        chunk_first_pc: usize,
    ) bool {
        // Phase 1: handle whole flat-array/SROA-struct writes, SROA field destinations, and flat-array element stores.
        let s = b.stmt(stmt_idx);
        let pl = b.place(s.place);
        let rv = b.rvalue(s.rvalue);
        let pw = self.pw();
        if pl.proj_len == 0 && unbox.flat_slot[pl.base as usize] >= 0 {
            let slot = unbox.flat_slot[pl.base as usize] as u8;
            let fk = unbox.flat_kind[slot as usize];
            let fbt = unbox.flat_bt[slot as usize];
            let flen = unbox.flat_len[slot as usize];
            let saved_code = prog.code.len();
            let saved_consts = prog.consts.len();
            let saved_ic = prog.init_consts.len();
            if rv.kind == ir::RV_REPEAT {
                let mut vr: u8 = 0;
                let mut vk: u8 = 0;
                let mut vbt = BuiltinType::BT_COUNT;
                let mut vty = TYPE_NONE;
                let mut cr: u8 = 0;
                let mut ck: u8 = 0;
                let mut cbt = BuiltinType::BT_COUNT;
                let mut cty = TYPE_NONE;
                if self.bc_scalar_op(b, prog, unbox, rv.a, VM_SCRATCH0, true, &mut vr, &mut vk, &mut vbt, &mut vty) && vk == fk && self.bc_scalar_op(
                    b,
                    prog,
                    unbox,
                    rv.b,
                    VM_SCRATCH1,
                    true,
                    &mut cr,
                    &mut ck,
                    &mut cbt,
                    &mut cty,
                ) && ck == vm::RK_INT {
                    if fk == vm::RK_INT && vbt != fbt {
                        let bits = bt_bits(fbt, pw) as u32;
                        let sgn = bt_signed(fbt) as u32;
                        prog.code.push(vm::enc(vm::OP_CAST_INT, 0, VM_SCRATCH0, vr, 0, bits | sgn << 8));
                        vr = VM_SCRATCH0;
                    }
                    prog.code.push(vm::enc(vm::OP_SYNC_OUT, 1, slot, vr, cr, flen));
                    return true;
                }
            } else if rv.kind == ir::RV_AGGREGATE && rv.c == ir::AGG_ARRAY && rv.b == flen {
                prog.code.push(vm::enc(vm::OP_SYNC_OUT, 2, slot, 0, 0, flen));
                let mut ok = true;
                for k in 0..rv.b {
                    let opid = b.oper_arg((rv.a + k) as usize);
                    if opid == ir::IR_NONE {
                        continue;
                    }
                    let mut vr: u8 = 0;
                    let mut vk: u8 = 0;
                    let mut vbt = BuiltinType::BT_COUNT;
                    let mut vty = TYPE_NONE;
                    if !self.bc_scalar_op(b, prog, unbox, opid, VM_SCRATCH1, true, &mut vr, &mut vk, &mut vbt, &mut vty) || vk != fk {
                        ok = false;
                        break;
                    }
                    if fk == vm::RK_INT && vbt != fbt {
                        let bits = bt_bits(fbt, pw) as u32;
                        let sgn = bt_signed(fbt) as u32;
                        prog.code.push(vm::enc(vm::OP_CAST_INT, 0, VM_SCRATCH1, vr, 0, bits | sgn << 8));
                        vr = VM_SCRATCH1;
                    }
                    let idx_r = Interp::bc_const_reg(prog, k, VM_SCRATCH0);
                    prog.code.push(vm::enc(vm::OP_FLAT_SET, slot, 0, idx_r, vr, 0));
                }
                if ok {
                    return true;
                }
            }
            prog.code.truncate(saved_code);
            prog.consts.truncate(saved_consts);
            prog.init_consts.truncate(saved_ic);
            return false;
        }
        if pl.proj_len == 0 && unbox.sroa_base[pl.base as usize] != 0 {
            let base_reg = unbox.sroa_base[pl.base as usize];
            let nf = unbox.sroa_nf[pl.base as usize] as u32;
            let saved_code = prog.code.len();
            let saved_consts = prog.consts.len();
            let saved_ic = prog.init_consts.len();
            if rv.kind == ir::RV_AGGREGATE && rv.c == ir::AGG_STRUCT && rv.b == nf {
                let mut ok = true;
                for k in 0..nf {
                    let freg = base_reg + k as u8;
                    let fmeta = *prog.meta.at(freg as usize);
                    let opid = b.oper_arg((rv.a + k) as usize);
                    if opid == ir::IR_NONE {
                        prog.code.push(vm::enc(vm::OP_CONST_32, 0, freg, 0, 0, 0));
                        continue;
                    }
                    let mut sr: u8 = 0;
                    let mut sk: u8 = 0;
                    let mut sbt = BuiltinType::BT_COUNT;
                    let mut sty = TYPE_NONE;
                    if !self.bc_scalar_op(b, prog, unbox, opid, freg, true, &mut sr, &mut sk, &mut sbt, &mut sty) || sk != fmeta.kind {
                        ok = false;
                        break;
                    }
                    if fmeta.kind == vm::RK_INT && sbt != fmeta.bt {
                        let bits = bt_bits(fmeta.bt, pw) as u32;
                        let sgn = bt_signed(fmeta.bt) as u32;
                        prog.code.push(vm::enc(vm::OP_CAST_INT, 0, freg, sr, 0, bits | sgn << 8));
                    } else if sr != freg {
                        prog.code.push(vm::enc(vm::OP_MOV, 0, freg, sr, 0, 0));
                    }
                }
                if ok {
                    return true;
                }
            }
            prog.code.truncate(saved_code);
            prog.consts.truncate(saved_consts);
            prog.init_consts.truncate(saved_ic);
            return false;
        }
        let mut sroa_dst: i32 = -1;
        if pl.proj_len == 1 && unbox.sroa_base[pl.base as usize] != 0 {
            let pj = b.proj(pl.proj_start);
            if pj.kind == ir::PJ_FIELD {
                let ord = self.bc_struct_field(b, &pl, &pj);
                if ord >= 0 && ord < unbox.sroa_nf[pl.base as usize] as i32 {
                    sroa_dst = unbox.sroa_base[pl.base as usize] + ord as u8;
                }
            }
        }
        if sroa_dst < 0 && pl.proj_len == 1 && b.local(pl.base).storage != ir::LS_STATIC_REF && rv.kind == ir::RV_USE {
            let pj = b.proj(pl.proj_start);
            let mut dst_bt = BuiltinType::BT_COUNT;
            let dst_kind = if self.bt_of(b.module, pl.ty, &mut dst_bt) {
                bc_bt_kind(dst_bt)
            } else {
                vm::RK_BOXED
            };
            if dst_kind == vm::RK_BOXED {
                return false;
            }
            let saved_code = prog.code.len();
            let saved_consts = prog.consts.len();
            let saved_ic = prog.init_consts.len();
            let mut vr: u8 = 0;
            let mut vk: u8 = 0;
            let mut vbt = BuiltinType::BT_COUNT;
            let mut vty = TYPE_NONE;
            if !self.bc_scalar_op(b, prog, unbox, rv.a, VM_SCRATCH1, true, &mut vr, &mut vk, &mut vbt, &mut vty) || vk != dst_kind {
                prog.code.truncate(saved_code);
                prog.consts.truncate(saved_consts);
                prog.init_consts.truncate(saved_ic);
                return false;
            }
            if pj.kind == ir::PJ_INDEX_CONST || pj.kind == ir::PJ_INDEX_OP {
                let idx_r = if pj.kind == ir::PJ_INDEX_CONST {
                    Interp::bc_const_reg(prog, pj.data, VM_SCRATCH0)
                } else {
                    let mut ir0: u8 = 0;
                    let mut ik0: u8 = 0;
                    let mut ibt0 = BuiltinType::BT_COUNT;
                    let mut ity0 = TYPE_NONE;
                    if !self.bc_scalar_op(
                        b,
                        prog,
                        unbox,
                        pj.data,
                        VM_SCRATCH0,
                        false,
                        &mut ir0,
                        &mut ik0,
                        &mut ibt0,
                        &mut ity0,
                    ) || ik0 != vm::RK_INT {
                        prog.code.truncate(saved_code);
                        prog.consts.truncate(saved_consts);
                        prog.init_consts.truncate(saved_ic);
                        return false;
                    }
                    ir0
                };
                let fslot = unbox.flat_slot[pl.base as usize];
                if fslot >= 0 && unbox.flat_kind[fslot as usize] == dst_kind {
                    if dst_kind == vm::RK_INT && vbt != unbox.flat_bt[fslot as usize] {
                        let fbt = unbox.flat_bt[fslot as usize];
                        let bits = bt_bits(fbt, pw) as u32;
                        let sgn = bt_signed(fbt) as u32;
                        prog.code.push(vm::enc(vm::OP_CAST_INT, 0, VM_SCRATCH1, vr, 0, bits | sgn << 8));
                        vr = VM_SCRATCH1;
                    }
                    let mut fused = false;
                    if prog.code.len() == saved_code && saved_code > chunk_first_pc && idx_r as u32 >= b.returns + b.args && idx_r as usize < prog.n_locals as usize && b.local(
                        idx_r,
                    ).dkind == ir::LK_NONE && (*read_cnt)[idx_r as usize] == 1 {
                        let prev = prog.code[saved_code - 1];
                        if (prev & 63) as u8 == vm::OP_ASSERT && (prev >> 6 & 3) as u8 == 3 && (prev >> 8 & 0xFF) as u8 == idx_r && (prev >> 24 & 3) as u8 == fslot as u8 {
                            let orig_idx = (prev >> 16 & 0xFF) as u8;
                            prog.code.set(saved_code - 1, vm::enc(vm::OP_FLAT_SET, fslot as u8, 0, orig_idx, vr, 1));
                            fused = true;
                        }
                    }
                    if !fused {
                        prog.code.push(vm::enc(vm::OP_FLAT_SET, fslot as u8, 0, idx_r, vr, 0));
                    }
                } else {
                    prog.needs_env = true;
                    prog.code.push(vm::enc(vm::OP_IDX_SET, dst_kind - 1, pl.base as u8, idx_r, vr, s.place));
                }
                return true;
            }
            if pj.kind == ir::PJ_FIELD {
                let ord = self.bc_struct_field(b, &pl, &pj);
                if ord >= 0 {
                    prog.needs_env = true;
                    prog.code.push(vm::enc(vm::OP_FIELD_SET, dst_kind - 1, pl.base as u8, ord as u8, vr, s.place));
                    return true;
                }
            }
            prog.code.truncate(saved_code);
            prog.consts.truncate(saved_consts);
            prog.init_consts.truncate(saved_ic);
            return false;
        }
        if sroa_dst < 0 && pl.proj_len != 0 {
            return false;
        }
        let dst = if sroa_dst >= 0 {
            sroa_dst as u8
        } else {
            pl.base as u8
        };
        let dmeta = *prog.meta.at(dst as usize);
        if dmeta.kind == vm::RK_BOXED {
            return false;
        }
        let saved_code = prog.code.len();
        let saved_consts = prog.consts.len();
        let saved_ic = prog.init_consts.len();

        // Phase 2: lower scalar `RV_USE`, `RV_UNARY`, and numeric `RV_CAST` assignments into register ops.
        if rv.kind == ir::RV_USE {
            let op = b.operand(rv.a);
            if op.kind == ir::OP_CONST {
                let c = b.constant(op.data);
                if c.kind == ir::CK_BOOL && dmeta.kind == vm::RK_BOOL {
                    prog.code.push(vm::enc(vm::OP_CONST_32, 0, dst, 0, 0, (c.val != 0) as u32));
                    return true;
                }
                if c.kind == ir::CK_INT && dmeta.kind == vm::RK_INT {
                    let mut iv: i64 = 0;
                    if !self.bc_const_i64(b.module, &c, &mut iv) {
                        return false;
                    }
                    if iv >= -2147483648i64 && iv <= 2147483647i64 {
                        prog.code.push(vm::enc(vm::OP_CONST_32, 1, dst, 0, 0, (iv as i32) as u32));
                    } else if iv >= 0 && iv as u64 <= 0xFFFFFFFFu64 {
                        prog.code.push(vm::enc(vm::OP_CONST_32, 0, dst, 0, 0, iv as u32));
                    } else {
                        let sr = Interp::bc_const_reg(prog, iv as u64, dst);
                        if sr != dst {
                            prog.code.push(vm::enc(vm::OP_MOV, 0, dst, sr, 0, 0));
                        }
                    }
                    return true;
                }
            }
            let mut sr: u8 = 0;
            let mut sk: u8 = 0;
            let mut sbt = BuiltinType::BT_COUNT;
            let mut sty = TYPE_NONE;
            if self.bc_scalar_op(b, prog, unbox, rv.a, dst, true, &mut sr, &mut sk, &mut sbt, &mut sty) && sk == dmeta.kind {
                if sr == dst && prog.code.len() == saved_code + 1 && saved_code > chunk_first_pc {
                    let cur = prog.code[saved_code];
                    if (cur & 63) as u8 == vm::OP_FLAT_GET {
                        let slot = (cur >> 6 & 3) as u8;
                        let idx_r = (cur >> 16 & 0xFF) as u8;
                        if idx_r as u32 >= b.returns + b.args && idx_r as usize < prog.n_locals as usize && b.local(
                            idx_r,
                        ).dkind == ir::LK_NONE && (*read_cnt)[idx_r as usize] == 1 {
                            let prev = prog.code[saved_code - 1];
                            if (prev & 63) as u8 == vm::OP_ASSERT && (prev >> 6 & 3) as u8 == 3 && (prev >> 8 & 0xFF) as u8 == idx_r && (prev >> 24 & 3) as u8 == slot {
                                let orig_idx = (prev >> 16 & 0xFF) as u8;
                                prog.code.set(saved_code - 1, vm::enc(vm::OP_FLAT_GET, slot, dst, orig_idx, 0, 1));
                                prog.code.truncate(saved_code);
                            }
                        }
                    }
                }
                if sr != dst {
                    let mut coalesced = false;
                    if prog.code.len() == saved_code && saved_code > chunk_first_pc && sr as u32 >= b.returns + b.args && sr as usize < prog.n_locals as usize && b.local(
                        sr,
                    ).dkind == ir::LK_NONE && (*read_cnt)[sr as usize] == 1 {
                        let prev = prog.code[saved_code - 1];
                        let pop = (prev & 63) as u8;
                        let pdst = (prev >> 8 & 0xFF) as u8;
                        if pdst == sr && Interp::bc_op_writes_dst(pop) {
                            prog.code.set(saved_code - 1, prev & ~0xFF00u64 | dst as u64 << 8);
                            coalesced = true;
                        }
                    }
                    if !coalesced {
                        prog.code.push(vm::enc(vm::OP_MOV, 0, dst, sr, 0, 0));
                    }
                }
                return true;
            }
            prog.code.truncate(saved_code);
            prog.consts.truncate(saved_consts);
            prog.init_consts.truncate(saved_ic);
            return false;
        }

        if rv.kind == ir::RV_UNARY {
            let mut sr: u8 = 0;
            let mut sk: u8 = 0;
            let mut sbt = BuiltinType::BT_COUNT;
            let mut sty = TYPE_NONE;
            if !self.bc_scalar_op(b, prog, unbox, rv.a, VM_SCRATCH0, true, &mut sr, &mut sk, &mut sbt, &mut sty) {
                prog.code.truncate(saved_code);
                prog.consts.truncate(saved_consts);
                prog.init_consts.truncate(saved_ic);
                return false;
            }
            let tok2 = (rv.b as u8) as TokenType;
            if sk == vm::RK_BOOL && dmeta.kind == vm::RK_BOOL && tok2 == TokenType::Bang {
                prog.code.push(vm::enc(vm::OP_BOOL_NOT, 0, dst, sr, 0, 0));
                return true;
            }
            if (sk == vm::RK_F64 || sk == vm::RK_F32) && dmeta.kind == sk && tok2 == TokenType::Minus {
                prog.has_float = true;
                prog.code.push(vm::enc(vm::OP_FNEG, (sk == vm::RK_F32) as u8, dst, sr, 0, 0));
                return true;
            }
            if sk == vm::RK_INT && dmeta.kind == vm::RK_INT {
                let mut tb = BuiltinType::BT_COUNT;
                if self.bt_of(b.module, rv.target, &mut tb) && bt_fixed_int(tb) && tb == dmeta.bt {
                    let bits = bt_bits(tb, pw) as u32;
                    if tok2 == TokenType::Minus && bt_signed(tb) {
                        prog.code.push(vm::enc(vm::OP_NEG_S, 0, dst, sr, 0, bits));
                        return true;
                    }
                    if tok2 == TokenType::Tilde {
                        prog.code.push(vm::enc(vm::OP_BITNOT, bt_signed(tb) as u8, dst, sr, 0, bits));
                        return true;
                    }
                }
            }
            prog.code.truncate(saved_code);
            prog.consts.truncate(saved_consts);
            prog.init_consts.truncate(saved_ic);
            return false;
        }

        if rv.kind == ir::RV_CAST && rv.b == ir::CAST_NUMERIC {
            let mut sr: u8 = 0;
            let mut sk: u8 = 0;
            let mut sbt = BuiltinType::BT_COUNT;
            let mut sty = TYPE_NONE;
            if !self.bc_scalar_op(b, prog, unbox, rv.a, VM_SCRATCH0, true, &mut sr, &mut sk, &mut sbt, &mut sty) {
                prog.code.truncate(saved_code);
                prog.consts.truncate(saved_consts);
                prog.init_consts.truncate(saved_ic);
                return false;
            }
            let mut tb = BuiltinType::BT_COUNT;
            if self.bt_of(b.module, rv.target, &mut tb) {
                if dmeta.kind == vm::RK_INT && bt_fixed_int(tb) && (sk == vm::RK_INT || sk == vm::RK_BOOL) {
                    let bits = bt_bits(tb, pw) as u32;
                    let sgn = bt_signed(tb) as u32;
                    prog.code.push(vm::enc(vm::OP_CAST_INT, 0, dst, sr, 0, bits | sgn << 8));
                    return true;
                }
                if (dmeta.kind == vm::RK_F64 || dmeta.kind == vm::RK_F32) && (tb == BuiltinType::BT_F32 || tb == BuiltinType::BT_F64) {
                    let dst_f32 = (tb == BuiltinType::BT_F32) as u8;
                    if sk == vm::RK_INT && bt_fixed_int(sbt) {
                        let sub = bt_unsigned(sbt) as u8 | dst_f32 << 1;
                        prog.code.push(vm::enc(vm::OP_TO_FLOAT, sub, dst, sr, 0, 0));
                        return true;
                    }
                    if sk == vm::RK_F64 || sk == vm::RK_F32 {
                        let src_f32 = (sk == vm::RK_F32) as u8;
                        prog.code.push(vm::enc(vm::OP_TO_FLOAT, src_f32 | dst_f32 << 1, dst, sr, 0, 1));
                        return true;
                    }
                }
            }
            prog.code.truncate(saved_code);
            prog.consts.truncate(saved_consts);
            prog.init_consts.truncate(saved_ic);
            return false;
        }

        // Phase 3: lower scalar integer/float/bool `RV_BINARY` (with checked overflow/div-zero ops) and flat-array `RV_LEN`/`IN_BOUNDS`.
        if rv.kind == ir::RV_BINARY {
            let mut r1: u8 = 0;
            let mut k1: u8 = 0;
            let mut bt1 = BuiltinType::BT_COUNT;
            let mut ty1 = TYPE_NONE;
            let mut r2: u8 = 0;
            let mut k2: u8 = 0;
            let mut bt2 = BuiltinType::BT_COUNT;
            let mut ty2 = TYPE_NONE;
            if !self.bc_scalar_op(b, prog, unbox, rv.a, VM_SCRATCH0, true, &mut r1, &mut k1, &mut bt1, &mut ty1) || !self.bc_scalar_op(
                b,
                prog,
                unbox,
                rv.b,
                VM_SCRATCH1,
                true,
                &mut r2,
                &mut k2,
                &mut bt2,
                &mut ty2,
            ) || k1 != k2 {
                prog.code.truncate(saved_code);
                prog.consts.truncate(saved_consts);
                prog.init_consts.truncate(saved_ic);
                return false;
            }
            let tok2 = rv.c as TokenType;
            if k1 == vm::RK_BOOL && dmeta.kind == vm::RK_BOOL {
                if tok2 == TokenType::AmpersandAmpersand || tok2 == TokenType::Ampersand {
                    prog.code.push(vm::enc(vm::OP_AND, 0, dst, r1, r2, 0));
                    return true;
                }
                if tok2 == TokenType::PipePipe || tok2 == TokenType::Pipe {
                    prog.code.push(vm::enc(vm::OP_OR, 0, dst, r1, r2, 0));
                    return true;
                }
                if tok2 == TokenType::EqualEqual {
                    prog.code.push(vm::enc(vm::OP_EQ, 0, dst, r1, r2, 0));
                    return true;
                }
                if tok2 == TokenType::BangEqual {
                    prog.code.push(vm::enc(vm::OP_NE, 0, dst, r1, r2, 0));
                    return true;
                }
            }
            if (k1 == vm::RK_F64 || k1 == vm::RK_F32) && !ir::generic_cmp(&rv) {
                prog.has_float = true;
                let is_f32 = (k1 == vm::RK_F32) as u8;
                if dmeta.kind == vm::RK_BOOL {
                    let cmp: i32 = if tok2 == TokenType::EqualEqual {
                        0
                    } else if tok2 == TokenType::BangEqual {
                        1
                    } else if tok2 == TokenType::LessThan {
                        2
                    } else if tok2 == TokenType::LessThanEqual {
                        3
                    } else if tok2 == TokenType::GreaterThan {
                        4
                    } else if tok2 == TokenType::GreaterThanEqual {
                        5
                    } else {
                        -1
                    };
                    if cmp >= 0 {
                        prog.code.push(vm::enc(vm::OP_FCMP, is_f32, dst, r1, r2, cmp as u32));
                        return true;
                    }
                } else if dmeta.kind == k1 {
                    if tok2 == TokenType::Plus {
                        prog.code.push(vm::enc(vm::OP_FADD, is_f32, dst, r1, r2, 0));
                        return true;
                    }
                    if tok2 == TokenType::Minus {
                        prog.code.push(vm::enc(vm::OP_FSUB, is_f32, dst, r1, r2, 0));
                        return true;
                    }
                    if tok2 == TokenType::Star {
                        prog.code.push(vm::enc(vm::OP_FMUL, is_f32, dst, r1, r2, 0));
                        return true;
                    }
                    if tok2 == TokenType::Slash {
                        prog.code.push(vm::enc(vm::OP_FDIV, is_f32, dst, r1, r2, 0));
                        return true;
                    }
                    if tok2 == TokenType::Percent {
                        prog.code.push(vm::enc(vm::OP_FREM, is_f32, dst, r1, r2, 0));
                        return true;
                    }
                }
            }
            if k1 == vm::RK_INT {
                if dmeta.kind == vm::RK_BOOL && bt_signed(bt1) == bt_signed(bt2) {
                    let sgn = bt_signed(bt1);
                    if tok2 == TokenType::EqualEqual {
                        prog.code.push(vm::enc(vm::OP_EQ, 0, dst, r1, r2, 0));
                        return true;
                    }
                    if tok2 == TokenType::BangEqual {
                        prog.code.push(vm::enc(vm::OP_NE, 0, dst, r1, r2, 0));
                        return true;
                    }
                    if tok2 == TokenType::LessThan {
                        prog.code.push(vm::enc(pick(sgn, vm::OP_LT_S, vm::OP_LT_U), 0, dst, r1, r2, 0));
                        return true;
                    }
                    if tok2 == TokenType::LessThanEqual {
                        prog.code.push(vm::enc(pick(sgn, vm::OP_LE_S, vm::OP_LE_U), 0, dst, r1, r2, 0));
                        return true;
                    }
                    if tok2 == TokenType::GreaterThan {
                        prog.code.push(vm::enc(pick(sgn, vm::OP_LT_S, vm::OP_LT_U), 0, dst, r2, r1, 0));
                        return true;
                    }
                    if tok2 == TokenType::GreaterThanEqual {
                        prog.code.push(vm::enc(pick(sgn, vm::OP_LE_S, vm::OP_LE_U), 0, dst, r2, r1, 0));
                        return true;
                    }
                }
                if dmeta.kind == vm::RK_INT {
                    let mut rb = BuiltinType::BT_COUNT;
                    if self.bt_of(b.module, rv.target, &mut rb) && bt_fixed_int(rb) && rb == dmeta.bt {
                        if tok2 == TokenType::LeftShift || tok2 == TokenType::RightShift {
                            if bt1 == rb {
                                let bits = bt_bits(bt1, pw) as u32;
                                let sgn = bt_signed(bt1) as u8;
                                let op = pick(tok2 == TokenType::LeftShift, vm::OP_SHL, vm::OP_SHR);
                                prog.code.push(vm::enc(op, sgn, dst, r1, r2, bits));
                                return true;
                            }
                        } else if bt_signed(bt1) == bt_signed(rb) && bt_signed(bt2) == bt_signed(rb) && bt_bits(bt1, pw) <= bt_bits(
                            rb,
                            pw,
                        ) && bt_bits(bt2, pw) <= bt_bits(rb, pw) {
                            let sgn = bt_signed(rb);
                            let bits = bt_bits(rb, pw) as u32;
                            if tok2 == TokenType::Ampersand {
                                if bt1 == rb && bt2 == rb {
                                    prog.code.push(vm::enc(vm::OP_AND, 0, dst, r1, r2, 0));
                                    return true;
                                }
                            } else if tok2 == TokenType::Pipe {
                                if bt1 == rb && bt2 == rb {
                                    prog.code.push(vm::enc(vm::OP_OR, 0, dst, r1, r2, 0));
                                    return true;
                                }
                            } else if tok2 == TokenType::Caret {
                                if bt1 == rb && bt2 == rb {
                                    prog.code.push(vm::enc(vm::OP_XOR, 0, dst, r1, r2, 0));
                                    return true;
                                }
                            } else if tok2 == TokenType::Plus || tok2 == TokenType::Minus || tok2 == TokenType::Star {
                                if bits == 64 {
                                    let op = if sgn {
                                        if tok2 == TokenType::Plus {
                                            vm::OP_ADD_I64
                                        } else if tok2 == TokenType::Minus {
                                            vm::OP_SUB_I64
                                        } else {
                                            vm::OP_MUL_I64
                                        }
                                    } else if tok2 == TokenType::Plus {
                                        vm::OP_ADD_U64
                                    } else if tok2 == TokenType::Minus {
                                        vm::OP_SUB_U64
                                    } else {
                                        vm::OP_MUL_U64
                                    };
                                    prog.code.push(vm::enc(op, 0, dst, r1, r2, 0));
                                    return true;
                                }
                                let sub: u8 = if tok2 == TokenType::Plus {
                                    0
                                } else if tok2 == TokenType::Minus {
                                    1
                                } else {
                                    2
                                };
                                prog.code.push(vm::enc(vm::OP_ARITH_NARROW, sub, dst, r1, r2, bits | sgn as u32 << 8));
                                return true;
                            } else if tok2 == TokenType::Slash {
                                prog.code.push(vm::enc(vm::OP_DIV, sgn as u8, dst, r1, r2, bits));
                                return true;
                            } else if tok2 == TokenType::Percent {
                                prog.code.push(vm::enc(vm::OP_REM, sgn as u8, dst, r1, r2, bits));
                                return true;
                            }
                        }
                    }
                }
            }
            prog.code.truncate(saved_code);
            prog.consts.truncate(saved_consts);
            prog.init_consts.truncate(saved_ic);
            return false;
        }

        if rv.kind == ir::RV_LEN && dmeta.kind == vm::RK_INT {
            let lpl = b.place(rv.a);
            if lpl.proj_len == 0 && lpl.base as usize < 256 && unbox.flat_slot[lpl.base as usize] >= 0 {
                let slot = unbox.flat_slot[lpl.base as usize] as u8;
                prog.code.push(vm::enc(vm::OP_ASSERT, 2, dst, slot, 0, 0));
                return true;
            }
            return false;
        }

        if rv.kind == ir::RV_INTRINSIC && (rv.c == ir::IN_BOUNDS || rv.c == ir::IN_BOUNDS_PROVEN) && rv.item.node != ir::CHECK_LANES && rv.b == 2 && dmeta.kind == vm::RK_INT {
            let mut r1: u8 = 0;
            let mut k1: u8 = 0;
            let mut bt1 = BuiltinType::BT_COUNT;
            let mut ty1 = TYPE_NONE;
            let mut r2: u8 = 0;
            let mut k2: u8 = 0;
            let mut bt2 = BuiltinType::BT_COUNT;
            let mut ty2 = TYPE_NONE;
            if self.bc_scalar_op(
                b,
                prog,
                unbox,
                b.oper_arg(rv.a as usize),
                VM_SCRATCH0,
                true,
                &mut r1,
                &mut k1,
                &mut bt1,
                &mut ty1,
            ) && self.bc_scalar_op(
                b,
                prog,
                unbox,
                b.oper_arg((rv.a + 1) as usize),
                VM_SCRATCH1,
                true,
                &mut r2,
                &mut k2,
                &mut bt2,
                &mut ty2,
            ) && k1 == vm::RK_INT && k2 == vm::RK_INT {
                if prog.code.len() == saved_code && saved_code > chunk_first_pc && r2 as u32 >= b.returns + b.args && r2 as usize < prog.n_locals as usize && b.local(
                    r2,
                ).dkind == ir::LK_NONE && (*read_cnt)[r2 as usize] == 1 {
                    let prev = prog.code[saved_code - 1];
                    if (prev & 63) as u8 == vm::OP_ASSERT && (prev >> 6 & 3) as u8 == 2 && (prev >> 8 & 0xFF) as u8 == r2 {
                        let slot = (prev >> 16 & 3) as u8;
                        prog.code.set(saved_code - 1, vm::enc(vm::OP_ASSERT, 3, dst, r1, slot, 0));
                        return true;
                    }
                }
                prog.code.push(vm::enc(vm::OP_ASSERT, 1, dst, r1, r2, 0));
                return true;
            }
            prog.code.truncate(saved_code);
            prog.consts.truncate(saved_consts);
            prog.init_consts.truncate(saved_ic);
            return false;
        }

        prog.code.truncate(saved_code);
        prog.consts.truncate(saved_consts);
        prog.init_consts.truncate(saved_ic);
        return false;
    }

    fn bc_count_place(b: &ir::CoreBody, pid: ir::PlaceId, incl_base: bool, cnt: &mut [u32; 256]) {
        let pl = b.place(pid);
        if (incl_base || pl.proj_len != 0) && pl.base as usize < 256 {
            (*cnt)[pl.base as usize] += 1;
        }
        for i in 0..pl.proj_len {
            let pj = b.proj(pl.proj_start + i);
            if pj.kind == ir::PJ_INDEX_OP {
                Interp::bc_count_op(b, pj.data, cnt);
            }
        }
    }

    fn bc_count_op(b: &ir::CoreBody, opid: ir::OperandId, cnt: &mut [u32; 256]) {
        if opid == ir::IR_NONE {
            return;
        }
        let op = b.operand(opid);
        if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
            Interp::bc_count_place(b, op.data, true, cnt);
        }
    }

    fn bc_count_rv(b: &ir::CoreBody, rid: ir::RvalueId, cnt: &mut [u32; 256]) {
        let rv = b.rvalue(rid);
        if rv.kind == ir::RV_USE || rv.kind == ir::RV_UNARY || rv.kind == ir::RV_CAST || rv.kind == ir::RV_DYN {
            Interp::bc_count_op(b, rv.a, cnt);
        } else if rv.kind == ir::RV_BINARY || rv.kind == ir::RV_REPEAT {
            Interp::bc_count_op(b, rv.a, cnt);
            Interp::bc_count_op(b, rv.b, cnt);
        } else if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR || rv.kind == ir::RV_LEN || rv.kind == ir::RV_DISCRIMINANT {
            Interp::bc_count_place(b, rv.a, true, cnt);
        } else if rv.kind == ir::RV_SLICE {
            Interp::bc_count_place(b, rv.a, true, cnt);
            Interp::bc_count_op(b, rv.b, cnt);
            if rv.item.node != ir::IR_NONE {
                Interp::bc_count_op(b, rv.item.node, cnt);
            }
        } else if ir::has_op_range(&rv) {
            for k in 0..rv.b {
                Interp::bc_count_op(b, b.oper_arg((rv.a + k) as usize), cnt);
            }
        }
    }

    fn bc_const_i64(self: &Self, m: ModuleId, c: &ir::Constant, out: &mut i64) bool {
        let mut iv: i64 = c.val;
        if c.val == 0 && c.raw.end > c.raw.start {
            let s0n = self.src_of(m);
            if c.raw.end == c.raw.start + 1 && c.raw.start as usize < s0n.len() && s0n.byte_at(c.raw.start as usize) == 48 {
                iv = 0;
            } else if c.raw.end as usize <= s0n.len() && s0n.slice(c.raw.start as usize, c.raw.end as usize) == "null" {
                return false;
            } else if !c.int_value(s0n, &mut iv) {
                return false;
            }
        }
        *out = iv;
        return true;
    }

    fn bc_place_matches(b: &ir::CoreBody, pid: ir::PlaceId, unbox: *const BcUnbox, target: u32) bool {
        let pl = b.place(pid);
        if unbox == null {
            if pl.base == target {
                return true;
            }
        } else {
            let u = unsafe &*unbox;
            if pl.base as usize < 256 && (u.flat_slot[pl.base as usize] >= 0 || u.sroa_base[pl.base as usize] != 0) {
                return true;
            }
        }
        for i in 0..pl.proj_len {
            let pj = b.proj(pl.proj_start + i);
            if pj.kind == ir::PJ_INDEX_OP && Interp::bc_op_matches(b, pj.data, unbox, target) {
                return true;
            }
        }
        return false;
    }

    fn bc_op_matches(b: &ir::CoreBody, opid: ir::OperandId, unbox: *const BcUnbox, target: u32) bool {
        if opid == ir::IR_NONE {
            return false;
        }
        let op = b.operand(opid);
        if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
            return Interp::bc_place_matches(b, op.data, unbox, target);
        }
        return false;
    }

    fn bc_rv_matches(b: &ir::CoreBody, rid: ir::RvalueId, unbox: *const BcUnbox, target: u32) bool {
        let rv = b.rvalue(rid);
        if rv.kind == ir::RV_USE || rv.kind == ir::RV_UNARY || rv.kind == ir::RV_CAST || rv.kind == ir::RV_DYN {
            return Interp::bc_op_matches(b, rv.a, unbox, target);
        }
        if rv.kind == ir::RV_BINARY || rv.kind == ir::RV_REPEAT {
            return Interp::bc_op_matches(b, rv.a, unbox, target) || Interp::bc_op_matches(b, rv.b, unbox, target);
        }
        if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR || rv.kind == ir::RV_LEN || rv.kind == ir::RV_DISCRIMINANT {
            return Interp::bc_place_matches(b, rv.a, unbox, target);
        }
        if rv.kind == ir::RV_SLICE {
            if Interp::bc_place_matches(b, rv.a, unbox, target) || Interp::bc_op_matches(b, rv.b, unbox, target) {
                return true;
            }
            return rv.item.node != ir::IR_NONE && Interp::bc_op_matches(b, rv.item.node, unbox, target);
        }
        if ir::has_op_range(&rv) {
            for k in 0..rv.b {
                if Interp::bc_op_matches(b, b.oper_arg((rv.a + k) as usize), unbox, target) {
                    return true;
                }
            }
        }
        return false;
    }

    fn bc_place_uses_local(b: &ir::CoreBody, pid: ir::PlaceId, target: u32) bool {
        return Interp::bc_place_matches(b, pid, null, target);
    }

    fn bc_op_uses_local(b: &ir::CoreBody, opid: ir::OperandId, target: u32) bool {
        return Interp::bc_op_matches(b, opid, null, target);
    }

    fn bc_rv_uses_local(b: &ir::CoreBody, rid: ir::RvalueId, target: u32) bool {
        return Interp::bc_rv_matches(b, rid, null, target);
    }

    fn bc_block_uses_local(b: &ir::CoreBody, bi: u32, max_si: u32, check_term: bool, target: u32) bool {
        let bb = b.block(bi);
        let lim = pick(max_si < bb.stmt_len, max_si, bb.stmt_len);
        for si in 0..lim {
            let s = b.stmt(bb.stmt_start + si);
            if s.kind != ir::ST_ASSIGN {
                continue;
            }
            if Interp::bc_place_uses_local(b, s.place, target) || Interp::bc_rv_uses_local(b, s.rvalue, target) {
                return true;
            }
        }
        if !check_term {
            return false;
        }
        let t = bb.term;
        if t.kind == ir::TM_SWITCH || t.kind == ir::TM_ASSERT {
            return Interp::bc_op_uses_local(b, t.a, target);
        }
        if t.kind == ir::TM_CALL {
            if t.callee.node == NODE_NONE && Interp::bc_op_uses_local(b, t.a, target) {
                return true;
            }
            for ai in 0..t.args_len as usize {
                if Interp::bc_op_uses_local(b, b.oper_arg(t.args_start as usize + ai), target) {
                    return true;
                }
            }
            for di in 0..t.dests_len as usize {
                if Interp::bc_place_uses_local(b, b.dest_arg(t.dests_start as usize + di), target) {
                    return true;
                }
            }
        }
        return false;
    }

    fn bc_sroa_init_dominates(b: &ir::CoreBody, skip_bits: &Vector<u64>, li: u32, init_blk: u32, init_si: u32) bool {
        if Interp::bc_block_uses_local(b, init_blk, init_si, false, li) {
            return false;
        }
        if b.entry == init_blk {
            return true;
        }
        let nb = b.blocks_len() as u32;
        let mut vis = Vector::<u8>::new();
        vis.resize_default(nb as usize);
        let mut stk = Vector::<u32>::new();
        vis.set(b.entry as usize, 1);
        stk.push(b.entry);
        while stk.len() != 0 {
            let u = stk.pop().unwrap();
            if u == init_blk {
                continue;
            }
            if skip_bits.len() != 0 && ir::in_blocks(skip_bits, u) {
                continue;
            }
            let bb = b.block(u);
            if Interp::bc_block_uses_local(b, u, bb.stmt_len, true, li) {
                return false;
            }
            let t = bb.term;
            if t.kind == ir::TM_GOTO || t.kind == ir::TM_DROP || t.kind == ir::TM_ASSERT || t.kind == ir::TM_CALL {
                if t.t0 < nb && vis[t.t0 as usize] == 0 {
                    vis.set(t.t0 as usize, 1);
                    stk.push(t.t0);
                }
            } else if t.kind == ir::TM_SWITCH {
                if t.t0 < nb && vis[t.t0 as usize] == 0 {
                    vis.set(t.t0 as usize, 1);
                    stk.push(t.t0);
                }
                for k in 0..t.sw_len {
                    let tgt = (b.switch_pair((t.sw_start + k) as usize) & 0xFFFFFFFFu64) as u32;
                    if tgt < nb && vis[tgt as usize] == 0 {
                        vis.set(tgt as usize, 1);
                        stk.push(tgt);
                    }
                }
            }
        }
        return true;
    }

    fn bc_check_unbox_place(self: &Self, b: &ir::CoreBody, pid: ir::PlaceId, cand_kind: &mut [u8; 256]) {
        let pl = b.place(pid);
        if pl.base as usize < 256 {
            let ck = (*cand_kind)[pl.base as usize];
            if ck == 1 {
                if pl.proj_len != 1 {
                    (*cand_kind)[pl.base as usize] = 0;
                } else {
                    let pj = b.proj(pl.proj_start);
                    if pj.kind != ir::PJ_INDEX_CONST && pj.kind != ir::PJ_INDEX_OP {
                        (*cand_kind)[pl.base as usize] = 0;
                    }
                }
            } else if ck == 2 {
                if pl.proj_len != 1 {
                    (*cand_kind)[pl.base as usize] = 0;
                } else {
                    let pj = b.proj(pl.proj_start);
                    if pj.kind != ir::PJ_FIELD || self.bc_struct_field(b, &pl, &pj) < 0 {
                        (*cand_kind)[pl.base as usize] = 0;
                    }
                }
            }
        }
        for i in 0..pl.proj_len {
            let pj = b.proj(pl.proj_start + i);
            if pj.kind == ir::PJ_INDEX_OP {
                self.bc_check_unbox_op(b, pj.data, cand_kind);
            }
        }
    }

    fn bc_check_unbox_op(self: &Self, b: &ir::CoreBody, opid: ir::OperandId, cand_kind: &mut [u8; 256]) {
        if opid == ir::IR_NONE {
            return;
        }
        let op = b.operand(opid);
        if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
            self.bc_check_unbox_place(b, op.data, cand_kind);
        }
    }

    fn bc_check_unbox_rv(self: &Self, b: &ir::CoreBody, rid: ir::RvalueId, cand_kind: &mut [u8; 256]) {
        let rv = b.rvalue(rid);
        if rv.kind == ir::RV_USE || rv.kind == ir::RV_UNARY || rv.kind == ir::RV_CAST || rv.kind == ir::RV_DYN {
            self.bc_check_unbox_op(b, rv.a, cand_kind);
        } else if rv.kind == ir::RV_BINARY || rv.kind == ir::RV_REPEAT {
            self.bc_check_unbox_op(b, rv.a, cand_kind);
            self.bc_check_unbox_op(b, rv.b, cand_kind);
        } else if rv.kind == ir::RV_LEN {
            let pl = b.place(rv.a);
            if pl.base as usize < 256 && !(pl.proj_len == 0 && (*cand_kind)[pl.base as usize] == 1) {
                (*cand_kind)[pl.base as usize] = 0;
            }
            for i in 0..pl.proj_len {
                let pj = b.proj(pl.proj_start + i);
                if pj.kind == ir::PJ_INDEX_OP {
                    self.bc_check_unbox_op(b, pj.data, cand_kind);
                }
            }
        } else if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR || rv.kind == ir::RV_DISCRIMINANT {
            let pl = b.place(rv.a);
            if pl.base as usize < 256 {
                (*cand_kind)[pl.base as usize] = 0;
            }
            for i in 0..pl.proj_len {
                let pj = b.proj(pl.proj_start + i);
                if pj.kind == ir::PJ_INDEX_OP {
                    self.bc_check_unbox_op(b, pj.data, cand_kind);
                }
            }
        } else if rv.kind == ir::RV_SLICE {
            let pl = b.place(rv.a);
            if pl.base as usize < 256 {
                (*cand_kind)[pl.base as usize] = 0;
            }
            self.bc_check_unbox_op(b, rv.b, cand_kind);
            if rv.item.node != ir::IR_NONE {
                self.bc_check_unbox_op(b, rv.item.node, cand_kind);
            }
        } else if ir::has_op_range(&rv) {
            for k in 0..rv.b {
                self.bc_check_unbox_op(b, b.oper_arg((rv.a + k) as usize), cand_kind);
            }
        }
    }

    fn bc_place_touches_unbox(b: &ir::CoreBody, unbox: &BcUnbox, pid: ir::PlaceId) bool {
        return Interp::bc_place_matches(b, pid, unbox, 0);
    }

    fn bc_op_touches_unbox(b: &ir::CoreBody, unbox: &BcUnbox, opid: ir::OperandId) bool {
        return Interp::bc_op_matches(b, opid, unbox, 0);
    }

    fn bc_rv_touches_unbox(b: &ir::CoreBody, unbox: &BcUnbox, rid: ir::RvalueId) bool {
        return Interp::bc_rv_matches(b, rid, unbox, 0);
    }

    pub(module) fn bc_compile(self: &mut Self, b: &ir::CoreBody, prove_mode: bool) vm::BcProg {
        let mut escaped = false;
        let prog = self.bc_compile_inner(b, prove_mode, true, &mut escaped);
        if escaped {
            let mut escaped2 = false;
            return self.bc_compile_inner(b, prove_mode, false, &mut escaped2);
        }
        return prog;
    }

    // Compile Core IR body `b` into a register-based CTFE bytecode `vm::BcProg`.
    //
    // Identifies address-taken locals, plans SROA struct unboxing and flat fixed-array slabs (when `allow_unbox`),
    // assigns unboxed vs boxed `RegMeta` kinds, lowers each block's statements and terminators (folding fast ops
    // and direct VM calls), patches branch jump offsets, and marks `prog.pure` when no boxed escape occurred.
    fn bc_compile_inner(self: &mut Self, b: &ir::CoreBody, prove_mode: bool, allow_unbox: bool, escaped: &mut bool) vm::BcProg {
        // Phase 1: initialize `BcProg`, build contract-skip bitset (`prove_mode`), and mark address-taken locals.
        let mut prog = vm::BcProg::new();
        let nl = b.locals_len();
        let nb = b.blocks_len();
        prog.n_locals = nl as u32;
        prog.n_regs = nl as u32;
        prog.n_returns = b.returns;
        prog.n_args = b.args;
        prog.has_loop = bc_has_back_edge(b);

        let mut skip_bits = Vector::<u64>::new();
        if prove_mode && b.contracts.len() != 0 {
            skip_bits = ir_ct::ghost_blocks(b, true, false);
        }

        let mut addr_taken: [bool; 256] = [false; 256];
        let mut read_cnt: [u32; 256] = [0u32; 256];
        for ri in 0..b.returns as usize {
            if ri < 256 {
                read_cnt[ri] += 1;
            }
        }
        for bi in 0..nb as u32 {
            if skip_bits.len() != 0 && ir::in_blocks(&skip_bits, bi) {
                continue;
            }
            let bb = b.block(bi);
            for si in 0..bb.stmt_len {
                let s = b.stmt(bb.stmt_start + si);
                if s.kind != ir::ST_ASSIGN {
                    continue;
                }
                Interp::bc_count_place(b, s.place, false, &mut read_cnt);
                Interp::bc_count_rv(b, s.rvalue, &mut read_cnt);
                let rv = b.rvalue(s.rvalue);
                if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR || rv.kind == ir::RV_SLICE {
                    let base = b.place(rv.a).base as usize;
                    if base < 256 {
                        addr_taken[base] = true;
                    }
                }
            }
            let t = bb.term;
            if t.kind == ir::TM_SWITCH || t.kind == ir::TM_ASSERT {
                Interp::bc_count_op(b, t.a, &mut read_cnt);
            } else if t.kind == ir::TM_DROP && t.a != ir::IR_NONE {
                Interp::bc_count_place(b, t.a, true, &mut read_cnt);
            } else if t.kind == ir::TM_CALL {
                if t.callee.node == NODE_NONE {
                    Interp::bc_count_op(b, t.a, &mut read_cnt);
                }
                for ai in 0..t.args_len as usize {
                    Interp::bc_count_op(b, b.oper_arg(t.args_start as usize + ai), &mut read_cnt);
                }
                for di in 0..t.dests_len as usize {
                    Interp::bc_count_place(b, b.dest_arg(t.dests_start as usize + di), false, &mut read_cnt);
                }
                let direct_fn = t.callee.node != NODE_NONE && !Ast::in_body(t.callee.node) && t.iface == TYPE_NONE;
                for ai in 0..t.args_len as usize {
                    let op = b.operand(b.oper_arg(t.args_start as usize + ai));
                    if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE {
                        continue;
                    }
                    let pl = b.place(op.data);
                    if pl.proj_len != 0 || pl.base as usize >= 256 {
                        continue;
                    }
                    let mut maybe_ref = !direct_fn;
                    if direct_fn {
                        let da = self.p().module_ast_const(t.callee.module);
                        if da.at_const(t.callee.node).kind == NodeKind::NODE_FUNCTION {
                            let ps = da.ext(t.callee.node).function.params;
                            if ai < ps.len as usize {
                                let pn = da.at_const(da.list(ps)[ai]);
                                if pn.kind == NodeKind::NODE_PARAMETER && pn.as_data.parameter.ty != NODE_NONE {
                                    let pty = self.tof(t.callee.module, da, pn.as_data.parameter.ty);
                                    if pty != TYPE_NONE && self.ref_like(t.callee.module, pty) {
                                        maybe_ref = true;
                                    }
                                }
                            }
                        } else {
                            maybe_ref = true;
                        }
                    }
                    if maybe_ref {
                        addr_taken[pl.base as usize] = true;
                    }
                }
            }
        }

        let mut unbox = BcUnbox {
            sroa_base: [0u8; 256],
            sroa_nf: [0u8; 256],
            flat_slot: [-1i8; 256],
            flat_kind: [0u8; 4],
            flat_bt: [BuiltinType::BT_COUNT; 4],
            flat_len: [0u32; 4],
        };
        let mut cand_kind: [u8; 256] = [0u8; 256];
        let mut cand_arr_len: [u32; 256] = [0u32; 256];
        let mut cand_arr_rk: [u8; 256] = [0u8; 256];
        let mut cand_arr_bt: [BuiltinType; 256] = [BuiltinType::BT_COUNT; 256];
        let mut cand_nf: [u8; 256] = [0u8; 256];
        let mut cand_dm: [ModuleId; 256] = [0u16; 256];
        let mut cand_dn: [NodeId; 256] = [NODE_NONE; 256];
        // Phase 2: plan SROA struct-field registers and up to 4 flat scalar-array slabs for non-address-taken locals.
        let mut any_cand = false;
        if allow_unbox && nl < VM_SCRATCH2 as usize {
            let first_local = (b.returns + b.args) as usize;
            for li in first_local..nl {
                let lc = b.local(li as u32);
                if addr_taken[li] || lc.storage == ir::LS_STATIC_REF || lc.ty == TYPE_NONE || self.ref_like(
                    b.module,
                    lc.ty,
                ) {
                    continue;
                }
                let mut rm: ModuleId = 0;
                let mut rt = TYPE_NONE;
                if !self.rty(b.module, lc.ty, &mut rm, &mut rt) {
                    continue;
                }
                let y = *self.p().module_ast_const(rm).type_at(rt);
                if y.kind == TypeKind::TYPE_ARRAY && !y.arr_sym() {
                    let alen = y.as_data.arr.len;
                    if alen >= 1 && alen <= 65536 && !self.ref_like(rm, y.as_data.arr.elem) {
                        let mut ebt = BuiltinType::BT_COUNT;
                        if self.bt_of(rm, y.as_data.arr.elem, &mut ebt) {
                            let erk = bc_bt_kind(ebt);
                            if erk != vm::RK_BOXED {
                                cand_kind[li] = 1;
                                cand_arr_len[li] = alen;
                                cand_arr_rk[li] = erk;
                                cand_arr_bt[li] = ebt;
                                any_cand = true;
                            }
                        }
                    }
                } else if y.kind == TypeKind::TYPE_STRUCT {
                    let dm = y.module;
                    let dn = y.as_data.decl;
                    let da = self.p().module_ast_const(dm);
                    if da.at_const(dn).kind == NodeKind::NODE_STRUCT && !da.ext_agg(dn).is_union && !self.user_free(
                        dm,
                        dn,
                    ) {
                        let agg = da.ext_agg(dn);
                        let mut nf: u32 = 0;
                        let mut all_scalar = true;
                        for mi in 0..agg.members.len {
                            let fid = da.list(agg.members)[mi as usize];
                            if !agg.is_tuple && da.at_const(fid).kind != NodeKind::NODE_FIELD {
                                continue;
                            }
                            nf += 1;
                            if nf > 8 {
                                all_scalar = false;
                                break;
                            }
                            let ftn = da.member_type_node(fid, agg.is_tuple);
                            let fty = self.tof(dm, da, ftn);
                            let mut fbt = BuiltinType::BT_COUNT;
                            if fty == TYPE_NONE || self.ref_like(dm, fty) || !self.bt_of(dm, fty, &mut fbt) || !(bt_fixed_int(
                                fbt,
                            ) || fbt == BuiltinType::BT_BOOL || fbt == BuiltinType::BT_F32 || fbt == BuiltinType::BT_F64) {
                                all_scalar = false;
                                break;
                            }
                        }
                        if all_scalar && nf >= 1 && nf <= 8 {
                            cand_kind[li] = 2;
                            cand_nf[li] = nf as u8;
                            cand_dm[li] = dm;
                            cand_dn[li] = dn;
                            any_cand = true;
                        }
                    }
                }
            }
        }
        let mut sroa_init_cnt: [u32; 256] = [0u32; 256];
        let mut sroa_init_blk: [u32; 256] = [0u32; 256];
        let mut sroa_init_si: [u32; 256] = [0u32; 256];
        if any_cand {
            for bi in 0..nb as u32 {
                if skip_bits.len() != 0 && ir::in_blocks(&skip_bits, bi) {
                    continue;
                }
                let bb = b.block(bi);
                for si in 0..bb.stmt_len {
                    let s = b.stmt(bb.stmt_start + si);
                    if s.kind != ir::ST_ASSIGN {
                        continue;
                    }
                    let pl = b.place(s.place);
                    let rv = b.rvalue(s.rvalue);
                    let base = pl.base as usize;
                    if base < 256 && cand_kind[base] != 0 {
                        if cand_kind[base] == 1 {
                            if pl.proj_len == 0 {
                                let ok_init = rv.kind == ir::RV_REPEAT || rv.kind == ir::RV_AGGREGATE && rv.c == ir::AGG_ARRAY && rv.b == cand_arr_len[base];
                                if !ok_init {
                                    cand_kind[base] = 0;
                                }
                            } else if pl.proj_len == 1 {
                                let pj = b.proj(pl.proj_start);
                                if pj.kind != ir::PJ_INDEX_CONST && pj.kind != ir::PJ_INDEX_OP || rv.kind != ir::RV_USE {
                                    cand_kind[base] = 0;
                                }
                            } else {
                                cand_kind[base] = 0;
                            }
                        } else if cand_kind[base] == 2 {
                            if pl.proj_len == 0 {
                                if rv.kind == ir::RV_AGGREGATE && rv.c == ir::AGG_STRUCT && rv.b == cand_nf[base] as u32 && !Interp::bc_rv_uses_local(
                                    b,
                                    s.rvalue,
                                    pl.base,
                                ) {
                                    sroa_init_cnt[base] += 1;
                                    sroa_init_blk[base] = bi;
                                    sroa_init_si[base] = si;
                                } else {
                                    cand_kind[base] = 0;
                                }
                            } else if pl.proj_len == 1 {
                                let pj = b.proj(pl.proj_start);
                                let ok_rv = rv.kind == ir::RV_USE || rv.kind == ir::RV_UNARY || rv.kind == ir::RV_BINARY || rv.kind == ir::RV_CAST;
                                if pj.kind != ir::PJ_FIELD || !ok_rv || self.bc_struct_field(b, &pl, &pj) < 0 {
                                    cand_kind[base] = 0;
                                }
                            } else {
                                cand_kind[base] = 0;
                            }
                        }
                    }
                    for pi in 0..pl.proj_len {
                        let pj = b.proj(pl.proj_start + pi);
                        if pj.kind == ir::PJ_INDEX_OP {
                            self.bc_check_unbox_op(b, pj.data, &mut cand_kind);
                        }
                    }
                    self.bc_check_unbox_rv(b, s.rvalue, &mut cand_kind);
                }
                let t = bb.term;
                if t.kind == ir::TM_SWITCH || t.kind == ir::TM_ASSERT {
                    self.bc_check_unbox_op(b, t.a, &mut cand_kind);
                } else if t.kind == ir::TM_CALL {
                    if t.callee.node == NODE_NONE {
                        self.bc_check_unbox_op(b, t.a, &mut cand_kind);
                    }
                    for ai in 0..t.args_len as usize {
                        self.bc_check_unbox_op(b, b.oper_arg(t.args_start as usize + ai), &mut cand_kind);
                    }
                    for di in 0..t.dests_len as usize {
                        self.bc_check_unbox_place(b, b.dest_arg(t.dests_start as usize + di), &mut cand_kind);
                    }
                }
            }
            let first_local = (b.returns + b.args) as usize;
            for li in first_local..nl {
                if cand_kind[li] == 1 {
                    if prog.flat_lens.len() < vm::VM_MAX_FLAT {
                        let slot = prog.flat_lens.len();
                        unbox.flat_slot[li] = slot as i8;
                        unbox.flat_kind[slot] = cand_arr_rk[li];
                        unbox.flat_bt[slot] = cand_arr_bt[li];
                        unbox.flat_len[slot] = cand_arr_len[li];
                        prog.flat_lens.push(cand_arr_len[li]);
                        prog.flat_total += cand_arr_len[li];
                    }
                } else if cand_kind[li] == 2 {
                    if sroa_init_cnt[li] == 1 && Interp::bc_sroa_init_dominates(
                        b,
                        &skip_bits,
                        li as u32,
                        sroa_init_blk[li],
                        sroa_init_si[li],
                    ) {
                        let nf = cand_nf[li] as usize;
                        if prog.n_regs as usize + nf <= VM_SCRATCH2 as usize {
                            unbox.sroa_base[li] = prog.n_regs as u8;
                            unbox.sroa_nf[li] = nf as u8;
                            prog.n_regs += nf as u32;
                        }
                    }
                }
            }
        }

        // Phase 3: classify each local register (`RK_INT`/`RK_BOOL`/`RK_FLOAT`/`RK_BOXED`) and finalize SROA register metadata.
        for li in 0..nl {
            let lc = b.local(li as u32);
            let mut kind = vm::RK_BOXED;
            let mut bt = BuiltinType::BT_COUNT;
            if !addr_taken[li] && lc.storage != ir::LS_STATIC_REF && !self.ref_like(b.module, lc.ty) && self.bt_of(
                b.module,
                lc.ty,
                &mut bt,
            ) {
                kind = bc_bt_kind(bt);
            }
            if kind == vm::RK_BOXED && unbox.flat_slot[li] < 0 && unbox.sroa_base[li] == 0 && !(prove_mode && lc.dkind == ir::LK_GHOST) {
                prog.needs_env = true;
            }
            prog.meta.push(vm::RegMeta { kind: kind, bt: bt, ty: lc.ty });
        }
        if prog.n_regs > prog.n_locals {
            let first_local = (b.returns + b.args) as usize;
            for li in first_local..nl {
                if unbox.sroa_base[li] == 0 {
                    continue;
                }
                let dm = cand_dm[li];
                let dn = cand_dn[li];
                let da = self.p().module_ast_const(dm);
                let agg = da.ext_agg(dn);
                for mi in 0..agg.members.len {
                    let fid = da.list(agg.members)[mi as usize];
                    if !agg.is_tuple && da.at_const(fid).kind != NodeKind::NODE_FIELD {
                        continue;
                    }
                    let ftn = da.member_type_node(fid, agg.is_tuple);
                    let fty = self.tof(dm, da, ftn);
                    let mut fbt = BuiltinType::BT_COUNT;
                    let _ = self.bt_of(dm, fty, &mut fbt);
                    prog.meta.push(vm::RegMeta { kind: bc_bt_kind(fbt), bt: fbt, ty: fty });
                }
            }
        }

        let mut fixups = Vector::<u64>::new();
        // Phase 4: lower each basic block's statements and terminators into bytecode instructions and record jump fixups.
        let mut reads = Vector::<u8>::new();
        for bi in 0..nb as u32 {
            prog.blk_pc.push(prog.code.len() as u32);
            if skip_bits.len() != 0 {
                let past = ir_ct::past_site(b, bi, false);
                if past != bi {
                    if past as usize < nb {
                        Interp::bc_emit_jmp(&mut prog, &mut fixups, past, nb as u32);
                    } else {
                        prog.needs_env = true;
                        prog.code.push(vm::enc(vm::OP_FALLBACK_TERM, 0, 0, 0, 0, bi));
                    }
                    continue;
                }
                if ir::in_blocks(&skip_bits, bi) {
                    continue;
                }
            }
            let bb = b.block(bi);
            let fallthrough = bi + 1;
            let mut si: u32 = 0;
            let mut chunk_first_pc = prog.code.len();
            while si < bb.stmt_len {
                let mut chunk_end = si + vm::VM_BLOCK_CHUNK;
                if chunk_end > bb.stmt_len {
                    chunk_end = bb.stmt_len;
                }
                let mut cost: u32 = 0;
                for k in si..chunk_end {
                    if b.stmt(bb.stmt_start + k).kind == ir::ST_ASSIGN {
                        cost += 1;
                    }
                }
                if chunk_end == bb.stmt_len {
                    cost += 1;
                }
                if cost != 0 {
                    prog.code.push(vm::enc(vm::OP_TICK, 0, 0, 0, 0, cost));
                }
                chunk_first_pc = prog.code.len();
                for k in si..chunk_end {
                    let stmt_idx = bb.stmt_start + k;
                    let s = b.stmt(stmt_idx);
                    if s.kind != ir::ST_ASSIGN {
                        continue;
                    }
                    if !self.bc_try_stmt(b, &mut prog, &unbox, stmt_idx, &read_cnt, chunk_first_pc) {
                        if allow_unbox && (Interp::bc_place_touches_unbox(b, &unbox, s.place) || Interp::bc_rv_touches_unbox(
                            b,
                            &unbox,
                            s.rvalue,
                        )) {
                            *escaped = true;
                            return prog;
                        }
                        prog.needs_env = true;
                        reads.clear();
                        Interp::bc_place_reads(b, &prog, s.place, false, &mut reads);
                        Interp::bc_rv_reads(b, &prog, s.rvalue, &mut reads);
                        Interp::bc_emit_sync_out(&mut prog, &reads);
                        prog.code.push(vm::enc(vm::OP_FALLBACK_STMT, 0, 0, 0, 0, stmt_idx));
                        let dpl = b.place(s.place);
                        if dpl.proj_len == 0 && prog.meta[dpl.base as usize].kind != vm::RK_BOXED {
                            prog.code.push(vm::enc(vm::OP_SYNC_IN, 0, dpl.base as u8, 0, 0, 0));
                        }
                        chunk_first_pc = prog.code.len();
                    }
                }
                si = chunk_end;
            }
            if bb.stmt_len == 0 {
                prog.code.push(vm::enc(vm::OP_TICK, 0, 0, 0, 0, 1));
                chunk_first_pc = prog.code.len();
            }

            let t = bb.term;
            if t.kind == ir::TM_GOTO || t.kind == ir::TM_DROP {
                let tgt = if skip_bits.len() != 0 {
                    ir_ct::past_site(b, t.t0, false)
                } else {
                    t.t0
                };
                if tgt as usize < nb {
                    Interp::bc_emit_jmp(&mut prog, &mut fixups, tgt, fallthrough);
                } else {
                    prog.needs_env = true;
                    prog.code.push(vm::enc(vm::OP_FALLBACK_TERM, 0, 0, 0, 0, bi));
                }
            } else if t.kind == ir::TM_RETURN {
                if b.returns == 0 || b.returns == 1 && prog.meta[0].kind != vm::RK_BOXED {
                    prog.code.push(vm::enc(vm::OP_RET_SCALAR, 0, 0, 0, 0, 0));
                } else {
                    prog.needs_env = true;
                    prog.code.push(vm::enc(vm::OP_RET_FULL, 0, 0, 0, 0, 0));
                }
            } else if t.kind == ir::TM_ASSERT {
                if t.proved == ir::CP_ASSUME {
                    if t.t0 as usize < nb {
                        Interp::bc_emit_jmp(&mut prog, &mut fixups, t.t0, fallthrough);
                    } else {
                        prog.needs_env = true;
                        prog.code.push(vm::enc(vm::OP_FALLBACK_TERM, 0, 0, 0, 0, bi));
                    }
                } else {
                    let saved_code = prog.code.len();
                    let saved_consts = prog.consts.len();
                    let saved_ic = prog.init_consts.len();
                    let mut cr: u8 = 0;
                    let mut ck: u8 = 0;
                    let mut cbt = BuiltinType::BT_COUNT;
                    let mut cty = TYPE_NONE;
                    if t.t0 as usize < nb && self.bc_scalar_op(
                        b,
                        &mut prog,
                        &unbox,
                        t.a,
                        VM_SCRATCH0,
                        true,
                        &mut cr,
                        &mut ck,
                        &mut cbt,
                        &mut cty,
                    ) && ck == vm::RK_BOOL {
                        prog.code.push(vm::enc(vm::OP_ASSERT, 0, cr, 0, 0, bi));
                        Interp::bc_emit_jmp(&mut prog, &mut fixups, t.t0, fallthrough);
                    } else {
                        if allow_unbox && Interp::bc_op_touches_unbox(b, &unbox, t.a) {
                            *escaped = true;
                            return prog;
                        }
                        prog.code.truncate(saved_code);
                        prog.consts.truncate(saved_consts);
                        prog.init_consts.truncate(saved_ic);
                        prog.needs_env = true;
                        reads.clear();
                        Interp::bc_op_reads(b, &prog, t.a, &mut reads);
                        Interp::bc_emit_sync_out(&mut prog, &reads);
                        prog.code.push(vm::enc(vm::OP_FALLBACK_TERM, 0, 0, 0, 0, bi));
                    }
                }
            } else if t.kind == ir::TM_SWITCH {
                let mut lowered = false;
                if t.sw_len == 1 && t.t0 as usize < nb {
                    let pair = b.switch_pair(t.sw_start as usize);
                    let pval = (pair >> 32) as u32;
                    let ptgt = (pair & 0xFFFFFFFFu64) as u32;
                    if ptgt as usize < nb {
                        let saved_code = prog.code.len();
                        let saved_consts = prog.consts.len();
                        let saved_ic = prog.init_consts.len();
                        let mut dr: u8 = 0;
                        let mut dk: u8 = 0;
                        let mut dbt = BuiltinType::BT_COUNT;
                        let mut dty = TYPE_NONE;
                        if self.bc_scalar_op(
                            b,
                            &mut prog,
                            &unbox,
                            t.a,
                            VM_SCRATCH0,
                            true,
                            &mut dr,
                            &mut dk,
                            &mut dbt,
                            &mut dty,
                        ) {
                            let is_bool = dk == vm::RK_BOOL;
                            let is_narrow_int = dk == vm::RK_INT && bt_bits(dbt, self.pw()) <= 32;
                            let mut j_is_nz = false;
                            let mut j_tgt: u32 = 0;
                            let mut else_tgt: u32 = fallthrough;
                            if (is_bool || is_narrow_int) && pval == 0 {
                                if t.t0 == fallthrough {
                                    j_is_nz = false;
                                    j_tgt = ptgt;
                                } else if ptgt == fallthrough {
                                    j_is_nz = true;
                                    j_tgt = t.t0;
                                } else {
                                    j_is_nz = false;
                                    j_tgt = ptgt;
                                    else_tgt = t.t0;
                                }
                                lowered = true;
                            } else if is_bool && pval == 1 {
                                if t.t0 == fallthrough {
                                    j_is_nz = true;
                                    j_tgt = ptgt;
                                } else if ptgt == fallthrough {
                                    j_is_nz = false;
                                    j_tgt = t.t0;
                                } else {
                                    j_is_nz = true;
                                    j_tgt = ptgt;
                                    else_tgt = t.t0;
                                }
                                lowered = true;
                            }
                            if lowered {
                                let mut fused = false;
                                if is_bool && prog.code.len() == saved_code && saved_code > chunk_first_pc && dr as u32 >= b.returns + b.args && dr as usize < nl && b.local(
                                    dr,
                                ).dkind == ir::LK_NONE && read_cnt[dr as usize] == 1 {
                                    let prev_pc = saved_code - 1;
                                    let prev = prog.code[prev_pc];
                                    let pop = (prev & 63) as u8;
                                    let pdst = (prev >> 8 & 0xFF) as u8;
                                    let ps1 = (prev >> 16 & 0xFF) as u8;
                                    let ps2 = (prev >> 24 & 0xFF) as u8;
                                    if pdst == dr {
                                        if !j_is_nz && pop == vm::OP_LT_S {
                                            prog.code.set(prev_pc, vm::enc(vm::OP_JLE_S, 0, 0, ps2, ps1, 0));
                                            fixups.push(prev_pc as u64 << 32 | j_tgt as u64);
                                            fused = true;
                                        } else if !j_is_nz && pop == vm::OP_LT_U {
                                            prog.code.set(prev_pc, vm::enc(vm::OP_JGE_U, 0, 0, ps1, ps2, 0));
                                            fixups.push(prev_pc as u64 << 32 | j_tgt as u64);
                                            fused = true;
                                        } else if j_is_nz && pop == vm::OP_LE_S {
                                            prog.code.set(prev_pc, vm::enc(vm::OP_JLE_S, 0, 0, ps1, ps2, 0));
                                            fixups.push(prev_pc as u64 << 32 | j_tgt as u64);
                                            fused = true;
                                        } else if j_is_nz && pop == vm::OP_LE_U {
                                            prog.code.set(prev_pc, vm::enc(vm::OP_JGE_U, 0, 0, ps2, ps1, 0));
                                            fixups.push(prev_pc as u64 << 32 | j_tgt as u64);
                                            fused = true;
                                        }
                                    }
                                }
                                if !fused {
                                    let pc = prog.code.len() as u32;
                                    prog.code.push(vm::enc(pick(j_is_nz, vm::OP_JNZ, vm::OP_JZ), 0, dr, 0, 0, 0));
                                    fixups.push(pc as u64 << 32 | j_tgt as u64);
                                }
                                if else_tgt != fallthrough {
                                    Interp::bc_emit_jmp(&mut prog, &mut fixups, else_tgt, fallthrough);
                                }
                            }
                        }
                        if !lowered {
                            prog.code.truncate(saved_code);
                            prog.consts.truncate(saved_consts);
                            prog.init_consts.truncate(saved_ic);
                        }
                    }
                }
                if !lowered {
                    if allow_unbox && Interp::bc_op_touches_unbox(b, &unbox, t.a) {
                        *escaped = true;
                        return prog;
                    }
                    prog.needs_env = true;
                    reads.clear();
                    Interp::bc_op_reads(b, &prog, t.a, &mut reads);
                    Interp::bc_emit_sync_out(&mut prog, &reads);
                    prog.code.push(vm::enc(vm::OP_FALLBACK_TERM, 0, 0, 0, 0, bi));
                }
            } else if t.kind == ir::TM_CALL {
                let can_fast = t.t0 as usize < nb && self.bc_try_fast_op(
                    b,
                    &mut prog,
                    &unbox,
                    &t,
                    &read_cnt,
                    chunk_first_pc,
                    &mut fixups,
                    fallthrough,
                );
                let can_direct = !can_fast && t.t0 as usize < nb && self.bc_try_direct_call(
                    b,
                    &mut prog,
                    &unbox,
                    bi,
                    &t,
                    &mut fixups,
                    fallthrough,
                );
                if !can_fast && !can_direct {
                    if allow_unbox {
                        if t.callee.node == NODE_NONE && Interp::bc_op_touches_unbox(b, &unbox, t.a) {
                            *escaped = true;
                            return prog;
                        }
                        for ai in 0..t.args_len {
                            if Interp::bc_op_touches_unbox(b, &unbox, b.oper_arg((t.args_start + ai) as usize)) {
                                *escaped = true;
                                return prog;
                            }
                        }
                        for di in 0..t.dests_len {
                            if Interp::bc_place_touches_unbox(b, &unbox, b.dest_arg((t.dests_start + di) as usize)) {
                                *escaped = true;
                                return prog;
                            }
                        }
                    }
                    prog.needs_env = true;
                    prog.is_leaf = false;
                    reads.clear();
                    if t.callee.node == NODE_NONE {
                        Interp::bc_op_reads(b, &prog, t.a, &mut reads);
                    }
                    for ai in 0..t.args_len {
                        Interp::bc_op_reads(b, &prog, b.oper_arg((t.args_start + ai) as usize), &mut reads);
                    }
                    for di in 0..t.dests_len {
                        Interp::bc_place_reads(b, &prog, b.dest_arg((t.dests_start + di) as usize), false, &mut reads);
                    }
                    Interp::bc_emit_sync_out(&mut prog, &reads);
                    if t.t0 as usize < nb {
                        prog.code.push(vm::enc(vm::OP_FALLBACK_TERM, 1, 0, 0, 0, bi));
                        for di in 0..t.dests_len {
                            let dp = b.place(b.dest_arg((t.dests_start + di) as usize));
                            if dp.proj_len == 0 && prog.meta[dp.base as usize].kind != vm::RK_BOXED {
                                prog.code.push(vm::enc(vm::OP_SYNC_IN, 0, dp.base as u8, 0, 0, 0));
                            }
                        }
                        Interp::bc_emit_jmp(&mut prog, &mut fixups, t.t0, fallthrough);
                    } else {
                        prog.code.push(vm::enc(vm::OP_FALLBACK_TERM, 0, 0, 0, 0, bi));
                    }
                }
            } else {
                prog.needs_env = true;
                prog.code.push(vm::enc(vm::OP_FALLBACK_TERM, 0, 0, 0, 0, bi));
            }
        }

        // Phase 5: backpatch relative block-branch offsets and record whether the compiled program stays purely unboxed.
        for fi in 0..fixups.len() {
            let fx = fixups[fi];
            let jpc = (fx >> 32) as usize;
            let tblk = (fx & 0xFFFFFFFFu64) as usize;
            let tpc = prog.blk_pc[tblk];
            let off = (tpc as i32 - jpc as i32) as u32;
            prog.code.set(jpc, prog.code[jpc] & 0xFFFFFFFFu64 | off as u64 << 32);
        }

        let mut pure = !prog.needs_env && prog.flat_lens.len() == 0 && prog.n_returns <= 1 && prog.consts.len() == 0 && prog.n_regs as usize + prog.init_consts.len() <= 64;
        if pure && prog.n_returns == 1 && prog.meta[0].kind == vm::RK_BOXED {
            pure = false;
        }
        if pure {
            for ai in 0..prog.n_args as usize {
                let li = prog.n_returns as usize + ai;
                if li >= nl || prog.meta[li].kind == vm::RK_BOXED {
                    pure = false;
                    break;
                }
            }
        }
        prog.pure_scalar = pure;
        return prog;
    }

    @cold
    const fn bc_finish_trap(self: &mut Self, b: &ir::CoreBody, st_vm: &vm::VmState, st: u32) {
        if st == vm::VM_TRAP_OVF {
            self.it_trap(IT_TRAP_UB_OVERFLOW, "arithmetic overflow");
        } else if st == vm::VM_TRAP_DIV0 {
            self.it_trap(IT_TRAP_UB_DIV_ZERO, "division by zero");
        } else if st == vm::VM_TRAP_SHIFT {
            self.it_trap(IT_TRAP_UB_SHIFT, "shift out of range");
        } else if st == vm::VM_TRAP_ASSERT {
            if self.pa_on && !self.failed {
                let blk = st_vm.aux_u32;
                self.assert_failed(b, blk, b.block(blk).term.span);
            }
            let _ = self.bail();
        } else if st == vm::VM_TRAP_OOB {
            self.it_trap(IT_TRAP_UB_OOB, "out-of-bounds access");
        } else if st == vm::VM_TRAP_IDX_OOB {
            self.it_trap(IT_TRAP_UB_OOB, "index out of bounds");
        } else if st == vm::VM_FAIL && !self.failed {
            let _ = self.bail();
        }
    }

    fn bc_flush_inline_refs(self: &mut Self, prog: &vm::BcProg, ref_mask: u64) {
        let mut rm = ref_mask >> 1;
        if rm == 0 || self.reads == null && self.rd_cap == 0 && !(self.dyn_rec && self.cur_item != loader::ITEM_NONE) {
            return;
        }
        let mut idx: usize = 0;
        while rm != 0 {
            if (rm & 1) != 0 {
                let d = *prog.inline_refs.at(idx);
                self.note_read(d.module, d.node);
                self.note_body_edge(d.module, d.node);
            }
            rm >>= 1;
            idx += 1;
        }
    }

    // Execute compiled CTFE bytecode `prog_ptr` for body `b` with arguments `args` in the register VM.
    //
    // Initializes optional boxed frame `env`, scalar register file, constant pool tail, and flat array slabs,
    // drives `vm::enter` in step-budget slices (servicing `VM_YIELD` bailouts for boxed ops/calls), flushes
    // inline ref mutations, and unboxes or reports traps on completion.
    pub(module) fn bc_run(self: &mut Self, b: &ir::CoreBody, prog_ptr: *mut vm::BcProg, args: &Vector<IVal>) IVal {
        // Phase 1: allocate optional boxed frame `env`, load arguments into scalar/boxed slots, and seed constant tail.
        let prog = unsafe &*prog_ptr;
        let mut env: u32 = 0;
        let mut env_slots: *mut void = null;
        if prog.needs_env {
            env = self.obj_new(b.locals_len() as u32);
            if env == 0 {
                return none();
            }
            self.obj_mut(env).frame = 1;
            env_slots = self.obj_mut(env).slots.as_mut_ptr();
        }
        self.in_run += 1;
        let mut regs: [u64; 256] = [0u64; 256];
        for i in 0..args.len() {
            let li = b.returns as usize + i;
            if li >= b.locals_len() {
                continue;
            }
            let rm = *prog.meta.at(li);
            let a0 = *args.at(i);
            if rm.kind != vm::RK_BOXED {
                let mut u: u64 = 0;
                if !vm_val_to_u64(rm.kind, a0, &mut u) {
                    self.in_run -= 1;
                    return self.run_interp(b, args);
                }
                regs[li] = u;
            } else {
                let lty = b.local(li as u32).ty;
                let mut av = if a0.kind != IV_OBJ && a0.kind != IV_STR && a0.kind != IV_PTR {
                    a0
                } else if self.ref_like(b.module, lty) {
                    a0
                } else {
                    self.obj_clone(a0, 0)
                };
                if av.kind == IV_OBJ || av.kind == IV_PTR {
                    av = self.maybe_slice_wrap(b.module, lty, av);
                }
                self.obj_mut(env).slots.set(li, av);
                env_slots = self.obj_mut(env).slots.as_mut_ptr();
            }
        }
        if self.failed {
            self.in_run -= 1;
            return none();
        }
        let nr = prog.n_regs as usize;
        for i in 0..prog.init_consts.len() {
            regs[nr + i] = *prog.init_consts.at(i);
        }
        // Phase 2: allocate backing slab for flat unboxed arrays (`prog.flat_total`) and build `VmState`.
        let mut flat_slab = Vector::<u64>::new();
        let mut flat_base: [*mut u64; 4] = [null as *mut u64; 4];
        if prog.flat_total != 0 {
            flat_slab.resize_default(prog.flat_total as usize);
            let sp = flat_slab.as_mut_ptr();
            let mut off: usize = 0;
            for fi in 0..prog.flat_lens.len() {
                flat_base[fi] = unsafe {
                    sp + off
                };
                off += prog.flat_lens[fi] as usize;
            }
        }
        let base_ip = prog.code.as_ptr();
        let entry_pc = prog.blk_pc[b.entry as usize] as usize;
        let rem_init = if self.steps >= self.max_steps {
            0u32
        } else {
            self.max_steps - self.steps
        };
        let mut slice = if rem_init < vm::VM_SLICE as u32 {
            rem_init as i32
        } else {
            vm::VM_SLICE
        };
        let mut vm_st = vm::VmState {
            ctx: self,
            body: b,
            env: env,
            env_slots: env_slots,
            consts: prog.consts.as_ptr(),
            ip_base: base_ip,
            ip_out: base_ip,
            steps_left: slice,
            aux_u32: 0,
            ref_mask: 0,
            prog: prog_ptr,
            fm_refused: self.fm_refused(),
            flat_arrs: [vm::FlatArr { ptr: null, len: 0 }; 4],
            flat_base: flat_base,
        };
        let tab = (&self.bc_tab) as *const vm::OpTab;
        let mut cur_ip = unsafe {
            base_ip + entry_pc
        };
        // Phase 3: run the VM dispatch loop across step slices, servicing `VM_YIELD` fallbacks into the interpreter.
        let mut st = vm::VM_RET;
        loop {
            vm_st.steps_left = slice;
            st = vm::enter(&mut vm_st, cur_ip, &mut regs[0], tab);
            let used = (slice - vm_st.steps_left) as u32;
            self.steps += used;
            self.ticks += used;
            if st != vm::VM_YIELD {
                break;
            }
            if self.steps > self.max_steps {
                self.steps = self.max_steps + 1;
                self.it_trap(IT_TRAP_BUDGET_STEPS, "const-eval step budget exceeded");
                st = vm::VM_FAIL;
                break;
            }
            if loader::stop_now() {
                self.it_trap(IT_TRAP_BUDGET_STEPS, "the API request that runs the evaluation stopped it");
                st = vm::VM_FAIL;
                break;
            }
            let rem_b = self.max_steps - self.steps;
            slice = if rem_b < vm::VM_SLICE as u32 {
                if rem_b == 0 {
                    1
                } else {
                    rem_b as i32
                }
            } else {
                vm::VM_SLICE
            };
            cur_ip = vm_st.ip_out;
        }
        // Phase 4: flush inline ref writes, convert VM traps into CTFE diagnostics, and extract return value(s).
        self.bc_flush_inline_refs(prog, vm_st.ref_mask);
        if st != vm::VM_RET {
            self.bc_finish_trap(b, &vm_st, st);
            self.in_run -= 1;
            return none();
        }
        let mut r = iv_unit();
        if b.returns == 0 {
            self.rets.truncate(0);
        } else if b.returns == 1 && prog.meta[0].kind != vm::RK_BOXED {
            let rm0 = *prog.meta.at(0);
            r = vm_u64_to_val(b.module, rm0.kind, rm0.ty, regs[0]);
            self.rets.truncate(0);
            self.rets.push(r);
        } else if self.rets.len() != 0 {
            r = *self.rets.at(0);
        }
        self.in_run -= 1;
        if self.failed {
            return none();
        }
        return r;
    }
}
