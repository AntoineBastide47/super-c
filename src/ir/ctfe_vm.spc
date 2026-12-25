// Register-based threaded bytecode VM for Core IR compile-time evaluation (`ir::interp`).
// Executes fixed-width 64-bit instructions `(op:6 | sub:2 | dst:8 | s1:8 | s2:8 | imm32:32)`
// via 5-argument tail-call dispatch `(vm, ip, regs, tab, ins)` through `OpTab.ops[op]`.
// `OP_TICK` yields every `VM_SLICE` steps so `-O0` and wasm32 builds keep stack depth strictly bounded.
import ast::ast as *;
import math;

pub(package) const VM_MAX_REGS: usize = 256;
pub(package) const VM_MAX_FLAT: usize = 4;
pub(package) const VM_SLICE: i32 = 256;
pub(package) const VM_BLOCK_CHUNK: u32 = 64;

/// Register representation classes for `CoreBody` locals in `RegMeta.kind`.
pub(package) const RK_BOXED: u8 = 0; /// authoritative value lives in `env.slots[r]`
pub(package) const RK_INT: u8 = 1; /// canonical i64 bits in `regs[r]`
pub(package) const RK_BOOL: u8 = 2; /// 0 or 1 in `regs[r]`
pub(package) const RK_F64: u8 = 3; /// IEEE-754 f64 bits in `regs[r]`
pub(package) const RK_F32: u8 = 4; /// raw IEEE-754 f32 bits in low 32 bits of `regs[r]` (preserves sNaN)

pub(package) const VM_RET: u32 = 0;
pub(package) const VM_YIELD: u32 = 1;
pub(package) const VM_TRAP_OVF: u32 = 2;
pub(package) const VM_TRAP_DIV0: u32 = 3;
pub(package) const VM_TRAP_SHIFT: u32 = 4;
pub(package) const VM_TRAP_ASSERT: u32 = 5;
pub(package) const VM_FAIL: u32 = 6;
pub(package) const VM_TRAP_OOB: u32 = 7;
pub(package) const VM_TRAP_IDX_OOB: u32 = 8;

pub(package) const OP_RET_SCALAR: u8 = 0;
pub(package) const OP_RET_FULL: u8 = 1;
pub(package) const OP_TICK: u8 = 2;
pub(package) const OP_JMP: u8 = 3;
pub(package) const OP_JZ: u8 = 4;
pub(package) const OP_JNZ: u8 = 5;
pub(package) const OP_ASSERT: u8 = 6;
pub(package) const OP_MOV: u8 = 7;
pub(package) const OP_CONST_32: u8 = 8;
pub(package) const OP_JLE_S: u8 = 9;
pub(package) const OP_CONST_POOL: u8 = 10;
pub(package) const OP_BOOL_NOT: u8 = 11;
pub(package) const OP_ADD_I64: u8 = 12;
pub(package) const OP_SUB_I64: u8 = 13;
pub(package) const OP_MUL_I64: u8 = 14;
pub(package) const OP_ADD_U64: u8 = 15;
pub(package) const OP_SUB_U64: u8 = 16;
pub(package) const OP_MUL_U64: u8 = 17;
pub(package) const OP_ARITH_NARROW: u8 = 18;
pub(package) const OP_DIV: u8 = 19;
pub(package) const OP_REM: u8 = 20;
pub(package) const OP_FLAT_GET: u8 = 21;
pub(package) const OP_FLAT_SET: u8 = 22;
pub(package) const OP_NEG_S: u8 = 23;
pub(package) const OP_AND: u8 = 24;
pub(package) const OP_OR: u8 = 25;
pub(package) const OP_XOR: u8 = 26;
pub(package) const OP_BITNOT: u8 = 27;
pub(package) const OP_SHL: u8 = 28;
pub(package) const OP_SHR: u8 = 29;
pub(package) const OP_EQ: u8 = 30;
pub(package) const OP_NE: u8 = 31;
pub(package) const OP_LT_S: u8 = 32;
pub(package) const OP_LE_S: u8 = 33;
pub(package) const OP_LT_U: u8 = 34;
pub(package) const OP_LE_U: u8 = 35;
pub(package) const OP_WADD_64: u8 = 36;
pub(package) const OP_WSUB_64: u8 = 37;
pub(package) const OP_WMUL_64: u8 = 38;
pub(package) const OP_WADD_32: u8 = 39;
pub(package) const OP_WSUB_32: u8 = 40;
pub(package) const OP_WMUL_32: u8 = 41;
pub(package) const OP_ROTL: u8 = 42;
pub(package) const OP_ROTR: u8 = 43;
pub(package) const OP_BITOP: u8 = 44;
pub(package) const OP_CAST_INT: u8 = 45;
pub(package) const OP_TO_FLOAT: u8 = 46;
pub(package) const OP_JGE_U: u8 = 47;
pub(package) const OP_FADD: u8 = 48;
pub(package) const OP_FSUB: u8 = 49;
pub(package) const OP_FMUL: u8 = 50;
pub(package) const OP_FDIV: u8 = 51;
pub(package) const OP_FREM: u8 = 52;
pub(package) const OP_FNEG: u8 = 53;
pub(package) const OP_FCMP: u8 = 54;
pub(package) const OP_SYNC_OUT: u8 = 55;
pub(package) const OP_SYNC_IN: u8 = 56;
pub(package) const OP_IDX_GET: u8 = 57;
pub(package) const OP_IDX_SET: u8 = 58;
pub(package) const OP_FIELD_GET: u8 = 59;
pub(package) const OP_FIELD_SET: u8 = 60;
pub(package) const OP_FALLBACK_STMT: u8 = 61;
pub(package) const OP_FALLBACK_TERM: u8 = 62;
pub(package) const OP_CALL_DIRECT: u8 = 63;

pub(package) const BO_WADD: u8 = 1;
pub(package) const BO_WSUB: u8 = 2;
pub(package) const BO_WMUL: u8 = 3;
pub(package) const BO_WNEG: u8 = 4;
pub(package) const BO_WSHL: u8 = 5;
pub(package) const BO_WSHR: u8 = 6;
pub(package) const BO_SADD: u8 = 7;
pub(package) const BO_SSUB: u8 = 8;
pub(package) const BO_SMUL: u8 = 9;
pub(package) const BO_CTZ: u8 = 10;
pub(package) const BO_CLZ: u8 = 11;
pub(package) const BO_POPCNT: u8 = 12;

/// Pack one 64-bit bytecode instruction word `(op:6 | sub:2 | dst:8 | s1:8 | s2:8 | imm32:32)`.
pub(package) const fn enc(op: u8, sub: u8, dst: u8, s1: u8, s2: u8, imm: u32) u64 {
    return (op & 63) as u64 | (sub & 3) as u64 << 6 | dst as u64 << 8 | s1 as u64 << 16 | s2 as u64 << 24 | imm as u64 << 32;
}

/// Static type classification of one CTFE VM virtual register (`RK_*` kind, builtin width, and `TypeId`).
pub(package) struct RegMeta {
    pub(package) kind: u8, // `RK_*` scalar/float/env-slot/flat-array register representation
    pub(package) bt: BuiltinType,
    pub(package) ty: TypeId,
}

/// Cached direct `const fn` call site; `bidx` is `-1` unresolved or `-2` permanently fallback.
pub(package) struct BcCallSite {
    pub(package) blk: u32,
    pub(package) fm: ModuleId,
    pub(package) fnode: NodeId,
    pub(package) dst_reg: u8,
    pub(package) dst_kind: u8,
    pub(package) argc: u8,
    pub(package) has_dst: bool,
    pub(package) is_constfn: bool,
    pub(package) args: [u8; 4],
    pub(package) arg_kinds: [u8; 4],
    pub(package) arg_tys: [TypeId; 4],
    pub(package) dst_ty: TypeId,
    pub(package) bidx: i64,
}

/// Compiled bytecode program for one `CoreBody`, with preloaded constants and flat-array metadata.
pub(package) struct BcProg {
    pub(package) code: Vector<u64>,
    pub(package) consts: Vector<u64>,
    pub(package) init_consts: Vector<u64>,
    pub(package) blk_pc: Vector<u32>,
    pub(package) meta: Vector<RegMeta>,
    pub(package) calls: Vector<BcCallSite>,
    pub(package) inline_refs: Vector<DefId>,
    pub(package) flat_lens: Vector<u32>,
    pub(package) flat_total: u32,
    pub(package) n_locals: u32,
    pub(package) n_regs: u32,
    pub(package) n_returns: u32,
    pub(package) n_args: u32,
    pub(package) needs_env: bool,
    pub(package) has_float: bool,
    pub(package) has_loop: bool,
    pub(package) is_leaf: bool,
    pub(package) pure_scalar: bool,
}

extend BcProg {
    pub(package) fn new() BcProg {
        return BcProg {
            code: Vector::<u64>::new(),
            consts: Vector::<u64>::new(),
            init_consts: Vector::<u64>::new(),
            blk_pc: Vector::<u32>::new(),
            meta: Vector::<RegMeta>::new(),
            calls: Vector::<BcCallSite>::new(),
            inline_refs: Vector::<DefId>::new(),
            flat_lens: Vector::<u32>::new(),
            flat_total: 0,
            n_locals: 0,
            n_regs: 0,
            n_returns: 0,
            n_args: 0,
            needs_env: false,
            has_float: false,
            has_loop: false,
            is_leaf: true,
            pure_scalar: false,
        };
    }
}

/// Unboxed contiguous `u64` array buffer pinned into `VmState.flat_arrs` for O(1) bounds-checked
/// scalar array loads/stores without touching the boxed CTFE `Value` heap.
pub(package) struct FlatArr {
    pub(package) ptr: *mut u64, // mutable slice into caller-owned flat scratch buffer
    pub(package) len: u64,
}

/// Runtime dispatch state passed to every threaded opcode handler.
/// `env_slots` must be refreshed after any allocating fallback; `ref_mask` bit `k + 1` records
/// execution of inlined `std::core` fast-op `inline_refs[k]`.
pub(package) struct VmState {
    pub(package) ctx: *mut void,
    pub(package) body: *const void,
    pub(package) env: u32,
    pub(package) env_slots: *mut void,
    pub(package) consts: *const u64,
    pub(package) ip_base: *const u64,
    pub(package) ip_out: *const u64,
    pub(package) steps_left: i32,
    pub(package) aux_u32: u32,
    pub(package) ref_mask: u64,
    pub(package) prog: *mut BcProg,
    pub(package) fm_refused: bool,
    pub(package) flat_arrs: [FlatArr; 4],
    pub(package) flat_base: [*mut u64; 4],
}

/// Threaded opcode handler signature; `ins` holds the pre-fetched instruction word at `*ip`.
pub(package) type OpFn = fn(*mut VmState, *const u64, *mut u64, *const OpTab, u64) u32;

/// 64-entry threaded dispatch jump table indexed by the low 6-bit opcode of each bytecode word.
pub(package) struct OpTab {
    pub(package) ops: [OpFn; 64],
}

const fn wrap_bits(v: i64, bits: u32, signed: bool) u64 {
    if bits >= 64 {
        return v as u64;
    }
    let mask = (1u64 << bits as u64) - 1u64;
    let u = v as u64 & mask;
    if !signed {
        return u;
    }
    let sign = 1u64 << (bits - 1) as u64;
    if (u & sign) != 0 {
        return u | ~mask;
    }
    return u;
}

const fn fits_bits(v: i64, bits: u32, signed: bool) bool {
    if bits >= 64 {
        return true;
    }
    if !signed {
        return v >= 0 && v as u64 < 1u64 << bits as u64;
    }
    let lo = (1u64 << (bits - 1) as u64).wrapping_neg() as i64;
    let hi = ((1u64 << (bits - 1) as u64) - 1u64) as i64;
    return v >= lo && v <= hi;
}

const fn quiet_nan_bits(a: f64, b: f64) f64 {
    if a != a {
        return f64::from_bits(a.to_bits() | 0x8000000000000u64);
    }
    if b != b {
        return f64::from_bits(b.to_bits() | 0x8000000000000u64);
    }
    return f64::from_bits(0x7FF8000000000000u64);
}

// Safety invariant shared by all threaded opcode handlers below: bytecode compilation in `ir::interp`
// guarantees `ip` stays within `BcProg.code` (terminated by return/fallback), every register index
// is in `0..VM_MAX_REGS`, `vm` and `tab` are valid for the call, and flat-array indices are bounds-checked.
const fn op_ret_scalar(_vm: *mut VmState, _ip: *const u64, _regs: *mut u64, _tab: *const OpTab, _ins: u64) u32 {
    return VM_RET;
}

fn op_tick(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let cost = (ins >> 32) as i32;
    let rem = unsafe (*vm).steps_left.wrapping_sub(cost);
    unsafe (*vm).steps_left = rem;
    let nip = unsafe {
        ip + 1
    };
    if rem <= 0 {
        unsafe (*vm).ip_out = nip;
        return VM_YIELD;
    }
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_jmp(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let off = ((ins >> 32) as i32) as isize;
    let nip = unsafe {
        ip + off
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_jz(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let r = (ins >> 8 & 0xFF) as usize;
    let nip = if unsafe regs[r] == 0 {
        unsafe {
            ip + ((ins >> 32) as i32) as isize
        }
    } else {
        unsafe {
            ip + 1
        }
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_jnz(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let r = (ins >> 8 & 0xFF) as usize;
    let nip = if unsafe regs[r] != 0 {
        unsafe {
            ip + ((ins >> 32) as i32) as isize
        }
    } else {
        unsafe {
            ip + 1
        }
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_assert(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let sub = (ins >> 6 & 3) as u8;
    let dst = (ins >> 8 & 0xFF) as usize;
    if sub == 0 {
        if unsafe regs[dst] == 0 {
            unsafe (*vm).aux_u32 = (ins >> 32) as u32;
            return VM_TRAP_ASSERT;
        }
    } else if sub == 1 {
        let s1 = (ins >> 16 & 0xFF) as usize;
        let s2 = (ins >> 24 & 0xFF) as usize;
        let idx = unsafe regs[s1];
        if idx >= unsafe regs[s2] {
            return VM_TRAP_IDX_OOB;
        }
        unsafe {
            regs[dst] = idx;
        }
    } else if sub == 2 {
        let slot = (ins >> 16 & 3) as usize;
        let fa = unsafe (*vm).flat_arrs[slot];
        if fa.ptr == null {
            return VM_FAIL;
        }
        unsafe {
            regs[dst] = fa.len;
        }
    } else {
        let s1 = (ins >> 16 & 0xFF) as usize;
        let slot = (ins >> 24 & 3) as usize;
        let fa = unsafe (*vm).flat_arrs[slot];
        if fa.ptr == null {
            return VM_FAIL;
        }
        let idx = unsafe regs[s1];
        if idx >= fa.len {
            return VM_TRAP_IDX_OOB;
        }
        unsafe {
            regs[dst] = idx;
        }
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_mov(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    unsafe {
        regs[dst] = regs[s1];
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_const_32(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let dst = (ins >> 8 & 0xFF) as usize;
    let v = if (ins >> 6 & 1) != 0 {
        (((ins >> 32) as i32) as i64) as u64
    } else {
        ((ins >> 32) as u32) as u64
    };
    unsafe {
        regs[dst] = v;
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_jle_s(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let s1 = (ins >> 16 & 0xFF) as usize;
    let s2 = (ins >> 24 & 0xFF) as usize;
    let nip = if (unsafe regs[s1]) as i64 <= (unsafe regs[s2]) as i64 {
        unsafe {
            ip + ((ins >> 32) as i32) as isize
        }
    } else {
        unsafe {
            ip + 1
        }
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_const_pool(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let dst = (ins >> 8 & 0xFF) as usize;
    let idx = ((ins >> 32) as u32) as usize;
    unsafe {
        regs[dst] = (*vm).consts[idx];
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_bool_not(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    unsafe {
        regs[dst] = (regs[s1] == 0) as u64;
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_add_i64(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let s2 = (ins >> 24 & 0xFF) as usize;
    let (v, o) = ((unsafe regs[s1]) as i64).overflowing_add((unsafe regs[s2]) as i64);
    if o {
        return VM_TRAP_OVF;
    }
    unsafe {
        regs[dst] = v as u64;
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_sub_i64(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let s2 = (ins >> 24 & 0xFF) as usize;
    let (v, o) = ((unsafe regs[s1]) as i64).overflowing_sub((unsafe regs[s2]) as i64);
    if o {
        return VM_TRAP_OVF;
    }
    unsafe {
        regs[dst] = v as u64;
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_mul_i64(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let s2 = (ins >> 24 & 0xFF) as usize;
    let (v, o) = ((unsafe regs[s1]) as i64).overflowing_mul((unsafe regs[s2]) as i64);
    if o {
        return VM_TRAP_OVF;
    }
    unsafe {
        regs[dst] = v as u64;
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_add_u64(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let s2 = (ins >> 24 & 0xFF) as usize;
    let a = unsafe regs[s1];
    let b = unsafe regs[s2];
    let v = a.wrapping_add(b);
    if v < a {
        return VM_TRAP_OVF;
    }
    unsafe {
        regs[dst] = v;
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_sub_u64(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let s2 = (ins >> 24 & 0xFF) as usize;
    let a = unsafe regs[s1];
    let b = unsafe regs[s2];
    if b > a {
        return VM_TRAP_OVF;
    }
    unsafe {
        regs[dst] = a.wrapping_sub(b);
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_mul_u64(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let s2 = (ins >> 24 & 0xFF) as usize;
    let (v, o) = (unsafe regs[s1]).overflowing_mul(unsafe regs[s2]);
    if o {
        return VM_TRAP_OVF;
    }
    unsafe {
        regs[dst] = v;
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_arith_narrow(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let sub = (ins >> 6 & 3) as u8;
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let s2 = (ins >> 24 & 0xFF) as usize;
    let imm = (ins >> 32) as u32;
    let bits = imm & 0xFF;
    let signed = (imm >> 8 & 1) != 0;
    let a = (unsafe regs[s1]) as i64;
    let b = (unsafe regs[s2]) as i64;
    let v = if sub == 0 {
        let (r, o) = a.overflowing_add(b);
        if o {
            return VM_TRAP_OVF;
        }
        r
    } else if sub == 1 {
        let (r, o) = a.overflowing_sub(b);
        if o {
            return VM_TRAP_OVF;
        }
        r
    } else {
        let (r, o) = a.overflowing_mul(b);
        if o {
            return VM_TRAP_OVF;
        }
        r
    };
    if !fits_bits(v, bits, signed) {
        return VM_TRAP_OVF;
    }
    unsafe {
        regs[dst] = v as u64;
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_div(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let signed = (ins >> 6 & 1) != 0;
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let s2 = (ins >> 24 & 0xFF) as usize;
    if signed {
        let bits = (ins >> 32) as u32;
        let a = (unsafe regs[s1]) as i64;
        let b = (unsafe regs[s2]) as i64;
        if b == 0 {
            return VM_TRAP_DIV0;
        }
        let tmin = (1u64 << (bits - 1) as u64).wrapping_neg() as i64;
        if b == -1 && a == tmin {
            return VM_TRAP_OVF;
        }
        unsafe {
            regs[dst] = (a / b) as u64;
        }
    } else {
        let b = unsafe regs[s2];
        if b == 0 {
            return VM_TRAP_DIV0;
        }
        unsafe {
            regs[dst] = regs[s1] / b;
        }
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_rem(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let signed = (ins >> 6 & 1) != 0;
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let s2 = (ins >> 24 & 0xFF) as usize;
    if signed {
        let bits = (ins >> 32) as u32;
        let a = (unsafe regs[s1]) as i64;
        let b = (unsafe regs[s2]) as i64;
        if b == 0 {
            return VM_TRAP_DIV0;
        }
        let tmin = (1u64 << (bits - 1) as u64).wrapping_neg() as i64;
        if b == -1 && a == tmin {
            return VM_TRAP_OVF;
        }
        unsafe {
            regs[dst] = (a % b) as u64;
        }
    } else {
        let b = unsafe regs[s2];
        if b == 0 {
            return VM_TRAP_DIV0;
        }
        unsafe {
            regs[dst] = regs[s1] % b;
        }
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_flat_get(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let slot = (ins >> 6 & 3) as usize;
    let dst = (ins >> 8 & 0xFF) as usize;
    let idx_r = (ins >> 16 & 0xFF) as usize;
    let idx = unsafe regs[idx_r];
    let fa = unsafe (*vm).flat_arrs[slot];
    if idx >= fa.len {
        let oob = pick(ins >> 32 != 0, VM_TRAP_IDX_OOB, pick(idx as i64 < 0, VM_FAIL, VM_TRAP_OOB));
        return pick(fa.ptr == null, VM_FAIL, oob);
    }
    unsafe {
        regs[dst] = fa.ptr[idx as usize];
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_flat_set(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let slot = (ins >> 6 & 3) as usize;
    let idx_r = (ins >> 16 & 0xFF) as usize;
    let val_r = (ins >> 24 & 0xFF) as usize;
    let idx = unsafe regs[idx_r];
    let fa = unsafe (*vm).flat_arrs[slot];
    if idx >= fa.len {
        let oob = pick(ins >> 32 != 0, VM_TRAP_IDX_OOB, pick(idx as i64 < 0, VM_FAIL, VM_TRAP_OOB));
        return pick(fa.ptr == null, VM_FAIL, oob);
    }
    unsafe {
        fa.ptr[idx as usize] = regs[val_r];
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_neg_s(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let bits = (ins >> 32) as u32;
    let a = (unsafe regs[s1]) as i64;
    let tmin = (1u64 << (bits - 1) as u64).wrapping_neg() as i64;
    if a == tmin {
        return VM_TRAP_OVF;
    }
    unsafe {
        regs[dst] = 0i64.wrapping_sub(a) as u64;
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_and(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let s2 = (ins >> 24 & 0xFF) as usize;
    unsafe {
        regs[dst] = regs[s1] & regs[s2];
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_or(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let s2 = (ins >> 24 & 0xFF) as usize;
    unsafe {
        regs[dst] = regs[s1] | regs[s2];
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_xor(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let s2 = (ins >> 24 & 0xFF) as usize;
    unsafe {
        regs[dst] = regs[s1] ^ regs[s2];
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_bitnot(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let signed = (ins >> 6 & 1) != 0;
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let bits = (ins >> 32) as u32;
    let v = ~((unsafe regs[s1]) as i64);
    unsafe {
        regs[dst] = wrap_bits(v, bits, signed);
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_shl(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let signed = (ins >> 6 & 1) != 0;
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let s2 = (ins >> 24 & 0xFF) as usize;
    let bits = (ins >> 32) as u32;
    let sh = unsafe regs[s2];
    if sh >= bits as u64 {
        return VM_TRAP_SHIFT;
    }
    let v = (unsafe regs[s1] << sh) as i64;
    unsafe {
        regs[dst] = wrap_bits(v, bits, signed);
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_shr(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let signed = (ins >> 6 & 1) != 0;
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let s2 = (ins >> 24 & 0xFF) as usize;
    let bits = (ins >> 32) as u32;
    let sh = unsafe regs[s2];
    if sh >= bits as u64 {
        return VM_TRAP_SHIFT;
    }
    let r = if signed {
        ((unsafe regs[s1]) as i64 >> sh as i64) as u64
    } else {
        unsafe regs[s1] >> sh
    };
    unsafe {
        regs[dst] = r;
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_eq(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let s2 = (ins >> 24 & 0xFF) as usize;
    unsafe {
        regs[dst] = (regs[s1] == regs[s2]) as u64;
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_ne(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let s2 = (ins >> 24 & 0xFF) as usize;
    unsafe {
        regs[dst] = (regs[s1] != regs[s2]) as u64;
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_lt_s(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let s2 = (ins >> 24 & 0xFF) as usize;
    unsafe {
        regs[dst] = (regs[s1] as i64 < regs[s2] as i64) as u64;
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_le_s(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let s2 = (ins >> 24 & 0xFF) as usize;
    unsafe {
        regs[dst] = (regs[s1] as i64 <= regs[s2] as i64) as u64;
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_lt_u(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let s2 = (ins >> 24 & 0xFF) as usize;
    unsafe {
        regs[dst] = (regs[s1] < regs[s2]) as u64;
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_le_u(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let s2 = (ins >> 24 & 0xFF) as usize;
    unsafe {
        regs[dst] = (regs[s1] <= regs[s2]) as u64;
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_wadd_64(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let s2 = (ins >> 24 & 0xFF) as usize;
    unsafe {
        (*vm).ref_mask |= 1u64 << (ins >> 56 & 63);
        regs[dst] = regs[s1].wrapping_add(regs[s2]);
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_wsub_64(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let s2 = (ins >> 24 & 0xFF) as usize;
    unsafe {
        (*vm).ref_mask |= 1u64 << (ins >> 56 & 63);
        regs[dst] = regs[s1].wrapping_sub(regs[s2]);
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_wmul_64(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let s2 = (ins >> 24 & 0xFF) as usize;
    unsafe {
        (*vm).ref_mask |= 1u64 << (ins >> 56 & 63);
        regs[dst] = regs[s1].wrapping_mul(regs[s2]);
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_wadd_32(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let signed = (ins >> 6 & 1) != 0;
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let s2 = (ins >> 24 & 0xFF) as usize;
    let v = ((unsafe regs[s1]) as u32).wrapping_add((unsafe regs[s2]) as u32);
    unsafe {
        (*vm).ref_mask |= 1u64 << (ins >> 56 & 63);
        regs[dst] = if signed {
            ((v as i32) as i64) as u64
        } else {
            v
        };
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_wsub_32(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let signed = (ins >> 6 & 1) != 0;
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let s2 = (ins >> 24 & 0xFF) as usize;
    let v = ((unsafe regs[s1]) as u32).wrapping_sub((unsafe regs[s2]) as u32);
    unsafe {
        (*vm).ref_mask |= 1u64 << (ins >> 56 & 63);
        regs[dst] = if signed {
            ((v as i32) as i64) as u64
        } else {
            v
        };
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_wmul_32(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let signed = (ins >> 6 & 1) != 0;
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let s2 = (ins >> 24 & 0xFF) as usize;
    let v = ((unsafe regs[s1]) as u32).wrapping_mul((unsafe regs[s2]) as u32);
    unsafe {
        (*vm).ref_mask |= 1u64 << (ins >> 56 & 63);
        regs[dst] = if signed {
            ((v as i32) as i64) as u64
        } else {
            v
        };
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_rotl(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let signed = (ins >> 6 & 1) != 0;
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let s2 = (ins >> 24 & 0xFF) as usize;
    let bits = (ins >> 32 & 0xFF) as u32;
    let mask = if bits >= 64 {
        ~0u64
    } else {
        (1u64 << bits as u64) - 1u64
    };
    let sh = (unsafe regs[s2]) as u32 & bits - 1;
    let u = unsafe regs[s1] & mask;
    let rot = if sh == 0 {
        u
    } else {
        (u << sh as u64 | u >> (bits - sh) as u64) & mask
    };
    unsafe {
        (*vm).ref_mask |= 1u64 << (ins >> 56 & 63);
        regs[dst] = wrap_bits(rot as i64, bits, signed);
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_rotr(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let signed = (ins >> 6 & 1) != 0;
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let s2 = (ins >> 24 & 0xFF) as usize;
    let bits = (ins >> 32 & 0xFF) as u32;
    let mask = if bits >= 64 {
        ~0u64
    } else {
        (1u64 << bits as u64) - 1u64
    };
    let sh = (unsafe regs[s2]) as u32 & bits - 1;
    let u = unsafe regs[s1] & mask;
    let rot = if sh == 0 {
        u
    } else {
        (u >> sh as u64 | u << (bits - sh) as u64) & mask
    };
    unsafe {
        (*vm).ref_mask |= 1u64 << (ins >> 56 & 63);
        regs[dst] = wrap_bits(rot as i64, bits, signed);
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_bitop(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    unsafe {
        (*vm).ref_mask |= 1u64 << (ins >> 56 & 63);
    }
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let s2 = (ins >> 24 & 0xFF) as usize;
    let imm = (ins >> 32) as u32;
    let bo = (imm & 0xFF) as u8;
    let bits = imm >> 8 & 0xFF;
    let signed = (imm >> 16 & 1) != 0;
    let mask = if bits >= 64 {
        ~0u64
    } else {
        (1u64 << bits as u64) - 1u64
    };
    let x = (unsafe regs[s1]) as i64;
    let y = (unsafe regs[s2]) as i64;
    let r = if bo == BO_WADD {
        wrap_bits(x.wrapping_add(y), bits, signed)
    } else if bo == BO_WSUB {
        wrap_bits(x.wrapping_sub(y), bits, signed)
    } else if bo == BO_WMUL {
        wrap_bits(x.wrapping_mul(y), bits, signed)
    } else if bo == BO_WNEG {
        wrap_bits(0i64.wrapping_sub(x), bits, signed)
    } else if bo == BO_WSHL {
        let sh = y as u32 & bits - 1;
        wrap_bits((x as u64).wrapping_shl(sh) as i64, bits, signed)
    } else if bo == BO_WSHR {
        let sh = y as u32 & bits - 1;
        if signed {
            wrap_bits((wrap_bits(x, bits, true) as i64).wrapping_shr(sh), bits, true)
        } else {
            (x as u64 & mask) >> sh as u64
        }
    } else if bo == BO_CTZ {
        let u = x as u64 & mask;
        if u == 0 {
            bits as u64
        } else {
            u.trailing_zeros() as u64
        }
    } else if bo == BO_CLZ {
        let u = x as u64 & mask;
        if u == 0 {
            bits as u64
        } else {
            (u.leading_zeros() as u32 - (64 - bits)) as u64
        }
    } else if bo == BO_POPCNT {
        (x as u64 & mask).count_ones() as u64
    } else if signed {
        let min_v = (1u64 << (bits - 1) as u64).wrapping_neg() as i64;
        let max_v = ((1u64 << (bits - 1) as u64) - 1u64) as i64;
        let sx = wrap_bits(x, bits, true) as i64;
        let sy = wrap_bits(y, bits, true) as i64;
        if bo == BO_SADD {
            let (s, o) = sx.overflowing_add(sy);
            if o || s < min_v || s > max_v {
                if sy < 0 {
                    min_v as u64
                } else {
                    max_v as u64
                }
            } else {
                s as u64
            }
        } else if bo == BO_SSUB {
            let (d, o) = sx.overflowing_sub(sy);
            if o || d < min_v || d > max_v {
                if sy > 0 {
                    min_v as u64
                } else {
                    max_v as u64
                }
            } else {
                d as u64
            }
        } else {
            let (p, o) = sx.overflowing_mul(sy);
            if o || p < min_v || p > max_v {
                if sx < 0 != sy < 0 {
                    min_v as u64
                } else {
                    max_v as u64
                }
            } else {
                p as u64
            }
        }
    } else {
        let ux = x as u64 & mask;
        let uy = y as u64 & mask;
        if bo == BO_SADD {
            let s = ux.wrapping_add(uy);
            if s < ux || s > mask {
                mask
            } else {
                s
            }
        } else if bo == BO_SSUB {
            if ux < uy {
                0
            } else {
                ux - uy
            }
        } else {
            let (p, o) = ux.overflowing_mul(uy);
            if o || p > mask {
                mask
            } else {
                p
            }
        }
    };
    unsafe {
        regs[dst] = r;
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_cast_int(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let imm = (ins >> 32) as u32;
    let bits = imm & 0xFF;
    let signed = (imm >> 8 & 1) != 0;
    unsafe {
        regs[dst] = wrap_bits(regs[s1] as i64, bits, signed);
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

const fn reg_f64(raw: u64, is_f32: bool) f64 {
    if is_f32 {
        return f32::from_bits(raw as u32);
    }
    return f64::from_bits(raw);
}

const fn f64_to_reg(v: f64, is_f32: bool) u64 {
    if is_f32 {
        return (v as f32).to_bits();
    }
    return v.to_bits();
}

fn op_to_float(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let sub = (ins >> 6 & 3) as u8;
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let raw = unsafe regs[s1];
    let out: u64 = if ins >> 32 != 0 {
        let src_f32 = (sub & 1) != 0;
        let dst_f32 = (sub & 2) != 0;
        if src_f32 == dst_f32 {
            raw
        } else {
            f64_to_reg(reg_f64(raw, src_f32), dst_f32)
        }
    } else {
        let src_u = (sub & 1) != 0;
        let dst_f32 = (sub & 2) != 0;
        if dst_f32 {
            let f = if src_u {
                raw as f32
            } else {
                (raw as i64) as f32
            };
            f.to_bits()
        } else if src_u {
            (raw as f64).to_bits()
        } else {
            ((raw as i64) as f64).to_bits()
        }
    };
    unsafe {
        regs[dst] = out;
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_jge_u(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    let s1 = (ins >> 16 & 0xFF) as usize;
    let s2 = (ins >> 24 & 0xFF) as usize;
    let nip = if unsafe regs[s1] >= unsafe regs[s2] {
        unsafe {
            ip + ((ins >> 32) as i32) as isize
        }
    } else {
        unsafe {
            ip + 1
        }
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_fadd(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    if unsafe (*vm).fm_refused {
        return VM_FAIL;
    }
    let is_f32 = (ins >> 6 & 1) != 0;
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let s2 = (ins >> 24 & 0xFF) as usize;
    let a = reg_f64(unsafe regs[s1], is_f32);
    let b = reg_f64(unsafe regs[s2], is_f32);
    let mut v = a + b;
    if v != v {
        v = quiet_nan_bits(a, b);
    }
    unsafe {
        regs[dst] = f64_to_reg(v, is_f32);
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_fsub(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    if unsafe (*vm).fm_refused {
        return VM_FAIL;
    }
    let is_f32 = (ins >> 6 & 1) != 0;
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let s2 = (ins >> 24 & 0xFF) as usize;
    let a = reg_f64(unsafe regs[s1], is_f32);
    let b = reg_f64(unsafe regs[s2], is_f32);
    let mut v = a - b;
    if v != v {
        v = quiet_nan_bits(a, b);
    }
    unsafe {
        regs[dst] = f64_to_reg(v, is_f32);
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_fmul(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    if unsafe (*vm).fm_refused {
        return VM_FAIL;
    }
    let is_f32 = (ins >> 6 & 1) != 0;
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let s2 = (ins >> 24 & 0xFF) as usize;
    let a = reg_f64(unsafe regs[s1], is_f32);
    let b = reg_f64(unsafe regs[s2], is_f32);
    let mut v = a * b;
    if v != v {
        v = quiet_nan_bits(a, b);
    }
    unsafe {
        regs[dst] = f64_to_reg(v, is_f32);
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_fdiv(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    if unsafe (*vm).fm_refused {
        return VM_FAIL;
    }
    let is_f32 = (ins >> 6 & 1) != 0;
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let s2 = (ins >> 24 & 0xFF) as usize;
    let a = reg_f64(unsafe regs[s1], is_f32);
    let b = reg_f64(unsafe regs[s2], is_f32);
    let mut v = a / b;
    if v != v {
        v = quiet_nan_bits(a, b);
    }
    unsafe {
        regs[dst] = f64_to_reg(v, is_f32);
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_frem(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    if unsafe (*vm).fm_refused {
        return VM_FAIL;
    }
    let is_f32 = (ins >> 6 & 1) != 0;
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let s2 = (ins >> 24 & 0xFF) as usize;
    let a = reg_f64(unsafe regs[s1], is_f32);
    let b = reg_f64(unsafe regs[s2], is_f32);
    let mut v = math::fmod(a, b);
    if v != v {
        v = quiet_nan_bits(a, b);
    }
    unsafe {
        regs[dst] = f64_to_reg(v, is_f32);
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_fneg(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    if unsafe (*vm).fm_refused {
        return VM_FAIL;
    }
    let is_f32 = (ins >> 6 & 1) != 0;
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let v = -reg_f64(unsafe regs[s1], is_f32);
    unsafe {
        regs[dst] = f64_to_reg(v, is_f32);
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

fn op_fcmp(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab, ins: u64) u32 {
    if unsafe (*vm).fm_refused {
        return VM_FAIL;
    }
    let is_f32 = (ins >> 6 & 1) != 0;
    let dst = (ins >> 8 & 0xFF) as usize;
    let s1 = (ins >> 16 & 0xFF) as usize;
    let s2 = (ins >> 24 & 0xFF) as usize;
    let cmp = (ins >> 32) as u32;
    let a = reg_f64(unsafe regs[s1], is_f32);
    let b = reg_f64(unsafe regs[s2], is_f32);
    let r = if cmp == 0 {
        a == b
    } else if cmp == 1 {
        a != b
    } else if cmp == 2 {
        a < b
    } else if cmp == 3 {
        a <= b
    } else if cmp == 4 {
        a > b
    } else {
        a >= b
    };
    unsafe {
        regs[dst] = r as u64;
    }
    let nip = unsafe {
        ip + 1
    };
    let nins = unsafe *nip;
    let f = unsafe (*tab).ops[(nins & 63) as usize];
    return f(vm, nip, regs, tab, nins);
}

pub(package) const fn make_tab(
    h_ret_full: OpFn,
    h_sync_out: OpFn,
    h_sync_in: OpFn,
    h_idx_get: OpFn,
    h_idx_set: OpFn,
    h_field_get: OpFn,
    h_field_set: OpFn,
    h_fb_stmt: OpFn,
    h_fb_term: OpFn,
    h_call_direct: OpFn,
) OpTab {
    return OpTab {
        ops: [
            op_ret_scalar,
            h_ret_full,
            op_tick,
            op_jmp,
            op_jz,
            op_jnz,
            op_assert,
            op_mov,
            op_const_32,
            op_jle_s,
            op_const_pool,
            op_bool_not,
            op_add_i64,
            op_sub_i64,
            op_mul_i64,
            op_add_u64,
            op_sub_u64,
            op_mul_u64,
            op_arith_narrow,
            op_div,
            op_rem,
            op_flat_get,
            op_flat_set,
            op_neg_s,
            op_and,
            op_or,
            op_xor,
            op_bitnot,
            op_shl,
            op_shr,
            op_eq,
            op_ne,
            op_lt_s,
            op_le_s,
            op_lt_u,
            op_le_u,
            op_wadd_64,
            op_wsub_64,
            op_wmul_64,
            op_wadd_32,
            op_wsub_32,
            op_wmul_32,
            op_rotl,
            op_rotr,
            op_bitop,
            op_cast_int,
            op_to_float,
            op_jge_u,
            op_fadd,
            op_fsub,
            op_fmul,
            op_fdiv,
            op_frem,
            op_fneg,
            op_fcmp,
            h_sync_out,
            h_sync_in,
            h_idx_get,
            h_idx_set,
            h_field_get,
            h_field_set,
            h_fb_stmt,
            h_fb_term,
            h_call_direct,
        ],
    };
}

/// Enter the threaded bytecode dispatch loop at `ip`.
/// Safety: `vm`, `ip`, `regs` (`VM_MAX_REGS` slots), and `tab` (64 handlers) must be valid, and
/// bytecode reachable from `ip` must satisfy the compiler-verified register and jump bounds.
pub(package) fn enter(vm: *mut VmState, ip: *const u64, regs: *mut u64, tab: *const OpTab) u32 {
    let ins = unsafe *ip;
    let f = unsafe (*tab).ops[(ins & 63) as usize];
    return f(vm, ip, regs, tab, ins);
}
