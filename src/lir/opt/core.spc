// LIR optimizer state, pools, scratch structures, opcode tables, and pass driver.
import lir::opt::dce_dedup as *;
import lir::opt::promote as *;
import lir::opt::analysis as *;
import lir::opt::walk_ifconv as *;
import lir::opt::thread as *;
import lir::opt::simd_fold as *;
import lir::opt::combines as *;
import lir::opt::heap_alloc as *;
import lir::opt::mem_hoist as *;
import lir::opt::simplify as *;
import lir::opt::const_fold as *;
import lir::opt::pkg_fx as *;
import lir::opt::pkg_xform as *;
import lir::ir as *;
import ir::core as core;
import lir::eval as le;
import lir::verify as lv;
import atomic;
import lir::inline as il;
import lir::ocache as oc;
import lir::promote as pr;
import lir::loops as lu;
import lir::slp as sl;
import lir::pairs as pa;
import lir::wide as wd;
import lir::narrow as nw;
import stdlib;
import ast::ast as ast;

pub(module) const DROPPED: u32 = 0xFFFFFFFE;

// Branch-edge decision context passed into dominance-scoped condition simplification (`decide`).
pub(module) struct DecideCtx {
    pub(module) k: u32, // current block index
    pub(module) j: u32, // predecessor block index
    pub(module) e: u32, // incoming CFG edge handle
    pub(module) cond: Value, // branch condition instruction
    pub(module) holds: u64, // truth value (0 or 1) implied along edge `e`
}

// Allocation-free iterator over all CFG edges entering block `k` (handling `O_JMP`, `O_BR`, and `O_SWITCH`).
pub(module) struct PredEdges {
    pub(module) start: u32, // start index in `Opt.preds`
    pub(module) x: u32, // next unread index in `Opt.preds`
    pub(module) end: u32, // exclusive end index in `Opt.preds`
    pub(module) pb: u32, // current predecessor block id
    pub(module) ed: u32, // current yielded edge handle
    pub(module) pending: u32, // second edge handle for two-way `O_BR` from the same predecessor
    pub(module) sw_i: u32, // current case cursor inside an `O_SWITCH` terminator
    pub(module) sw_end: u32,
}

extend PredEdges {
    pub(module) const fn new(opt: &Opt, k: u32) Self {
        return PredEdges {
            start: opt.pred_at[k as usize],
            x: opt.pred_at[k as usize],
            end: opt.pred_at[k as usize + 1],
            pb: NONE,
            ed: NONE,
            pending: NONE,
            sw_i: 0,
            sw_end: 0,
        };
    }

    @noinline
    @cold
    const fn next_switch(self: &mut Self, b: &Body, k: u32) bool {
        while self.sw_i < self.sw_end {
            let ed = b.pool[self.sw_i as usize];
            self.sw_i += 1;
            if b.edge_target(ed) == k {
                self.ed = ed;
                return true;
            }
        }
        return false;
    }

    pub(module) const fn next(self: &mut Self, opt: &Opt, b: &Body, k: u32) bool {
        if unlikely(self.pending != NONE) {
            self.ed = self.pending;
            self.pending = NONE;
            return true;
        }
        if unlikely(self.sw_i < self.sw_end) {
            if self.next_switch(b, k) {
                return true;
            }
        }
        while self.x < self.end {
            let src = opt.preds[self.x as usize];
            let dup = self.x > self.start && opt.preds[self.x as usize - 1] == src;
            self.x += 1;
            if dup {
                continue;
            }
            let sbk = b.blocks[src as usize];
            if sbk.len == 0 {
                continue;
            }
            let st = b.insts[(sbk.start + sbk.len - 1) as usize];
            if st.op == O_JMP {
                if b.edge_target(st.a) == k {
                    self.pb = src;
                    self.ed = st.a;
                    return true;
                }
            } else if st.op == O_BR {
                let b_hit = b.edge_target(st.b) == k;
                let c_hit = b.edge_target(st.c) == k;
                if b_hit {
                    self.pb = src;
                    self.ed = st.b;
                    if c_hit {
                        self.pending = st.c;
                    }
                    return true;
                }
                if c_hit {
                    self.pb = src;
                    self.ed = st.c;
                    return true;
                }
            } else if unlikely(st.op == O_SWITCH) {
                self.pb = src;
                self.sw_i = st.c;
                self.sw_end = st.c + st.aux as u32 + 1;
                if self.next_switch(b, k) {
                    return true;
                }
            }
        }
        return false;
    }
}
pub(module) const RUN_MAX: usize = 16;
pub(module) const SAME_MAX: u32 = 16;
pub(module) const MANY: u32 = 0xFFFFFFFE;

pub(module) const AGG_ROUNDS: u32 = 4;

pub(module) const COALESCE_BLOCKS: usize = 16;
pub(module) const COALESCE_OFFSET: u64 = 1u64 << 32;
pub(module) const COALESCE_PARAMS: usize = 64;
const CLONE_CHECKS: usize = 4;
const CLONE_CHECKS_MAX: usize = 16;
const CLONE_INSTS: u32 = 64;
pub(module) const NONNULL_STEPS: u32 = 4;
pub(module) const ZERO_TEST_DEPTH: u32 = 4;

pub(module) const LOG_PURE: u8 = 0;
pub(module) const LOG_MEM: u8 = 1;
pub(module) const LOG_COND: u8 = 2;
pub(module) const LOG_REL: u8 = 3;
pub(module) const LOG_UB: u8 = 4;
pub(module) const LOG_EQ: u8 = 5;
pub(module) const LOG_SREL: u8 = 6;
pub(module) const LB_KEY: u64 = 1u64 << 40;
pub(module) const UP_KEY: u64 = 1u64 << 41;
pub(module) const UP2_KEY: u64 = 1u64 << 42;
pub(module) const NN_KEY: u64 = 1u64 << 43;
pub(module) const THROUGH_MAX: u32 = 4;
pub(module) const NZ_KEY: u64 = 1u64 << 44;
pub(module) const SLO_KEY: u64 = 1u64 << 45;
pub(module) const SHI_KEY: u64 = 1u64 << 46;
// Sentinel `SLO_KEY`/`SHI_KEY` payloads relative to signed extremes (`SB_MIN_P | d` = `tmin + 1 + d`,
// `SB_MAX_M | d` = `tmax - 1 - d`, `d` in `0..4`), disjoint from `NONE`.
pub(module) const SB_MIN_P: u32 = 0xFFFFFFF0;
pub(module) const SB_MAX_M: u32 = 0xFFFFFFF4;
pub(module) const SHV_KEY: u64 = 1u64 << 47;
pub(module) const NE_KEY: u64 = 1u64 << 48;
pub(module) const ROOM_KEY: u64 = 1u64 << 49;
pub(module) const FKNOWN_KEY: u64 = 1u64 << 50;
pub(module) const ALIGN_KEY: u64 = 1u64 << 51;
pub(module) const NONNULL_KEY: u64 = 1u64 << 52;
pub(module) const KZERO_LO_KEY: u64 = 1u64 << 53;
pub(module) const KZERO_HI_KEY: u64 = 1u64 << 54;
pub(module) const KONE_LO_KEY: u64 = 1u64 << 55;
pub(module) const KONE_HI_KEY: u64 = 1u64 << 56;
const KBITS_KEYS: u64 = KZERO_LO_KEY | KZERO_HI_KEY | KONE_LO_KEY | KONE_HI_KEY;
pub(module) const UB_PLAIN_KEY: u64 = 1u64 << 63;
pub(module) const UB_PLAIN_TAG: u32 = (UB_PLAIN_KEY >> 40) as u32;
pub(module) const PEND_MAX: u32 = 8;
pub(module) const PEND_FP_MAX: u32 = 32;
pub(module) const FILL_MAX: u32 = 512;
pub(module) const BAD_USE: u32 = 0xFFFFFFFE; // sentinel in `results_in_place` marking a slot with non-elidable uses
pub(module) const IN_PLACE_WORK: u32 = 1 << 18;
pub(module) const RUN_FILL: i64 = 16;
pub(module) const FILL_INLINE: i64 = 128;
pub(module) const FILL_CALL: i64 = 1024;
pub(module) const UB_DEPTH: u32 = 4;
pub(module) const ROOM_DEPTH: u32 = 3;
pub(module) const MAX_SELECTS: u32 = 2;
pub(module) const SPEC_MAX: u32 = 4;
pub(module) const SPEC_LOOP: u32 = 8;
pub(module) const CONST_PASSES: u32 = 8;
pub(module) const SET_MAX: usize = 16;
pub(module) const PSLOT_MAX: u32 = 64;
pub(module) const FRESH_MAX: usize = 16;
pub(module) const H2S_MAX_ONE: u32 = 256;
pub(module) const H2S_MAX_TOTAL: u32 = 1024;
pub(module) const H2S_MAX_FREES: usize = 8;
pub(module) const H2S_MAX_REALLOCS: usize = 4;
pub(module) const FLAG_REACH: u32 = 8;
pub(module) const MEMCMP_MAX: u64 = 32;
pub(module) const MEMCMP_LOADS: u32 = 4;
pub(module) const MEMCMP_EQ_MAX: u64 = 64;
pub(module) const MEMCMP_EQ_LOADS: u32 = 8;
pub(module) const MIN_DEPTH: u32 = 3;
pub(module) const PRIV_NONE: Value = VNONE;
pub(module) const PRIV_KEPT: Value = VNONE - 1;
pub(module) const PRIV_REWRITTEN: Value = VNONE - 2;
pub(module) const KEPT_STATE: u32 = NONE;
pub(module) const SLOT_WRITES_MAX: u32 = 64;
const GATHER_COST: u64 = 8;
pub(package) const LOOP_ROUNDS: u32 = 3;
pub(module) const BETWEEN_MAX: u32 = 64;
pub(module) const WRITES_ALL: u32 = 0x10000;
pub(module) const JOIN_MAX: u32 = 8;
pub(module) const JOIN_PREDS: u32 = 8;
pub(module) const JOIN_BAD: u32 = 0xFFFFFFFE; // sentinel in `Opt.jat` marking a join block whose incoming edges changed during the walk
pub(module) const FRAME_DEPTH: u32 = 8;
pub(module) const RESULT_HOPS: u32 = 4;
pub(module) const COUNT_DEPTH: u32 = 3;
pub(module) const MULTI: u32 = 0xFFFFFFFE;
const THREAD_ROUNDS: u32 = 3;
pub(module) const THREAD_BLOCK_MAX: u32 = 8;
pub(module) const TWIN_MAX: u32 = 16;
pub(module) const TAIL_BLOCKS_MAX: usize = 96;
pub(module) const TAIL_INSTS_MAX: usize = 512;
pub(module) const INV_DEPTH: u32 = 3;
pub(module) const COMMON_MAX: u32 = 24;
pub(module) const COMMON_ARMS_MAX: usize = 32;
pub(module) const THREAD_DEPTH: u32 = 4;
pub(module) const CCMP_DEPTH: u32 = 8;
pub(module) const IMPLY_FAN: u32 = 4;
pub(module) const RECENT_MAX: usize = 16;
pub(module) const RECENT_FP_MAX: usize = 48;
pub(module) const KB_CFG: u8 = 1 << 0;
pub(module) const KB_PREDS: u8 = 1 << 1;
pub(module) const KB_INSTS: u8 = 1 << 2;
pub(module) const KB_DOM: u8 = 1 << 3;
pub(module) const KB_NEST: u8 = 1 << 4;
pub(module) const KB_MEM: u8 = 1 << 5;
pub(module) const KB_SLOTS: u8 = 1 << 6;

pub(module) const K_NONE: u8 = 0;
pub(module) const K_CFG: u8 = KB_CFG;
pub(module) const K_GRAPH: u8 = KB_CFG | KB_PREDS | KB_INSTS;
pub(module) const K_DOM: u8 = K_GRAPH | KB_DOM;
pub(module) const K_NEST: u8 = K_DOM | KB_NEST;
pub(module) const K_MEM: u8 = K_NEST | KB_MEM;
pub(module) const K_SLOTS: u8 = K_MEM | KB_SLOTS;

pub(package) const DIRTY_VAL: u8 = 1 << 0;
pub(package) const DIRTY_MEM: u8 = 1 << 1;
pub(package) const DIRTY_SLOT: u8 = 1 << 2;
pub(package) const DIRTY_CFG: u8 = 1 << 3;
pub(package) const DIRTY_ALL: u8 = DIRTY_VAL | DIRTY_MEM | DIRTY_SLOT | DIRTY_CFG;

pub(module) const OF_SLOTADDR: u32 = 1u32 << 0;
pub(module) const OF_LOAD: u32 = 1u32 << 1;
pub(module) const OF_STORE: u32 = 1u32 << 2;
pub(module) const OF_MEMBLOCK: u32 = 1u32 << 3;
pub(module) const OF_CALL: u32 = 1u32 << 4;
pub(module) const OF_VOP: u32 = 1u32 << 5;
pub(module) const OF_PTRADD: u32 = 1u32 << 6;
pub(module) const OF_SELECT: u32 = 1u32 << 7;
pub(module) const OF_ICMP: u32 = 1u32 << 8;
pub(module) const OF_SWITCH: u32 = 1u32 << 9;
pub(module) const OF_BR: u32 = 1u32 << 10;
const OF_PTRTOINT: u32 = 1u32 << 11;
pub(module) const OF_OR: u32 = 1u32 << 12;
pub(module) const OF_MEM_WRITE: u32 = 1u32 << 13;
pub(module) const OF_CLASSES_MEM: u32 = 1u32 << 14;
pub(module) const OF_PURE: u32 = 1u32 << 15;
pub(module) const OF_TERM: u32 = 1u32 << 16;
pub(module) const OF_PURE_NOTRAP: u32 = 1u32 << 17;
pub(module) const OF_PRIVATE_OP: u32 = 1u32 << 18;
pub(module) const OF_DEAD_STORE_OP: u32 = 1u32 << 19;
const OF_SRANGE_BASE: u32 = 1u32 << 20;
const OF_SRANGE_DEEP: u32 = 1u32 << 21;
pub(module) const OF_ESC_ALWAYS: u32 = 1u32 << 22;
pub(module) const OF_ESC_CHECK: u32 = 1u32 << 23;
pub(module) const OF_OWNED_SKIP: u32 = 1u32 << 24;
pub(module) const OF_WALK_POST: u32 = 1u32 << 25;
pub(module) const OF_VISIT_PRE: u32 = 1u32 << 26;
const OF_RANGE_FOLD: u32 = 1u32 << 27;
pub(module) const OF_PRIV_ADDR_OP: u32 = 1u32 << 28;
pub(module) const OF_EQ_BINOP: u32 = 1u32 << 29;
pub(module) const OF_FP: u32 = 1u32 << 30;
const OF_FDIV_SQRT: u32 = 1u32 << 31;

const OP_FLAGS: [u32; 256] = op_flags_table();

const fn op_flags_table() [u32; 256] {
    let mut t = [0u32; 256];
    for k in 0..256u32 {
        let op = k as u8;
        let mut f: u32 = 0;
        if op == O_SLOTADDR {
            f |= OF_SLOTADDR;
        }
        if op == O_LOAD {
            f |= OF_LOAD;
        }
        if op == O_STORE {
            f |= OF_STORE;
        }
        if op == O_MEMCPY || op == O_MEMSET {
            f |= OF_MEMBLOCK;
        }
        if op == O_CALL || op == O_CALLIND {
            f |= OF_CALL;
        }
        if op == O_VOP {
            f |= OF_VOP;
        }
        if op == O_PTRADD {
            f |= OF_PTRADD;
        }
        if op == O_SELECT {
            f |= OF_SELECT;
        }
        if op == O_ICMP {
            f |= OF_ICMP;
        }
        if op == O_SWITCH {
            f |= OF_SWITCH;
        }
        if op == O_BR {
            f |= OF_BR;
        }
        if op == O_PTRTOINT {
            f |= OF_PTRTOINT;
        }
        if op == O_OR {
            f |= OF_OR;
        }
        if op == O_STORE || op == O_MEMCPY || op == O_MEMSET || op >= O_ALOAD && op <= O_FENCE || op == O_CALL || op == O_CALLIND || op == O_ASM || op == O_SYS || op >= O_VOP && op <= O_VAEND {
            f |= OF_MEM_WRITE;
        }
        if op == O_LOAD || op == O_STORE || op == O_MEMCPY || op == O_MEMSET || op == O_VOP {
            f |= OF_CLASSES_MEM;
        }
        if op >= O_ICONST && op <= O_INTTOPTR || op == O_PTRADD || op == O_SELECT || op == O_FMA || op == O_MULHU || op == O_MULHS || op == O_BSWAP || op == O_BITREV || op >= O_CLZ && op <= O_POPCNT || op == O_SPLAT || op == O_VCMP || op == O_VSEL || op == O_VUNZIP || op == O_HTOF || op == O_FTOH || op == O_FSQRT || op == O_VZIPLO || op == O_VZIPHI || op == O_VEXTRACT || op == O_VINSERT || op == O_VSUMW || op == O_VMULW || op == O_VDOT || op == O_SECRET || op == O_PUBLIC {
            f |= OF_PURE;
            if op != O_SYMADDR && !(op >= O_SDIV && op <= O_UREM) {
                f |= OF_PURE_NOTRAP;
            }
        }
        if op >= O_JMP && op <= O_UNREACHABLE {
            f |= OF_TERM;
        }
        if op == O_LOAD || op == O_STORE || op == O_MEMCPY || op == O_MEMSET {
            f |= OF_PRIVATE_OP;
        }
        if op == O_STORE || op == O_MEMSET || op == O_MEMCPY {
            f |= OF_DEAD_STORE_OP;
        }
        if op == O_ICONST || op == O_LOAD || op == O_CALL || op == O_ZEXT || op == O_SEXT || op == O_AND || op == O_LSHR || op == O_ASHR || op == O_UREM || op == O_UDIV || op == O_SREM || op == O_ICMP {
            f |= OF_SRANGE_BASE;
        }
        if op == O_SELECT || op == O_ADD || op == O_SUB || op == O_MUL {
            f |= OF_SRANGE_DEEP;
        }
        if op == O_BITCAST || op == O_PTRTOINT || op == O_ALOAD || op == O_ASTORE || op == O_ARMW || op == O_ACAS || op == O_CALLIND || op == O_VOP || op == O_VASTART || op == O_VAARG || op == O_VAEND || op == O_ASM || op == O_SYS || op == O_SECRET || op == O_PUBLIC {
            f |= OF_ESC_ALWAYS;
        }
        if (f & OF_ESC_ALWAYS) != 0 || op == O_STORE || op == O_RET || op == O_CALL || op == O_SLOTADDR {
            f |= OF_ESC_CHECK;
        }
        if op <= O_UITOFP && op != O_ICMP || op == O_INTTOPTR {
            f |= OF_OWNED_SKIP;
        }
        if op == O_STORE || op == O_MEMSET || op == O_ICMP || op == O_SELECT || op == O_LOAD || op == O_RET || op == O_BR || op == O_CALL || op == O_CALLIND {
            f |= OF_WALK_POST;
        }
        if op == O_VEXTRACT || op == O_VOP || op == O_POPCNT || op == O_FADD || op == O_FCMP || op == O_ICMP || op == O_AND || op == O_MUL || op == O_MULHU || op == O_MULHS || op == O_UDIV || op == O_SDIV || op == O_LOAD || op == O_STORE || op == O_PTRADD || op == O_ALOAD || op == O_ASTORE || op == O_ARMW || op == O_MEMCPY || op == O_MEMSET || op == O_CALL || op == O_CALLIND {
            f |= OF_VISIT_PRE;
        }
        if op == O_ICMP || op == O_SUB || op >= O_SDIV && op <= O_AND || op == O_LSHR || op == O_ASHR || op == O_SEXT {
            f |= OF_RANGE_FOLD;
        }
        if op == O_LOAD || op == O_STORE || op == O_MEMCPY || op == O_MEMSET || op == O_PTRADD {
            f |= OF_PRIV_ADDR_OP;
        }
        if op == O_SUB || op == O_XOR || op == O_AND || op == O_OR || op == O_ICMP {
            f |= OF_EQ_BINOP;
        }
        if op >= O_FCMP && op <= O_FNEG || op == O_FMA || op == O_FSQRT {
            f |= OF_FP;
        }
        if op == O_FDIV || op == O_FSQRT {
            f |= OF_FDIV_SQRT;
        }
        t[k as usize] = f;
    }
    return t;
}

@always_inline
pub(module) const fn op_flags(op: u8) u32 {
    return OP_FLAGS[op as usize];
}

pub(module) const BX_DCALL: u32 = 1u32 << 0;
pub(module) const BX_CALLIND: u32 = 1u32 << 1;
pub(module) const BX_ASSUME: u32 = 1u32 << 2;
pub(module) const BX_TRUNC: u32 = 1u32 << 3;
pub(module) const BX_BITSCAN: u32 = 1u32 << 4;
pub(module) const BX_SYS_CPUID: u32 = 1u32 << 5;
pub(module) const BX_SYS: u32 = 1u32 << 6;
pub(module) const BX_PTR_SELECT: u32 = 1u32 << 7;
pub(module) const BX_VEC_MINMAX: u32 = 1u32 << 8;
pub(module) const BX_I128: u32 = 1u32 << 9;
pub(module) const BX_VEC: u32 = 1u32 << 10;
pub(module) const BX_VEC_GT16: u32 = 1u32 << 11;
pub(module) const BX_VEC_GT32: u32 = 1u32 << 12;
pub(module) const BX_RET: u32 = 1u32 << 13;
pub(module) const BX_REASSOC: u32 = 1u32 << 14;
pub(module) const BX_IDX_PTRADD: u32 = 1u32 << 15;
pub(module) const BX_INT16_128: u32 = 1u32 << 16;
pub(module) const BX_VINSERT: u32 = 1u32 << 17;
pub(module) const BX_SLP_RED: u32 = 1u32 << 18;
const BX_SPECIAL: u32 = 1u32 << 31;

const EXT_OP_FLAGS: [u32; 256] = ext_op_flags_table();
const EXT_TY_FLAGS: [u32; 256] = ext_ty_flags_table();

const fn ext_op_flags_table() [u32; 256] {
    let mut t = [0u32; 256];
    for k in 0..256u32 {
        let op = k as u8;
        let mut f: u32 = 0;
        if op == O_CALL {
            f |= BX_DCALL;
        }
        if op == O_CALLIND {
            f |= BX_CALLIND;
        }
        if op == O_ASSUME {
            f |= BX_ASSUME;
        }
        if op == O_TRUNC {
            f |= BX_TRUNC;
        }
        if op == O_CTZ || op == O_CLZ || op == O_POPCNT {
            f |= BX_BITSCAN;
        }
        if op == O_SYS {
            f |= BX_SYS | BX_SPECIAL;
        }
        if op == O_VSEL {
            f |= BX_VEC_MINMAX;
        }
        if op == O_RET {
            f |= BX_RET;
        }
        if op == O_VINSERT {
            f |= BX_VINSERT;
        }
        if op == O_ADD || op == O_SUB || op == O_AND || op == O_OR || op == O_XOR || op == O_MUL || op == O_FADD || op == O_FSUB || op == O_FMUL || op == O_SELECT {
            f |= BX_SLP_RED;
        }
        if op == O_SELECT || op == O_AND || op == O_ADD || op == O_MUL || op == O_XOR || op == O_OR || op == O_PTRADD {
            f |= BX_SPECIAL;
        }
        t[k as usize] = f;
    }
    return t;
}

const fn ext_ty_flags_table() [u32; 256] {
    let mut t = [0u32; 256];
    for k in 0..256u32 {
        let ty = k as u8;
        let mut f: u32 = 0;
        if ty >= T_I16 && ty <= T_I128 {
            f |= BX_INT16_128;
        }
        if ty == T_I128 {
            f |= BX_I128;
        }
        if is_vec(ty) {
            f |= BX_VEC;
            let nb = type_bytes(ty, 8);
            if nb > 16 {
                f |= BX_VEC_GT16;
            }
            if nb > 32 {
                f |= BX_VEC_GT32;
            }
        }
        t[k as usize] = f;
    }
    return t;
}

@always_inline
pub(module) const fn ty_ext_flags(ty: u8) u32 {
    return EXT_TY_FLAGS[ty as usize];
}

@always_inline
pub(module) const fn inst_ext_flags(t: Inst) u32 {
    let ef = EXT_OP_FLAGS[t.op as usize];
    let mut f = ef & ~BX_SPECIAL | EXT_TY_FLAGS[t.ty as usize];
    if (ef & BX_SPECIAL) != 0 {
        if t.op == O_SELECT {
            if t.ty == T_PTR {
                f |= BX_PTR_SELECT;
            } else if is_int(t.ty) && t.ty != T_I128 && !is_vec(t.ty) {
                f |= BX_REASSOC;
            }
        } else if t.op == O_AND {
            if is_vec(t.ty) {
                f |= BX_VEC_MINMAX;
            } else if is_int(t.ty) && t.ty != T_I128 && t.ty != T_I8 {
                f |= BX_REASSOC;
            }
        } else if t.op == O_ADD || t.op == O_MUL || t.op == O_XOR || t.op == O_OR {
            if is_int(t.ty) && t.ty != T_I128 && !is_vec(t.ty) && !(t.op == O_OR && t.ty == T_I8) {
                f |= BX_REASSOC;
            }
        } else if t.op == O_PTRADD {
            if t.b != VNONE && (t.b & VPARAM) != 0 {
                f |= BX_IDX_PTRADD;
            }
        } else if t.op == O_SYS && t.aux == SYS_CPUID {
            f |= BX_SYS_CPUID;
        }
    }
    return f;
}

pub(module) const VP_SOP: u8 = 1 << 0;
pub(module) const VP_RANGE: u8 = 1 << 1;
pub(module) const VP_LOP: u8 = 1 << 2;
pub(module) const VP_LOP2: u8 = 1 << 3;

pub(module) const VISIT_POST: [u8; 256] = visit_post_table();

const fn visit_post_table() [u8; 256] {
    let mut t = [0u8; 256];
    for k in 0..256u32 {
        let op = k as u8;
        let mut f: u8 = 0;
        if op == O_ADD || op == O_SUB || op == O_OR || op == O_XOR || op == O_SELECT || op == O_VSEL || op == O_ICMP {
            f |= VP_SOP;
        }
        if (OP_FLAGS[k as usize] & OF_RANGE_FOLD) != 0 {
            f |= VP_RANGE;
        }
        if op == O_VCMP || op == O_CLZ || op == O_CTZ || op == O_POPCNT || op == O_TRUNC || op == O_AND || op == O_OR || op == O_ICMP || op == O_MUL || op == O_UDIV || op == O_UREM || op == O_SDIV {
            f |= VP_LOP;
        }
        if op == O_LSHR || op == O_SHL || op == O_ASHR || op == O_ADD || op == O_SUB || op == O_MUL || op == O_AND || op == O_OR || op == O_XOR || op == O_PTRADD || op == O_SDIV || op == O_UDIV || op == O_SREM || op == O_UREM {
            f |= VP_LOP2;
        }
        t[k as usize] = f;
    }
    return t;
}

// Intrusive flat-array scoped hash map for `Opt::walk`: O(1) push, O(1) hash-free pop on unwind,
// and zero-memset reset between walks (`unwind(0)` leaves `head` all-`NONE`).
@derive(Copy)
pub(module) struct ScopedNode {
    pub key: u64,
    pub val: u32,
    pub prev: u32,
    pub bkt: u32,
}

// Dominator-tree scoped hash map supporting O(1) push and rollback to a saved node watermark.
// Used by GVN, CSE, and memory/range fact tables during dominator-tree DFS walks.
pub(module) struct ScopedMap {
    pub head: Vector<u32>, // hash bucket heads indexing into `nodes` (`NONE` if empty)
    pub nodes: Vector<ScopedNode>, // append-only undo stack of active entries
    pub shift: u32, // right-shift for Fibonacci bucket hashing
}

extend ScopedMap as Default {
    /// Create an empty scoped map with no allocated buckets.
    pub const fn default() ScopedMap {
        return ScopedMap { head: Vector::<u32>::new(), nodes: Vector::<ScopedNode>::new(), shift: 0 };
    }
}

extend ScopedMap {
    /// Return the number of active scoped entries.
    pub const fn len(self: &Self) usize {
        return self.nodes.len();
    }

    /// Return the most recently pushed value for `key`, or `None` if absent.
    @always_inline
    pub const fn get(self: &Self, key: &u64) Option<&u32> {
        if self.nodes.len() == 0 {
            return None;
        }
        let k = *key;
        let bkt = ((k ^ k >> 32).wrapping_mul(0x9e3779b97f4a7c15) >> self.shift as u64) as usize;
        let mut cur = self.head[bkt];
        while cur != NONE {
            let n = &self.nodes[cur as usize];
            if n.key == k {
                return Some(&n.val);
            }
            cur = n.prev;
        }
        return None;
    }

    /// Return the most recent entry for `key` pushed before `nodes.len()` reached `limit`.
    pub const fn get_before(self: &Self, key: &u64, limit: u32) Option<&u32> {
        if self.nodes.len() == 0 || limit == 0 {
            return None;
        }
        let k = *key;
        let bkt = ((k ^ k >> 32).wrapping_mul(0x9e3779b97f4a7c15) >> self.shift as u64) as usize;
        let mut cur = self.head[bkt];
        while cur != NONE {
            let n = &self.nodes[cur as usize];
            if cur < limit && n.key == k {
                return Some(&n.val);
            }
            cur = n.prev;
        }
        return None;
    }

    @noinline
    fn grow(self: &mut Self) {
        let nc = if self.head.len() == 0 {
            64usize
        } else {
            self.head.len() * 2
        };
        fill(&mut self.head, nc, NONE);
        self.shift = 64 - nc.trailing_zeros() as u32;
        for i in 0..self.nodes.len() {
            let k = self.nodes[i].key;
            let bkt = ((k ^ k >> 32).wrapping_mul(0x9e3779b97f4a7c15) >> self.shift as u64) as u32;
            let prev = self.head[bkt as usize];
            self.nodes.index_mut(i).bkt = bkt;
            self.nodes.index_mut(i).prev = prev;
            self.head[bkt as usize] = i as u32;
        }
    }

    /// Push a scoped `(key, val)` binding, shadowing any prior binding of `key` until popped.
    @always_inline
    pub fn push_scoped(self: &mut Self, key: u64, val: u32) {
        if unlikely(self.nodes.len() * 2 >= self.head.len()) {
            self.grow();
        }
        let bkt = ((key ^ key >> 32).wrapping_mul(0x9e3779b97f4a7c15) >> self.shift as u64) as u32;
        let prev = self.head[bkt as usize];
        let idx = self.nodes.len() as u32;
        self.nodes.push(ScopedNode { key: key, val: val, prev: prev, bkt: bkt });
        self.head[bkt as usize] = idx;
    }

    /// Pop the most recently pushed binding, restoring its previous bucket chain head, and return its key.
    ///
    /// Panics: the map is empty.
    @always_inline
    pub fn pop_scoped(self: &mut Self) u64 {
        let n = self.nodes.pop().unwrap();
        self.head[n.bkt as usize] = n.prev;
        return n.key;
    }

    /// Unwind all entries and release the bucket table if its length exceeds `max_slots`.
    pub fn clear_keeping(self: &mut Self, max_slots: usize) {
        while self.nodes.len() != 0 {
            let n = self.nodes.pop().unwrap();
            self.head[n.bkt as usize] = n.prev;
        }
        if self.head.len() > max_slots {
            self.head = Vector::<u32>::new();
            self.shift = 0;
        }
    }
}

pub(module) const MAX_PROM_PLACES: usize = 12;

// Candidate invariant memory location (pointer or static) selected for loop-invariant scalar promotion.
pub(module) struct PromPlace {
    pub(module) inst: u32, // representative load/store instruction index
    pub(module) addr: Value,
    pub(module) off: u32,
    pub(module) aux: u16,
    pub(module) written: bool, // true if at least one store targets this place inside the loop
    pub(module) stat: bool, // true if `addr` is a static `O_SYMADDR`
    pub(module) al: u16,
    pub(module) ty: u8,
    pub(module) slot: u32, // backing stack slot id, or `NONE`
    pub(module) sa: Value,
    pub(module) init_v: Value,
}

/// Reusable per-worker LIR optimizer state and cached CFG/dominator/loop/memory analyses.
pub(package) struct Opt {
    pub(module) succ_at: Vector<u32>,
    pub(module) succs: Vector<u32>,
    pub(module) pred_at: Vector<u32>,
    pub(module) preds: Vector<u32>,
    pub(package) edges: Vector<u32>,
    pub(module) sl_at: Vector<u64>,
    pub(module) sl_in: Vector<u64>,
    pub(module) sl_bout: Vector<u64>,
    pub(module) sl_bgen: Vector<u64>,
    pub(module) sl_work: Vector<u32>,
    pub(module) sl_queued: Vector<bool>,
    pub(module) rpo: Vector<u32>,
    pub(module) order: Vector<u32>,
    pub(module) idom: Vector<u32>,
    pub(module) kid_at: Vector<u32>,
    pub(module) kids: Vector<u32>,
    pub(module) dpre: Vector<u32>,
    pub(module) dpost: Vector<u32>,
    pub(module) inner: Vector<u32>,
    pub(module) lparent: Vector<u32>,
    pub(module) preh: Vector<u32>,
    pub(module) writes: Vector<u64>,
    pub(module) icls: Vector<u8>,
    pub(module) pcls: Vector<u8>,
    pub(module) csite: Vector<u32>,
    pub(module) croot: Vector<u32>,
    pub(module) sgroup: Vector<u32>,
    pub(module) cgroup: Vector<u32>,
    pub(module) cbase: Vector<u8>,
    pub(module) sroot: Vector<Value>,
    pub(module) smulti: Vector<bool>,
    pub(module) site_cls: Vector<u64>,
    pub(module) imem: Vector<u64>,
    pub(module) sbits: u64,
    pub(module) fbits: u64,
    pub(module) obits: u64,
    pub(module) cnext: u32,
    pub(module) fcall: Vector<u32>,
    pub(module) sclass: Vector<u32>,
    pub(module) sloop: Vector<bool>,
    pub(module) oparam: Vector<u32>,
    pub(module) opmask: Vector<u64>,
    pub(module) ooff: Vector<u32>,
    pub(module) oload: Vector<u32>,
    pub(module) ostore: Vector<u32>,
    pub(module) okeys: Vector<u64>,
    pub(module) sroots: Vector<u64>,
    pub(module) oder: Vector<u32>,
    pub(module) ooffs: Vector<i64>,
    pub(module) ipin: Vector<bool>,
    pub(module) ppin: Vector<bool>,
    pub(module) cf_work: Vector<u32>,
    pub(module) esc_work: Vector<u32>,
    pub(module) slot_pins: Vector<u32>,
    pub(module) oload_pins: Vector<u32>,
    pub(module) view_pins: Vector<u64>,
    pub(module) acls: Vector<u8>,
    pub(module) aobj: Vector<u32>,
    pub(module) frz: Vector<bool>,
    pub(module) frz_ptr: Vector<bool>,
    pub(module) frz_par: Vector<u32>,
    pub(module) frz_off: Vector<i64>,
    pub(module) frz_pp: Vector<bool>,
    pub(module) frz_reach: Vector<bool>,
    pub(module) frz_seen: Vector<bool>,
    pub(module) frz_qblk: Vector<u32>,
    pub(module) ra_dep: Vector<u64>,
    pub(module) ra_idepth: Vector<u32>,
    pub(module) ra_ldepth: Vector<u32>,
    pub(package) mark: Vector<u32>,
    pub(module) hdr: Vector<bool>,
    pub(module) preader: Vector<u32>,
    pub(module) pcount: Vector<u8>,
    pub(module) icount: Vector<u8>,
    pub(module) ireader: Vector<u32>,
    pub(module) in_or: Vector<bool>,
    pub(module) counted: bool,
    pub(module) fresh: Vector<u32>,
    pub(package) pslots: bool,
    pub(package) defer_div: bool,
    pub(package) deferred: bool,
    pub(package) unit: u32,
    pub(module) fresh_ok: Vector<bool>,
    pub(module) fresh_free: Vector<u32>,
    pub(module) seen: Vector<bool>,
    pub(module) fstack: Vector<u32>,
    pub(module) fuses: Vector<Value>,
    pub(module) puser: Vector<u32>,
    pub(module) textra: Vector<u32>,
    pub(module) settle: Vector<u32>,
    pub(module) trepl: Vector<u64>,
    pub(module) pblock: Vector<u32>,
    pub(module) blk_of: Vector<u32>,
    pub(module) repl: Vector<u32>,
    pub(module) prepl: Vector<u32>,
    pub(module) frepl: Vector<u32>,
    pub(module) extra: Vector<u32>,
    pub(module) aggp: u64,
    pub(module) aggint: u64,
    pub(module) aggregs: u32,
    pub(module) aggload: [u32; 64],
    pub(module) entry_loads: Vector<u64>,
    pub(module) entry_fload: Vector<u8>,
    pub(module) efload_dirty: Vector<u32>,
    pub(module) fr_params: u64,
    pub(module) frel_params: u64,
    pub(module) aggal: Vector<u32>,
    pub(module) cmap: StaticVector<(u32, Value), COALESCE_PARAMS>,
    pub(module) rslot: Vector<u32>,
    pub(module) rcall: bool,
    pub(module) rload: Vector<Value>,
    pub(module) made: Map<u64, u32>,
    pub(module) moved: Vector<bool>,
    pub(module) nofx: Vector<bool>,
    pub(module) hoisted: Vector<u64>,
    pub(module) pnew: Vector<bool>,
    pub(module) ptypes: Vector<u8>,
    pub(module) pargs: Vector<Value>,
    pub(module) touched: Vector<bool>,
    pub(module) gchain: Vector<u32>,
    pub(module) gcmp: u32,
    pub(module) gout: u32,
    pub(module) gstay: bool,
    pub(module) rcount: Vector<u32>,
    pub(module) ruser: Vector<u32>,
    pub(module) rnodes: Vector<u32>,
    pub(module) rleaves: Vector<u32>,
    pub(module) rsums: Vector<u64>,
    pub(module) pre: Vector<u64>,
    pub(module) unbiased: Map<u32, u32>,
    pub(module) dfirst: Map<u64, u32>,
    pub(module) dhash: Vector<u64>,
    pub(module) dedge: Vector<u32>,
    pub(module) dslot: Vector<u32>,
    pub(module) dslots_ok: bool,
    pub(module) dpair: Vector<u64>,
    pub(module) duse: Vector<Value>,
    pub(module) dcopy: Map<u32, u32>,
    pub(module) dxs: Vector<u32>,
    pub(module) dys: Vector<u32>,
    pub(module) merged: bool,
    pub(module) selected: bool,
    pub(module) has_select: bool,
    pub(module) refold: bool,
    pub(module) exits: bool,
    pub(module) wait_copies: bool,
    pub(module) waited: bool,
    pub(module) rethru: bool,
    pub(module) unstored: bool,
    pub(module) rewrote: bool,
    pub(module) fed_key: Vector<u64>,
    pub(module) fed_ty: Vector<u8>,
    pub(module) fed_v: Vector<Value>,
    pub(module) wide_mask: u64,
    pub(module) copy_st: Vector<u32>,
    pub(module) copy_pst: Vector<u32>,
    pub(module) copy_dirty: Vector<u32>,
    pub(module) cmark: Vector<u32>,
    pub(module) cmark_id: u32,
    pub(module) cstack: Vector<u32>,
    pub(module) pre_at: Vector<u32>,
    pub(module) tdirty: Vector<u32>,
    pub(module) pc_uf: Vector<u32>,
    pub(module) pc_ext: Vector<Value>,
    pub(module) pc_bad: Vector<bool>,
    pub(module) pre_list: Vector<u32>,
    pub(module) pure: ScopedMap,
    pub(module) mem: ScopedMap,
    pub(module) cond: ScopedMap,
    pub(module) rel: ScopedMap,
    pub(module) srel: ScopedMap,
    pub(module) eqs: ScopedMap,
    pub(module) ub: ScopedMap,
    pub(module) nsigned: u32,
    pub(module) nkzero: u32,
    pub(module) ub_tags: u32,
    pub(module) ub_bloom: u64,
    pub(module) lb_bloom: u64,
    pub(module) sr_bloom: u64,
    pub(module) kzero_bloom: u64,
    pub(module) ub_end: Vector<u32>,
    pub(module) log: Vector<u8>,
    pub(module) places: Vector<Place>,
    pub(module) recent: Vector<u32>,
    pub(module) recent_cap: usize,
    pub(module) pend_cap: u32,
    pub(module) end_recent: Vector<u32>,
    pub(module) state: u32,
    pub(module) prior: u32,
    pub(module) pprior: u32,
    pub(module) tprior: u32,
    pub(module) tbefore: [u32; TBAA_TAGS],
    pub(module) tstate: [u32; TBAA_TAGS],
    pub(module) tags: Vector<u16>,
    pub(module) sbase: Vector<u32>,
    pub(module) soff: Vector<i64>,
    pub(module) sesc: Vector<bool>,
    pub(module) wr: Vector<SlotWrite>,
    pub(module) wat: Vector<u32>,
    pub(module) wl: Vector<SlotWrite>,
    pub(module) end_state: Vector<u32>,
    pub(module) pstate: u32,
    pub(module) end_pstate: Vector<u32>,
    pub(module) pder: Vector<u32>,
    pub(module) pwrite: Vector<bool>,
    pub(module) lst: Vector<u32>,
    pub(module) lst_at: Vector<u64>,
    pub(module) imprecise: Vector<u64>,
    pub(module) pesc: Vector<bool>,
    pub(module) pleak: Vector<bool>,
    pub(module) bwrites: Vector<u16>,
    pub(module) bw_blks: Vector<u32>,
    pub(module) bw_writes: Vector<u32>,
    pub(module) pre_dom: u32,
    pub(module) pre_cold: u32,
    pub(module) pre_d: usize,
    pub(module) pre_d_args: Vector<Value>,
    pub(module) pre_c_args: Vector<Value>,
    pub(module) pre_j_writes: Vector<u32>,
    pub(module) rmark: Vector<u32>,
    pub(module) rmark_gen: u32,
    pub(module) jat: Vector<u32>,
    pub(module) jcnt: Vector<u32>,
    pub(module) jdirty: Vector<u32>,
    pub(module) jfacts: Vector<JoinFact>,
    pub(module) rstack: Vector<u32>,
    pub(module) stack: Vector<u64>,
    pub(module) pend: Vector<u32>,
    pub(module) zrun: Vector<(u32, i64, i64, bool)>,
    pub(module) zsort: Vector<u64>,
    pub(module) zfill: Vector<(i64, i64, u32)>,
    pub(module) ip_base: Vector<u32>,
    pub(module) ip_off: Vector<i64>,
    pub(module) ip_ok: Vector<bool>,
    pub(module) ip_call: Vector<bool>,
    pub(module) ip_copy: Vector<u32>,
    pub(module) ip_wcopies: Vector<(u32, u32)>,
    pub(module) ip_head: Vector<u32>,
    pub(module) ip_tail: Vector<u32>,
    pub(module) ip_acc: Vector<(u32, u32)>,
    pub(module) ip_seen: Vector<bool>,
    pub(module) ip_todo: Vector<u32>,
    pub(module) ip_rp: Value,
    pub(module) fillc: Vector<u64>,
    pub(module) work: Vector<u32>,
    pub(module) bmap: Vector<u32>,
    pub(module) in_at: Vector<u32>,
    pub(module) ins: Vector<u32>,
    pub(module) insrc: Vector<u32>,
    pub(module) nxt: Vector<u32>,
    pub(module) sread: Vector<bool>,
    pub(module) sskip: Vector<bool>,
    pub(module) strk: Vector<bool>,
    pub(module) suse: Vector<SlotUse>,
    pub(module) sbuf: Vector<SlotUse>,
    pub(module) splaced: bool,
    pub(module) sat: Vector<u32>,
    pub(module) sbnd: Vector<u32>,
    pub(module) sgen: Vector<u64>,
    pub(module) skill: Vector<u64>,
    pub(module) sout: Vector<u64>,
    pub(module) sliv: Vector<u64>,
    pub(module) sused: Vector<u32>,
    pub(module) done_pool: Vector<u32>,
    pub(module) dp_gen: u32,
    pub(module) slot_mask: Vector<u64>,
    pub(module) params: Vector<u8>,
    pub(module) live: Vector<bool>,
    pub(module) uses: Vector<Value>,
    pub(module) wuse: Vector<u8>,
    pub(module) wuse_ok: bool,
    pub(module) pok: Vector<bool>, // per block parameter, whether `ptr_params` makes it a pointer
    pub(module) sn: Vector<u32>, // per instruction, the reads in its own block (`sink_heads`)
    pub(module) uargs: Vector<Value>, // the arguments of an edge `unnest` makes
    pub(module) sb: Vector<u32>, // per instruction, the one other block that reads it, NONE or MANY (`sink_heads`)
    pub(module) newidx: Vector<u32>,
    pub(module) into: Vector<u32>,
    pub(module) done: Vector<bool>,
    pub(module) prom: pr::Promoter,
    pub(module) pbody: Body,
    pub(package) cps: PoolScratch,
    pub(package) snap: Body,
    pub(package) unr: lu::LoopOpt,
    pub(module) slp: sl::Slp,
    pub(package) slp_cand: bool,
    pub(module) pairs: pa::Pairs,
    pub(module) wide: wd::Wide,
    pub(module) narrow: nw::Narrow,
    pub(module) wgt: Vector<u64>,
    pub(module) kept: u8,
    pub(module) ep: u32,
    pub(module) saved_ep: u32,
    pub(module) cl_prom: u32,
    pub(module) cl_places: u32,
    pub(module) cl_thread: u32,
    pub(module) cl_dedup: u32,
    pub(module) body_ops: u32,
    pub(module) body_ext: u32,
    pub(package) last_post_changed: bool,
    pub(module) blk_ops: Vector<u32>,
    pub(module) saved_nb: u32,
    pub(module) tterm_i: Vector<u32>,
    pub(module) tterm_v: Vector<Inst>,
    pub(module) ops_at: Vector<u32>,
    pub(module) ops_arg: Vector<u32>,
    pub(module) ops: Vector<Value>,
    pub(module) lb_at: Vector<u64>,
    pub(module) lbs: Vector<u32>,
    pub(module) lsort: Vector<u32>,
    pub(module) bw: Vector<u64>,
    pub(module) bt: Vector<u16>,
    pub(module) bpw: Vector<bool>,
    pub(module) bimp: Vector<u64>,
    pub(module) bst_at: Vector<u32>,
    pub(module) bst: Vector<u32>,
    pub(module) pundo: Vector<(u32, Inst)>,
    pub(module) plen: [u32; 6],
    pub(module) phd: Vector<u32>,
    pub(module) xat: Vector<u32>,
    pub(module) xarg: Vector<u32>,
    pub(module) xops: Vector<Value>,
    pub(module) splices: u32,
    pub(module) saved: Vector<Vector<u32>>,
    pub(module) saved_lb: Vector<u64>,
    pub(module) saved_ni: u32,
    pub(module) saved_np: u32,
    pub(module) saved_splice: u32,
    pub(module) saved_on: bool,
    pub(module) promote: bool,
    pub(package) shared: *const Pools,
    pub(package) csums: Vector<BodySum>,
    pub(package) has_csum: Vector<bool>,
    pub(package) cfg_cyclic: bool,
    pub(module) fx_sc: FxScratch,
    pub(module) sum_pass: Vector<u64>,
    pub(module) sum_poff: Vector<i64>,
    pub(module) sum_sp: Vector<u64>,
    pub(module) sl_ev_i: Vector<u32>,
    pub(module) sl_ev_k: Vector<u32>,
    pub(module) sl_ev_m: Vector<u64>,
    pub(module) sc_slot_to_c: Vector<u32>,
    pub(module) sc_lca: Vector<u32>,
    pub(module) sc_first: Vector<u32>,
    pub(module) sc_bad: Vector<bool>,
    pub(module) sc_uhead: Vector<u32>,
    pub(module) sc_unext: Vector<u32>,
    pub(module) sc_uk: Vector<u32>,
    pub(module) sc_uj: Vector<u32>,
    pub(module) sc_cs: Vector<u32>,
    pub(module) sc_ci: Vector<u32>,
    pub(module) sc_cb: Vector<u32>,
    pub(module) sc_sz: Vector<i64>,
    pub(module) dse_sbit: Vector<u8>,
    pub(module) dse_in: Vector<u64>,
    pub(module) dse_out: Vector<u64>,
    pub(module) dse_gen: Vector<u64>,
    pub(module) dse_kill: Vector<u64>,
    pub(module) his_ready: bool,
    pub(module) his_at: Vector<u32>,
    pub(module) his_inst: Vector<u32>,
    pub(module) his_blk: Vector<u32>,
    pub(module) his_pre_end: usize,
    pub(module) his_pre_slot: Vector<bool>,
    pub(module) dedup: DedupScratch,
    pub(module) ll: lu::LoopLatches,
    pub(module) ll_cnt: Vector<u32>,
    pub(package) pkg_sym_vec: *const u8,
    pub(package) pkg_sym_vfn: *const u8,
    pub(package) pkg_sym_n: usize,
    pub(package) pkg_preempt_sym: u32,
    pub(package) pkg_cancel_sym: u32,
}

// Reusable scratch tables for tail/block deduplication (`dedup_tails`), trampoline folding, and param-slot forwarding.
pub(module) struct DedupScratch {
    pub(module) rpos: Vector<u32>,
    pub(module) dead: Vector<bool>,
    pub(module) blks: Vector<u32>,
    pub(module) boff: Vector<u32>,
    pub(module) insts: Vector<u32>,
    pub(module) reg_b0: Vector<u32>,
    pub(module) reg_b1: Vector<u32>,
    pub(module) reg_o0: Vector<u32>,
    pub(module) reg_next: Vector<u32>,
    pub(module) hmap: Map<u64, u32>,
    pub(module) merges: Vector<(u32, u32)>,
    pub(module) hoisted_reg: Vector<bool>,
    pub(module) reg_edge: Vector<u32>,
    pub(module) const_map: Map<u32, u32>,
    pub(module) tramp_blk: Vector<u32>,
    pub(module) tramp_edge: Vector<u32>,
    pub(module) tramp_map: Map<u64, u32>,
    pub(module) tramp_next: Vector<u32>,
    pub(module) ps_fwd: Vector<Value>,
    pub(module) ps_pder: Vector<u32>,
    pub(module) ps_poff: Vector<i64>,
    pub(module) uc_used: Vector<bool>,
    pub(module) cc_done: Vector<bool>,
}

extend DedupScratch {
    pub(module) fn new() DedupScratch {
        return DedupScratch {
            rpos: Vector::<u32>::new(),
            dead: Vector::<bool>::new(),
            blks: Vector::<u32>::new(),
            boff: Vector::<u32>::new(),
            insts: Vector::<u32>::new(),
            reg_b0: Vector::<u32>::new(),
            reg_b1: Vector::<u32>::new(),
            reg_o0: Vector::<u32>::new(),
            reg_next: Vector::<u32>::new(),
            hmap: Map::<u64, u32>::new(),
            merges: Vector::<(u32, u32)>::new(),
            hoisted_reg: Vector::<bool>::new(),
            reg_edge: Vector::<u32>::new(),
            const_map: Map::<u32, u32>::new(),
            tramp_blk: Vector::<u32>::new(),
            tramp_edge: Vector::<u32>::new(),
            tramp_map: Map::<u64, u32>::new(),
            tramp_next: Vector::<u32>::new(),
            ps_fwd: Vector::<Value>::new(),
            ps_pder: Vector::<u32>::new(),
            ps_poff: Vector::<i64>::new(),
            uc_used: Vector::<bool>::new(),
            cc_done: Vector::<bool>::new(),
        };
    }
}

/// Inlining, loop-transform, and worker-thread budgets for package optimization.
pub(package) struct Config {
    pub(package) inline: il::Budget,
    pub(package) loops: lu::Budgets,
    pub(package) jobs: u32,
}

extend Config as Copy {}

// Byte-range access record `[lo, hi)` on a local stack slot collected for `dse_slots` liveness analysis.
pub(module) struct SlotUse {
    pub(package) slot: u32,
    pub(package) inst: u32,
    pub(package) blk: u32,
    pub(package) at: u32, // instruction offset within `blk`
    pub(package) lo: u32,
    pub(package) hi: u32,
    pub(package) kind: u8, // SU_READ, SU_WRITE, or SU_WEAK
}

extend SlotUse as Copy {}

pub(module) const SU_READ: u8 = 0;
pub(module) const SU_WRITE: u8 = 1;
pub(module) const SU_WEAK: u8 = 2;
pub(module) const SU_LISTED: u32 = 0xFFFFFFFE;
pub(module) const CELLS_BATCH: u32 = 512;
pub(module) const CELLS_WORDS: usize = 1 << 22;

// Recorded write interval `[off, end)` on a stack slot used for copy/fill elimination and dead-store tracking.
pub(module) struct SlotWrite {
    pub(package) slot: u32,
    pub(package) off: i64,
    pub(package) end: i64,
    pub(package) inst: u32,
    pub(package) blk: u32,
    pub(package) copy: u32, // source copy instruction if written via `O_MEMCPY`, else `NONE`
    pub(package) fill: u32, // fill instruction if written via `O_MEMSET`, else `NONE`
}

extend SlotWrite as Copy {}

// Dominator-scoped load/store forwarding entry keyed by `(addr, off, ty, tag)` and memory-epoch `mem`.
pub(module) struct Place {
    pub(package) addr: u32,
    pub(package) off: u32,
    pub(package) ty: u8,
    pub(package) tag: u8, // TBAA class tag
    pub(package) state: u32,
    pub(package) val: u32, // forwarded SSA value
    pub(package) mem: u64, // alias-class memory version stamp when recorded
}

extend Place as Copy {}

// Merged range and known-width/witness facts joined across all live incoming edges of a block parameter.
pub(module) struct JoinFact {
    pub(package) lo: u64,
    pub(package) hi: u64,
    pub(package) slo: i64,
    pub(package) shi: i64,
    pub(package) sk: bool, // true when signed interval `slo..=shi` is valid
    pub(package) w: [Value; 2], // up to two dominating upper-bound witness values
    pub(package) ws: [bool; 2],
    pub(package) nw: u32,
    pub(package) sw: Value, // common signed witness value, or `VNONE`
    pub(package) dead: bool, // true if all incoming edges were proved unreachable
    pub(package) z0: bool, // true if every incoming value is non-zero
}

extend JoinFact as Copy {}

extend Opt {
    pub(package) fn new() Opt {
        return Opt::empty_like(!stdlib::env_is("SC_LIR_PROMOTE", "0"), null);
    }

    fn empty_like(promote: bool, shared: *const Pools) Opt {
        return Opt {
            pslots: true,
            recent_cap: RECENT_MAX,
            pend_cap: PEND_MAX,
            unit: NONE,
            gcmp: NONE,
            gout: NONE,
            pre_dom: NONE,
            pre_cold: NONE,
            ip_rp: VNONE,
            aggload: [NONE; 64],
            cmap: StaticVector::<(u32, Value), COALESCE_PARAMS>::new(),
            prom: pr::Promoter::new(),
            pbody: Body::new(),
            cps: PoolScratch::new(),
            snap: Body::empty(),
            unr: lu::LoopOpt::new(),
            slp: sl::Slp::new(),
            pairs: pa::Pairs::new(),
            wide: wd::Wide::new(),
            narrow: nw::Narrow::new(),
            kept: K_NONE,
            ep: 1,
            saved_ep: 0,
            cl_prom: 0,
            cl_places: 0,
            cl_thread: 0,
            cl_dedup: 0,
            promote: promote,
            shared: shared,
            fx_sc: FxScratch::new(),
            pure: ScopedMap::default(),
            mem: ScopedMap::default(),
            cond: ScopedMap::default(),
            rel: ScopedMap::default(),
            srel: ScopedMap::default(),
            eqs: ScopedMap::default(),
            ub: ScopedMap::default(),
            dedup: DedupScratch::new(),
            ll: lu::LoopLatches::new(),
            ll_cnt: Vector::<u32>::new(),
            pkg_sym_vec: null,
            pkg_sym_vfn: null,
            pkg_sym_n: 0,
            pkg_preempt_sym: NONE,
            pkg_cancel_sym: NONE,
        };
    }

    /// Release bloated optimizer buffers after an outlier large body; O(1) no-op for normal bodies.
    pub(package) fn shrink_if_large(self: &mut Self) {
        if self.pbody.insts.capacity() <= 32768 && self.snap.insts.capacity() <= 32768 && self.icls.capacity() <= 32768 && self.rpo.capacity() <= 4096 && self.places.capacity() <= 16384 && self.pure.head.len() <= 16384 && self.mem.head.len() <= 16384 && self.cps.out.capacity() <= 65536 {
            return;
        }
        let pvec = self.pkg_sym_vec;
        let pvfn = self.pkg_sym_vfn;
        let pn = self.pkg_sym_n;
        let ppre = self.pkg_preempt_sym;
        let pcan = self.pkg_cancel_sym;
        *self = Opt::empty_like(self.promote, self.shared);
        self.pkg_sym_vec = pvec;
        self.pkg_sym_vfn = pvfn;
        self.pkg_sym_n = pn;
        self.pkg_preempt_sym = ppre;
        self.pkg_cancel_sym = pcan;
    }

    pub(package) const fn call_fx(self: &Self, pk: &Package, b: &Body, t: Inst) u8 {
        if t.a as usize < self.has_csum.len() && self.has_csum[t.a as usize] {
            return self.csums[t.a as usize].fx;
        }
        let s = b.syms[t.a as usize];
        if s >= 0x80000000u32 {
            return FX_READ | FX_WRITE | FX_STALL | FX_PREEMPT;
        }
        return pk.syms[s as usize].fx;
    }

    pub(package) const fn call_esc(self: &Self, pk: &Package, b: &Body, t: Inst) u64 {
        if t.a as usize < self.has_csum.len() && self.has_csum[t.a as usize] {
            return self.csums[t.a as usize].esc;
        }
        let s = b.syms[t.a as usize];
        if s >= 0x80000000u32 {
            return ~0u64;
        }
        return pk.syms[s as usize].esc;
    }

    pub(package) const fn call_wargs(self: &Self, pk: &Package, b: &Body, t: Inst) u64 {
        if t.a as usize < self.has_csum.len() && self.has_csum[t.a as usize] {
            return self.csums[t.a as usize].wargs;
        }
        let s = b.syms[t.a as usize];
        if s >= 0x80000000u32 {
            return ~0u64;
        }
        return pk.syms[s as usize].wargs;
    }

    pub(module) const fn call_no_escape(self: &Self, pk: &Package, b: &Body, t: Inst, v: Value) bool {
        if t.op != O_CALL {
            return false;
        }
        let esc = self.call_esc(pk, b, t);
        for k in 0..t.aux as u32 {
            if b.pool[(t.c + k) as usize] == v && (k >= 64 || (esc >> k as u64 & 1) != 0) {
                return false;
            }
        }
        return true;
    }

    @always_inline
    pub(module) const fn lends(self: &Self, pk: &Package, b: &Body, t: Inst, v: Value) bool {
        if t.op != O_CALL {
            return false;
        }
        return self.lends_call(pk, b, t, v);
    }

    @noinline
    const fn lends_call(self: &Self, pk: &Package, b: &Body, t: Inst, v: Value) bool {
        let rw = self.call_wargs(pk, b, t) | self.call_esc(pk, b, t);
        for k in 0..t.aux as u32 {
            if b.pool[(t.c + k) as usize] == v && (k >= 64 || (rw >> k as u64 & 1) != 0) {
                return false;
            }
        }
        return true;
    }

    pub(module) const fn result_arg(self: &Self, pk: &Package, b: &Body, t: Inst) Value {
        if t.op != O_CALL {
            return VNONE;
        }
        let np = b.pool[t.b as usize];
        if (b.pool[t.b as usize + 2] & AGG) == 0 || t.aux != np + 1 || np >= 64 || (self.call_esc(pk, b, t) >> np as u64 & 1) != 0 {
            return VNONE;
        }
        return b.pool[(t.c + np) as usize];
    }

    @always_inline
    pub(module) const fn writes_inst(self: &Self, pk: &Package, b: &Body, t: Inst) bool {
        return (op_flags(t.op) & OF_MEM_WRITE) != 0 && (t.op != O_CALL || (self.call_fx(pk, b, t) & (FX_WRITE | FX_ARG | FX_PREEMPT)) != 0) && !(t.op == O_SYS && sys_is_prefetch(
            t.aux,
        ));
    }

    pub(module) const fn call_ret_range(self: &Self, t: Inst) Option<(i64, i64)> {
        if t.op != O_CALL || t.a as usize >= self.has_csum.len() || !self.has_csum[t.a as usize] {
            return None;
        }
        let s = self.csums[t.a as usize];
        if (s.ret_flags & RET_RANGE) != 0 {
            return Some((s.ret_lo, s.ret_hi));
        }
        if (s.ret_flags & RET_BOOL) != 0 {
            return Some((0, 1));
        }
        return None;
    }
    /// Return whether `cfg` is live on the current body and proved it acyclic.
    pub(package) const fn known_acyclic(self: &Self) bool {
        return (self.kept & KB_CFG) != 0 && !self.cfg_cyclic;
    }

    pub(module) const fn bump_ep(self: &mut Self) {
        self.ep = self.ep.wrapping_add(1);
        if self.ep == 0 {
            self.ep = 1;
            self.saved_ep = 0;
            self.cl_prom = 0;
            self.cl_places = 0;
            self.cl_thread = 0;
            self.cl_dedup = 0;
        }
    }

    /// Invalidate all cached per-body analyses before switching bodies or after CFG mutations.
    pub(package) const fn forget(self: &mut Self) {
        self.kept = K_NONE;
        self.wuse_ok = false;
        self.counted = false;
        self.his_ready = false;
        self.bump_ep();
    }

    /// Invalidate instruction/memory/slot tables while keeping CFG, predecessor lists, dominators,
    /// and loop nest live. Sound only when block count, edge targets, and terminator opcodes did not change.
    pub(package) const fn forget_insts(self: &mut Self) {
        self.kept &= KB_CFG | KB_PREDS | KB_DOM | KB_NEST;
        self.wuse_ok = false;
        self.counted = false;
        self.his_ready = false;
        self.bump_ep();
    }

    /// Return whether `b` contains `O_FDIV` or `O_FSQRT` (O(1) when `KB_INSTS` is live).
    pub(package) const fn has_fdiv_sqrt(self: &Self, b: &Body) bool {
        if (self.kept & KB_INSTS) != 0 {
            return (self.body_ops & OF_FDIV_SQRT) != 0;
        }
        for i in 0..b.insts.len() {
            let op = b.insts[i].op;
            if op == O_FDIV || op == O_FSQRT {
                return true;
            }
        }
        return false;
    }

    /// O(1) exact pre-filter for `O_SWITCH` (or pointer `O_SELECT` when `tables` is true) when `KB_INSTS` is live.
    pub(package) const fn has_switch_work(self: &Self, tables: bool) bool {
        if (self.kept & KB_INSTS) == 0 {
            return true;
        }
        return (self.body_ops & OF_SWITCH) != 0 || tables && (self.body_ext & BX_PTR_SELECT) != 0;
    }

    /// O(1) exact pre-filter for `O_ASSUME` when `KB_INSTS` is live.
    pub(package) const fn has_assume(self: &Self) bool {
        return (self.kept & KB_INSTS) == 0 || (self.body_ext & BX_ASSUME) != 0;
    }

    /// O(1) exact pre-filter for `vec_minmaxes` (`O_VSEL` or vector `O_AND`) when `KB_INSTS` is live.
    pub(package) const fn has_vec_minmax(self: &Self) bool {
        return (self.kept & KB_INSTS) == 0 || (self.body_ext & BX_VEC_MINMAX) != 0;
    }

    /// O(1) exact pre-filter for direct `O_CALL` when `KB_INSTS` is live.
    pub(package) const fn has_dcall(self: &Self) bool {
        return (self.kept & KB_INSTS) == 0 || (self.body_ext & BX_DCALL) != 0;
    }

    /// O(1) exact pre-filter for indirect `O_CALLIND` when `KB_INSTS` is live.
    pub(package) const fn has_callind(self: &Self) bool {
        return (self.kept & KB_INSTS) == 0 || (self.body_ext & BX_CALLIND) != 0;
    }

    /// O(1) exact pre-filter for `O_BR` when `KB_INSTS` is live.
    pub(package) const fn has_br(self: &Self) bool {
        return (self.kept & KB_INSTS) == 0 || (self.body_ops & OF_BR) != 0;
    }

    /// Return whether `b` may have a direct self-call to body `j` (O(1) when no `O_CALL`).
    pub(package) const fn may_self_call(self: &Self, pk: &Package, b: &Body, j: u32) bool {
        if (self.kept & KB_INSTS) != 0 && (self.body_ext & BX_DCALL) == 0 {
            return false;
        }
        for s in 0..b.syms.len() {
            let sy = pk.syms[b.syms[s] as usize];
            if sy.kind == SK_FUNC && sy.def == j {
                return true;
            }
        }
        return false;
    }

    /// Return whether `b` contains any `T_I128` param or instruction (O(1) when `KB_INSTS` is live).
    pub(package) const fn has_i128(self: &Self, b: &Body) bool {
        if (self.kept & KB_INSTS) != 0 {
            return (self.body_ext & BX_I128) != 0;
        }
        return pa::has_i128(b);
    }

    /// Return whether `b` contains any vector wider than `rb` bytes (O(1) fast-out when `KB_INSTS` is live).
    pub(package) const fn has_wide(self: &Self, b: &Body, rb: u32) bool {
        if (self.kept & KB_INSTS) != 0 {
            if (self.body_ext & BX_VEC) == 0 {
                return false;
            }
            if rb >= 32 && (self.body_ext & BX_VEC_GT32) == 0 {
                return false;
            }
            if rb >= 16 && (self.body_ext & BX_VEC_GT16) == 0 {
                return false;
            }
        }
        return wd::has_wide(b, rb);
    }

    fn ptr_params(self: &mut Self, pk: &Package, b: &mut Body) bool {
        if (self.kept & KB_INSTS) != 0 && (self.body_ops & OF_PTRTOINT) == 0 {
            return false;
        }
        let np = b.params.len();
        let it = int_type(pk.ptr_bytes);
        let e0 = b.blocks[0].param_len as usize;
        fill(&mut self.pok, np, false);
        let mut any = false;
        for q in e0..np {
            self.pok[q] = b.params[q] == it;
            any = any || self.pok[q];
        }
        if !any {
            return false;
        }
        let mut casts = false;
        for i in 0..b.insts.len() {
            let t = b.insts[i];
            if t.op == O_PTRTOINT && b.type_of(t.a) == T_PTR {
                casts = true;
                break;
            }
        }
        if !casts {
            return false;
        }
        for k in 0..b.blocks.len() {
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                self.uses.truncate(0);
                lv::uses_into(b, t, &mut self.uses);
                for u in 0..self.uses.len() {
                    let v = self.uses[u];
                    if (v & VPARAM) != 0 && v != VNONE && !(t.op == O_INTTOPTR && t.a == v) {
                        self.pok[(v & ~VPARAM) as usize] = false;
                    }
                }
                if !is_terminator(t.op) {
                    continue;
                }
                b.succ_edges(t, &mut self.edges);
                for x in 0..self.edges.len() {
                    let ed = self.edges[x];
                    let ps = b.blocks[b.edge_target(ed) as usize].param_start;
                    for q in 0..b.edge_nargs(ed) {
                        let a = b.edge_arg(ed, q);
                        if (a & VPARAM) != 0 && a != VNONE {
                            self.pok[(a & ~VPARAM) as usize] = false;
                        }
                        if !is_op(b, a, O_PTRTOINT) || b.type_of(b.insts[a as usize].a) != T_PTR {
                            self.pok[(ps + q) as usize] = false;
                        }
                    }
                }
            }
        }
        any = false;
        for q in e0..np {
            if self.pok[q] {
                b.params[q] = T_PTR;
                any = true;
            }
        }
        if !any {
            return false;
        }
        for k in 0..b.blocks.len() {
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op == O_INTTOPTR && (t.a & VPARAM) != 0 && t.a != VNONE && self.pok[(t.a & ~VPARAM) as usize] {
                    b.insts[i as usize] = Inst { op: O_PTRADD, ty: T_PTR, aux: 0, a: t.a, b: VNONE, c: 0 };
                }
                if !is_terminator(t.op) {
                    continue;
                }
                b.succ_edges(t, &mut self.edges);
                for x in 0..self.edges.len() {
                    let ed = self.edges[x];
                    let ps = b.blocks[b.edge_target(ed) as usize].param_start;
                    for q in 0..b.edge_nargs(ed) {
                        let a = b.edge_arg(ed, q);
                        if self.pok[(ps + q) as usize] && is_op(b, a, O_PTRTOINT) {
                            b.pool[(ed + 2 + q) as usize] = b.insts[a as usize].a;
                        }
                    }
                }
            }
        }
        return true;
    }

    pub(package) fn unnest(self: &mut Self, pk: &Package, b: &mut Body) bool {
        if b.naked || self.known_acyclic() {
            return false;
        }
        let mut any = false;
        for _ in 0..b.blocks.len() {
            self.tables(pk, b, K_NEST);
            if self.lbs.len() == 0 {
                break;
            }
            let mut did = false;
            for h1 in 0..b.blocks.len() as u32 {
                let hb = b.blocks[h1 as usize];
                let t = term(b, h1);
                if self.inner[h1 as usize] != h1 || hb.len != 1 || t.op != O_JMP {
                    continue;
                }
                let h2 = b.edge_target(t.a);
                if h2 == h1 || self.inner[h2 as usize] != h2 || self.lparent[h2 as usize] != h1 || self.pred_at[h2 as usize + 1] - self.pred_at[h2 as usize] < 2 {
                    continue;
                }
                let np = hb.param_len as u32;
                let na = b.edge_nargs(t.a);
                let mut ok = true;
                for q in 0..na {
                    let a = b.edge_arg(t.a, q);
                    let r = a & ~VPARAM;
                    ok = ok && (a & VPARAM) != 0 && a != VNONE && r >= hb.param_start && r < hb.param_start + np;
                    for q2 in 0..q {
                        ok = ok && b.edge_arg(t.a, q2) != a;
                    }
                }
                for x in self.pred_at[h2 as usize]..self.pred_at[h2 as usize + 1] {
                    let s = self.preds[x as usize];
                    let op = term(b, s).op;
                    ok = ok && (s == h1 || self.dominates(h2, s) && (op == O_JMP || op == O_BR));
                }
                if ok && na != 0 {
                    for k in 0..b.blocks.len() {
                        if self.rpo[k] == NONE {
                            continue;
                        }
                        let bk = b.blocks[k];
                        for i in bk.start..bk.start + bk.len {
                            if i == hb.start {
                                continue;
                            }
                            for u in self.ops_at[i as usize]..self.ops_at[i as usize + 1] {
                                let v = self.ops[u as usize];
                                if (v & VPARAM) == 0 || v == VNONE {
                                    continue;
                                }
                                let r = v & ~VPARAM;
                                if r < hb.param_start || r >= hb.param_start + np {
                                    continue;
                                }
                                for q in 0..na {
                                    if b.edge_arg(t.a, q) == v {
                                        ok = false;
                                        break;
                                    }
                                }
                                if !ok {
                                    break;
                                }
                            }
                            if !ok {
                                break;
                            }
                        }
                        if !ok {
                            break;
                        }
                    }
                }
                if !ok {
                    continue;
                }
                for x in self.pred_at[h2 as usize]..self.pred_at[h2 as usize + 1] {
                    let s = self.preds[x as usize];
                    if s == h1 || x > self.pred_at[h2 as usize] && self.preds[x as usize - 1] == s {
                        continue;
                    }
                    let st = term(b, s);
                    for side in 0..2u32 {
                        let e = if side == 0 {
                            if st.op == O_JMP {
                                st.a
                            } else {
                                st.b
                            }
                        } else if st.op == O_BR {
                            st.c
                        } else {
                            NONE
                        };
                        if e == NONE || b.edge_target(e) != h2 {
                            continue;
                        }
                        self.uargs.truncate(0);
                        for r in 0..np {
                            let pv = VPARAM | hb.param_start + r;
                            let mut v = pv;
                            for q in 0..na {
                                if b.edge_arg(t.a, q) == pv {
                                    v = b.edge_arg(e, q);
                                }
                            }
                            self.uargs.push(v);
                        }
                        let ne = b.edge(h1, &self.uargs);
                        let at = (b.blocks[s as usize].start + b.blocks[s as usize].len - 1) as usize;
                        if st.op == O_JMP {
                            b.insts.index_mut(at).a = ne;
                        } else if side == 0 {
                            b.insts.index_mut(at).b = ne;
                        } else {
                            b.insts.index_mut(at).c = ne;
                        }
                    }
                }
                did = true;
                any = true;
                break;
            }
            if !did {
                break;
            }
            self.forget();
        }
        return any;
    }

    pub(package) fn merge_heads(self: &mut Self, pk: &Package, b: &mut Body) bool {
        if b.naked || self.known_acyclic() {
            return false;
        }
        self.tables(pk, b, K_NEST);
        if self.lbs.len() == 0 {
            return false;
        }
        self.tables(pk, b, K_MEM);
        self.fresh(b);
        self.pure.clear_keeping(KEEP_SLOTS);
        self.made.clear_keeping(KEEP_SLOTS);
        let mut any = false;
        for h in 0..b.blocks.len() as u32 {
            let hb = b.blocks[h as usize];
            if self.inner[h as usize] == h && term(b, h).op == O_BR && self.merge_exits(pk, b, h, hb.start + hb.len - 1) {
                any = true;
            }
        }
        if any {
            self.rebuild(pk, b);
        }
        return any;
    }

    /// Sink loop-header and branch-header pure instructions (and non-volatile loads before writes)
    /// into dominated single-predecessor successor blocks where all uses reside, reducing work on
    /// untaken branches and loop exit paths across up to 3 fixpoint passes.
    pub(package) fn sink_heads(self: &mut Self, pk: &Package, b: &mut Body) bool {
        if b.naked || b.blocks.len() < 3 || (self.kept & KB_INSTS) != 0 && (self.body_ops & OF_BR) == 0 {
            return false;
        }
        let mut hdr_any = false;
        for _pass in 0..3 {
            self.tables(pk, b, K_NEST);
            if self.lbs.len() == 0 {
                let mut has_br = false;
                for oi in 0..self.order.len() {
                    let h = self.order[oi];
                    let hb = b.blocks[h as usize];
                    if hb.len < 2 {
                        continue;
                    }
                    let t = term(b, h);
                    if t.op == O_BR && !same_edge(b, t.b, t.c) {
                        let x = b.edge_target(t.b);
                        let y = b.edge_target(t.c);
                        if (b.blocks[x as usize].flags & BLOCK_RARE) == 0 && (b.blocks[y as usize].flags & BLOCK_RARE) == 0 {
                            has_br = true;
                            break;
                        }
                    }
                }
                if !has_br {
                    break;
                }
            }
            self.tables(pk, b, K_MEM);
            let nb = b.blocks.len();
            let ni = b.insts.len();
            fill(&mut self.sn, ni, 0);
            fill(&mut self.sb, ni, NONE);
            for k in 0..nb {
                if self.rpo[k] == NONE {
                    continue;
                }
                let bk = b.blocks[k];
                for i in bk.start..bk.start + bk.len {
                    for u in self.ops_at[i as usize]..self.ops_at[i as usize + 1] {
                        let v = self.ops[u as usize];
                        if (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
                            continue;
                        }
                        if self.blk_of[v as usize] == k as u32 {
                            self.sn[v as usize] += 1;
                        } else if self.sb[v as usize] == NONE || self.sb[v as usize] == k as u32 {
                            self.sb[v as usize] = k as u32;
                        } else if self.sb[v as usize] != MANY {
                            let mut cur = self.sb[v as usize];
                            for _ in 0..nb {
                                if cur == NONE || self.dominates(cur, k as u32) {
                                    break;
                                }
                                cur = self.idom[cur as usize];
                            }
                            self.sb[v as usize] = ast::pick(cur == NONE, MANY, cur);
                        }
                    }
                }
            }
            self.fresh(b);
            let mut any = false;
            for oi in 0..self.order.len() {
                let h = self.order[oi];
                let hb = b.blocks[h as usize];
                if hb.len < 2 {
                    continue;
                }
                let t = term(b, h);
                if t.op != O_BR || same_edge(b, t.b, t.c) {
                    continue;
                }
                let x = b.edge_target(t.b);
                let y = b.edge_target(t.c);
                let is_hdr = self.inner[h as usize] == h;
                let mut targets: [u32; 2] = [NONE; 2];
                let mut nt: usize = 0;
                if is_hdr {
                    let u = if self.inner[x as usize] == h && x != h && self.inner[y as usize] != h {
                        x
                    } else if self.inner[y as usize] == h && y != h && self.inner[x as usize] != h {
                        y
                    } else {
                        NONE
                    };
                    if u != NONE && b.blocks[u as usize].len >= 2 && self.pred_at[u as usize + 1] - self.pred_at[u as usize] == 1 {
                        targets[0] = u;
                        nt = 1;
                    }
                } else if self.inner[h as usize] == NONE {
                    if x != h && x != 0 && self.inner[x as usize] == NONE && b.blocks[x as usize].len >= 2 && self.pred_at[x as usize + 1] - self.pred_at[x as usize] == 1 && (b.blocks[y as usize].flags & BLOCK_RARE) == 0 {
                        targets[nt] = x;
                        nt += 1;
                    }
                    if y != h && y != 0 && self.inner[y as usize] == NONE && b.blocks[y as usize].len >= 2 && self.pred_at[y as usize + 1] - self.pred_at[y as usize] == 1 && (b.blocks[x as usize].flags & BLOCK_RARE) == 0 {
                        targets[nt] = y;
                        nt += 1;
                    }
                }
                let n0 = self.pre.len();
                let mut mem_written = false;
                for j in 1..hb.len {
                    let i = hb.start + hb.len - 1 - j;
                    if self.moved[i as usize] {
                        continue;
                    }
                    let s = b.insts[i as usize];
                    let op = s.op;
                    let mut agg_param_load = false;
                    if h == 0 && op == O_LOAD && (s.a & VPARAM) != 0 && b.sig != NONE {
                        let p0 = b.blocks[0].param_start;
                        let pid = s.a & ~VPARAM;
                        if pid >= p0 {
                            let q = pid - p0;
                            let np = b.pool[b.sig as usize];
                            if q < np && (b.pool[(b.sig + 3 + q) as usize] & AGG) != 0 {
                                agg_param_load = true;
                            }
                        }
                    }
                    let load_ok = !is_hdr && !mem_written && !agg_param_load && op == O_LOAD && (s.aux & MEM_VOLATILE) == 0;
                    let pure_ok = op == O_ICONST || op == O_FCONST || op >= O_ADD && op <= O_INTTOPTR && !(op >= O_SDIV && op <= O_UREM) && !(op >= O_ADDO && op <= O_MULO) || op == O_PTRADD || op == O_SELECT;
                    let r = self.sb[i as usize];
                    let mut dest = NONE;
                    if (load_ok || pure_ok) && self.sn[i as usize] == 0 && r != NONE && r != MANY {
                        for ti in 0..nt {
                            let u = targets[ti];
                            if r == u || self.dominates(u, r) {
                                dest = u;
                                break;
                            }
                        }
                        if self.inner[h as usize] == NONE && pure_ok && r != h && r != 0 && self.inner[r as usize] == NONE && b.blocks[r as usize].len >= 2 && self.dominates(
                            h,
                            r,
                        ) {
                            dest = r;
                        }
                    }
                    if dest == NONE {
                        if writes_memory(s) {
                            mem_written = true;
                        }
                        continue;
                    }
                    self.moved[i as usize] = true;
                    self.blk_of[i as usize] = dest;
                    self.pre.push(b.blocks[dest as usize].start as u64 << 32 | i as u64);
                    for u in self.ops_at[i as usize]..self.ops_at[i as usize + 1] {
                        let v = self.ops[u as usize];
                        if (v & (VPARAM | VFLAG)) == 0 && v != VNONE && !self.moved[v as usize] && self.blk_of[v as usize] == h {
                            self.sn[v as usize] -= 1;
                            if self.sb[v as usize] == NONE || self.sb[v as usize] == dest {
                                self.sb[v as usize] = dest;
                            } else if self.sb[v as usize] != MANY {
                                let mut cur = self.sb[v as usize];
                                for _ in 0..nb {
                                    if cur == NONE || self.dominates(cur, dest) {
                                        break;
                                    }
                                    cur = self.idom[cur as usize];
                                }
                                self.sb[v as usize] = ast::pick(cur == NONE, MANY, cur);
                            }
                        }
                    }
                }
                let n1 = self.pre.len();
                for q in 0..(n1 - n0) / 2 {
                    let a = self.pre[n0 + q];
                    self.pre[n0 + q] = self.pre[n1 - 1 - q];
                    self.pre[n1 - 1 - q] = a;
                }
                if n1 != n0 {
                    any = true;
                    if is_hdr {
                        hdr_any = true;
                    }
                }
            }
            if !any {
                break;
            }
            self.rebuild(pk, b);
        }
        return hdr_any;
    }

    pub(package) fn sink_cold_ptradds(self: &mut Self, pk: &Package, b: &mut Body) bool {
        if b.naked || b.blocks.len() < 3 || (self.kept & KB_INSTS) != 0 && (self.body_ops & OF_PTRADD) == 0 {
            return false;
        }
        let nb = b.blocks.len();
        let mut any_rare = false;
        for k in 0..nb {
            if (b.blocks[k].flags & BLOCK_RARE) != 0 {
                any_rare = true;
                break;
            }
        }
        if !any_rare {
            return false;
        }
        self.tables(pk, b, K_MEM);
        let ni = b.insts.len();
        fill(&mut self.sn, ni, 0);
        fill(&mut self.sb, ni, NONE);
        let mut any_cand = false;
        for k in 0..nb {
            if self.rpo[k] == NONE || (b.blocks[k].flags & BLOCK_RARE) != 0 {
                continue;
            }
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op == O_PTRADD && t.b == VNONE && t.c != 0 {
                    let base_cand = (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && b.insts[t.a as usize].op == O_PTRADD && b.insts[t.a as usize].b == VNONE && b.insts[t.a as usize].c != 0 && (b.blocks[self.blk_of[t.a as usize] as usize].flags & BLOCK_RARE) == 0;
                    if !base_cand {
                        self.sn[i as usize] = 1;
                        any_cand = true;
                    }
                }
            }
        }
        if !any_cand {
            return false;
        }
        for k in 0..nb {
            if self.rpo[k] == NONE {
                continue;
            }
            let rare_k = (b.blocks[k].flags & BLOCK_RARE) != 0;
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                for u in self.ops_at[i as usize]..self.ops_at[i as usize + 1] {
                    let v = self.ops[u as usize];
                    if (v & (VPARAM | VFLAG)) != 0 || v == VNONE || self.sn[v as usize] == 0 {
                        continue;
                    }
                    if !rare_k {
                        self.sn[v as usize] = 0;
                    } else if self.sb[v as usize] != k as u32 {
                        self.sb[v as usize] = k as u32;
                        self.sn[v as usize] += 1;
                    }
                }
            }
        }
        let mut any_sink = false;
        for i in 0..ni {
            if self.sn[i] >= 2 && self.sn[i] <= 17 {
                any_sink = true;
            } else {
                self.sn[i] = 0;
            }
        }
        if !any_sink {
            return false;
        }
        self.fresh(b);
        fill(&mut self.work, ni, NONE);
        fill(&mut self.mark, ni, VNONE);
        for k in 0..nb {
            if self.rpo[k] == NONE || (b.blocks[k].flags & BLOCK_RARE) == 0 {
                continue;
            }
            let bk = b.blocks[k];
            let k32 = k as u32;
            let mut blk_any = false;
            for i in bk.start..bk.start + bk.len {
                for u in self.ops_at[i as usize]..self.ops_at[i as usize + 1] {
                    let v = self.ops[u as usize];
                    if (v & (VPARAM | VFLAG)) == 0 && v != VNONE && v as usize < ni && self.sn[v as usize] != 0 && self.work[v as usize] != k32 {
                        self.work[v as usize] = k32;
                        let nv = self.at_start(b, k32, b.insts[v as usize]);
                        self.mark[v as usize] = nv;
                        blk_any = true;
                    }
                }
            }
            if !blk_any {
                continue;
            }
            for i in bk.start..bk.start + bk.len {
                let mut t = b.insts[i as usize];
                let m = lv::op_use_mask(t.op);
                if (m & lv::U_A) != 0 && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && t.a as usize < ni && self.work[t.a as usize] == k32 {
                    t.a = self.mark[t.a as usize];
                }
                if (m & lv::U_B) != 0 && (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE && t.b as usize < ni && self.work[t.b as usize] == k32 {
                    t.b = self.mark[t.b as usize];
                }
                if (m & lv::U_C) != 0 && (t.c & (VPARAM | VFLAG)) == 0 && t.c != VNONE && t.c as usize < ni && self.work[t.c as usize] == k32 {
                    t.c = self.mark[t.c as usize];
                }
                b.insts[i as usize] = t;
                if (m & lv::U_POOL) != 0 {
                    if (op_flags(t.op) & OF_CALL) != 0 {
                        for q in 0..t.aux as u32 {
                            let at = (t.c + q) as usize;
                            let v = b.pool[at];
                            if (v & (VPARAM | VFLAG)) == 0 && v != VNONE && v as usize < ni && self.work[v as usize] == k32 {
                                b.pool[at] = self.mark[v as usize];
                            }
                        }
                    } else {
                        for q in 0..t.b {
                            let at = (t.a + q) as usize;
                            let v = b.pool[at];
                            if (v & (VPARAM | VFLAG)) == 0 && v != VNONE && v as usize < ni && self.work[v as usize] == k32 {
                                b.pool[at] = self.mark[v as usize];
                            }
                        }
                    }
                }
            }
            let tm = term(b, k32);
            b.succ_edges(tm, &mut self.edges);
            for ei in 0..self.edges.len() {
                let ed = self.edges[ei];
                for q in 0..b.edge_nargs(ed) {
                    let at = (ed + 2 + q) as usize;
                    let v = b.pool[at];
                    if (v & (VPARAM | VFLAG)) == 0 && v != VNONE && v as usize < ni && self.work[v as usize] == k32 {
                        b.pool[at] = self.mark[v as usize];
                    }
                }
            }
        }
        for i in 0..ni {
            if self.sn[i] != 0 {
                self.repl[i] = DROPPED;
            }
        }
        self.rebuild(pk, b);
        return true;
    }

    pub(package) fn hoist_large_offsets(self: &mut Self, pk: &Package, b: &mut Body) bool {
        if b.naked || b.blocks.len() < 2 || !pk.postinc || self.known_acyclic() {
            return false;
        }
        self.tables(pk, b, K_NEST);
        if self.lbs.len() == 0 {
            return false;
        }
        let nb = b.blocks.len();
        let mut pre_of = Vector::<u32>::new();
        fill(&mut pre_of, nb, NONE);
        for h in 0..nb as u32 {
            if self.inner[h as usize] != h {
                continue;
            }
            let mut pre = NONE;
            for x in self.pred_at[h as usize]..self.pred_at[h as usize + 1] {
                let s = self.preds[x as usize];
                if !self.dominates(h, s) {
                    if pre == NONE {
                        pre = s;
                    } else {
                        pre = NONE;
                        break;
                    }
                }
            }
            if pre != NONE && self.dominates(pre, h) {
                let top = term(b, pre).op;
                if top == O_JMP || top == O_BR {
                    pre_of[h as usize] = pre;
                }
            }
        }
        let mut h_pre = Vector::<u32>::new();
        let mut h_base = Vector::<Value>::new();
        let mut h_anc = Vector::<i64>::new();
        let mut h_val = Vector::<Value>::new();
        let mut h_pa = Vector::<u32>::new();
        let mut h_nv = Vector::<Value>::new();
        let mut h_nptr = Vector::<Value>::new();
        let mut pre_cnt = Vector::<u32>::new();
        fill(&mut pre_cnt, nb, 0);
        let orig_ni = b.insts.len() as u32;
        let mut any = false;
        for k in 0..nb as u32 {
            if self.rpo[k as usize] == NONE || (b.blocks[k as usize].flags & BLOCK_RARE) != 0 {
                continue;
            }
            let lh0 = self.inner[k as usize];
            if lh0 == NONE {
                continue;
            }
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op != O_LOAD && t.op != O_STORE {
                    continue;
                }
                let mut off = (t.c as i32) as i64;
                let vty = if t.op == O_LOAD {
                    t.ty
                } else {
                    b.type_of(t.b)
                };
                let sz = type_bytes(vty, pk.ptr_bytes) as i64;
                if sz == 0 || sz > 16 || (sz & sz - 1) != 0 {
                    continue;
                }
                if off >= -256 && off <= 255 || off >= 0 && off % sz == 0 && off <= 4095 * sz {
                    continue;
                }
                let mut base = t.a;
                if base == VNONE || (base & VFLAG) != 0 {
                    continue;
                }
                let mut pa_idx = NONE;
                let mut pblk = NONE;
                let db0 = self.def_blk(base);
                if db0 == NONE {
                    continue;
                }
                let mut best_pre = NONE;
                let mut lh = lh0;
                for _ in 0..32 {
                    if lh == NONE || self.dominates(lh, db0) {
                        break;
                    }
                    let pr = pre_of[lh as usize];
                    if pr != NONE && self.dominates(db0, pr) {
                        best_pre = pr;
                    }
                    lh = self.lparent[lh as usize];
                }
                if best_pre == NONE && (base & VPARAM) == 0 && base < orig_ni {
                    let pa = b.insts[base as usize];
                    if pa.op == O_PTRADD && pa.b != VNONE && pa.a != VNONE && (pa.a & VFLAG) == 0 {
                        let db = self.def_blk(pa.a);
                        if db != NONE {
                            let mut lh2 = lh0;
                            for _ in 0..32 {
                                if lh2 == NONE || self.dominates(lh2, db) {
                                    break;
                                }
                                let pr = pre_of[lh2 as usize];
                                if pr != NONE && self.dominates(db, pr) && self.dominates(pr, db0) {
                                    best_pre = pr;
                                }
                                lh2 = self.lparent[lh2 as usize];
                            }
                            if best_pre != NONE {
                                pa_idx = base;
                                pblk = db0;
                                base = pa.a;
                                off += pa.c as i32;
                                if off >= -256 && off <= 255 || off >= 0 && off % sz == 0 && off <= 4095 * sz {
                                    continue;
                                }
                            }
                        }
                    }
                }
                if best_pre == NONE {
                    continue;
                }
                let mut found = NONE;
                let mut rem: i64 = 0;
                for q in 0..h_val.len() {
                    if h_pre[q] == best_pre && h_base[q] == base {
                        let d = off - h_anc[q];
                        if d >= -256 && d <= 255 || d >= 0 && d % sz == 0 && d <= 4095 * sz {
                            found = q as u32;
                            rem = d;
                            break;
                        }
                    }
                }
                let nv = if found != NONE {
                    h_val[found as usize]
                } else {
                    if pre_cnt[best_pre as usize] >= 8 {
                        continue;
                    }
                    // For indexed accesses, anchor at `off` (`rem == 0`) so the target can fold the
                    // `ptradd(nv, idx * scale)` into a single scaled-register load/store instruction,
                    // while nearby offsets (e.g. +8 for `ldp`) still share the same anchor.
                    let anc = if pa_idx != NONE || off % sz != 0 {
                        off
                    } else {
                        off & ~4095i64
                    };
                    if anc < i32::MIN as i64 || anc > i32::MAX as i64 {
                        continue;
                    }
                    rem = off - anc;
                    if !any {
                        self.fresh(b);
                        any = true;
                    }
                    let pbk = b.blocks[best_pre as usize];
                    let nv0 = self.placed(
                        b,
                        best_pre,
                        pbk.start + pbk.len - 1,
                        Inst { op: O_PTRADD, ty: T_PTR, aux: 0, a: base, b: VNONE, c: (anc as i32) as u32 },
                        false,
                    );
                    h_pre.push(best_pre);
                    h_base.push(base);
                    h_anc.push(anc);
                    h_val.push(nv0);
                    pre_cnt[best_pre as usize] += 1;
                    nv0
                };
                if pa_idx != NONE {
                    let mut nptr = VNONE;
                    for q in 0..h_nptr.len() {
                        if h_pa[q] == pa_idx && h_nv[q] == nv {
                            nptr = h_nptr[q];
                            break;
                        }
                    }
                    if nptr == VNONE {
                        let pa = b.insts[pa_idx as usize];
                        nptr = self.before(
                            b,
                            pblk,
                            pa_idx,
                            Inst { op: O_PTRADD, ty: T_PTR, aux: pa.aux & PTR_SCALE, a: nv, b: pa.b, c: 0 },
                        );
                        h_pa.push(pa_idx);
                        h_nv.push(nv);
                        h_nptr.push(nptr);
                    }
                    b.insts[i as usize].a = nptr;
                    b.insts[i as usize].c = (rem as i32) as u32;
                } else {
                    b.insts[i as usize].a = nv;
                    b.insts[i as usize].c = (rem as i32) as u32;
                }
            }
        }
        if !any {
            return false;
        }
        self.rebuild(pk, b);
        return true;
    }

    pub(package) fn fold_eq_edge_args(self: &mut Self, b: &mut Body) bool {
        if b.naked || b.blocks.len() < 2 || (self.kept & KB_INSTS) != 0 && (self.body_ops & (OF_BR | OF_ICMP)) != (OF_BR | OF_ICMP) {
            return false;
        }
        let mut changed = false;
        let mut args = Vector::<Value>::new();
        for k in 0..b.blocks.len() {
            let bk = b.blocks[k];
            if bk.len == 0 {
                continue;
            }
            let term_i = (bk.start + bk.len - 1) as usize;
            let t = b.insts[term_i];
            if t.op != O_BR || t.a == VNONE || (t.a & (VPARAM | VFLAG)) != 0 {
                continue;
            }
            let ct = b.insts[t.a as usize];
            if ct.op != O_ICMP || ct.aux != C_EQ && ct.aux != C_NE {
                continue;
            }
            let (x, kv) = if let Some(v) = int_bits(b, ct.b) {
                if int_bits(b, ct.a).is_some() {
                    continue;
                }
                (ct.a, v)
            } else if let Some(v) = int_bits(b, ct.a) {
                (ct.b, v)
            } else {
                continue;
            };
            if x == VNONE || (x & VFLAG) != 0 {
                continue;
            }
            let xty = b.type_of(x);
            let on_true = ct.aux == C_EQ;
            let eq_e = ast::pick(on_true, t.b, t.c);
            let na = b.edge_nargs(eq_e);
            let mut hit = false;
            for q in 0..na {
                let a = b.pool[(eq_e + 2 + q) as usize];
                if a != x && b.type_of(a) == xty && int_bits(b, a) == Some(kv) {
                    hit = true;
                    break;
                }
            }
            if !hit {
                continue;
            }
            args.truncate(0);
            for q in 0..na {
                let a = b.pool[(eq_e + 2 + q) as usize];
                if a != x && b.type_of(a) == xty && int_bits(b, a) == Some(kv) {
                    args.push(x);
                } else {
                    args.push(a);
                }
            }
            let ne = b.edge(b.edge_target(eq_e), &args);
            if on_true {
                b.insts.index_mut(term_i).b = ne;
            } else {
                b.insts.index_mut(term_i).c = ne;
            }
            changed = true;
        }
        return changed;
    }

    pub(package) fn split_or_br(self: &mut Self, pk: &Package, b: &mut Body) bool {
        if b.naked || b.blocks.len() < 3 || (self.kept & KB_INSTS) != 0 && (self.body_ops & (OF_BR | OF_OR)) != (OF_BR | OF_OR) {
            return false;
        }
        let nb0 = b.blocks.len();
        let mut has_cand = false;
        for k in 0..nb0 {
            let bk = b.blocks[k];
            if bk.len < 2 {
                continue;
            }
            let t = b.insts[(bk.start + bk.len - 1) as usize];
            if t.op != O_BR || t.a == VNONE || (t.a & (VPARAM | VFLAG)) != 0 {
                continue;
            }
            if b.insts[t.a as usize].op != O_OR {
                continue;
            }
            let tb = b.edge_target(t.b) as usize;
            if tb == k || tb >= nb0 || b.blocks[tb].param_len != 0 || b.blocks[tb].len != 1 {
                continue;
            }
            if b.insts[b.blocks[tb].start as usize].op == O_BR {
                has_cand = true;
                break;
            }
        }
        if !has_cand {
            return false;
        }
        self.tables(pk, b, K_MEM);
        let ni0 = b.insts.len();
        fill(&mut self.sn, ni0, 0);
        for k in 0..nb0 {
            if self.rpo[k] == NONE {
                continue;
            }
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                for u in self.ops_at[i as usize]..self.ops_at[i as usize + 1] {
                    let v = self.ops[u as usize];
                    if (v & (VPARAM | VFLAG)) == 0 && v != VNONE && v as usize < ni0 {
                        self.sn[v as usize] += 1;
                    }
                }
            }
        }
        let mut changed = false;
        let has_counts = b.counts.len() == nb0;
        let has_inl = b.inl.len() == ni0;
        for k in 0..nb0 {
            if self.rpo[k] == NONE {
                continue;
            }
            let bk = b.blocks[k];
            if bk.len < 2 {
                continue;
            }
            let term_i = bk.start + bk.len - 1;
            let t = b.insts[term_i as usize];
            if t.op != O_BR || t.a == VNONE || (t.a & (VPARAM | VFLAG)) != 0 {
                continue;
            }
            let or_v = t.a;
            if or_v as usize >= ni0 || self.blk_of[or_v as usize] != k as u32 || self.sn[or_v as usize] != 1 {
                continue;
            }
            let ot = b.insts[or_v as usize];
            if ot.op != O_OR {
                continue;
            }
            let c1 = ot.a;
            let c2 = ot.b;
            if c1 == VNONE || c2 == VNONE || c1 == c2 || (c1 & (VPARAM | VFLAG)) != 0 || (c2 & (VPARAM | VFLAG)) != 0 {
                continue;
            }
            if c1 as usize >= ni0 || c2 as usize >= ni0 || self.blk_of[c1 as usize] != k as u32 || self.blk_of[c2 as usize] != k as u32 {
                continue;
            }
            if b.insts[c1 as usize].op != O_ICMP || b.insts[c2 as usize].op != O_ICMP {
                continue;
            }
            let tb = b.edge_target(t.b) as usize;
            if tb == k || tb >= nb0 || b.blocks[tb].param_len != 0 || b.blocks[tb].len != 1 {
                continue;
            }
            let tt = b.insts[b.blocks[tb].start as usize];
            if tt.op != O_BR || tt.a != c1 && tt.a != c2 {
                continue;
            }
            let (first, second) = if tt.a == c1 {
                (c1, c2)
            } else {
                (c2, c1)
            };
            let chk_start = b.insts.len() as u32;
            let sec_v = if self.sn[second as usize] == 1 {
                let si = b.insts[second as usize];
                let sloc = b.locs[second as usize];
                b.insts[second as usize] = iconst(si.ty, 0);
                b.insts.push(si);
                b.locs.push(sloc);
                if has_inl {
                    let sinl = b.inl[second as usize];
                    b.inl.push(sinl);
                }
                chk_start
            } else {
                second
            };
            b.insts[or_v as usize] = iconst(ot.ty, 0);
            let tloc = b.locs[term_i as usize];
            b.insts.push(Inst { op: O_BR, ty: T_NONE, aux: t.aux, a: sec_v, b: tt.c, c: t.c });
            b.locs.push(tloc);
            if has_inl {
                let tinl = b.inl[term_i as usize];
                b.inl.push(tinl);
            }
            let chk_id = b.blocks.len() as u32;
            b.blocks.push(
                Block {
                    start: chk_start,
                    len: b.insts.len() as u32 - chk_start,
                    param_start: 0,
                    param_len: 0,
                    flags: bk.flags,
                },
            );
            if has_counts {
                let kc = b.counts[k];
                b.counts.push(kc);
            }
            let e_chk = b.edge(chk_id, []);
            b.insts[term_i as usize] = Inst { op: O_BR, ty: T_NONE, aux: t.aux, a: first, b: tt.b, c: e_chk };
            changed = true;
        }
        if changed {
            self.forget();
            self.block_map(b);
            self.tables(pk, b, K_CFG);
            self.fresh(b);
            self.rebuild(pk, b);
        }
        return changed;
    }

    pub(package) fn pointer_ivs(self: &mut Self, pk: &Package, b: &mut Body) bool {
        if self.known_acyclic() || (self.kept & KB_INSTS) != 0 && (self.body_ext & BX_IDX_PTRADD) == 0 {
            return false;
        }
        let mut indexed = false;
        for k in 0..b.blocks.len() {
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                indexed = indexed || t.op == O_PTRADD && t.b != VNONE && (t.b & VPARAM) != 0;
            }
        }
        if !indexed {
            return false;
        }
        self.tables(pk, b, K_NEST);
        if self.lbs.len() == 0 {
            return false;
        }
        if !lu::pointer_ivs(b, &self.inner, &self.lparent, &mut self.mark, &mut self.ll, &mut self.ll_cnt) {
            return false;
        }
        self.renumber(pk, b);
        return true;
    }

    pub(package) fn clone_checks(self: &mut Self, pk: &Package, b: &mut Body) bool {
        if b.naked || b.blocks.len() < CLONE_CHECKS || (self.kept & KB_INSTS) != 0 && (self.body_ops & OF_BR) == 0 {
            return false;
        }
        let mut checks: usize = 0;
        for k in 0..b.blocks.len() {
            if check_parts(b, term(b, k as u32)).0 != NONE {
                checks += 1;
            }
        }
        if checks < CLONE_CHECKS {
            return false;
        }
        self.tables(pk, b, K_GRAPH);
        let nb = b.blocks.len();
        let mut done = replace(&mut self.dedup.cc_done, Vector::<bool>::new());
        defer {
            self.dedup.cc_done = done;
        }
        fill(&mut done, nb, false);
        let mut any = false;
        for k0 in 0..nb as u32 {
            if done[k0 as usize] {
                continue;
            }
            let t = term(b, k0);
            let (f, on_true, code, l, r) = check_parts(b, t);
            if f == NONE {
                continue;
            }
            let (n, x, c0) = check_shape(b, pk.ptr_bytes, code, l, r, |v: Value| v);
            if n == VNONE || x == VNONE {
                continue;
            }
            let pr = param_range(b, n);
            let top = if pr.is_some() && !pr.unwrap().0 {
                pr.unwrap().2
            } else {
                umax_of(b, n, pk.ptr_bytes, UB_DEPTH)
            };
            if top > width_mask(b.type_of(n), pk.ptr_bytes) >> 1 {
                continue;
            }
            let mut chain = StaticVector::<u32, CLONE_CHECKS_MAX>::new();
            let mut cmax = c0;
            let mut ok = ast::pick(on_true, t.c, t.b);
            let mut size: u32 = 0;
            for _ in 0..CLONE_CHECKS_MAX {
                let s = b.edge_target(ok);
                if s == k0 || done[s as usize] || self.pred_at[s as usize + 1] - self.pred_at[s as usize] != 1 || b.edge_nargs(
                    ok,
                ) != 0 || b.blocks[s as usize].param_len != 0 {
                    break;
                }
                let u = term(b, s);
                let (g, gt, gcode, gl, gr) = check_parts(b, u);
                if g == NONE || g != f && !self.dead_twins(b, f, g) {
                    break;
                }
                let (gn, gx, gc) = check_shape(b, pk.ptr_bytes, gcode, gl, gr, |v: Value| v);
                let sb = b.blocks[s as usize];
                let mut plain = true;
                for j in sb.start..sb.start + sb.len - 1 {
                    let fm = op_form(b.insts[j as usize].op);
                    plain = plain && fm != F_CALL && fm != F_CALLIND && fm != F_VOP && fm != F_ASM;
                }
                if gn != n || gx != x || !plain || size + sb.len > CLONE_INSTS {
                    break;
                }
                size += sb.len;
                chain.push(s);
                cmax = cmax.max(gc);
                ok = ast::pick(gt, u.c, u.b);
            }
            let c = b.edge_target(ok);
            if chain.len() + 1 < CLONE_CHECKS || c == k0 || chain.contains(&c) || self.pred_at[c as usize + 1] - self.pred_at[c as usize] != 1 || b.edge_nargs(
                ok,
            ) != 0 || b.blocks[c as usize].param_len != 0 {
                continue;
            }
            self.clone_chain(b, k0, &chain, c, ok, n, x, cmax);
            done[k0 as usize] = true;
            done[c as usize] = true;
            for q in 0..chain.len() {
                done[chain[q] as usize] = true;
            }
            any = true;
        }
        if any {
            self.renumber(pk, b);
        }
        return any;
    }

    fn clone_chain(
        self: &mut Self,
        b: &mut Body,
        k0: u32,
        chain: &StaticVector<u32, CLONE_CHECKS_MAX>,
        c: u32,
        ok: u32,
        n: Value,
        x: Value,
        cmax: u64,
    ) {
        let ni = b.insts.len();
        let npar = b.params.len();
        let none: []u8 = [];
        let noargs: []Value = [];
        let m = chain.len();
        let kb = b.blocks[k0 as usize];
        let ti = kb.start + kb.len - 1;
        let t = b.insts[ti as usize];
        let mut inside = Vector::<bool>::new();
        inside.resize_default(ni);
        for q in 0..m {
            let sb = b.blocks[chain[q] as usize];
            for j in sb.start..sb.start + sb.len {
                inside[j as usize] = true;
            }
        }
        let mut outs = Vector::<Value>::new();
        for k in 0..b.blocks.len() {
            if chain.contains(&(k as u32)) {
                continue;
            }
            let bk = b.blocks[k];
            for j in bk.start..bk.start + bk.len {
                lv::uses_edges(b, b.insts[j as usize], &mut self.uses);
                for q in 0..self.uses.len() {
                    let v = self.uses[q];
                    if v != VNONE && (v & (VPARAM | VFLAG)) == 0 && v as usize < ni && inside[v as usize] && !outs.contains(
                        &v,
                    ) {
                        outs.push(v);
                    }
                }
            }
        }
        let have_counts = b.counts.len() == b.blocks.len();
        let g = b.add_block(none);
        let s0 = b.add_block(none);
        let p0 = b.blocks.len() as u32;
        for _ in 0..m {
            let _ = b.add_block(none);
        }
        if have_counts {
            b.counts.push(b.counts[k0 as usize]);
            b.counts.push(0);
            for q in 0..m {
                let cq = b.counts[chain[q] as usize];
                b.counts.push(cq);
            }
        }
        let cs = b.params.len() as u32;
        for q in 0..outs.len() {
            b.params.push(b.type_of(outs[q]));
        }
        b.blocks.index_mut(c as usize).param_start = cs;
        b.blocks.index_mut(c as usize).param_len = outs.len() as u16;
        let ty = b.type_of(n);
        b.begin(g);
        let kc = b.push_at(iconst(ty, cmax), ti);
        let top = b.push_at(Inst { op: O_ADD, ty: ty, aux: 0, a: x, b: kc, c: VNONE }, ti);
        let lo = b.push_at(Inst { op: O_ICMP, ty: T_I8, aux: C_ULT, a: x, b: n, c: VNONE }, ti);
        let hi = b.push_at(Inst { op: O_ICMP, ty: T_I8, aux: C_ULT, a: top, b: n, c: VNONE }, ti);
        let fast = b.push_at(Inst { op: O_AND, ty: T_I8, aux: 0, a: lo, b: hi, c: VNONE }, ti);
        let to_fast = b.edge(p0, noargs);
        let to_slow = b.edge(s0, noargs);
        let _ = b.push_at(Inst { op: O_BR, ty: T_NONE, aux: 0, a: fast, b: to_fast, c: to_slow }, ti);
        b.blocks.index_mut(g as usize).len = 6;
        b.begin(s0);
        let _ = b.push_at(t, ti);
        b.blocks.index_mut(s0 as usize).len = 1;
        let to_g = b.edge(g, noargs);
        b.insts[ti as usize] = Inst { op: O_JMP, ty: T_NONE, aux: 0, a: to_g, b: 0, c: 0 };
        let mut lmap = Vector::<Value>::new();
        fill(&mut lmap, ni, NONE);
        for q in 0..m {
            let sb = b.blocks[chain[q] as usize];
            b.begin(p0 + q as u32);
            for j in sb.start..sb.start + sb.len - 1 {
                let mut u = b.insts[j as usize];
                let fm = op_form(u.op);
                if lv::operand_a(fm) {
                    u.a = chain_val(&lmap, u.a);
                }
                if lv::operand_b(fm) {
                    u.b = chain_val(&lmap, u.b);
                }
                if lv::operand_c(fm) {
                    u.c = chain_val(&lmap, u.c);
                }
                lmap[j as usize] = b.push_at(u, j);
            }
            let tl = sb.start + sb.len - 1;
            let e = if q + 1 < m {
                b.edge(p0 + q as u32 + 1, noargs)
            } else {
                let mut args = Vector::<Value>::new();
                for o in 0..outs.len() {
                    args.push(chain_val(&lmap, outs[o]));
                }
                b.edge(c, &args)
            };
            let _ = b.push_at(Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e, b: 0, c: 0 }, tl);
            b.blocks.index_mut((p0 + q as u32) as usize).len = sb.len;
            b.blocks.index_mut(chain[q] as usize).flags |= BLOCK_UNLIKELY;
            if have_counts {
                b.counts[chain[q] as usize] = 0;
            }
        }
        b.blocks.index_mut(s0 as usize).flags |= BLOCK_UNLIKELY;
        let last = b.blocks[chain[m - 1] as usize];
        let li = last.start + last.len - 1;
        let tl = b.insts[li as usize];
        let slow = b.edge(c, &outs);
        if tl.b == ok {
            b.insts.index_mut(li as usize).b = slow;
        } else {
            b.insts.index_mut(li as usize).c = slow;
        }
        if outs.len() == 0 {
            return;
        }
        fill(&mut self.mark, ni + npar, NONE);
        for o in 0..outs.len() {
            self.mark[outs[o] as usize] = VPARAM | cs + o as u32;
        }
        for k in 0..b.blocks.len() {
            if chain.contains(&(k as u32)) || k as u32 >= p0 {
                continue;
            }
            let bk = b.blocks[k];
            for j in bk.start..bk.start + bk.len {
                let u = lu::piv_mapped(b, b.insts[j as usize], &self.mark, ni, npar, &mut self.edges);
                b.insts[j as usize] = u;
            }
        }
    }

    pub(package) fn wide_ivs(self: &mut Self, pk: &Package, b: &mut Body) bool {
        if b.naked || !pk.wide_ivs || self.known_acyclic() {
            return false;
        }
        self.tables(pk, b, K_NEST);
        if self.lbs.len() == 0 {
            return false;
        }
        if !lu::wide_ivs(b, &self.inner, &self.lparent, &mut self.mark, &mut self.ll) {
            return false;
        }
        self.renumber(pk, b);
        return true;
    }

    pub(package) fn down_counts(self: &mut Self, pk: &Package, b: &mut Body) bool {
        if b.naked || self.known_acyclic() {
            return false;
        }
        self.tables(pk, b, K_NEST);
        if self.lbs.len() == 0 {
            return false;
        }
        if !lu::down_counts(b, &self.inner, &self.lparent, &mut self.ll, &mut self.ll_cnt) && !lu::bump_loop_ptrs(
            b,
            pk.ptr_bytes,
            &self.dpre,
            &self.dpost,
            &self.blk_of,
            &self.ops_at,
            &self.ops,
            &self.ll,
        ) {
            return false;
        }
        self.renumber(pk, b);
        return true;
    }

    pub(package) fn pointer_counts(self: &mut Self, pk: &Package, b: &mut Body) bool {
        if b.naked || self.known_acyclic() {
            return false;
        }
        self.tables(pk, b, K_GRAPH);
        if !lu::pointer_counts(b, pk.ptr_bytes, &self.pred_at, &self.preds, &mut self.mark) {
            return false;
        }
        self.renumber(pk, b);
        return true;
    }

    pub(package) fn renumber(self: &mut Self, pk: &Package, b: &mut Body) {
        self.forget();
        self.tables(pk, b, K_GRAPH);
        self.fresh(b);
        self.rebuild(pk, b);
        self.forget();
    }

    /// Renumber and compact `b` after an instruction-only pass, keeping CFG/dom/nest live if `rebuild` preserves CFG.
    pub(module) fn renumber_insts(self: &mut Self, pk: &Package, b: &mut Body) {
        self.forget_insts();
        self.tables(pk, b, K_GRAPH);
        self.fresh(b);
        self.rebuild(pk, b);
    }

    pub(module) fn tables(self: &mut Self, pk: &Package, b: &Body, want: u8) {
        let have = self.kept;
        if (have & want) == want {
            return;
        }
        let miss = want & ~have;
        if (miss & KB_CFG) != 0 {
            self.cfg(b);
        }
        if (miss & KB_PREDS) != 0 {
            self.pred_lists(b.blocks.len());
        }
        if (miss & KB_INSTS) != 0 {
            self.block_map(b);
            self.operands(b);
        }
        if (miss & KB_DOM) != 0 {
            self.dominators(b);
        }
        if (miss & KB_NEST) != 0 {
            self.nest(b);
        }
        if (miss & KB_MEM) != 0 {
            self.memory(pk, b);
        }
        if (miss & KB_SLOTS) != 0 {
            self.slot_writes(pk, b);
        }
        self.kept = have | want;
    }

    /// Optimize `b` in place; when `force` is true, rebuild even if no rewrite fired (required after inlining).
    pub(package) fn run(self: &mut Self, pk: &Package, b: &mut Body, force: bool) bool {
        return self.run_dirty(pk, b, force, DIRTY_ALL);
    }

    /// Lightweight value/scalar cleanup (`walk` + `rebuild` + `param_slots` + `rewalk` + `settle`),
    /// skipping threading, SROA, DSE, switch-chain folding, tail dedup, and cold-return merging.
    pub(package) fn run_light(self: &mut Self, pk: &Package, b: &mut Body, force: bool) bool {
        return self.run_dirty(pk, b, force, DIRTY_VAL);
    }

    fn run_as(self: &mut Self, pk: &Package, b: &mut Body, force: bool, light: bool) bool {
        return self.run_dirty(pk, b, force, ast::pick(light, DIRTY_VAL, DIRTY_ALL));
    }

    /// Dirty-kind-gated optimizer pass: runs only the post-walk phases unlocked by `dirty`.
    pub(package) fn run_dirty(self: &mut Self, pk: &Package, b: &mut Body, force: bool, dirty: u8) bool {
        self.last_post_changed = false;
        if b.naked {
            return false;
        }
        let run_cfg = (dirty & DIRTY_CFG) != 0;
        let run_slot = (dirty & DIRTY_SLOT) != 0;
        let run_mem = (dirty & (DIRTY_MEM | DIRTY_SLOT)) != 0;
        let light = !run_cfg && !run_mem && !run_slot;
        self.merged = false;
        self.rethru = false;
        if self.ptr_params(pk, b) {
            self.forget_insts();
        }
        let threaded = run_cfg && self.thread(pk, b);
        self.tables(pk, b, K_NEST);
        let entered = self.preheaders(b, false);
        self.tables(pk, b, K_SLOTS);
        self.wait_copies = run_slot && self.promote && b.slots.len() != 0;
        self.waited = false;
        let ni = b.insts.len();
        let mut changed = self.walk(pk, b) || force || threaded || entered || self.unused_call(b);
        let mut have_edges = false;
        if !changed && self.dead_writes(pk, b) {
            changed = true;
            have_edges = true;
        }
        if entered {
            self.unenter(b);
            have_edges = false;
        }
        if changed {
            self.rebuild_with(pk, b, have_edges);
        } else {
            self.revert_walk(b, ni);
        }
        if self.param_slots(pk, b) {
            self.tables(pk, b, K_SLOTS);
            self.wait_copies = run_slot && self.promote;
            let _ = self.walk(pk, b);
            self.rebuild(pk, b);
            changed = true;
        }
        self.wait_copies = false;
        self.refold = self.refold || self.waited;
        if light {
            let w = self.rewalk(pk, b);
            return self.settle(pk, b) || w || changed;
        }
        let has_slots = b.slots.len() != 0 && self.promote;
        if !run_slot || !has_slots || self.cl_prom == self.ep {
            return self.post_walk_tail_dirty(pk, b, changed, run_mem && has_slots, run_cfg);
        }
        if self.run_promote_step(pk, b, &mut changed, run_cfg) {
            self.last_post_changed = true;
            return true;
        }
        return self.post_walk_tail_dirty(pk, b, changed, run_mem, run_cfg);
    }

    fn revert_walk(self: &mut Self, b: &mut Body, ni: usize) {
        if b.insts.len() != ni {
            b.insts.truncate(ni);
            b.locs.truncate(ni);
            if b.inl.len() != 0 {
                b.inl.truncate(ni);
            }
            if self.blk_of.len() > ni {
                self.blk_of.truncate(ni);
            }
        }
        self.kept = K_SLOTS;
    }

    fn post_walk_tail_dirty(self: &mut Self, pk: &Package, b: &mut Body, changed: bool, run_dse: bool, run_cfg: bool) bool {
        let th = (run_cfg || self.merged) && changed && self.thread_rounds(pk, b);
        let r = th || changed;
        let w = self.rewalk(pk, b);
        let s = self.settle(pk, b);
        let d = if run_dse {
            self.dse_slots(pk, b)
        } else {
            false
        };
        let ns = if self.narrow_trunc_shifts(pk, b) {
            self.forget_insts();
            let _ = self.rewalk(pk, b);
            let _ = self.settle(pk, b);
            true
        } else {
            false
        };
        let cs = if run_dse && self.cse_det_sys(pk, b) {
            self.forget_insts();
            let _ = self.rewalk(pk, b);
            let _ = self.settle(pk, b);
            true
        } else {
            false
        };
        let mb = if run_cfg {
            self.fold_mask_bitscans(pk, b)
        } else {
            false
        };
        let fc = if run_cfg {
            self.fold_switch_chains(pk, b)
        } else {
            false
        };
        let dt = if run_cfg {
            self.dedup_tails(pk, b)
        } else {
            false
        };
        let mr = if run_cfg && self.merge_cold_rets(pk, b) {
            let _ = self.thread_rounds(pk, b);
            true
        } else {
            false
        };
        self.last_post_changed = mr || dt || fc || mb || cs || ns || d || s || w || th;
        return self.last_post_changed || r;
    }

    /// Run CFG-level tail cleanup once at a phase boundary after batched CFG-mutating passes.
    pub(package) fn post_cfg_tail(self: &mut Self, pk: &Package, b: &mut Body) bool {
        if b.naked {
            return false;
        }
        let th = self.thread_rounds(pk, b);
        let w = self.rewalk(pk, b);
        let s = self.settle(pk, b);
        let ns = if self.narrow_trunc_shifts(pk, b) {
            self.forget_insts();
            let _ = self.rewalk(pk, b);
            let _ = self.settle(pk, b);
            true
        } else {
            false
        };
        let mb = self.fold_mask_bitscans(pk, b);
        let fc = self.fold_switch_chains(pk, b);
        let dt = self.dedup_tails(pk, b);
        let mr = if self.merge_cold_rets(pk, b) {
            let _ = self.thread_rounds(pk, b);
            true
        } else {
            false
        };
        return mr || dt || fc || mb || ns || s || w || th;
    }

    fn run_promote_step(self: &mut Self, pk: &Package, b: &mut Body, changed: &mut bool, run_fold: bool) bool {
        self.tables(pk, b, K_DOM);
        let own = if self.shares(b) {
            Some(replace(&mut self.prom, self.shared_ref().proms.take().unwrap_or(pr::Promoter::new())))
        } else {
            Option::<pr::Promoter>::None
        };
        let mut split = false;
        if self.prom.split_select_slots(
            b,
            &self.idom,
            &self.order,
            &self.ops_at,
            &self.ops_arg,
            &self.ops,
            pk.ptr_bytes,
            &mut self.pbody,
        ) {
            let nb = replace(&mut self.pbody, Body::empty());
            self.pbody = replace(b, nb);
            self.block_map(b);
            self.operands(b);
            self.kept = self.kept & (KB_CFG | KB_PREDS | KB_DOM | KB_NEST) | KB_INSTS;
            self.bump_ep();
            *changed = true;
            split = true;
        }
        let promoted = self.prom.run(
            b,
            &self.succ_at,
            &self.succs,
            &self.pred_at,
            &self.preds,
            &self.idom,
            &self.order,
            &self.kid_at,
            &self.kids,
            &self.blk_of,
            &self.ops_at,
            &self.ops_arg,
            &self.ops,
            pk.ptr_bytes,
            if pk.arg_copy >= 16 {
                32
            } else {
                pk.arg_copy
            },
            pk.hfa_regs,
            &mut self.pbody,
        );
        if let Some(x) = own {
            let mut prev = replace(&mut self.prom, x);
            if prev.is_large() {
                prev = pr::Promoter::new();
            }
            self.shared_ref().proms.give(prev);
        }
        if !promoted && !split {
            self.cl_prom = self.ep;
            return false;
        }
        if promoted {
            let nb = replace(&mut self.pbody, Body::empty());
            self.pbody = replace(b, nb);
            self.block_map(b);
            self.operands(b);
            self.kept = self.kept & (KB_CFG | KB_PREDS | KB_DOM | KB_NEST) | KB_INSTS;
            self.bump_ep();
        } else {
            self.cl_prom = self.ep;
        }
        let _ = self.thread(pk, b);
        self.tables(pk, b, K_SLOTS);
        let _ = self.walk(pk, b);
        self.rebuild(pk, b);
        let _ = self.thread_rounds(pk, b);
        let _ = self.rewalk(pk, b);
        let _ = self.settle(pk, b);
        let _ = self.dse_slots(pk, b);
        if self.narrow_trunc_shifts(pk, b) {
            self.forget_insts();
            let _ = self.rewalk(pk, b);
            let _ = self.settle(pk, b);
        }
        if run_fold {
            let _ = self.fold_mask_bitscans(pk, b);
            let _ = self.fold_switch_chains(pk, b);
            let _ = self.dedup_tails(pk, b);
        }
        return true;
    }

    /// Run post-loop-unroll threading and slot promotion reusing cached `K_DOM`/`K_SLOTS`, running full `run` only if changed.
    pub(package) fn post_loop_cleanup(self: &mut Self, pk: &Package, b: &mut Body) bool {
        if b.naked {
            return false;
        }
        if self.thread(pk, b) {
            return self.run_as(pk, b, true, false);
        }
        if b.slots.len() != 0 && self.promote && self.cl_prom != self.ep {
            let mut unused = false;
            return self.run_promote_step(pk, b, &mut unused, false);
        }
        return false;
    }

    pub(module) fn settle(self: &mut Self, pk: &Package, b: &mut Body) bool {
        if !self.ptr_params(pk, b) {
            return false;
        }
        self.forget_insts();
        self.tables(pk, b, K_SLOTS);
        let w0 = self.walk(pk, b);
        self.rebuild(pk, b);
        if !w0 {
            return true;
        }
        self.tables(pk, b, K_SLOTS);
        let ni1 = b.insts.len();
        if self.walk(pk, b) {
            self.rebuild(pk, b);
        } else {
            self.revert_walk(b, ni1);
        }
        return true;
    }

    fn rewalk(self: &mut Self, pk: &Package, b: &mut Body) bool {
        if !self.merged && self.hoisted.len() == 0 && !self.selected && !self.unstored && !self.refold && !self.rethru {
            return false;
        }
        self.rethru = false;
        self.tables(pk, b, K_SLOTS);
        let ni0 = b.insts.len();
        if self.walk(pk, b) || self.merged {
            self.rebuild(pk, b);
        } else {
            self.revert_walk(b, ni0);
            self.merged = false;
        }
        if self.exits {
            self.tables(pk, b, K_NEST);
            let entered = self.preheaders(b, false);
            self.tables(pk, b, K_SLOTS);
            let ni1 = b.insts.len();
            let w1 = self.walk(pk, b);
            if entered {
                self.unenter(b);
            }
            if w1 || entered || self.merged {
                self.rebuild(pk, b);
            } else {
                self.revert_walk(b, ni1);
            }
        }
        if self.merged || self.refold {
            self.tables(pk, b, K_SLOTS);
            let _ = self.walk(pk, b);
            self.rebuild(pk, b);
        }
        return true;
    }

    fn thread_rounds(self: &mut Self, pk: &Package, b: &mut Body) bool {
        let mut round: u32 = 0;
        while round < THREAD_ROUNDS && self.thread(pk, b) {
            self.tables(pk, b, K_SLOTS);
            let _ = self.walk(pk, b);
            self.rebuild(pk, b);
            round += 1;
        }
        return round != 0;
    }

    /// Return whether `b` has no loops, deferred loop quotients, 128-bit values, or vectorized `memcmp` sites (allowing loop passes to be skipped).
    pub(package) fn straight(self: &mut Self, pk: &Package, b: &Body) bool {
        if self.deferred || pk.pairs && self.has_i128(b) {
            return false;
        }
        if !self.known_acyclic() {
            self.tables(pk, b, K_NEST);
            if self.lbs.len() != 0 {
                return false;
            }
        }
        if pk.cpu_of(b).vector < 16 || (self.kept & KB_INSTS) != 0 && (self.body_ext & BX_DCALL) == 0 {
            return true;
        }
        for i in 0..b.insts.len() {
            let t = b.insts[i];
            if t.op == O_CALL && named_alloc(pk, b, t) == ALLOC_MEMCMP && (!pk.ccmp || ro_operand(
                pk,
                b,
                b.pool[t.c as usize],
                b.pool[t.c as usize + 1],
                0,
            )) {
                return false;
            }
        }
        return true;
    }

    /// Pack isomorphic scalar trees in `b` into vectors via `lir::slp`; returns the pre-packing `Body` if kept, else `None`.
    pub(package) fn slp(self: &mut Self, pk: &Package, b: &mut Body) Option<Body> {
        self.slp_cand = false;
        let vb = pk.cpu_of(b).vector.min(64);
        if b.naked || vb < 16 {
            return None;
        }
        if (self.kept & KB_INSTS) != 0 && (self.body_ops & (OF_STORE | OF_FDIV_SQRT)) == 0 && (self.body_ext & (BX_VINSERT | BX_SLP_RED)) == 0 && b.blocks.len() != 0 && b.params.len() == b.blocks[0].param_len as usize {
            return None;
        }
        if !sl::has_any_seed(b, pk.ptr_bytes, vb) {
            return None;
        }
        let before = self.weigh(pk, b);
        let own = if self.shares(b) {
            Some(replace(&mut self.slp, self.shared_ref().slps.take().unwrap_or(sl::Slp::new())))
        } else {
            Option::<sl::Slp>::None
        };
        self.slp.late_terms = !pk.apairs;
        self.slp.pairs = pk.apairs;
        self.slp.red_step = pk.vec_reduce;
        let none_u8: []u8 = [];
        let none_u32: []u32 = [];
        let mut ok = self.slp.plan(
            b,
            pk.ptr_bytes,
            pk.cpu_of(b).vector.min(64),
            ((pk.fmath | b.fmath) & FM_ASSOC) != 0,
            pk.hfa_regs,
            &self.wgt,
            &self.blk_of,
            &self.pblock,
            &self.ops_at,
            &self.ops,
            none_u8,
            none_u32,
            0,
        );
        if self.slp.wants {
            self.tables(pk, b, K_MEM);
            ok = self.slp.plan(
                b,
                pk.ptr_bytes,
                pk.cpu_of(b).vector.min(64),
                ((pk.fmath | b.fmath) & FM_ASSOC) != 0,
                pk.hfa_regs,
                &self.wgt,
                &self.blk_of,
                &self.pblock,
                &self.ops_at,
                &self.ops,
                &self.acls,
                &self.aobj,
                self.sbits,
            );
        }
        self.slp_cand = self.slp.cand;
        if !ok || self.slp.paid < 2 {
            self.slp_done(own);
            return None;
        }
        let mut saved = replace(&mut self.snap, Body::empty());
        b.copy_into(&mut saved);
        let ni = b.insts.len();
        self.forget_insts();
        self.fresh(b);
        self.slp.emit(b);
        for x in 0..b.insts.len() - ni {
            self.repl.push(VNONE);
            self.frepl.push(VNONE);
            self.moved.push(true);
            self.blk_of.push(self.slp.blk[x]);
        }
        self.pre.extend_copy(&self.slp.pre);
        self.hoisted.extend_copy(&self.slp.tail);
        self.slp_done(own);
        self.rebuild(pk, b);
        let _ = self.run(pk, b, true);
        if self.weigh(pk, b) >= before {
            self.snap = replace(b, saved);
            self.forget();
            return None;
        }
        return Some(saved);
    }

    const fn shared_ref(self: &Self) &Pools {
        // Safety: `self.shared` is non-null when `shares(b)` holds and points to `Pools` outliving the worker run.
        return unsafe &*self.shared;
    }

    fn slp_done(self: &mut Self, own: Option<sl::Slp>) {
        if let Some(x) = own {
            let mut prev = replace(&mut self.slp, x);
            if prev.is_large() {
                prev = sl::Slp::new();
            }
            self.shared_ref().slps.give(prev);
        }
    }

    pub(package) fn swap_loops(self: &mut Self, x: LoopParts) LoopParts {
        let mut y = x;
        let u = replace(&mut y.unr, lu::LoopOpt::new());
        y.unr = replace(&mut self.unr, u);
        let sv = replace(&mut y.saved, Vector::<Vector<u32>>::new());
        y.saved = replace(&mut self.saved, sv);
        let sl = replace(&mut y.saved_lb, Vector::<u64>::new());
        y.saved_lb = replace(&mut self.saved_lb, sl);
        if y.unr.is_large() || y.saved.capacity() > 1024 {
            y = LoopParts {
                unr: lu::LoopOpt::new(),
                saved: Vector::<Vector<u32>>::new(),
                saved_lb: Vector::<u64>::new(),
            };
        }
        return y;
    }

    pub(package) const fn shares(self: &Self, b: &Body) bool {
        return self.shared != null && b.insts.len() > SHARE_MIN;
    }

    /// Propagate `BLOCK_COLD` and `BLOCK_UNLIKELY` marks across panic, `@cold`, abort, and slow-path rejoin regions.
    pub(package) fn estimate(self: &mut Self, pk: &Package, b: &mut Body) {
        if b.naked {
            return;
        }
        if (self.kept & KB_CFG) == 0 {
            self.cfg(b);
            self.kept |= KB_CFG;
        }
        let nb = b.blocks.len();
        let mut any_slow = false;
        for k in 0..nb {
            let bk = b.blocks[k];
            let mut f = bk.flags;
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op == O_PANIC {
                    f |= BLOCK_COLD;
                } else if t.op == O_UNREACHABLE {
                    f |= BLOCK_UNLIKELY;
                } else if t.op == O_CALL {
                    let sy = pk.syms[b.syms[t.a as usize] as usize];
                    let nm = pk.spell(sy.name);
                    if sy.cold || le::is_trap(nm) || nm == "_exit" || nm == "__assert_fail" || nm.ends_with(
                        "__cancel_ladder_begin",
                    ) {
                        f |= BLOCK_UNLIKELY;
                    }
                    if is_alloc_or_cold_sym(pk, sy) || (self.call_fx(pk, b, t) & FX_SLOW) != 0 || le::is_preempt(nm) {
                        any_slow = true;
                    }
                }
            }
            b.blocks.index_mut(k).flags = f;
        }
        let mut seen = replace(&mut self.seen, Vector::<bool>::new());
        self.settle_rare(b, &mut seen);
        if any_slow && self.infer_cold_branches(pk, b) {
            self.settle_rare(b, &mut seen);
        }
        self.seen = seen;
    }

    fn settle_rare(self: &mut Self, b: &mut Body, seen: &mut Vector<bool>) {
        let n = self.order.len();
        for _ in 0..2 * n + 1 {
            let mut changed = false;
            for i in 0..n {
                let k = self.order[n - 1 - i] as usize;
                if self.succ_at[k] == self.succ_at[k + 1] {
                    continue;
                }
                let mut all_cold = true;
                for e in self.succ_at[k]..self.succ_at[k + 1] {
                    if (b.blocks[self.succs[e as usize] as usize].flags & BLOCK_COLD) == 0 {
                        all_cold = false;
                        break;
                    }
                }
                if all_cold && (b.blocks[k].flags & BLOCK_COLD) == 0 {
                    b.blocks.index_mut(k).flags |= BLOCK_COLD;
                    changed = true;
                }
            }
            changed = self.unreached(b, BLOCK_COLD, BLOCK_COLD, seen) || changed;
            changed = self.unreached(b, BLOCK_RARE, BLOCK_UNLIKELY, seen) || changed;
            if !changed {
                return;
            }
        }
        assert(false, "opt: the rare blocks do not settle");
    }

    fn infer_cold_branches(self: &mut Self, pk: &Package, b: &mut Body) bool {
        let nb = b.blocks.len();
        fill(&mut self.work, nb, 0);
        fill(&mut self.mark, nb, 0);
        for oi in 0..self.order.len() {
            let k = self.order[oi] as usize;
            for e in self.succ_at[k]..self.succ_at[k + 1] {
                let s = self.succs[e as usize] as usize;
                self.work[s] += 1;
            }
            let bk = b.blocks[k];
            let mut m: u32 = 0;
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op != O_CALL {
                    continue;
                }
                let sy = pk.syms[b.syms[t.a as usize] as usize];
                if le::is_preempt(pk.spell(sy.name)) {
                    m |= 3;
                } else if is_alloc_or_cold_sym(pk, sy) || (self.call_fx(pk, b, t) & FX_SLOW) != 0 {
                    m |= 1;
                }
            }
            self.mark[k] = m;
        }
        let mut any = false;
        for oi in 0..self.order.len() {
            let k = self.order[oi] as usize;
            if (b.blocks[k].flags & BLOCK_RARE) != 0 {
                continue;
            }
            let kt = term(b, k as u32);
            if kt.op != O_BR {
                continue;
            }
            let t0 = b.edge_target(kt.b);
            let t1 = b.edge_target(kt.c);
            if t0 == t1 {
                continue;
            }
            let pairs: [(u32, u32); 2] = [(t0, t1), (t1, t0)];
            for pi in 0..2 {
                let cold_t = pairs[pi].0;
                let warm_t = pairs[pi].1;
                if cold_t == 0 || cold_t == k as u32 || (b.blocks[cold_t as usize].flags & BLOCK_RARE) != 0 || (b.blocks[warm_t as usize].flags & BLOCK_RARE) != 0 {
                    continue;
                }
                if self.work[cold_t as usize] != 1 || self.rpo[k] >= self.rpo[cold_t as usize] {
                    continue;
                }
                if (self.mark[cold_t as usize] & 2) != 0 {
                    b.blocks.index_mut(cold_t as usize).flags |= BLOCK_UNLIKELY;
                    any = true;
                    break;
                }
                if self.mark[warm_t as usize] != 0 {
                    continue;
                }
                if b.insts.len() > 120 {
                    continue;
                }
                let mut cur = cold_t;
                let mut saw_slow = false;
                let mut rejoined = false;
                for _step in 0..4 {
                    if (self.mark[cur as usize] & 1) != 0 {
                        saw_slow = true;
                    }
                    let mut next = NONE;
                    let mut multi = false;
                    for e in self.succ_at[cur as usize]..self.succ_at[cur as usize + 1] {
                        let s = self.succs[e as usize];
                        if (b.blocks[s as usize].flags & BLOCK_RARE) != 0 {
                            continue;
                        }
                        if next == NONE {
                            next = s;
                        } else if next != s {
                            multi = true;
                            break;
                        }
                    }
                    if multi || next == NONE {
                        break;
                    }
                    if next == warm_t {
                        rejoined = true;
                        break;
                    }
                    if self.work[next as usize] != 1 || self.rpo[next as usize] == NONE || self.rpo[next as usize] <= self.rpo[cur as usize] {
                        break;
                    }
                    cur = next;
                }
                if saw_slow && rejoined {
                    b.blocks.index_mut(cold_t as usize).flags |= BLOCK_UNLIKELY;
                    any = true;
                    break;
                }
            }
        }
        return any;
    }

    fn unreached(self: &mut Self, b: &mut Body, mask: u16, add: u16, seen: &mut Vector<bool>) bool {
        if (b.blocks[0].flags & mask) != 0 {
            return false;
        }
        let nb = b.blocks.len();
        fill(seen, nb, false);
        seen[0] = true;
        self.stack.truncate(0);
        self.stack.push(0);
        while self.stack.len() != 0 {
            let k = self.stack.pop().unwrap() as usize;
            for e in self.succ_at[k]..self.succ_at[k + 1] {
                let s = self.succs[e as usize] as usize;
                if !seen[s] && (b.blocks[s].flags & mask) == 0 {
                    seen[s] = true;
                    self.stack.push(s as u64);
                }
            }
        }
        let mut changed = false;
        for k in 0..nb {
            if self.rpo[k] != NONE && !seen[k] && (b.blocks[k].flags & mask) == 0 {
                b.blocks.index_mut(k).flags |= add;
                changed = true;
            }
        }
        return changed;
    }

    fn weigh(self: &mut Self, pk: &Package, b: &Body) u64 {
        self.tables(pk, b, K_NEST);
        let nb = b.blocks.len();
        self.wgt.truncate(0);
        let mut sum: u64 = 0;
        for k in 0..nb {
            let mut depth: u32 = 0;
            let mut h = self.inner[k];
            while h != NONE && depth < nb as u32 {
                depth += 1;
                h = self.lparent[h as usize];
            }
            let w = 1u64 << (4 * depth.min(3)) as u64;
            self.wgt.push(w);
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                let gather = t.op == O_LOAD && is_vec(t.ty) && (t.a & (VPARAM | VFLAG)) == 0 && b.insts[t.a as usize].op == O_SLOTADDR;
                sum += w * if gather {
                    1 + GATHER_COST
                } else if t.op == O_FDIV || t.op == O_FSQRT {
                    6u64
                } else {
                    1u64
                };
            }
        }
        return sum;
    }

    pub(package) fn rotate(self: &mut Self, pk: &Package, b: &mut Body, max: u32) bool {
        if b.naked || self.known_acyclic() {
            return false;
        }
        self.tables(pk, b, K_NEST);
        if self.lbs.len() == 0 {
            return false;
        }
        let any = self.unr.rotate(
            b,
            max,
            &self.inner,
            &self.lparent,
            &self.preh,
            &self.lb_at,
            &self.lbs,
            &self.blk_of,
            &self.pblock,
            &self.dpre,
            &self.dpost,
        );
        if !any {
            return false;
        }
        self.forget();
        let _ = self.run_as(pk, b, true, true);
        return true;
    }

    pub(package) fn loop_opts(self: &mut Self, pk: &Package, b: &mut Body, bu: lu::Budgets) bool {
        if b.naked || self.known_acyclic() {
            return false;
        }
        self.tables(pk, b, K_NEST);
        if self.lbs.len() == 0 {
            return false;
        }
        let pre = self.preheaders(b, true);
        let fin_only = bu.peel == 0 && bu.partial == 0 && bu.version == 0 && bu.unswitch == 0 && bu.vector == 0;
        let classes = (!fin_only || self.run_loops(b)) && self.loop_stores(b);
        if classes {
            self.tables(pk, b, K_MEM);
        }
        self.unr.vops = pk.vops;
        self.unr.apairs = pk.apairs;
        self.unr.sw_prefetch = pk.sw_prefetch;
        self.unr.vmulh = pk.vec_mulh;
        self.unr.vaccs = pk.vec_accs;
        self.unr.vhomes = ast::pick(
            pk.vec_homes_call != pk.vec_homes && bu.partial != 0 && writes_homes(pk, b),
            pk.vec_homes_call,
            pk.vec_homes,
        );
        self.unr.vtemps = pk.vec_temps;
        self.unr.vminnum = pk.vminnum;
        self.unr.vsat = pk.vec_sat;
        self.unr.vabsd = pk.vec_absd;
        let cpu = pk.cpu_of(b);
        self.unr.vbits = cpu.vec_bits;
        let mut copy_pop = false;
        for k in 0..pk.copy_flags.len() {
            copy_pop = copy_pop || (pk.copy_flags[k] & CPU_POPCNT) != 0;
        }
        self.unr.vpopcnt = cpu.popcnt || copy_pop;
        self.unr.vtbl = cpu.vtbl;
        self.unr.vpred = cpu.vpred;
        self.unr.vsve = pk.sve_byte && !cpu.vpred;
        self.unr.vmsk = pk.mask_bits;
        self.unr.vperm3 = cpu.vec_perm3;
        self.unr.vld3 = pk.vec_ld3;
        self.unr.vsumw = pk.vec_sumw;
        self.unr.vmulw = cpu.vec_mulw;
        self.unr.vdot = cpu.vec_dot;
        self.unr.vdot_sum = cpu.dot_sum;
        self.unr.vfma = pk.vfloat && cpu.fma;
        self.unr.vfloat = pk.vfloat;
        self.unr.vrnda = pk.vround_away;
        self.unr.vfn.truncate(0);
        self.unr.vec_sym.truncate(0);
        self.unr.has_grow_sym = false;
        self.unr.preempt_sym = NONE;
        self.unr.cancel_sym = NONE;
        self.unr.alloc_fresh_mask = 0;
        self.unr.alloc_free_mask = 0;
        for s in 0..b.syms.len() {
            let ps = b.syms[s];
            let sy = pk.syms[ps as usize];
            if sy.alloc == ALLOC_FRESH && s < 64 {
                self.unr.alloc_fresh_mask |= 1u64 << s as u64;
            } else if sy.alloc == ALLOC_FREE && s < 64 {
                self.unr.alloc_free_mask |= 1u64 << s as u64;
            }
            if ps as usize < self.pkg_sym_n {
                let vs = unsafe *(self.pkg_sym_vec + ps as usize);
                if vs == lu::VSYM_GROW_FOR {
                    self.unr.has_grow_sym = true;
                }
                if ps == self.pkg_preempt_sym {
                    self.unr.preempt_sym = s as u32;
                } else if ps == self.pkg_cancel_sym {
                    self.unr.cancel_sym = s as u32;
                }
                self.unr.vec_sym.push(vs);
                let f = unsafe *(self.pkg_sym_vfn + ps as usize);
                let round = f == core::SIMD_FLOOR || f == core::SIMD_CEIL || f == core::SIMD_TRUNC || f == lu::ROUND_AWAY;
                self.unr.vfn.push(ast::pick(round && !cpu.vround || f == core::SIMD_FMA && !cpu.fma, 0u8, f));
            } else {
                let mut vs: u8 = lu::VSYM_NONE;
                if sy.kind == SK_FUNC {
                    let nm = pk.spell(sy.name);
                    if nm == "__sc_preempt_check" {
                        self.unr.preempt_sym = s as u32;
                    } else if nm == "__sc_cancel_tick" {
                        self.unr.cancel_sym = s as u32;
                    } else if nm.len() >= 15 && nm.contains("Vector__") {
                        if nm.ends_with("__grow_for") {
                            vs = lu::VSYM_GROW_FOR;
                            self.unr.has_grow_sym = true;
                        } else if nm.ends_with("__reserve") || nm.ends_with("__reserve_exact") {
                            vs = lu::VSYM_RESERVE;
                        } else if nm.ends_with("__with_capacity") || nm.ends_with("__with_capacity_in") {
                            vs = lu::VSYM_WITH_CAP;
                        }
                    }
                }
                self.unr.vec_sym.push(vs);
                let f = if pk.vfloat && sy.kind == SK_FUNC && sy.def == NONE {
                    lu::lane_fn(pk.spell(sy.name))
                } else {
                    0u8
                };
                let round = f == core::SIMD_FLOOR || f == core::SIMD_CEIL || f == core::SIMD_TRUNC || f == lu::ROUND_AWAY;
                self.unr.vfn.push(ast::pick(round && !cpu.vround || f == core::SIMD_FMA && !cpu.fma, 0u8, f));
            }
        }
        let none_u8: []u8 = [];
        let none_u32: []u32 = [];
        let none_u64: []u64 = [];
        let none_bool: []bool = [];
        let cl = if classes {
            lu::Classes {
                acc: self.acls.as_slice(),
                obj: self.aobj.as_slice(),
                member: self.imem.as_slice(),
                scoped: self.sbits,
                root: self.croot.as_slice(),
                pleak: self.pleak.as_slice(),
            }
        } else {
            lu::Classes { acc: none_u8, obj: none_u32, member: none_u64, scoped: 0, root: none_u32, pleak: none_bool }
        };
        let any = self.unr.run(
            b,
            pk.ptr_bytes,
            pk.fmath | b.fmath,
            cpu.vector,
            bu,
            &self.inner,
            &self.lparent,
            &self.preh,
            &self.lb_at,
            &self.lbs,
            &self.blk_of,
            &self.pblock,
            &self.dpre,
            &self.dpost,
            cl,
        );
        if !any {
            if pre {
                self.unpreheaders(b);
            }
            return false;
        }
        self.forget();
        let _ = self.run_as(pk, b, true, true);
        if self.unr.narrowed || self.unr.exposed {
            if self.sink_heads(pk, b) {
                let _ = self.run_as(pk, b, true, true);
            }
        }
        return true;
    }

    pub(package) fn unroll_slp_loops(self: &mut Self, pk: &Package, b: &mut Body, budget: u32) bool {
        if b.naked || budget == 0 || self.known_acyclic() {
            return false;
        }
        self.tables(pk, b, K_NEST);
        if self.lbs.len() == 0 {
            return false;
        }
        let pre = self.preheaders(b, true);
        let any = self.unr.unroll_slp(
            b,
            pk.ptr_bytes,
            budget,
            &self.inner,
            &self.lparent,
            &self.preh,
            &self.lb_at,
            &self.lbs,
            &self.blk_of,
            &self.pblock,
            &self.dpre,
            &self.dpost,
            pk.postinc && pk.vops == VOPS_ALL,
        );
        if !any {
            if pre {
                self.unpreheaders(b);
            }
            return false;
        }
        self.forget();
        return true;
    }

    const fn loop_stores(self: &Self, b: &Body) bool {
        for k in 0..b.blocks.len() {
            if self.inner[k] == NONE {
                continue;
            }
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                if b.insts[i as usize].op == O_STORE {
                    return true;
                }
            }
        }
        return false;
    }

    const fn run_loops(self: &Self, b: &Body) bool {
        let nb = b.blocks.len();
        for h in 0..nb {
            if self.inner[h] != h as u32 || self.preh[h] == NONE || (b.blocks[h].flags & (BLOCK_NOVEC | BLOCK_EPI)) != 0 {
                continue;
            }
            let r = self.lb_at[h];
            let mut stores: u32 = 0;
            let mut loads: u32 = 0;
            let mut ok = true;
            for q in (r >> 32) as u32..r as u32 {
                let k = self.lbs[q as usize] as usize;
                ok = ok && (self.lparent[k] != h as u32 || k == h);
                let bk = b.blocks[k];
                for i in bk.start..bk.start + bk.len - 1 {
                    let t = b.insts[i as usize];
                    if t.op == O_STORE {
                        stores += 1;
                    } else if t.op == O_LOAD {
                        loads += 1;
                    } else {
                        ok = ok && lu::cf_pure(b, t);
                    }
                }
                let op = b.insts[(bk.start + bk.len - 1) as usize].op;
                ok = ok && (op == O_JMP || op == O_BR || op == O_SWITCH);
            }
            if ok && (stores == 1 && loads <= 1 || stores > 1 && loads == stores && stores <= lu::MR_PAIRS as u32) {
                return true;
            }
        }
        return false;
    }

    pub(package) fn split_exits(self: &mut Self, pk: &Package, b: &mut Body) bool {
        if b.naked {
            return false;
        }
        let deduped = self.dedup_tails(pk, b);
        if self.known_acyclic() {
            return deduped;
        }
        self.tables(pk, b, K_NEST);
        if self.lbs.len() == 0 {
            return deduped;
        }
        let none: []u8 = [];
        let noargs: []Value = [];
        let nb = b.blocks.len();
        let have_counts = b.counts.len() == nb;
        let mut any = false;
        let mut tramp_blk = replace(&mut self.dedup.tramp_blk, Vector::<u32>::new());
        let mut tramp_edge = replace(&mut self.dedup.tramp_edge, Vector::<u32>::new());
        let mut tramp_map = replace(&mut self.dedup.tramp_map, Map::<u64, u32>::new());
        let mut tramp_next = replace(&mut self.dedup.tramp_next, Vector::<u32>::new());
        defer {
            self.dedup.tramp_blk = tramp_blk;
            self.dedup.tramp_edge = tramp_edge;
            self.dedup.tramp_map = tramp_map;
            self.dedup.tramp_next = tramp_next;
        }
        tramp_blk.truncate(0);
        tramp_edge.truncate(0);
        tramp_map.clear_keeping(KEEP_SLOTS);
        tramp_next.truncate(0);
        for k in 0..nb {
            let h = self.inner[k];
            let i = (b.blocks[k].start + b.blocks[k].len - 1) as usize;
            let mut t = b.insts[i];
            if h == NONE || t.op != O_BR {
                continue;
            }
            let ib = self.in_loop(h, b.edge_target(t.b));
            if ib == self.in_loop(h, b.edge_target(t.c)) {
                continue;
            }
            let e = ast::pick(ib, t.c, t.b);
            let nargs = b.edge_nargs(e);
            if nargs == 0 || args_among(b, e, ast::pick(ib, t.b, t.c)) {
                continue;
            }
            let tgt = b.edge_target(e);
            let mut shareable = self.inner[tgt as usize] == NONE || self.inner[tgt as usize] == tgt;
            if shareable {
                for q in 0..nargs {
                    let d = self.def_blk(b.edge_arg(e, q));
                    if d != NONE && (d == tgt || !self.dominates(d, tgt)) {
                        shareable = false;
                        break;
                    }
                }
            }
            let mut x = NONE;
            let mut eh: u64 = 0;
            if shareable {
                eh = mix(tgt as u64 | 1u64 << 32, nargs);
                for q in 0..nargs {
                    eh = mix(eh, b.edge_arg(e, q));
                }
                let mut cur = switch tramp_map.get(&eh) {
                    Some(v) => *v,
                    None => NONE,
                };
                while cur != NONE {
                    if same_edge(b, tramp_edge[cur as usize], e) {
                        x = tramp_blk[cur as usize];
                        break;
                    }
                    cur = tramp_next[cur as usize];
                }
            }
            if x == NONE {
                x = b.add_block(none);
                if have_counts {
                    b.counts.push(b.counts[k].min(b.counts[tgt as usize]));
                }
                b.begin(x);
                let _ = b.emit(jump(e), b.locs[i]);
                if b.inl.len() != 0 {
                    b.inl.push(b.inl[i]);
                }
                if shareable {
                    let idx = tramp_blk.len() as u32;
                    let prev = switch tramp_map.get(&eh) {
                        Some(v) => *v,
                        None => NONE,
                    };
                    tramp_blk.push(x);
                    tramp_edge.push(e);
                    tramp_next.push(prev);
                    tramp_map.insert(eh, idx);
                }
            } else if have_counts {
                let add = b.counts[k].min(b.counts[tgt as usize]);
                b.counts[x as usize] = b.counts[x as usize].saturating_add(add);
            }
            let ne = b.edge(x, noargs);
            if ib {
                t.c = ne;
            } else {
                t.b = ne;
            }
            b.insts[i] = t;
            any = true;
        }
        if any {
            self.forget();
        }
        return any || deduped;
    }

    const fn table(self: &mut Self, t: u8) &mut ScopedMap {
        return if t == LOG_PURE {
            &mut self.pure
        } else if t == LOG_MEM {
            &mut self.mem
        } else if t == LOG_COND {
            &mut self.cond
        } else if t == LOG_REL {
            &mut self.rel
        } else if t == LOG_SREL {
            &mut self.srel
        } else if t == LOG_EQ {
            &mut self.eqs
        } else {
            &mut self.ub
        };
    }

    pub(module) fn unwind(self: &mut Self, to: usize) {
        while self.log.len() > to {
            let table = self.log.pop().unwrap();
            let key = self.table(table).pop_scoped();
            if table == LOG_UB {
                if (key & (SLO_KEY | SHI_KEY)) != 0 {
                    self.nsigned -= 1;
                } else if (key & KBITS_KEYS) != 0 {
                    self.nkzero -= 1;
                }
            }
        }
    }

    pub(module) fn enter(self: &mut Self, table: u8, key: u64, v: u32) {
        self.table(table).push_scoped(key, v);
        self.log.push(table);
        if table == LOG_UB {
            let tag = (key >> 40) as u32;
            self.ub_tags |= ast::pick(tag == 0, UB_PLAIN_TAG, tag);
            let bbit = bloom_bit(key as u32);
            if tag == 0 || (key & (NN_KEY | UP_KEY | UP2_KEY)) != 0 {
                self.ub_bloom |= bbit;
            }
            if (key & (LB_KEY | NZ_KEY)) != 0 {
                self.lb_bloom |= bbit;
            }
            if (key & (SLO_KEY | SHI_KEY)) != 0 {
                self.sr_bloom |= bbit;
                self.nsigned += 1;
            }
            if (key & KBITS_KEYS) != 0 {
                self.kzero_bloom |= bbit;
                self.nkzero += 1;
            }
        }
    }

    @always_inline
    pub(module) const fn ub_has(self: &Self, key: u64) bool {
        return self.ub.len() != 0 && (self.ub_tags & (key >> 40) as u32) != 0;
    }

    @always_inline
    pub(module) const fn val(self: &Self, v: Value) Value {
        if likely((v & (VPARAM | VFLAG)) == 0) {
            if likely(v as usize < self.repl.len()) {
                let r = self.repl[v as usize];
                if likely(r == VNONE) {
                    return v;
                }
                return self.val_slow(r);
            }
            return v;
        }
        return self.val_slow(v);
    }

    @cold
    @noinline
    pub(module) const fn val_slow(self: &Self, v0: Value) Value {
        let mut v = v0;
        for _ in 0..64 {
            if v == VNONE || v == DROPPED {
                return v;
            }
            let next = if (v & VPARAM) != 0 {
                let p = (v & ~VPARAM) as usize;
                if p < self.prepl.len() {
                    self.prepl[p]
                } else {
                    VNONE
                }
            } else if (v & VFLAG) != 0 {
                let x = (v & ~VFLAG) as usize;
                let f = if x < self.frepl.len() {
                    self.frepl[x]
                } else {
                    VNONE
                };
                if f != VNONE {
                    f
                } else {
                    let r = if x < self.repl.len() {
                        self.repl[x]
                    } else {
                        VNONE
                    };
                    if r == VNONE || r == DROPPED {
                        VNONE
                    } else if (r & (VPARAM | VFLAG)) != 0 {
                        r
                    } else {
                        r | VFLAG
                    }
                }
            } else if v as usize < self.repl.len() {
                self.repl[v as usize]
            } else {
                VNONE
            };
            if next == VNONE || next == DROPPED || next == v {
                return v;
            }
            v = next;
        }
        return v;
    }

    pub(module) fn known_const(self: &Self, b: &Body, ty: u8, v: u64) Value {
        let t = iconst(ty, v & mask_of(type_bits(ty, 8)));
        let h = hash(t);
        if let Some(x) = self.pure.get(&h) {
            if same(b.insts[(*x) as usize], t) {
                return *x;
            }
        }
        if let Some(x) = self.made.get(&h) {
            if same(b.insts[(*x) as usize], t) {
                return *x;
            }
        }
        return NONE;
    }

    pub(module) fn constant(self: &mut Self, b: &mut Body, ty: u8, v: u64) Value {
        let t = iconst(ty, v & mask_of(type_bits(ty, 8)));
        let h = hash(t);
        let mut found = switch self.pure.get(&h) {
            Some(x) => *x,
            None => NONE,
        };
        if found == NONE || !same(b.insts[found as usize], t) {
            found = (switch self.made.get(&h) {
                Some(x) => *x,
                None => NONE,
            });
        }
        if found != NONE && same(b.insts[found as usize], t) {
            return found;
        }
        return self.add_const(b, t, h);
    }

    pub(module) fn add_const(self: &mut Self, b: &mut Body, t: Inst, h: u64) Value {
        let i = b.insts.len() as u32;
        b.insts.push(t);
        b.locs.push(0);
        if b.inl.len() != 0 {
            b.inl.push(0);
        }
        self.repl.push(VNONE);
        self.frepl.push(VNONE);
        self.moved.push(false);
        self.blk_of.push(0);
        self.extra.push(i);
        self.made.insert(h, i);
        return i;
    }

    pub(module) fn made(self: &mut Self, pk: &Package, b: &mut Body, k: u32, at: u32, x: Inst) Value {
        let v = self.before(b, k, at, x);
        let r = simplify(pk, b, v);
        if r != VNONE {
            self.repl[v as usize] = r;
            return r;
        }
        return v;
    }

    pub(module) fn placed(self: &mut Self, b: &mut Body, k: u32, at: u32, t: Inst, start: bool) Value {
        let v = b.push_at(t, at);
        self.repl.push(VNONE);
        self.frepl.push(VNONE);
        self.moved.push(true);
        if start {
            self.blk_of.push(0);
            self.extra.push(v);
        } else {
            self.blk_of.push(k);
            self.hoisted.push(k as u64 << 32 | v as u64);
        }
        return v;
    }

    pub(module) fn at_start(self: &mut Self, b: &mut Body, k: u32, t: Inst) Value {
        let kb = b.blocks[k as usize];
        if kb.len == 1 {
            return self.placed(b, k, kb.start, t, false);
        }
        return self.before(b, k, kb.start, t);
    }

    pub(module) fn before(self: &mut Self, b: &mut Body, k: u32, at: u32, t: Inst) Value {
        let v = b.push_at(t, at);
        self.repl.push(VNONE);
        self.frepl.push(VNONE);
        self.moved.push(true);
        self.blk_of.push(k);
        self.pre.push(at as u64 << 32 | v as u64);
        return v;
    }

    pub(module) fn at_end(self: &mut Self, b: &mut Body, k: u32, t: Inst) Value {
        let bk = b.blocks[k as usize];
        let at = bk.start + bk.len - 1;
        let v = b.push_at(t, at);
        self.repl.push(VNONE);
        self.frepl.push(VNONE);
        self.moved.push(true);
        self.blk_of.push(k);
        self.hoisted.push(k as u64 << 32 | v as u64);
        return v;
    }

    fn fconstant(self: &mut Self, b: &mut Body, ty: u8, v: u64) Value {
        let t = Inst { op: O_FCONST, ty: ty, aux: 0, a: v as u32, b: (v >> 32) as u32, c: VNONE };
        let h = hash(t);
        let found = switch self.made.get(&h) {
            Some(x) => *x,
            None => NONE,
        };
        if found != NONE && same(b.insts[found as usize], t) {
            return found;
        }
        return self.add_const(b, t, h);
    }

    pub(module) fn fconst_of(self: &mut Self, b: &mut Body, ty: u8, v: u64) Value {
        if !is_vec(ty) {
            return self.fconstant(b, ty, v);
        }
        let lb = type_bits(lane_type(ty), 8) as u64;
        let x = if lb == 64 {
            v
        } else {
            v & (1u64 << lb) - 1
        };
        let h = mix(O_WCONST as u64 | ty as u64 << 8, x);
        let f = switch self.made.get(&h) {
            Some(y) => *y,
            None => NONE,
        };
        if f != NONE && b.insts[f as usize].op == O_WCONST && b.insts[f as usize].ty == ty && float_splat(b, f) == Some(
            x,
        ) {
            return f;
        }
        let (w, nw) = splat_words(b, ty, x);
        return self.add_const(b, Inst { op: O_WCONST, ty: ty, aux: 0, a: w, b: nw, c: VNONE }, h);
    }
}

/// Lockless bounded reuse pool backed by two 64-bit atomic occupancy masks (`ready` and `free`).
pub(package) struct SlotPool<T> {
    pub(module) ready: UnsafeCell<u64>,
    pub(module) free: UnsafeCell<u64>,
    pub(module) slots: UnsafeCell<Vector<Option<T>>>,
}

extend<T> SlotPool<T> {
    pub(package) fn new(cap: usize) SlotPool<T> {
        let c = cap.min(64).max(1);
        let mut slots = Vector::<Option<T>>::with_capacity(c);
        for _ in 0..c {
            slots.push(Option::<T>::None);
        }
        let mask = if c == 64 {
            0xFFFFFFFFFFFFFFFFu64
        } else {
            (1u64 << c as u64) - 1
        };
        return SlotPool {
            ready: UnsafeCell::<u64>::new(0u64),
            free: UnsafeCell::<u64>::new(mask),
            slots: UnsafeCell::<Vector<Option<T>>>::new(slots),
        };
    }

    pub(package) fn take(self: &Self) Option<T> {
        let rp = self.ready.get();
        // Safety: acquire CAS clearing `bit` in `ready` transfers exclusive ownership of `slots[idx]`
        // until the release `or_u64` sets `bit` in `free`.
        let mut m = unsafe atomic::load_u64(rp, 1);
        while m != 0 {
            let bit = m & 0u64.wrapping_sub(m);
            if unsafe atomic::cas_u64(rp, m, m ^ bit, true, 3, 1) {
                let idx = bit.trailing_zeros();
                let sp = unsafe (*self.slots.get()).as_mut_ptr();
                let v = replace(unsafe &mut *(sp + idx), Option::<T>::None);
                let _ = unsafe atomic::or_u64(self.free.get(), bit, 2);
                return v;
            }
            m = unsafe atomic::load_u64(rp, 1);
        }
        return None;
    }

    pub(package) fn give(self: &Self, x: T) {
        let fp = self.free.get();
        // Safety: acquire CAS clearing `bit` in `free` grants exclusive write access to `slots[idx]`
        // before the release `or_u64` publishes `bit` to `ready`.
        let mut m = unsafe atomic::load_u64(fp, 1);
        while m != 0 {
            let bit = m & 0u64.wrapping_sub(m);
            if unsafe atomic::cas_u64(fp, m, m ^ bit, true, 3, 1) {
                let idx = bit.trailing_zeros();
                let sp = unsafe (*self.slots.get()).as_mut_ptr();
                unsafe *(sp + idx) = Some(x);
                let _ = unsafe atomic::or_u64(self.ready.get(), bit, 2);
                return;
            }
            m = unsafe atomic::load_u64(fp, 1);
        }
    }
}

/// Shared worker scratch pools borrowed by large bodies (`>= SHARE_MIN` insts) during `lir::run::Run`.
pub(package) struct Pools {
    pub(package) free: SlotPool<Box<Scratch>>,
    pub(package) proms: SlotPool<pr::Promoter>,
    pub(package) slps: SlotPool<sl::Slp>,
    pub(package) loops: SlotPool<LoopParts>,
    pub(package) pools: SlotPool<PoolScratch>,
}

extend Pools {
    pub(package) fn new(cap: usize) Pools {
        return Pools {
            free: SlotPool::<Box<Scratch>>::new(cap),
            proms: SlotPool::<pr::Promoter>::new(cap),
            slps: SlotPool::<sl::Slp>::new(cap),
            loops: SlotPool::<LoopParts>::new(cap),
            pools: SlotPool::<PoolScratch>::new(cap),
        };
    }
}

/// Pooled loop-optimizer state and saved loop-block snapshots lent to parallel worker tasks.
pub(package) struct LoopParts {
    pub(package) unr: lu::LoopOpt,
    pub(package) saved: Vector<Vector<u32>>,
    pub(package) saved_lb: Vector<u64>,
}

const SHARE_MIN: usize = 512;

pub(package) const fn recycle(sc: &mut Box<Scratch>, done: Body) {
    let mut x = done;
    if x.insts.capacity() > sc.il.spare.insts.capacity() {
        x = replace(&mut sc.il.spare, x);
    }
    if x.insts.capacity() > sc.o.pbody.insts.capacity() {
        x = replace(&mut sc.o.pbody, x);
    }
    if x.insts.capacity() > sc.o.snap.insts.capacity() {
        let _ = replace(&mut sc.o.snap, x);
    }
}

/// Per-worker scratch buffers used when recording optimized bodies into the object cache (`hold`/`ocache`).
pub(package) struct RecScratch {
    pub(package) syms: Vector<u32>,
    pub(package) seen_st: Vector<u32>,
    pub(package) took_st: Vector<u32>,
    pub(package) calls: Vector<u32>,
    pub(package) cseen_st: Vector<u32>,
    pub(package) reads: Vector<u32>,
    pub(package) rseen_st: Vector<u32>,
    pub(package) stamp: u32,
    pub(package) hash_refs: Vector<u32>,
    pub(package) sig_buf: Body,
    pub(package) sig_map: Vector<u64>,
    pub(package) put: oc::PutScratch,
}

extend RecScratch {
    pub(package) fn new() RecScratch {
        return RecScratch {
            syms: Vector::<u32>::new(),
            seen_st: Vector::<u32>::new(),
            took_st: Vector::<u32>::new(),
            calls: Vector::<u32>::new(),
            cseen_st: Vector::<u32>::new(),
            reads: Vector::<u32>::new(),
            rseen_st: Vector::<u32>::new(),
            stamp: 0,
            hash_refs: Vector::<u32>::new(),
            sig_buf: Body::empty(),
            sig_map: Vector::<u64>::new(),
            put: oc::PutScratch::new(),
        };
    }

    /// Release bloated per-body cache-recording buffers while retaining package-sized stamp tables.
    pub(package) fn shrink_if_large(self: &mut Self) {
        if self.sig_buf.insts.capacity() <= 16384 && self.sig_map.capacity() <= 32768 && self.syms.capacity() <= 16384 && !self.put.is_large() {
            return;
        }
        self.syms = Vector::<u32>::new();
        self.calls = Vector::<u32>::new();
        self.reads = Vector::<u32>::new();
        self.hash_refs = Vector::<u32>::new();
        self.sig_buf = Body::empty();
        self.sig_map = Vector::<u64>::new();
        self.put.shrink_if_large();
    }
}

/// Bundled per-worker optimization state combining inliner, scalar optimizer, and cache-recording scratch.
pub(package) struct Scratch {
    pub(package) il: il::Inliner,
    pub(package) o: Opt,
    pub(package) rec: RecScratch,
}

extend Scratch {
    /// Bound high-water scratch retention across worker slots after outlier large functions.
    pub(package) fn shrink_if_large(self: &mut Self) {
        self.il.shrink_if_large();
        self.o.shrink_if_large();
        self.rec.shrink_if_large();
    }
}

pub(package) const fn packed(b: &Body) bool {
    for i in 0..b.insts.len() {
        let t = b.insts[i];
        if is_vec(t.ty) || t.op == O_STORE && is_vec(b.type_of(t.b)) {
            return true;
        }
    }
    return false;
}

/// Promote symbol-address switches to read-only lookup tables, preserving pre-transform inlineable bodies in `pre`.
pub(module) const fn in_block(b: &Body, v: Value, k: u32) bool {
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
        return false;
    }
    let bk = b.blocks[k as usize];
    return v >= bk.start && v < bk.start + bk.len;
}

pub(module) const fn jump(e: u32) Inst {
    return Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e, b: 0, c: 0 };
}

pub(module) const fn is_nan(ty: u8, r: u64) bool {
    if ty == T_F32 {
        return (r & 0x7F800000) == 0x7F800000 && (r & 0x7FFFFF) != 0;
    }
    return (r & 0x7FF0000000000000) == 0x7FF0000000000000 && (r & 0xFFFFFFFFFFFFF) != 0;
}

pub(module) const fn mix(h: u64, x: u64) u64 {
    let m = (h ^ x).wrapping_mul(0x9E3779B97F4A7C15);
    return m ^ m >> 31;
}

pub(module) const fn call_hash(b: &Body, t: Inst) u64 {
    let mut h = mix(O_CALL as u64 | t.ty as u64 << 8 | t.aux as u64 << 16, b.syms[t.a as usize]);
    for q in 0..t.aux as u32 {
        h = mix(h, b.pool[(t.c + q) as usize]);
    }
    return h;
}

pub(module) const fn same_call(b: &Body, x: Inst, y: Inst) bool {
    if x.op != O_CALL || x.ty != y.ty || x.aux != y.aux || b.syms[x.a as usize] != b.syms[y.a as usize] {
        return false;
    }
    for q in 0..x.aux as u32 {
        if b.pool[(x.c + q) as usize] != b.pool[(y.c + q) as usize] {
            return false;
        }
    }
    return true;
}

pub(module) const fn hash(t: Inst) u64 {
    return mix(mix(mix(mix(t.op as u64 | t.ty as u64 << 8 | t.aux as u64 << 16, 0), t.a), t.b), t.c);
}

pub(module) const fn place_hash(addr: u32, off: u32, ty: u8, state: u32, tag: u8) u64 {
    return mix(mix(addr as u64 | ty as u64 << 32 | tag as u64 << 40, off), state);
}

// Proved arithmetic lemmas backing order, range, and division-by-constant rewrites above.
