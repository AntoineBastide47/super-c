// LIR loop optimizer state, analysis types, alias/bounds helpers, and formal lemmas.
import lir::loops::driver as *;
import lir::loops::vec_plan as *;
import lir::loops::vec_ops as *;
import lir::loops::transform as *;
import lir::loops::nest as *;
import lir::loops::iv_rewrites as *;
import lir::ir as *;
import lir::eval as le;
import lir::verify as lv;
import ir::core as core;
import ast::ast as ast;
import stdlib;
import std::spec::arith as arith;

pub(package) const MAX_PEEL: u32 = 32;
pub(module) const RESIDUAL_PASSES: u32 = 4;
pub(module) const MAX_OUT: usize = 32;
pub(module) const MOD_COPIES: u32 = 8;
pub(module) const BLOCK_BYTES: u32 = 64;
pub(module) const MAX_CHECKS: usize = 8;
pub(module) const SWITCH_SIDES: usize = 8;
pub(module) const INV_DEPTH: u32 = 3;
pub(module) const VBYTES: u32 = 16;
pub(module) const JAM_CHAIN: u32 = 4;
pub(module) const EPI_LANES: u32 = 16;
pub(module) const ZERO_DEPTH: u32 = 4;
pub(module) const FLAG_DEPTH: u32 = 4;
pub(module) const TAIL_LANES: u32 = 8;
pub(module) const ILV_SIZE: u32 = 12;
pub(module) const GUARD_UP: u32 = 4;
pub(module) const GUARD_AND: u32 = 16;
pub(module) const GUARD_MIN: u32 = 8;
const COLD_HOPS: u32 = 3;
pub(module) const CF_SIZE: u32 = 256;
pub(module) const CF_DEG: u32 = 8;
pub(module) const DAG_MAX: usize = 16;
pub(module) const DAG_EDGES: usize = 64;

pub(package) const VSYM_NONE: u8 = 0;
pub(package) const VSYM_GROW_FOR: u8 = 1;
pub(package) const VSYM_RESERVE: u8 = 2;
pub(package) const VSYM_WITH_CAP: u8 = 3;

pub(module) const NONE16: u16 = 0xFFFF;
pub(module) const VDR_SUM_U: u32 = 0x80000000;
pub(module) const VDR_SUM_S: u32 = 0x80000001;
pub(module) const VDR_HALF16: u32 = 0x80000002;

pub(module) const RED_NONE: u8 = 0;
pub(module) const RED_ID: u8 = 1;
pub(module) const RED_SAME: u8 = 2;

pub(module) const VK_STEP: u8 = 1;
pub(module) const VK_ADDR: u8 = 2;
pub(module) const VK_LANE: u8 = 3;
pub(module) const VK_STORE: u8 = 4;
pub(module) const VK_RED: u8 = 5;
pub(module) const VK_INV: u8 = 6;
pub(module) const VK_MASK: u8 = 7;
pub(module) const VK_GADDR: u8 = 8;
pub(module) const VK_RCMP: u8 = 9;
pub(module) const VK_XIV: u8 = 10;
pub(module) const VK_IDI: u8 = 11;
pub(module) const VK_TLANE: u8 = 12;
pub(module) const VK_RIDX: u8 = 13;
pub(module) const VK_RADDR: u8 = 14;
pub(module) const VK_MIDX: u8 = 15;
pub(module) const VK_MADDR: u8 = 16;
pub(module) const VK_INVP: u8 = 17;
pub(module) const VK_LM: u8 = 18;
pub(module) const VK_ASSUME: u8 = 19;
pub(module) const VK_PSCAN: u8 = 20;
pub(module) const VK_MOD: u8 = 21;

pub(module) const ID_SAT: u8 = 1;
pub(module) const ID_ABSD: u8 = 2;
pub(module) const ID_ABSDS: u8 = 3;
pub(module) const ID_SATU_SUB: u8 = 4;
pub(module) const ID_SATS_ADD: u8 = 5;
pub(module) const ID_SATS_SUB: u8 = 6;
pub(module) const ID_MULW: u8 = 7;
pub(module) const ID_MULWS: u8 = 8;

pub(module) const SK_NONE: u8 = 0;
pub(module) const SK_LANE: u8 = 1;
pub(module) const SK_MASK: u8 = 2;
pub(module) const SK_ADDR: u8 = 3;

/// Recorded vectorization event emitted into the optimization report for one loop header.
pub(package) struct VecEvent {
    pub(package) loc: Loc,
    pub(package) lanes: u32,
    pub(package) copies: u32, // interleave / unroll-and-jam factor applied to the vector loop
    pub(package) kind: str<'static>, // `"loop"`, `"count_lanes"`, `"aligned_scan"`, or `"compress"`
}

/// Reusable loop-optimization state owned by `Opt` across bodies; caches loop analysis scratch,
/// target vectorization knobs, and per-loop vectorization refusals/events.
pub(package) struct LoopOpt {
    pub(module) owner: Vector<u32>,
    pub(module) powner: Vector<u32>,
    pub(module) inl: Vector<bool>,
    pub(module) lblocks: Vector<u32>,
    pub(module) imap: Vector<u32>,
    pub(module) pmap: Vector<u32>,
    pub(module) bmap: Vector<u32>,
    pub(module) uses: Vector<Value>,
    pub(module) edges: Vector<u32>,
    pub(module) args: Vector<Value>,
    pub(module) lout: Vector<Value>,
    pub(module) tgts: Vector<u32>,
    pub(module) tmask: Vector<u32>,
    pub(module) lbase: Vector<u32>,
    pub(module) tgt_of: Vector<u32>,
    pub(module) tused: Vector<bool>,
    pub(module) tblk: Vector<u32>,
    pub(module) bmask: Vector<u32>,
    pub(module) lmask: u32,
    pub(module) inl_at: Vector<u32>,
    pub(module) cand_buf: Vector<u32>,
    pub(module) xs_at: Vector<u32>,
    pub(module) xs: Vector<u32>,
    pub(module) ps_at: Vector<u32>,
    pub(module) ps: Vector<u32>,
    pub(module) xnb: u32,
    pub(module) xdone: Vector<(u32, u32, u32, u32, u32)>,
    pub(module) xb: Vector<u32>,
    pub(module) xof: Vector<u32>,
    pub(module) xchain: Vector<u32>,
    pub(module) xloose: Vector<u32>,
    pub(module) xseen: Vector<u32>,
    pub(module) xstamp: u32,
    pub(module) xcur: u32,
    pub(module) xscan: Vector<u32>,
    pub(module) xdom: Vector<bool>,
    pub(module) xord: Vector<u32>,
    pub(module) proxy: Vector<u32>,
    pub(module) latch: u32,
    pub(module) ctr: Value,
    pub(module) fixed: Vector<bool>,
    pub(module) fixed_at: Vector<u32>,
    pub(module) fixes: Vector<u32>,
    pub(module) fside: Vector<u8>,
    pub(module) gx: Vector<Value>,
    pub(module) gy: Vector<Value>,
    pub(module) gsh: Vector<u8>,
    pub(module) goff: Vector<u64>,
    pub(module) gred: Vector<u64>,
    pub(module) gbase: Vector<Value>,
    pub(module) ginv: Vector<Value>,
    pub(module) ginh: Vector<bool>,
    pub(module) gsub: Vector<u64>,
    pub(module) gsubv: Vector<Value>,
    pub(module) gmul: Vector<Value>,
    pub(module) gcond: u16,
    pub(module) grot: u32,
    pub(module) gchecks: u32,
    pub(module) cap_len: Vector<Value>,
    pub(module) cap_v: Vector<Value>,
    pub(module) cap_k: Vector<u64>,
    pub(module) cap_x: Vector<bool>,
    pub(module) gn: Value,
    pub(module) gcmp: u16,
    pub(module) gin: bool,
    pub(module) gplain: bool,
    pub(module) gclip: bool,
    pub(module) gu: u32,
    pub(module) ot_has_inner: Vector<bool>,
    pub(module) ot_reach: Vector<bool>,
    pub(module) ot_pred_cnt: Vector<u32>,
    pub(module) ot_pred_of: Vector<u32>,
    pub(module) ot_q: Vector<u32>,
    pub(module) hvals: Vector<Value>,
    pub(module) hp: Vector<u32>,
    pub(module) hi: Vector<u32>,
    pub(module) hf: Vector<u32>,
    pub(module) bnew: u32,
    pub(module) bold: u32,
    pub(module) blen: u32,
    pub(module) cps: u32,
    pub(module) cis: u32,
    pub(module) ebody: u32,
    pub(module) vk: Vector<u8>,
    pub(module) viv: Value,
    pub(module) vn: Value,
    pub(module) vsigned: bool,
    pub(module) vred: Vector<Value>,
    pub(module) vrup: Vector<u32>,
    pub(module) vrel: Vector<u16>,
    pub(module) vord: Vector<bool>,
    pub(module) vzr: Vector<bool>,
    pub(module) vfr: Vector<u8>,
    pub(module) vcw: Vector<u32>,
    pub(module) vbo: Vector<u8>,
    pub(module) vnv: u32,
    pub(module) vne: bool,
    pub(module) vrev: bool,
    pub(module) vexit: bool,
    pub(module) vqk: u32,
    pub(module) vtail: bool,
    pub(module) vmt: bool,
    pub(module) vtr: Value,
    pub(module) vtl: [Value; 8],
    pub(module) vback: u32,
    pub(module) vxc: Value,
    pub(module) vxs: bool,
    pub(module) vxbr: u32,
    pub(module) gq: u32,
    pub(module) wq: u32,
    pub(module) wty: u8,
    pub(module) wtop: u64,
    pub(module) wn: Value,
    pub(package) narrowed: bool,
    pub(package) exposed: bool,
    pub(package) no_dup: bool,
    pub(module) grev: bool,
    pub(module) hn: Vector<Value>,
    pub(module) hoff: u64,
    pub(module) vacc: Vector<u32>,
    pub(module) vblk: Vector<u32>,
    pub(module) vblkt: u8,
    pub(module) abase: [Value; 2],
    pub(module) ascale: [u32; 2],
    pub(module) alo: [i64; 2],
    pub(module) ahi: [i64; 2],
    pub(module) asink: bool,
    pub(module) vdummy: u32,
    pub(module) vca: Vector<u32>,
    pub(module) vcb: Vector<u32>,
    pub(module) vsz: u32,
    pub(module) vlanes: u32,
    pub(module) vone: bool,
    pub(package) report: bool,
    pub(module) why: str<'static>,
    pub(module) why_op: u8,
    pub(package) rejected: Vector<(Loc, String)>,
    pub(package) vectorized: Vector<VecEvent>,
    pub(package) bce_versioned: Vector<Loc>,
    pub(module) rkept: Vector<bool>,
    pub(package) wide: bool,
    pub(module) unswitches: u32,
    pub(module) vbytes: u32,
    pub(module) vstrided: bool,
    pub(module) vgroups: bool,
    pub(module) vind: Vector<u32>,
    pub(module) vctr: bool,
    pub(module) vptr: u32,
    pub(module) vpre: u32,
    pub(module) vctrv: Vector<Value>,
    pub(module) vstep: Value,
    pub(module) vstepv: Vector<Value>,
    pub(module) vivp: Vector<Value>,
    pub(module) vfop: Vector<Value>,
    pub(module) vfox: Vector<Value>,
    pub(module) vcar: Vector<(Value, u32, u16)>,
    pub(module) vcur: Vector<Value>,
    pub(module) vfov: Vector<Value>,
    pub(module) vivk: Vector<u64>,
    pub(module) vivv: Vector<Value>,
    pub(module) vivs: Vector<Value>,
    pub(module) vivn: Vector<bool>,
    pub(module) vnc: u32,
    pub(module) vqc: Vector<Value>,
    pub(module) vic: Vector<u64>,
    pub(module) vlord: Vector<u32>,
    pub(module) vpow: Vector<Value>,
    pub(module) vmax: u32,
    pub(module) vmin: u32,
    pub(package) vops: u8,
    pub(package) apairs: bool,
    pub(package) sw_prefetch: bool,
    pub(package) vmulh: u8,
    pub(package) vaccs: u32,
    pub(package) vhomes: u32,
    pub(package) vtemps: u32,
    pub(package) vminnum: u8,
    pub(package) vfn: Vector<u8>,
    pub(package) vec_sym: Vector<u8>,
    pub(package) has_grow_sym: bool,
    pub(package) preempt_sym: u32,
    pub(package) cancel_sym: u32,
    pub(package) alloc_fresh_mask: u64,
    pub(package) alloc_free_mask: u64,
    pub(package) vfma: bool,
    pub(package) vfloat: bool,
    pub(package) vrnda: bool,
    pub(package) vsat: u8,
    pub(package) vabsd: u8,
    pub(package) vbits: u32,
    pub(package) vpopcnt: bool,
    pub(package) vtbl: bool,
    pub(package) vpred: bool,
    pub(package) vsve: bool,
    pub(package) vmsk: bool,
    pub(package) vperm3: u8,
    pub(package) vsumw: u16,
    pub(package) vld3: u8,
    pub(package) vmulw: u16,
    pub(package) vdot: u16,
    pub(package) vdot_sum: bool,
    pub(package) vec_cand: bool,
    pub(package) vec_done: bool,
    pub(module) vid: Vector<u8>,
    pub(module) vida: Vector<Value>,
    pub(module) vidb: Vector<Value>,
    pub(module) vidk: Vector<u64>,
    pub(module) vtried: bool,
    pub(module) vnoid: bool,
    pub(module) vwa: Vector<u32>,
    pub(module) vrn: Vector<Value>,
    pub(module) vwn: Vector<u32>,
    pub(module) vdr: Vector<u32>,
    pub(module) vdot_at: u32,
    pub(module) vmodk: u32,
    pub(module) vam: Vector<Value>,
    pub(module) vak: Vector<Value>,
    pub(module) vapr: Vector<u16>,
    pub(module) vapl: Vector<bool>,
    pub(module) vares: Vector<Value>,
    pub(module) vlmp: Vector<Value>,
    pub(module) vlma: Vector<u32>,
    pub(module) vlminv: Vector<bool>,
    pub(module) vlm_cur: Vector<Value>,
    pub(module) vpsp: Vector<Value>,
    pub(module) vpsa: Vector<u32>,
    pub(module) vps_leaves: Vector<Value>,
    pub(module) vps_lstart: Vector<u32>,
    pub(module) vps_llen: Vector<u32>,
    pub(module) vps_nint: Vector<u32>,
    pub(module) vpsop: Vector<u8>,
    pub(module) vpsrel: Vector<u16>,
    pub(module) vpsstep: Vector<u64>,
    pub(module) vpssub: Vector<bool>,
    pub(module) vpsexcl: Vector<bool>,
    pub(module) vps_cur: Vector<Value>,
    pub(module) vps_base: Vector<Value>,
    pub(module) vps_agg: Vector<Value>,
    pub(module) vpxv: Vector<Value>,
    pub(module) vmdp: Vector<Value>,
    pub(module) vmda: Vector<u32>,
    pub(module) vmdu: Vector<Value>,
    pub(module) vmd_uv: Vector<Value>,
    pub(module) vmd_sv: Vector<Value>,
    pub(module) vmd_cur: Vector<Value>,
    pub(module) vmd_next: Vector<Value>,
    pub(module) vhalf_idx: Vector<u32>,
    pub(module) vhalf_cur: Vector<Value>,
    pub(module) vhalf_next: Vector<Value>,
    pub(module) vgat: Vector<u32>,
    pub(module) vmap: Vector<Value>,
    pub(module) vinv: Vector<Value>,
    pub(module) vspl: Vector<Value>,
    pub(module) lsave: [u32; 6],
    pub(module) lsplit: u32,
    pub(module) lkeep: bool,
    pub(module) lold: Vector<u32>,
    pub(module) ledge: u32,
    pub(module) lcs: Vector<u32>,
    pub(module) lcb: Vector<u32>,
    pub(module) lcc: Vector<Value>,
    pub(module) lcw: Vector<bool>,
    pub(module) lcc2: Vector<Value>,
    pub(module) lcw2: Vector<bool>,
    pub(module) lcl: Vector<u32>,
    pub(module) lclc: Vector<Value>,
    pub(module) lclw: Vector<bool>,
    pub(module) lorig: Vector<u32>,
    pub(module) ci_pairs: Vector<(u32, u32)>,
    pub(module) ci_preds: Vector<(u32, u32)>,
    pub(module) cf_h: u32,
    pub(module) cf_bits: u8,
    pub(module) cf_x: Value,
    pub(module) cf_q: Value,
    pub(module) cf_bound: Value,
    pub(module) cf_c: u64,
    pub(module) cf_up: bool,
    pub(module) cf_ns: bool,
    pub(module) cf_ne: bool,
    pub(module) cf_signed: bool,
    pub(module) cf_w: u32,
    pub(module) cf_guard: bool,
    pub(module) cf_allow_ov: bool,
    pub(module) cf_limit: u64,
    pub(module) cf_at: u32,
    pub(module) cf_base: u32,
    pub(module) cf_init: Vector<Value>,
    pub(module) cf_next: Vector<Value>,
    pub(module) cf_hp: Vector<Poly>,
    pub(module) cf_st: Vector<u8>,
    pub(module) cf_fv: Vector<Poly>,
    pub(module) cf_lst: Vector<u8>,
    pub(module) cf_lco: Vector<i64>,
    pub(module) cf_lre: Vector<Poly>,
    pub(module) cf_order: Vector<u32>,
    pub(module) cf_idx: Vector<u32>,
    pub(module) cf_need: Vector<bool>,
    pub(module) cf_poly: Vector<bool>,
    pub(module) cf_leave: Vector<Value>,
    pub(module) cf_val: Vector<Value>,
    pub(module) cf_pv: Vector<Value>,
    pub(module) jb: [u32; 4],
    pub(module) jiv: Value,
    pub(module) jblk: Vector<u32>,
    pub(module) jna: u32,
    pub(module) jq: Vector<Value>,
    pub(module) jcopy: Vector<Value>,
    pub(module) jargs: Vector<Value>,
    pub(module) ured: Vector<u8>,
    pub(module) ucur: Vector<Value>,
    pub(module) uchain: Vector<u32>,
    pub(module) vinvp: Vector<(Value, Value)>,
    pub(module) fuse_pred: Vector<u32>,
    pub(module) vord_cost_fail: bool,
    pub(module) epi_rem_max: u64,
    pub(module) rem_cap: Vector<u32>,
}

/// Alias-class and object-ID tables supplied by `lir::opt` so loop versioning and vectorization
/// can prove memory accesses disjoint without recomputing alias analysis.
pub(package) struct Classes<'a> {
    pub(package) acc: Slice<'a, u8>,
    pub(package) obj: Slice<'a, u32>,
    pub(package) member: Slice<'a, u64>,
    pub(package) scoped: u64,
    pub(package) root: Slice<'a, u32>,
    pub(package) pleak: Slice<'a, bool>,
}

extend Classes as Copy {}

pub(package) const OBJ_SLOT: u32 = 0x40000000;
pub(package) const OBJ_PRIVATE: u32 = 0x80000000;
pub(package) const OBJ_FRESH: u32 = 0x20000000;

/// Per-transform instruction and factor limits passed to [`LoopOpt::run`] (`0` disables a transform).
pub(package) struct Budgets {
    pub(package) peel: u32,
    pub(package) partial: u32,
    pub(package) version: u32,
    pub(package) version_checks: u32,
    pub(package) unswitch: u32,
    pub(package) rotate: u32,
    pub(package) vector: u32,
    pub(package) interleave: u32,
    pub(package) fin: u32,
}

extend Budgets as Copy {}

extend LoopOpt {
    pub(package) fn new() LoopOpt {
        return LoopOpt {
            latch: NONE,
            ebody: NONE,
            ctr: VNONE,
            grot: NONE,
            gn: VNONE,
            gu: NONE,
            viv: VNONE,
            vn: VNONE,
            vnv: 1,
            vqk: 1,
            vtr: VNONE,
            vtl: [VNONE; 8],
            vxc: VNONE,
            vxs: true,
            vxbr: NONE,
            gq: NONE,
            wq: NONE,
            wn: VNONE,
            vblkt: T_NONE,
            abase: [VNONE, VNONE],
            vdummy: NONE,
            report: stdlib::env_is("SC_VEC_REPORT", "1"),
            vbytes: VBYTES,
            vptr: 8,
            vpre: NONE,
            vstep: VNONE,
            apairs: true,
            sw_prefetch: true,
            lsplit: NONE,
            ledge: NONE,
            cf_h: NONE,
            cf_x: VNONE,
            cf_q: VNONE,
            cf_bound: VNONE,
            cf_bits: CB_NONE,
            jiv: VNONE,
            preempt_sym: NONE,
            cancel_sym: NONE,
            alloc_fresh_mask: 0,
            alloc_free_mask: 0,
            epi_rem_max: u64::MAX,
        };
    }

    pub(package) const fn is_large(self: &Self) bool {
        return self.imap.capacity() > 4096 || self.owner.capacity() > 1024;
    }
}

pub(module) const fn nest_add_wrap(v: u32, wraps: &mut [u32; 8], nwrap: &mut usize) bool {
    for i in 0..*nwrap {
        if wraps[i] == v {
            return true;
        }
    }
    if *nwrap >= 8 {
        return false;
    }
    wraps[*nwrap] = v;
    *nwrap += 1;
    return true;
}

pub(module) const fn strip_ptr_cast(b: &Body, mut v: Value) Value {
    for _ in 0..8 {
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
            return v;
        }
        let t = b.insts[v as usize];
        if t.op == O_INTTOPTR || t.op == O_PTRTOINT {
            v = t.a;
        } else {
            return v;
        }
    }
    return v;
}

pub(module) const fn param_in_block(bk: Block, v: Value) u32 {
    if (v & VPARAM) == 0 || (v & VFLAG) != 0 {
        return NONE;
    }
    let p = v & ~VPARAM;
    if p >= bk.param_start && p < bk.param_start + bk.param_len as u32 {
        return p - bk.param_start;
    }
    return NONE;
}

pub(module) const fn is_preexisting_base(b: &Body, v: Value) bool {
    if v == VNONE {
        return false;
    }
    let e0 = b.blocks[0];
    if param_in_block(e0, v) != NONE {
        return true;
    }
    if (v & (VPARAM | VFLAG)) != 0 {
        return false;
    }
    let t = b.insts[v as usize];
    if t.op == O_SLOTADDR || t.op == O_SYMADDR {
        return true;
    }
    if t.op == O_LOAD && t.ty == T_PTR {
        let mut a = t.a;
        if (a & (VPARAM | VFLAG)) == 0 && a != VNONE && b.insts[a as usize].op == O_PTRADD {
            a = b.insts[a as usize].a;
        }
        return param_in_block(e0, a) != NONE;
    }
    return false;
}

pub(module) const fn slot_touched_range(b: &Body, sl: u32, lo: u32, hi: u32) bool {
    for i in lo..hi {
        let t = b.insts[i as usize];
        if t.op == O_STORE || t.op == O_MEMSET {
            if slot_of_addr(b, t.a) == sl {
                return true;
            }
        } else if t.op == O_MEMCPY {
            if slot_of_addr(b, t.a) == sl || slot_of_addr(b, t.b) == sl {
                return true;
            }
        } else if t.op == O_CALL {
            for q in 0..t.aux as u32 {
                if slot_of_addr(b, b.pool[(t.c + q) as usize]) == sl {
                    return true;
                }
            }
        } else if t.op == O_CALLIND {
            if slot_of_addr(b, t.a) == sl {
                return true;
            }
            for q in 0..t.aux as u32 {
                if slot_of_addr(b, b.pool[(t.c + q) as usize]) == sl {
                    return true;
                }
            }
        } else if t.op == O_ASM || t.op == O_SYS || t.op >= O_ALOAD && t.op <= O_FENCE {
            if slot_of_addr(b, t.a) == sl || slot_of_addr(b, t.b) == sl || slot_of_addr(b, t.c) == sl {
                return true;
            }
        }
    }
    return false;
}

pub(module) const fn derived_from_val(b: &Body, mut v: Value, base: Value) bool {
    for _ in 0..8 {
        if v == base {
            return true;
        }
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let t = b.insts[v as usize];
        if t.op == O_PTRADD || t.op == O_PTRTOINT || t.op == O_INTTOPTR {
            v = t.a;
        } else {
            return false;
        }
    }
    return false;
}

pub(module) const fn unwrap_zero_ptradd(b: &Body, mut v: Value) Value {
    for _ in 0..8 {
        v = strip_ptr_cast(b, v);
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
            return v;
        }
        let t = b.insts[v as usize];
        if t.op == O_PTRADD && t.c == 0 && (t.b == VNONE || is_const(b, t.b) && raw_const(b, t.b) == 0) {
            v = t.a;
        } else {
            return v;
        }
    }
    return v;
}

const fn unwrap_count_expr(b: &Body, mut v: Value) Value {
    for _ in 0..8 {
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
            return v;
        }
        let t = b.insts[v as usize];
        if t.op == O_ZEXT {
            v = t.a;
            continue;
        }
        if t.op == O_SUB && is_const(b, t.b) && raw_const(b, t.b) == 0 {
            v = t.a;
            continue;
        }
        if t.op == O_ADD && is_const(b, t.b) && raw_const(b, t.b) == 0 {
            v = t.a;
            continue;
        }
        if t.op == O_ADD && is_const(b, t.b) && raw_const(b, t.b) == 1 && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE {
            let st = b.insts[t.a as usize];
            if st.op == O_SUB && is_const(b, st.b) && raw_const(b, st.b) == 1 {
                v = st.a;
                continue;
            }
        }
        return v;
    }
    return v;
}

pub(module) const fn memset_matches_count(b: &Body, n_bytes: Value, n_val: Value, eb: u32) bool {
    if is_const(b, n_bytes) && is_const(b, n_val) {
        return raw_const(b, n_bytes) == raw_const(b, n_val).wrapping_mul(eb);
    }
    let nb_u = unwrap_count_expr(b, n_bytes);
    let nv_u = unwrap_count_expr(b, n_val);
    if eb == 1 {
        return nb_u == nv_u;
    }
    if (nb_u & (VPARAM | VFLAG)) != 0 || nb_u == VNONE {
        return false;
    }
    let t = b.insts[nb_u as usize];
    let sh = eb.trailing_zeros() as u64;
    if t.op == O_SHL && is_const(b, t.b) && raw_const(b, t.b) == sh {
        return unwrap_count_expr(b, t.a) == nv_u;
    }
    if t.op == O_MUL {
        let (x, k) = if is_const(b, t.b) {
            (t.a, t.b)
        } else if is_const(b, t.a) {
            (t.b, t.a)
        } else {
            (VNONE, VNONE)
        };
        if k != VNONE && raw_const(b, k) == eb as u64 {
            return unwrap_count_expr(b, x) == nv_u;
        }
    }
    return false;
}

pub(module) const fn branch_skips_only_zero(b: &Body, cond: Value, enter_true: bool, n_val: Value) bool {
    if cond == VNONE || (cond & (VPARAM | VFLAG)) != 0 {
        return false;
    }
    let t = b.insts[cond as usize];
    if t.op != O_ICMP {
        return false;
    }
    let cc = if enter_true {
        t.aux
    } else {
        opposite(t.aux)
    };
    if t.a == n_val && is_const(b, t.b) && raw_const(b, t.b) == 0 {
        return cc == C_NE || cc == C_UGT;
    }
    if t.b == n_val && is_const(b, t.a) && raw_const(b, t.a) == 0 {
        return cc == C_NE || cc == C_ULT;
    }
    return false;
}

pub(module) const fn vop_pure(t: Inst) bool {
    let sc = core::op_simd_code(t.aux & VOP_CODE);
    if sc < 0 {
        return false;
    }
    let s = sc as u8;
    return s <= core::SIMD_CONCAT || s >= core::SIMD_SWIZZLE && s <= core::SIMD_DOT || s >= core::SIMD_SWIZZLE2_ZERO && s <= core::SIMD_APPROX_SWIZZLE;
}

pub(module) const fn slot_of_addr(b: &Body, v0: Value) u32 {
    let mut v = v0;
    for _ in 0..8 {
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
            return NONE;
        }
        let t = b.insts[v as usize];
        if t.op == O_SLOTADDR {
            return t.a;
        }
        if t.op == O_PTRADD {
            v = t.a;
            continue;
        }
        return NONE;
    }
    return NONE;
}

pub(module) fn slot_non_escaping(b: &Body, slot: u32) bool {
    let mut derived = Vector::<Value>::new();
    for i in 0..b.insts.len() {
        let t = b.insts[i];
        if t.op == O_SLOTADDR && t.a == slot {
            derived.push(i as u32);
        }
    }
    if derived.len() == 0 {
        return false;
    }
    for _ in 0..4 {
        let prev = derived.len();
        for i in 0..b.insts.len() {
            let t = b.insts[i];
            if t.op == O_PTRADD && derived.contains(&t.a) && !derived.contains(&(i as u32)) {
                derived.push(i as u32);
                if derived.len() > 64 {
                    return false;
                }
            }
        }
        if derived.len() == prev {
            break;
        }
    }
    for k in 0..b.blocks.len() {
        let bk = b.blocks[k];
        for i in bk.start..bk.start + bk.len {
            let t = b.insts[i as usize];
            if t.op == O_LOAD {
                continue;
            }
            if t.op == O_PTRADD {
                if t.b != VNONE && derived.contains(&t.b) {
                    return false;
                }
                continue;
            }
            if t.op == O_STORE {
                if derived.contains(&t.b) {
                    return false;
                }
                continue;
            }
            if t.op == O_MEMSET {
                if derived.contains(&t.b) || derived.contains(&t.c) {
                    return false;
                }
                continue;
            }
            let f = op_form(t.op);
            if lv::operand_a(f) && derived.contains(&t.a) {
                return false;
            }
            if lv::operand_b(f) && derived.contains(&t.b) {
                return false;
            }
            if lv::operand_c(f) && derived.contains(&t.c) {
                return false;
            }
            if f == F_CALL || f == F_CALLIND {
                for q in 0..t.aux as u32 {
                    if derived.contains(&b.pool[(t.c + q) as usize]) {
                        return false;
                    }
                }
            } else if f == F_VOP || f == F_ASM {
                for q in 0..t.b {
                    if derived.contains(&b.pool[(t.a + q) as usize]) {
                        return false;
                    }
                }
            } else if f == F_JMP {
                for q in 0..b.edge_nargs(t.a) {
                    if derived.contains(&b.edge_arg(t.a, q)) {
                        return false;
                    }
                }
            } else if f == F_BR {
                for q in 0..b.edge_nargs(t.b) {
                    if derived.contains(&b.edge_arg(t.b, q)) {
                        return false;
                    }
                }
                for q in 0..b.edge_nargs(t.c) {
                    if derived.contains(&b.edge_arg(t.c, q)) {
                        return false;
                    }
                }
            } else if f == F_SWITCH {
                for s in 0..t.aux as u32 + 1 {
                    let e0 = b.pool[(t.c + s) as usize];
                    for q in 0..b.edge_nargs(e0) {
                        if derived.contains(&b.edge_arg(e0, q)) {
                            return false;
                        }
                    }
                }
            }
        }
    }
    return true;
}

const fn cond_ge_zero(b: &Body, c: Value, v: Value, depth: u32) bool {
    if depth == 0 || c == VNONE || (c & (VPARAM | VFLAG)) != 0 {
        return false;
    }
    let ci = b.insts[c as usize];
    if ci.op == O_AND {
        return cond_ge_zero(b, ci.a, v, depth - 1) || cond_ge_zero(b, ci.b, v, depth - 1);
    }
    if ci.op != O_ICMP {
        return false;
    }
    let w = type_bits(b.type_of(ci.a), 8);
    if ci.a == v && is_const(b, ci.b) {
        let k = sign_extend(raw_const(b, ci.b), w);
        return ci.aux == C_SGE && k >= 0 || ci.aux == C_SGT && k >= -1 || ci.aux == C_EQ && k >= 0;
    }
    if ci.b == v && is_const(b, ci.a) {
        let k = sign_extend(raw_const(b, ci.a), w);
        return ci.aux == C_SLE && k >= 0 || ci.aux == C_SLT && k >= -1 || ci.aux == C_EQ && k >= 0;
    }
    return false;
}

pub(module) const fn entry_param_idx(b: &Body, v: Value) u32 {
    if v == VNONE || b.blocks.len() == 0 {
        return NONE;
    }
    return param_in_block(b.blocks[0], v);
}

pub(module) const fn view_len_ubound(b: &Body, v: Value) u64 {
    if b.refs.len() == 0 || v == VNONE || (v & (VPARAM | VFLAG)) != 0 || b.blocks.len() == 0 || v as usize >= b.insts.len() {
        return u64::MAX;
    }
    let t = b.insts[v as usize];
    if t.op != O_LOAD || (t.aux & MEM_VOLATILE) != 0 || !(t.ty == T_I64 && t.c == 8 || t.ty == T_I32 && t.c == 4) {
        return u64::MAX;
    }
    let pk = entry_param_idx(b, t.a);
    if pk == NONE || pk as usize >= b.refs.len() {
        return u64::MAX;
    }
    let rf = b.refs[pk as usize];
    if (rf & REF_INNER) == 0 || (rf & REF_BYTES) == 0 {
        return u64::MAX;
    }
    return (mask_of(type_bits(t.ty, 8)) >> 1) / (rf & REF_BYTES) as u64;
}

pub(module) const fn entry_field_of(b: &Body, v: Value) (bool, u32, u32, u8) {
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || b.blocks.len() == 0 || v as usize >= b.insts.len() {
        return false, 0, 0, T_NONE;
    }
    let t = b.insts[v as usize];
    if t.op != O_LOAD || (t.aux & MEM_VOLATILE) != 0 || t.ty == T_I128 || !is_int(t.ty) && t.ty != T_PTR {
        return false, 0, 0, T_NONE;
    }
    let pk = entry_param_idx(b, t.a);
    if pk == NONE {
        return false, 0, 0, T_NONE;
    }
    if pk as usize < b.refs.len() && (b.refs[pk as usize] & REF_READONLY) != 0 && (b.refs[pk as usize] & REF_INNER) == 0 {
        return true, pk, t.c, t.ty;
    }
    let b0 = b.blocks[0];
    if v >= b0.start && v < b0.start + b0.len {
        for j in b0.start..v {
            if writes_memory(b.insts[j as usize]) {
                return false, 0, 0, T_NONE;
            }
        }
        return true, pk, t.c, t.ty;
    }
    return false, 0, 0, T_NONE;
}

pub(module) const fn assumed_rel_holds(b: &Body, p: u32, v1: Value, v2: Value, signed: bool, need_strict: bool) bool {
    if v1 == VNONE || v2 == VNONE || v1 == v2 {
        return !need_strict && v1 != VNONE && v1 == v2;
    }
    let p1 = entry_param_idx(b, v1);
    let p2 = entry_param_idx(b, v2);
    if p1 != NONE && p2 != NONE && b.rels.len() != 0 {
        for r in 0..b.rels.len() {
            let rec = b.rels[r];
            let k1 = (rec >> 36 & 0xFFFFFF) as u32;
            let k2 = (rec >> 12 & 0xFFFFFF) as u32;
            let sg = (rec >> 8 & 1) != 0;
            let op = rec & 0xFF;
            if k1 == p1 && k2 == p2 {
                if !need_strict && op == REL_EQ {
                    return true;
                }
                let ok_op = op == REL_LT || !need_strict && op == REL_LE;
                if ok_op && (sg == signed || !signed && sg && assumed_ge_zero(b, p, v1)) {
                    return true;
                }
            } else if k1 == p2 && k2 == p1 && !need_strict && op == REL_EQ {
                return true;
            }
        }
    }
    if b.field_rels.len() != 0 {
        let (ef1, fk1, off1, mty1) = if p1 == NONE {
            entry_field_of(b, v1)
        } else {
            (false, p1, 0u32, b.type_of(v1))
        };
        let (ef2, fk2, off2, mty2) = if p2 == NONE {
            entry_field_of(b, v2)
        } else {
            (false, p2, 0u32, b.type_of(v2))
        };
        if !(p1 == NONE && !ef1 || p2 == NONE && !ef2 || mty1 != mty2 || mty1 == T_NONE) {
            for x in 0..b.field_rels.len() / 2 {
                let w0 = b.field_rels[2 * x];
                let w1 = b.field_rels[2 * x + 1];
                if (w0 >> 9 & 0x7F) as u8 != mty1 {
                    continue;
                }
                let rf1 = (w0 & FREL_IS_FIELD) != 0;
                let rf2 = (w1 & FREL_IS_FIELD) != 0;
                let rk1 = (w0 >> FREL_K_SHIFT & FREL_K_MASK) as u32;
                let rk2 = (w1 >> FREL_K_SHIFT & FREL_K_MASK) as u32;
                let ro1 = (w0 >> FREL_OFF_SHIFT & FREL_OFF_MASK) as u32;
                let ro2 = (w1 >> FREL_OFF_SHIFT & FREL_OFF_MASK) as u32;
                let sg = (w0 >> 8 & 1) != 0;
                let op = w0 & 0xFF;
                let m_fwd = rf1 == ef1 && rk1 == fk1 && (!rf1 || ro1 == off1) && rf2 == ef2 && rk2 == fk2 && (!rf2 || ro2 == off2);
                if m_fwd {
                    if !need_strict && op == REL_EQ {
                        return true;
                    }
                    let ok_op = op == REL_LT || !need_strict && op == REL_LE;
                    if ok_op && (sg == signed || !signed && sg && assumed_ge_zero(b, p, v1)) {
                        return true;
                    }
                } else if !need_strict && op == REL_EQ {
                    let m_rev = rf1 == ef2 && rk1 == fk2 && (!rf1 || ro1 == off2) && rf2 == ef1 && rk2 == fk1 && (!rf2 || ro2 == off1);
                    if m_rev {
                        return true;
                    }
                }
            }
        }
    }
    for pass in 0..2u32 {
        let blk = if pass == 0 {
            0u32
        } else if p != NONE && p != 0 && p as usize < b.blocks.len() {
            p
        } else {
            continue;
        };
        if blk as usize >= b.blocks.len() {
            continue;
        }
        let bk = b.blocks[blk as usize];
        for ii in bk.start..bk.start + bk.len {
            let at = b.insts[ii as usize];
            if at.op != O_ASSUME || at.aux != AK_COND || at.a == VNONE || (at.a & (VPARAM | VFLAG)) != 0 {
                continue;
            }
            let cmp = b.insts[at.a as usize];
            if cmp.op != O_ICMP {
                continue;
            }
            if cmp.a == v1 && cmp.b == v2 {
                if !need_strict && cmp.aux == C_EQ {
                    return true;
                }
                let ok_u = cmp.aux == C_ULT || !need_strict && cmp.aux == C_ULE;
                let ok_s = cmp.aux == C_SLT || !need_strict && cmp.aux == C_SLE;
                if !signed && ok_u || signed && ok_s || !signed && ok_s && assumed_ge_zero(b, p, v1) {
                    return true;
                }
            } else if cmp.a == v2 && cmp.b == v1 {
                if !need_strict && cmp.aux == C_EQ {
                    return true;
                }
                let ok_u = cmp.aux == C_UGT || !need_strict && cmp.aux == C_UGE;
                let ok_s = cmp.aux == C_SGT || !need_strict && cmp.aux == C_SGE;
                if !signed && ok_u || signed && ok_s || !signed && ok_s && assumed_ge_zero(b, p, v1) {
                    return true;
                }
            }
        }
    }
    if !signed {
        let ub1 = LoopOpt::value_ubound(b, p, v1, 3);
        if ub1 != u64::MAX {
            let lb2 = LoopOpt::value_lbound(b, p, v2);
            if need_strict && ub1 < lb2 || !need_strict && ub1 <= lb2 {
                return true;
            }
        }
    }
    return false;
}

pub(module) const fn assumed_ge_zero(b: &Body, p: u32, v: Value) bool {
    if v == VNONE {
        return false;
    }
    let pk = entry_param_idx(b, v);
    if pk != NONE {
        let idx = pk as u64;
        let mut k: usize = 0;
        while k + 2 < b.ranges.len() {
            let hdr = b.ranges[k];
            if hdr >> 1 == idx && (hdr & 1) != 0 && b.ranges[k + 1] as i64 >= 0 {
                return true;
            }
            k += 3;
        }
    } else if b.field_ranges.len() != 0 {
        let (ok, fpk, off, mty) = entry_field_of(b, v);
        if ok && mty != T_PTR {
            let want = fpk as u64 << 40 | off as u64 << 8 | mty as u64 << 1 | 1;
            for x in 0..b.field_ranges.len() / 3 {
                if b.field_ranges[3 * x] == want && b.field_ranges[3 * x + 1] as i64 >= 0 {
                    return true;
                }
            }
        }
    }
    let blks = [0u32, p];
    for bi in 0..2usize {
        let blk = blks[bi];
        if blk == NONE || bi == 1 && blk == 0 || blk as usize >= b.blocks.len() {
            continue;
        }
        let bk = b.blocks[blk as usize];
        for i in bk.start..bk.start + bk.len {
            let t = b.insts[i as usize];
            if t.op == O_ASSUME && (t.aux & AK_MASK) == AK_COND && cond_ge_zero(b, t.a, v, 8) {
                return true;
            }
        }
    }
    return false;
}

const fn cond_divisible(b: &Body, c: Value, v: Value, d: u64, depth: u32) bool {
    if depth == 0 || c == VNONE || (c & (VPARAM | VFLAG)) != 0 {
        return false;
    }
    let ci = b.insts[c as usize];
    if ci.op == O_AND {
        return cond_divisible(b, ci.a, v, d, depth - 1) || cond_divisible(b, ci.b, v, d, depth - 1);
    }
    if ci.op != O_ICMP || ci.aux != C_EQ {
        return false;
    }
    let expr = if is_const(b, ci.b) && raw_const(b, ci.b) == 0 {
        ci.a
    } else if is_const(b, ci.a) && raw_const(b, ci.a) == 0 {
        ci.b
    } else {
        return false;
    };
    if expr == VNONE || (expr & (VPARAM | VFLAG)) != 0 {
        return false;
    }
    let ei = b.insts[expr as usize];
    if (ei.op == O_UREM || ei.op == O_SREM) && ei.a == v && is_const(b, ei.b) {
        let m = raw_const(b, ei.b) & mask_of(type_bits(ei.ty, 8));
        return m > 0 && m % d == 0;
    }
    if ei.op == O_AND && d.is_power_of_two() {
        let (x, k) = if ei.a == v && is_const(b, ei.b) {
            (ei.a, raw_const(b, ei.b) & mask_of(type_bits(ei.ty, 8)))
        } else if ei.b == v && is_const(b, ei.a) {
            (ei.b, raw_const(b, ei.a) & mask_of(type_bits(ei.ty, 8)))
        } else {
            (VNONE, 0u64)
        };
        if x == v && (k & d - 1) == d - 1 {
            return true;
        }
    }
    return false;
}

pub(module) const fn assumed_divisible(b: &Body, p: u32, v: Value, d: u64) bool {
    if d <= 1 {
        return true;
    }
    if v == VNONE {
        return false;
    }
    if is_const(b, v) {
        return (raw_const(b, v) & mask_of(type_bits(b.type_of(v), 8))) % d == 0;
    }
    if (v & (VPARAM | VFLAG)) == 0 {
        let vi = b.insts[v as usize];
        let m = mask_of(type_bits(vi.ty, 8));
        if vi.op == O_MUL && (d.is_power_of_two() || (vi.aux & (ARITH_NUW | ARITH_NSW)) != 0) {
            if is_const(b, vi.b) && (raw_const(b, vi.b) & m) % d == 0 || is_const(b, vi.a) && (raw_const(b, vi.a) & m) % d == 0 {
                return true;
            }
        } else if vi.op == O_SHL && is_const(b, vi.b) {
            let s = raw_const(b, vi.b) & m;
            if s < 63 && (1u64 << s) % d == 0 {
                return true;
            }
        } else if vi.op == O_AND && d.is_power_of_two() {
            if is_const(b, vi.b) && (raw_const(b, vi.b) & d - 1) == 0 || is_const(b, vi.a) && (raw_const(b, vi.a) & d - 1) == 0 {
                return true;
            }
        } else if (vi.op == O_ZEXT || vi.op == O_SEXT && d.is_power_of_two()) && assumed_divisible(b, p, vi.a, d) {
            return true;
        }
    }
    let blks = [0u32, p];
    for bi in 0..2usize {
        let blk = blks[bi];
        if blk == NONE || bi == 1 && blk == 0 || blk as usize >= b.blocks.len() {
            continue;
        }
        let bk = b.blocks[blk as usize];
        for i in bk.start..bk.start + bk.len {
            let t = b.insts[i as usize];
            if t.op == O_ASSUME && (t.aux & AK_MASK) == AK_COND && cond_divisible(b, t.a, v, d, 8) {
                return true;
            }
        }
    }
    return false;
}

const fn cond_trip_bounds(
    b: &Body,
    c: Value,
    init: Value,
    bound: Value,
    init_zero: bool,
    signed: bool,
    bits: u32,
    lo: &mut u64,
    hi: &mut u64,
    depth: u32,
) {
    if depth == 0 || c == VNONE || (c & (VPARAM | VFLAG)) != 0 {
        return;
    }
    let ci = b.insts[c as usize];
    if ci.op == O_AND {
        cond_trip_bounds(b, ci.a, init, bound, init_zero, signed, bits, lo, hi, depth - 1);
        cond_trip_bounds(b, ci.b, init, bound, init_zero, signed, bits, lo, hi, depth - 1);
        return;
    }
    if ci.op != O_ICMP {
        return;
    }
    let m = mask_of(bits);
    let lt_op = ast::pick(signed, C_SLT, C_ULT);
    let gt_op = ast::pick(signed, C_SGT, C_UGT);
    if ci.a == init && ci.b == bound && ci.aux == lt_op || ci.a == bound && ci.b == init && ci.aux == gt_op {
        *lo = lo.max(1);
    }
    if !init_zero {
        return;
    }
    if ci.a == bound && is_const(b, ci.b) {
        let raw = raw_const(b, ci.b) & m;
        if !signed {
            if ci.aux == C_UGE {
                *lo = lo.max(raw);
            } else if ci.aux == C_UGT && raw < u64::MAX {
                *lo = lo.max(raw + 1);
            } else if ci.aux == C_NE && raw == 0 {
                *lo = lo.max(1);
            } else if ci.aux == C_ULE {
                *hi = hi.min(raw);
            } else if ci.aux == C_ULT && raw > 0 {
                *hi = hi.min(raw - 1);
            } else if ci.aux == C_EQ {
                *lo = lo.max(raw);
                *hi = hi.min(raw);
            }
        } else {
            let sv = sign_extend(raw, bits);
            if ci.aux == C_SGE && sv >= 0 {
                *lo = lo.max(sv as u64);
            } else if ci.aux == C_SGT && sv >= 0 && sv < i64::MAX {
                *lo = lo.max((sv + 1) as u64);
            } else if ci.aux == C_SLE && sv >= 0 {
                *hi = hi.min(sv as u64);
            } else if ci.aux == C_SLT && sv > 0 {
                *hi = hi.min((sv - 1) as u64);
            } else if ci.aux == C_EQ && sv >= 0 {
                *lo = lo.max(sv as u64);
                *hi = hi.min(sv as u64);
            }
        }
    } else if ci.b == bound && is_const(b, ci.a) {
        let raw = raw_const(b, ci.a) & m;
        if !signed {
            if ci.aux == C_ULE {
                *lo = lo.max(raw);
            } else if ci.aux == C_ULT && raw < u64::MAX {
                *lo = lo.max(raw + 1);
            } else if ci.aux == C_NE && raw == 0 {
                *lo = lo.max(1);
            } else if ci.aux == C_UGE {
                *hi = hi.min(raw);
            } else if ci.aux == C_UGT && raw > 0 {
                *hi = hi.min(raw - 1);
            } else if ci.aux == C_EQ {
                *lo = lo.max(raw);
                *hi = hi.min(raw);
            }
        } else {
            let sv = sign_extend(raw, bits);
            if ci.aux == C_SLE && sv >= 0 {
                *lo = lo.max(sv as u64);
            } else if ci.aux == C_SLT && sv >= 0 && sv < i64::MAX {
                *lo = lo.max((sv + 1) as u64);
            } else if ci.aux == C_SGE && sv >= 0 {
                *hi = hi.min(sv as u64);
            } else if ci.aux == C_SGT && sv > 0 {
                *hi = hi.min((sv - 1) as u64);
            } else if ci.aux == C_EQ && sv >= 0 {
                *lo = lo.max(sv as u64);
                *hi = hi.min(sv as u64);
            }
        }
    }
}

pub(module) const fn assumed_trip_bounds(b: &Body, p: u32, init: Value, bound: Value, signed: bool, bits: u32) (
    u64,
    u64
) {
    let mut lo: u64 = 0;
    let mut hi: u64 = u64::MAX;
    let m = mask_of(bits);
    let init_zero = is_const(b, init) && (raw_const(b, init) & m) == 0;
    if init_zero {
        let bpk = entry_param_idx(b, bound);
        if bpk != NONE {
            let idx = bpk as u64;
            let mut k: usize = 0;
            while k + 2 < b.ranges.len() {
                let hdr = b.ranges[k];
                if hdr >> 1 == idx {
                    let rlo = b.ranges[k + 1];
                    let rhi = b.ranges[k + 2];
                    if (hdr & 1) != 0 {
                        let slo = rlo as i64;
                        let shi = rhi as i64;
                        if slo >= 0 {
                            lo = lo.max(slo as u64);
                        }
                        if shi >= 0 {
                            hi = hi.min(shi as u64);
                        }
                    } else {
                        lo = lo.max(rlo);
                        hi = hi.min(rhi);
                    }
                }
                k += 3;
            }
        } else {
            if b.refs.len() != 0 {
                let vu = view_len_ubound(b, bound);
                if vu != u64::MAX {
                    hi = hi.min(vu);
                }
            }
            if b.field_ranges.len() != 0 {
                let (ok, fpk, off, mty) = entry_field_of(b, bound);
                if ok && mty != T_PTR {
                    let want_base = fpk as u64 << 40 | off as u64 << 8 | mty as u64 << 1;
                    for x in 0..b.field_ranges.len() / 3 {
                        let hdr = b.field_ranges[3 * x];
                        if (hdr & ~1u64) == want_base {
                            let rlo = b.field_ranges[3 * x + 1];
                            let rhi = b.field_ranges[3 * x + 2];
                            if (hdr & 1) != 0 {
                                let slo = rlo as i64;
                                let shi = rhi as i64;
                                if slo >= 0 {
                                    lo = lo.max(slo as u64);
                                }
                                if shi >= 0 {
                                    hi = hi.min(shi as u64);
                                }
                            } else {
                                lo = lo.max(rlo);
                                hi = hi.min(rhi);
                            }
                        }
                    }
                }
            }
        }
    } else if assumed_rel_holds(b, p, init, bound, signed, true) {
        lo = lo.max(1);
    }
    let blks = [0u32, p];
    for bi in 0..2usize {
        let blk = blks[bi];
        if blk == NONE || bi == 1 && blk == 0 || blk as usize >= b.blocks.len() {
            continue;
        }
        let bk = b.blocks[blk as usize];
        for i in bk.start..bk.start + bk.len {
            let t = b.insts[i as usize];
            if t.op == O_ASSUME && (t.aux & AK_MASK) == AK_COND {
                cond_trip_bounds(b, t.a, init, bound, init_zero, signed, bits, &mut lo, &mut hi, 8);
            }
        }
    }
    return (lo, hi);
}

pub(module) const fn assumed_float_flags(b: &Body, p: u32, u: u32, v: Value) u16 {
    if v == VNONE {
        return 0;
    }
    let mut fl: u16 = 0;
    if (v & (VPARAM | VFLAG)) == 0 {
        let t = b.insts[v as usize];
        if t.op == O_FCONST {
            let bits = t.a as u64 | t.b as u64 << 32;
            if t.ty == T_F32 {
                let b32 = bits as u32;
                let exp = b32 >> 23 & 0xFF;
                let mant = b32 & 0x7FFFFF;
                if !(exp == 0xFF && mant != 0) {
                    fl |= AF_NONNAN;
                    if exp != 0xFF {
                        fl |= AF_FINITE;
                    }
                    if b32 >> 31 == 0 {
                        fl |= AF_NONNEG | AF_NO_NEG0;
                    } else if b32 != 0x80000000 {
                        fl |= AF_NO_NEG0;
                    }
                }
            } else if t.ty == T_F64 {
                let exp = bits >> 52 & 0x7FF;
                let mant = bits & 0xFFFFFFFFFFFFF;
                if !(exp == 0x7FF && mant != 0) {
                    fl |= AF_NONNAN;
                    if exp != 0x7FF {
                        fl |= AF_FINITE;
                    }
                    if bits >> 63 == 0 {
                        fl |= AF_NONNEG | AF_NO_NEG0;
                    } else if bits != 0x8000000000000000 {
                        fl |= AF_NO_NEG0;
                    }
                }
            }
        }
    }
    let blks = [0u32, p, u];
    for bi in 0..3usize {
        let blk = blks[bi];
        if blk == NONE || blk as usize >= b.blocks.len() {
            continue;
        }
        let bk = b.blocks[blk as usize];
        for i in bk.start..bk.start + bk.len {
            let t = b.insts[i as usize];
            if t.op == O_ASSUME && (t.aux & AK_MASK) == AK_FLOAT && t.a == v {
                fl |= t.aux & ~AK_MASK;
            }
        }
    }
    return fl;
}

const fn as_ptr_base(b: &Body, v: Value, base: Value) bool {
    if v == base {
        return true;
    }
    if v != VNONE && (v & (VPARAM | VFLAG)) == 0 {
        let t = b.insts[v as usize];
        if (t.op == O_PTRTOINT || t.op == O_BITCAST) && t.a == base {
            return true;
        }
    }
    return false;
}

const fn ptr_end_covers(b: &Body, end: Value, base: Value, lim: Value, scale: u32) bool {
    if end == VNONE || (end & (VPARAM | VFLAG)) != 0 {
        return false;
    }
    let t = b.insts[end as usize];
    if t.op == O_PTRTOINT || t.op == O_BITCAST {
        return ptr_end_covers(b, t.a, base, lim, scale);
    }
    if t.op == O_PTRADD && t.a == base && t.b == lim && t.c == 0 && scale_of(t) >= scale {
        return true;
    }
    if t.op == O_ADD {
        let (p_side, off_side) = if as_ptr_base(b, t.a, base) {
            (t.a, t.b)
        } else if as_ptr_base(b, t.b, base) {
            (t.b, t.a)
        } else {
            (VNONE, VNONE)
        };
        if p_side != VNONE {
            if off_side == lim && scale == 1 {
                return true;
            }
            if off_side != VNONE && (off_side & (VPARAM | VFLAG)) == 0 {
                let oi = b.insts[off_side as usize];
                if oi.op == O_MUL && (oi.a == lim && is_const(b, oi.b) && raw_const(b, oi.b) >= scale as u64 || oi.b == lim && is_const(
                    b,
                    oi.a,
                ) && raw_const(b, oi.a) >= scale as u64) {
                    return true;
                }
                if oi.op == O_SHL && oi.a == lim && is_const(b, oi.b) {
                    let s = raw_const(b, oi.b);
                    if s < 63 && 1u64 << s >= scale as u64 {
                        return true;
                    }
                }
            }
        }
    }
    return false;
}

const fn cond_end_le_base(b: &Body, cmp: Value, base1: Value, base2: Value, lim: Value, scale1: u32) bool {
    if cmp == VNONE || (cmp & (VPARAM | VFLAG)) != 0 {
        return false;
    }
    let ci = b.insts[cmp as usize];
    if ci.op != O_ICMP {
        return false;
    }
    if (ci.aux == C_ULE || ci.aux == C_ULT) && ptr_end_covers(b, ci.a, base1, lim, scale1) && as_ptr_base(
        b,
        ci.b,
        base2,
    ) {
        return true;
    }
    if (ci.aux == C_UGE || ci.aux == C_UGT) && as_ptr_base(b, ci.a, base2) && ptr_end_covers(
        b,
        ci.b,
        base1,
        lim,
        scale1,
    ) {
        return true;
    }
    return false;
}

const fn cond_apart_bases(
    b: &Body,
    c: Value,
    base1: Value,
    base2: Value,
    lim: Value,
    scale1: u32,
    scale2: u32,
    depth: u32,
) bool {
    if depth == 0 || c == VNONE || (c & (VPARAM | VFLAG)) != 0 {
        return false;
    }
    let ci = b.insts[c as usize];
    if ci.op == O_AND {
        return cond_apart_bases(b, ci.a, base1, base2, lim, scale1, scale2, depth - 1) || cond_apart_bases(
            b,
            ci.b,
            base1,
            base2,
            lim,
            scale1,
            scale2,
            depth - 1,
        );
    }
    if cond_end_le_base(b, c, base1, base2, lim, scale1) || cond_end_le_base(b, c, base2, base1, lim, scale2) {
        return true;
    }
    if ci.op == O_OR {
        let ab = cond_end_le_base(b, ci.a, base1, base2, lim, scale1) && cond_end_le_base(
            b,
            ci.b,
            base2,
            base1,
            lim,
            scale2,
        );
        let ba = cond_end_le_base(b, ci.a, base2, base1, lim, scale2) && cond_end_le_base(
            b,
            ci.b,
            base1,
            base2,
            lim,
            scale1,
        );
        return ab || ba;
    }
    return false;
}

pub(module) const fn assumed_apart_bases(
    b: &Body,
    p: u32,
    base1: Value,
    base2: Value,
    lim: Value,
    scale1: u32,
    scale2: u32,
) bool {
    let blks = [0u32, p];
    for bi in 0..2usize {
        let blk = blks[bi];
        if blk == NONE || bi == 1 && blk == 0 || blk as usize >= b.blocks.len() {
            continue;
        }
        let bk = b.blocks[blk as usize];
        for i in bk.start..bk.start + bk.len {
            let t = b.insts[i as usize];
            if t.op == O_ASSUME && (t.aux & AK_MASK) == AK_COND && cond_apart_bases(
                b,
                t.a,
                base1,
                base2,
                lim,
                scale1,
                scale2,
                8,
            ) {
                return true;
            }
        }
    }
    return false;
}

pub(module) const fn mem_op(op: u8) bool {
    return op == O_LOAD || op == O_STORE;
}

pub(module) const fn lane_extreme(t: Inst) bool {
    let code = (t.aux & VOP_CODE) as u32;
    return t.op == O_VOP && t.b == 2 && is_vec(t.ty) && (code == core::OP_SIMD + core::SIMD_MIN as u32 || code == core::OP_SIMD + core::SIMD_MAX as u32);
}

pub(module) const fn down_by_one(b: &Body, t: Inst, q: Value) bool {
    if t.op == O_SUB {
        return t.a == q && is_const(b, t.b) && raw_const(b, t.b) == 1;
    }
    if t.op != O_ADD {
        return false;
    }
    let m = mask_of(type_bits(t.ty, 8));
    return t.a == q && is_const(b, t.b) && (raw_const(b, t.b) & m) == m || t.b == q && is_const(b, t.a) && (raw_const(
        b,
        t.a,
    ) & m) == m;
}

pub(module) const fn zero_lanes(b: &Body, v: Value, depth: u32) bool {
    if (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
        return false;
    }
    let t = b.insts[v as usize];
    if t.op == O_VOP {
        let c = (t.aux & VOP_CODE) as u32;
        return t.b == 3 && c == core::OP_SIMD + core::SIMD_LOAD_MASKED_PTR as u32 && zero_vec(
            b,
            b.pool[(t.a + 2) as usize],
        );
    }
    if depth == 0 || !is_vec(t.ty) {
        return false;
    }
    if t.op == O_MUL || t.op == O_AND {
        return zero_lanes(b, t.a, depth - 1) || zero_lanes(b, t.b, depth - 1);
    }
    if t.op == O_ADD || t.op == O_SUB || t.op == O_OR || t.op == O_XOR {
        return zero_lanes(b, t.a, depth - 1) && zero_lanes(b, t.b, depth - 1);
    }
    return (t.op == O_ZEXT || t.op == O_SEXT || t.op == O_TRUNC || t.op == O_SHL || t.op == O_LSHR || t.op == O_ASHR) && zero_lanes(
        b,
        t.a,
        depth - 1,
    );
}

pub(module) const fn cmp_code(t: Inst) u16 {
    if t.op != O_ICMP && t.op != O_FCMP {
        return NONE16;
    }
    let c = t.aux;
    let (k, sg) = if c == C_EQ || c == C_OEQ && t.op == O_FCMP {
        (core::SIMD_CMP_EQ, false)
    } else if c == C_NE && t.op == O_ICMP || (c == C_UNE || c == C_UNO && t.a == t.b) && t.op == O_FCMP {
        (core::SIMD_CMP_NE, false)
    } else if c == C_SLT || c == C_ULT || c == C_OLT && t.op == O_FCMP {
        (core::SIMD_CMP_LT, c == C_SLT)
    } else if c == C_SLE || c == C_ULE || c == C_OLE && t.op == O_FCMP {
        (core::SIMD_CMP_LE, c == C_SLE)
    } else if c == C_SGT || c == C_UGT || c == C_OGT && t.op == O_FCMP {
        (core::SIMD_CMP_GT, c == C_SGT)
    } else if c == C_SGE || c == C_UGE || c == C_OGE && t.op == O_FCMP {
        (core::SIMD_CMP_GE, c == C_SGE)
    } else {
        return NONE16;
    };
    return (core::OP_SIMD + k as u32) as u16 | ast::pick(sg, VOP_SIGNED, 0);
}

pub(module) const fn fix_branch(b: &mut Body, k: u32, side: u8) {
    let bk = b.blocks[k as usize];
    let i = (bk.start + bk.len - 1) as usize;
    let t = b.insts[i];
    let e = ast::pick(side == 0, t.b, t.c);
    b.insts[i] = Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e, b: 0, c: 0 };
}

pub(module) const fn cold(b: &Body, k: u32) bool {
    let mut x = k;
    for _ in 0..COLD_HOPS {
        let t = term(b, x);
        let bx = b.blocks[x as usize];
        if (bx.flags & BLOCK_COLD) != 0 || t.op == O_PANIC || t.op == O_UNREACHABLE {
            return true;
        }
        if t.op != O_JMP || bx.param_len != 0 || b.edge_nargs(t.a) != 0 {
            return false;
        }
        for i in bx.start..bx.start + bx.len - 1 {
            let op = b.insts[i as usize].op;
            if op != O_LOAD && op != O_STORE {
                return false;
            }
        }
        x = b.edge_target(t.a);
    }
    return false;
}

pub(module) const fn mul_split(k: u64) (u32, u32, u8) {
    if k == 0 {
        return 0, 0, 0;
    }
    let q = k.trailing_zeros() as u32;
    if k.count_ones() == 1 {
        return q, 0, 1;
    }
    if k.count_ones() == 2 {
        return 63 - k.leading_zeros() as u32, q, 2;
    }
    let m = k.wrapping_add(1u64 << q as u64);
    if m != 0 && m.count_ones() == 1 {
        return m.trailing_zeros() as u32, q, 3;
    }
    return 0, 0, 0;
}

pub(module) const fn vconv_ok(op: u8, from: u8, to: u8, ptr: u32, vmax: u32) bool {
    let fb = type_bytes(from, ptr);
    let tb = type_bytes(to, ptr);
    let fi = is_int(from);
    let ti = is_int(to);
    return (op == O_SEXT || op == O_ZEXT) && fi && ti && (tb == 2 * fb || tb == 4 * fb || tb == 8 * fb) || op == O_TRUNC && fi && ti && (fb == 2 * tb || fb == 4 * tb || fb == 8 * tb) || (op == O_SITOFP || op == O_UITOFP) && fi && is_float(
        to,
    ) && (fb == tb || tb == 2 * fb || tb == 4 * fb || tb == 8 * fb || from == T_I64 && to == T_F32 && vmax == 64) || (op == O_FPTOSI || op == O_FPTOUI) && is_float(
        from,
    ) && ti && (fb >= tb || from == T_F32 && tb == 8) || op == O_FPEXT && from == T_F32 && to == T_F64 || op == O_FPTRUNC && from == T_F64 && to == T_F32;
}

const fn slice_len(b: &Body, pl: Inst, v: Value, ptr: u32) bool {
    if (v & (VPARAM | VFLAG)) != 0 {
        return false;
    }
    let nl = b.insts[v as usize];
    return pl.op == O_LOAD && nl.op == O_LOAD && pl.a == nl.a && (pl.aux & MEM_VOLATILE) == 0 && (nl.c as i32) as i64 == (pl.c as i32) as i64 + ptr as i64 && is_int(
        nl.ty,
    ) && type_bytes(nl.ty, ptr) == ptr;
}

pub(module) fn min_of_len(b: &Body, v: Value, pl: Inst, ptr: u32, depth: u32) bool {
    if slice_len(b, pl, v, ptr) {
        return true;
    }
    if depth == 0 || (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
        return false;
    }
    let s = b.insts[v as usize];
    if s.op != O_SELECT || (s.a & (VPARAM | VFLAG)) != 0 {
        return false;
    }
    let c = b.insts[s.a as usize];
    return c.op == O_ICMP && ((c.aux == C_ULT || c.aux == C_ULE) && c.a == s.b && c.b == s.c || (c.aux == C_UGT || c.aux == C_UGE) && c.a == s.c && c.b == s.b) && (min_of_len(
        b,
        s.b,
        pl,
        ptr,
        depth - 1,
    ) || min_of_len(b, s.c, pl, ptr, depth - 1));
}

pub(module) const fn same_lane(b: &Body, v: Value, x: Value, k: u64, top: u64) bool {
    return if x != VNONE {
        v == x
    } else {
        is_const(b, v) && (raw_const(b, v) & top) == k
    };
}

pub(module) const fn mod_k(b: &Body, t: Inst) u32 {
    if t.b == VNONE || !is_const(b, t.b) {
        return 0;
    }
    let c = raw_const(b, t.b);
    let k = if t.op == O_UREM {
        c
    } else if t.op == O_AND && c < 0x7FFFFFFF && (c & c + 1) == 0 {
        c + 1
    } else {
        0
    };
    return ast::pick(k >= 2 && k <= 0x80000000, k as u32, 0u32);
}

pub(module) const fn gcd(a: u32, b: u32) u32 {
    let (mut x, mut y) = (a, b);
    while y != 0 {
        let r = x % y;
        x = y;
        y = r;
    }
    return x;
}

pub(module) const fn count_unit(b: &Body, v: Value, bits: u32) i32 {
    let k = int_bits(b, v);
    if k.is_none() {
        return 2;
    }
    let x = trunc_bits(k.unwrap(), bits);
    return if x == 0 {
        0
    } else if x == 1 {
        1
    } else if x == mask_of(bits) {
        -1
    } else {
        2
    };
}

pub(module) const fn count_link(b: &Body, v: Value) (Value, Value, bool, bool, i32) {
    let t = b.insts[v as usize];
    if t.op != O_SELECT {
        return (ast::pick(t.op == O_ZEXT || t.op == O_SEXT, t.a, v), VNONE, false, false, 1);
    }
    let bits = type_bits(t.ty, 8);
    let (ub, uc) = (count_unit(b, t.b, bits), count_unit(b, t.c, bits));
    if ub != 2 && uc != 2 {
        return (ast::pick(ub == 0 != (uc == 0), t.a, VNONE), VNONE, ub == 0, false, ub + uc);
    }
    if ub == 2 && uc == 2 {
        return (VNONE, VNONE, false, false, 0);
    }
    let k = ast::pick(ub != 2, ub, uc);
    return (t.a, ast::pick(ub != 2, t.c, t.b), ub != 2 == (k == 0), k != 0, k);
}

pub(module) const fn lane_cap(cap: u64, vt: u8, ct: u8) u64 {
    let m = mask_of(type_bits(lane_type(vt), 8));
    return ast::pick(type_bits(lane_type(vt), 8) < type_bits(ct, 8) && (cap == 0 || m < cap), m, cap);
}

pub(package) const fn sumw_bit(n: u32, a: u32) u16 {
    return 1u16 << (n.trailing_zeros() * 4 + a.trailing_zeros()) as u16;
}

pub(module) fn vpush(b: &mut Body, t: Inst, l: u32) Value {
    let v = b.insts.len() as u32;
    b.insts.push(t);
    b.locs.push(l);
    return v;
}

pub(module) const fn least_of_two(b: &Body, v: Value) bool {
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || b.insts[v as usize].op != O_SELECT {
        return false;
    }
    let t = b.insts[v as usize];
    if t.a == VNONE || (t.a & (VPARAM | VFLAG)) != 0 || b.insts[t.a as usize].op != O_ICMP {
        return false;
    }
    let c = b.insts[t.a as usize];
    return c.a == t.b && c.b == t.c || c.a == t.c && c.b == t.b;
}

pub(module) fn cap_const(b: &Body, ptr: u32, v: Value, depth: u32) u64 {
    let m = mask_of(type_bits(b.type_of(v), ptr));
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || depth == 0 {
        return m;
    }
    let t = b.insts[v as usize];
    if is_vec(t.ty) || t.ty == T_I128 {
        return m;
    }
    if is_const(b, v) {
        return raw_const(b, v) & m;
    }
    if t.op == O_AND {
        return cap_const(b, ptr, t.a, depth - 1).min(cap_const(b, ptr, t.b, depth - 1));
    }
    if t.op == O_OR {
        let u = cap_const(b, ptr, t.a, depth - 1).max(cap_const(b, ptr, t.b, depth - 1));
        return mask_of(64 - u.leading_zeros() as u32) & m;
    }
    if t.op == O_UREM {
        return cap_const(b, ptr, t.b, depth - 1).max(1) - 1;
    }
    if t.op == O_ADD {
        let ca = cap_const(b, ptr, t.a, depth - 1);
        let cb = cap_const(b, ptr, t.b, depth - 1);
        if ca <= m && cb <= m - ca {
            return ca + cb;
        }
        return m;
    }
    if t.op == O_SHL && is_const(b, t.b) && (raw_const(b, t.b) & m) < type_bits(t.ty, ptr) as u64 {
        let sh = raw_const(b, t.b) & m;
        let ca = cap_const(b, ptr, t.a, depth - 1);
        if ca <= m >> sh {
            return ca << sh;
        }
        return m;
    }
    if t.op == O_LSHR && is_const(b, t.b) && (raw_const(b, t.b) & m) < type_bits(t.ty, ptr) as u64 {
        return cap_const(b, ptr, t.a, depth - 1) >> (raw_const(b, t.b) & m);
    }
    if t.op == O_ZEXT {
        return cap_const(b, ptr, t.a, depth - 1);
    }
    if t.op == O_TRUNC {
        return cap_const(b, ptr, t.a, depth - 1).min(m);
    }
    if t.op == O_SUB && is_op(b, t.b, O_MUL) {
        let mt = b.insts[t.b as usize];
        for side in 0..2u32 {
            let (q, d) = ast::pick(side == 0, (mt.a, mt.b), (mt.b, mt.a));
            if is_const(b, d) && exact_quotient(b, ptr, q, t.a, raw_const(b, d) & m) {
                return (raw_const(b, d) & m) - 1;
            }
        }
    }
    return m;
}

const fn exact_quotient(b: &Body, ptr: u32, q: Value, n: Value, d: u64) bool {
    if d < 2 || q == VNONE || (q & (VPARAM | VFLAG)) != 0 || is_vec(b.insts[q as usize].ty) {
        return false;
    }
    let w = type_bits(b.insts[q as usize].ty, ptr);
    if w > 64 {
        return false;
    }
    let one: u128 = 1;
    let mut m: u128 = 0;
    let mut s: u64 = 128;
    let (mut x, mut sh) = (q, 0u64);
    if is_op(b, q, O_LSHR) && is_const(b, b.insts[q as usize].b) {
        x = b.insts[q as usize].a;
        sh = raw_const(b, b.insts[q as usize].b) & mask_of(w);
    }
    let k0 = high_of(b, ptr, x, n);
    if k0.is_some() {
        m = k0.unwrap();
        s = sh;
    } else if is_op(b, x, O_ADD) {
        let t = b.insts[x as usize];
        for side in 0..2u32 {
            let (half, h) = ast::pick(side == 0, (t.a, t.b), (t.b, t.a));
            let k = high_of(b, ptr, h, n);
            if k.is_some() && is_op(b, half, O_LSHR) && is_const(b, b.insts[half as usize].b) && (raw_const(
                b,
                b.insts[half as usize].b,
            ) & mask_of(w)) == 1 && is_op(b, b.insts[half as usize].a, O_SUB) && b.insts[b.insts[half as usize].a as usize].a == n && b.insts[b.insts[half as usize].a as usize].b == h {
                m = (one << w as usize) + k.unwrap();
                s = sh + 1;
            }
        }
    } else if w == 32 && is_op(b, q, O_TRUNC) && is_op(b, b.insts[q as usize].a, O_LSHR) {
        let r = b.insts[b.insts[q as usize].a as usize];
        let p = r.a;
        if is_const(b, r.b) && is_op(b, p, O_MUL) && b.type_of(p) == T_I64 {
            let pt = b.insts[p as usize];
            for side in 0..2u32 {
                let (e, k) = ast::pick(side == 0, (pt.a, pt.b), (pt.b, pt.a));
                if is_op(b, e, O_ZEXT) && b.insts[e as usize].a == n && is_const(b, k) && raw_const(b, k) < 1u64 << 32 && raw_const(
                    b,
                    r.b,
                ) >= 32 && raw_const(b, r.b) < 64 {
                    m = raw_const(b, k);
                    s = raw_const(b, r.b) - 32;
                }
            }
        }
    }
    if s >= 64 || w as u64 + s >= 127 {
        return false;
    }
    let p = one << (w as u64 + s) as usize;
    if d >= 1u64 << 63 || m >= one << 65 {
        return false;
    }
    let md = m * d;
    return md >= p && md - p <= one << s as usize;
}

const fn high_of(b: &Body, ptr: u32, h: Value, n: Value) Option<u64> {
    if !is_op(b, h, O_MULHU) || b.insts[h as usize].a != n || !is_const(b, b.insts[h as usize].b) {
        return None;
    }
    return Some(raw_const(b, b.insts[h as usize].b) & mask_of(type_bits(b.insts[h as usize].ty, ptr)));
}

pub(module) const fn class_at(cl: Classes, i: u32) u8 {
    return if i as usize < cl.acc.len() {
        cl.acc[i as usize]
    } else {
        CL_MANY
    };
}

pub(module) const fn obj_at(cl: Classes, i: u32) u32 {
    return if i as usize < cl.obj.len() {
        cl.obj[i as usize]
    } else {
        NONE
    };
}

pub(module) const fn private_obj(o: u32) bool {
    return o != NONE && (o & OBJ_PRIVATE) != 0;
}

pub(module) const fn slot_root(b: &Body, v0: Value) Value {
    let mut v = v0;
    for _ in 0..b.insts.len() {
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
            return VNONE;
        }
        let t = b.insts[v as usize];
        if t.op == O_SLOTADDR {
            return v;
        }
        if t.op != O_PTRADD {
            return VNONE;
        }
        v = t.a;
    }
    return VNONE;
}

pub(module) const fn slot_holds(b: &Body, t: Inst) bool {
    let a = b.insts[t.a as usize];
    if (a.a & (VPARAM | VFLAG)) != 0 || a.a == VNONE || b.insts[a.a as usize].op != O_SLOTADDR || (a.b & (VPARAM | VFLAG)) != 0 || a.b == VNONE {
        return false;
    }
    let k = mod_k(b, b.insts[a.b as usize]) as i64;
    let off = (t.c as i32) as i64 + (a.c as i32) as i64;
    let size = type_bytes(ast::pick(t.op == O_LOAD, t.ty, T_NONE), 8) as i64;
    return k != 0 && off >= 0 && size != 0 && (k - 1) * scale_of(a) as i64 + off + size <= b.slots[b.insts[a.a as usize].a as usize].size as i64;
}

pub(module) const fn lookup_env(
    b: &Body,
    ptr: u32,
    v: Value,
    env_k: &StaticVector<Value, 96>,
    env_v: &StaticVector<u64, 96>,
) (bool, u64) {
    if is_const(b, v) {
        let ty = b.type_of(v);
        if is_int(ty) && ty != T_I128 {
            return (true, raw_const(b, v) & mask_of(type_bits(ty, ptr)));
        }
        return (false, 0u64);
    }
    for i in 0..env_k.len() {
        if env_k[i] == v {
            return (true, env_v[i]);
        }
    }
    return (false, 0u64);
}

pub(module) const fn eval_inst_env(
    b: &Body,
    ptr: u32,
    t: Inst,
    env_k: &StaticVector<Value, 96>,
    env_v: &StaticVector<u64, 96>,
) (bool, u64) {
    let op = t.op;
    if op >= O_ADD && op <= O_NOT {
        if !is_int(t.ty) || t.ty == T_I128 {
            return (false, 0u64);
        }
        let (oka, va) = lookup_env(b, ptr, t.a, env_k, env_v);
        if !oka {
            return (false, 0u64);
        }
        let mut vb: u64 = 0;
        if op != O_NEG && op != O_NOT {
            let (okb, vb0) = lookup_env(b, ptr, t.b, env_k, env_v);
            if !okb {
                return (false, 0u64);
            }
            vb = vb0;
        }
        let mut out: u64 = 0;
        if le::int_fold(op, t.ty, ptr, va, vb, &mut out) == le::FOLD_OK {
            return (true, out);
        }
        return (false, 0u64);
    }
    if op == O_ZEXT || op == O_SEXT || op == O_TRUNC {
        if !is_int(t.ty) || t.ty == T_I128 {
            return (false, 0u64);
        }
        let st = b.type_of(t.a);
        if !is_int(st) || st == T_I128 {
            return (false, 0u64);
        }
        let (oka, va) = lookup_env(b, ptr, t.a, env_k, env_v);
        if !oka {
            return (false, 0u64);
        }
        let sb = type_bits(st, ptr);
        let db = type_bits(t.ty, ptr);
        let r = if op == O_SEXT {
            sign_extend(va, sb) as u64 & mask_of(db)
        } else if op == O_ZEXT {
            va & mask_of(sb)
        } else {
            va & mask_of(db)
        };
        return (true, r);
    }
    if op == O_ICMP {
        let ot = b.type_of(t.a);
        if !is_int(ot) || ot == T_I128 {
            return (false, 0u64);
        }
        let (oka, va) = lookup_env(b, ptr, t.a, env_k, env_v);
        let (okb, vb) = lookup_env(b, ptr, t.b, env_k, env_v);
        if oka && okb {
            return (true, le::icmp(t.aux, ot, ptr, va, vb) as u64);
        }
        return (false, 0u64);
    }
    if op == O_SELECT {
        if !is_int(t.ty) || t.ty == T_I128 {
            return (false, 0u64);
        }
        let (okc, vc) = lookup_env(b, ptr, t.a, env_k, env_v);
        if !okc {
            return (false, 0u64);
        }
        return lookup_env(b, ptr, ast::pick(vc != 0, t.b, t.c), env_k, env_v);
    }
    return (false, 0u64);
}

pub(module) const fn branch_implies_exit(
    b: &Body,
    ptr: u32,
    cond: Value,
    want_true: bool,
    arg: Value,
    h_exits: u16,
    h_k: u64,
    h_ty: u8,
    env_k: &StaticVector<Value, 96>,
    env_v: &StaticVector<u64, 96>,
) bool {
    if (cond & (VPARAM | VFLAG)) != 0 || cond == VNONE {
        return false;
    }
    let ci = b.insts[cond as usize];
    if ci.op == O_ICMP {
        if b.type_of(ci.a) != h_ty {
            return false;
        }
        let (lim_v, p_op) = if ci.a == arg {
            (ci.b, ci.aux)
        } else if ci.b == arg {
            (ci.a, mirror(ci.aux))
        } else {
            return false;
        };
        let (lok, lim_k) = lookup_env(b, ptr, lim_v, env_k, env_v);
        if !lok {
            return false;
        }
        let p_holds = ast::pick(want_true, p_op, opposite(p_op));
        return cmp_implies(p_holds, lim_k, h_exits, h_k, h_ty, ptr);
    }
    if want_true && ci.op == O_AND || !want_true && ci.op == O_OR {
        return branch_implies_exit(b, ptr, ci.a, want_true, arg, h_exits, h_k, h_ty, env_k, env_v) || branch_implies_exit(
            b,
            ptr,
            ci.b,
            want_true,
            arg,
            h_exits,
            h_k,
            h_ty,
            env_k,
            env_v,
        );
    }
    return false;
}

const fn cmp_implies(p_holds: u16, p_k: u64, h_exits: u16, h_k: u64, ty: u8, ptr: u32) bool {
    let bits = type_bits(ty, ptr);
    let m = mask_of(bits);
    let pk = p_k & m;
    let hk = h_k & m;
    if p_holds == h_exits && pk == hk {
        return true;
    }
    if p_holds == C_EQ {
        return le::icmp(h_exits, ty, ptr, pk, hk);
    }
    let spk = sign_extend(pk, bits);
    let shk = sign_extend(hk, bits);
    if (p_holds == C_SGE || p_holds == C_SGT) && h_exits == C_SGE && spk >= shk {
        return true;
    }
    if p_holds == C_SGT && h_exits == C_SGT && spk >= shk {
        return true;
    }
    if (p_holds == C_SLE || p_holds == C_SLT) && h_exits == C_SLE && spk <= shk {
        return true;
    }
    if p_holds == C_SLT && h_exits == C_SLT && spk <= shk {
        return true;
    }
    if (p_holds == C_UGE || p_holds == C_UGT) && h_exits == C_UGE && pk >= hk {
        return true;
    }
    if p_holds == C_UGT && h_exits == C_UGT && pk >= hk {
        return true;
    }
    if (p_holds == C_ULE || p_holds == C_ULT) && h_exits == C_ULE && pk <= hk {
        return true;
    }
    if p_holds == C_ULT && h_exits == C_ULT && pk <= hk {
        return true;
    }
    return false;
}

pub(module) const fn countdown_safe(c_init: u64, step: u64, bits: u32, n_max: u32, kind: u8) bool {
    if n_max == 0 {
        return true;
    }
    if kind == 0 {
        if c_init == 0 {
            let ctz = step.trailing_zeros() as u32;
            if ctz >= bits {
                return false;
            }
            let shift = bits - ctz;
            if shift >= 64 {
                return true;
            }
            let period = 1u64 << shift as u64;
            return n_max as u64 < period;
        }
        return n_max as u128 * step < c_init;
    }
    let smin = 1u64 << (bits - 1) as u64;
    if c_init >= smin {
        return false;
    }
    let total = n_max as u128 * step;
    if kind == 1 {
        return total < c_init;
    }
    return total <= c_init;
}

pub(module) const fn offset_bound(b: &Body, v: Value) (Value, u64) {
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || b.insts[v as usize].op != O_SELECT {
        return (v, 0u64);
    }
    let t = b.insts[v as usize];
    if t.a == VNONE || (t.a & (VPARAM | VFLAG)) != 0 || t.b == VNONE || (t.b & (VPARAM | VFLAG)) != 0 || !is_const(
        b,
        t.c,
    ) || raw_const(b, t.c) != 0 {
        return (v, 0u64);
    }
    let (ge, d) = (b.insts[t.a as usize], b.insts[t.b as usize]);
    if ge.op != O_ICMP || ge.aux != C_UGE || d.op != O_SUB || d.a != ge.a || !is_const(b, ge.b) || !is_const(b, d.b) {
        return (v, 0u64);
    }
    let top = mask_of(type_bits(t.ty, 8));
    let (c, k) = (raw_const(b, ge.b) & top, raw_const(b, d.b) & top);
    return if k <= c {
        (ge.a, k)
    } else {
        (v, 0u64)
    };
}

pub(module) const MULT_DEPTH: u32 = 4;

pub(module) const fn mult_of(b: &Body, v: Value, k: u64, depth: u32) bool {
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
        return false;
    }
    if is_const(b, v) {
        return (raw_const(b, v) & k - 1) == 0;
    }
    if depth == 0 {
        return false;
    }
    let t = b.insts[v as usize];
    if t.op == O_AND && (is_const(b, t.b) && (raw_const(b, t.b) & k - 1) == 0 || is_const(b, t.a) && (raw_const(b, t.a) & k - 1) == 0) {
        return true;
    }
    if t.op == O_SHL && is_const(b, t.b) && raw_const(b, t.b) < 64 && (1u64 << raw_const(b, t.b)) % k == 0 {
        return true;
    }
    if t.op == O_MUL && (is_const(b, t.b) && (raw_const(b, t.b) & k - 1) == 0 || mult_of(b, t.a, k, depth - 1) || mult_of(
        b,
        t.b,
        k,
        depth - 1,
    )) {
        return true;
    }
    if t.op == O_SUB && (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE {
        let r = b.insts[t.b as usize];
        let j = if r.op == O_UREM && r.a == t.a && is_const(b, r.b) {
            raw_const(b, r.b)
        } else if r.op == O_AND && r.a == t.a && is_const(b, r.b) && (raw_const(b, r.b) & raw_const(b, r.b) + 1) == 0 {
            raw_const(b, r.b) + 1
        } else {
            0u64
        };
        if j != 0 && j % k == 0 {
            return true;
        }
    }
    return (t.op == O_ADD || t.op == O_SUB) && mult_of(b, t.a, k, depth - 1) && mult_of(b, t.b, k, depth - 1);
}

pub(module) fn slot_private(b: &Body, s: Value) bool {
    let mut d = Vector::<bool>::new();
    d.resize_default(b.insts.len());
    d[s as usize] = true;
    let mut uses = Vector::<Value>::new();
    for _ in 0..MAX_PEEL {
        let mut grew = false;
        for i in 0..b.insts.len() {
            let t = b.insts[i];
            lv::uses_edges(b, t, &mut uses);
            let mut reads = false;
            for q in 0..uses.len() {
                let x = uses[q];
                reads = reads || (x & (VPARAM | VFLAG)) == 0 && x != VNONE && d[x as usize];
            }
            if !reads {
                continue;
            }
            let at_a = (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && d[t.a as usize];
            let ok = if t.op == O_PTRADD {
                at_a && !((t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE && d[t.b as usize])
            } else if t.op == O_LOAD {
                at_a
            } else if t.op == O_STORE {
                at_a && !((t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE && d[t.b as usize])
            } else {
                t.op == O_MEMSET || t.op == O_MEMCPY
            };
            if !ok {
                return false;
            }
            if t.op == O_PTRADD && !d[i] {
                d[i] = true;
                grew = true;
            }
        }
        if !grew {
            return true;
        }
    }
    return false;
}

pub(module) const fn is_const(b: &Body, v: Value) bool {
    return v != VNONE && (v & (VPARAM | VFLAG)) == 0 && b.insts[v as usize].op == O_ICONST;
}

pub(module) const fn step_op(op: u8) bool {
    return op == O_ADD || op == O_SUB || op == O_ADDO || op == O_SUBO || op == O_MUL || op >= O_SHL && op <= O_ASHR;
}

pub(module) const fn base_op(op: u8) u8 {
    return if op == O_ADD || op == O_ADDO {
        O_ADD
    } else if op == O_SUB || op == O_SUBO {
        O_SUB
    } else {
        op
    };
}

pub(module) const CB_NONE: u8 = 0;
pub(module) const CB_POP: u8 = 1;
pub(module) const CB_LEN: u8 = 2;

// Abstract polynomial-in-trip-count summary for closed-form `final_values` evaluation.
// Tracks whether an SSA value is a degree-`deg` polynomial modulo `2^m` (or an alternating toggle).
pub(module) struct Poly {
    pub(package) st: u8, // PS_UNKNOWN, PS_NO, or PS_YES
    pub(package) deg: u8, // polynomial degree in the loop trip count
    pub(package) m: u8, // bit width of the modular ring (valid when `!rng`)
    pub(package) rng: bool, // true when `lo..=hi` holds an exact non-wrapping signed range
    pub(package) tog: bool, // true when value alternates between two loop-invariant endpoints
    pub(package) lo: i64,
    pub(package) hi: i64,
}

extend Poly as Copy {}

static_assert(sizeof(Poly) == 24, "Poly keeps its flags in one word");

// Affine decomposition `coef * iv + rest` of a loop-carried recurrence for polynomial closing.
pub(module) struct Lin {
    pub(package) coef: i64,
    pub(package) rest: Poly,
}

extend Lin as Copy {}

pub(module) const PS_UNKNOWN: u8 = 0;
pub(module) const PS_NO: u8 = 1;
pub(module) const PS_YES: u8 = 2;

pub(module) const fn p_st(a: u8, b: u8) u8 {
    return if a == PS_NO || b == PS_NO {
        PS_NO
    } else if a == PS_UNKNOWN || b == PS_UNKNOWN {
        PS_UNKNOWN
    } else {
        PS_YES
    };
}

pub(module) const fn p_of(st: u8) Poly {
    return Poly { st: st, deg: 0, m: 0, rng: false, lo: 0, hi: 0, tog: false };
}

pub(module) const fn p_inv(w: u32) Poly {
    return Poly { st: PS_YES, deg: 0, m: w as u8, rng: false, lo: 0, hi: 0, tog: false };
}

pub(module) const fn p_const(w: u32, c: i64) Poly {
    return Poly { st: PS_YES, deg: 0, m: w as u8, rng: true, lo: c, hi: c, tog: false };
}

pub(module) const fn p_tog(w: u32) Poly {
    return Poly { st: PS_YES, deg: 1, m: w as u8, rng: false, lo: 0, hi: 0, tog: true };
}

pub(module) const fn tog_of(x: Poly, y: Poly, w: u32) Poly {
    return if (x.tog || x.deg == 0) && (y.tog || y.deg == 0) {
        p_tog(w)
    } else {
        p_of(PS_NO)
    };
}

pub(module) const fn p_zero(w: u32) Poly {
    return p_const(w, 0);
}

pub(module) const fn const_fact(b: &Body, ptr: u32, v: Value) Poly {
    let w = type_bits(b.type_of(v), ptr);
    if is_const(b, v) {
        return p_const(w, sign_extend(raw_const(b, v), w));
    }
    return p_inv(w);
}

pub(module) const fn either(x: Poly, y: Poly, w: u32) Poly {
    let st = p_st(x.st, y.st);
    if st != PS_YES {
        return p_of(st);
    }
    if x.tog || y.tog {
        return tog_of(x, y, w);
    }
    let rng = x.rng && y.rng;
    return Poly {
        st: PS_YES,
        deg: x.deg.max(y.deg),
        m: if rng {
            w as u8
        } else {
            (x.m as u32).min(y.m).min(w) as u8
        },
        rng: rng,
        lo: x.lo.min(y.lo),
        hi: x.hi.max(y.hi),
    };
}

pub(module) const fn scaled(f: Poly, w: u32) Poly {
    return if f.st != PS_YES || f.tog {
        f
    } else {
        Poly { st: PS_YES, deg: f.deg, m: (f.m as u32).min(w) as u8, rng: false, lo: 0, hi: 0, tog: false }
    };
}

pub(module) const fn arith_fact(op: u8, x: Poly, y: Poly, w: u32) Poly {
    let st = p_st(x.st, y.st);
    if st != PS_YES {
        return p_of(st);
    }
    if x.tog || y.tog {
        return tog_of(x, y, w);
    }
    let deg = if op == O_MUL {
        x.deg as u32 + y.deg as u32
    } else {
        (x.deg as u32).max(y.deg)
    };
    if deg > CF_DEG {
        return p_of(PS_NO);
    }
    let mut r = Poly { st: PS_YES, deg: deg as u8, m: (x.m as u32).min(y.m).min(w) as u8 };
    if deg == 0 {
        r.m = w as u8;
    }
    if x.rng && y.rng {
        let mut ok = true;
        let mut lo: i64 = 0;
        let mut hi: i64 = 0;
        if op == O_ADD {
            lo = ck(x.lo.checked_add(y.lo), &mut ok);
            hi = ck(x.hi.checked_add(y.hi), &mut ok);
        } else if op == O_SUB {
            lo = ck(x.lo.checked_sub(y.hi), &mut ok);
            hi = ck(x.hi.checked_sub(y.lo), &mut ok);
        } else {
            let (l, h) = products(x, y, &mut ok);
            lo = l;
            hi = h;
        }
        if ok {
            r.rng = true;
            r.lo = lo;
            r.hi = hi;
            r.m = w as u8;
        }
    }
    return r;
}

pub(module) const fn ck(x: Option<i64>, ok: &mut bool) i64 {
    if let Some(v) = x {
        return v;
    }
    *ok = false;
    return 0;
}

const fn products(x: Poly, y: Poly, ok: &mut bool) (i64, i64) {
    let a = ck(x.lo.checked_mul(y.lo), ok);
    let b = ck(x.lo.checked_mul(y.hi), ok);
    let c = ck(x.hi.checked_mul(y.lo), ok);
    let d = ck(x.hi.checked_mul(y.hi), ok);
    return (a.min(b).min(c).min(d), a.max(b).max(c).max(d));
}

pub(module) const fn op_fact(b: &Body, ptr: u32, t: Inst, fa: Poly, fb: Poly, w: u32) Poly {
    let op = if t.op == O_ADDO {
        O_ADD
    } else if t.op == O_SUBO {
        O_SUB
    } else {
        t.op
    };
    if op == O_ADD || op == O_SUB || op == O_MUL {
        return arith_fact(op, fa, fb, w);
    }
    if op == O_NEG {
        return arith_fact(O_SUB, p_zero(w), fa, w);
    }
    let amount = shift_amount(b, t.b);
    if op == O_SHL && amount < 62 && amount < w as u64 {
        return arith_fact(O_MUL, fa, p_const(w, 1i64 << amount as i64), w);
    }
    if op == O_LSHR && t.aux == SH_EXACT && amount < w as u64 {
        let s = amount as u32;
        if fa.rng && fa.lo >= 0 && fa.hi <= umax(w) {
            return Poly { st: PS_YES, deg: fa.deg, m: w as u8, rng: true, lo: fa.lo >> s, hi: fa.hi >> s, tog: false };
        }
        let m = (fa.m as u32).min(w);
        return if m <= s {
            p_of(PS_NO)
        } else {
            Poly { st: PS_YES, deg: fa.deg, m: (m - s) as u8, rng: false, lo: 0, hi: 0, tog: false }
        };
    }
    let fw = type_bits(b.type_of(t.a), ptr);
    if op == O_ZEXT || op == O_SEXT {
        let exact = if op == O_ZEXT {
            fa.rng && fa.lo >= 0 && fa.hi <= umax(fw)
        } else {
            fa.rng && fa.lo >= smin(fw) && fa.hi <= smax(fw)
        };
        if exact {
            return Poly { st: PS_YES, deg: fa.deg, m: w as u8, rng: true, lo: fa.lo, hi: fa.hi, tog: false };
        }
        return Poly { st: PS_YES, deg: fa.deg, m: (fa.m as u32).min(fw) as u8, rng: false, lo: 0, hi: 0, tog: false };
    }
    if op == O_TRUNC {
        return Poly {
            st: PS_YES,
            deg: fa.deg,
            m: (fa.m as u32).min(w) as u8,
            rng: fa.rng,
            lo: fa.lo,
            hi: fa.hi,
            tog: false,
        };
    }
    if op == O_PTRADD {
        return arith_fact(O_ADD, scaled(fa, w), scaled(fb, w), w);
    }
    if (op == O_PTRTOINT || op == O_INTTOPTR || op == O_BITCAST && is_int(t.ty) && is_int(b.type_of(t.a))) && fw == w {
        return scaled(fa, w);
    }
    return p_of(PS_NO);
}

pub(module) struct CkGuard {
    pub(module) acc_ty: u8,
    pub(module) acc_bits: u32,
    pub(module) acc0: Value,
    pub(module) is_signed: bool,
    pub(module) pos: bool,
    pub(module) const_acc0: bool,
    pub(module) deg2: bool,
    pub(module) k_max: u128,
    pub(module) a_t0: u128,
    pub(module) a_td: u128,
    pub(module) has_plus1: bool,
}

extend CkGuard as Copy {}

pub(module) const fn i128_max_u() u128 {
    return (1u128 << 127) - 1;
}

pub(module) const fn u64_to_i128(v: u64) i128 {
    let w: u128 = v;
    return w as i128;
}

pub(module) const fn tri_u128(n: u128) Option<u128> {
    if n <= 1 {
        return Some(0);
    }
    return if (n & 1) == 0 {
        let m = n - 1;
        (n >> 1).checked_mul(&m)
    } else {
        let m = n - 1 >> 1;
        n.checked_mul(&m)
    };
}

pub(module) const fn lin_sum_i128(m: u128, a0: i128, d: i128) Option<i128> {
    if m == 0 {
        return Some(0);
    }
    if m > i128_max_u() {
        return None;
    }
    let tr = tri_u128(m);
    if tr.is_none() || tr.unwrap() > i128_max_u() {
        return None;
    }
    let p1 = (m as i128).checked_mul(&a0);
    let p2 = (tr.unwrap() as i128).checked_mul(&d);
    if p1.is_none() || p2.is_none() {
        return None;
    }
    let v2 = p2.unwrap();
    return p1.unwrap().checked_add(&v2);
}

pub(module) const fn mono_poly_kmax(room: u128, a_t0: u128, a_td: u128) u128 {
    let inf: u128 = u64::MAX as u128 + 1;
    if a_t0 == 0 && a_td == 0 {
        return inf;
    }
    if a_td == 0 {
        let q = room / a_t0;
        return if q < inf {
            q
        } else {
            inf
        };
    }
    let mut lo: u128 = 0;
    let mut hi: u128 = inf;
    while lo < hi {
        let mid = lo + (hi - lo + 1) / 2;
        let mut ok = false;
        if let Some(p1) = mid.checked_mul(&a_t0) {
            if let Some(tr) = tri_u128(mid) {
                if let Some(p2) = tr.checked_mul(&a_td) {
                    if let Some(tot) = p1.checked_add(&p2) {
                        ok = tot <= room;
                    }
                }
            }
        }
        if ok {
            lo = mid;
        } else {
            hi = mid - 1;
        }
    }
    return lo;
}

pub(package) const MR_PAIRS: usize = 8;

// Recognized contiguous `memcpy` or `memset` loop idiom lowered to a bulk memory op in `final_values`.
pub(module) struct MemRun {
    pub(module) copy: bool, // true for `O_MEMCPY`, false for `O_MEMSET`
    pub(module) dst: Value,
    pub(module) dst_load: u32, // instruction index of the destination pointer load, or `NONE`
    pub(module) src: Value,
    pub(module) idx: u32, // induction parameter slot index
    pub(module) scale: u32, // element byte stride per iteration
    pub(module) doff: u32,
    pub(module) soff: u32,
    pub(module) byte: Value, // fill byte value when `!copy`
    pub(module) k: u64, // constant trip count when statically known, else 0
    pub(module) extra: u32, // number of paired memory streams for multi-pair copy idioms
}

extend MemRun as Copy {}

pub(package) const fn cf_pure(b: &Body, t: Inst) bool {
    let op = t.op;
    if is_vec(t.ty) || op == O_ADDO || op == O_SUBO || op == O_MULO {
        return false;
    }
    if op >= O_SDIV && op <= O_UREM {
        return by_constant(b, t);
    }
    return op >= O_ICONST && op <= O_INTTOPTR || op == O_PTRADD || op == O_SELECT || op == O_CLZ || op == O_CTZ || op == O_POPCNT || op == O_FMA || op == O_MULHU || op == O_MULHS || op == O_BSWAP || op == O_SPLAT || op == O_SECRET || op == O_PUBLIC;
}

pub(module) const fn dead_pure(b: &Body, t: Inst) bool {
    let op = t.op;
    if op == O_SECRET || op == O_PUBLIC {
        return false;
    }
    if cf_pure(b, t) || op == O_ASSUME || op == O_LOAD && (t.aux & MEM_VOLATILE) == 0 {
        return true;
    }
    if op == O_ADDO || op == O_SUBO || op == O_MULO || op == O_HTOF || op == O_FTOH || op == O_FSQRT || op == O_BITREV || op == O_VCMP || op == O_VSEL || op == O_VUNZIP || op == O_VZIPLO || op == O_VZIPHI || op == O_VEXTRACT || op == O_VINSERT || op == O_VSUMW || op == O_VMULW || op == O_VDOT {
        return true;
    }
    return is_vec(t.ty) && (op >= O_ICONST && op <= O_INTTOPTR && !(op >= O_SDIV && op <= O_UREM) || op == O_SELECT || op == O_SPLAT || op == O_FMA);
}

pub(module) const fn by_constant(b: &Body, t: Inst) bool {
    if !is_const(b, t.b) || t.ty == T_I128 {
        return false;
    }
    let d = raw_const(b, t.b) & mask_of(type_bits(t.ty, 8));
    return d != 0 && (t.op == O_UDIV || t.op == O_UREM || d != mask_of(type_bits(t.ty, 8)));
}

pub(module) const fn same_address(b: &Body, x: Value, y: Value) bool {
    if x == y {
        return true;
    }
    if ((x | y) & (VPARAM | VFLAG)) != 0 || x == VNONE || y == VNONE {
        return false;
    }
    let s = b.insts[x as usize];
    let t = b.insts[y as usize];
    return s.op == O_PTRADD && t.op == O_PTRADD && s.a == t.a && s.b == t.b && s.aux == t.aux && s.c == t.c;
}

pub(module) fn cf_conv(b: &mut Body, v: Value, from: u32, ty: u8, ptr: u32, at: u32) Value {
    let to = type_bits(ty, ptr);
    if to == from {
        return v;
    }
    return b.push_at(Inst { op: ast::pick(to > from, O_ZEXT, O_TRUNC), ty: ty, aux: 0, a: v, b: VNONE, c: VNONE }, at);
}

pub(module) fn cf_wide_const(b: &mut Body, ty: u8, v: u64, at: u32) Value {
    if ty != T_I128 {
        return b.push_at(iconst_of(ty, v), at);
    }
    let w = b.words.len() as u32;
    b.words.push(v);
    b.words.push(0);
    return b.push_at(Inst { op: O_WCONST, ty: T_I128, aux: 0, a: w, b: 2, c: VNONE }, at);
}

pub(module) const fn bin(op: u8, ty: u8, a: Value, b: Value) Inst {
    return Inst { op: op, ty: ty, aux: 0, a: a, b: b, c: VNONE };
}

pub(module) const fn iconst_of(ty: u8, v: u64) Inst {
    return iconst(ty, v & mask_of(type_bits(ty, 8)));
}

pub(module) const fn shift_amount(b: &Body, v: Value) u64 {
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
        return ~0u64;
    }
    let t = b.insts[v as usize];
    if t.op == O_ICONST {
        return raw_const(b, v);
    }
    if t.op == O_WCONST && t.ty == T_I128 && b.words[t.a as usize + 1] == 0 {
        return b.words[t.a as usize];
    }
    return ~0u64;
}

pub(module) const fn raw_const(b: &Body, v: Value) u64 {
    let t = b.insts[v as usize];
    return t.a as u64 | t.b as u64 << 32;
}

pub(module) const fn top_of(b: &Body, v: Value, w: u32, depth: u32) u64 {
    let all = mask_of(w);
    if (v & (VPARAM | VFLAG)) != 0 || v == VNONE || depth == 0 {
        return all;
    }
    let t = b.insts[v as usize];
    if t.op == O_ICONST {
        return raw_const(b, v) & all;
    }
    if t.op == O_ZEXT {
        let fw = type_bits(b.type_of(t.a), 8);
        return top_of(b, t.a, fw, depth - 1);
    }
    if t.op == O_AND && is_const(b, t.b) {
        return top_of(b, t.a, w, depth - 1).min(raw_const(b, t.b) & all);
    }
    if t.op == O_AND && is_const(b, t.a) {
        return top_of(b, t.b, w, depth - 1).min(raw_const(b, t.a) & all);
    }
    if t.op == O_LSHR && is_const(b, t.b) && (raw_const(b, t.b) & all) < w as u64 {
        return top_of(b, t.a, w, depth - 1) >> (raw_const(b, t.b) & all);
    }
    return all;
}

pub(module) const fn int_value(x: u64, w: u32, signed: bool) i64 {
    return if signed {
        sign_extend(x, w)
    } else {
        (x & mask_of(w)) as i64
    };
}

pub(module) const fn smin(w: u32) i64 {
    return if w >= 64 {
        i64::MIN
    } else {
        -(1i64 << w - 1)
    };
}

pub(module) const fn smax(w: u32) i64 {
    return if w >= 64 {
        i64::MAX
    } else {
        (1i64 << w - 1) - 1
    };
}

pub(module) const fn umax(w: u32) i64 {
    return if w >= 63 {
        i64::MAX
    } else {
        (1i64 << w) - 1
    };
}

pub(module) const fn type_max(w: u32, signed: bool) u64 {
    return if signed {
        mask_of(w) >> 1
    } else {
        mask_of(w)
    };
}

pub(module) const fn type_min(w: u32, signed: bool) u64 {
    return if signed {
        (mask_of(w) >> 1) + 1
    } else {
        0
    };
}

pub(module) const fn factorial_twos(j: u32) u32 {
    let mut n: u32 = 0;
    for i in 2..j + 1 {
        n += (i as u64).trailing_zeros() as u32;
    }
    return n;
}

pub(module) const fn factorial_odd(j: u32) u64 {
    let mut p: u64 = 1;
    for i in 2..j + 1 {
        let x = i as u64;
        p *= x >> x.trailing_zeros() as u64;
    }
    return p;
}

pub(module) const fn inverse_of(x: u64) u64 {
    let mut y = x;
    for _ in 0..5 {
        y = y.wrapping_mul(2u64.wrapping_sub(x.wrapping_mul(y)));
    }
    return y;
}

pub(module) fn grow_poly(v: &mut Vector<Poly>, n: usize) {
    if v.len() >= n {
        return;
    }
    v.reserve(n - v.len());
    while v.len() < n {
        v.push(p_of(PS_UNKNOWN));
    }
}

pub(module) const fn loop_lt_cmp(ci: Inst, in_taken: bool, ne: bool, pa: bool) (Value, Value, u16) {
    if ne && pa {
        return (ci.a, ci.b, C_ULT);
    }
    if ne {
        return (ci.b, ci.a, C_ULT);
    }
    if in_taken && (ci.aux == C_ULT || ci.aux == C_SLT) {
        return (ci.a, ci.b, ci.aux);
    }
    if in_taken && (ci.aux == C_UGT || ci.aux == C_SGT) {
        return (ci.b, ci.a, ci.aux - C_SGT + C_SLT);
    }
    if !in_taken && (ci.aux == C_UGE || ci.aux == C_SGE) {
        return (ci.a, ci.b, ci.aux - C_SGE + C_SLT);
    }
    if !in_taken && (ci.aux == C_ULE || ci.aux == C_SLE) {
        return (ci.b, ci.a, ci.aux - C_SLE + C_SLT);
    }
    return (VNONE, VNONE, 0);
}

pub(module) const fn pack_lane(b: &mut Body, w: u32, j: u32, lb: u32, v: u64) {
    let bit = (j * lb) as u64;
    let at = (w as u64 + bit / 64) as usize;
    b.words[at] = b.words[at] | v << bit % 64;
}

pub(module) const fn back_edge(b: &Body, h: u32, u: u32) u32 {
    let tu = term(b, u);
    for j in 0..edge_count(tu) {
        let e = edge_of(b, tu, j);
        if b.edge_target(e) == h {
            return e;
        }
    }
    return NONE;
}

pub(module) const fn of_pair(t: Inst, x: Value, y: Value) bool {
    let (p, q) = if t.op == O_SELECT {
        (t.b, t.c)
    } else {
        (t.a, t.b)
    };
    return p == x && q == y || p == y && q == x;
}

pub(module) const fn bit_shift(op: u8) u32 {
    return ast::pick(op == O_CLZ, 0u32, ast::pick(op == O_POPCNT, 8u32, 16u32));
}

pub(module) const fn bit_code(op: u8) u8 {
    return ast::pick(op == O_CLZ, core::SIMD_CLZ, ast::pick(op == O_POPCNT, core::SIMD_POPCNT, core::SIMD_BSWAP));
}

pub(module) const fn lane_code(f: u8) u16 {
    return (core::OP_SIMD + f as u32) as u16 | ast::pick(f == core::SIMD_MIN || f == core::SIMD_MAX, VOP_NUM, 0u16);
}

pub(package) const ROUND_AWAY: u8 = 0xFF;

/// Map pure C libm float call `name` (`fabs`, `floor`, `ceil`, `trunc`, `round`, `fma`, `fmin`,
/// `fmax`, and `f` suffixes) to its `core::SIMD_*` code (or `ROUND_AWAY`), or `0` if none.
pub(package) const fn lane_fn(name: str) u8 {
    let n = if name.ends_with("f") && name != "f" {
        name.slice(0, name.len() - 1)
    } else {
        name
    };
    return if n == "fabs" {
        core::SIMD_ABS
    } else if n == "floor" {
        core::SIMD_FLOOR
    } else if n == "ceil" {
        core::SIMD_CEIL
    } else if n == "trunc" {
        core::SIMD_TRUNC
    } else if n == "round" {
        ROUND_AWAY
    } else if n == "nearbyint" {
        core::SIMD_ROUND_EVEN
    } else if n == "fma" {
        core::SIMD_FMA
    } else if n == "fmin" {
        core::SIMD_MIN
    } else if n == "fmax" {
        core::SIMD_MAX
    } else {
        0
    };
}

pub(module) const fn unzipped(b: &Body, v: Value, odd: u16) (Value, Value) {
    if (v & (VPARAM | VFLAG)) != 0 || v == VNONE || b.insts[v as usize].op != O_VUNZIP || b.insts[v as usize].aux != odd {
        return (VNONE, VNONE);
    }
    return (b.insts[v as usize].a, b.insts[v as usize].b);
}

pub(module) const fn lane_wise(o: u8) bool {
    return o >= O_ADD && o <= O_MUL || o >= O_AND && o <= O_XOR || o >= O_FADD && o <= O_FMUL;
}

pub(module) const fn same_access(b: &Body, x: Value, y: Value) bool {
    if x == y {
        return true;
    }
    if (x & (VPARAM | VFLAG)) != 0 || (y & (VPARAM | VFLAG)) != 0 || x == VNONE || y == VNONE {
        return false;
    }
    let p = b.insts[x as usize];
    let q = b.insts[y as usize];
    return p.op == O_LOAD && q.op == O_LOAD && p.a == q.a && p.c == q.c && p.ty == q.ty && p.aux == q.aux && (p.aux & MEM_VOLATILE) == 0;
}

pub(module) const SCAN_FIRST: u32 = 4;

// Matched single-load early-exit search loop descriptor for aligned SIMD vector scanning.
pub(module) struct ScanLane {
    pub(module) h: u32,
    pub(module) pa: u32, // `O_PTRADD` instruction indexing `ba`, or `NONE` for direct pointer IV
    pub(module) ld: u32,
    pub(module) ba: Value,
    pub(module) e: u32, // element byte width
    pub(module) off: i64,
    pub(module) stay_b: bool, // true when `th.b` stays in the loop
    pub(module) vt: u8, // vector lane type
    pub(module) mt: u8, // corresponding vector mask type
    pub(module) aux: u16,
    pub(module) test: Value,
    pub(module) ptr: u32,
    pub(module) to: u32,
    pub(module) nargs: u32,
}

pub(module) const fn tp_at(b: &Body, k: u32) u32 {
    let bk = b.blocks[k as usize];
    return bk.start + bk.len - 1;
}

pub(module) fn push_count(b: &mut Body, src: u32) {
    if b.counts.len() + 1 == b.blocks.len() {
        let c = if src as usize < b.counts.len() {
            b.counts[src as usize]
        } else {
            0u64
        };
        b.counts.push(c);
    }
}

spec fn passes_up(x: int, bound: int, ns: bool) bool {
    return if ns {
        x <= bound
    } else {
        x < bound
    };
}

spec fn passes_down(x: int, bound: int, ns: bool) bool {
    return if ns {
        x >= bound
    } else {
        x > bound
    };
}

spec fn trip_count_up(x0: int, bound: int, c: int, ns: bool) int
    requires c > 0
{
    return if !passes_up(x0, bound, ns) {
        0
    } else {
        let far = if ns {
            bound + 1
        } else {
            bound
        };
        if c == 1 {
            far - x0
        } else {
            (far - x0 - 1) / c + 1
        }
    };
}

spec fn trip_count_down(x0: int, bound: int, c: int, ns: bool) int
    requires c > 0
{
    return if !passes_down(x0, bound, ns) {
        0
    } else {
        let far = if ns {
            bound - 1
        } else {
            bound
        };
        if c == 1 {
            x0 - far
        } else {
            (x0 - far - 1) / c + 1
        }
    };
}

lemma trip_limit_no_wrap_up(lo: int, hi: int, x: int, bound: int, c: int, ns: bool)
    requires lo <= x && x <= hi
    requires c > 0
    requires bound <= hi - c + 1 - if ns {
        1
    } else {
        0
    }
    requires passes_up(x, bound, ns)
    ensures lo <= x + c && x + c <= hi
{}

lemma trip_limit_no_wrap_down(lo: int, hi: int, x: int, bound: int, c: int, ns: bool)
    requires lo <= x && x <= hi
    requires c > 0
    requires bound >= lo + c - 1 + if ns {
        1
    } else {
        0
    }
    requires passes_down(x, bound, ns)
    ensures lo <= x - c && x - c <= hi
{}

lemma trip_count_up_exact(x0: int, bound: int, c: int, ns: bool, j: int)
    requires c > 0
    requires 0 <= j && j <= trip_count_up(x0, bound, c, ns)
    ensures trip_count_up(x0, bound, c, ns) >= 0
    ensures trip_count_up(x0, bound, c, ns) == 0 == !passes_up(x0, bound, ns)
    ensures j < trip_count_up(x0, bound, c, ns) ==> passes_up(x0 + j * c, bound, ns)
    ensures !passes_up(x0 + trip_count_up(x0, bound, c, ns) * c, bound, ns)
{
    let t = trip_count_up(x0, bound, c, ns);
    if !passes_up(x0, bound, ns) {
        assert(t == 0);
        return;
    }
    let far = if ns {
        bound + 1
    } else {
        bound
    };
    let d = far - x0;
    assert(d >= 1);
    if c == 1 {
        assert(t == d);
    } else {
        arith::div_mod(d - 1, c);
        let q = (d - 1) / c;
        let r = (d - 1) % c;
        assert(t == q + 1);
        assert(d - 1 == q * c + r && 0 <= r && r < c);
        if j < t {
            assert(j <= q);
            arith::mul_le(j, q, c);
            assert(j * c <= q * c);
            assert(x0 + j * c <= x0 + d - 1);
        }
        assert(t * c == q * c + c);
        assert(t * c >= d);
    }
}

lemma trip_count_down_exact(x0: int, bound: int, c: int, ns: bool, j: int)
    requires c > 0
    requires 0 <= j && j <= trip_count_down(x0, bound, c, ns)
    ensures trip_count_down(x0, bound, c, ns) >= 0
    ensures trip_count_down(x0, bound, c, ns) == 0 == !passes_down(x0, bound, ns)
    ensures j < trip_count_down(x0, bound, c, ns) ==> passes_down(x0 - j * c, bound, ns)
    ensures !passes_down(x0 - trip_count_down(x0, bound, c, ns) * c, bound, ns)
{
    let t = trip_count_down(x0, bound, c, ns);
    if !passes_down(x0, bound, ns) {
        assert(t == 0);
        return;
    }
    let far = if ns {
        bound - 1
    } else {
        bound
    };
    let d = x0 - far;
    assert(d >= 1);
    if c == 1 {
        assert(t == d);
    } else {
        arith::div_mod(d - 1, c);
        let q = (d - 1) / c;
        let r = (d - 1) % c;
        assert(t == q + 1);
        assert(d - 1 == q * c + r && 0 <= r && r < c);
        if j < t {
            assert(j <= q);
            arith::mul_le(j, q, c);
            assert(j * c <= q * c);
            assert(x0 - j * c >= x0 - (d - 1));
        }
        assert(t * c == q * c + c);
        assert(t * c >= d);
    }
}

lemma trip_count_ne_unit(x0: u64, bound: u64, j: u64)
    ensures x0.wrapping_add(bound.wrapping_sub(x0)) == bound
    ensures j < bound.wrapping_sub(x0) ==> x0.wrapping_add(j) != bound
    ensures x0.wrapping_sub(x0.wrapping_sub(bound)) == bound
    ensures j < x0.wrapping_sub(bound) ==> x0.wrapping_sub(j) != bound
{}

lemma trip_count_signed_down_zero(i0: i64, j: int)
    requires 0 <= j && j <= if i0 > 0 {
        i0 as int
    } else {
        0
    }
    ensures if i0 > 0 {
        i0 as int
    } else {
        0
    } >= 0
    ensures j < if i0 > 0 {
        i0 as int
    } else {
        0
    } ==> 1 <= i0 as int - j && i0 as int - j <= i0 as int
    ensures i0 as int - if i0 > 0 {
        i0 as int
    } else {
        0
    } <= 0
{}

lemma nonneg_from_top_bound(x: u64, w: u32)
    requires w == 8 || w == 16 || w == 32 || w == 64
    requires (x & mask_of(w)) <= type_max(w, true)
    ensures sign_extend(x, w) >= 0
{
    if w == 8 {
        assert((x & 0xFF) <= 0x7F);
        assert(sign_extend(x, 8) >= 0);
    } else if w == 16 {
        assert((x & 0xFFFF) <= 0x7FFF);
        assert(sign_extend(x, 16) >= 0);
    } else if w == 32 {
        assert((x & 0xFFFFFFFF) <= 0x7FFFFFFF);
        assert(sign_extend(x, 32) >= 0);
    } else {
        assert(x <= 0x7FFFFFFFFFFFFFFF);
        assert(sign_extend(x, 64) >= 0);
    }
}

lemma bit_count_steps_decrease(x: u64)
    requires x != 0
    ensures (x & x - 1) < x
    ensures x >> 1 < x
{}

lemma stream_disjoint_ranges(b1: int, b2: int, n: int, s1: int, s2: int, i: int, j: int, o1: int, o2: int)
    requires n >= 1 && s1 > 0 && s2 > 0
    requires 0 <= i && i < n && 0 <= j && j < n
    requires 0 <= o1 && o1 < s1 && 0 <= o2 && o2 < s2
    requires b1 + n * s1 <= b2 || b2 + n * s2 <= b1
    ensures b1 + i * s1 + o1 != b2 + j * s2 + o2
{
    arith::mul_le(i + 1, n, s1);
    arith::mul_le(j + 1, n, s2);
    arith::mul_nonneg(i, s1);
    arith::mul_nonneg(j, s2);
}

lemma raddr_range_exact(base: int, k: int, i0: int, vn: int, scale: int, off: int, i: int, o: int)
    requires scale > 0
    requires i0 <= i && i < vn
    requires 0 <= o && o < scale
    ensures base + (k - (vn - 1)) * scale + off <= base + (k - i) * scale + off + o
    ensures base + (k - i) * scale + off + o < base + (k - i0) * scale + off + scale
    ensures base + (k - i0) * scale + off + scale - (base + (k - (vn - 1)) * scale + off) == (vn - i0) * scale
{
    arith::mul_le(k - (vn - 1), k - i, scale);
    arith::mul_le(k - i, k - i0, scale);
}

lemma maddr_range_exact(base: int, k: int, scale: int, off: int, i: int, o: int)
    requires k > 0 && scale > 0 && i >= 0
    requires 0 <= o && o < scale
    ensures base + off <= base + i % k * scale + off + o
    ensures base + i % k * scale + off + o < base + k * scale + off
{
    arith::div_mod(i, k);
    let r = i % k;
    arith::mul_nonneg(r, scale);
    arith::mul_le(r + 1, k, scale);
}

lemma mod_stride_disjoint(base: int, step: int, q: int, r: int, sz_s: int, sz_o: int, i: int, j: int, os: int, oo: int)
    requires step > 0 && sz_s > 0 && sz_o > 0
    requires sz_s <= r && r <= step - sz_o
    requires 0 <= os && os < sz_s && 0 <= oo && oo < sz_o
    ensures base + i * step + os != base + j * step + (q * step + r) + oo
{
    let diff = i - (j + q);
    if diff <= 0 {
        arith::mul_le(diff, 0, step);
        assert(diff * step <= 0);
        assert(os < r + oo);
    } else {
        arith::mul_le(1, diff, step);
        assert(diff * step >= step);
        assert(r + oo < step);
    }
}

lemma backward_dep_distance_ok(base: int, step: int, d: int, w: int, v: int, i: int, l: int)
    requires step > 0 && w > 0
    requires -d >= w * step
    requires v <= i && i < v + w
    requires 0 <= l && l < w
    ensures base + i * step + d < base + (v + l) * step
{
    arith::mul_le(i - v + 1, w, step);
    arith::mul_nonneg(l, step);
}

lemma forward_dep_no_conflict(base: int, step: int, d: int, i: int, j: int)
    requires step > 0 && d > 0 && j <= i
    ensures base + j * step < base + i * step + d
{
    arith::mul_le(j, i, step);
}

lemma modulo_vec_no_wrap(i0: int, k: int, w: int, v: int, l: int)
    requires w > 0 && k > 0 && i0 >= 0 && v >= 0
    requires k % w == 0 && i0 % w == 0
    requires 0 <= l && l < w
    ensures (i0 + v * w + l) % k == (i0 + v * w) % k + l
{
    arith::div_mod(k, w);
    arith::div_mod(i0, w);
    let kw = k / w;
    let iw = i0 / w;
    arith::mul_nonneg(v, w);
    let base = i0 + v * w;
    assert(base == (iw + v) * w);
    arith::div_mod(iw + v, kw);
    let q = (iw + v) / kw;
    let rw = (iw + v) % kw;
    assert(iw + v == q * kw + rw && 0 <= rw && rw < kw);
    arith::mul_eq(w, iw + v, q * kw + rw);
    arith::mul_eq(q, k, kw * w);
    assert((iw + v) * w == (q * kw + rw) * w);
    assert(q * kw * w == q * k);
    assert(base == q * k + rw * w);
    arith::mul_nonneg(rw, w);
    arith::mul_le(rw + 1, kw, w);
    assert(rw * w + l < k);
    arith::mod_unique(base, q, rw * w, k);
    arith::mod_unique(base + l, q, rw * w + l, k);
}

lemma vec_remainder_split(trips: u64, w: u64)
    requires w > 0
    ensures trips / w * w + trips % w == trips
    ensures trips % w < w
    ensures trips / w * w <= trips
    ensures trips / w * w % w == 0
{
    arith::div_mod(trips as int, w as int);
    arith::mod_unique(trips as int / w as int * w as int, trips as int / w as int, 0, w as int);
}

lemma vec_remainder_pow2_mask(trips: u64, k: u32)
    requires k == 1 || k == 2 || k == 3 || k == 4 || k == 5 || k == 6
    ensures (trips & ~((1u64 << k as u64) - 1)) == trips / (1u64 << k as u64) * (1u64 << k as u64)
{
    if k == 1 {
        assert((trips & ~1u64) == trips / 2 * 2);
    } else if k == 2 {
        assert((trips & ~3u64) == trips / 4 * 4);
    } else if k == 3 {
        assert((trips & ~7u64) == trips / 8 * 8);
    } else if k == 4 {
        assert((trips & ~15u64) == trips / 16 * 16);
    } else if k == 5 {
        assert((trips & ~31u64) == trips / 32 * 32);
    } else {
        assert((trips & ~63u64) == trips / 64 * 64);
    }
}

lemma vec_step_no_overflow(i0: int, n: int, w: int, c: int, v: int)
    requires i0 <= n && w > 0 && c > 0
    requires 0 <= v && v < trip_count_up(i0, n, c, false) / w
    ensures i0 + v * w * c < n
    ensures i0 + (v + 1) * w * c <= i0 + trip_count_up(i0, n, c, false) / w * w * c
{
    let t = trip_count_up(i0, n, c, false);
    arith::div_mod(t, w);
    let q = t / w;
    assert(v < q);
    arith::mul_le(v + 1, q, w);
    assert((v + 1) * w <= q * w);
    assert(q * w <= t);
    arith::mul_nonneg(v, w);
    assert(v * w < t);
    trip_count_up_exact(i0, n, c, false, v * w);
    arith::mul_le((v + 1) * w, q * w, c);
}

lemma mul64_distrib_add(x: u64, a: u64, b: u64)
    ensures x.wrapping_mul(a.wrapping_add(b)) == x.wrapping_mul(a).wrapping_add(x.wrapping_mul(b))
{
    let m: int = 0x10000000000000000;
    let xi = x as int;
    let ai = a as int;
    let bi = b as int;
    arith::mul_nonneg(xi, ai);
    arith::mul_nonneg(xi, bi);
    arith::mod_add(xi * ai, xi * bi, m);
    arith::mod_mul(xi, ai + bi, m);
}

lemma mul64_distrib_sub(x: u64, a: u64, b: u64)
    ensures x.wrapping_mul(a.wrapping_sub(b)) == x.wrapping_mul(a).wrapping_sub(x.wrapping_mul(b))
{
    let d = a.wrapping_sub(b);
    assert(d.wrapping_add(b) == a);
    mul64_distrib_add(x, d, b);
    assert(x.wrapping_mul(d).wrapping_add(x.wrapping_mul(b)) == x.wrapping_mul(a));
}

lemma shl_one_eq_add(s: u64)
    ensures s << 1 == s.wrapping_add(s)
{}

lemma shl_step(x: u64, p: u32)
    requires 1 <= p && p < 64
    ensures x << p as u64 == x << (p - 1) as u64 << 1
{}

lemma mul_split_shift(x: u64, p: u32)
    requires p < 64
    ensures x.wrapping_mul(1u64 << p as u64) == x << p as u64
    decreases p
{
    if p == 0 {
        assert(1u64 << 0 == 1u64);
        assert(x << 0 == x);
    } else {
        mul_split_shift(x, p - 1);
        let prev = 1u64 << (p - 1) as u64;
        shl_step(1u64, p);
        shl_one_eq_add(prev);
        assert(1u64 << p as u64 == prev.wrapping_add(prev));
        mul64_distrib_add(x, prev, prev);
        let s = x << (p - 1) as u64;
        shl_step(x, p);
        shl_one_eq_add(s);
        assert(x << p as u64 == s.wrapping_add(s));
    }
}

lemma mul_split_add_sub(x: u64, p: u32, q: u32)
    requires p < 64 && q < 64
    ensures x.wrapping_mul((1u64 << p as u64).wrapping_add(1u64 << q as u64)) == (x << p as u64).wrapping_add(
        x << q as u64,
    )
    ensures x.wrapping_mul((1u64 << p as u64).wrapping_sub(1u64 << q as u64)) == (x << p as u64).wrapping_sub(
        x << q as u64,
    )
{
    mul_split_shift(x, p);
    mul_split_shift(x, q);
    mul64_distrib_add(x, 1u64 << p as u64, 1u64 << q as u64);
    mul64_distrib_sub(x, 1u64 << p as u64, 1u64 << q as u64);
}

lemma pow2_bit_decomp(p: u32, q: u32)
    requires p < 64 && q < 64 && q < p
    ensures (1u64 << p as u64 | 1u64 << q as u64) == (1u64 << p as u64).wrapping_add(1u64 << q as u64)
    ensures (1u64 << p as u64).wrapping_sub(1u64 << q as u64).wrapping_add(1u64 << q as u64) == 1u64 << p as u64
{}

lemma newton_step_lifts(x: int, y: int, k: int, m: int)
    requires x * y - 1 == k * m
    ensures x * (y * (2 - x * y)) - 1 == -(k * k) * (m * m)
{
    let d = x * y - 1;
    assert(x * (y * (2 - x * y)) - 1 == -(d * d));
    arith::mul_eq(d, d, k * m);
    arith::mul_eq(k * m, d, k * m);
    assert(d * d == k * m * (k * m));
}

lemma mul64_ac(a: u64, b: u64, c: u64)
    ensures a.wrapping_mul(b) == b.wrapping_mul(a)
    ensures a.wrapping_mul(b).wrapping_mul(c) == a.wrapping_mul(b.wrapping_mul(c))
{
    let m: int = 0x10000000000000000;
    let ai = a as int;
    let bi = b as int;
    let ci = c as int;
    arith::mul_nonneg(ai, bi);
    arith::mul_nonneg(bi, ci);
    arith::mod_mul(ai * bi, ci, m);
    arith::mod_mul(ai, bi * ci, m);
}

lemma int_red_arith_id(a: u64, b: u64, c: u64)
    ensures a.wrapping_add(0) == a && a.wrapping_add(b) == b.wrapping_add(a) && a.wrapping_add(b).wrapping_add(c) == a.wrapping_add(
        b.wrapping_add(c),
    )
    ensures a.wrapping_mul(1) == a && a.wrapping_mul(b) == b.wrapping_mul(a) && a.wrapping_mul(b).wrapping_mul(c) == a.wrapping_mul(
        b.wrapping_mul(c),
    )
    ensures a.min(a) == a && a.min(b) == b.min(a) && a.min(b).min(c) == a.min(b.min(c))
    ensures a.max(a) == a && a.max(b) == b.max(a) && a.max(b).max(c) == a.max(b.max(c))
{
    mul64_ac(a, b, c);
}

lemma int_red_bit_id(a: u64, b: u64, c: u64)
    ensures (a & 0xFFFFFFFFFFFFFFFF) == a && (a & b) == (b & a) && (a & b & c) == (a & (b & c)) && (a & a) == a
    ensures (a | 0) == a && (a | b) == (b | a) && (a | b | c) == (a | (b | c)) && (a | a) == a
    ensures (a ^ 0) == a && (a ^ b) == (b ^ a) && (a ^ b ^ c) == (a ^ (b ^ c))
{}

lemma sub_eq_add_neg(a: u64, b: u64)
    ensures a.wrapping_sub(b) == a.wrapping_add(0u64.wrapping_sub(b))
{}

lemma sub_red_equivalence(r0: u64, x1: u64, x2: u64, cond: bool, acc: u64, x: u64)
    ensures r0.wrapping_sub(x1).wrapping_sub(x2) == r0.wrapping_add(
        0u64.wrapping_sub(x1).wrapping_add(0u64.wrapping_sub(x2)),
    )
    ensures if cond {
        acc.wrapping_sub(x)
    } else {
        acc
    } == acc.wrapping_sub(
        if cond {
            x
        } else {
            0u64
        },
    )
{
    let n1 = 0u64.wrapping_sub(x1);
    let n2 = 0u64.wrapping_sub(x2);
    sub_eq_add_neg(r0, x1);
    sub_eq_add_neg(r0.wrapping_add(n1), x2);
    int_red_arith_id(r0, n1, n2);
}

lemma fadd_identities(x32: f32, x64: f64)
    requires !x32.is_nan() && !x64.is_nan()
    ensures x32 + -0.0f32 == x32
    ensures x64 + -0.0f64 == x64
{}

lemma fmul_identities(x32: f32, x64: f64)
    requires x32.is_finite() && x64.is_finite()
    ensures x32 * 1.0f32 == x32
    ensures x64 * 1.0f64 == x64
{}

lemma ieee_float_non_assoc()
    ensures 1.0e20f32 + -1.0e20f32 + 1.0f32 != 1.0e20f32 + (-1.0e20f32 + 1.0f32)
    ensures 1.0e20f64 + -1.0e20f64 + 1.0f64 != 1.0e20f64 + (-1.0e20f64 + 1.0f64)
    ensures 1.0e30f32 * 1.0e30f32 * 1.0e-30f32 != 1.0e30f32 * (1.0e30f32 * 1.0e-30f32)
    ensures 1.0e200f64 * 1.0e200f64 * 1.0e-200f64 != 1.0e200f64 * (1.0e200f64 * 1.0e-200f64)
{}

spec fn lane_mask_val(b: bool) u64 {
    return if b {
        0xFFFFFFFFFFFFFFFFu64
    } else {
        0u64
    };
}

lemma mask_bool_ops_equiv(a: bool, b: bool)
    ensures (lane_mask_val(a) & lane_mask_val(b)) == lane_mask_val(a && b)
    ensures (lane_mask_val(a) | lane_mask_val(b)) == lane_mask_val(a || b)
    ensures (lane_mask_val(a) ^ lane_mask_val(b)) == lane_mask_val(a != b)
    ensures ~lane_mask_val(a) == lane_mask_val(!a)
    ensures 0u64.wrapping_sub(lane_mask_val(a)) == a as u64
{}

lemma dag_mask_partition(m: bool, c: bool, c1: bool, c2: bool)
    ensures !(m && c && (m && !c))
    ensures (m && c || m && !c) == m
    ensures !(c1 && (!c1 && c2))
    ensures !(c1 && (!c1 && !c2))
    ensures !(!c1 && c2 && (!c1 && !c2))
    ensures c1 || !c1 && c2 || !c1 && !c2
{}

lemma dag_phi_select_equiv(m0: bool, m1: bool, m2: bool, v0: i64, v1: i64, v2: i64, c: bool, x: bool, y: bool)
    requires !(m0 && m1) && !(m0 && m2) && !(m1 && m2)
    requires m0 || m1 || m2
    ensures m0 ==> if m0 {
        v0
    } else if m1 {
        v1
    } else {
        v2
    } == v0
    ensures m1 ==> if m0 {
        v0
    } else if m1 {
        v1
    } else {
        v2
    } == v1
    ensures m2 ==> if m0 {
        v0
    } else if m1 {
        v1
    } else {
        v2
    } == v2
    ensures if c {
        x
    } else {
        false
    } == (c && x)
    ensures if c {
        true
    } else {
        y
    } == (c || y)
    ensures if c {
        false
    } else {
        y
    } == (!c && y)
    ensures if c {
        x
    } else {
        true
    } == (!c || x)
    ensures if c {
        x
    } else {
        y
    } == (c && x || !c && y)
{}

lemma spec_load_slot_safe(off: int, n: int, eb: int, slot_sz: int, i: int)
    requires off >= 0 && n > 0 && eb > 0
    requires off + n * eb <= slot_sz
    requires 0 <= i && i < n
    ensures off + i * eb >= 0
    ensures off + i * eb + eb <= slot_sz
{
    arith::mul_le(i + 1, n, eb);
}

lemma spec_load_uncond_cover_safe(s_off: int, s_sz: int, t_off: int, t_sz: int, b: int)
    requires s_sz > 0 && t_sz > 0
    requires s_off <= t_off && t_off + t_sz <= s_off + s_sz
    requires t_off <= b && b < t_off + t_sz
    ensures s_off <= b && b < s_off + s_sz
{}

lemma check_first_multi_exit_sound(
    e00: bool,
    e01: bool,
    e02: bool,
    e03: bool,
    e10: bool,
    e11: bool,
    e12: bool,
    e13: bool,
)
    ensures !(e00 || e10 || (e01 || e11) || (e02 || e12) || (e03 || e13)) ==> !e00 && !e10 && !e01 && !e11 && !e02 && !e12 && !e03 && !e13
    ensures e00 || e10 || (e01 || e11) || (e02 || e12) || (e03 || e13) ==> e00 || e10 || !(e00 || e10) && (e01 || e11) || !(e00 || e10) && !(e01 || e11) && (e02 || e12) || !(e00 || e10) && !(e01 || e11) && !(e02 || e12) && (e03 || e13)
{}

spec fn arg_pick_first(xm: i64, xk: u64, bm: i64, bk: u64) bool {
    return xm < bm || xm == bm && xk < bk;
}

spec fn arg_pick_last(xm: i64, xk: u64, bm: i64, bk: u64) bool {
    return xm < bm || xm == bm && xk > bk;
}

spec fn arg_first_v(xm: i64, xk: u64, bm: i64, bk: u64) i64 {
    return if arg_pick_first(xm, xk, bm, bk) {
        xm
    } else {
        bm
    };
}

spec fn arg_first_k(xm: i64, xk: u64, bm: i64, bk: u64) u64 {
    return if arg_pick_first(xm, xk, bm, bk) {
        xk
    } else {
        bk
    };
}

spec fn arg_last_v(xm: i64, xk: u64, bm: i64, bk: u64) i64 {
    return if arg_pick_last(xm, xk, bm, bk) {
        xm
    } else {
        bm
    };
}

spec fn arg_last_k(xm: i64, xk: u64, bm: i64, bk: u64) u64 {
    return if arg_pick_last(xm, xk, bm, bk) {
        xk
    } else {
        bk
    };
}

lemma argmin_first_and_last_tie_assoc(
    v1: i64,
    k1: u64,
    v2: i64,
    k2: u64,
    v3: i64,
    k3: u64,
    init_v: i64,
    init_k: u64,
    i0: u64,
    xk: u64,
)
    requires k1 != k2 && k1 != k3 && k2 != k3
    requires init_k <= i0 && i0 <= xk
    ensures arg_first_v(v3, k3, arg_first_v(v2, k2, v1, k1), arg_first_k(v2, k2, v1, k1)) == arg_first_v(
        arg_first_v(v3, k3, v2, k2),
        arg_first_k(v3, k3, v2, k2),
        v1,
        k1,
    )
    ensures arg_first_k(v3, k3, arg_first_v(v2, k2, v1, k1), arg_first_k(v2, k2, v1, k1)) == arg_first_k(
        arg_first_v(v3, k3, v2, k2),
        arg_first_k(v3, k3, v2, k2),
        v1,
        k1,
    )
    ensures arg_last_v(v3, k3, arg_last_v(v2, k2, v1, k1), arg_last_k(v2, k2, v1, k1)) == arg_last_v(
        arg_last_v(v3, k3, v2, k2),
        arg_last_k(v3, k3, v2, k2),
        v1,
        k1,
    )
    ensures arg_last_k(v3, k3, arg_last_v(v2, k2, v1, k1), arg_last_k(v2, k2, v1, k1)) == arg_last_k(
        arg_last_v(v3, k3, v2, k2),
        arg_last_k(v3, k3, v2, k2),
        v1,
        k1,
    )
    ensures xk > init_k ==> arg_pick_last(init_v, xk, init_v, init_k)
{}

spec fn lm_v(v1: i64, p1: u64, v2: i64, p2: u64) i64 {
    return if p2 > p1 {
        v2
    } else {
        v1
    };
}

spec fn lm_p(p1: u64, p2: u64) u64 {
    return if p2 > p1 {
        p2
    } else {
        p1
    };
}

lemma last_match_merge_assoc(v1: i64, p1: u64, v2: i64, p2: u64, v3: i64, p3: u64, r0: i64, i: u64, n: u64)
    requires p1 == 0 || p2 == 0 || p1 != p2
    requires p1 == 0 || p3 == 0 || p1 != p3
    requires p2 == 0 || p3 == 0 || p2 != p3
    requires i < n
    ensures i < u64::MAX && i + 1 >= 1
    ensures lm_v(r0, 0u64, v1, p1) == if p1 == 0 {
        r0
    } else {
        v1
    }
    ensures lm_v(lm_v(v1, p1, v2, p2), lm_p(p1, p2), v3, p3) == lm_v(v1, p1, lm_v(v2, p2, v3, p3), lm_p(p2, p3))
    ensures lm_p(lm_p(p1, p2), p3) == lm_p(p1, lm_p(p2, p3))
{}

lemma addo_subo_dead_flag_equiv(a32: u32, b32: u32, a64: u64, b64: u64)
    ensures a32.wrapping_add(b32) == ((a32 as int + b32 as int) % 4294967296) as u32
    ensures a32.wrapping_sub(b32) == ((a32 as int - b32 as int + 4294967296) % 4294967296) as u32
    ensures a64.wrapping_add(b64) == a64.wrapping_add(b64)
    ensures a64.wrapping_sub(b64) == a64.wrapping_sub(b64)
{}

lemma non_pow2_step_no_wrap(i0: int, n: int, k: int, step: int, m: int)
    requires 0 <= i0 && i0 < n
    requires 1 <= k && k <= 16
    requires step >= 1 && m >= 0
    ensures i0 + (n - 1 - i0) / k / step * step * k <= i0 + (n - 1 - i0) / k * k
    ensures i0 + (n - 1 - i0) / k * k < n
    ensures i0 + (n - 1 - i0) / k / step * step * k - 1 < n
    ensures (i0 + m * k - i0) / k == m
{
    let cnt = (n - 1 - i0) / k;
    arith::div_mod(n - 1 - i0, k);
    arith::div_mod(cnt, step);
    arith::mul_le(cnt / step * step, cnt, k);
    arith::div_mod(m * k, k);
}

lemma int_mask_signed_lt_zero(b: bool)
    ensures if b {
        -1i32
    } else {
        0i32
    } < 0i32 == b
    ensures if b {
        -1i64
    } else {
        0i64
    } < 0i64 == b
{}

lemma const_cap_executes_at_least_once(trips: int, vlanes: int, c: int)
    requires vlanes >= 1 && trips >= vlanes
    requires 1 <= c && c <= trips / vlanes
    ensures vlanes <= c * vlanes && c * vlanes <= trips
{
    arith::div_mod(trips, vlanes);
    arith::mul_le(1, c, vlanes);
    arith::mul_le(c, trips / vlanes, vlanes);
}

lemma divisible_zero_tail(n: int, step: int, n_u: u64, mask: u64)
    requires n >= 0 && step >= 1 && n % step == 0
    requires mask > 0 && mask < u64::MAX && (mask & mask + 1) == 0 && (n_u & mask) == 0
    ensures n == 0 || n >= step
    ensures n - n / step * step == 0
    ensures (n_u & ~mask) == n_u
{
    arith::div_mod(n, step);
}

lemma trip_bounds_skip_guards(i0: int, n: int, step: int)
    requires i0 < n && step >= 1 && n - i0 >= step
    ensures n - i0 >= 1
    ensures (n - i0) / step >= 1 && (n - i0) / step * step >= step
{
    arith::div_mod(n - i0, step);
    arith::mul_le(1, (n - i0) / step, step);
}

lemma nuw_nsw_iv_no_wrap(i: int, step: int, n: int, hi: int)
    requires step >= 1 && i < n && n <= hi && i + step <= hi
    ensures i < i + step && i + step <= hi && n - (i + step) < n - i
{}
