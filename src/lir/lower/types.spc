// Core-to-LIR lowering state, caches, type/layout/enum resolution, and IR/SSA builders.
import lir::lower::body as *;
import lir::lower::expr as *;
import lir::lower::stmt as *;
import lir::lower::unit as *;
import lir::lower::wrappers as *;
import lir::ir as *;
import ast::ast as *;
import emit::cemit as cbe;
import emit::mangle as mbe;
import ir::core as irc;
import ir::interp as iri;
import ir::layout as lay;
import module::loader as loader;
import target::table as tgt;
import utils::opt_report as optr;
import stdlib;
import bindgen::bindgen as bg;

// Dispatch byte selecting the runtime SIMD copy level (`0` = build features until initialized by `driver::emit::native_registry`).
pub(module) const SIMD_LV: str = "__sc_simd_lv";
// Embedded dot prevents collision with any user-defined symbol name.
pub(module) const COUNTER_PREFIX: str = "__sc_bc.";
pub(module) const BH_PREFIX: str = "__sc_bh.";

pub(module) const PROF_COLD: u64 = 64;

pub(module) const VC_ZST: u8 = 0;
pub(module) const VC_SCALAR: u8 = 1;
pub(module) const VC_MEM: u8 = 2;

// Lowered value classification and memory layout for a resolved Core IR type.
pub(module) struct TyI {
    pub(package) cls: u8, // VC_ZST, VC_SCALAR, or VC_MEM
    pub(package) mty: u8, // LIR scalar/vector type when `cls == VC_SCALAR`, else `T_NONE`
    pub(package) size: u32,
    pub(package) align: u32,
}

extend TyI as Copy {}

pub(module) const LK_VAR: u8 = 0;
pub(module) const LK_MEM: u8 = 1;
pub(module) const SHARE_MAX: usize = 64;
pub(module) const LK_ZST: u8 = 2;
pub(module) const LK_STATIC: u8 = 3;
pub(module) const LK_CAP: u8 = 4;
const FIELD_LISTS: usize = 16;

// Per-local storage mapping chosen before lowering a Core IR body.
pub(module) struct LInfo {
    pub(package) kind: u8, // LK_VAR, LK_MEM, LK_ZST, LK_STATIC, or LK_CAP
    pub(package) byref: bool, // capture slot holds a pointer to the captured local
    pub(package) ti: TyI,
    pub(package) var: u32, // Braun SSA variable index when `kind == LK_VAR`
    pub(package) addr: Value, // entry stack-slot address when `kind == LK_MEM`
}

extend LInfo as Copy {}

// Draft SSA phi node allocated during Braun construction before `finish` converts it to a block parameter.
pub(module) struct Phi {
    pub(package) blk: u32,
    pub(package) var: u32,
    pub(package) ty: u8,
    pub(package) ops: u32, // start index in `Lower.phi_ops`
    pub(package) nops: u32,
    pub(package) repl: Value, // trivial replacement value, or `VNONE` if kept
}

extend Phi as Copy {}

// Deferred CFG edge recorded during lowering so `finish` can append resolved phi arguments.
pub(module) struct DEdge {
    pub(package) to: u32, // LIR edge handle in `Body.pool`
    pub(package) src: u32, // Core IR predecessor block id
    pub(package) dst: u32, // Core IR successor block id
}

extend DEdge as Copy {}

// Tag bit distinguishing draft phi values before `finish` converts them to block parameters.
pub(module) const PHI_TAG: u32 = 0x40000000;

/// Recorded lowering failure for a function or data item that fell back to C emission.
pub(package) struct LFail {
    pub(package) sym: String,
    pub(package) why: str<'static>,
}

/// Lowered `@test` entry point registered for LIR evaluator comparison against CTFE.
pub(package) struct LTest {
    pub(package) sym: String,
    pub(package) m: ModuleId,
    pub(package) node: NodeId,
}

pub(module) const CTFE_PROBE_STEPS: u32 = 1 << 18;
pub(module) const EVAL_STEPS: u64 = 1 << 21;
pub(module) const FROZEN_DEPTH: u32 = 8;
// High 11 bits count down from 2048 so decrementing by `TICK_STEP` wraps to 0 on the cold-path trigger.
pub(module) const TICK_SHIFT: u64 = 21;
pub(module) const TICK_STEP: u64 = 1 << TICK_SHIFT;

/// CTFE outcome for test `(m, node)` captured before function ASTs are freed.
pub(package) struct CtfeRes {
    pub(package) m: ModuleId,
    pub(package) node: NodeId,
    pub(package) kind: u8,
    pub(package) msg: String, /// copied out of the interpreter arena reused across runs
    pub(package) line: u32,
    pub(package) col: u32,
    pub(package) ffi: bool, /// stopped at an extern call CTFE does not model
    pub(package) panics: bool, /// `@test(should_panic)`
}
/// Per-emitter Core IR to LIR lowering state accumulating into `pkg`.
pub(package) struct Lower {
    pub(package) pkg: Package,
    pub(package) fails: Vector<LFail>,
    pub(package) tests: Vector<LTest>,
    pub(module) pend: Vector<u32>,
    pub(module) pend_c: str<'static>,
    pub(module) pend_dyn: Vector<u64>,
    pub(module) pend_name: String,
    pub(module) fails_seen: usize,
    pub(package) conly: Vector<u32>, /// units forced onto the C path due to missing LIR or C-only items
    pub(package) conly_why: Vector<String>,
    pub(package) ctfe: Vector<CtfeRes>,
    pub(package) wrap: bool,
    pub(package) strict: bool,
    pub(package) counts: bool,
    pub(package) branch_hints: bool,
    pub(package) sample_profile: bool,
    pub(package) relaxed_acquire: bool,
    pub(package) rt_counts_mod: i32, /// `std::rt::counts` module id, or -1 when absent (skipped by instrumentation)
    pub(package) rt_branch_hints_mod: i32, /// `std::rt::branch_hints` module id, or -1 when absent
    pub(package) rt_sampler_mod: i32, /// `std::rt::sampler` module id, or -1 when absent
    pub(package) prof: Map<u64, Vector<u64>>, /// training-run block counts (`SC_PROFILE_USE`) keyed by function hash
    pub(package) prof_bad: bool,
    pub(package) nbodies: u64,
    pub(module) err: str<'static>,
    pub(module) dump: String,
    pub(module) dbg: bool,
    pub(module) drop_noinline: bool,
    pub(module) ctr: u32,
    pub(module) m: ModuleId,
    pub(module) file: u32,
    pub(module) fids: Vector<u32>,
    pub(module) b: Body,
    pub(module) li: Vector<LInfo>,
    pub(module) cc: LCaches,
    pub(module) tg: Vector<Map<u64, TyI>>,
    pub(module) tg_ids: Map<u64, Vector<u32>>,
    pub(module) tg_envs: Vector<Vector<mbe::MSub>>,
    pub(module) tg_mac: Vector<bool>,
    pub(module) tg_gen: u64,
    pub(module) tg_mg: usize,
    pub(module) tg_env: u32,
    pub(module) attr_seen: Set<u32>,
    pub(module) fenum: EnumL,
    pub(module) dropped: Vector<bool>,
    pub(module) lms: Vector<lay::MemberAt>,
    pub(module) bm: ModuleId,
    pub(module) fl_depth: u32,
    pub(module) pmty: u8,
    pub(module) psgn: bool,
    pub(module) ind_m: ModuleId,
    pub(module) ind_t: TypeId,
    pub(module) binds: Vector<mbe::MSub>,
    pub(module) td: Tidy,
    pub(module) lays: Map<u64, u32>,
    pub(module) var_ty: Vector<u8>,
    pub(module) spc: u32,
    pub(module) tick_val: Value,
    pub(module) defs: Map<u64, Value>,
    pub(module) cv: Vector<u64>,
    pub(module) view: u32,
    pub(module) rpo: Vector<u32>,
    pub(module) idom: Vector<u32>,
    pub(module) hdr_before: Vector<u32>,
    pub(module) wpos: Vector<Vector<u32>>,
    pub(module) phis: Vector<Phi>,
    pub(module) phi_ops: Vector<Value>,
    pub(module) lblk: Vector<u32>,
    pub(module) npred: Vector<u32>,
    pub(module) preds: Vector<u32>,
    pub(module) sat: Vector<u32>,
    pub(module) sl: Vector<u32>,
    pub(module) hints: Vector<u64>,
    pub(module) edges: Vector<DEdge>,
    pub(module) cur: u32,
    pub(module) virt: u32,
    pub(module) panics: Map<u64, u32>,
    pub(module) pan_list: Vector<u64>,
    pub(module) pan_loc: Vector<u32>,
    pub(module) sym_map: Map<u32, u32>,
    pub(module) zeros: Map<u32, Value>,
    pub(module) loc: u32,
    pub(module) loc_m: ModuleId,
    pub(module) loc_line: u32,
    pub(module) ret_ptr: Value,
    pub(module) env: Value,
    pub(module) noret: bool,
    pub(module) scratch: Vector<u32>,
    pub(module) sbuf: String,
    pub(module) escaped: Vector<bool>,
    pub(module) fresh: u32,
    pub(module) order: Vector<u32>,
    pub(module) opt: bool,
    pub(module) ret_off: Vector<u32>,
    pub(module) str_len: u64,
    pub(module) hint: TyI,
    pub(module) upack: Map<u32, u64>,
    pub(module) uoffs: Vector<u32>,
    pub(module) ti_pure: Vector<u32>,
    pub(module) ti_ref: Vector<u32>,
    pub(module) ti_sums: Vector<iri::TiSummary>,
    pub(module) ti_fidx: [u32; 12],
    pub(module) ls: LScratch,
    pub(module) lent: bool,
    pub(module) rep_fn: String,
    pub(module) rep_batch: Vector<optr::Entry>,
    pub(module) bh_fn: String,
    pub(module) bh_seq: u32,
    pub(module) bh_skip: bool,
    pub(module) rs_pts: Vector<TypeId>,
    pub(module) rs_rts: Vector<TypeId>,
    pub(module) rs_ptys: Vector<u32>,
    pub(module) rs_body: Body,
    pub(module) rs_lays: Map<u64, u32>,
    pub(module) rs_offs: Vector<u32>,
    pub(module) pre_defs_init: bool,
    pub(module) str_def_mod: ModuleId,
    pub(module) str_def_node: NodeId,
    pub(module) slice_def_mod: ModuleId,
    pub(module) slice_def_node: NodeId,
    pub(module) slicemut_def_mod: ModuleId,
    pub(module) slicemut_def_node: NodeId,
    pub(module) vec_def_mod: ModuleId,
    pub(module) vec_def_node: NodeId,
}

extend Lower {
    pub(package) fn new(ptr_bytes: u32, wrap: bool) Lower {
        return Lower {
            pkg: Package::new(ptr_bytes),
            wrap: wrap,
            rt_counts_mod: -1,
            rt_branch_hints_mod: -1,
            rt_sampler_mod: -1,
            ctr: NONE,
            dump: stdlib::get_env("SC_LIR_DUMP").unwrap_or(String::new()),
            b: Body::new(),
            cc: LCaches::new(),
            tg_env: NONE,
            ind_t: TYPE_NONE,
            spc: NONE,
            tick_val: VNONE,
            loc_line: NONE,
            ret_ptr: VNONE,
            env: VNONE,
            fresh: NONE,
            hint: TyI { cls: VC_ZST, mty: T_NONE, size: 0, align: 1 },
            rs_body: Body::new(),
            str_def_node: NODE_NONE,
            slice_def_node: NODE_NONE,
            slicemut_def_node: NODE_NONE,
            vec_def_node: NODE_NONE,
        };
    }

    pub(module) const fn p(c: &cbe::CEmit) &'static loader::Package {
        // Safety: `c.pkg` outlives emission borrows and lowering only reads the package and module ASTs.
        return unsafe &*c.pkg;
    }

    pub(module) const fn ast(c: &cbe::CEmit, m: ModuleId) &'static Ast {
        return Lower::p(c).module_syntax(m);
    }

    pub(module) fn file_of(self: &mut Self, c: &cbe::CEmit, m: ModuleId) u32 {
        while self.fids.len() <= m as usize {
            self.fids.push(NONE);
        }
        if self.fids[m as usize] == NONE {
            self.fids[m as usize] = self.pkg.add_file(&Lower::p(c).modules.at(m as usize).file);
        }
        return self.fids[m as usize];
    }

    // Final type ids are globally unique across modules; provisional ids require module disambiguation.
    pub(module) const fn tkey(c: &cbe::CEmit, m: ModuleId, t: TypeId) u64 {
        if (t & TYPE_PROV) == 0 && Lower::ast(c, m).gt.p != null {
            return 1u64 << 63 | t as u64;
        }
        return m as u64 << 32 | t as u64;
    }

    pub(module) const fn ptr_int(self: &Self) u8 {
        return ast::pick(self.pkg.ptr_bytes == 8, T_I64, T_I32);
    }

    pub(module) const fn fail(self: &mut Self, why: str<'static>) bool {
        if self.err.len() == 0 {
            self.err = why;
        }
        return false;
    }

    pub(module) fn ty(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, t: TypeId, out: &mut TyI) bool {
        if t == TYPE_NONE {
            *out = TyI { cls: VC_ZST, mty: T_NONE, size: 0, align: 1 };
            return true;
        }
        let key = Lower::tkey(c, m, t);
        switch self.cc.tcache.get(&key) {
            Some(v) => {
                *out = *v;
                return true;
            },
            None => {},
        }
        let env = self.env_of(c);
        switch self.tg[env as usize].get(&key) {
            Some(v) => {
                *out = *v;
                return true;
            },
            None => {},
        }
        if !self.ty_raw(c, m, t, out) {
            return false;
        }
        if Lower::same_in_every_body(c, m, t) {
            self.cc.tcache.insert(key, *out);
        } else if self.env_of(c) == env {
            self.tg.index_mut(env as usize).insert(key, *out);
        }
        return true;
    }

    fn env_of(self: &mut Self, c: &cbe::CEmit) u32 {
        let mg = ((&c.mg) as *const mbe::Mangler) as usize;
        let gen = c.mg.subs_gen();
        if gen == self.tg_gen && mg == self.tg_mg && self.tg_env != NONE {
            return self.tg_env;
        }
        let subs = &c.mg.subs;
        let mac = c.mg.macro_on;
        let mut h = 0xCBF29CE484222325u64 ^ mac as u64;
        for i in 0..subs.len() {
            let s = subs[i];
            h = (h ^ s.pm as u64 << 48 ^ s.pnode as u64 << 16 ^ s.lim as u64).wrapping_mul(0x100000001B3);
            h = (h ^ s.am as u64 << 32 ^ s.at as u64).wrapping_mul(0x100000001B3);
        }
        let mut id = NONE;
        if let Some(ids) = self.tg_ids.get(&h) {
            for j in 0..ids.len() {
                let e = &self.tg_envs[ids[j] as usize];
                let mut same = self.tg_mac[ids[j] as usize] == mac && e.len() == subs.len();
                for i in 0..subs.len() {
                    if !same {
                        break;
                    }
                    let (x, y) = (e[i], subs[i]);
                    same = x.pm == y.pm && x.pnode == y.pnode && x.am == y.am && x.at == y.at && x.lim == y.lim;
                }
                if same {
                    id = ids[j];
                    break;
                }
            }
        }
        if id == NONE {
            id = self.tg_envs.len() as u32;
            self.tg_envs.push(mbe::subs_copy(subs));
            self.tg_mac.push(mac);
            self.tg.push(Map::<u64, TyI>::new());
            if let Some(ids) = self.tg_ids.get_mut(&h) {
                ids.push(id);
            } else {
                let mut v = Vector::<u32>::new();
                v.push(id);
                self.tg_ids.insert(h, v);
            }
        }
        self.tg_gen = gen;
        self.tg_mg = mg;
        self.tg_env = id;
        return id;
    }

    // Capturing closures are excluded because their environment depends on the enclosing instance's bindings.
    pub(module) fn same_in_every_body(c: &mut cbe::CEmit, m: ModuleId, t: TypeId) bool {
        let a = Lower::ast(c, m);
        if !a.type_concrete(t) {
            return false;
        }
        let y = *a.type_at(t);
        if y.kind != TypeKind::TYPE_FUNCTION || y.fn_sig() {
            return true;
        }
        let mut tys = Vector::<TypeId>::new();
        let mut by_ref: u64 = 0;
        return !Lower::ast(c, y.module).closure_env(y.as_data.decl, &mut tys, &mut by_ref);
    }

    fn ty_raw(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, t: TypeId, out: &mut TyI) bool {
        let mut rm = m;
        let mut rt = t;
        let mut env: usize = 0;
        if !c.mg.resolve_env(m, t, &mut rm, &mut rt, &mut env) {
            rm = m;
            rt = t;
            env = c.mg.subs.len();
        }
        let y = *Lower::ast(c, rm).type_at(rt);
        let pb = self.pkg.ptr_bytes;
        let ptr = TyI { cls: VC_SCALAR, mty: T_PTR, size: pb, align: pb };
        if y.kind == TypeKind::TYPE_BUILTIN {
            let bt = y.builtin();
            *out = if bt == BuiltinType::BT_VOID {
                TyI { cls: VC_ZST, mty: T_NONE, size: 0, align: 1 }
            } else if bt == BuiltinType::BT_C32 {
                TyI { cls: VC_MEM, mty: T_NONE, size: 8, align: 4 }
            } else if bt == BuiltinType::BT_C64 {
                TyI { cls: VC_MEM, mty: T_NONE, size: 16, align: 8 }
            } else if bt == BuiltinType::BT_VALIST {
                let vb = tgt::callconv_of(Lower::p(c).build_target, Lower::p(c).arch).va_list_bytes as u32;
                TyI { cls: VC_MEM, mty: T_NONE, size: vb, align: pb }
            } else {
                let mt = self.builtin_mty(bt);
                TyI { cls: VC_SCALAR, mty: mt, size: type_bytes(mt, pb), align: type_bytes(mt, pb) }
            };
            return true;
        }
        if y.kind == TypeKind::TYPE_NEVER {
            *out = TyI { cls: VC_ZST, mty: T_NONE, size: 0, align: 1 };
            return true;
        }
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE {
            *out = ptr;
            return true;
        }
        if y.kind == TypeKind::TYPE_DYN || y.kind == TypeKind::TYPE_SLICE {
            *out = TyI { cls: VC_MEM, mty: T_NONE, size: 2 * pb, align: pb };
            return true;
        }
        if y.kind == TypeKind::TYPE_FUNCTION {
            let mut tys = Vector::<TypeId>::new();
            let mut by_ref: u64 = 0;
            if !y.fn_sig() && Lower::ast(c, y.module).closure_env(y.as_data.decl, &mut tys, &mut by_ref) {
                let h0 = c.mg.hide_from(env, rm, rt);
                let ok = self.mem_ty(c, rm, rt, out);
                c.mg.unhide(h0);
                return ok;
            }
            *out = ptr;
            return true;
        }
        if y.kind == TypeKind::TYPE_SIMD || y.kind == TypeKind::TYPE_MASK {
            let n = c.mg.arr_len(rm, &y);
            if n < 1 {
                return self.fail("vector-lanes");
            }
            if y.kind == TypeKind::TYPE_MASK {
                let mt = if n <= 8 {
                    T_I8
                } else if n <= 16 {
                    T_I16
                } else if n <= 32 {
                    T_I32
                } else {
                    T_I64
                };
                *out = TyI { cls: VC_SCALAR, mty: mt, size: type_bytes(mt, pb), align: type_bytes(mt, pb) };
                return true;
            }
            let mut el = TyI { cls: 0 };
            if !self.ty(c, rm, y.as_data.arr.elem, &mut el) || el.cls != VC_SCALAR || el.mty == T_PTR || is_vec(el.mty) {
                return self.fail("vector-lane-type");
            }
            let vt = vec_type(el.mty, n as u32);
            let lo = c.mg.layout_sub(rm, rt);
            if vt == T_NONE || !lo.ok {
                return self.fail("vector-type");
            }
            *out = TyI { cls: VC_SCALAR, mty: vt, size: lo.size as u32, align: lo.align as u32 };
            return true;
        }
        let bi = Lower::bare(c, rm, rt);
        if bi != 0 {
            let n = (bi & ~ast::ENUM_INT_SIGNED) as u32;
            *out = TyI {
                cls: VC_SCALAR,
                mty: ast::pick(n == 1, T_I8, ast::pick(n == 2, T_I16, T_I32)),
                size: n,
                align: n,
            };
            return true;
        }
        if y.kind == TypeKind::TYPE_OPAQUE {
            if !self.mem_ty(c, rm, rt, out) {
                return false;
            }
            let k = Lower::p(c).opaque_cls.get(&(y.module as u64 << 32 | y.as_data.decl as u64));
            let cl = if k.is_some() {
                *k.unwrap()
            } else {
                bg::SC_NONE
            };
            let n = out.size;
            let el = switch cl {
                bg::SC_V8 => T_I8,
                bg::SC_V16 => T_I16,
                bg::SC_V32 => T_I32,
                bg::SC_V64 => T_I64,
                bg::SC_VF32 => T_F32,
                bg::SC_VF64 => T_F64,
                _ => T_NONE,
            };
            let eb = ast::pick(el == T_NONE, 0u32, type_bytes(el, pb));
            let mt = if cl == bg::SC_INT && n <= 8 && (n & n - 1) == 0 {
                ast::pick(n == 8, T_I64, ast::pick(n == 4, T_I32, ast::pick(n == 2, T_I16, T_I8)))
            } else if cl == bg::SC_F32 && n == 4 {
                T_F32
            } else if cl == bg::SC_F64 && n == 8 {
                T_F64
            } else if eb != 0 && n >= 2 * eb && n / eb <= 64 && (n & n - 1) == 0 {
                vec_type(el, n / eb)
            } else {
                T_NONE
            };
            if mt != T_NONE && is_vec(mt) {
                *out = TyI { cls: VC_SCALAR, mty: mt, size: n, align: out.align };
            } else if mt != T_NONE && out.align == n {
                *out = TyI { cls: VC_SCALAR, mty: mt, size: n, align: n };
            }
            return true;
        }
        if y.kind == TypeKind::TYPE_ARRAY || y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM || y.kind == TypeKind::TYPE_INSTANCE {
            return self.mem_ty(c, rm, rt, out);
        }
        self.debug_ty(c, "type", rm, rt);
        return self.fail("type");
    }

    fn mem_ty(self: &mut Self, c: &mut cbe::CEmit, rm: ModuleId, rt: TypeId, out: &mut TyI) bool {
        let mut lo = c.mg.layout_sub(rm, rt);
        let y = *Lower::ast(c, rm).type_at(rt);
        let fun = y.kind == TypeKind::TYPE_FUNCTION;
        if !lo.ok && y.kind == TypeKind::TYPE_ARRAY && !lo.big {
            let n = c.mg.arr_len(rm, &y);
            let mut ei = TyI { cls: 0 };
            if n < 0 || !self.ty(c, rm, y.as_data.arr.elem, &mut ei) {
                return false;
            }
            lo = lay::Layout { ok: true, size: n as u64 * ei.size as u64, align: ei.align };
        } else if !lo.ok && (!lo.unbound || fun) && !lo.big {
            lo = self.fields_layout(c, rm, rt);
        }
        if !lo.ok || lo.size > 0x7FFFFFFF {
            self.debug_ty(c, "layout", rm, rt);
            return self.fail("layout");
        }
        if lo.size == 0 {
            *out = TyI { cls: VC_ZST, mty: T_NONE, size: 0, align: lo.align as u32 };
            return true;
        }
        *out = TyI { cls: VC_MEM, mty: T_NONE, size: lo.size as u32, align: lo.align as u32 };
        return true;
    }

    pub(module) const fn builtin_mty(self: &Self, bt: BuiltinType) u8 {
        if bt == BuiltinType::BT_BOOL || bt == BuiltinType::BT_CHAR || bt == BuiltinType::BT_I8 || bt == BuiltinType::BT_U8 {
            return T_I8;
        }
        if bt == BuiltinType::BT_I16 || bt == BuiltinType::BT_U16 {
            return T_I16;
        }
        if bt == BuiltinType::BT_I32 || bt == BuiltinType::BT_U32 {
            return T_I32;
        }
        if bt == BuiltinType::BT_I64 || bt == BuiltinType::BT_U64 {
            return T_I64;
        }
        if bt == BuiltinType::BT_ISIZE || bt == BuiltinType::BT_USIZE {
            return self.ptr_int();
        }
        return ast::pick(bt == BuiltinType::BT_F32, T_F32, T_F64);
    }

    pub(module) fn resolved(c: &cbe::CEmit, m: ModuleId, t: TypeId, rm: &mut ModuleId, rt: &mut TypeId) Ty {
        *rm = m;
        *rt = t;
        if !c.mg.resolve(m, t, rm, rt) {
            *rm = m;
            *rt = t;
        }
        return *Lower::ast(c, *rm).type_at(*rt);
    }

    pub(module) fn signed(c: &cbe::CEmit, m: ModuleId, t: TypeId) bool {
        let mut rm = m;
        let mut rt = t;
        let mut y = Lower::resolved(c, m, t, &mut rm, &mut rt);
        if y.kind == TypeKind::TYPE_SIMD {
            y = Lower::resolved(c, rm, y.as_data.arr.elem, &mut rm, &mut rt);
        }
        if y.kind == TypeKind::TYPE_ENUM || y.kind == TypeKind::TYPE_INSTANCE {
            let bi = Lower::bare(c, rm, rt);
            return bi == 0 || (bi & ast::ENUM_INT_SIGNED) != 0;
        }
        if y.kind != TypeKind::TYPE_BUILTIN {
            return false;
        }
        let bt = y.builtin();
        return bt == BuiltinType::BT_I8 || bt == BuiltinType::BT_I16 || bt == BuiltinType::BT_I32 || bt == BuiltinType::BT_I64 || bt == BuiltinType::BT_ISIZE;
    }

    fn bare(c: &cbe::CEmit, rm: ModuleId, rt: TypeId) u8 {
        let y = *Lower::ast(c, rm).type_at(rt);
        let mut d = DefId { module: y.module, node: y.as_data.decl };
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *Lower::ast(c, rm).instance(y.as_data.inst);
            d = DefId { module: it.module, node: it.decl };
        } else if y.kind != TypeKind::TYPE_ENUM {
            return 0;
        }
        let da = Lower::ast(c, d.module);
        if da.at_const(d.node).kind != NodeKind::NODE_ENUM || da.enum_has_payload(d.node) {
            return 0;
        }
        return lay::bare_int(Lower::p(c), d.module, d.node);
    }

    pub(module) fn builtin(c: &cbe::CEmit, m: ModuleId, t: TypeId) BuiltinType {
        if t == TYPE_NONE {
            return BT_VOID;
        }
        let mut rm = m;
        let mut rt = t;
        let y = Lower::resolved(c, m, t, &mut rm, &mut rt);
        if y.kind != TypeKind::TYPE_BUILTIN {
            return BT_VOID;
        }
        return y.builtin();
    }

    pub(module) fn agg_name(c: &cbe::CEmit, rm: ModuleId, rt: TypeId) str<'static> {
        let y = *Lower::ast(c, rm).type_at(rt);
        let mut dm = rm;
        let mut dn = NODE_NONE;
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            dm = y.module;
            dn = y.as_data.decl;
        } else if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *Lower::ast(c, rm).instance(y.as_data.inst);
            dm = it.module;
            dn = it.decl;
        } else {
            return "";
        }
        let a = Lower::ast(c, dm);
        let n = a.at_const(dn);
        if n.kind != NodeKind::NODE_STRUCT && n.kind != NodeKind::NODE_ENUM {
            return "";
        }
        let sp = a.at_const(a.ext_name(dn)).as_data.name.text;
        return Lower::p(c).modules.at(dm as usize).source.as_str().slice(sp.start as usize, sp.end as usize);
    }

    pub(module) fn int128(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, t: TypeId) bool {
        let (gm, gt) = self.grounded(c, m, t);
        return c.mg.c128_kind(gm, gt) != 0;
    }

    // On SysV AMD64, `va_list` is a 1-element array (`__va_list_tag[1]`) that decays to a pointer in parameter position.
    pub(module) fn is_sysv_valist(c: &cbe::CEmit, m: ModuleId, t: TypeId) bool {
        return Lower::builtin(c, m, t) == BuiltinType::BT_VALIST && tgt::callconv_of(
            Lower::p(c).build_target,
            Lower::p(c).arch,
        ).name == "sysv";
    }

    pub(module) fn param_sig(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, t: TypeId, ti: TyI) u32 {
        if Lower::is_array(c, m, t) || Lower::is_sysv_valist(c, m, t) {
            return T_PTR;
        }
        return AGG | self.layout_of(c, m, t, ti);
    }

    pub(module) fn param_code(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, t: TypeId, ti: TyI) u32 {
        if ti.cls == VC_SCALAR {
            return sig_code(ti.mty, Lower::signed(c, m, t));
        }
        return self.param_sig(c, m, t, ti);
    }

    pub(module) fn rets_code(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, rts: &Vector<TypeId>) u32 {
        if rts.len() > 1 {
            let lt = self.pack(c, m, rts);
            if lt == NONE {
                return ast::pick(self.err.len() != 0, NONE, T_NONE);
            }
            return AGG | lt;
        }
        if rts.len() == 0 {
            return T_NONE;
        }
        let mut ti = TyI { cls: 0 };
        if !self.ty(c, m, rts[0], &mut ti) {
            return NONE;
        }
        if ti.cls == VC_SCALAR {
            return ret_code(c, m, rts[0], ti.mty);
        }
        if ti.cls == VC_MEM {
            return AGG | self.layout_of(c, m, rts[0], ti);
        }
        return T_NONE;
    }

    // Records non-generic function signatures in `Package::decls` so typed-pointer backends (Wasm) know the
    // callee signature when the defining unit is replayed from the TU cache without a body in this package.
    pub(module) fn ref_sig(self: &mut Self, c: &mut cbe::CEmit, k: u32, m: ModuleId, f: NodeId) bool {
        self.ref_attrs(c, k, m, f);
        if self.pkg.syms[k as usize].sig != NONE {
            return true;
        }
        let a = Lower::ast(c, m);
        let fd = a.ext(f).function;
        let mut pts = replace(&mut self.rs_pts, Vector::<TypeId>::new());
        let mut rts = replace(&mut self.rs_rts, Vector::<TypeId>::new());
        let mut ptys = replace(&mut self.rs_ptys, Vector::<u32>::new());
        let mut rbody = replace(&mut self.rs_body, Body::empty());
        let mut rlays = replace(&mut self.rs_lays, Map::<u64, u32>::new());
        let mut roffs = replace(&mut self.rs_offs, Vector::<u32>::new());
        pts.truncate(0);
        for i in 0..fd.params.len {
            pts.push(a.type_of(a.list(fd.params)[i as usize]));
        }
        rts.truncate(0);
        for i in 0..fd.returns.len {
            let rn = a.list(fd.returns)[i as usize];
            let n = a.at_const(rn);
            rts.push(a.type_of(ast::pick(n.kind == NodeKind::NODE_PARAMETER, n.as_data.parameter.ty, rn)));
        }
        let variadic = fd.is_variadic();
        rbody.clear();
        rlays.clear_keeping(KEEP_SLOTS);
        roffs.truncate(0);
        let cur = replace(&mut self.b, rbody);
        let lays = replace(&mut self.lays, rlays);
        let offs = replace(&mut self.ret_off, roffs);
        ptys.truncate(0);
        let mut ok = true;
        for i in 0..pts.len() {
            let mut ti = TyI { cls: 0 };
            ok = ok && self.ty(c, m, pts[i], &mut ti);
            if ok && ti.cls != VC_ZST {
                ptys.push(self.param_code(c, m, pts[i], ti));
            }
        }
        let ret = if ok {
            self.rets_code(c, m, &rts)
        } else {
            NONE
        };
        if ret != NONE {
            self.b.sig = self.b.signature(ptys[0..ptys.len()], ptys.len() as u32, variadic, ret);
        }
        let d = replace(&mut self.b, cur);
        self.rs_lays = replace(&mut self.lays, lays);
        self.rs_offs = replace(&mut self.ret_off, offs);
        self.rs_pts = pts;
        self.rs_rts = rts;
        self.rs_ptys = ptys;
        if ret == NONE {
            self.rs_body = d;
            return false;
        }
        self.pkg.decls.push(d.compact());
        self.rs_body = d;
        self.pkg.syms.index_mut(k as usize).sig = self.pkg.decls.len() as u32 - 1;
        return true;
    }

    pub(module) const fn is_int_bt(bt: BuiltinType) bool {
        return bt == BuiltinType::BT_I8 || bt == BuiltinType::BT_I16 || bt == BuiltinType::BT_I32 || bt == BuiltinType::BT_I64 || bt == BuiltinType::BT_ISIZE || bt == BuiltinType::BT_U8 || bt == BuiltinType::BT_U16 || bt == BuiltinType::BT_U32 || bt == BuiltinType::BT_U64 || bt == BuiltinType::BT_USIZE || bt == BuiltinType::BT_CHAR;
    }

    pub(module) fn is_str(c: &cbe::CEmit, m: ModuleId, t: TypeId) bool {
        let mut rm = m;
        let mut rt = TYPE_NONE;
        let y = Lower::resolved(c, m, t, &mut rm, &mut rt);
        return y.kind == TypeKind::TYPE_STRUCT && Lower::decl_name(c, y.module, y.as_data.decl) == "str";
    }

    pub(module) fn is_array(c: &cbe::CEmit, m: ModuleId, t: TypeId) bool {
        let mut rm = m;
        let mut rt = TYPE_NONE;
        return t != TYPE_NONE && Lower::resolved(c, m, t, &mut rm, &mut rt).kind == TypeKind::TYPE_ARRAY;
    }

    // Aggregates exceeding 64 bytes or nesting past depth 32 leave `leaves` empty so `abi::unknown_class` takes over.
    pub(module) fn layout_of(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, t: TypeId, ti: TyI) u32 {
        let mut leaves = replace(&mut self.ls.lo_leaves, Vector::<(u32, u8)>::new());
        leaves.truncate(0);
        if ti.size <= 64 {
            let (gm, gt) = self.grounded(c, m, t);
            let key = Lower::tkey(c, gm, gt);
            if let Some(v) = self.cc.lcache.get(&key) {
                let at = (*v >> 32) as usize;
                leaves.extend_from_slice(self.cc.lpool[at..at + (*v & 0xFFFFFFFF) as usize]);
            } else {
                if !self.leaves(c, m, t, 0, &mut leaves, 0) {
                    leaves.truncate(0);
                }
                if self.err.len() == 0 && Lower::same_in_every_body(c, gm, gt) {
                    self.cc.lcache.insert(key, self.cc.lpool.len() as u64 << 32 | leaves.len() as u64);
                    self.cc.lpool.extend_copy(&leaves);
                }
            }
        }
        let r = self.layout(ti.size, log2(ti.align), &leaves);
        self.ls.lo_leaves = leaves;
        return r;
    }

    pub(module) fn layout(self: &mut Self, size: u32, al_log2: u32, leaves: &Vector<(u32, u8)>) u32 {
        let mut h = size as u64 << 8 | al_log2 as u64;
        for k in 0..leaves.len() {
            h = (h ^ (leaves[k].0 as u64 << 8 | leaves[k].1 as u64)).wrapping_mul(0x100000001B3u64);
        }
        if let Some(at) = self.lays.get(&h) {
            let l = (*at) as usize;
            let mut same = self.b.pool[l] == size && self.b.pool[l + 1] == al_log2 && self.b.pool[l + 2] as usize == leaves.len();
            for k in 0..leaves.len() {
                same = same && self.b.pool[l + 3 + 2 * k] == leaves[k].0 && self.b.pool[l + 4 + 2 * k] == leaves[k].1 as u32;
            }
            if same {
                return *at;
            }
        }
        let at = self.b.layout(size, al_log2, leaves[0..leaves.len()]);
        if !self.lays.contains_key(&h) {
            self.lays.insert(h, at);
        }
        return at;
    }

    fn push_leaf(out: &mut Vector<(u32, u8)>, off: u32, mty: u8) {
        for k in 0..out.len() {
            if out[k].0 == off && out[k].1 == mty {
                return;
            }
        }
        out.push((off, mty));
    }

    fn rec_leaves(lay: str, ti: TyI, off: u32, out: &mut Vector<(u32, u8)>) bool {
        let mut it = lay.split(" ");
        let size = it.next().unwrap_or("").parse_u64().unwrap_or(0);
        let align = it.next().unwrap_or("").parse_u64().unwrap_or(0);
        if size != ti.size as u64 || align != ti.align as u64 {
            return false;
        }
        while let Some(w) = it.next() {
            let at = w.slice(0, w.len() - 1).parse_u64().unwrap_or(0) as u32;
            let mty = switch w.byte_at(w.len() - 1) {
                b'b' => T_I8,
                b'h' => T_I16,
                b'w' => T_I32,
                b'q' => T_I64,
                b'f' => T_F32,
                b'd' => T_F64,
                _ => T_PTR,
            };
            Lower::push_leaf(out, off + at, mty);
        }
        return true;
    }

    pub(module) fn leaves(
        self: &mut Self,
        c: &mut cbe::CEmit,
        m: ModuleId,
        t: TypeId,
        off: u32,
        out: &mut Vector<(u32, u8)>,
        depth: u32,
    ) bool {
        if depth > 32 {
            return false;
        }
        let mut ti = TyI { cls: 0 };
        if !self.ty(c, m, t, &mut ti) {
            return false;
        }
        if ti.cls == VC_ZST {
            return true;
        }
        if ti.cls == VC_SCALAR {
            Lower::push_leaf(out, off, ti.mty);
            return true;
        }
        let mut rm = m;
        let mut rt = t;
        let y = Lower::resolved(c, m, t, &mut rm, &mut rt);
        // `i128`/`u128` unwrap to `T_I128` at top level and on wasm32 (Basic C ABI); 64-bit aggregates pass them as 8-byte limbs.
        if (depth == 0 || self.pkg.ptr_bytes == 4) && ti.size == 16 && self.int128(c, rm, rt) {
            Lower::push_leaf(out, off, T_I128);
            return true;
        }
        if y.kind == TypeKind::TYPE_BUILTIN {
            let bt = y.builtin();
            let ft = ast::pick(bt == BuiltinType::BT_C32, T_F32, T_F64);
            if bt == BuiltinType::BT_C32 || bt == BuiltinType::BT_C64 {
                Lower::push_leaf(out, off, ft);
                Lower::push_leaf(out, off + ti.size / 2, ft);
                return true;
            }
            for k in 0..ti.size / self.pkg.ptr_bytes {
                Lower::push_leaf(out, off + k * self.pkg.ptr_bytes, T_PTR);
            }
            return true;
        }
        if y.kind == TypeKind::TYPE_DYN || y.kind == TypeKind::TYPE_SLICE {
            Lower::push_leaf(out, off, T_PTR);
            Lower::push_leaf(
                out,
                off + self.pkg.ptr_bytes,
                ast::pick(y.kind == TypeKind::TYPE_DYN, T_PTR, self.ptr_int()),
            );
            return true;
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            let n = c.mg.arr_len(rm, &y);
            let mut el = TyI { cls: 0 };
            if n < 0 || !self.ty(c, rm, y.as_data.arr.elem, &mut el) || el.size == 0 {
                return el.size == 0 && n >= 0;
            }
            for k in 0..n as u32 {
                if !self.leaves(c, rm, y.as_data.arr.elem, off + k * el.size, out, depth + 1) {
                    return false;
                }
            }
            return true;
        }
        if y.kind == TypeKind::TYPE_OPAQUE {
            let key = y.module as u64 << 32 | y.as_data.decl as u64;
            let k = Lower::p(c).opaque_cls.get(&key);
            if k.is_some() && *k.unwrap() == bg::SC_REC {
                return Lower::rec_leaves(Lower::p(c).opaque_lay.get(&key).unwrap().as_str(), ti, off, out);
            }
            if k.is_none() || *k.unwrap() != bg::SC_VTUPLE || ti.size % 16 != 0 {
                return false;
            }
            for q in 0..ti.size / 16 {
                Lower::push_leaf(out, off + 16 * q, vec_type(T_I8, 16));
            }
            return true;
        }
        let mut fl = self.take_fields();
        if !self.fields_of(c, rm, rt, &mut fl) {
            return false;
        }
        fl.sort_stable_in_place_by(|x: &FieldAt, y: &FieldAt| (x.off > y.off) as i32 - (x.off < y.off) as i32);
        for k in 0..fl.len() {
            let f = fl[k];
            if f.t == TYPE_NONE {
                assert(f.mty != T_NONE, "lir: a member without a type is a scalar");
                Lower::push_leaf(out, off + f.off, f.mty);
            } else if !self.leaves(c, f.m, f.t, off + f.off, out, depth + 1) {
                return false;
            }
        }
        self.give_fields(fl);
        return true;
    }

    // Ground before binding instance parameters so nested type arguments read the outer scope rather than shadowed params.
    pub(module) fn fields_of(self: &mut Self, c: &mut cbe::CEmit, rm0: ModuleId, rt0: TypeId, out: &mut Vector<FieldAt>) bool {
        let (rm, rt) = self.grounded(c, rm0, rt0);
        let key = Lower::tkey(c, rm, rt);
        if let Some(v) = self.cc.fcache.get(&key) {
            let at = (*v >> 32) as usize;
            for k in 0..(*v & 0xFFFFFFFF) as usize {
                out.push(self.cc.fpool[at + k]);
            }
            return true;
        }
        let n0 = out.len();
        if !self.fields_of_i(c, rm, rt, out) {
            return false;
        }
        if Lower::same_in_every_body(c, rm, rt) {
            self.cc.fcache.insert(key, self.cc.fpool.len() as u64 << 32 | (out.len() - n0) as u64);
            for k in n0..out.len() {
                self.cc.fpool.push(out[k]);
            }
            if Lower::is_enum(c, rm, rt) {
                self.cc.ecache.insert(key, self.fenum);
            }
        }
        return true;
    }

    pub(module) fn take_fields(self: &mut Self) Vector<FieldAt> {
        let mut v = self.ls.fls.pop().unwrap_or(Vector::<FieldAt>::new());
        v.truncate(0);
        return v;
    }

    pub(module) fn give_fields(self: &mut Self, v: Vector<FieldAt>) {
        if self.ls.fls.len() < FIELD_LISTS {
            self.ls.fls.push(v);
        }
    }

    pub(module) fn is_enum(c: &cbe::CEmit, rm: ModuleId, rt: TypeId) bool {
        let y = *Lower::ast(c, rm).type_at(rt);
        if y.kind == TypeKind::TYPE_ENUM {
            return true;
        }
        if y.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let it = *Lower::ast(c, rm).instance(y.as_data.inst);
        return Lower::ast(c, it.module).at_const(it.decl).kind == NodeKind::NODE_ENUM;
    }

    fn fields_of_i(self: &mut Self, c: &mut cbe::CEmit, rm: ModuleId, rt: TypeId, out: &mut Vector<FieldAt>) bool {
        let y = *Lower::ast(c, rm).type_at(rt);
        if y.kind == TypeKind::TYPE_FUNCTION {
            let a = Lower::ast(c, y.module);
            let cf = switch a.closure_fact_ref(y.as_data.decl) {
                Some(cf) => *cf,
                None => {
                    return false;
                },
            };
            let caps = a.caps_slice(&cf);
            let cn = c.mg.push_closure_subs(rm, &y);
            let mut off: u32 = 0;
            for k in 0..cf.ncaps {
                let ct = caps[k as usize].ty;
                let mut ti = TyI { cls: 0 };
                if !self.ty(c, y.module, ct, &mut ti) {
                    if cn != 0 {
                        c.mg.pop_subs(cn);
                    }
                    return false;
                }
                if ti.cls == VC_ZST {
                    continue;
                }
                let byref = ((cf.mut_caps | cf.ref_caps) >> k as u64 & 1) != 0;
                let mut fm = y.module;
                let mut ft = TYPE_NONE;
                if !byref {
                    ft = ct;
                    if !c.mg.ground(y.module, ct, y.module, &mut ft) {
                        let _ = c.mg.resolve(y.module, ct, &mut fm, &mut ft);
                    }
                }
                let sz = ast::pick(byref, self.pkg.ptr_bytes, ti.size);
                let al = ast::pick(byref, self.pkg.ptr_bytes, ti.align);
                off = round_up(off, al);
                out.push(
                    FieldAt {
                        m: fm,
                        t: ft,
                        off: off,
                        idx: k,
                        node: NODE_NONE,
                        variant: NODE_NONE,
                        mty: ast::pick(byref, T_PTR, T_NONE),
                    },
                );
                off += sz;
            }
            if cn != 0 {
                c.mg.pop_subs(cn);
            }
            return true;
        }
        let mut dm = rm;
        let mut dn = NODE_NONE;
        let mut nb: usize = 0;
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            dm = y.module;
            dn = y.as_data.decl;
        } else if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *Lower::ast(c, rm).instance(y.as_data.inst);
            dm = it.module;
            dn = it.decl;
            nb = c.mg.push_generics(dm, Lower::ast(c, dm).ext(dn).aggregate.generics, rm, &it);
        } else {
            return false;
        }
        let ok = self.decl_fields(c, dm, dn, out);
        c.mg.pop_subs(nb);
        return ok;
    }

    // Emits members in declaration order (required for drop and operand ordering) with layout-order byte offsets.
    pub(module) fn decl_fields(self: &mut Self, c: &mut cbe::CEmit, dm: ModuleId, dn: NodeId, out: &mut Vector<FieldAt>) bool {
        let a = Lower::ast(c, dm);
        let n = a.at_const(dn);
        let ms = a.ext(dn).aggregate.members;
        if n.kind == NodeKind::NODE_ENUM {
            if !a.enum_has_payload(dn) {
                return false;
            }
            let b0 = self.lms.len();
            let mut bases = Vector::<u32>::new();
            let mut el = EnumL { ok: false };
            if !self.enum_place(c, dm, dn, &mut el, &mut bases, true) {
                self.lms.truncate(b0);
                return false;
            }
            if el.niche.kind == lay::NK_NONE {
                let tag_t = ast::pick(a.enum_tag_is_byte(dn), T_I8, T_I32);
                out.push(
                    FieldAt {
                        m: dm,
                        t: TYPE_NONE,
                        off: 0,
                        idx: 0xFFFFFFFF,
                        node: NODE_NONE,
                        mty: tag_t,
                        variant: NODE_NONE,
                    },
                );
            }
            for i in 0..ms.len {
                let vid = a.list(ms)[i as usize];
                let pl = a.at_const(vid).as_data.variant.payload;
                let base = if bases.len() != 0 {
                    bases[i as usize]
                } else {
                    let mut size: u64 = 0;
                    let mut al: u64 = 1;
                    self.placed(c, dm, pl, true, c.mg.lay.payload_prefix(dm, dn, pl), false, false, &mut size, &mut al)
                };
                if base == NONE {
                    self.lms.truncate(b0);
                    return false;
                }
                for k in 0..pl.len {
                    let pid = a.list(pl)[k as usize];
                    let (gm, gt) = self.grounded(c, dm, a.member_ty(pid));
                    let off = el.payload_off + self.placed_off(base, k);
                    out.push(FieldAt { m: gm, t: gt, off: off, idx: k, node: pid, variant: vid });
                }
                if bases.len() == 0 {
                    self.lms.truncate(base as usize);
                }
            }
            self.lms.truncate(b0);
            self.fenum = el;
            return true;
        }
        let is_union = a.ext_agg(dn).is_union;
        let is_tuple = a.ext_agg(dn).is_tuple;
        let packed = a.attr_of(dn, AttrKind::ATTR_PACKED) != null;
        let mut size: u64 = 0;
        let mut al: u64 = 1;
        let base = self.placed(
            c,
            dm,
            ms,
            is_tuple,
            c.mg.lay.ordered_prefix(dm, dn),
            packed,
            is_union,
            &mut size,
            &mut al,
        );
        if base == NONE {
            return false;
        }
        let mut idx: u32 = 0;
        for i in 0..ms.len {
            let fid = a.list(ms)[i as usize];
            if !is_tuple && a.at_const(fid).kind != NodeKind::NODE_FIELD {
                continue;
            }
            let (gm, gt) = self.grounded(c, dm, a.member_ty(fid));
            out.push(
                FieldAt {
                    m: gm,
                    t: gt,
                    off: self.placed_off(base, i),
                    idx: idx,
                    node: fid,
                    packed: packed,
                    variant: NODE_NONE,
                },
            );
            idx += 1;
        }
        self.lms.truncate(base as usize);
        return true;
    }

    fn placed(
        self: &mut Self,
        c: &mut cbe::CEmit,
        dm: ModuleId,
        list: NodeList,
        all: bool,
        prefix: u32,
        packed: bool,
        is_union: bool,
        size: &mut u64,
        al: &mut u64,
    ) u32 {
        let base = self.lms.len();
        let a = Lower::ast(c, dm);
        for i in 0..list.len {
            let mid = a.list(list)[i as usize];
            if !all && a.at_const(mid).kind != NodeKind::NODE_FIELD {
                continue;
            }
            let mt = a.member_ty(mid);
            let mut ti = TyI { cls: 0 };
            if mt == TYPE_NONE || !self.ty(c, dm, mt, &mut ti) {
                self.lms.truncate(base);
                let _ = self.fail("field-type");
                return NONE;
            }
            self.lms.push(lay::MemberAt { pos: i, size: ti.size, align: ast::pick(packed, 1u64, ti.align), off: 0 });
        }
        lay::sort_members(&mut self.lms, base, prefix);
        if !lay::place_members(&mut self.lms, base, is_union, size, al) {
            self.lms.truncate(base);
            let _ = self.fail("aggregate-size");
            return NONE;
        }
        return base as u32;
    }

    fn placed_off(self: &Self, base: u32, pos: u32) u32 {
        for k in base as usize..self.lms.len() {
            if self.lms[k].pos == pos {
                return self.lms[k].off as u32;
            }
        }
        assert(false, "lir: a member `placed` did not place");
        return 0;
    }

    pub(module) fn enum_shape(self: &mut Self, c: &mut cbe::CEmit, dm: ModuleId, dn: NodeId, out: &mut EnumL) bool {
        let mut none = Vector::<u32>::new();
        return self.enum_place(c, dm, dn, out, &mut none, false);
    }

    fn enum_place(
        self: &mut Self,
        c: &mut cbe::CEmit,
        dm: ModuleId,
        dn: NodeId,
        out: &mut EnumL,
        bases: &mut Vector<u32>,
        keep: bool,
    ) bool {
        let a = Lower::ast(c, dm);
        let ms = a.ext(dn).aggregate.members;
        let mut ns = NODE_NONE;
        let mut nn = NODE_NONE;
        let nk = c.mg.niche(dm, dn, &mut ns, &mut nn);
        if nk.kind != lay::NK_NONE {
            let mt = a.member_ty(a.list(a.at_const(ns).as_data.variant.payload)[0]);
            let mut ti = TyI { cls: 0 };
            if !self.ty(c, dm, mt, &mut ti) {
                return self.fail("payload-type");
            }
            *out = EnumL {
                ok: true,
                payload_off: 0,
                tag: T_NONE,
                size: round_up(ti.size, ti.align),
                align: ti.align,
                niche: nk,
                some: ns,
                none: nn,
                vm: dm,
            };
            return true;
        }
        let mut usize9: u32 = 0;
        let mut ualign: u32 = 1;
        for i in 0..ms.len {
            let pl = a.at_const(a.list(ms)[i as usize]).as_data.variant.payload;
            let mut size: u64 = 0;
            let mut al: u64 = 1;
            let base = self.placed(
                c,
                dm,
                pl,
                true,
                c.mg.lay.payload_prefix(dm, dn, pl),
                false,
                false,
                &mut size,
                &mut al,
            );
            if base == NONE {
                return false;
            }
            if keep {
                bases.push(base);
            } else {
                self.lms.truncate(base as usize);
            }
            let off = round_up(size as u32, al as u32);
            usize9 = ast::pick(off > usize9, off, usize9);
            ualign = ast::pick(al as u32 > ualign, al as u32, ualign);
        }
        let tag: u32 = ast::pick(a.enum_tag_is_byte(dn), 1u32, 4u32);
        out.ok = true;
        out.payload_off = round_up(tag, ualign);
        out.tag = ast::pick(tag == 1, T_I8, T_I32);
        out.align = ast::pick(ualign > tag, ualign, tag);
        out.size = round_up(out.payload_off + usize9, out.align);
        return true;
    }

    pub(module) fn member(
        self: &mut Self,
        c: &mut cbe::CEmit,
        rm: ModuleId,
        rt: TypeId,
        pj: irc::Projection,
        variant: NodeId,
        out: &mut FieldAt,
    ) bool {
        let (gm, gt) = self.grounded(c, rm, rt);
        if let Some(v) = self.cc.fcache.get(&Lower::tkey(c, gm, gt)) {
            let at = (*v >> 32) as usize;
            if member_in(self.cc.fpool[at..at + (*v & 0xFFFFFFFF) as usize], pj, variant, out) {
                return true;
            }
            return self.fail("member");
        }
        let mut fl = self.take_fields();
        if !self.fields_of(c, rm, rt, &mut fl) {
            if self.dbg {
                eprint("member-of: kind {} err {}\n", Lower::ast(c, rm).type_at(rt).kind as u32, self.err);
            }
            return self.fail("member-of");
        }
        let hit = member_in(&fl, pj, variant, out);
        self.give_fields(fl);
        if hit {
            return true;
        }
        return self.fail("member");
    }

    pub(module) fn named_field(
        self: &mut Self,
        c: &mut cbe::CEmit,
        rm: ModuleId,
        rt: TypeId,
        name: str,
        out: &mut FieldAt,
    ) bool {
        let y = *Lower::ast(c, rm).type_at(rt);
        if y.kind == TypeKind::TYPE_DYN || y.kind == TypeKind::TYPE_SLICE {
            let second = name == "len" || name == "vt";
            *out = FieldAt {
                m: rm,
                t: TYPE_NONE,
                off: ast::pick(second, self.pkg.ptr_bytes, 0u32),
                mty: ast::pick(name == "len", self.ptr_int(), T_PTR),
                variant: NODE_NONE,
                node: NODE_NONE,
            };
            return name == "ptr" || name == "len" || name == "data" || name == "vt";
        }
        let mut fl = self.take_fields();
        if !self.fields_of(c, rm, rt, &mut fl) {
            return false;
        }
        let mut dm = rm;
        if y.kind == TypeKind::TYPE_INSTANCE {
            dm = Lower::ast(c, rm).instance(y.as_data.inst).module;
        } else if y.kind == TypeKind::TYPE_STRUCT {
            dm = y.module;
        }
        let a = Lower::ast(c, dm);
        let src = Lower::p(c).modules.at(dm as usize).source.as_str();
        for k in 0..fl.len() {
            let f = fl[k];
            if f.node == NODE_NONE || a.at_const(f.node).kind != NodeKind::NODE_FIELD {
                continue;
            }
            let sp = a.at_const(a.at_const(f.node).as_data.field.name).as_data.name.text;
            if src.slice(sp.start as usize, sp.end as usize) == name {
                *out = f;
                self.give_fields(fl);
                return true;
            }
        }
        self.give_fields(fl);
        return false;
    }
}

// Flattened byte offset and type metadata for one struct, tuple, or enum-variant field.
pub(module) struct FieldAt {
    pub(package) m: ModuleId,
    pub(package) t: TypeId,
    pub(package) off: u32,
    pub(package) idx: u32, // declaration field index, or `0xFFFFFFFF` for synthetic tag/padding entries
    pub(package) node: NodeId,
    pub(package) variant: NodeId, // owning enum variant node, or `NODE_NONE` for non-enums
    pub(package) mty: u8,
    pub(package) packed: bool,
}

extend FieldAt as Copy {}

pub(module) const FIELD_NONE: FieldAt = FieldAt {
    m: 0,
    t: TYPE_NONE,
    off: 0,
    idx: 0,
    node: NODE_NONE,
    variant: NODE_NONE,
    mty: T_NONE,
    packed: false,
};

/// Concrete-type lowering caches and parked per-body scratch reused across parallel emission shards.
pub(package) struct LCaches {
    pub(module) tcache: Map<u64, TyI>,
    pub(module) fcache: Map<u64, u64>,
    pub(module) fpool: Vector<FieldAt>,
    pub(module) ecache: Map<u64, EnumL>,
    pub(module) lcache: Map<u64, u64>,
    pub(module) lpool: Vector<(u32, u8)>,
    pub(module) ocache: Map<u64, u64>,
    pub(module) opool: Vector<u32>,
    pub(module) zcache: Map<u64, bool>,
    pub(module) bcache: Map<u64, u32>,
    pub(module) parked: Parked,
}

// Parked per-body scratch buffers swapped into `Lower` across worker tasks to avoid reallocation.
pub(module) struct Parked {
    pub(package) b: Body,
    pub(package) td: Tidy,
    pub(package) li: Vector<LInfo>,
    pub(package) phis: Vector<Phi>,
    pub(package) phi_ops: Vector<Value>,
    pub(package) defs: Map<u64, Value>,
    pub(package) panics: Map<u64, u32>,
    pub(package) sym_map: Map<u32, u32>,
    pub(package) lays: Map<u64, u32>,
    pub(package) zeros: Map<u32, Value>,
    pub(package) upack: Map<u32, u64>,
    pub(package) ls: LScratch,
}

extend LCaches {
    pub(package) const fn new() LCaches {
        return LCaches { parked: Parked { b: Body::empty() } };
    }
}

extend Lower {
    /// Swap concrete-type caches and parked scratch buffers with `cc`.
    ///
    /// Ownership: calls must pair at worker task start and end so parked scratch returns to the pool.
    pub(package) fn swap_caches(self: &mut Self, cc: &mut LCaches) {
        if self.lent {
            self.trade();
        }
        let mine = replace(&mut self.cc, LCaches::new());
        self.cc = replace(cc, mine);
        if !self.lent {
            self.trade();
        }
        self.lent = !self.lent;
    }

    fn trade(self: &mut Self) {
        let pk = &mut self.cc.parked;
        self.b = replace(&mut pk.b, replace(&mut self.b, Body::empty()));
        self.td = replace(&mut pk.td, replace(&mut self.td, Tidy::new()));
        self.li = replace(&mut pk.li, replace(&mut self.li, Vector::<LInfo>::new()));
        self.phis = replace(&mut pk.phis, replace(&mut self.phis, Vector::<Phi>::new()));
        self.phi_ops = replace(&mut pk.phi_ops, replace(&mut self.phi_ops, Vector::<Value>::new()));
        self.defs = replace(&mut pk.defs, replace(&mut self.defs, Map::<u64, Value>::new()));
        self.panics = replace(&mut pk.panics, replace(&mut self.panics, Map::<u64, u32>::new()));
        self.sym_map = replace(&mut pk.sym_map, replace(&mut self.sym_map, Map::<u32, u32>::new()));
        self.lays = replace(&mut pk.lays, replace(&mut self.lays, Map::<u64, u32>::new()));
        self.zeros = replace(&mut pk.zeros, replace(&mut self.zeros, Map::<u32, Value>::new()));
        self.upack = replace(&mut pk.upack, replace(&mut self.upack, Map::<u32, u64>::new()));
        self.ls = replace(&mut pk.ls, replace(&mut self.ls, LScratch::new()));
    }

    /// Free lowering scratch tables and type/layout caches once all bodies are lowered into `pkg`.
    pub(package) fn release_scratch(self: &mut Self) {
        self.pend = Vector::<u32>::new();
        self.pend_dyn = Vector::<u64>::new();
        self.pend_name = String::new();
        self.dump = String::new();
        self.fids = Vector::<u32>::new();
        self.b = Body::empty();
        self.li = Vector::<LInfo>::new();
        self.cc = LCaches::new();
        self.tg = Vector::<Map<u64, TyI>>::new();
        self.tg_ids = Map::<u64, Vector<u32>>::new();
        self.tg_envs = Vector::<Vector<mbe::MSub>>::new();
        self.tg_mac = Vector::<bool>::new();
        self.attr_seen = Set::<u32>::new();
        self.dropped = Vector::<bool>::new();
        self.lms = Vector::<lay::MemberAt>::new();
        self.binds = Vector::<mbe::MSub>::new();
        self.td = Tidy::new();
        self.lays = Map::<u64, u32>::new();
        self.var_ty = Vector::<u8>::new();
        self.defs = Map::<u64, Value>::new();
        self.cv = Vector::<u64>::new();
        self.rpo = Vector::<u32>::new();
        self.idom = Vector::<u32>::new();
        self.hdr_before = Vector::<u32>::new();
        self.wpos = Vector::<Vector<u32>>::new();
        self.phis = Vector::<Phi>::new();
        self.phi_ops = Vector::<Value>::new();
        self.lblk = Vector::<u32>::new();
        self.npred = Vector::<u32>::new();
        self.preds = Vector::<u32>::new();
        self.sat = Vector::<u32>::new();
        self.sl = Vector::<u32>::new();
        self.hints = Vector::<u64>::new();
        self.edges = Vector::<DEdge>::new();
        self.panics = Map::<u64, u32>::new();
        self.pan_list = Vector::<u64>::new();
        self.pan_loc = Vector::<u32>::new();
        self.sym_map = Map::<u32, u32>::new();
        self.zeros = Map::<u32, Value>::new();
        self.scratch = Vector::<u32>::new();
        self.sbuf = String::new();
        self.escaped = Vector::<bool>::new();
        self.order = Vector::<u32>::new();
        self.ret_off = Vector::<u32>::new();
        self.upack = Map::<u32, u64>::new();
        self.uoffs = Vector::<u32>::new();
        self.ti_pure = Vector::<u32>::new();
        self.ti_ref = Vector::<u32>::new();
        self.ti_sums = Vector::<iri::TiSummary>::new();
        self.ls = LScratch::new();
        self.rep_fn = String::new();
        self.rep_batch = Vector::<optr::Entry>::new();
        self.bh_fn = String::new();
        self.rs_pts = Vector::<TypeId>::new();
        self.rs_rts = Vector::<TypeId>::new();
        self.rs_ptys = Vector::<u32>::new();
        self.rs_body = Body::empty();
        self.rs_lays = Map::<u64, u32>::new();
        self.rs_offs = Vector::<u32>::new();
        self.lent = false;
    }
}

// Reusable per-body lowering scratch vectors cleared before each lowered function.
pub(module) struct LScratch {
    pub(package) lmap: Vector<u32>,
    pub(package) ct_args: Vector<Value>,
    pub(package) ct_tys: Vector<u32>,
    pub(package) ct_name: String,
    pub(package) ct_all: Vector<Value>,
    pub(package) cf_post: Vector<u32>,
    pub(package) cf_stack: Vector<u64>,
    pub(package) cf_seen: Vector<bool>,
    pub(package) cf_pairs: Vector<u64>,
    pub(package) rp_work: Vector<u32>,
    pub(package) rp_seen: Vector<bool>,
    pub(package) sh_out: Vector<u32>,
    pub(package) sh_scratch: ShareScratch,
    pub(package) en_ptys: Vector<u32>,
    pub(package) en_etys: Vector<u8>,
    pub(package) en_pl: Vector<u32>,
    pub(package) en_tys: Vector<TypeId>,
    pub(package) fi_pidx: Vector<u32>,
    pub(package) fi_byblk: Vector<u64>,
    pub(package) fi_args: Vector<Value>,
    pub(package) bi_mem: Vector<bool>,
    pub(package) lo_leaves: Vector<(u32, u8)>,
    pub(package) fls: Vector<Vector<FieldAt>>,
    pub(package) ag_ord: Vector<u64>,
}

extend LScratch {
    pub(module) const fn new() LScratch {
        return LScratch {};
    }
}

// Bitset liveness and interference scratch for `share_plan` (up to `SHARE_MAX` non-escaping locals).
pub(module) struct ShareScratch {
    pub(package) ci: Vector<u32>, // local index to candidate bit position
    pub(package) seen: Vector<u8>,
    pub(package) cands: Vector<u32>,
    pub(package) live_in: Vector<u64>, // per-block candidate live-in bitmask
    pub(package) keep: Vector<u64>,
    pub(package) born: Vector<u64>,
    pub(package) conf: Vector<u64>, // symmetric interference matrix bitmask per candidate
    pub(package) heads: Vector<u32>,
    pub(package) members: Vector<u64>,
}

extend ShareScratch {
    pub(module) const fn new() ShareScratch {
        return ShareScratch {};
    }
}

// Resolved enum layout including discriminant type, payload offset, and optional niche encoding.
pub(module) struct EnumL {
    pub(package) ok: bool,
    pub(package) payload_off: u32,
    pub(package) tag: u8, // discriminant integer type when `niche.kind == NK_NONE`
    pub(package) size: u32,
    pub(package) align: u32,
    pub(package) niche: lay::Niche,
    pub(package) some: NodeId, // payload-carrying variant when niche-optimized
    pub(package) none: NodeId, // unit variant encoded via `niche.none`
    pub(package) vm: ModuleId,
}

extend EnumL as Copy {}

pub(module) const fn header_written(b: &irc::CoreBody, l: u32) bool {
    for k in 0..b.blocks_len() {
        let bb = b.block_ref(k as u32);
        for si in bb.stmt_start..bb.stmt_start + bb.stmt_len {
            let s = b.stmt_ref(si);
            if s.kind != irc::ST_ASSIGN {
                continue;
            }
            if header_place(b, l, s.place) {
                return true;
            }
            let rv = b.rvalue_ref(s.rvalue);
            if (rv.kind == irc::RV_REF && rv.b == 1 || rv.kind == irc::RV_ADDR) && header_place(b, l, rv.a) {
                return true;
            }
            if rv.kind == irc::RV_CLOSURE {
                for q in 0..rv.b {
                    let op = b.operand(b.oper_arg((rv.a + q) as usize));
                    if op.kind != irc::OP_CONST && header_place(b, l, op.data) {
                        return true;
                    }
                }
            }
        }
        let t = &bb.term;
        if t.kind == irc::TM_CALL {
            for i in 0..t.dests_len {
                if header_place(b, l, b.dest_arg((t.dests_start + i) as usize)) {
                    return true;
                }
            }
        }
    }
    return false;
}

const fn header_place(b: &irc::CoreBody, l: u32, pl: u32) bool {
    let p = b.place(pl);
    return p.base == l && (p.proj_len == 0 || b.proj(p.proj_start).kind == irc::PJ_FIELD);
}

pub(package) const fn round_up(v: u32, a: u32) u32 {
    if a <= 1 {
        return v;
    }
    return (v + a - 1) / a * a;
}

/// Return base-2 logarithm of power-of-two `a` (clamped at 31).
pub(package) const fn log2(a: u32) u32 {
    let mut n: u32 = 0;
    while n < 31 && 1u32 << n < a {
        n += 1;
    }
    return n;
}

pub(module) const PR_VAR: u8 = 0;
pub(module) const PR_MEM: u8 = 1;
pub(module) const PR_VAL: u8 = 2;
pub(module) const PR_ZST: u8 = 3;

// Lowered Core IR place handle carrying its storage kind, address or SSA variable, and memory attributes.
pub(module) struct PlaceRef {
    pub(package) kind: u8, // PR_VAR, PR_MEM, PR_VAL, or PR_ZST
    pub(package) var: u32, // Braun SSA variable index when `kind == PR_VAR`
    pub(package) addr: Value, // memory pointer or read-only value handle
    pub(package) m: ModuleId,
    pub(package) t: TypeId,
    pub(package) ti: TyI,
    pub(package) packed: bool, // true if any traversed projection entered a packed field
    pub(package) in_union: bool, // true if any traversed projection entered a union (disables TBAA)
    pub(package) secret: bool, // true if any traversed type carries `Secret<T>`
}

extend PlaceRef as Copy {}

extend Lower {
    pub(module) fn inst(self: &mut Self, op: u8, ty: u8, aux: u16, a: u32, b: u32, c: u32) Value {
        return self.b.emit(Inst { op: op, ty: ty, aux: aux, a: a, b: b, c: c }, self.loc);
    }

    pub(module) fn iconst(self: &mut Self, ty: u8, v: u64) Value {
        let bits = type_bits(ty, self.pkg.ptr_bytes);
        let u = if bits >= 64 {
            v
        } else {
            v & (1u64 << bits as u64) - 1
        };
        return self.inst(O_ICONST, ty, 0, u as u32, (u >> 32) as u32, VNONE);
    }

    pub(module) fn fconst(self: &mut Self, ty: u8, bits: u64) Value {
        return self.inst(O_FCONST, ty, 0, bits as u32, (bits >> 32) as u32, VNONE);
    }

    pub(module) fn load(self: &mut Self, ty: u8, addr: Value, off: u32, packed: bool) Value {
        return self.load_tagged(ty, addr, off, packed, 0);
    }

    pub(module) fn store(self: &mut Self, v: Value, addr: Value, off: u32, packed: bool) {
        self.store_tagged(v, addr, off, packed, 0);
    }

    pub(module) fn load_tagged(self: &mut Self, ty: u8, addr: Value, off: u32, packed: bool, tag: u16) Value {
        let al = ast::pick(packed, 0u16, log2(type_align(ty, self.pkg.ptr_bytes)) as u16);
        let (a, o) = self.fold_addr(addr, off);
        return self.inst(O_LOAD, ty, al | tag, a, VNONE, o);
    }

    pub(module) fn load_bounded(self: &mut Self, ty: u8, addr: Value, off: u32, packed: bool, tag: u16, bound: u32) Value {
        if bound == VNONE {
            return self.load_tagged(ty, addr, off, packed, tag);
        }
        let al = ast::pick(packed, 0u16, log2(type_align(ty, self.pkg.ptr_bytes)) as u16);
        let (a, o) = self.fold_addr(addr, off);
        return self.inst(O_LOAD, ty, al | tag | MEM_RANGE, a, bound, o);
    }

    pub(module) fn store_tagged(self: &mut Self, v: Value, addr: Value, off: u32, packed: bool, tag: u16) {
        let ty = self.vty(v);
        let al = ast::pick(packed, 0u16, log2(type_align(ty, self.pkg.ptr_bytes)) as u16);
        let (a, o) = self.fold_addr(addr, off);
        let _ = self.inst(O_STORE, T_NONE, al | tag, a, v, o);
    }

    const fn is_sc_enum(c: &cbe::CEmit, m: ModuleId, t: TypeId) bool {
        let mut rm = m;
        let mut rt = t;
        let y = Lower::resolved(c, m, t, &mut rm, &mut rt);
        if y.kind == TypeKind::TYPE_ENUM {
            return !Lower::ast(c, y.module).ext_agg(y.as_data.decl).is_extern;
        }
        if y.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let it = *Lower::ast(c, rm).instance(y.as_data.inst);
        let a = Lower::ast(c, it.module);
        return a.at_const(it.decl).kind == NodeKind::NODE_ENUM && !a.ext_agg(it.decl).is_extern;
    }

    pub(module) const fn tag_of(self: &Self, ty: u8, in_union: bool) u16 {
        return ast::pick(self.strict && !in_union, tbaa_of(ty) << MEM_TBAA_SHIFT, 0u16);
    }

    pub(module) const fn tag_of_type(self: &Self, c: &cbe::CEmit, ty: u8, m: ModuleId, t: TypeId, in_union: bool) u16 {
        if !self.strict || in_union {
            return 0;
        }
        if ty == T_I8 {
            if Lower::builtin(c, m, t) == BuiltinType::BT_BOOL {
                return TBAA_BOOL << MEM_TBAA_SHIFT;
            }
            if Lower::is_sc_enum(c, m, t) {
                return TBAA_ENUM << MEM_TBAA_SHIFT;
            }
            return 0;
        }
        return tbaa_of(ty) << MEM_TBAA_SHIFT;
    }

    pub(module) const fn fold_addr(self: &Self, addr: Value, off: u32) (Value, u32) {
        if (addr & (VPARAM | VFLAG)) != 0 || addr == VNONE {
            return (addr, off);
        }
        let d = self.b.insts[addr as usize];
        if d.op != O_PTRADD || d.b != VNONE || d.c > 0xFFFFFFFF - off {
            return (addr, off);
        }
        return (d.a, d.c + off);
    }

    pub(module) fn ptradd(self: &mut Self, base0: Value, ix: Value, scale: u32, off0: u32) Value {
        let (base, off) = self.fold_addr(base0, off0);
        if ix != VNONE && (ix & (VPARAM | VFLAG)) == 0 && self.b.insts[ix as usize].op == O_ICONST {
            let k = self.b.insts[ix as usize].b as u64 << 32 | self.b.insts[ix as usize].a as u64;
            let top = 1u64 << (type_bits(self.vty(ix), self.pkg.ptr_bytes) - 1) as u64;
            let mut room: u64 = 0xFFFFFFFF;
            if (base & (VPARAM | VFLAG)) == 0 && self.b.insts[base as usize].op == O_SLOTADDR {
                room = self.b.slots[self.b.insts[base as usize].a as usize].size;
            }
            if k < top && k < 0xFFFFFFFF && off as u64 <= room && (k + 1) * scale as u64 <= room - off as u64 {
                return self.ptradd(base, VNONE, 0, off + (k * scale as u64) as u32);
            }
        }
        if ix == VNONE && off == 0 {
            return base;
        }
        if ix != VNONE && scale == 0 {
            return self.ptradd(base, VNONE, 0, off);
        }
        if ix != VNONE && scale > PTR_SCALE as u32 {
            let s = self.iconst(self.ptr_int(), scale);
            let k = self.arith(O_MUL, ix, s);
            return self.inst(O_PTRADD, T_PTR, 1 | PTR_INBOUNDS, base, k, off);
        }
        return self.inst(O_PTRADD, T_PTR, scale as u16 | PTR_INBOUNDS, base, ix, off);
    }

    pub(module) fn arith(self: &mut Self, op: u8, x: Value, y: Value) Value {
        return self.inst(op, self.vty(x), 0, x, y, VNONE);
    }

    pub(module) fn icmp(self: &mut Self, cond: u16, x: Value, y: Value) Value {
        return self.inst(O_ICMP, T_I8, cond, x, y, VNONE);
    }

    pub(module) fn volatile_copy(self: &mut Self, dst: Value, src: Value, ti: TyI, load_side: bool) {
        let mut u: u32 = 8;
        while u > ti.align || ti.size % u != 0 {
            u = u / 2;
        }
        let ty = ast::pick(u == 8, T_I64, ast::pick(u == 4, T_I32, ast::pick(u == 2, T_I16, T_I8)));
        let al = log2(u) as u16;
        let lv = ast::pick(load_side, MEM_VOLATILE, 0u16);
        let sv = MEM_VOLATILE - lv;
        for i in 0..ti.size / u {
            let x = self.inst(O_LOAD, ty, al | lv, src, VNONE, i * u);
            let _ = self.inst(O_STORE, T_NONE, al | sv, dst, x, i * u);
        }
    }

    pub(module) fn asm_stmt(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, rv: irc::Rvalue) bool {
        let src = Lower::p(c).modules.at(rv.item.module as usize).source.as_str();
        let d = b.asms[rv.item.node as usize];
        let mut t = String::new();
        if d.template.end > d.template.start {
            cbe::asm_bytes(src.slice(d.template.start as usize, d.template.end as usize), &mut t);
        }
        if d.nout == 1 && d.nin == 0 && d.nclob == 0 && t.as_str() == "mrs %0, tpidrro_el0" {
            let cs = b.asm_spans[d.cons as usize];
            let mut s = String::new();
            cbe::asm_bytes(src.slice(cs.start as usize, cs.end as usize), &mut s);
            let op = b.operand(b.oper_arg(rv.a as usize));
            if s.as_str() == "=r" && (op.kind == irc::OP_COPY || op.kind == irc::OP_MOVE) {
                let mut p = PlaceRef { kind: 0 };
                if self.place(c, b, op.data, &mut p) && p.kind != PR_ZST && p.ti.cls == VC_SCALAR && p.ti.mty == T_I64 {
                    let v = self.inst(O_SYS, T_I64, SYS_TPIDRRO, VNONE, VNONE, VNONE);
                    return self.write(c, p, v);
                }
            }
        }
        self.dyn_use(DYN_OUT);
        let rec = self.b.pool.len() as u32;
        let tm = self.b.ref_msg(self.pkg.add_message(&t));
        self.b.pool.push(tm);
        self.b.pool.push(d.nout);
        self.b.pool.push(d.nin);
        self.b.pool.push(d.nclob);
        for k in 0..d.nout + d.nin + d.nclob {
            let cs = b.asm_spans[(d.cons + k) as usize];
            let mut s = String::new();
            cbe::asm_bytes(src.slice(cs.start as usize, cs.end as usize), &mut s);
            let m = self.b.ref_msg(self.pkg.add_message(&s));
            if k == d.nout {
                self.b.pool.resize_default(self.b.pool.len() + d.nout as usize);
            }
            self.b.pool.push(m);
        }
        if d.nin + d.nclob == 0 {
            self.b.pool.resize_default(self.b.pool.len() + d.nout as usize);
        }
        let mut vals = Vector::<Value>::new();
        let mut backs = Vector::<(PlaceRef, Value, u8)>::new();
        for k in 0..d.nout {
            let op = b.operand(b.oper_arg((rv.a + k) as usize));
            if op.kind != irc::OP_COPY && op.kind != irc::OP_MOVE {
                return self.fail("asm-out");
            }
            let mut p = PlaceRef { kind: 0 };
            if !self.place(c, b, op.data, &mut p) {
                return false;
            }
            if p.kind == PR_ZST || p.ti.cls != VC_SCALAR || p.ti.mty == T_I128 || is_vec(p.ti.mty) {
                return self.fail("asm-out-type");
            }
            self.b.pool[(rec + 4 + d.nout + k) as usize] = p.ti.mty;
            if p.kind == PR_MEM && !p.packed {
                vals.push(p.addr);
                continue;
            }
            let a = self.new_slot(p.ti);
            let cs = b.asm_spans[(d.cons + k) as usize];
            if src.slice(cs.start as usize, cs.end as usize).contains("+") {
                let cur = self.read(c, p);
                if cur == VNONE {
                    return false;
                }
                self.store(cur, a, 0, false);
            }
            vals.push(a);
            backs.push((p, a, p.ti.mty));
        }
        for k in 0..d.nin {
            let opid = b.oper_arg((rv.a + d.nout + k) as usize);
            let mut vi = TyI { cls: 0 };
            if !self.ty(c, b.module, Lower::op_ty(b, opid), &mut vi) {
                return false;
            }
            if vi.cls != VC_SCALAR || vi.mty == T_I128 || is_vec(vi.mty) {
                return self.fail("asm-in-type");
            }
            let v = self.operand(c, b, opid);
            if v == VNONE {
                return false;
            }
            vals.push(v);
        }
        let at = self.b.pool_list(vals[0..vals.len()]);
        let _ = self.inst(O_ASM, T_NONE, 0, at, vals.len() as u32, rec);
        for k in 0..backs.len() {
            let (p, a, ty) = backs[k];
            let v = self.load(ty, a, 0, false);
            if !self.write(c, p, v) {
                return false;
            }
        }
        return true;
    }

    pub(module) fn volatile_store(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, rv: irc::Rvalue) bool {
        let vop = b.oper_arg((rv.a + 1) as usize);
        let mut vi = TyI { cls: 0 };
        if !self.ty(c, b.module, Lower::op_ty(b, vop), &mut vi) {
            return false;
        }
        if vi.cls == VC_ZST {
            return true;
        }
        let a = self.operand(c, b, b.oper_arg(rv.a as usize));
        if a == VNONE {
            return false;
        }
        if vi.cls == VC_MEM {
            let src = self.operand_addr(c, b, vop, vi);
            if src == VNONE {
                return false;
            }
            self.volatile_copy(a, src, vi, false);
            return true;
        }
        let v = self.operand(c, b, vop);
        if v == VNONE {
            return false;
        }
        let al = log2(type_align(vi.mty, self.pkg.ptr_bytes)) as u16;
        let _ = self.inst(O_STORE, T_NONE, al | MEM_VOLATILE, a, v, 0);
        return true;
    }

    pub(module) fn nt_store(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, rv: irc::Rvalue) bool {
        let vop = b.oper_arg((rv.a + 1) as usize);
        let mut vi = TyI { cls: 0 };
        if !self.ty(c, b.module, Lower::op_ty(b, vop), &mut vi) {
            return false;
        }
        if vi.cls == VC_ZST {
            return true;
        }
        let a = self.operand(c, b, b.oper_arg(rv.a as usize));
        if a == VNONE {
            return false;
        }
        if vi.cls == VC_MEM {
            let src = self.operand_addr(c, b, vop, vi);
            if src == VNONE {
                return false;
            }
            if vi.size >= 16 && (vi.size & 15) == 0 && vi.align >= 16 {
                let vt = vec_type(T_I64, 2);
                let mut off: u32 = 0;
                while off < vi.size {
                    let v = self.inst(O_LOAD, vt, 4, src, VNONE, off);
                    let _ = self.inst(O_STORE, T_NONE, 4 | MEM_NONTEMPORAL, a, v, off);
                    off += 16;
                }
            } else {
                self.memcpy(a, src, vi.size);
            }
            return true;
        }
        let v = self.operand(c, b, vop);
        if v == VNONE {
            return false;
        }
        let al = log2(type_align(vi.mty, self.pkg.ptr_bytes)) as u16;
        let _ = self.inst(O_STORE, T_NONE, al | MEM_NONTEMPORAL, a, v, 0);
        return true;
    }

    const fn ptr_root(self: &Self, mut v: Value) (u8, u32, i64, bool) {
        let mut off: i64 = 0;
        let mut dyn_off = false;
        let mut steps: u32 = 0;
        while steps < 16 {
            steps += 1;
            if v == VNONE {
                return (0, 0, off, true);
            }
            if (v & VPARAM) != 0 {
                if (v & PHI_TAG) != 0 || self.b.blocks.len() == 0 {
                    return (0, v, off, true);
                }
                let pid = v & ~VPARAM;
                let e0 = self.b.blocks[0];
                if pid >= e0.param_start && pid < e0.param_start + e0.param_len as u32 {
                    return (3, pid, off, dyn_off);
                }
                return (0, v, off, true);
            }
            if (v & VFLAG) != 0 || v as usize >= self.b.insts.len() {
                return (0, v, off, true);
            }
            let t = self.b.insts[v as usize];
            if t.op == O_SLOTADDR {
                return (1, t.a, off, dyn_off);
            }
            if t.op == O_SYMADDR {
                return (2, t.a, off, dyn_off);
            }
            if t.op == O_PTRADD {
                off += t.c as i32;
                if t.b != VNONE {
                    dyn_off = true;
                }
                v = t.a;
                continue;
            }
            return (0, v, off, true);
        }
        return (0, v, off, true);
    }

    pub(module) fn memcpy(self: &mut Self, dst: Value, src: Value, n: u32) {
        if n == 0 || dst == src {
            return;
        }
        let (kd, id, od, dd) = self.ptr_root(dst);
        let (ks, is_, os, ds) = self.ptr_root(src);
        let disjoint = kd == 1 && ks == 1 && id != is_ || kd == 2 && ks == 2 && id != is_ || kd == 1 && (ks == 2 || ks == 3) || ks == 1 && (kd == 2 || kd == 3) || kd != 0 && kd == ks && id == is_ && !dd && !ds && (od >= os && od - os >= n as i64 || os > od && os - od >= n as i64);
        let flags: u16 = if disjoint {
            0u16
        } else {
            MEM_OVERLAP
        };
        let k = self.iconst(self.ptr_int(), n);
        let _ = self.inst(O_MEMCPY, T_NONE, flags, dst, src, k);
    }

    pub(module) fn niche_some(self: &mut Self, k: lay::Niche, addr: Value) Value {
        let ty = niche_int(k);
        let w = self.load(ty, addr, k.off, false);
        let z = self.iconst(ty, k.none);
        return self.icmp(C_NE, w, z);
    }

    pub(module) fn memset0(self: &mut Self, dst: Value, n: u32) {
        if n == 0 {
            return;
        }
        let z = self.iconst(T_I8, 0);
        let k = self.iconst(self.ptr_int(), n);
        let _ = self.inst(O_MEMSET, T_NONE, 0, dst, z, k);
    }

    pub(module) const fn vty(self: &Self, v: Value) u8 {
        if (v & VPARAM) != 0 && (v & PHI_TAG) != 0 {
            return self.phis[(v & ~(VPARAM | PHI_TAG)) as usize].ty;
        }
        return self.b.type_of(v);
    }

    pub(module) fn int_to(self: &mut Self, v: Value, to: u8, signed: bool) Value {
        let from = self.vty(v);
        if from == to {
            return v;
        }
        if from == T_PTR || to == T_PTR {
            let op = ast::pick(from == T_PTR, O_PTRTOINT, O_INTTOPTR);
            let mid = ast::pick(from == T_PTR, self.ptr_int(), self.ptr_int());
            if from == T_PTR {
                let x = self.inst(O_PTRTOINT, mid, 0, v, VNONE, VNONE);
                return self.int_to(x, to, signed);
            }
            let x = self.int_to(v, mid, signed);
            return self.inst(op, T_PTR, 0, x, VNONE, VNONE);
        }
        let fb = type_bits(from, self.pkg.ptr_bytes);
        let tb = type_bits(to, self.pkg.ptr_bytes);
        if tb < fb {
            return self.inst(O_TRUNC, to, 0, v, VNONE, VNONE);
        }
        if tb == fb {
            return self.inst(O_BITCAST, to, 0, v, VNONE, VNONE);
        }
        return self.inst(ast::pick(signed, O_SEXT, O_ZEXT), to, 0, v, VNONE, VNONE);
    }

    pub(module) fn block(self: &mut Self) u32 {
        let none: []u8 = [];
        return self.b.add_block(none);
    }

    pub(module) fn edge(self: &mut Self, to: u32, src: u32, dst: u32) u32 {
        self.edges.push(DEdge { to: to, src: src, dst: dst });
        return self.edges.len() as u32 - 1;
    }

    pub(module) fn split(self: &mut Self, cond: Value, other: u32, taken: bool) {
        let next = self.block();
        let eo = self.edge(other, NONE, NONE);
        let en = self.edge(next, NONE, NONE);
        let _ = if taken {
            self.inst(O_BR, T_NONE, 0, cond, eo, en)
        } else {
            self.inst(O_BR, T_NONE, 0, cond, en, eo)
        };
        self.b.begin(next);
    }

    pub(module) fn check(self: &mut Self, fail: Value, msg: str) {
        let pb = self.panic_block(msg);
        self.split(fail, pb, true);
    }

    pub(module) fn panic_block(self: &mut Self, msg: str) u32 {
        let mid = self.pkg.add_message(msg);
        let key = mid as u64 << 32 | self.loc as u64;
        switch self.panics.get(&key) {
            Some(k) => {
                return *k;
            },
            None => {},
        }
        let k = self.block();
        self.b.blocks.index_mut(k as usize).flags = BLOCK_COLD;
        self.panics.insert(key, k);
        self.pan_list.push(k as u64 << 32 | mid as u64);
        self.pan_loc.push(self.loc);
        return k;
    }

    pub(module) fn sym(self: &mut Self, name: str, kind: u8) u32 {
        let s = self.pkg.symbol(name, kind);
        return self.sym_of(s);
    }

    pub(module) fn sym_of(self: &mut Self, s: u32) u32 {
        switch self.sym_map.get(&s) {
            Some(k) => {
                return *k;
            },
            None => {},
        }
        self.b.syms.push(s);
        let k = self.b.syms.len() as u32 - 1;
        self.sym_map.insert(s, k);
        return k;
    }

    pub(module) fn symaddr(self: &mut Self, name: str, kind: u8) Value {
        let k = self.sym(name, kind);
        return self.inst(O_SYMADDR, T_PTR, 0, k, 0, VNONE);
    }

    pub(module) fn mark_ext(self: &mut Self, name: str) {
        let s = self.pkg.find_symbol(name);
        self.pkg.syms.index_mut(s as usize).ext = true;
    }

    pub(module) fn mark_sec(self: &mut Self, name: str) {
        let s = self.pkg.symbol(name, SK_FUNC);
        self.pkg.syms.index_mut(s as usize).sec = true;
    }

    pub(module) fn call_sym(self: &mut Self, name: str, args: []Value, tys: []u32, ret: u32) Value {
        let sg = self.b.signature(tys, tys.len() as u32, false, ret);
        let at = self.b.pool_list(args);
        let k = self.sym(name, SK_FUNC);
        let rty = ast::pick((ret & AGG) != 0, T_NONE, ret as u8);
        return self.inst(O_CALL, rty, args.len() as u16, k, sg, at);
    }

    pub(module) fn zero(self: &mut Self, ty: u8) Value {
        switch self.zeros.get(&(ty as u32)) {
            Some(v) => {
                return *v;
            },
            None => {},
        }
        return self.zero_here(ty);
    }

    pub(module) const fn fail_v(self: &mut Self, why: str<'static>) Value {
        let _ = self.fail(why);
        return VNONE;
    }

    const fn dkey(blk: u32, var: u32) u64 {
        return blk as u64 << 32 | var as u64;
    }

    pub(module) fn write_var(self: &mut Self, var: u32, v: Value) {
        self.defs.insert(Lower::dkey(self.cur, var), v);
        self.cv[var as usize] = self.view as u64 << 32 | v as u64;
        let r = self.rpo[self.cur as usize];
        let wp = self.wpos.index_mut(var as usize);
        if wp.len() == 0 || wp[wp.len() - 1] != r {
            wp.push(r);
        }
    }

    // Sound iff no block between `d` and `blk` in RPO writes `var` or is a loop header (which any back-edge path must enter).
    fn through_idom(self: &Self, var: u32, d: u32, blk: u32) bool {
        let rd = self.rpo[d as usize];
        let rb = self.rpo[blk as usize];
        if self.hdr_before[rb as usize + 1] != self.hdr_before[rd as usize + 1] {
            return false;
        }
        let wp = &self.wpos[var as usize];
        let i = switch wp.binary_search(&rd) {
            Ok(i) => i + 1,
            Err(i) => i,
        };
        return i == wp.len() || wp[i] >= rb;
    }

    pub(module) const fn new_view(self: &mut Self) {
        if self.view == 0xFFFFFFFF {
            for i in 0..self.cv.len() {
                self.cv[i] = 0;
            }
            self.view = 0;
        }
        self.view += 1;
    }

    pub(module) fn read_var(self: &mut Self, var: u32, blk: u32) Value {
        if blk == self.cur && (self.cv[var as usize] >> 32) as u32 == self.view {
            return self.cv[var as usize] as u32;
        }
        self.scratch.truncate(0);
        let mut k = blk;
        let mut v = VNONE;
        for _ in 0..self.lblk.len() + 2 {
            switch self.defs.get(&Lower::dkey(k, var)) {
                Some(x) => {
                    v = *x;
                    break;
                },
                None => {},
            }
            if k == self.virt {
                v = self.zero(self.var_ty[var as usize]);
                break;
            }
            let p0 = self.npred[k as usize];
            let np = self.npred[k as usize + 1] - p0;
            if np == 1 {
                self.scratch.push(k);
                k = self.preds[p0 as usize];
                continue;
            }
            if np == 0 {
                v = self.zero(self.var_ty[var as usize]);
                break;
            }
            if self.through_idom(var, self.idom[k as usize], k) {
                self.scratch.push(k);
                k = self.idom[k as usize];
                continue;
            }
            self.phis.push(Phi { blk: k, var: var, ty: self.var_ty[var as usize], ops: 0, nops: 0, repl: VNONE });
            v = VPARAM | PHI_TAG | self.phis.len() as u32 - 1;
            self.defs.insert(Lower::dkey(k, var), v);
            break;
        }
        for i in 0..self.scratch.len() {
            self.defs.insert(Lower::dkey(self.scratch[i], var), v);
        }
        if blk == self.cur {
            self.cv[var as usize] = self.view as u64 << 32 | v as u64;
        }
        return v;
    }

    pub(module) const fn find(self: &Self, v: Value) Value {
        let mut x = v;
        for _ in 0..self.phis.len() + 1 {
            if (x & VPARAM) == 0 || (x & PHI_TAG) == 0 || x == VNONE {
                return x;
            }
            let r = self.phis[(x & ~(VPARAM | PHI_TAG)) as usize].repl;
            if r == VNONE {
                return x;
            }
            x = r;
        }
        return x;
    }
}

const fn member_in(fl: []FieldAt, pj: irc::Projection, variant: NodeId, out: &mut FieldAt) bool {
    for k in 0..fl.len() {
        let f = fl[k];
        if f.idx == 0xFFFFFFFF {
            continue;
        }
        if variant != NODE_NONE && f.variant != variant {
            continue;
        }
        if variant == NODE_NONE && f.variant != NODE_NONE {
            continue;
        }
        let hit = if pj.sub != NODE_NONE && pj.data != irc::PJ_UNION_FIELD {
            f.node == pj.sub || f.node == NODE_NONE && f.idx == pj.data
        } else if pj.data == irc::PJ_UNION_FIELD {
            f.node == pj.sub
        } else {
            f.idx == pj.data
        };
        if hit {
            *out = f;
            return true;
        }
    }
    return false;
}
