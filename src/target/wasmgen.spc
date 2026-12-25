// The wasm32 code generator: one LIR body into one wasm function of the object (`wasmobj`).
//
// wasm has no registers: every scalar value is a local of its wasm type (i8, i16, i32 and pointers in i32
// locals, zero-extended as the evaluator keeps them), constants and addresses rematerialize at each use,
// and i128 and vector values live in frame memory but a vector of 4, 8 or 16 bytes with simd128
// (`Package.vector`), which lives in the low bytes of a v128 local unless an instruction computes it lane by
// lane (`vec_homes`). Values share a local (a frame home) when their live
// ranges, in the analysis pass's layout positions (`codegen::live`), do not overlap; a block parameter's
// range starts at its block and covers the edges into it, which write it (it takes an argument's local
// when one is free), and a value whose range ends in its own block frees its local at its last use.
//
// The frame is on the linear stack below the imported global `__stack_pointer`: the call area (copies of
// arguments, variadic buffers, results in memory) at its base, then the LIR slots, the entry's spills and
// the homes of the memory values. Control flow is Ramsey's structured translation (`codegen::structure`),
// run with an explicit task stack so a deep dominator tree does not deepen the compiler's own stack.
import lir::ir as *;
import lir::verify as lver;
import codegen::live as lv;
import codegen::verify as cgv;
import codegen::place as pl;
import codegen::gen_core as gc;
import codegen::structure as st;
import target::wasm as w;
import target::wasmobj as wo;
import codegen::obj as ob;
import target::wasmabi as wa;
import ir::core as core;
import target::assembler as asmr;
import target::wasmasm as wasm_asm;
import target::intrin as intrin;
import std::float as fl;
import ast::ast as ast;

// The local and home classes: the four scalar wasm types, then v128.
const CL_I32: u32 = 0;
const CL_I64: u32 = 1;
const CL_F32: u32 = 2;
const CL_F64: u32 = 3;
const CL_V128: u32 = 4;
const CL_N: u32 = 5;

// Label frames of the structured code: a block whose end the code of block `blk` follows, the loop
// headed by block `blk`, an `if`.
const LB_BLOCK: u8 = 0;
const LB_LOOP: u8 = 1;
const LB_IF: u8 = 2;

struct Label {
    pub(package) kind: u8,
    pub(package) blk: u32,
    pub(package) at: u32, // the code byte of its block type
}

extend Label as Copy {}

// Tasks of the structured translation, run last pushed first: the code of a dominator-tree node; a node
// inside blocks for its first `b` merge children; the end of the innermost label; an edge (its moves,
// then a branch or the inlined target); the cases of a switch from case `b`.
const TK_TREE: u8 = 0;
const TK_WITHIN: u8 = 1;
const TK_END: u8 = 2;
const TK_EDGE: u8 = 3;
const TK_SWITCH: u8 = 4;

struct Task {
    pub(package) kind: u8,
    pub(package) a: u32,
    pub(package) b: u32,
    pub(package) x: u32, // TK_SWITCH: the switch's block
}

extend Task as Copy {}

/// The code generator of one object.
pub(package) struct Gen {
    pub(package) err: String, // the first refusal, empty when every body compiled
    pkg: *const Package,
    o: *mut wo::WObj,
    vregs: u32,
    // ---- per body ----
    bp: *const Body,
    lv: lv::Live,
    sh: st::Shape,
    c: w::Code,
    rels: Vector<wo::WRel>,
    rows: Vector<u64>, // with debug information, per change of location: its code byte << 32 | its `lines` index
    body_at: u32, // where the body starts past the prologue
    asm_code: bool, // the body holds assembled code, whose local accesses `Code::local` does not see
    ret_end: u32, // the code byte past the last `return`
    tail_end: u32, // the code byte past the last `return_call` / `return_call_indirect`
    tail_ok: bool, // `@tail_call` body eligible for wasm tail calls
    tail_ret: u32, // `O_RET` instruction already fused into a preceding tail call (NONE: none)
    loop_end: u32, // the code byte past the last `end` that closed a loop
    loop_at: u32, // that loop's block type byte
    nxt: Vector<u32>, // `stack_values`: per local access, the next of its local (NONE: none)
    last_of: Vector<u32>, // `stack_values`: per local, its access seen last
    cuts: Vector<u64>, // `stack_values`: the code ranges it removes, start << 32 | end
    /// `stack_order`: the writes (`Code.acc` indices) of the values the block's code so far leaves on the
    /// operand stack for a later instruction, the last on top.
    pend: Vector<u32>,
    /// `stack_order`: per value it keeps on the stack, its write's and its read's `Code.acc` indices and the
    /// reader's first access.
    held: Vector<u32>,
    is_held: Vector<bool>, // `stack_values`: per local access, whether `held` holds it
    me: wa::WSig, // the body's own signature
    cs: wa::WSig, // a call's
    enc: Vector<u8>,
    nwp: u32, // the wasm parameters
    locals: Vector<u8>, // the types of the locals past the parameters
    local_of: Vector<u32>, // per value index, its local (NONE: rematerialized, in memory, or unused)
    simd: bool, // vectors of up to 16 bytes compute in v128 values (`Cpu.vector`: simd128)
    vreg: Vector<bool>, // per value index, a vector in a v128 local (`vec_homes`)
    home: Vector<u32>, // per value index, the frame offset of a memory value (NONE: none)
    remat: Vector<bool>, // per instruction
    // The flag of an unsigned sum (`ovf`) the next instruction reads, computed there from the sum's and its
    // first operand's locals: the sum's instruction, the two locals, whether 64-bit; NONE as the first.
    lazy: (u32, u32, u32, u32),
    free: Vector<Vector<u32>>, // per class, the free locals
    lref: Vector<u32>, // `assign`: per local, the values holding it
    gone: Vector<bool>, // `assign`: per value index, whether its local or home is released
    seen: Vector<u32>, // `dead_from`: per block, the walk that reached it
    walk: u32, // `dead_from`: the walks so far
    budget: u32, // `dead_from`: the instructions the body's walks may still read
    wstack: Vector<u32>,
    wsucc: Vector<u32>,
    free_home: Vector<u64>, // size << 32 | offset of a free home
    // Per value of the body at hand, whether a use reads more than whether it is 0 (`truth_only`); empty until
    // the first question.
    not_truth: Vector<bool>,
    scratch: Vector<Vector<u32>>, // per class, the scratch locals (live within one instruction)
    nscr: Vector<u32>, // per class, the scratch locals the current instruction took
    fp: u32, // the frame base local, NONE without a frame
    osp: u32, // the stack pointer at entry, for a frame aligned past 16 bytes (NONE: none)
    frame: u32,
    falign: u32,
    warm_area: u32, // the call area the blocks but the failure paths (`fails`) need
    /// Per block, whether it is a failure path's: a rare block (`BLOCK_RARE`) that ends in a panic or a
    /// trap, or whose every successor is a failure path's (`failing`).
    fails: Vector<bool>,
    /// Per block, whether it opens the failure paths' frame (`lazy_frame`): a failure-path block that a
    /// block of no failure path jumps to. Empty: the prologue sets the frame up.
    cold_entry: Vector<bool>,
    slot_off: Vector<u32>,
    pspill: Vector<u32>, // per entry parameter, the frame offset of its spill (NONE: none)
    home_base: u32,
    home_top: u32,
    va_local: u32, // the variadic buffer's pointer (NONE: not variadic)
    sret_local: u32, // the result's prepended pointer (NONE: none)
    res_slot: u32, // the frame offset of an aggregate result passed as one scalar (NONE)
    res_local: [u32; 4], // wasm locals holding a non-escaping direct/P_MULTI aggregate result (NONE)
    res_local_dirty: [u8; 4], // written byte mask per `res_local` lane in single-block bodies
    res_local_n: u8, // active `res_local` count (0 = none)
    res_local_ok: bool, // whether the aggregate result lives in `res_local` instead of `res_slot`
    leaf_frame: bool, // frame with no calls: red-zone read of $__stack_pointer without global.set
    shared_epilogue: bool, // multi-return framed body shares one epilogue via an outer block
    ret_br_at: u32, // byte offset of the last `br 0` targeting the shared epilogue block (NONE)
    v128_dummy: u32, // per-body shared dummy v128 local for single-source `i8x16.shuffle` (NONE)
    col_on: bool, // `assign`: exact CFG multi-block interference coloring active
    col_idx: Vector<u32>, // `assign`: per value index, its multi-block id in `0..col_n` (NONE)
    col_adj: Vector<u64>, // `assign`: 4 x u64 interference bitmask per multi-block value
    col_holders: Vector<u64>, // `assign`: 4 x u64 active multi-block holders per local
    col_class: Vector<u8>, // `assign`: wasm class per local
    col_ok: Vector<bool>, // `assign`: whether local is eligible for multi-block coloring reuse
    canary: u32, // the frame offset of the stack canary above the LIR slots (NONE)
    labels: Vector<Label>,
    brs: Vector<u64>, // per `br` in the code, its code byte << 32 | its depth
    end_at: Vector<u32>, // per `end` of a label in the code, its code byte (ascending)
    end_lb: Vector<Label>, // per `end_at`, the label it closes
    tasks: Vector<Task>,
    mk_at: Vector<u32>, // per block, its merge children's start in `mk` (ascending reverse postorder)
    mk: Vector<u32>,
    osym: Vector<u32>, // per package symbol, its object symbol in this generator's object (NONE until used)
    osym_used: Vector<u32>, // package symbols populated in `osym` for O(touched) `rebind` clear
    pkg_mv: Vector<bool>, // fallback per-symbol `P_MULTI` flags when `pkg.wasm_mv` was not precomputed
    itpl: Vector<str<'static>>, // per symbol of the body at hand, its intrinsic's instructions (`intrin::of_symbols`)
    sp_sym: u32,
    table_sym: u32,
    local: bool, // the function compiling is a local copy
    msg_sym: Map<String, u32>, // per C string text, its data symbol
    msg_key: String, // `cstr`'s lookup key
    cstr_n: u32,
    uses: Vector<Value>,
    succ: Vector<u32>,
    sw_tab: Vector<u32>, // a `br_table` switch's entries: per value less the lowest case, its case (n: the default)
    sw_blk: Vector<u32>, // per case and the default, its block (NONE: an enclosing label)
    sw_case: Vector<u32>, // per block, its case
    cg_verify: bool,
    vscratch: cgv::Scratch,
}

const fn bref(p: *const Body) &'static Body {
    return unsafe &*p;
}

const fn oref(p: *mut wo::WObj) &'static mut wo::WObj {
    return unsafe &mut *p;
}

// The local class of wasm type `t`.
const fn class_of(t: u8) u32 {
    if t == w::I64 {
        return CL_I64;
    }
    if t == w::F32 {
        return CL_F32;
    }
    if t == w::F64 {
        return CL_F64;
    }
    return ast::pick(t == w::V128, CL_V128, CL_I32);
}

// The mask of a narrow integer type's bits, 0 for a type of 32 bits or more.
const fn narrow_mask(t: u8) u32 {
    if t == T_I8 {
        return 0xFF;
    }
    return ast::pick(t == T_I16, 0xFFFF, 0);
}

/// Compute per-symbol eligibility for direct wasm multi-value returns (`P_MULTI`) once per package.
pub(package) fn compute_pkg_mv(pkg: &Package, out: &mut Vector<bool>) {
    compute_pkg_mv_with(pkg, false, out);
}

/// Like `compute_pkg_mv`; when `thunks_done` is true (`native::prepare` already redirected every
/// `O_SYMADDR` and data relocation through `win64::thunks(THUNK_WASM)`), every `place::sc_conv`
/// function with a `P_MULTI` return uses multi-value returns deterministically across units and
/// incremental replays.
pub(package) fn compute_pkg_mv_with(pkg: &Package, thunks_done: bool, out: &mut Vector<bool>) {
    out.truncate(0);
    out.resize_default(pkg.syms.len());
    let mut dsg = wa::WSig::new();
    if thunks_done {
        for s in 0..pkg.syms.len() {
            if !pl::sc_conv(pkg, s as u32) {
                continue;
            }
            let y = pkg.syms[s];
            let cb = if y.def != NONE {
                let b0 = &pkg.bodies[y.def as usize];
                if b0.naked || b0.sig == NONE {
                    continue;
                }
                b0
            } else if y.sig != NONE {
                let d0 = &pkg.decls[y.sig as usize];
                if d0.sig == NONE {
                    continue;
                }
                d0
            } else {
                continue;
            };
            wa::classify_mv(cb, cb.sig, pkg.vec_regs, true, &mut dsg);
            if dsg.ret.kind == wa::P_MULTI && !dsg.unknown {
                out[s] = true;
            }
        }
        // A direct-called function from a replayed unit has neither `def` nor `sig` in this package;
        // classify it from its call-site signature so callers match the defining unit's `P_MULTI` ABI.
        for bi in 0..pkg.bodies.len() {
            let cb = &pkg.bodies[bi];
            for j in 0..cb.insts.len() {
                let t = cb.insts[j];
                if t.op != O_CALL || t.b == NONE {
                    continue;
                }
                let ps = cb.syms[t.a as usize] as usize;
                if out[ps] || !pl::sc_conv(pkg, ps as u32) {
                    continue;
                }
                let y = pkg.syms[ps];
                if y.def != NONE || y.sig != NONE {
                    continue;
                }
                wa::classify_mv(cb, t.b, pkg.vec_regs, true, &mut dsg);
                if dsg.ret.kind == wa::P_MULTI && !dsg.unknown {
                    out[ps] = true;
                }
            }
        }
        return;
    }
    let nb = pkg.held_bodies();
    let mut csg = wa::WSig::new();
    let mut any_mv = false;
    for s in 0..pkg.syms.len() {
        let y = pkg.syms[s];
        if y.kind == SK_FUNC && y.def != NONE && y.def as usize < nb && !y.ext && !y.used && y.sect == NONE && (y.linkage == SL_LOCAL || y.unit == NONE && (y.pkg_internal || y.internal)) {
            let cb = &pkg.bodies[y.def as usize];
            if !cb.naked && !cb.tail_call && cb.sig != NONE {
                wa::classify_mv(cb, cb.sig, pkg.vec_regs, true, &mut dsg);
                if dsg.ret.kind == wa::P_MULTI && !dsg.unknown {
                    out[s] = true;
                    any_mv = true;
                }
            }
        }
    }
    if any_mv {
        let owner = pkg.body_owners();
        for r in 0..pkg.relocs.len() {
            out[pkg.relocs[r].sym as usize] = false;
        }
        for c in 0..pkg.held.emit_refs.len() {
            out[pkg.held.emit_refs[c] as usize] = false;
        }
        for c in 0..pkg.held.pm_calls.len() {
            out[pkg.held.pm_calls[c] as usize] = false;
        }
        for bi in 0..nb {
            let caller_own = owner[bi] != NONE && pkg.syms[owner[bi] as usize].own;
            let cb = &pkg.bodies[bi];
            let mut has_asm = false;
            for j in 0..cb.insts.len() {
                let t = cb.insts[j];
                if t.op == O_ASM {
                    has_asm = true;
                } else if t.op == O_SYMADDR {
                    out[cb.syms[t.a as usize] as usize] = false;
                } else if t.op == O_CALL {
                    let ps = cb.syms[t.a as usize] as usize;
                    if out[ps] {
                        if cb.tail_call || caller_own && pkg.syms[ps].linkage != SL_LOCAL {
                            out[ps] = false;
                        } else {
                            wa::classify_mv(cb, t.b, pkg.vec_regs, true, &mut csg);
                            let db = &pkg.bodies[pkg.syms[ps].def as usize];
                            wa::classify_mv(db, db.sig, pkg.vec_regs, true, &mut dsg);
                            let mut ok = !csg.unknown && csg.ret.kind == wa::P_MULTI && csg.ret.leaf == dsg.ret.leaf && csg.mret_n == dsg.mret_n;
                            for k in 0..csg.mret_n as usize {
                                ok = ok && csg.mret_ty[k] == dsg.mret_ty[k] && csg.mret_off[k] == dsg.mret_off[k];
                            }
                            if !ok {
                                out[ps] = false;
                            }
                        }
                    }
                }
            }
            if has_asm {
                for x in 0..cb.syms.len() {
                    out[cb.syms[x] as usize] = false;
                }
            }
        }
    }
}

extend Gen {
    pub(package) fn new(pkg: &Package, o: &mut wo::WObj) Gen {
        let mut free = Vector::<Vector<u32>>::new();
        let mut scratch = Vector::<Vector<u32>>::new();
        let mut nscr = Vector::<u32>::new();
        for _ in 0..CL_N {
            free.push(Vector::<u32>::new());
            scratch.push(Vector::<u32>::new());
            nscr.push(0);
        }
        let mut pkg_mv = Vector::<bool>::new();
        if pkg.wasm_mv.len() != pkg.syms.len() {
            compute_pkg_mv(pkg, &mut pkg_mv);
        }
        return Gen {
            pkg: pkg,
            o: o,
            vregs: pkg.vec_regs,
            lv: lv::Live::new(),
            sh: st::Shape::new(),
            c: w::Code::new(),
            ret_end: NONE,
            tail_end: NONE,
            tail_ok: false,
            tail_ret: NONE,
            loop_end: NONE,
            loop_at: NONE,
            me: wa::WSig::new(),
            cs: wa::WSig::new(),
            simd: pkg.cpu.vector >= 16,
            lazy: (NONE, NONE, NONE, NONE),
            free: free,
            scratch: scratch,
            nscr: nscr,
            fp: NONE,
            osp: NONE,
            falign: 16,
            va_local: NONE,
            sret_local: NONE,
            res_slot: NONE,
            res_local: [NONE; 4],
            res_local_dirty: [0; 4],
            res_local_n: 0,
            res_local_ok: false,
            leaf_frame: false,
            shared_epilogue: false,
            ret_br_at: NONE,
            v128_dummy: NONE,
            col_on: false,
            canary: NONE,
            pkg_mv: pkg_mv,
            sp_sym: NONE,
            table_sym: NONE,
            cg_verify: cgv::enabled(),
            vscratch: cgv::Scratch::new(),
        };
    }

    /// Rebind this pooled generator to a new package and object while keeping allocated buffers.
    pub(package) fn rebind(self: &mut Self, pkg: &Package, o: &mut wo::WObj) {
        self.err.clear();
        self.pkg = pkg;
        self.o = o;
        self.vregs = pkg.vec_regs;
        self.simd = pkg.cpu.vector >= 16;
        self.bp = null;
        self.local = false;
        self.sp_sym = NONE;
        self.table_sym = NONE;
        self.msg_sym.clear();
        self.msg_key.clear();
        self.cstr_n = 0;
        if self.osym.len() == pkg.syms.len() {
            for i in 0..self.osym_used.len() {
                self.osym[self.osym_used[i] as usize] = NONE;
            }
            self.osym_used.truncate(0);
        } else {
            self.osym.truncate(0);
            self.osym_used.truncate(0);
        }
        if pkg.wasm_mv.len() == pkg.syms.len() {
            self.pkg_mv.truncate(0);
        } else {
            compute_pkg_mv(pkg, &mut self.pkg_mv);
        }
    }

    @always_inline
    const fn is_mv(self: &Self, ps: usize) bool {
        let pm = &self.p().wasm_mv;
        if pm.len() == self.p().syms.len() {
            return pm[ps];
        }
        return self.pkg_mv[ps];
    }

    const fn b(self: &Self) &'static Body {
        return bref(self.bp);
    }

    const fn obj(self: &Self) &'static mut wo::WObj {
        return oref(self.o);
    }

    const fn p(self: &Self) &'static Package {
        return unsafe &*self.pkg;
    }

    fn refuse(self: &mut Self, why: str) bool {
        if self.err.len() == 0 {
            self.err.push_str(why);
        }
        return false;
    }

    // The value index of `v`.
    const fn vx(self: &Self, v: Value) u32 {
        return self.lv.vix(self.b(), v);
    }

    // The LIR type of `v`.
    const fn vt(self: &Self, v: Value) u8 {
        if (v & VFLAG) != 0 {
            return T_I8;
        }
        return self.b().type_of(v);
    }

    // ---- Object symbols ----

    // The object symbol of body symbol `s`: a function or data (thread-locals are plain data: no threads).
    fn osym_of(self: &mut Self, s: u32) u32 {
        return self.pkg_osym(self.b().syms[s as usize]);
    }

    // The object symbol of package symbol `ps`.
    fn pkg_osym(self: &mut Self, ps: u32) u32 {
        if self.osym.len() == 0 {
            fill(&mut self.osym, self.p().syms.len(), NONE);
        }
        if self.osym[ps as usize] == NONE {
            self.osym_used.push(ps);
            self.osym[ps as usize] = self.pkg_osym_new(ps);
        }
        return self.osym[ps as usize];
    }

    fn pkg_osym_new(self: &mut Self, ps: u32) u32 {
        let y = self.p().syms[ps as usize];
        let nm0 = self.p().spell(y.name);
        // `__sc_x_<name>` is a C library name's alias (a macro of a scoped extern header). The C entry
        // `main` takes argc and argv (`cemit_main_wrapper`), which a wasm C compiler names
        // `__main_argc_argv`: the name the entry point of `std::rt::libc` calls.
        let nm = if !self.p().defines(ps) && nm0.starts_with("__sc_x_") {
            nm0.slice(7, nm0.len())
        } else if y.kind == SK_FUNC && nm0 == "main" {
            "__main_argc_argv"
        } else {
            nm0
        };
        let kind = ast::pick(y.kind == SK_FUNC, wo::K_FUNC, wo::K_DATA);
        return self.obj().sym(nm, kind);
    }

    // A relocation at the next byte of the code.
    fn reloc(self: &mut Self, kind: u8, sym: u32, addend: i32) {
        self.rels.push(wo::WRel { kind: kind, off: self.c.len(), sym: sym, addend: addend });
    }

    // `global.get` (`set`: `global.set`) of the stack pointer.
    fn sp_access(self: &mut Self, set: bool) {
        if self.sp_sym == NONE {
            self.sp_sym = self.obj().sym("__stack_pointer", wo::K_GLOBAL);
        }
        self.c.op(ast::pick(set, w::GLOBAL_SET, w::GLOBAL_GET));
        self.reloc(w::R_GLOBAL_INDEX_LEB, self.sp_sym, 0);
        self.c.uleb5(0);
    }

    // `call` of object function symbol `k` of wasm type `ty`.
    fn call_sym(self: &mut Self, k: u32, ty: u32) {
        self.obj().import_type(k, ty);
        self.c.op(w::CALL);
        self.reloc(w::R_FUNCTION_INDEX_LEB, k, 0);
        self.c.uleb5(0);
    }

    fn return_call_sym(self: &mut Self, k: u32, ty: u32) {
        self.obj().import_type(k, ty);
        self.obj().tail_call = true;
        self.c.op(w::RETURN_CALL);
        self.reloc(w::R_FUNCTION_INDEX_LEB, k, 0);
        self.c.uleb5(0);
    }

    // `call` of runtime function `name` whose wasm type has parameters `ps` and results `rs`.
    fn call_rt(self: &mut Self, name: str, ps: []u8, rs: []u8) {
        self.enc.truncate(0);
        ob::uleb(&mut self.enc, ps.len() as u64);
        self.enc.extend_from_slice(ps);
        ob::uleb(&mut self.enc, rs.len() as u64);
        self.enc.extend_from_slice(rs);
        let ty = self.obj().type_index(&self.enc);
        let k = self.obj().sym(name, wo::K_FUNC);
        self.call_sym(k, ty);
    }

    // The data symbol of C string `text`, one per text.
    fn cstr(self: &mut Self, text: str) u32 {
        // The key in a reused buffer: a text seen before allocates nothing.
        self.msg_key.clear();
        self.msg_key.push_str(text);
        if let Some(k) = self.msg_sym.get(&self.msg_key) {
            return *k;
        }
        let name = format("__sc_msg.{}", self.cstr_n);
        self.cstr_n += 1;
        let o = self.obj();
        let k = o.sym(&name, wo::K_DATA);
        let mut g = wo::WSeg {
            name: format(".rodata.{}", name.as_str()),
            align_log2: 0,
            bytes: Vector::<u8>::with_capacity(text.len() + 1),
            rels: Vector::<wo::WRel>::new(),
            retain: false,
        };
        for j in 0..text.len() {
            g.bytes.push(text.byte_at(j));
        }
        g.bytes.push(0);
        o.define_data(k, wo::F_LOCAL, g);
        self.msg_sym.insert(self.msg_key.clone(), k);
        return k;
    }

    // Deduplicated 16-byte-aligned `.rodata` shuffle LUT for `SIMD_COMPRESS`/`SIMD_EXPAND` (`n <= 4`).
    fn ce_lut(self: &mut Self, comp: bool, n: u32, eb: u32) u32 {
        self.msg_key.clear();
        self.msg_key.format_into("__sc_ce_{}_{}_{}", comp as u32, n, eb);
        if let Some(k) = self.msg_sym.get(&self.msg_key) {
            return *k;
        }
        let name = self.msg_key.clone();
        let rows = 1u32 << n;
        let o = self.obj();
        let k = o.sym(&name, wo::K_DATA);
        let mut g = wo::WSeg {
            name: format(".rodata.{}", name.as_str()),
            align_log2: 4,
            bytes: Vector::<u8>::with_capacity((16 * rows) as usize),
            rels: Vector::<wo::WRel>::new(),
            retain: false,
        };
        for r in 0..rows {
            let mut row: [u8; 16] = [0xFF; 16];
            let mut pos: u32 = 0;
            for lane in 0..n {
                if (r >> lane & 1) != 0 {
                    let (dst_l, src_l) = ast::pick(comp, (pos, lane), (lane, pos));
                    for j in 0..eb {
                        row[(dst_l * eb + j) as usize] = (src_l * eb + j) as u8;
                    }
                    pos += 1;
                }
            }
            for j in 0..16usize {
                g.bytes.push(row[j]);
            }
        }
        o.define_data(k, wo::F_LOCAL, g);
        self.msg_sym.insert(name, k);
        return k;
    }

    // `i32.const` of the address of data symbol `k` plus `addend`.
    fn data_addr(self: &mut Self, k: u32, addend: i32) {
        self.c.op(w::I32_CONST);
        self.reloc(w::R_MEMORY_ADDR_SLEB, k, addend);
        self.c.sleb5(0);
    }

    // ---- Scratch locals: live within one instruction ----

    fn tmp(self: &mut Self, t: u8) u32 {
        let k = class_of(t);
        let n = self.nscr[k as usize];
        if n as usize == self.scratch.at(k as usize).len() {
            let l = self.new_local(t);
            self.scratch.index_mut(k as usize).push(l);
        }
        self.nscr[k as usize] = n + 1;
        return self.scratch.at(k as usize)[n as usize];
    }

    const fn end_inst(self: &mut Self) {
        for k in 0..CL_N as usize {
            self.nscr[k] = 0;
        }
    }

    fn new_local(self: &mut Self, t: u8) u32 {
        self.locals.push(t);
        return self.nwp + self.locals.len() as u32 - 1;
    }
}

// ---- The body ----

extend Gen {
    /// Compile the body of package function symbol `s` into the object. False (with `err`) when the body
    /// uses what the generator does not compile.
    pub(package) fn func(self: &mut Self, s: u32, local: bool) bool {
        self.local = local;
        let ps = self.p().syms[s as usize];
        self.bp = &self.p().bodies[ps.def as usize];
        let b = self.b();
        if self.p().ptr_bytes != 4 {
            return self.refuse("a data model whose pointers are not 32-bit");
        }
        intrin::of_symbols(self.p(), b, "wasm32", &mut self.itpl);
        // A shift's count masked to the width is the shift's own (wasm shifts take the count modulo it).
        self.lv.fold_ops = lv::FOLD_FREE_ZEXT | lv::FOLD_CMP | lv::FOLD_SHAMT | lv::FOLD_SINC | lv::FOLD_WIDEN | lv::FOLD_SINK | ast::pick(
            self.simd,
            lv::FOLD_VSINK,
            0,
        );
        // The structured code emits a rare block where reverse postorder puts it.
        self.lv.in_place = true;
        self.lv.run(b);
        self.sh.run(b, &self.lv);
        if self.cg_verify {
            let err = self.sh.verify_shape(b, &self.lv);
            assert(err.len() == 0, err);
        }
        wa::classify_mv(b, b.sig, self.vregs, self.is_mv(s as usize), &mut self.me);
        if self.me.unknown {
            return self.refuse("the signature passes an aggregate whose C class is unknown");
        }
        if self.me.ret.kind == wa::P_MULTI && self.me.mret_n > 1 {
            self.obj().multivalue = true;
        }
        if b.naked {
            return self.naked(s);
        }
        self.c.clear();
        self.rels.truncate(0);
        self.rows.truncate(0);
        self.locals.truncate(0);
        self.labels.truncate(0);
        self.brs.truncate(0);
        self.end_at.truncate(0);
        self.end_lb.truncate(0);
        self.asm_code = false;
        self.res_local = [NONE; 4];
        self.res_local_dirty = [0; 4];
        self.res_local_n = 0;
        self.res_local_ok = false;
        self.leaf_frame = false;
        self.shared_epilogue = false;
        self.ret_br_at = NONE;
        self.v128_dummy = NONE;
        self.col_on = false;
        self.ret_end = NONE;
        self.tail_end = NONE;
        self.tail_ret = NONE;
        self.tail_ok = b.tail_call && !self.me.variadic && !self.wasm_frame_escapes();
        self.loop_end = NONE;
        self.held.truncate(0);
        self.tasks.truncate(0);
        for k in 0..CL_N as usize {
            self.free.index_mut(k).truncate(0);
            self.scratch.index_mut(k).truncate(0);
            self.nscr[k] = 0;
        }
        self.free_home.truncate(0);
        self.not_truth.truncate(0);
        self.remat.truncate(0);
        for k in 0..b.insts.len() {
            let op = b.insts[k].op;
            // A wide constant that only vector shifts in v128 values read, as their count (`shift_count`: an
            // immediate), is never made.
            let count = self.simd && op == O_WCONST && self.lv.uses[k] != 0;
            self.remat.push(
                op == O_ICONST || op == O_FCONST || op == O_SYMADDR || op == O_SLOTADDR || op == O_RETADDR || count,
            );
        }
        if self.simd {
            for k in 0..b.insts.len() {
                let t = b.insts[k];
                lv::each_use(b, t, &mut self.uses);
                let shift = (t.op == O_SHL || t.op == O_LSHR || t.op == O_ASHR) && self.vform(t);
                for u in 0..self.uses.len() {
                    let v = self.uses[u];
                    if (v & (VPARAM | VFLAG)) == 0 && b.insts[v as usize].op == O_WCONST && !(shift && t.b == v && t.a != v) {
                        self.remat[v as usize] = false;
                    }
                }
            }
        }
        // The wasm parameters: the result's pointer, the fixed parameters' values, the variadic buffer.
        wa::encode(&self.me, &mut self.enc);
        self.nwp = self.enc[0];
        self.vec_homes();
        if !self.frame_layout() {
            return false;
        }
        self.merge_kids();
        self.assign();
        if self.err.len() != 0 {
            return false;
        }
        self.budget = WALK_BUDGET;
        self.prologue();
        if self.fp != NONE && self.cold_entry.len() == 0 && !self.leaf_frame && !self.tail_ok && (self.me.ret.kind != wa::P_MULTI || self.me.mret_n == 1) {
            let mut n_ret: u32 = 0;
            let mut has_asm = false;
            for k in 0..b.insts.len() {
                let op = b.insts[k].op;
                if op == O_RET {
                    n_ret += 1;
                } else if op == O_ASM {
                    has_asm = true;
                    break;
                }
            }
            if !has_asm && n_ret >= 2 {
                let r = self.me.ret;
                let bt = if r.kind == wa::P_DIRECT {
                    wa::wtype(r.ty)
                } else if r.kind == wa::P_V128 {
                    w::V128
                } else if r.kind == wa::P_MULTI {
                    wa::wtype(self.me.mret_ty[0])
                } else {
                    w::BLOCK_EMPTY
                };
                self.c.op(w::BLOCK);
                self.c.byte(bt);
                self.labels.push(Label { kind: LB_BLOCK, blk: NONE, at: self.c.len() - 1 });
                self.shared_epilogue = true;
            }
        }
        self.body_at = self.c.bytes.len() as u32;
        self.tasks.push(Task { kind: TK_TREE, a: 0, b: 0, x: 0 });
        // Each task emits code once; the tasks a node pushes are bounded by its edges and children.
        while self.tasks.len() != 0 {
            let tk = self.tasks.pop().unwrap();
            if !self.task(tk) {
                return false;
            }
        }
        if self.shared_epilogue {
            if self.ret_end == self.c.len() && self.ret_br_at != NONE && self.ret_br_at + 2 == self.c.len() {
                let _ = self.c.bytes.pop();
                let _ = self.c.bytes.pop();
                if self.c.ctl.len() != 0 && self.c.ctl[self.c.ctl.len() - 1] == self.ret_br_at {
                    let _ = self.c.ctl.pop();
                }
                if self.brs.len() != 0 && (self.brs[self.brs.len() - 1] >> 32) as u32 == self.ret_br_at {
                    let _ = self.brs.pop();
                }
            } else if self.tail_end == self.c.len() {
                // A final `return_call` / `return_call_indirect` already ends the block.
            } else {
                self.c.op(w::UNREACHABLE);
            }
            self.end_at.push(self.c.len());
            self.c.op(w::END);
            let l = self.labels.pop().unwrap();
            self.end_lb.push(l);
            self.epilogue();
        } else if self.ret_end == self.c.len() {
            // A return that ends the code: the function's end returns the values. One that ends the outermost
            // loop, which ends the code: the loop gives them (a branch to a loop carries no value), no return.
            let _ = self.c.bytes.pop();
            if self.c.ctl.len() != 0 && self.c.ctl[self.c.ctl.len() - 1] == self.c.len() {
                let _ = self.c.ctl.pop();
            }
        } else if self.tail_end == self.c.len() {
            // A final `return_call` / `return_call_indirect` already ends the function.
        } else if self.loop_end == self.c.len() && self.ret_end != NONE && self.ret_end + 1 == self.c.len() && self.labels.len() == 0 && (self.me.ret.kind != wa::P_MULTI || self.me.mret_n == 1) {
            let r = self.me.ret;
            self.c.bytes[self.loop_at as usize] = if r.kind == wa::P_DIRECT {
                wa::wtype(r.ty)
            } else if r.kind == wa::P_V128 {
                w::V128
            } else if r.kind == wa::P_MULTI {
                wa::wtype(self.me.mret_ty[0])
            } else {
                w::BLOCK_EMPTY
            };
            self.cut_byte(self.ret_end - 1);
        } else {
            self.c.op(w::UNREACHABLE);
        }
        self.c.op(w::END);
        if !self.asm_code {
            self.stack_values();
            self.drop_locals();
        }
        return self.finish(s);
    }

    // Exact backward bitmask liveness over the emitted structured Wasm CFG. Computes `live_after[i]` for
    // each active access `i` (`alive.len() == 0 || alive[i]`). Returns false if the function exceeds the
    // bitmask cap (`nl > 1024` or `m * nw > 65536`) so the caller falls back to `uncov`.
    fn wasm_cfg_liveness(self: &Self, alive: &Vector<bool>, nl: usize, live_after: &mut Vector<bool>) bool {
        let n = self.c.acc.len();
        let m = self.c.ctl.len();
        if m == 0 || nl == 0 || nl > 1024 {
            return false;
        }
        let nw = (nl + 63) / 64;
        if m * nw > 65536 {
            return false;
        }
        let bytes = &self.c.bytes;
        let mut fkind = Vector::<u8>::new();
        let mut fopen = Vector::<u32>::new();
        let mut felse = Vector::<u32>::new();
        let mut fend = Vector::<u32>::new();
        let mut seg_frame = Vector::<u32>::new();
        fill(&mut seg_frame, m, NONE);
        let mut stk = Vector::<u32>::new();
        let mut br_at = Vector::<u32>::with_capacity(m + 1);
        let mut br_fr = Vector::<u32>::new();
        for s in 0..m {
            br_at.push(br_fr.len() as u32);
            let pos = self.c.ctl[s] as usize;
            if pos >= bytes.len() {
                return false;
            }
            let op = bytes[pos];
            if op == w::BLOCK || op == w::LOOP || op == w::IF {
                let f = fkind.len() as u32;
                fkind.push(op);
                fopen.push(s as u32);
                felse.push(NONE);
                fend.push(NONE);
                seg_frame[s] = f;
                stk.push(f);
            } else if op == w::ELSE {
                if stk.len() == 0 {
                    return false;
                }
                let f = stk[stk.len() - 1];
                felse[f as usize] = s as u32;
                seg_frame[s] = f;
            } else if op == w::END {
                if stk.len() != 0 {
                    let f = stk.pop().unwrap();
                    fend[f as usize] = s as u32;
                }
            } else if op == w::BR || op == w::BR_IF {
                let mut p = pos + 1;
                let d = read_uleb(bytes, &mut p) as usize;
                if d < stk.len() {
                    br_fr.push(stk[stk.len() - 1 - d]);
                }
            } else if op == w::BR_TABLE {
                let mut p = pos + 1;
                let cnt = read_uleb(bytes, &mut p) as usize;
                for _ in 0..cnt + 1 {
                    let d = read_uleb(bytes, &mut p) as usize;
                    if d < stk.len() {
                        br_fr.push(stk[stk.len() - 1 - d]);
                    }
                }
            }
        }
        br_at.push(br_fr.len() as u32);
        if stk.len() != 0 {
            return false;
        }
        let mut succ_at = Vector::<u32>::with_capacity(m + 1);
        let mut succs = Vector::<u32>::with_capacity(m * 2);
        for s in 0..m {
            succ_at.push(succs.len() as u32);
            let op = bytes[self.c.ctl[s] as usize];
            if op == w::BLOCK || op == w::LOOP || op == w::END {
                if s + 1 < m {
                    succs.push((s + 1) as u32);
                }
            } else if op == w::IF {
                if s + 1 < m {
                    succs.push((s + 1) as u32);
                }
                let f = seg_frame[s] as usize;
                let alt = if felse[f] != NONE {
                    felse[f] as usize + 1
                } else if fend[f] != NONE {
                    fend[f] as usize + 1
                } else {
                    m
                };
                if alt < m {
                    succs.push(alt as u32);
                }
            } else if op == w::ELSE {
                let f = seg_frame[s] as usize;
                if fend[f] != NONE && fend[f] as usize + 1 < m {
                    succs.push(fend[f] + 1);
                }
            } else if op == w::BR || op == w::BR_IF || op == w::BR_TABLE {
                if op == w::BR_IF && s + 1 < m {
                    succs.push((s + 1) as u32);
                }
                for q in br_at[s]..br_at[s + 1] {
                    let f = br_fr[q as usize] as usize;
                    let tg = if fkind[f] == w::LOOP {
                        fopen[f] as usize + 1
                    } else if fend[f] != NONE {
                        fend[f] as usize + 1
                    } else {
                        m
                    };
                    if tg < m {
                        succs.push(tg as u32);
                    }
                }
            }
        }
        succ_at.push(succs.len() as u32);
        let mut acc_lo = Vector::<u32>::with_capacity(m);
        let mut acc_hi = Vector::<u32>::with_capacity(m);
        let mut ai: usize = 0;
        for s in 0..m {
            acc_lo.push(ai as u32);
            let lim = self.c.ctl[s];
            while ai < n && (self.c.acc[ai] >> 32) as u32 < lim {
                ai += 1;
            }
            acc_hi.push(ai as u32);
        }
        let mut s_use = Vector::<u64>::with_capacity(m * nw);
        s_use.resize_default(m * nw);
        let mut s_def = Vector::<u64>::with_capacity(m * nw);
        s_def.resize_default(m * nw);
        let mut live_in = Vector::<u64>::with_capacity(m * nw);
        live_in.resize_default(m * nw);
        for s in 0..m {
            let base = s * nw;
            for i in acc_lo[s]..acc_hi[s] {
                if alive.len() != 0 && !alive[i as usize] {
                    continue;
                }
                let op = bytes[(self.c.acc[i as usize] >> 32) as usize];
                let l = (self.c.acc[i as usize] & 0xFFFFFFFF) as usize;
                let wd = l >> 6;
                let bit = 1u64 << (l & 63) as u64;
                if op == w::LOCAL_GET {
                    if (s_def[base + wd] & bit) == 0 {
                        s_use[base + wd] |= bit;
                    }
                } else if op == w::LOCAL_SET || op == w::LOCAL_TEE {
                    s_def[base + wd] |= bit;
                }
            }
            for w_i in 0..nw {
                live_in[base + w_i] = s_use[base + w_i];
            }
        }
        let mut changed = true;
        let mut iter: usize = 0;
        let max_iter = m + 8;
        while changed && iter < max_iter {
            changed = false;
            iter += 1;
            let mut s = m;
            while s > 0 {
                s -= 1;
                let base = s * nw;
                let sb = succ_at[s];
                let se = succ_at[s + 1];
                for w_i in 0..nw {
                    let mut out_w: u64 = 0;
                    for q in sb..se {
                        out_w |= live_in[succs[q as usize] as usize * nw + w_i];
                    }
                    let new_in = s_use[base + w_i] | out_w & ~s_def[base + w_i];
                    if new_in != live_in[base + w_i] {
                        live_in[base + w_i] = new_in;
                        changed = true;
                    }
                }
            }
        }
        fill(live_after, n, false);
        let mut cur = Vector::<u64>::with_capacity(nw);
        cur.resize_default(nw);
        for s in 0..m {
            let sb = succ_at[s];
            let se = succ_at[s + 1];
            for w_i in 0..nw {
                let mut out_w: u64 = 0;
                for q in sb..se {
                    out_w |= live_in[succs[q as usize] as usize * nw + w_i];
                }
                cur[w_i] = out_w;
            }
            let mut i = acc_hi[s];
            while i > acc_lo[s] {
                i -= 1;
                if alive.len() != 0 && !alive[i as usize] {
                    continue;
                }
                let op = bytes[(self.c.acc[i as usize] >> 32) as usize];
                let l = (self.c.acc[i as usize] & 0xFFFFFFFF) as usize;
                let wd = l >> 6;
                let bit = 1u64 << (l & 63) as u64;
                live_after[i as usize] = (cur[wd] & bit) != 0;
                if op == w::LOCAL_GET {
                    cur[wd] |= bit;
                } else if op == w::LOCAL_SET || op == w::LOCAL_TEE {
                    cur[wd] &= ~bit;
                }
            }
        }
        return true;
    }

    // The values an instruction or an edge writes to their local that the code reads at once (`local.set l`
    // then `local.get l`, adjacent bytes: the read runs right after the write, and only then) stay on the
    // operand stack. Exact backward CFG liveness (`wasm_cfg_liveness`) determines whether `l` is live after
    // the read (or falls back to `uncov` past the bitmask cap); a second pass deletes adjacent self-copies
    // and any `local.tee` / `local.set` whose local is dead on every reachable path.
    fn stack_values(self: &mut Self) {
        let n = self.c.acc.len();
        self.cuts.truncate(0);
        if n < 2 {
            return;
        }
        let nl = self.nwp as usize + self.locals.len();
        fill(&mut self.nxt, n, NONE);
        fill(&mut self.last_of, nl, NONE);
        let mut i = n;
        // Each step visits one access, last first.
        while i > 0 {
            i -= 1;
            let l = (self.c.acc[i] & 0xFFFFFFFF) as usize;
            self.nxt[i] = self.last_of[l];
            self.last_of[l] = i as u32;
        }
        let mut live_after = Vector::<bool>::new();
        let empty_alive = Vector::<bool>::new();
        let has_cfg = self.wasm_cfg_liveness(&empty_alive, nl, &mut live_after);
        // Fallback when `nl > 1024` or CFG bitmask cap exceeded.
        let mut uncov = Vector::<bool>::new();
        if !has_cfg {
            uncov.resize_default(nl);
            let mut prev = Vector::<u32>::new();
            fill(&mut prev, nl, NONE);
            let mut seen = Vector::<bool>::with_capacity(nl);
            seen.resize_default(nl);
            for q in 0..n {
                let l = (self.c.acc[q] & 0xFFFFFFFF) as usize;
                let p = prev[l];
                let get = (self.c.acc_op[q] & VW_OP) == w::LOCAL_GET;
                let cov = p != NONE && seen[l] && !self.ctl_within(
                    (self.c.acc[p as usize] >> 32) as u32,
                    (self.c.acc[q] >> 32) as u32,
                );
                if get && !cov {
                    uncov[l] = true;
                }
                seen[l] = !get || cov;
                prev[l] = q as u32;
            }
        }
        // Stage 1a: held operands (`stack_order`).
        fill(&mut self.is_held, n, false);
        let mut h: usize = 0;
        while h < self.held.len() {
            let (s, g, grp) = (self.held[h], self.held[h + 1], self.held[h + 2]);
            let k = self.nxt[g as usize];
            let gat = (self.c.acc[g as usize] >> 32) as u32;
            if self.nxt[s as usize] != g {
                while h < self.held.len() && self.held[h + 2] == grp {
                    h += 3;
                }
                continue;
            }
            let keep = if has_cfg {
                live_after[g as usize]
            } else {
                let one = (self.c.acc_op[s as usize] & VW_ONE) != 0;
                let after = gat + 1 + uleb_len((self.c.acc[g as usize] & 0xFFFFFFFF) as u32);
                let ret = after as usize < self.c.bytes.len() && self.c.bytes[after as usize] == w::RETURN;
                !one || !ret && k != NONE && ((self.c.acc_op[k as usize] & VW_OP) == w::LOCAL_GET || self.ctl_within(
                    gat,
                    (self.c.acc[k as usize] >> 32) as u32,
                ) && uncov[(self.c.acc[g as usize] & 0xFFFFFFFF) as usize])
            };
            self.is_held[s as usize] = true;
            self.is_held[g as usize] = true;
            if keep {
                self.c.bytes[(self.c.acc[s as usize] >> 32) as usize] = w::LOCAL_TEE;
            }
            h += 3;
        }
        self.cuts.truncate(0);
        for i in 0..n {
            if self.is_held[i] && self.c.bytes[(self.c.acc[i] >> 32) as usize] != w::LOCAL_TEE {
                let l = (self.c.acc[i] & 0xFFFFFFFF) as u32;
                let at = (self.c.acc[i] >> 32) as u32;
                self.cuts.push(at as u64 << 32 | (at + 1 + uleb_len(l)) as u64);
            }
        }
        // Stage 1b: adjacent `local.set l; local.get l` (including scratch locals when `has_cfg`).
        let mut cq: usize = 0;
        for i in 0..n - 1 {
            let j = self.nxt[i];
            if self.is_held[i] || j == NONE || self.is_held[j as usize] {
                continue;
            }
            let ok_set = if has_cfg {
                (self.c.acc_op[i] & VW_OP) == w::LOCAL_SET
            } else {
                (self.c.acc_op[i] & ~VW_ONE) == (w::LOCAL_SET | VW_VALUE)
            };
            if !ok_set || (self.c.acc_op[j as usize] & VW_OP) != w::LOCAL_GET {
                continue;
            }
            let l = (self.c.acc[i] & 0xFFFFFFFF) as u32;
            let at = (self.c.acc[i] >> 32) as u32;
            let len = 1 + uleb_len(l);
            let jat = (self.c.acc[j as usize] >> 32) as u32;
            if jat != at + len {
                continue;
            }
            let keep = if has_cfg {
                live_after[j as usize]
            } else {
                let k = self.nxt[j as usize];
                while cq < self.c.ctl.len() && self.c.ctl[cq] < jat {
                    cq += 1;
                }
                let past = k != NONE && cq < self.c.ctl.len() && self.c.ctl[cq] < (self.c.acc[k as usize] >> 32) as u32 && uncov[l as usize];
                self.c.bytes[(jat + len) as usize] != w::RETURN && ((self.c.acc_op[i] & VW_ONE) == 0 || past || k != NONE && (self.c.acc_op[k as usize] & VW_OP) == w::LOCAL_GET)
            };
            if keep {
                self.c.bytes[at as usize] = w::LOCAL_TEE;
                self.cuts.push(jat as u64 << 32 | (jat + len) as u64);
            } else {
                self.cuts.push(at as u64 << 32 | (jat + len) as u64);
            }
        }
        // Compute surviving accesses after Stage 1.
        self.cuts.sort();
        let mut read = Vector::<bool>::with_capacity(nl);
        read.resize_default(nl);
        let mut alive = Vector::<bool>::with_capacity(n);
        let mut r: usize = 0;
        for i in 0..n {
            let at = (self.c.acc[i] >> 32) as u32;
            while r < self.cuts.len() && (self.cuts[r] & 0xFFFFFFFF) as u32 <= at {
                r += 1;
            }
            let cut = r < self.cuts.len() && (self.cuts[r] >> 32) as u32 <= at;
            alive.push(!cut);
        }
        // Stage 1c: post-cut adjacency cleanup over surviving accesses (bounded fixpoint):
        // fuses any `local.set L; local.get L` that became adjacent after Stage 1a/1b cuts (or non-`VW_VALUE`
        // pairs when `!has_cfg`) into `local.tee L`, and cuts any adjacent self-copy `local.get L; local.set L`.
        self.fuse_adj_locals(&mut alive, false, &live_after);
        // Stage 2: exact CFG liveness on surviving accesses cuts every dead `local.tee` and turns every
        // dead `local.set` into `drop`.
        let has_cfg2 = if has_cfg {
            self.wasm_cfg_liveness(&alive, nl, &mut live_after)
        } else {
            false
        };
        if !has_cfg2 {
            for i in 0..n {
                if alive[i] && self.c.bytes[(self.c.acc[i] >> 32) as usize] == w::LOCAL_GET {
                    read[(self.c.acc[i] & 0xFFFFFFFF) as usize] = true;
                }
            }
        }
        self.dead_brs();
        self.cuts.sort();
        let ncut = self.cuts.len();
        for i in 0..n {
            let l = (self.c.acc[i] & 0xFFFFFFFF) as u32;
            if !alive[i] {
                continue;
            }
            let dead = if has_cfg2 {
                !live_after[i]
            } else {
                !read[l as usize]
            };
            if !dead {
                continue;
            }
            let at = (self.c.acc[i] >> 32) as u32;
            let end = at + 1 + uleb_len(l);
            if self.c.bytes[at as usize] == w::LOCAL_TEE {
                self.cuts.push(at as u64 << 32 | end as u64);
                alive[i] = false;
            } else if self.c.bytes[at as usize] == w::LOCAL_SET {
                self.c.bytes[at as usize] = w::DROP;
                self.cuts.push((at + 1) as u64 << 32 | end as u64);
                alive[i] = false;
            }
        }
        // Stage 2b: fuse any `local.set L; local.get L` or self-copy made adjacent by Stage 2 dead-tee cuts.
        self.fuse_adj_locals(&mut alive, has_cfg2, &live_after);
        if self.cuts.len() == 0 {
            return;
        }
        if self.cuts.len() != ncut {
            self.cuts.sort();
        }
        // The code without the cuts, which follow in order.
        let mut out: usize = 0;
        let mut q: usize = 0;
        let total = self.c.bytes.len();
        for p in 0..total {
            while q < self.cuts.len() && (self.cuts[q] & 0xFFFFFFFF) as usize <= p {
                q += 1;
            }
            if q < self.cuts.len() && (self.cuts[q] >> 32) as usize <= p {
                continue;
            }
            self.c.bytes[out] = self.c.bytes[p];
            out += 1;
        }
        self.c.bytes.truncate(out);
        // The relocations and the rows in code order, each walk past the cuts before them.
        let mut cut = Cursor { q: 0, d: 0 };
        self.body_at = self.moved(&mut cut, self.body_at);
        cut = Cursor { q: 0, d: 0 };
        for r in 0..self.rels.len() {
            let o = self.rels[r].off;
            self.rels.index_mut(r).off = self.moved(&mut cut, o);
        }
        // Rows at one byte after the move: the last stands.
        cut = Cursor { q: 0, d: 0 };
        let mut m: usize = 0;
        for r in 0..self.rows.len() {
            let row = self.rows[r];
            let o = self.moved(&mut cut, (row >> 32) as u32) as u64;
            if m != 0 && self.rows[m - 1] >> 32 == o {
                m -= 1;
            }
            self.rows[m] = o << 32 | row & 0xFFFFFFFF;
            m += 1;
        }
        self.rows.truncate(m);
    }

    // The locals that no access reads or writes once `stack_values` cut its accesses go; the others keep their
    // order. Rewrites surviving indices in place using their original LEB byte width (valid Wasm because
    // `to[l] <= l`), keeping code length, relocations, and line rows unchanged even past 128 locals.
    fn drop_locals(self: &mut Self) {
        let nw = self.nwp as usize;
        let nl = nw + self.locals.len();
        let n = self.c.acc.len();
        if self.locals.len() == 0 {
            return;
        }
        let mut used = Vector::<bool>::with_capacity(nl);
        used.resize_default(nl);
        let mut alive = Vector::<bool>::with_capacity(n);
        // The accesses and the cuts in code order, neither cut overlapping another.
        let mut q: usize = 0;
        for i in 0..n {
            let at = (self.c.acc[i] >> 32) as u32;
            while q < self.cuts.len() && (self.cuts[q] & 0xFFFFFFFF) as u32 <= at {
                q += 1;
            }
            // A cut from the byte after the opcode leaves a `drop` (`stack_values`): no access either.
            let cut = q < self.cuts.len() && (self.cuts[q] >> 32) as u32 <= at + 1;
            alive.push(!cut);
            if !cut {
                used[(self.c.acc[i] & 0xFFFFFFFF) as usize] = true;
            }
        }
        let mut gone = false;
        for l in nw..nl {
            gone = gone || !used[l];
        }
        if !gone {
            return;
        }
        let mut to = Vector::<u32>::with_capacity(nl);
        let mut kept = Vector::<u8>::with_capacity(self.locals.len());
        for l in 0..nl {
            if l < nw {
                to.push(l as u32);
            } else if used[l] {
                to.push((nw + kept.len()) as u32);
                kept.push(self.locals[l - nw]);
            } else {
                to.push(NONE);
            }
        }
        let mut cur = Cursor { q: 0, d: 0 };
        for i in 0..n {
            if !alive[i] {
                continue;
            }
            let at = self.moved(&mut cur, (self.c.acc[i] >> 32) as u32);
            let old_l = (self.c.acc[i] & 0xFFFFFFFF) as u32;
            let wlen = uleb_len(old_l);
            let mut x = to[old_l as usize];
            for b in 0..wlen {
                let last = b + 1 == wlen;
                self.c.bytes[at as usize + 1 + b as usize] = (x & 0x7F) as u8 | ast::pick(last, 0u8, 0x80u8);
                x >>= 7;
            }
        }
        self.locals = kept;
    }

    // Remove code byte `o`, the last instruction's but one: the control positions, relocations and line rows past
    // it move back.
    fn cut_byte(self: &mut Self, o: u32) {
        let _ = self.c.bytes.remove(o as usize);
        let mut k: usize = 0;
        for q in 0..self.c.ctl.len() {
            let x = self.c.ctl[q];
            if x != o {
                self.c.ctl[k] = if x > o {
                    x - 1
                } else {
                    x
                };
                k += 1;
            }
        }
        self.c.ctl.truncate(k);
        for q in 0..self.rels.len() {
            if self.rels[q].off > o {
                self.rels.index_mut(q).off -= 1;
            }
        }
        for q in 0..self.rows.len() {
            let x = (self.rows[q] >> 32) as u32;
            if x > o {
                self.rows[q] = (x - 1) as u64 << 32 | self.rows[q] & 0xFFFFFFFF;
            }
        }
        for q in 0..self.brs.len() {
            if (self.brs[q] >> 32) as u32 > o {
                self.brs[q] -= 1u64 << 32;
            }
        }
        for q in 0..self.end_at.len() {
            if self.end_at[q] > o {
                self.end_at[q] -= 1;
            }
        }
    }

    // `stack_values`' cuts of the `br`s that fall through: a `br d` the `end`s of its `d + 1` innermost labels
    // follow at once, each of no block type, the last not a loop's, goes where the code after those ends
    // runs. Each `br` looks at `d + 1` ends.
    fn dead_brs(self: &mut Self) {
        for q in 0..self.brs.len() {
            let p = (self.brs[q] >> 32) as u32;
            let d = self.brs[q] as u32;
            let at = p + 1 + uleb_len(d);
            // The first `end` at `at`: a binary search.
            let mut lo: usize = 0;
            let mut hi = self.end_at.len();
            while lo < hi {
                let mid = (lo + hi) / 2;
                if self.end_at[mid] < at {
                    lo = mid + 1;
                } else {
                    hi = mid;
                }
            }
            let mut ok = lo + d as usize < self.end_at.len();
            let mut j: u32 = 0;
            while ok && j <= d {
                let k = lo + j as usize;
                let l = self.end_lb[k];
                ok = self.end_at[k] == at + j && self.c.bytes[l.at as usize] == w::BLOCK_EMPTY && (j < d || l.kind != LB_LOOP);
                j += 1;
            }
            if ok {
                self.cuts.push(p as u64 << 32 | at as u64);
            }
        }
    }

    // Whether a control instruction (`Code.ctl`) lies between code bytes `a` and `b`: a binary search.
    // Whether every byte in `[a..b)` is covered by sorted `self.cuts` (so `a` and `b` are adjacent after cuts).
    const fn cuts_cover(self: &Self, a: u32, b: u32) bool {
        if a >= b {
            return a == b;
        }
        let mut lo: usize = 0;
        let mut hi = self.cuts.len();
        while lo < hi {
            let mid = (lo + hi) / 2;
            if (self.cuts[mid] & 0xFFFFFFFF) as u32 <= a {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        let mut pos = a;
        let mut q = lo;
        while pos < b && q < self.cuts.len() {
            let cs = (self.cuts[q] >> 32) as u32;
            let ce = (self.cuts[q] & 0xFFFFFFFF) as u32;
            if cs > pos {
                return false;
            }
            if ce > pos {
                pos = ce;
            }
            q += 1;
        }
        return pos >= b;
    }

    // Fuse post-cut adjacent `local.set L; local.get L` -> `local.tee L` (or cut both when dead)
    // and delete post-cut adjacent self-copies `local.get L; local.set L`.
    fn fuse_adj_locals(self: &mut Self, alive: &mut Vector<bool>, has_cfg: bool, live_after: &Vector<bool>) {
        let n = self.c.acc.len();
        for _pass in 0..4usize {
            self.cuts.sort();
            let mut did = false;
            let mut prev = NONE;
            for i in 0..n {
                if !alive[i] {
                    continue;
                }
                if prev != NONE {
                    let p = prev as usize;
                    let lp = (self.c.acc[p] & 0xFFFFFFFF) as u32;
                    let li = (self.c.acc[i] & 0xFFFFFFFF) as u32;
                    if lp == li {
                        let pat = (self.c.acc[p] >> 32) as u32;
                        let iat = (self.c.acc[i] >> 32) as u32;
                        let len = 1 + uleb_len(lp);
                        if self.cuts_cover(pat + len, iat) && !self.ctl_within(pat, iat) {
                            let bop = self.c.bytes[pat as usize];
                            let iop = self.c.bytes[iat as usize];
                            if bop == w::LOCAL_SET && iop == w::LOCAL_GET {
                                if has_cfg && !live_after[i] {
                                    self.cuts.push(pat as u64 << 32 | (pat + len) as u64);
                                    self.cuts.push(iat as u64 << 32 | (iat + len) as u64);
                                    alive[p] = false;
                                    alive[i] = false;
                                    prev = NONE;
                                } else {
                                    self.c.bytes[pat as usize] = w::LOCAL_TEE;
                                    self.cuts.push(iat as u64 << 32 | (iat + len) as u64);
                                    alive[i] = false;
                                    // `p` (now `local.tee`) remains the last surviving access.
                                }
                                did = true;
                                continue;
                            }
                            if bop == w::LOCAL_GET && iop == w::LOCAL_SET {
                                self.cuts.push(pat as u64 << 32 | (pat + len) as u64);
                                self.cuts.push(iat as u64 << 32 | (iat + len) as u64);
                                alive[p] = false;
                                alive[i] = false;
                                prev = NONE;
                                did = true;
                                continue;
                            }
                            if bop == w::LOCAL_GET && iop == w::LOCAL_TEE {
                                self.cuts.push(iat as u64 << 32 | (iat + len) as u64);
                                alive[i] = false;
                                did = true;
                                continue;
                            }
                        }
                    }
                }
                prev = i as u32;
            }
            if !did {
                break;
            }
        }
    }

    const fn ctl_within(self: &Self, a: u32, b: u32) bool {
        let mut lo: usize = 0;
        let mut hi = self.c.ctl.len();
        while lo < hi {
            let mid = (lo + hi) / 2;
            if self.c.ctl[mid] <= a {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        return lo < self.c.ctl.len() && self.c.ctl[lo] < b;
    }

    // Code byte `o` past the cuts (`stack_values`), `o` at least the last one `at` saw: less the bytes cut
    // before it; one inside a cut, at the cut's start.
    const fn moved(self: &Self, at: &mut Cursor, o: u32) u32 {
        // Each step passes one cut.
        while at.q < self.cuts.len() && self.cuts[at.q] as u32 <= o {
            at.d += self.cuts[at.q] as u32 - (self.cuts[at.q] >> 32) as u32;
            at.q += 1;
        }
        if at.q < self.cuts.len() && (self.cuts[at.q] >> 32) as u32 < o {
            return (self.cuts[at.q] >> 32) as u32 - at.d;
        }
        return o - at.d;
    }

    // The frame: the call area, the slots, the entry's spills; the homes follow (`assign`). False when a
    // call passes an aggregate whose class is unknown.
    fn frame_layout(self: &mut Self) bool {
        let b = self.b();
        let mut area: u32 = 0;
        // Per instruction, whether its block is a failure path's (`fails`).
        self.failing();
        let mut cold = Vector::<bool>::with_capacity(b.insts.len());
        cold.resize_default(b.insts.len());
        for k in 0..b.blocks.len() {
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                cold[i as usize] = self.fails[k];
            }
        }
        self.warm_area = 0;
        for k in 0..b.insts.len() {
            let t = b.insts[k];
            let mut need: u32 = 0;
            if t.op == O_CALL || t.op == O_CALLIND {
                wa::classify(b, t.b, self.vregs, &mut self.cs);
                if self.cs.unknown {
                    return self.refuse("a call passes an aggregate whose C class is unknown");
                }
                need = self.call_bytes(t);
            } else if t.op == O_JMP || t.op == O_BR || t.op == O_SWITCH {
                // An edge passing several memory values goes through the area.
                b.succ_edges(t, &mut self.succ);
                for e in 0..self.succ.len() {
                    let mut n: u32 = 0;
                    for q in 0..b.edge_nargs(self.succ[e]) {
                        let a = b.edge_arg(self.succ[e], q);
                        if self.mem_v(a) {
                            n += type_bytes(self.vt(a), 4) + 15 & ~15u32;
                        }
                    }
                    need = need.max(n);
                }
            }
            area = area.max(need);
            if !cold[k] {
                self.warm_area = self.warm_area.max(need);
            }
        }
        self.falign = 16;
        fill(&mut self.lv.slot_al, b.slots.len(), 0);
        for k in 0..b.slots.len() {
            let al = 1u32 << b.slots[k].align_log2 as u32;
            self.falign = self.falign.max(al);
            self.lv.slot_al.set(k, al);
        }
        let slot_base = area + 15 & ~15u32;
        let mut at = self.lv.place_slots(self.p(), b, slot_base, &mut self.slot_off);
        if self.cg_verify {
            let err = cgv::verify_slot_layout_with(b, &self.lv, slot_base, at, &self.slot_off, &mut self.vscratch);
            assert(err.len() == 0, err);
        }
        // The canary between the slots and the frame memory above them.
        self.canary = NONE;
        if lver::protected(self.p().protect, b) {
            at = at + 3 & ~3u32;
            self.canary = at;
            at += 4;
        }
        // The entry's spills: a parameter or result passed as one scalar of an aggregate.
        let np = b.pool[b.sig as usize];
        fill(&mut self.pspill, np as usize, NONE);
        for k in 0..np {
            let pa = self.me.params[k as usize];
            if pa.leaf && pa.kind != wa::P_SKIP {
                at = at + 15 & ~15u32;
                self.pspill[k as usize] = at;
                at += 16;
            }
        }
        self.res_slot = NONE;
        self.res_local_ok = false;
        if (self.me.ret.kind == wa::P_DIRECT || self.me.ret.kind == wa::P_MULTI) && self.me.ret.leaf {
            if self.can_res_local() {
                self.res_local_ok = true;
            } else {
                at = at + 15 & ~15u32;
                self.res_slot = at;
                at += 16;
            }
        }
        self.home_base = at + 15 & ~15u32;
        self.home_top = 0;
        return true;
    }

    // The call area bytes call `t` needs: copies of its memory values passed by reference, and its
    // variadic buffer.
    const fn call_bytes(self: &Self, t: Inst) u32 {
        let b = self.b();
        let np = b.pool[t.b as usize];
        let mut n: u32 = 0;
        for k in 0..np {
            let pa = self.cs.params[k as usize];
            let pt = b.pool[(t.b + 3 + k) as usize];
            if k >= self.cs.nfixed {
                let (sz, al) = wa::va_slot(b, pt, self.vregs);
                n = (n + al - 1 & ~(al - 1)) + sz;
                if pa.kind == wa::P_REF && (pt & AGG) == 0 {
                    n = (n + 15 & ~15u32) + type_bytes(pa.ty, 4);
                }
            } else if pa.kind == wa::P_REF && (pt & AGG) == 0 {
                n = (n + 15 & ~15u32) + type_bytes(pa.ty, 4);
            }
        }
        return n;
    }

    // Per block, its merge children in ascending reverse postorder.
    fn merge_kids(self: &mut Self) {
        let nb = self.b().blocks.len();
        fill(&mut self.mk_at, nb + 1, 0);
        self.mk.truncate(0);
        for k in 0..nb {
            self.mk_at[k] = self.mk.len() as u32;
            for q in self.sh.kids_at[k]..self.sh.kids_at[k + 1] {
                let y = self.sh.kids[q as usize];
                if self.sh.merge(y) {
                    self.mk.push(y);
                }
            }
        }
        self.mk_at[nb] = self.mk.len() as u32;
    }
}

// log2 of power of two `n`.
const fn log2u(n: u32) u32 {
    return n.trailing_zeros() as u32;
}

// The i64 comparison of integer lane rule `c` (SIMD_CMP_EQ .. SIMD_CMP_GE), signed `sg`.
// i32.add .. i32.shr_s in the order of O_ADD .. O_ASHR (`lshr` before `ashr`); each i64 form is
// `I64_ADD - I32_ADD` past its i32 one.
const INT_OPS: [u8; 13] = [
    w::I32_ADD,
    w::I32_SUB,
    w::I32_MUL,
    w::I32_DIV_S,
    w::I32_DIV_U,
    w::I32_REM_S,
    w::I32_REM_U,
    w::I32_AND,
    w::I32_OR,
    w::I32_XOR,
    w::I32_SHL,
    w::I32_SHR_U,
    w::I32_SHR_S,
];

// i32.eq .. i32.ge_u in the order of C_EQ .. C_UGE; each i64 form is `I64_EQ - I32_EQ` past its i32 one.
const CMP_OPS: [u8; 10] = [
    w::I32_EQ,
    w::I32_NE,
    w::I32_LT_S,
    w::I32_LE_S,
    w::I32_GT_S,
    w::I32_GE_S,
    w::I32_LT_U,
    w::I32_LE_U,
    w::I32_GT_U,
    w::I32_GE_U,
];

// The f32 comparison of float condition `c`: C_OEQ, C_UNE, C_OLT, C_OLE, C_OGT, else C_OGE.
const fn fcmp_op(c: u16) u8 {
    return if c == C_OEQ {
        w::F32_EQ
    } else if c == C_UNE {
        w::F32_NE
    } else if c == C_OLT {
        w::F32_LT
    } else if c == C_OLE {
        w::F32_LE
    } else if c == C_OGT {
        w::F32_GT
    } else {
        w::F32_GE
    };
}

// A walk over the cuts of `Gen::stack_values` in code order: the next cut, the bytes the ones before it cut.
struct Cursor {
    q: usize,
    d: u32,
}

// The instructions the walks of `Gen::dead_from` may read per body, while it takes locals and again while it
// emits the code.
const WALK_BUDGET: u32 = 16384;

// The marks `Gen::value_write` puts on a local access's opcode (`Code.acc_op`): the write of a value, of one
// read; the opcode's bits.
const VW_VALUE: u8 = 0x80;
const VW_ONE: u8 = 0x40;
const VW_OP: u8 = 0x3F;

// At most PEND_MAX values wait on the operand stack (`Gen::stack_order`); the oldest leaves past them.
const PEND_MAX: usize = 32;

// The bytes of `x` as an unsigned LEB128.
const fn uleb_len(x: u32) u32 {
    let mut n: u32 = 1;
    let mut y = x >> 7;
    // Each step takes 7 bits.
    while y != 0 {
        n += 1;
        y >>= 7;
    }
    return n;
}

// Decode an unsigned LEB128 from `bytes` starting at `*p`, advancing `*p`.
const fn read_uleb(bytes: &Vector<u8>, p: &mut usize) u32 {
    let mut v: u32 = 0;
    let mut sh: u32 = 0;
    while *p < bytes.len() && sh < 35 {
        let b = bytes[*p];
        *p += 1;
        v |= (b & 0x7F) as u32 << sh;
        if (b & 0x80) == 0 {
            break;
        }
        sh += 7;
    }
    return v;
}

// Whether a line of a Wasm intrinsic template emits a control-flow or local instruction that
// `Code::op` / `Code::local` would not observe if assembled as raw bytes.
const fn wasm_ctl_or_local(line: str) bool {
    let s = line.trim();
    return s.starts_with("local.") || s.starts_with("block") || s.starts_with("loop") || s.starts_with("if") || s.starts_with(
        "else",
    ) || s.starts_with("end") || s.starts_with("br") || s.starts_with("return") || s.starts_with("unreachable");
}

// ---- Locals and homes ----

extend Gen {
    // Whether a single-scalar aggregate result (`me.ret.kind == P_DIRECT && me.ret.leaf`) is written only
    // by plain `O_STORE` of `me.ret.ty` at offset 0 and never escapes, so it can live in `res_local`
    // instead of linear-memory `res_slot`.
    const fn can_res_local(self: &Self) bool {
        let r = self.me.ret;
        let is_dir = r.kind == wa::P_DIRECT && r.leaf && !pl::in_mem(r.ty);
        let is_mv = r.kind == wa::P_MULTI && r.leaf && self.me.mret_n >= 1 && self.me.mret_n <= 4;
        if !is_dir && !is_mv {
            return false;
        }
        if is_mv {
            for q in 0..self.me.mret_n as usize {
                if pl::in_mem(self.me.mret_ty[q]) {
                    return false;
                }
            }
        }
        let b = self.b();
        let rt = b.pool[b.sig as usize + 2];
        if (rt & AGG) == 0 {
            return false;
        }
        let np = b.pool[b.sig as usize];
        let rval = VPARAM | b.blocks[0].param_start + np;
        for k in 0..b.insts.len() {
            let t = b.insts[k];
            let us = self.lv.uses_of(k as u32);
            let mut hit = false;
            for u in 0..us.len() {
                if us[u] == rval {
                    hit = true;
                    break;
                }
            }
            if !hit || t.op == O_RET {
                continue;
            }
            if t.op != O_STORE || t.a != rval || t.b == rval || self.mem_v(t.b) {
                return false;
            }
            if is_dir {
                if t.c != 0 || self.vt(t.b) != r.ty {
                    return false;
                }
            } else {
                let mut ok = false;
                let vty = self.vt(t.b);
                let vsz = type_bytes(vty, 4);
                let off = t.c as i32;
                if off >= 0 {
                    let uoff = off as u32;
                    for q in 0..self.me.mret_n as usize {
                        let mty = self.me.mret_ty[q];
                        let moff = self.me.mret_off[q];
                        let msz = type_bytes(mty, 4);
                        if uoff == moff && vsz == msz && wa::wtype(vty) == wa::wtype(mty) {
                            ok = true;
                            break;
                        }
                        if !is_float(vty) && !pl::in_mem(vty) && !is_float(mty) && uoff >= moff && uoff + vsz <= moff + msz && vsz < msz && (mty == T_I64 || mty == T_I32) {
                            ok = true;
                            break;
                        }
                    }
                }
                if !ok {
                    return false;
                }
            }
        }
        return true;
    }

    // Build exact per-block CFG interference (`col_idx`, `col_adj`) for multi-block scalar values so
    // `take()` can color non-interfering values into an existing local of the same wasm type without
    // inserting any copies. Capped at 256 multi-block values and 512 blocks.
    fn build_color_graph(self: &mut Self, need: &Vector<bool>, one: &Vector<bool>) {
        self.col_on = false;
        let b = self.b();
        let n = need.len();
        let nb = b.blocks.len();
        if nb <= 1 || nb > 512 {
            return;
        }
        fill(&mut self.col_idx, n, NONE);
        let mut nm: usize = 0;
        let mut col_val = Vector::<u32>::new();
        for x in 0..n {
            if need[x] && !one[x] && !self.mem_x(x as u32) {
                if nm >= 256 {
                    return;
                }
                self.col_idx[x] = nm as u32;
                col_val.push(x as u32);
                nm += 1;
            }
        }
        if nm < 2 {
            return;
        }
        let ni = b.insts.len() as u32;
        let nw: usize = 4;
        let mut b_use = Vector::<u64>::with_capacity(nb * nw);
        b_use.resize_default(nb * nw);
        let mut b_def = Vector::<u64>::with_capacity(nb * nw);
        b_def.resize_default(nb * nw);
        let mut b_in = Vector::<u64>::with_capacity(nb * nw);
        b_in.resize_default(nb * nw);
        let mut b_out = Vector::<u64>::with_capacity(nb * nw);
        b_out.resize_default(nb * nw);
        for k in 0..nb {
            let bk = b.blocks[k];
            let base = k * nw;
            for p in 0..bk.param_len {
                let x = (ni + bk.param_start + p) as usize;
                let ci = self.col_idx[x];
                if ci != NONE {
                    b_def[base + (ci as usize >> 6)] |= 1u64 << (ci & 63) as u64;
                }
            }
            for i in bk.start..bk.start + bk.len {
                let us = self.lv.uses_of(i);
                for u in 0..us.len() {
                    let vx = self.vx(us[u]);
                    if vx != NONE {
                        let ci = self.col_idx[vx as usize];
                        if ci != NONE {
                            let wd = ci as usize >> 6;
                            let bit = 1u64 << (ci & 63) as u64;
                            if (b_def[base + wd] & bit) == 0 {
                                b_use[base + wd] |= bit;
                            }
                        }
                    }
                }
                let ci = self.col_idx[i as usize];
                if ci != NONE {
                    b_def[base + (ci as usize >> 6)] |= 1u64 << (ci & 63) as u64;
                }
            }
            for w_i in 0..nw {
                b_in[base + w_i] = b_use[base + w_i];
            }
        }
        let npos = self.lv.order.len();
        let mut changed = true;
        let mut iter: usize = 0;
        let max_iter = nb + 8;
        while changed && iter < max_iter {
            changed = false;
            iter += 1;
            let mut q = npos;
            while q > 0 {
                q -= 1;
                let k = self.lv.order[q] as usize;
                let bk = b.blocks[k];
                b.succ_edges(b.insts[(bk.start + bk.len - 1) as usize], &mut self.succ);
                let base = k * nw;
                for w_i in 0..nw {
                    let mut ow: u64 = 0;
                    for e in 0..self.succ.len() {
                        let tg = b.edge_target(self.succ[e]) as usize;
                        ow |= b_in[tg * nw + w_i];
                    }
                    b_out[base + w_i] = ow;
                    let ni_w = b_use[base + w_i] | ow & ~b_def[base + w_i];
                    if ni_w != b_in[base + w_i] {
                        b_in[base + w_i] = ni_w;
                        changed = true;
                    }
                }
            }
        }
        // Build symmetric interference matrix `col_adj[nm * 4]`.
        fill(&mut self.col_adj, nm * nw, 0);
        // 1. Values co-live in `b_in[k]` or `b_out[k]`, plus values defined in block `k` vs `b_in[k]` and
        //    vs each other (`b_def[k]`).
        for k in 0..nb {
            let base = k * nw;
            // Co-live in `b_in[k]`.
            for w_i in 0..nw {
                let mut m = b_in[base + w_i];
                while m != 0 {
                    let bit = m.trailing_zeros();
                    m &= m - 1;
                    let a = (w_i << 6) + bit;
                    for w_j in 0..nw {
                        self.col_adj[a * nw + w_j] |= b_in[base + w_j];
                    }
                }
            }
            // Co-live in `b_out[k]`.
            for w_i in 0..nw {
                let mut m = b_out[base + w_i];
                while m != 0 {
                    let bit = m.trailing_zeros();
                    m &= m - 1;
                    let a = (w_i << 6) + bit;
                    for w_j in 0..nw {
                        self.col_adj[a * nw + w_j] |= b_out[base + w_j];
                    }
                }
            }
            // Values defined in block `k` interfere with each other and with `b_in[k]` / `b_out[k]`.
            for w_i in 0..nw {
                let mut m = b_def[base + w_i];
                while m != 0 {
                    let bit = m.trailing_zeros();
                    m &= m - 1;
                    let a = (w_i << 6) + bit;
                    for w_j in 0..nw {
                        let mask = b_def[base + w_j] | b_in[base + w_j] | b_out[base + w_j];
                        self.col_adj[a * nw + w_j] |= mask;
                    }
                }
            }
        }
        // 2. Block parameters interfere with values live-out of any predecessor edge and edge arguments.
        for k in 0..nb {
            let bk = b.blocks[k];
            let base = k * nw;
            b.succ_edges(b.insts[(bk.start + bk.len - 1) as usize], &mut self.succ);
            for e in 0..self.succ.len() {
                let ed = self.succ[e];
                let tg = b.edge_target(ed) as usize;
                let ps = ni + b.blocks[tg].param_start;
                let na = b.edge_nargs(ed);
                let mut emask: [u64; 4] = [0; 4];
                for w_i in 0..nw {
                    emask[w_i] = b_out[base + w_i];
                }
                for a in 0..na {
                    let vx = self.vx(b.edge_arg(ed, a));
                    if vx != NONE {
                        let ci = self.col_idx[vx as usize];
                        if ci != NONE {
                            emask[ci as usize >> 6] |= 1u64 << (ci & 63) as u64;
                        }
                    }
                }
                for a in 0..na {
                    let px = (ps + a) as usize;
                    let ci = self.col_idx[px];
                    if ci != NONE {
                        for w_i in 0..nw {
                            self.col_adj[ci as usize * nw + w_i] |= emask[w_i];
                        }
                    }
                }
            }
        }
        // Symmetrize `col_adj` and clear self-bits.
        for a in 0..nm {
            self.col_adj[a * nw + (a >> 6)] &= ~(1u64 << (a & 63) as u64);
            for w_i in 0..nw {
                let mut m = self.col_adj[a * nw + w_i];
                while m != 0 {
                    let bit = m.trailing_zeros();
                    m &= m - 1;
                    let c = (w_i << 6) + bit;
                    self.col_adj[c * nw + (a >> 6)] |= 1u64 << (a & 63) as u64;
                }
            }
        }
        let nwp = self.nwp as usize;
        fill(&mut self.col_holders, nwp * nw, 0);
        fill(&mut self.col_class, nwp, 255);
        fill(&mut self.col_ok, nwp, false);
        self.col_on = true;
    }

    // Ensure `col_holders`/`col_class`/`col_ok` cover local `l`.
    fn col_ensure(self: &mut Self, l: u32) {
        let need = l as usize + 1;
        while self.col_ok.len() < need {
            self.col_ok.push(false);
            self.col_class.push(255);
            for _ in 0..4usize {
                self.col_holders.push(0);
            }
        }
    }

    // Record that value `x` now holds local `l` (class `k`).
    fn col_bind(self: &mut Self, x: u32, l: u32, k: u8) {
        if !self.col_on {
            return;
        }
        self.col_ensure(l);
        let ci = self.col_idx[x as usize];
        if ci == NONE {
            self.col_ok[l as usize] = false;
            return;
        }
        if self.lref[l as usize] == 1 {
            self.col_class[l as usize] = k;
            self.col_ok[l as usize] = true;
        }
        self.col_holders[l as usize * 4 + (ci as usize >> 6)] |= 1u64 << (ci & 63) as u64;
    }

    // Find an already-active local of class `k` whose current multi-block holders do not interfere with `x`.
    const fn col_find(self: &Self, x: u32, k: u8) u32 {
        if !self.col_on {
            return NONE;
        }
        let ci = self.col_idx[x as usize];
        if ci == NONE {
            return NONE;
        }
        let ab = ci as usize * 4;
        let a0 = self.col_adj[ab];
        let a1 = self.col_adj[ab + 1];
        let a2 = self.col_adj[ab + 2];
        let a3 = self.col_adj[ab + 3];
        for l in 0..self.col_ok.len() {
            if !self.col_ok[l] || self.col_class[l] != k || self.lref[l] == 0 {
                continue;
            }
            let hb = l * 4;
            if (a0 & self.col_holders[hb] | a1 & self.col_holders[hb + 1] | a2 & self.col_holders[hb + 2] | a3 & self.col_holders[hb + 3]) == 0 {
                return l as u32;
            }
        }
        return NONE;
    }

    // The local or home of every value: the entry's parameters at their wasm parameters, the others in
    // live-range order (see the file comment).
    fn assign(self: &mut Self) {
        let b = self.b();
        let n = self.lv.end.len();
        fill(&mut self.local_of, n, NONE);
        fill(&mut self.home, n, NONE);
        fill(&mut self.gone, n, false);
        fill(&mut self.lref, self.nwp as usize, 0);
        fill(&mut self.seen, b.blocks.len(), 0);
        self.walk = 0;
        self.budget = WALK_BUDGET;
        let npos = self.lv.order.len();
        // Ranges: from the definition's position to `end` (`Live::ranges` widened a block parameter's end
        // over the edges into it). A block parameter's range starts at its block: an edge writes it on its
        // own path, past the branch, where no value its source's position holds lives on (that value would
        // live in the target's position).
        let mut start = Vector::<u32>::new();
        let mut end = Vector::<u32>::new();
        fill(&mut start, n, NONE);
        fill(&mut end, n, 0);
        for x in 0..n {
            let d = self.lv.def_blk[x];
            if d != NONE && self.lv.pos[d as usize] != NONE {
                start[x] = self.lv.pos[d as usize];
                end[x] = self.lv.end[x];
            }
        }
        let ni = b.insts.len() as u32;
        // The entry's parameters: where the convention passes them.
        self.entry_params();
        let e0 = ni + b.blocks[0].param_start;
        let e1 = e0 + b.pool[b.sig as usize];
        // Which values need storage: a used result that does not rematerialize, a parameter. An entry
        // parameter in its wasm parameter frees it past its range.
        let mut need = Vector::<bool>::new();
        need.resize_default(n);
        for x in 0..n {
            if start[x] == NONE || self.home[x] != NONE {
                continue;
            }
            if self.local_of[x] != NONE {
                if x as u32 >= e0 && x as u32 < e1 {
                    if self.lv.uses[x] == 0 && self.lv.reads(x as u32) == 0 {
                        // Dead entry parameter: free its wasm parameter local immediately for reuse.
                        self.gone[x] = true;
                        self.free.index_mut(class_of(self.wty(x as u32)) as usize).push(self.local_of[x]);
                    } else {
                        need[x] = true;
                        self.lref[self.local_of[x] as usize] = 1;
                    }
                }
                continue;
            }
            if x < ni as usize {
                // A memory result needs its home even unused: the instruction writes it.
                let t = b.insts[x];
                need[x] = t.ty != T_NONE && !self.remat[x] && !self.lv.pfold[x] && (self.lv.uses[x] != 0 || self.mem_x(
                    x as u32,
                ));
            } else {
                need[x] = (self.lv.uses[x] != 0 || x < (ni + b.params.len() as u32) as usize) && !(self.res_local_ok && x as u32 == e1);
            }
        }
        // A value whose range is one position is freed at its last use (`one`) when it is an instruction's
        // result or an entry parameter in its wasm parameter that no edge writes; the others when the
        // position past their range starts.
        let mut one = Vector::<bool>::new();
        one.resize_default(n);
        for x in 0..n {
            let ep = x as u32 >= e0 && x as u32 < e1 && self.local_of[x] != NONE && self.lv.uses[x] != 0 && self.lv.reads(
                x as u32,
            ) == self.lv.uses[x];
            one[x] = need[x] && start[x] == end[x] && (x < ni as usize || ep);
        }
        self.build_color_graph(&need, &one);
        if self.col_on {
            for x in e0..e1 {
                if need[x as usize] && !one[x as usize] && self.local_of[x as usize] != NONE {
                    let l = self.local_of[x as usize];
                    self.col_bind(x, l, class_of(self.wty(x)) as u8);
                }
            }
        }
        let mut by_start = Vector::<u32>::new();
        let mut by_end = Vector::<u32>::new();
        let mut s_at = Vector::<u32>::new();
        fill(&mut s_at, npos + 1, 0);
        let mut e_at = Vector::<u32>::new();
        fill(&mut e_at, npos + 2, 0);
        for x in 0..n {
            if need[x] && !one[x] {
                s_at[start[x] as usize + 1] += 1;
                e_at[end[x] as usize + 2] += 1;
            }
        }
        for q in 0..npos {
            s_at[q + 1] += s_at[q];
        }
        for q in 0..npos + 1 {
            e_at[q + 1] += e_at[q];
        }
        fill(&mut by_start, s_at[npos] as usize, 0);
        fill(&mut by_end, e_at[npos + 1] as usize, 0);
        let mut sf = Vector::<u32>::with_capacity(npos + 1);
        sf.extend_copy(&s_at);
        let mut ef = Vector::<u32>::with_capacity(npos + 2);
        ef.extend_copy(&e_at);
        for x in 0..n {
            if need[x] && !one[x] {
                by_start[sf[start[x] as usize] as usize] = x as u32;
                sf[start[x] as usize] += 1;
                // Freed when position end + 1 starts.
                by_end[ef[end[x] as usize + 1] as usize] = x as u32;
                ef[end[x] as usize + 1] += 1;
            }
        }
        let mut left = Vector::<u32>::new(); // per value, its uses left in its own block
        fill(&mut left, n, 0);
        for q in 0..npos {
            for j in e_at[q]..e_at[q + 1] {
                self.release(by_end[j as usize]);
            }
            for j in s_at[q]..s_at[q + 1] {
                let x = by_start[j as usize];
                if self.local_of[x as usize] == NONE && !(x < ni && self.lv.def_blk[x as usize] == self.lv.order[q] && self.join_param(
                    x,
                    q as u32,
                )) {
                    self.take(x);
                }
            }
            let k = self.lv.order[q];
            let blk = b.blocks[k as usize];
            for i in blk.start..blk.start + blk.len {
                // A memory result takes its home before its operands free theirs: a lowering may write
                // the result's lanes before it reads every operand lane (a gather's fallback lanes). So
                // does a signed 32- or 64-bit sum or difference whose overflow flag is read: the flag reads
                // the operands after the value is written (`ovf`).
                let own = one[i as usize];
                let ti = b.insts[i as usize];
                let early = own && (self.mem_x(i) || (ti.op == O_ADDO || ti.op == O_SUBO) && ti.aux == OV_SIGNED && type_bits(
                    ti.ty,
                    4,
                ) >= 32 && self.lv.flag_of[i as usize] != NONE);
                if early {
                    self.take(i);
                }
                self.uses.truncate(0);
                self.uses.extend_from_slice(self.lv.uses_of(i));
                for u in 0..self.uses.len() {
                    let x = self.vx(self.uses[u]);
                    if x == NONE || !one[x as usize] {
                        continue;
                    }
                    if left[x as usize] == 0 {
                        left[x as usize] = self.lv.uses[x as usize];
                    }
                    left[x as usize] -= 1;
                    if left[x as usize] == 0 {
                        self.release(x);
                    }
                }
                if own {
                    if !early && !self.join_param(i, q as u32) {
                        self.take(i);
                    }
                    if self.lv.uses[i as usize] == 0 {
                        self.release(i);
                    }
                }
            }
        }
    }

    // Instruction `i` of the block at position `q` takes the local of a block parameter `p` an edge out of
    // the block passes it to, so that edge moves nothing (a loop's new value into its parameter's local):
    // the first of at most 4 such parameters of its type that holds its local alone, whose range ends in
    // the block and that nothing after `i` there reads (no edge passes it on). Whether it did.
    fn join_param(self: &mut Self, i: u32, q: u32) bool {
        if self.mem_x(i) {
            return false;
        }
        let b = self.b();
        let bk = b.blocks[self.lv.order[q as usize] as usize];
        let ti = bk.start + bk.len - 1;
        let ni = b.insts.len() as u32;
        // The candidates first: `take` reuses `succ`.
        let mut cand: [u32; 4] = [NONE; 4];
        let mut nc: usize = 0;
        b.succ_edges(b.insts[ti as usize], &mut self.succ);
        for e in 0..self.succ.len() {
            let ed = self.succ[e];
            let ps = ni + b.blocks[b.edge_target(ed) as usize].param_start;
            for a in 0..b.edge_nargs(ed) {
                if b.edge_arg(ed, a) == i && nc < 4 {
                    cand[nc] = ps + a;
                    nc += 1;
                }
            }
        }
        for c in 0..nc {
            if self.join_to(i, cand[c], q, ti) {
                return true;
            }
        }
        return false;
    }

    // `join_param` of instruction `i` to parameter `p`, the block at position `q` ending at instruction `ti`.
    fn join_to(self: &mut Self, i: u32, p: u32, q: u32, ti: u32) bool {
        let b = self.b();
        let k = self.lv.order[q as usize];
        let ni = b.insts.len() as u32;
        if self.wty(p) != self.wty(i) || self.lv.end[p as usize] != q {
            return false;
        }
        // A parameter of this block that the position's start has not placed yet takes its local first.
        if self.local_of[p as usize] == NONE && self.lv.def_blk[p as usize] == k && !self.mem_x(p) {
            self.take(p);
        }
        if self.local_of[p as usize] == NONE {
            return false;
        }
        let l = self.local_of[p as usize];
        if self.lref[l as usize] != 1 {
            return false;
        }
        let pv = VPARAM | p - ni;
        // A folded or moved value reads it where its reader is (`uses_at`).
        for j in i + 1..ti + 1 {
            self.lv.uses_at(b, j, &mut self.uses);
            for u in 0..self.uses.len() {
                if self.uses[u] == pv {
                    return false;
                }
            }
        }
        self.lref[l as usize] += 1;
        self.local_of[i as usize] = l;
        self.col_bind(i, l, class_of(self.wty(i)) as u8);
        return true;
    }

    // A local or home for value `x`.
    fn take(self: &mut Self, x: u32) {
        let t = self.xty(x);
        if self.mem_x(x) {
            let sz = type_bytes(t, 4) + 15 & ~15u32;
            for q in 0..self.free_home.len() {
                if (self.free_home[q] >> 32) as u32 == sz {
                    self.home[x as usize] = self.free_home[q] as u32;
                    let _ = self.free_home.swap_remove(q);
                    return;
                }
            }
            self.home[x as usize] = self.home_base + self.home_top;
            self.home_top += sz;
            return;
        }
        let wt = self.wty(x);
        let k = class_of(wt) as usize;
        let mut l = self.arg_local(x, k);
        if l == NONE {
            l = (if let Some(f) = self.free.index_mut(k).pop() {
                f
            } else {
                let c = self.col_find(x, k as u8);
                if c != NONE {
                    c
                } else {
                    self.lref.push(0);
                    self.new_local(wt)
                }
            });
        }
        self.lref[l as usize] += 1;
        self.local_of[x as usize] = l;
        self.col_bind(x, l, k as u8);
    }

    // For block parameter `x` (class `k`), the local of an argument an edge into its block passes it, so
    // that edge moves nothing: a free one (off the free list), or the argument's own when no code the
    // block reaches reads the argument (`dead_from`) and no other value holds it (another parameter of the
    // block may have taken it), which both then hold. NONE when there is none.
    fn arg_local(self: &mut Self, x: u32, k: usize) u32 {
        let b = self.b();
        let ni = b.insts.len() as u32;
        if x < ni || x >= ni + b.params.len() as u32 {
            return NONE;
        }
        let tb = self.lv.def_blk[x as usize];
        let q = x - ni - b.blocks[tb as usize].param_start;
        for p in self.lv.pat[tb as usize]..self.lv.pat[tb as usize + 1] {
            let pb = b.blocks[self.lv.preds[p as usize] as usize];
            b.succ_edges(b.insts[(pb.start + pb.len - 1) as usize], &mut self.succ);
            for e in 0..self.succ.len() {
                if b.edge_target(self.succ[e]) != tb {
                    continue;
                }
                let ax = self.vx(b.edge_arg(self.succ[e], q));
                if ax == NONE || self.local_of[ax as usize] == NONE {
                    continue;
                }
                let l = self.local_of[ax as usize];
                if !self.gone[ax as usize] {
                    // Only while the argument alone holds it: a parameter that took it already (an edge
                    // passing one value to two parameters) lives on beside this one.
                    if self.lref[l as usize] == 1 && self.dead_from(tb, ax) {
                        return l;
                    }
                    continue;
                }
                if self.lref[l as usize] != 0 {
                    continue;
                }
                let fr = self.free.index_mut(k);
                for f in 0..fr.len() {
                    if fr[f] == l {
                        let _ = fr.swap_remove(f);
                        return l;
                    }
                }
            }
        }
        return NONE;
    }

    // Whether no code block `k` reaches (`k` too) reads value index `ax`. False past the body's walk
    // budget.
    fn dead_from(self: &mut Self, k: u32, ax: u32) bool {
        let b = self.b();
        self.walk += 1;
        self.wstack.truncate(0);
        self.wstack.push(k);
        self.seen[k as usize] = self.walk;
        // Each step reads one block, which the walk marks once; the budget bounds the instructions.
        while let Some(y) = self.wstack.pop() {
            let blk = b.blocks[y as usize];
            if blk.len > self.budget {
                self.budget = 0;
                return false;
            }
            self.budget -= blk.len;
            for i in blk.start..blk.start + blk.len {
                let us = self.lv.uses_of(i);
                for u in 0..us.len() {
                    if self.vx(us[u]) == ax {
                        return false;
                    }
                }
            }
            b.succ_edges(b.insts[(blk.start + blk.len - 1) as usize], &mut self.wsucc);
            for e in 0..self.wsucc.len() {
                let z = b.edge_target(self.wsucc[e]);
                if self.seen[z as usize] != self.walk {
                    self.seen[z as usize] = self.walk;
                    self.wstack.push(z);
                }
            }
        }
        return true;
    }

    // Value `x`'s local or home is free.
    fn release(self: &mut Self, x: u32) {
        if self.home[x as usize] != NONE {
            let sz = type_bytes(self.xty(x), 4) + 15 & ~15u32;
            self.free_home.push(sz as u64 << 32 | self.home[x as usize] as u64);
            return;
        }
        let l = self.local_of[x as usize];
        if l == NONE {
            return;
        }
        self.gone[x as usize] = true;
        self.lref[l as usize] -= 1;
        if self.col_on && l as usize < self.col_ok.len() {
            let ci = self.col_idx[x as usize];
            if ci != NONE {
                self.col_holders[l as usize * 4 + (ci as usize >> 6)] &= ~(1u64 << (ci & 63) as u64);
            }
            if self.lref[l as usize] == 0 {
                self.col_ok[l as usize] = false;
                for w_i in 0..4usize {
                    self.col_holders[l as usize * 4 + w_i] = 0;
                }
            }
        }
        if self.lref[l as usize] == 0 {
            self.free.index_mut(class_of(self.wty(x)) as usize).push(l);
        }
    }

    // Whether value index `x` lives in frame memory: an i128, or a vector not in a v128 local.
    const fn mem_x(self: &Self, x: u32) bool {
        return pl::in_mem(self.xty(x)) && !self.vreg[x as usize];
    }

    // Whether value `v` lives in frame memory (`mem_x`).
    const fn mem_v(self: &Self, v: Value) bool {
        let x = self.vx(v);
        return pl::in_mem(self.vt(v)) && (x == NONE || !self.vreg[x as usize]);
    }

    // The wasm type of value index `x`'s local.
    const fn wty(self: &Self, x: u32) u8 {
        if self.vreg[x as usize] {
            return w::V128;
        }
        return wa::wtype(self.xty(x));
    }

    // The LIR type of value index `x`.
    const fn xty(self: &Self, x: u32) u8 {
        return lv::xty(self.b(), x);
    }

    // The entry block's parameters: a scalar passed as one wasm value is its wasm parameter's local; the
    // others take homes (filled by the prologue) or are the frame address of their spill.
    const fn entry_params(self: &mut Self) {
        let b = self.b();
        let ni = b.insts.len() as u32;
        let e0 = b.blocks[0].param_start;
        let np = b.pool[b.sig as usize];
        let mut wp: u32 = 0;
        self.sret_local = NONE;
        self.va_local = NONE;
        if self.me.sret() {
            self.sret_local = 0;
            wp = 1;
        }
        for k in 0..np {
            let pa = self.me.params[k as usize];
            let x = ni + e0 + k;
            if pa.kind == wa::P_DIRECT && !pa.leaf {
                self.local_of[x as usize] = wp;
                wp += 1;
            } else if pa.kind == wa::P_DIRECT {
                wp += 1;
            } else if pa.kind == wa::P_V128 && self.vreg[x as usize] {
                self.local_of[x as usize] = wp;
                wp += 1;
            } else if pa.kind == wa::P_I128 {
                wp += 2;
            } else if pa.kind == wa::P_REF && (b.pool[(b.sig + 3 + k) as usize] & AGG) != 0 {
                // An aggregate's address is the pointer.
                self.local_of[x as usize] = wp;
                wp += 1;
            } else if pa.kind != wa::P_SKIP {
                wp += 1;
            }
        }
        if self.me.variadic {
            self.va_local = wp;
        }
        // An aggregate result: the prepended pointer, or the spill slot (its address, a local the prologue
        // sets).
        let rt = b.pool[b.sig as usize + 2];
        if (rt & AGG) != 0 && self.me.sret() {
            self.local_of[(ni + e0 + np) as usize] = 0;
        }
    }
}

// ---- The prologue and the epilogue ----

extend Gen {
    // The frame and the entry's parameters that do not arrive as their own wasm value.
    fn prologue(self: &mut Self) {
        let b = self.b();
        if self.res_local_ok {
            if self.me.ret.kind == wa::P_DIRECT {
                self.res_local[0] = self.new_local(wa::wtype(self.me.ret.ty));
                self.res_local_n = 1;
            } else {
                for q in 0..self.me.mret_n as usize {
                    self.res_local[q] = self.new_local(wa::wtype(self.me.mret_ty[q]));
                }
                self.res_local_n = self.me.mret_n;
            }
        }
        self.frame = self.home_base + self.home_top + 15 & ~15u32;
        let needs_frame = self.frame != 0;
        self.fp = NONE;
        self.osp = NONE;
        self.cold_entry.truncate(0);
        self.leaf_frame = false;
        self.shared_epilogue = false;
        self.ret_br_at = NONE;
        if needs_frame && self.lazy_frame() {
            // The failure paths alone use the frame: each entry into them sets it up (`cold_entry`), and no
            // return restores it.
            self.fp = self.new_local(w::I32);
        } else if needs_frame {
            self.fp = self.new_local(w::I32);
            let mut leaf = self.canary == NONE && self.falign <= 16;
            if leaf {
                for k in 0..b.insts.len() {
                    let ti = b.insts[k];
                    let op = ti.op;
                    let ty = ti.ty;
                    if op == O_CALL || op == O_CALLIND || op == O_PANIC || op == O_ASM || op == O_FMA || ty == T_I128 && (op == O_MUL || op >= O_SDIV && op <= O_UREM || op == O_FPTOSI || op == O_FPTOUI) || (op == O_SITOFP || op == O_UITOFP) && ti.a != VNONE && b.type_of(
                        ti.a,
                    ) == T_I128 {
                        leaf = false;
                        break;
                    }
                }
            }
            self.leaf_frame = leaf;
            if self.falign > 16 {
                self.osp = self.new_local(w::I32);
                self.sp_access(false);
                self.c.local(w::LOCAL_SET, self.osp);
            }
            self.sp_access(false);
            self.c.i32_const(self.frame as i32);
            self.c.op(w::I32_SUB);
            if self.falign > 16 {
                self.c.i32_const(-(self.falign as i32));
                self.c.op(w::I32_AND);
            }
            if leaf {
                self.c.local(w::LOCAL_SET, self.fp);
            } else {
                self.c.local(w::LOCAL_TEE, self.fp);
                self.sp_access(true);
            }
        }
        if self.canary != NONE {
            self.c.local(w::LOCAL_GET, self.fp);
            self.guard();
            self.store_op(T_I32, self.canary);
        }
        let ni = b.insts.len() as u32;
        let e0 = b.blocks[0].param_start;
        let np = b.pool[b.sig as usize];
        let mut wp: u32 = ast::pick(self.me.sret(), 1u32, 0u32);
        for k in 0..np {
            let pa = self.me.params[k as usize];
            let x = ni + e0 + k;
            let pt = b.pool[(b.sig + 3 + k) as usize];
            let used = self.lv.uses[x as usize] != 0;
            if pa.kind == wa::P_DIRECT && !pa.leaf {
                // A narrow signed integer: zero-extended, as every value of its type (the caller extends an
                // unsigned one so already, as the C convention has it).
                let m = narrow_mask(pa.ty);
                if m != 0 && used && pa.sext {
                    self.c.local(w::LOCAL_GET, wp);
                    self.c.i32_const(m as i32);
                    self.c.op(w::I32_AND);
                    self.c.local(w::LOCAL_SET, wp);
                }
                wp += 1;
            } else if pa.kind == wa::P_DIRECT {
                // An aggregate's one scalar: spilled, the value its spill's address.
                let off = self.pspill[k as usize];
                self.c.local(w::LOCAL_GET, self.fp);
                self.c.local(w::LOCAL_GET, wp);
                self.store_op(pa.ty, off);
                if self.local_of[x as usize] != NONE {
                    self.c.local(w::LOCAL_GET, self.fp);
                    self.c.i32_const(off as i32);
                    self.c.op(w::I32_ADD);
                    self.c.local(w::LOCAL_SET, self.local_of[x as usize]);
                }
                wp += 1;
            } else if pa.kind == wa::P_I128 && pa.leaf {
                // An aggregate of one i128: its halves spilled, the value its spill's address.
                let off = self.pspill[k as usize];
                for h in 0..2u32 {
                    self.c.local(w::LOCAL_GET, self.fp);
                    self.c.local(w::LOCAL_GET, wp + h);
                    self.store_op(T_I64, off + 8 * h);
                }
                if self.local_of[x as usize] != NONE {
                    self.c.local(w::LOCAL_GET, self.fp);
                    self.c.i32_const(off as i32);
                    self.c.op(w::I32_ADD);
                    self.c.local(w::LOCAL_SET, self.local_of[x as usize]);
                }
                wp += 2;
            } else if pa.kind == wa::P_I128 {
                if self.home[x as usize] != NONE {
                    let h = self.home[x as usize];
                    self.c.local(w::LOCAL_GET, self.fp);
                    self.c.local(w::LOCAL_GET, wp);
                    self.store_op(T_I64, h);
                    self.c.local(w::LOCAL_GET, self.fp);
                    self.c.local(w::LOCAL_GET, wp + 1);
                    self.store_op(T_I64, h + 8);
                }
                wp += 2;
            } else if pa.kind == wa::P_V128 {
                if self.home[x as usize] != NONE {
                    self.c.local(w::LOCAL_GET, self.fp);
                    self.c.local(w::LOCAL_GET, wp);
                    self.c.simd(w::V128_STORE);
                    self.c.memarg(4, self.home[x as usize]);
                    self.obj().simd = true;
                }
                wp += 1;
            } else if pa.kind == wa::P_REF && (pt & AGG) == 0 {
                // A memory value passed by reference: its bytes into its home.
                if self.home[x as usize] != NONE {
                    let h = self.home[x as usize];
                    self.copy_mem(self.fp, h, wp, 0, type_bytes(pa.ty, 4));
                }
                wp += 1;
            } else if pa.kind != wa::P_SKIP {
                wp += 1;
            }
        }
        // An aggregate result in a spill: its address is the result parameter's value.
        let rt = b.pool[b.sig as usize + 2];
        let rx = (ni + e0 + np) as usize;
        if (rt & AGG) != 0 && self.res_slot != NONE && self.local_of[rx] != NONE {
            self.c.local(w::LOCAL_GET, self.fp);
            self.c.i32_const(self.res_slot as i32);
            self.c.op(w::I32_ADD);
            self.c.local(w::LOCAL_SET, self.local_of[rx]);
        }
    }

    // `fails`: the rare blocks that end in a panic or a trap, then those whose successors all fail, in rounds
    // (at most one per block).
    fn failing(self: &mut Self) {
        let b = self.b();
        let n = b.blocks.len();
        fill(&mut self.fails, n, false);
        for k in 0..n {
            let bk = b.blocks[k];
            let op = b.insts[(bk.start + bk.len - 1) as usize].op;
            self.fails[k] = (bk.flags & BLOCK_RARE) != 0 && (op == O_PANIC || op == O_UNREACHABLE);
        }
        let mut changed = true;
        let mut round: usize = 0;
        while changed && round < n {
            changed = false;
            round += 1;
            for k in 0..n {
                let bk = b.blocks[k];
                if self.fails[k] || (bk.flags & BLOCK_RARE) == 0 {
                    continue;
                }
                b.succ_edges(b.insts[(bk.start + bk.len - 1) as usize], &mut self.succ);
                let mut all = self.succ.len() != 0;
                for e in 0..self.succ.len() {
                    all = all && self.fails[b.edge_target(self.succ[e]) as usize];
                }
                if all {
                    self.fails[k] = true;
                    changed = true;
                }
            }
        }
    }

    // Whether only the failure paths (`fails`, which do not return nor lead back) use the frame: no
    // canary, over-aligned frame, entry spill, result slot or variadic buffer, no parameter home, and every
    // home, read of a slot's address and call area need in a failure path's block. Sets `cold_entry` when so.
    fn lazy_frame(self: &mut Self) bool {
        let b = self.b();
        if self.canary != NONE || self.falign > 16 || self.res_slot != NONE || self.warm_area != 0 || self.me.variadic || self.fails[0] {
            return false;
        }
        for k in 0..self.pspill.len() {
            if self.pspill[k] != NONE {
                return false;
            }
        }
        let ni = b.insts.len();
        for x in ni..self.home.len() {
            if self.home[x] != NONE {
                return false;
            }
        }
        let mut entry = Vector::<bool>::with_capacity(b.blocks.len());
        entry.resize_default(b.blocks.len());
        for k in 0..b.blocks.len() {
            let bk = b.blocks[k];
            let cold = self.fails[k];
            let tm = b.insts[(bk.start + bk.len - 1) as usize];
            if cold && tm.op == O_RET {
                return false;
            }
            for i in bk.start..bk.start + bk.len {
                if cold {
                    continue;
                }
                if self.home[i as usize] != NONE {
                    return false;
                }
                // A slot's address is made where it is read (`remat`): no read of one here.
                let us = self.lv.uses_of(i);
                for q in 0..us.len() {
                    let u = us[q];
                    if (u & (VPARAM | VFLAG)) == 0 && b.insts[u as usize].op == O_SLOTADDR {
                        return false;
                    }
                }
            }
            b.succ_edges(tm, &mut self.succ);
            for e in 0..self.succ.len() {
                let s = b.edge_target(self.succ[e]);
                let sc = self.fails[s as usize];
                if cold && !sc {
                    return false;
                }
                entry[s as usize] = entry[s as usize] || sc && !cold;
            }
        }
        self.cold_entry = entry;
        return true;
    }

    // The frame of a failure path (`lazy_frame`): the stack pointer less the frame, the frame base.
    fn open_frame(self: &mut Self) {
        self.sp_access(false);
        self.c.i32_const(self.frame as i32);
        self.c.op(w::I32_SUB);
        self.c.local(w::LOCAL_TEE, self.fp);
        self.sp_access(true);
    }

    // The value of `__stack_chk_guard` on the operand stack.
    fn guard(self: &mut Self) {
        let k = self.obj().sym("__stack_chk_guard", wo::K_DATA);
        self.data_addr(k, 0);
        self.load_op(T_I32, 0);
    }

    // Check the canary, then restore the stack pointer before a return: on a mismatch
    // `__stack_chk_fail`, which does not return.
    fn epilogue(self: &mut Self) {
        if self.fp == NONE || self.cold_entry.len() != 0 || self.leaf_frame {
            return;
        }
        if self.canary != NONE {
            self.c.local(w::LOCAL_GET, self.fp);
            self.load_op(T_I32, self.canary);
            self.guard();
            self.c.op(w::I32_NE);
            self.open_if();
            self.c.op(w::BLOCK_EMPTY);
            self.call_rt("__stack_chk_fail", [], []);
            self.c.op(w::UNREACHABLE);
            self.c.op(w::END);
        }
        if self.osp != NONE {
            self.c.local(w::LOCAL_GET, self.osp);
        } else {
            self.c.local(w::LOCAL_GET, self.fp);
            self.c.i32_const(self.frame as i32);
            self.c.op(w::I32_ADD);
        }
        self.sp_access(true);
    }

    // Define function symbol `s` with the code.
    fn finish(self: &mut Self, s: u32) bool {
        let ps = self.p().syms[s as usize];
        let k = self.pkg_osym(s);
        let o = self.obj();
        if o.syms[k as usize].def != wo::NONE {
            return self.refuse("a function defined twice in one object");
        }
        wa::encode(&self.me, &mut self.enc);
        let ty = o.type_index(&self.enc);
        let mut fl = ast::pick(ps.linkage == SL_GLOBAL && !self.local, wo::F_HIDDEN, wo::F_LOCAL);
        if ps.used && !ps.no_retain {
            fl |= wo::F_NO_STRIP;
            if ps.linkage == SL_GLOBAL && !self.local && ps.sect == NONE && !self.p().spell(ps.name).starts_with(
                "__sc_",
            ) {
                fl = fl & ~wo::F_HIDDEN | wo::F_EXPORTED;
            }
        }
        let mut f = wo::WFunc {
            sym: k,
            locals: Vector::<u8>::with_capacity(self.locals.len()),
            code: Vector::<u8>::with_capacity(self.c.bytes.len()),
            rels: Vector::<wo::WRel>::with_capacity(self.rels.len()),
            lines: Vector::<ob::OLine>::with_capacity(self.rows.len()),
            body: self.body_at,
        };
        // The rows, the first from the function's start: the prologue takes its location.
        for q in 0..self.rows.len() {
            let l = self.b().lines[(self.rows[q] & 0xFFFFFFFF) as usize];
            let off = if q == 0 {
                0u32
            } else {
                (self.rows[q] >> 32) as u32
            };
            f.lines.push(ob::OLine { off: off, file: l.file, line: l.line, col: l.col });
        }
        f.locals.extend_copy(&self.locals);
        f.code.extend_copy(&self.c.bytes);
        f.rels.extend_copy(&self.rels);
        o.define_func(k, ty, fl, f);
        return true;
    }
}

// ---- Values ----

extend Gen {
    // Push scalar value `v`.
    fn get(self: &mut Self, v: Value) {
        if (v & VFLAG) != 0 && (v & VPARAM) == 0 && (v & ~VFLAG) == self.lazy.0 {
            let (i, x, xa, xb) = self.lazy;
            let t = self.b().insts[i as usize];
            self.ovf_flag(t.op == O_ADDO, t.aux == OV_SIGNED, t.ty == T_I64, x, xa, xb);
            self.lazy.0 = NONE;
            return;
        }
        if (v & (VPARAM | VFLAG)) == 0 && self.remat[v as usize] {
            self.remat_value(v);
            return;
        }
        // A comparison only conditions read (`lv::FOLD_CMP`); a zero extension or a truncation the locals
        // hold so already, a 64-bit value's truncation its low word (`lv::FOLD_FREE_ZEXT`); an extension to
        // 64 bits at its use (`lv::FOLD_WIDEN`).
        if (v & (VPARAM | VFLAG)) == 0 && self.lv.pfold[v as usize] {
            let t = self.b().insts[v as usize];
            if t.op == O_ICMP {
                // A condition's truth, or a moved comparison's 0 or 1 (`lv::FOLD_SINK`).
                self.cmp_push(t, t.aux, !self.lv.sunk[v as usize]);
            } else if self.lv.sunk[v as usize] {
                // A value its reader computes where it reads it (`lv::FOLD_SINK`).
                if is_vec(t.ty) {
                    assert(self.vreg[v as usize], "wasmgen: a moved vector in memory");
                    if t.op == O_LOAD {
                        self.vload_push(t);
                    } else {
                        self.vpush(v, t);
                    }
                } else if t.op == O_LOAD {
                    self.load_push(t);
                } else if t.op == O_SELECT {
                    self.select_push(t);
                } else if t.op >= O_FADD && t.op <= O_FNEG || t.op == O_FSQRT {
                    self.float_push(t);
                } else if t.op == O_PTRADD {
                    self.ptradd_push(t);
                } else {
                    self.int_push(t);
                }
            } else if t.ty != T_I64 || t.op != O_ZEXT && t.op != O_SEXT || !self.ext_load_push(t) {
                // An extension of a moved narrow load is one extending load (`ext_load_push`).
                self.get(t.a);
                if t.ty == T_I64 && (t.op == O_ZEXT || t.op == O_SEXT) {
                    self.c.op(ast::pick(t.op == O_ZEXT, w::I64_EXTEND_I32_U, w::I64_EXTEND_I32_S));
                } else if t.op == O_TRUNC && self.vt(t.a) == T_I64 {
                    self.c.op(w::I32_WRAP_I64);
                }
            }
            return;
        }
        let x = self.vx(v);
        let l = if x == NONE {
            NONE
        } else {
            self.local_of[x as usize]
        };
        if l == NONE {
            let _ = self.refuse("internal: a value without a local");
            self.c.i32_const(0);
            return;
        }
        self.c.local(w::LOCAL_GET, l);
    }

    // Push the value of rematerialized instruction `i`.
    fn remat_value(self: &mut Self, i: u32) {
        let t = self.b().insts[i as usize];
        let op = t.op;
        if op == O_ICONST {
            let bits = t.b as u64 << 32 | t.a as u64;
            if t.ty == T_I64 {
                self.c.i64_const(bits as i64);
            } else {
                self.c.i32_const(t.a as i32);
            }
        } else if op == O_FCONST {
            if t.ty == T_F32 {
                self.c.f32_const(t.a);
            } else {
                self.c.f64_const(t.b as u64 << 32 | t.a as u64);
            }
        } else if op == O_SYMADDR {
            let ps = self.p().syms[self.b().syms[t.a as usize] as usize];
            let k = self.osym_of(t.a);
            self.c.op(w::I32_CONST);
            if ps.kind == SK_FUNC {
                if t.b != 0 {
                    let _ = self.refuse("an offset into a function's address");
                }
                self.fn_type_known(self.b().syms[t.a as usize], k);
                self.reloc(w::R_TABLE_INDEX_SLEB, k, 0);
            } else {
                self.reloc(w::R_MEMORY_ADDR_SLEB, k, t.b as i32);
            }
            self.c.sleb5(0);
        } else if op == O_SLOTADDR {
            self.c.local(w::LOCAL_GET, self.fp);
            let off = self.slot_off[t.a as usize];
            if off != 0 {
                self.c.i32_const(off as i32);
                self.c.op(w::I32_ADD);
            }
        } else {
            // O_RETADDR: wasm walks no frames; C's value is null.
            self.c.i32_const(0);
        }
    }

    // Function object symbol `k` (package symbol `ps`) whose address is taken: an import needs its type,
    // from its body when the package defines it, else from the signature the lowering recorded
    // (`Sym.sig`), else from a call of it anywhere in the package.
    fn fn_type_known(self: &mut Self, ps: u32, k: u32) {
        if self.obj().syms[k as usize].ty != wo::NONE {
            return;
        }
        let p = self.p();
        let y = p.syms[ps as usize];
        let mut sg = wa::WSig::new();
        let mut found = false;
        if y.def != NONE {
            let cb = &p.bodies[y.def as usize];
            wa::classify(cb, cb.sig, self.vregs, &mut sg);
            found = true;
        } else if y.sig != NONE {
            let db = &p.decls[y.sig as usize];
            wa::classify(db, db.sig, self.vregs, &mut sg);
            found = true;
        } else {
            // Bounded by the package's instructions.
            for bi in 0..p.bodies.len() {
                let cb = &p.bodies[bi];
                for j in 0..cb.insts.len() {
                    let ct = cb.insts[j];
                    if ct.op == O_CALL && cb.syms[ct.a as usize] == ps {
                        wa::classify(cb, ct.b, self.vregs, &mut sg);
                        found = true;
                        break;
                    }
                }
                if found {
                    break;
                }
            }
        }
        if !found {
            let _ = self.refuse("the address of an external function no call shows the signature of");
            return;
        }
        let mut enc = Vector::<u8>::new();
        wa::encode(&sg, &mut enc);
        let ty = self.obj().type_index(&enc);
        self.obj().import_type(k, ty);
    }

    // Pop the stack into instruction `i`'s local; drop it when the result has none.
    fn put(self: &mut Self, i: u32) {
        let l = self.local_of[i as usize];
        if l == NONE {
            self.c.op(w::DROP);
            return;
        }
        self.c.local(w::LOCAL_SET, l);
        self.value_write(self.vx(i));
    }

    // The last local access, a `local.set` of value index `x`: marked for `stack_values` (VW_VALUE, and
    // VW_ONE when one instruction or edge reads it, which no loop keeps).
    const fn value_write(self: &mut Self, x: u32) {
        let n = self.c.acc_op.len();
        self.c.acc_op[n - 1] = w::LOCAL_SET | VW_VALUE | ast::pick(self.lv.reads(x) == 1, VW_ONE, 0);
    }

    // The frame offset of memory value `v`.
    fn mhome(self: &mut Self, v: Value) u32 {
        let x = self.vx(v);
        let h = if x == NONE {
            NONE
        } else {
            self.home[x as usize]
        };
        if h == NONE {
            let _ = self.refuse("internal: a memory value without a home");
            return 0;
        }
        return h;
    }

    // Push the address of memory value `v`.
    fn maddr(self: &mut Self, v: Value) {
        let h = self.mhome(v);
        self.c.local(w::LOCAL_GET, self.fp);
        if h != 0 {
            self.c.i32_const(h as i32);
            self.c.op(w::I32_ADD);
        }
    }

    // Push the i64 word `k` of memory value `v`.
    fn mword(self: &mut Self, v: Value, k: u32) {
        let h = self.mhome(v);
        self.c.local(w::LOCAL_GET, self.fp);
        self.load_op(T_I64, h + 8 * k);
    }

    // A load of LIR scalar type `t` at offset `off` of the address on the stack (natural alignment).
    fn load_op(self: &mut Self, t: u8, off: u32) {
        self.load_al(t, off, 15);
    }

    // A load whose alignment claims at most 2^`al` bytes.
    fn load_al(self: &mut Self, t: u8, off: u32, al: u32) {
        let (op, nat) = if t == T_I8 {
            (w::I32_LOAD8_U, 0u32)
        } else if t == T_I16 {
            (w::I32_LOAD16_U, 1u32)
        } else if t == T_I64 {
            (w::I64_LOAD, 3u32)
        } else if t == T_F32 {
            (w::F32_LOAD, 2u32)
        } else if t == T_F64 {
            (w::F64_LOAD, 3u32)
        } else {
            (w::I32_LOAD, 2u32)
        };
        self.c.op(op);
        self.c.memarg(ast::pick(al < nat, al, nat), off);
    }

    // A store of LIR scalar type `t` at offset `off` of the address under the value on the stack.
    fn store_op(self: &mut Self, t: u8, off: u32) {
        self.store_al(t, off, 15);
    }

    fn store_al(self: &mut Self, t: u8, off: u32, al: u32) {
        let (op, nat) = if t == T_I8 {
            (w::I32_STORE8, 0u32)
        } else if t == T_I16 {
            (w::I32_STORE16, 1u32)
        } else if t == T_I64 {
            (w::I64_STORE, 3u32)
        } else if t == T_F32 {
            (w::F32_STORE, 2u32)
        } else if t == T_F64 {
            (w::F64_STORE, 3u32)
        } else {
            (w::I32_STORE, 2u32)
        };
        self.c.op(op);
        self.c.memarg(ast::pick(al < nat, al, nat), off);
    }

    // Copy `n` bytes from `sl + soff` to `dl + doff` (both locals holding addresses).
    fn copy_chunk_load(self: &mut Self, kind: u8, off: u32) {
        if kind == T_NONE {
            self.sop(w::V128_LOAD);
            self.c.memarg(0, off);
        } else {
            self.load_al(kind, off, 0);
        }
    }

    fn copy_chunk_store(self: &mut Self, kind: u8, off: u32) {
        if kind == T_NONE {
            self.sop(w::V128_STORE);
            self.c.memarg(0, off);
        } else {
            self.store_al(kind, off, 0);
        }
    }

    fn copy_mem(self: &mut Self, dl: u32, doff: u32, sl: u32, soff: u32, n: u32) {
        self.copy_mem_ex(dl, doff, sl, soff, n, false);
    }

    // Copy `n` bytes from `sl + soff` to `dl + doff` using SIMD128/scalar chunks with overlapping tails.
    // When `overlap` is true, loads every chunk onto the Wasm value stack before any store (exact memmove).
    fn copy_mem_ex(self: &mut Self, dl: u32, doff: u32, sl: u32, soff: u32, n: u32, overlap: bool) {
        if n == 0 {
            return;
        }
        let mut offs: [u32; 10] = [0; 10];
        let mut kinds: [u8; 10] = [0; 10];
        let mut m: usize = 0;
        if self.simd && n >= 16 {
            let mut k: u32 = 0;
            while k + 16 <= n && m < 10 {
                offs[m] = k;
                kinds[m] = T_NONE;
                m += 1;
                k += 16;
            }
            if k < n && m < 10 {
                offs[m] = n - 16;
                kinds[m] = T_NONE;
                m += 1;
            }
        } else if n >= 8 {
            let mut k: u32 = 0;
            while k + 8 <= n && m < 10 {
                offs[m] = k;
                kinds[m] = T_I64;
                m += 1;
                k += 8;
            }
            if k < n && m < 10 {
                offs[m] = n - 8;
                kinds[m] = T_I64;
                m += 1;
            }
        } else if n >= 4 {
            offs[0] = 0;
            kinds[0] = T_I32;
            m = 1;
            if n > 4 {
                offs[1] = n - 4;
                kinds[1] = T_I32;
                m = 2;
            }
        } else {
            let mut k: u32 = 0;
            if n >= 2 {
                offs[m] = 0;
                kinds[m] = T_I16;
                m += 1;
                k = 2;
            }
            if k < n {
                offs[m] = k;
                kinds[m] = T_I8;
                m += 1;
            }
        }
        if overlap {
            for q in 0..m {
                self.c.local(w::LOCAL_GET, dl);
                self.c.local(w::LOCAL_GET, sl);
                self.copy_chunk_load(kinds[q], soff + offs[q]);
            }
            let mut q = m;
            while q > 0 {
                q -= 1;
                self.copy_chunk_store(kinds[q], doff + offs[q]);
            }
        } else {
            for q in 0..m {
                self.c.local(w::LOCAL_GET, dl);
                self.c.local(w::LOCAL_GET, sl);
                self.copy_chunk_load(kinds[q], soff + offs[q]);
                self.copy_chunk_store(kinds[q], doff + offs[q]);
            }
        }
    }

    // Address `v` as `(local, offset)`: folds a stack slot's frame offset without a scratch local when
    // `so + n` stays in unsigned 32-bit memarg range.
    fn mem_base(self: &mut Self, v: Value, n: u32) (u32, u32) {
        let mut so: u32 = 0;
        if self.slot_addr_of(v, 0, &mut so) && so <= 0xFFFFFFFFu32 - n {
            return (self.fp, so);
        }
        self.get(v);
        let l = self.tmp(w::I32);
        self.c.local(w::LOCAL_SET, l);
        return (l, 0);
    }

    // Fill `n` bytes at `dl + doff` with `byte`, using `v128.store` (when SIMD128 is enabled) or `i64.store`
    // and overlapping tail stores to avoid `memory.fill` hostcalls on small constant sizes.
    fn fill_mem(self: &mut Self, dl: u32, doff: u32, byte: Value, n: u32) {
        if n == 0 {
            return;
        }
        let mut kv: u64 = 0;
        let is_const = self.const_of(byte, &mut kv);
        let b8 = kv & 0xFF;
        if self.simd && n >= 16 {
            let vl = if n > 16 {
                let l = self.tmp(w::V128);
                if is_const {
                    let bb = b8 * 0x0101010101010101u64;
                    self.vconst(bb, bb);
                } else {
                    self.get(byte);
                    self.sop(V_SPLAT[0]);
                }
                self.c.local(w::LOCAL_SET, l);
                l
            } else {
                NONE
            };
            let mut k: u32 = 0;
            while k + 16 <= n {
                self.c.local(w::LOCAL_GET, dl);
                if vl != NONE {
                    self.c.local(w::LOCAL_GET, vl);
                } else if is_const {
                    let bb = b8 * 0x0101010101010101u64;
                    self.vconst(bb, bb);
                } else {
                    self.get(byte);
                    self.sop(V_SPLAT[0]);
                }
                self.sop(w::V128_STORE);
                self.c.memarg(0, doff + k);
                k += 16;
            }
            if k < n {
                self.c.local(w::LOCAL_GET, dl);
                self.c.local(w::LOCAL_GET, vl);
                self.sop(w::V128_STORE);
                self.c.memarg(0, doff + n - 16);
            }
            return;
        }
        if n >= 8 {
            let wl = if n > 8 {
                let l = self.tmp(w::I64);
                if is_const {
                    self.c.i64_const((b8 * 0x0101010101010101u64) as i64);
                } else {
                    self.get(byte);
                    self.c.i32_const(0xFF);
                    self.c.op(w::I32_AND);
                    self.c.op(w::I64_EXTEND_I32_U);
                    self.c.i64_const(0x0101010101010101i64);
                    self.c.op(w::I64_MUL);
                }
                self.c.local(w::LOCAL_SET, l);
                l
            } else {
                NONE
            };
            let mut k: u32 = 0;
            while k + 8 <= n {
                self.c.local(w::LOCAL_GET, dl);
                if wl != NONE {
                    self.c.local(w::LOCAL_GET, wl);
                } else if is_const {
                    self.c.i64_const((b8 * 0x0101010101010101u64) as i64);
                } else {
                    self.get(byte);
                    self.c.i32_const(0xFF);
                    self.c.op(w::I32_AND);
                    self.c.op(w::I64_EXTEND_I32_U);
                    self.c.i64_const(0x0101010101010101i64);
                    self.c.op(w::I64_MUL);
                }
                self.store_al(T_I64, doff + k, 0);
                k += 8;
            }
            if k < n {
                self.c.local(w::LOCAL_GET, dl);
                self.c.local(w::LOCAL_GET, wl);
                self.store_al(T_I64, doff + n - 8, 0);
            }
            return;
        }
        if n >= 4 {
            let bl = if n > 4 {
                let l = self.tmp(w::I32);
                if is_const {
                    self.c.i32_const((b8 * 0x01010101u64) as i32);
                } else {
                    self.get(byte);
                    self.c.i32_const(0xFF);
                    self.c.op(w::I32_AND);
                    self.c.i32_const(0x01010101i32);
                    self.c.op(w::I32_MUL);
                }
                self.c.local(w::LOCAL_SET, l);
                l
            } else {
                NONE
            };
            self.c.local(w::LOCAL_GET, dl);
            if bl != NONE {
                self.c.local(w::LOCAL_GET, bl);
            } else if is_const {
                self.c.i32_const((b8 * 0x01010101u64) as i32);
            } else {
                self.get(byte);
                self.c.i32_const(0xFF);
                self.c.op(w::I32_AND);
                self.c.i32_const(0x01010101i32);
                self.c.op(w::I32_MUL);
            }
            self.store_al(T_I32, doff, 0);
            if n > 4 {
                self.c.local(w::LOCAL_GET, dl);
                self.c.local(w::LOCAL_GET, bl);
                self.store_al(T_I32, doff + n - 4, 0);
            }
            return;
        }
        let mut k: u32 = 0;
        let bl = if !is_const && n == 3 {
            let l = self.tmp(w::I32);
            self.get(byte);
            self.c.local(w::LOCAL_SET, l);
            l
        } else {
            NONE
        };
        if n >= 2 {
            self.c.local(w::LOCAL_GET, dl);
            if is_const {
                self.c.i32_const((b8 * 0x0101u64) as i32);
            } else {
                if bl != NONE {
                    self.c.local(w::LOCAL_GET, bl);
                } else {
                    self.get(byte);
                }
                self.c.i32_const(0xFF);
                self.c.op(w::I32_AND);
                self.c.i32_const(0x0101i32);
                self.c.op(w::I32_MUL);
            }
            self.store_al(T_I16, doff, 0);
            k = 2;
        }
        if k < n {
            self.c.local(w::LOCAL_GET, dl);
            if is_const {
                self.c.i32_const(b8 as i32);
            } else if bl != NONE {
                self.c.local(w::LOCAL_GET, bl);
            } else {
                self.get(byte);
            }
            self.store_al(T_I8, doff + k, 0);
        }
    }

    // Narrow integer of type `t` on the stack (zero-extended in i32): sign-extended to 32 bits.
    fn sx(self: &mut Self, t: u8) {
        if t == T_I8 {
            self.c.op(w::I32_EXTEND8_S);
        } else if t == T_I16 {
            self.c.op(w::I32_EXTEND16_S);
        }
    }

    // An i32 on the stack truncated to narrow type `t`'s bits.
    fn canon(self: &mut Self, t: u8) {
        let m = narrow_mask(t);
        if m != 0 {
            self.c.i32_const(m as i32);
            self.c.op(w::I32_AND);
        }
    }

    // Push value `v` sign-extended when `signed` and narrow.
    fn get_ext(self: &mut Self, v: Value, signed: bool) {
        self.get(v);
        if signed {
            let t = self.vt(v);
            self.sx(t);
        }
    }
}

// ---- Instructions ----

extend Gen {
    // Compile non-terminator instruction `i`.
    fn inst(self: &mut Self, i: u32) bool {
        let b = self.b();
        let t = b.insts[i as usize];
        let op = t.op;
        if self.remat[i as usize] || self.lv.pfold[i as usize] {
            return true;
        }
        if op == O_WCONST {
            if self.local_of[i as usize] == NONE && self.home[i as usize] == NONE {
                return true;
            }
            if self.simd && (t.b == 2 || vfit(t.ty)) {
                self.vpre(i);
                self.vconst(b.words[t.a as usize], ast::pick(t.b == 2, b.words[t.a as usize + t.b as usize - 1], 0));
                self.vpost(i);
                return true;
            }
            let h = self.home[i as usize];
            for k in 0..t.b {
                self.c.local(w::LOCAL_GET, self.fp);
                self.c.i64_const(b.words[(t.a + k) as usize] as i64);
                self.store_op(T_I64, h + 8 * k);
            }
            return true;
        }
        if op == O_VEXTRACT && !self.mem_v(t.a) {
            self.vget(t.a);
            self.lane_op(VL_EXTRACT, t.ty);
            self.c.byte(t.aux as u8);
            self.put(i);
            return true;
        }
        if op == O_VEXTRACT {
            // The lane's load from the vector's home; an integer narrowed to its i32 local.
            self.ld_lane(t.a, t.aux, t.ty, false, false);
            if !is_float(t.ty) && wa::wtype(t.ty) == w::I32 {
                self.c.op(w::I32_WRAP_I64);
            }
            self.put(i);
            return true;
        }
        if is_vec(t.ty) && op != O_LOAD && op != O_SELECT && op != O_CALL && op != O_CALLIND && op != O_VAARG && op != O_BITCAST || op == O_VOP {
            return self.vector(i, t);
        }
        if op == O_HTOF || op == O_FTOH {
            // wasm32 converts no binary16 value (`Package.half` is HALF_NONE there).
            return self.refuse("a binary16 conversion");
        }
        if op >= O_ADD && op <= O_NOT {
            if t.ty == T_I128 {
                return self.int128(i, t);
            }
            self.int_push(t);
            self.put(i);
            return true;
        }
        if op == O_CLZ || op == O_CTZ || op == O_POPCNT {
            self.count_push(t);
            self.put(i);
            return true;
        }
        if op == O_BSWAP {
            return self.byte_swap(i, t);
        }
        if op == O_ADDO || op == O_SUBO || op == O_MULO {
            return self.ovf(i, t);
        }
        if op == O_ICMP {
            return self.icmp(i, t);
        }
        if op == O_FCMP {
            return self.fcmp(i, t);
        }
        if op == O_MULHU || op == O_MULHS {
            return self.mulhu(i, t);
        }
        if op == O_FMA {
            // wasm has no scalar fused multiply-add: the C library's, which rounds once.
            self.get(t.a);
            self.get(t.b);
            self.get(t.c);
            if t.ty == T_F64 {
                self.call_rt("fma", [w::F64, w::F64, w::F64], [w::F64]);
            } else {
                self.call_rt("fmaf", [w::F32, w::F32, w::F32], [w::F32]);
            }
            self.put(i);
            return true;
        }
        if op >= O_FADD && op <= O_FNEG || op == O_FSQRT {
            self.float_push(t);
            self.put(i);
            return true;
        }
        if op >= O_SEXT && op <= O_INTTOPTR {
            return self.convert(i, t);
        }
        if op == O_PTRADD {
            self.ptradd_push(t);
            self.put(i);
            return true;
        }
        if op == O_LOAD || op == O_ALOAD {
            return self.load(i, t);
        }
        if op == O_STORE || op == O_ASTORE {
            return self.store(t);
        }
        if op == O_ARMW || op == O_ACAS {
            return self.atomic(i, t);
        }
        if op == O_FENCE || op == O_VAEND {
            return true;
        }
        if op == O_SYS {
            // wasm has no spin instruction; the barriers emit nothing. Its other operations are other
            // processors'.
            if t.aux == SYS_SPIN || t.aux == SYS_BARRIER || t.aux == SYS_KEEP || sys_is_prefetch(t.aux) || t.aux == SYS_SFENCE {
                return true;
            }
            return self.refuse("a system operation of another processor");
        }
        if op == O_ASM {
            return self.asm_inst(t);
        }
        if op == O_MEMCPY || op == O_MEMSET {
            let mut n: u64 = 0;
            let overlap = op == O_MEMCPY && t.aux == MEM_OVERLAP;
            let lim: u64 = ast::pick(self.simd, 128u64, 64u64);
            if self.const_of(t.c, &mut n) && n > 0 && n <= lim {
                let nu = n as u32;
                let (dl, doff) = self.mem_base(t.a, nu);
                if op == O_MEMSET {
                    self.fill_mem(dl, doff, t.b, nu);
                } else {
                    let (sl, soff) = self.mem_base(t.b, nu);
                    self.copy_mem_ex(dl, doff, sl, soff, nu, overlap);
                }
                return true;
            }
            // The bulk memory forms (`memory.copy` takes overlapping regions as memmove does), on memory 0.
            self.get(t.a);
            self.get(t.b);
            self.get(t.c);
            if self.vt(t.c) == T_I64 {
                self.c.op(w::I32_WRAP_I64);
            }
            self.c.op(0xFC);
            if op == O_MEMSET {
                self.c.uleb(0xB);
                self.c.uleb(0);
            } else {
                self.c.uleb(0xA);
                self.c.uleb(0);
                self.c.uleb(0);
            }
            self.obj().bulk = true;
            return true;
        }
        if op == O_SELECT {
            return self.select_op(i, t);
        }
        if op == O_CALL || op == O_CALLIND {
            return self.call(i, t);
        }
        if op == O_VASTART {
            self.get(t.a);
            if self.va_local == NONE {
                return self.refuse("va_start in a function that is not variadic");
            }
            self.c.local(w::LOCAL_GET, self.va_local);
            self.store_op(T_PTR, 0);
            return true;
        }
        if op == O_VAARG {
            return self.va_arg(i, t);
        }
        return self.refuse("an instruction the wasm generator does not compile");
    }

    // Push the value of integer operation `t`.
    // Scalar float operation `t` (O_FADD .. O_FNEG, O_FSQRT) onto the stack.
    fn float_push(self: &mut Self, t: Inst) {
        let op = t.op;
        let d = t.ty == T_F64;
        if op == O_FNEG {
            self.get(t.a);
            self.c.op(ast::pick(d, w::F64_NEG, w::F32_NEG));
        } else if op == O_FSQRT {
            self.get(t.a);
            self.c.op(ast::pick(d, w::F64_SQRT, w::F32_SQRT));
        } else {
            let swap = (op == O_FADD || op == O_FMUL) && self.swap_reads(t.a, t.b);
            self.get(ast::pick(swap, t.b, t.a));
            self.get(ast::pick(swap, t.a, t.b));
            self.c.op(ast::pick(d, w::F64_ADD, w::F32_ADD) + (op - O_FADD));
        }
    }

    // Pointer sum `t` onto the stack: the base, the index times its scale, the offset.
    fn ptradd_push(self: &mut Self, t: Inst) {
        self.get(t.a);
        if t.b != VNONE {
            self.get(t.b);
            if scale_of(t) != 1 {
                self.c.i32_const(scale_of(t) as i32);
                self.c.op(w::I32_MUL);
            }
            self.c.op(w::I32_ADD);
        }
        if t.c != 0 {
            self.c.i32_const(t.c as i32);
            self.c.op(w::I32_ADD);
        }
    }

    fn int_push(self: &mut Self, t: Inst) {
        let op = t.op;
        if op >= O_CLZ && op <= O_POPCNT {
            self.count_push(t);
            return;
        }
        let ty = t.ty;
        let wide = ty == T_I64;
        let signed = op == O_SDIV || op == O_SREM || op == O_ASHR;
        if op == O_NEG {
            if wide {
                self.c.i64_const(0);
            } else {
                self.c.i32_const(0);
            }
            self.get(t.a);
            self.c.op(ast::pick(wide, w::I64_SUB, w::I32_SUB));
        } else if op == O_NOT {
            self.get(t.a);
            if wide {
                self.c.i64_const(-1);
                self.c.op(w::I64_XOR);
            } else {
                self.c.i32_const(-1);
                self.c.op(w::I32_XOR);
            }
        } else {
            // A commutative operation reads first the operand that keeps more values on the stack.
            let comm = op == O_ADD || op == O_MUL || op >= O_AND && op <= O_XOR;
            let swap = comm && self.swap_reads(t.a, t.b);
            self.get_ext(ast::pick(swap, t.b, t.a), signed);
            if op == O_ASHR {
                self.get(t.b);
            } else {
                self.get_ext(ast::pick(swap, t.a, t.b), signed);
            }
            let k = op - O_ADD;
            let o32 = INT_OPS[k as usize];
            self.c.op(
                if wide {
                    o32 + (w::I64_ADD - w::I32_ADD)
                } else {
                    o32
                },
            );
        }
        let keeps = op == O_AND || op == O_OR || op == O_XOR || op == O_UDIV || op == O_UREM || op == O_LSHR;
        if !wide && !keeps {
            self.canon(ty);
        }
    }

    // The high half of a product (`O_MULHU`, `O_MULHS`): up to 32 bits, the extended operands' 64-bit
    // product shifted down; 64 bits, `mulh64` of the operands.
    fn mulhu(self: &mut Self, i: u32, t: Inst) bool {
        let sgn = t.op == O_MULHS;
        if t.ty != T_I64 {
            let bits = type_bits(t.ty, 4);
            let ext = ast::pick(sgn, w::I64_EXTEND_I32_S, w::I64_EXTEND_I32_U);
            self.get_ext(t.a, sgn);
            self.c.op(ext);
            self.get_ext(t.b, sgn);
            self.c.op(ext);
            self.c.op(w::I64_MUL);
            self.c.i64_const(bits);
            self.c.op(ast::pick(sgn, w::I64_SHR_S, w::I64_SHR_U));
            self.c.op(w::I32_WRAP_I64);
            // A signed narrow result back to its bits zero-extended, as every value of its type.
            if sgn {
                self.canon(t.ty);
            }
            self.put(i);
            return true;
        }
        // A signed one reads the operands again (their signs): in locals, their own when they have them.
        let la = self.plain_local(t.a);
        let lb = self.plain_local(t.b);
        if sgn {
            let x = self.local_for(t.a, la);
            let y = self.local_for(t.b, lb);
            self.mulh64(sgn, x, y, VNONE, VNONE);
        } else {
            self.mulh64(false, la, lb, t.a, t.b);
        }
        self.put(i);
        return true;
    }

    // Push the high 64 bits of the product of i64 locals `x` and `y` (signed `sgn`; NONE: values `va` and
    // `vb`, read once), from the four products of their 32-bit halves (wasm has no wider multiply): high =
    // ah * bh + (ah * bl >> 32) + (cross >> 32), cross = (al * bl >> 32) + (ah * bl & m) + al * bh, less for a
    // signed one each operand where the other is negative.
    fn mulh64(self: &mut Self, sgn: bool, x: u32, y: u32, va: Value, vb: Value) {
        let al = self.tmp(w::I64);
        let ah = self.tmp(w::I64);
        let bl = self.tmp(w::I64);
        let bh = self.tmp(w::I64);
        let hl = self.tmp(w::I64);
        if x == NONE {
            self.get(va);
        }
        self.halves(x, al, ah);
        if y == NONE {
            self.get(vb);
        }
        self.halves(y, bl, bh);
        // hl = ah * bl
        self.c.local(w::LOCAL_GET, ah);
        self.c.local(w::LOCAL_GET, bl);
        self.c.op(w::I64_MUL);
        self.c.local(w::LOCAL_SET, hl);
        // ah * bh + (hl >> 32)
        self.c.local(w::LOCAL_GET, ah);
        self.c.local(w::LOCAL_GET, bh);
        self.c.op(w::I64_MUL);
        self.c.local(w::LOCAL_GET, hl);
        self.c.i64_const(32);
        self.c.op(w::I64_SHR_U);
        self.c.op(w::I64_ADD);
        // cross = (al * bl >> 32) + (hl & m) + al * bh, then its high half
        self.c.local(w::LOCAL_GET, al);
        self.c.local(w::LOCAL_GET, bl);
        self.c.op(w::I64_MUL);
        self.c.i64_const(32);
        self.c.op(w::I64_SHR_U);
        self.c.local(w::LOCAL_GET, hl);
        self.c.i64_const(0xFFFFFFFF);
        self.c.op(w::I64_AND);
        self.c.op(w::I64_ADD);
        self.c.local(w::LOCAL_GET, al);
        self.c.local(w::LOCAL_GET, bh);
        self.c.op(w::I64_MUL);
        self.c.op(w::I64_ADD);
        self.c.i64_const(32);
        self.c.op(w::I64_SHR_U);
        self.c.op(w::I64_ADD);
        if sgn {
            for k in 0..2u32 {
                let (p, q) = if k == 0 {
                    (x, y)
                } else {
                    (y, x)
                };
                self.c.local(w::LOCAL_GET, p);
                self.c.i64_const(63);
                self.c.op(w::I64_SHR_S);
                self.c.local(w::LOCAL_GET, q);
                self.c.op(w::I64_AND);
                self.c.op(w::I64_SUB);
            }
        }
    }

    // The high halves of the products of each pair of lanes of vectors `t.a` and `t.b` (`O_MULHU`,
    // `O_MULHS`): lanes below 8 bytes as the extended lanes' product shifted down, 8-byte ones by `mulh64`.
    fn vec_mulh(self: &mut Self, i: u32, t: Inst) {
        let sgn = t.op == O_MULHS;
        let lt = lane_type(t.ty);
        let lb = type_bits(lt, 4);
        let d = self.vdef(i);
        let x = self.tmp(w::I64);
        let y = self.tmp(w::I64);
        for k in 0..lanes(t.ty) {
            self.ld_lane_to(x, t.a, k, lt, sgn, false);
            self.ld_lane_to(y, t.b, k, lt, sgn, false);
            if lb == 64 {
                self.mulh64(sgn, x, y, VNONE, VNONE);
            } else {
                self.c.local(w::LOCAL_GET, x);
                self.c.local(w::LOCAL_GET, y);
                self.c.op(w::I64_MUL);
                self.c.i64_const(lb);
                self.c.op(ast::pick(sgn, w::I64_SHR_S, w::I64_SHR_U));
            }
            self.c.local(w::LOCAL_SET, x);
            self.st_lane(x, d, k, lt, false);
        }
    }

    // The 32-bit halves of i64 local `v` (NONE: the value on the stack) into locals `lo` and `hi`.
    fn halves(self: &mut Self, v: u32, lo: u32, hi: u32) {
        // From local `v`, read twice; else from the stack, through `lo`.
        let src = if v != NONE {
            self.c.local(w::LOCAL_GET, v);
            v
        } else {
            self.c.local(w::LOCAL_TEE, lo);
            lo
        };
        self.c.i64_const(32);
        self.c.op(w::I64_SHR_U);
        self.c.local(w::LOCAL_SET, hi);
        self.c.local(w::LOCAL_GET, src);
        self.c.i64_const(0xFFFFFFFF);
        self.c.op(w::I64_AND);
        self.c.local(w::LOCAL_SET, lo);
    }

    // The bytes of `t.a` reversed (`O_BSWAP`; wasm has no instruction for it). 32 bits: the even bytes rotated
    // right by 8 or the value rotated right by 24, each kept to its bytes `0x00FF00FF` (LLVM's form); 16: the
    // two bytes swapped; 64: bytes, then halves of 32 bits swapped in pairs, then the words rotated.
    fn byte_swap(self: &mut Self, i: u32, t: Inst) bool {
        // The operand's own local, when it has one, serves as the copy the two halves read.
        let own = self.plain_local(t.a);
        if t.ty == T_I16 {
            let x = self.copy_of(t.a, own);
            self.c.i32_const(8);
            self.c.op(w::I32_SHL);
            self.c.local(w::LOCAL_GET, x);
            self.c.i32_const(8);
            self.c.op(w::I32_SHR_U);
            self.c.op(w::I32_OR);
            self.c.i32_const(0xFFFF);
            self.c.op(w::I32_AND);
        } else if t.ty == T_I32 || t.ty == T_PTR {
            let x = self.copy_of(t.a, own);
            self.c.i32_const(0x00FF00FF);
            self.c.op(w::I32_AND);
            self.c.i32_const(8);
            self.c.op(w::I32_ROTR);
            self.c.local(w::LOCAL_GET, x);
            self.c.i32_const(24);
            self.c.op(w::I32_ROTR);
            self.c.i32_const(0x00FF00FF);
            self.c.op(w::I32_AND);
            self.c.op(w::I32_OR);
        } else {
            let x = self.tmp(w::I64);
            self.get(t.a);
            let steps: [(i64, i64); 2] = [(0x00FF00FF00FF00FF, 8), (0x0000FFFF0000FFFF, 16)];
            for k in 0..2usize {
                let (m, s) = steps[k];
                self.c.local(w::LOCAL_TEE, x);
                self.c.i64_const(m);
                self.c.op(w::I64_AND);
                self.c.i64_const(s);
                self.c.op(w::I64_SHL);
                self.c.local(w::LOCAL_GET, x);
                self.c.i64_const(s);
                self.c.op(w::I64_SHR_U);
                self.c.i64_const(m);
                self.c.op(w::I64_AND);
                self.c.op(w::I64_OR);
            }
            self.c.i64_const(32);
            self.c.op(w::I64_ROTL);
        }
        self.put(i);
        return true;
    }

    // Bit count `t` onto the stack.
    fn count_push(self: &mut Self, t: Inst) {
        let ty = t.ty;
        let bits = type_bits(ty, 4);
        if ty == T_I64 {
            self.get(t.a);
            self.c.op(w::I64_CLZ + (t.op - O_CLZ));
        } else if t.op == O_CLZ {
            self.get(t.a);
            self.c.op(w::I32_CLZ);
            if bits < 32 {
                self.c.i32_const((32 - bits) as i32);
                self.c.op(w::I32_SUB);
            }
        } else if t.op == O_CTZ {
            self.get(t.a);
            if bits < 32 {
                self.c.i32_const((1u32 << bits) as i32);
                self.c.op(w::I32_OR);
            }
            self.c.op(w::I32_CTZ);
        } else {
            self.get(t.a);
            self.c.op(w::I32_POPCNT);
        }
    }

    // 64-bit value `v` in a local: its own (`own`, from `plain_local`), else a scratch one it is written to.
    fn local_for(self: &mut Self, v: Value, own: u32) u32 {
        if own != NONE {
            return own;
        }
        let x = self.tmp(w::I64);
        self.get(v);
        self.c.local(w::LOCAL_SET, x);
        return x;
    }

    // 32-bit value `v` on the stack and a local holding it: its own (`own`, from `plain_local`), else a
    // scratch one it is written to.
    fn copy_of(self: &mut Self, v: Value, own: u32) u32 {
        self.get(v);
        if own != NONE {
            return own;
        }
        let x = self.tmp(w::I32);
        self.c.local(w::LOCAL_TEE, x);
        return x;
    }

    // The local `get` reads value `v` from, NONE when it makes it otherwise (a constant, a fold) or has none.
    const fn plain_local(self: &Self, v: Value) u32 {
        if v == VNONE || (v & VFLAG) != 0 || (v & VPARAM) == 0 && (self.remat[v as usize] || self.lv.pfold[v as usize]) {
            return NONE;
        }
        let x = self.vx(v);
        return if x == NONE {
            NONE
        } else {
            self.local_of[x as usize]
        };
    }

    // A checked operation: its wrapped value and its flag (1 when the exact result does not fit).
    fn ovf(self: &mut Self, i: u32, t: Inst) bool {
        let ty = t.ty;
        let op = t.op;
        let signed = t.aux == OV_SIGNED;
        let fx = self.lv.flag_of[i as usize];
        let fl = if fx == NONE {
            NONE
        } else {
            self.local_of[fx as usize]
        };
        if ty == T_I64 && op == O_MULO {
            return self.mulo64(i, t, signed, fx, fl);
        }
        let wide = ty == T_I64;
        let bits = type_bits(ty, 4);
        // An i32 product is exact in 64 bits.
        let big = op == O_MULO && bits == 32;
        // Fast path: overflow flag is unused, so emit the plain wrapped operation with zero scratch locals.
        if fl == NONE {
            if self.local_of[i as usize] == NONE {
                return true;
            }
            self.get(t.a);
            self.get(t.b);
            let o = if op == O_ADDO {
                w::I32_ADD
            } else if op == O_SUBO {
                w::I32_SUB
            } else {
                w::I32_MUL
            };
            let d = if wide {
                w::I64_ADD - w::I32_ADD
            } else {
                0u8
            };
            self.c.op(o + d);
            if bits < 32 {
                self.canon(ty);
            }
            self.put(i);
            return true;
        }
        let wt = ast::pick(wide || big, w::I64, w::I32);
        if bits < 32 || big {
            // In 32 bits (a narrow type) or 64 (an i32 product): exact, then compared with its truncation.
            let x = self.tmp(wt);
            let big_r = big;
            for q in 0..2 {
                let v = ast::pick(q == 0, t.a, t.b);
                self.get_ext(v, signed);
                if big_r {
                    self.c.op(ast::pick(signed, w::I64_EXTEND_I32_S, w::I64_EXTEND_I32_U));
                }
            }
            let o = if op == O_ADDO {
                w::I32_ADD
            } else if op == O_SUBO {
                w::I32_SUB
            } else {
                w::I32_MUL
            };
            self.c.op(
                if big_r {
                    o + (w::I64_ADD - w::I32_ADD)
                } else {
                    o
                },
            );
            self.c.local(w::LOCAL_SET, x);
            if self.local_of[i as usize] != NONE {
                self.c.local(w::LOCAL_GET, x);
                if big_r {
                    self.c.op(w::I32_WRAP_I64);
                } else {
                    self.canon(ty);
                }
                self.c.local(w::LOCAL_SET, self.local_of[i as usize]);
                self.value_write(i);
            }
            // Emit the overflow flag last so an immediately following `O_BR` / `O_SELECT` fuses `local.set fl; local.get fl`.
            self.c.local(w::LOCAL_GET, x);
            if big_r {
                self.c.local(w::LOCAL_GET, x);
                self.c.op(w::I32_WRAP_I64);
                self.c.op(ast::pick(signed, w::I64_EXTEND_I32_S, w::I64_EXTEND_I32_U));
                self.c.op(w::I64_NE);
            } else {
                self.c.local(w::LOCAL_GET, x);
                self.canon(ty);
                if signed {
                    self.sx(ty);
                }
                self.c.op(w::I32_NE);
            }
            self.c.local(w::LOCAL_SET, fl);
            self.value_write(fx);
            return true;
        }
        // 32 or 64 bits, add or subtract: the wrapped value, and the flag from its operands. An operand in a
        // local is read there again (an unsigned sum does not read its second again); the value goes to its
        // own local when that is neither operand's.
        let add = op == O_ADDO;
        let la = self.plain_local(t.a);
        let lb = self.plain_local(t.b);
        self.get(t.a);
        let xa = if la != NONE {
            la
        } else {
            let ra = self.tmp(wt);
            self.c.local(w::LOCAL_TEE, ra);
            ra
        };
        self.get(t.b);
        let xb = if lb != NONE || add && !signed {
            lb
        } else {
            let rb = self.tmp(wt);
            self.c.local(w::LOCAL_TEE, rb);
            rb
        };
        let li = self.local_of[i as usize];
        let x = if li != NONE && li != la && (li != lb || add && !signed) {
            li
        } else {
            self.tmp(wt)
        };
        let o = ast::pick(add, w::I32_ADD, w::I32_SUB);
        let d = if wide {
            w::I64_ADD - w::I32_ADD
        } else {
            0u8
        };
        self.c.op(o + d);
        self.c.local(w::LOCAL_SET, x);
        // A flag that only the next instruction reads, a select, with nothing written between: computed
        // there (`lazy`), from the value's and the operands' own locals (an unsigned sum reads no second).
        if x == li && la != NONE && (add && !signed || lb != NONE) && self.next_reads_flag(i) {
            self.value_write(i);
            self.lazy = (i, x, xa, xb);
            return true;
        }
        if x == li && li != NONE {
            self.value_write(i);
        }
        self.ovf_flag(add, signed, wide, x, xa, xb);
        self.c.local(w::LOCAL_SET, fl);
        self.value_write(fx);
        if li != NONE && x != li {
            self.c.local(w::LOCAL_GET, x);
            self.c.local(w::LOCAL_SET, li);
            self.value_write(i);
        }
        return true;
    }

    // Push the overflow flag of the 32- or 64-bit (`wide`) sum or difference (`add`), signed or not, whose
    // value is in local `x` and operands in `xa` and `xb` (an unsigned sum reads no `xb`).
    fn ovf_flag(self: &mut Self, add: bool, signed: bool, wide: bool, x: u32, xa: u32, xb: u32) {
        if signed {
            // add: (b < 0) ^ (x < a); sub: (b < 0) ^ (a < x).
            self.c.local(w::LOCAL_GET, xb);
            if wide {
                self.c.i64_const(0);
            } else {
                self.c.i32_const(0);
            }
            self.c.op(ast::pick(wide, w::I64_LT_S, w::I32_LT_S));
            self.c.local(w::LOCAL_GET, ast::pick(add, x, xa));
            self.c.local(w::LOCAL_GET, ast::pick(add, xa, x));
            self.c.op(ast::pick(wide, w::I64_LT_S, w::I32_LT_S));
            self.c.op(w::I32_XOR);
        } else {
            // add: x < a; sub: a < b.
            self.c.local(w::LOCAL_GET, ast::pick(add, x, xa));
            self.c.local(w::LOCAL_GET, ast::pick(add, xa, xb));
            self.c.op(ast::pick(wide, w::I64_LT_U, w::I32_LT_U));
        }
    }

    // Whether instruction `i`'s flag has one reader, the next instruction of its block, a select on it.
    fn next_reads_flag(self: &Self, i: u32) bool {
        let b = self.b();
        let k = self.lv.def_blk[i as usize];
        let bk = b.blocks[k as usize];
        let f = VFLAG | i;
        if i + 1 >= bk.start + bk.len {
            return false;
        }
        let n = b.insts[i as usize + 1];
        if n.op != O_SELECT || n.a != f || n.b == f || n.c == f {
            return false;
        }
        let mut us = Vector::<Value>::new();
        for j in 0..b.insts.len() as u32 {
            if j == i + 1 {
                continue;
            }
            lv::each_use(b, b.insts[j as usize], &mut us);
            for q in 0..us.len() {
                if us[q] == f {
                    return false;
                }
            }
        }
        return true;
    }

    // Inline checked 64-bit product with a fast 32-bit range check (zero calls, zero shadow-stack
    // traffic) and exact trap-free division check on the rare wide path.
    fn mulo64(self: &mut Self, i: u32, t: Inst, signed: bool, fx: u32, fl: u32) bool {
        if fl == NONE {
            if self.local_of[i as usize] != NONE {
                self.get(t.a);
                self.get(t.b);
                self.c.op(w::I64_MUL);
                self.put(i);
            }
            return true;
        }
        let la = self.local_for(t.a, self.plain_local(t.a));
        let lb = self.local_for(t.b, self.plain_local(t.b));
        let dst = self.local_of[i as usize];
        let lp = if dst != NONE && dst != la && dst != lb {
            dst
        } else {
            self.tmp(w::I64)
        };
        self.c.local(w::LOCAL_GET, la);
        self.c.local(w::LOCAL_GET, lb);
        self.c.op(w::I64_MUL);
        self.c.local(w::LOCAL_SET, lp);
        if lp == dst {
            self.value_write(i);
        }
        if signed {
            // If both operands fit in signed i32, |a * b| <= 2^62 < 2^63: overflow is impossible.
            self.c.local(w::LOCAL_GET, la);
            self.c.i64_const(32);
            self.c.op(w::I64_SHL);
            self.c.i64_const(32);
            self.c.op(w::I64_SHR_S);
            self.c.local(w::LOCAL_GET, la);
            self.c.op(w::I64_XOR);
            self.c.local(w::LOCAL_GET, lb);
            self.c.i64_const(32);
            self.c.op(w::I64_SHL);
            self.c.i64_const(32);
            self.c.op(w::I64_SHR_S);
            self.c.local(w::LOCAL_GET, lb);
            self.c.op(w::I64_XOR);
            self.c.op(w::I64_OR);
            self.c.op(w::I64_EQZ);
            self.open_if();
            self.c.op(w::I32);
            self.c.i32_const(0);
            self.c.op(w::ELSE);
            self.c.local(w::LOCAL_GET, la);
            self.c.op(w::I64_EQZ);
            self.open_if();
            self.c.op(w::I32);
            self.c.i32_const(0);
            self.c.op(w::ELSE);
            self.c.local(w::LOCAL_GET, la);
            self.c.i64_const(-1);
            self.c.op(w::I64_EQ);
            self.c.local(w::LOCAL_GET, lb);
            self.c.i64_const(i64::MIN);
            self.c.op(w::I64_EQ);
            self.c.op(w::I32_AND);
            self.open_if();
            self.c.op(w::I32);
            self.c.i32_const(1);
            self.c.op(w::ELSE);
            self.c.local(w::LOCAL_GET, lp);
            self.c.local(w::LOCAL_GET, la);
            self.c.op(w::I64_DIV_S);
            self.c.local(w::LOCAL_GET, lb);
            self.c.op(w::I64_NE);
            self.c.op(w::END);
            self.c.op(w::END);
            self.c.op(w::END);
        } else {
            // If both operands fit in u32, a * b <= (2^32 - 1)^2 < 2^64: overflow is impossible.
            self.c.local(w::LOCAL_GET, la);
            self.c.local(w::LOCAL_GET, lb);
            self.c.op(w::I64_OR);
            self.c.i64_const(32);
            self.c.op(w::I64_SHR_U);
            self.c.op(w::I64_EQZ);
            self.open_if();
            self.c.op(w::I32);
            self.c.i32_const(0);
            self.c.op(w::ELSE);
            self.c.local(w::LOCAL_GET, la);
            self.c.op(w::I64_EQZ);
            self.open_if();
            self.c.op(w::I32);
            self.c.i32_const(0);
            self.c.op(w::ELSE);
            self.c.local(w::LOCAL_GET, lp);
            self.c.local(w::LOCAL_GET, la);
            self.c.op(w::I64_DIV_U);
            self.c.local(w::LOCAL_GET, lb);
            self.c.op(w::I64_NE);
            self.c.op(w::END);
            self.c.op(w::END);
        }
        self.c.local(w::LOCAL_SET, fl);
        self.value_write(fx);
        if dst != NONE && lp != dst {
            self.c.local(w::LOCAL_GET, lp);
            self.c.local(w::LOCAL_SET, dst);
            self.value_write(i);
        }
        return true;
    }

    fn icmp(self: &mut Self, i: u32, t: Inst) bool {
        let ty = self.vt(t.a);
        let c = t.aux;
        if ty == T_I128 {
            let al = self.tmp(w::I64);
            let ah = self.tmp(w::I64);
            let bl = self.tmp(w::I64);
            let bh = self.tmp(w::I64);
            self.mword(t.a, 0);
            self.c.local(w::LOCAL_SET, al);
            self.mword(t.a, 1);
            self.c.local(w::LOCAL_SET, ah);
            self.mword(t.b, 0);
            self.c.local(w::LOCAL_SET, bl);
            self.mword(t.b, 1);
            self.c.local(w::LOCAL_SET, bh);
            if c == C_EQ || c == C_NE {
                self.c.local(w::LOCAL_GET, al);
                self.c.local(w::LOCAL_GET, bl);
                self.c.op(w::I64_XOR);
                self.c.local(w::LOCAL_GET, ah);
                self.c.local(w::LOCAL_GET, bh);
                self.c.op(w::I64_XOR);
                self.c.op(w::I64_OR);
                self.c.op(w::I64_EQZ);
                if c == C_NE {
                    self.c.op(w::I32_EQZ);
                }
            } else {
                // The high words strictly, or equal high words and the low words unsigned.
                let strict: []u8 = [
                    0,
                    0,
                    w::I64_LT_S,
                    w::I64_LT_S,
                    w::I64_GT_S,
                    w::I64_GT_S,
                    w::I64_LT_U,
                    w::I64_LT_U,
                    w::I64_GT_U,
                    w::I64_GT_U,
                ];
                let low: []u8 = [
                    0,
                    0,
                    w::I64_LT_U,
                    w::I64_LE_U,
                    w::I64_GT_U,
                    w::I64_GE_U,
                    w::I64_LT_U,
                    w::I64_LE_U,
                    w::I64_GT_U,
                    w::I64_GE_U,
                ];
                self.c.local(w::LOCAL_GET, ah);
                self.c.local(w::LOCAL_GET, bh);
                self.c.op(strict[c as usize]);
                self.c.local(w::LOCAL_GET, ah);
                self.c.local(w::LOCAL_GET, bh);
                self.c.op(w::I64_EQ);
                self.c.local(w::LOCAL_GET, al);
                self.c.local(w::LOCAL_GET, bl);
                self.c.op(low[c as usize]);
                self.c.op(w::I32_AND);
                self.c.op(w::I32_OR);
            }
            self.put(i);
            return true;
        }
        self.cmp_push(t, c, false);
        self.put(i);
        return true;
    }

    // Push scalar integer comparison `t` under condition `c` (its own or the inverse). With `truth`, for a
    // reader that tests for nonzero only (a select's or a branch's condition), a 32-bit value's
    // inequality with 0 is the value.
    fn cmp_push(self: &mut Self, t: Inst, c: u16, truth: bool) {
        let ty = self.vt(t.a);
        // An equality with 0: `eqz`.
        let mut z: u64 = 1;
        let x = if (c == C_EQ || c == C_NE) && self.const_of(t.b, &mut z) && z == 0 {
            t.a
        } else if (c == C_EQ || c == C_NE) && self.const_of(t.a, &mut z) && z == 0 {
            t.b
        } else {
            VNONE
        };
        if x != VNONE && (c == C_EQ || truth && ty != T_I64) {
            self.get(x);
            if c == C_EQ {
                self.c.op(ast::pick(ty == T_I64, w::I64_EQZ, w::I32_EQZ));
            }
            return;
        }
        let signed = c >= C_SLT && c <= C_SGE;
        self.get_ext(t.a, signed);
        self.get_ext(t.b, signed);
        let o = CMP_OPS[c as usize];
        self.c.op(
            if ty == T_I64 {
                o + (w::I64_EQ - w::I32_EQ)
            } else {
                o
            },
        );
    }

    // Push branch or select condition `v`, negated when `neg`: any nonzero value for true when `truth`
    // (`cmp_push`), else 1.
    fn get_cond(self: &mut Self, v: Value, neg: bool, truth: bool) {
        if (v & (VPARAM | VFLAG)) == 0 && self.lv.pfold[v as usize] && self.b().insts[v as usize].op == O_ICMP {
            let t = self.b().insts[v as usize];
            self.cmp_push(
                t,
                if neg {
                    opposite(t.aux)
                } else {
                    t.aux
                },
                truth,
            );
            return;
        }
        self.get(v);
        if neg {
            self.c.op(w::I32_EQZ);
        }
    }

    fn fcmp(self: &mut Self, i: u32, t: Inst) bool {
        let d = if self.vt(t.a) == T_F64 {
            w::F64_EQ - w::F32_EQ
        } else {
            0u8
        };
        let c = t.aux;
        if c == C_UNO {
            self.get(t.a);
            self.get(t.a);
            self.c.op(w::F32_NE + d);
            self.get(t.b);
            self.get(t.b);
            self.c.op(w::F32_NE + d);
            self.c.op(w::I32_OR);
        } else if c == C_ONE || c == C_UEQ {
            self.get(t.a);
            self.get(t.b);
            self.c.op(w::F32_LT + d);
            self.get(t.a);
            self.get(t.b);
            self.c.op(w::F32_GT + d);
            self.c.op(w::I32_OR);
            if c == C_UEQ {
                self.c.op(w::I32_EQZ);
            }
        } else {
            self.get(t.a);
            self.get(t.b);
            let o = fcmp_op(c);
            self.c.op(o + d);
        }
        self.put(i);
        return true;
    }

    // Conversions O_SEXT .. O_INTTOPTR between scalars, and those of i128.
    fn convert(self: &mut Self, i: u32, t: Inst) bool {
        let op = t.op;
        let from = self.vt(t.a);
        let to = t.ty;
        if op == O_BITCAST {
            return self.bitcast(i, t);
        }
        if from == T_I128 || to == T_I128 {
            return self.convert128(i, t);
        }
        if (op == O_SEXT || op == O_ZEXT) && self.ext_load_push(t) {
            if to != T_I64 {
                self.canon(to);
            }
            self.put(i);
            return true;
        }
        if op == O_SEXT || op == O_ZEXT || op == O_TRUNC || op == O_PTRTOINT || op == O_INTTOPTR {
            self.get(t.a);
            let fw = from == T_I64;
            let tw = to == T_I64;
            if op == O_SEXT && !fw {
                self.sx(from);
            }
            if !fw && tw {
                self.c.op(ast::pick(op == O_SEXT, w::I64_EXTEND_I32_S, w::I64_EXTEND_I32_U));
            } else if fw && !tw {
                self.c.op(w::I32_WRAP_I64);
            }
            if !tw {
                self.canon(to);
            }
            self.put(i);
            return true;
        }
        if op == O_FPEXT || op == O_FPTRUNC {
            self.get(t.a);
            self.c.op(ast::pick(op == O_FPEXT, w::F64_PROMOTE_F32, w::F32_DEMOTE_F64));
            self.put(i);
            return true;
        }
        if op == O_SITOFP || op == O_UITOFP {
            let s = op == O_SITOFP;
            self.get_ext(t.a, s);
            let base = ast::pick(to == T_F32, w::F32_CONVERT_I32_S, w::F64_CONVERT_I32_S);
            // _i32_s, _i32_u, _i64_s, _i64_u in order.
            let k = ast::pick(from == T_I64, 2u8, 0) + ast::pick(s, 0u8, 1);
            self.c.op(base + k);
            self.put(i);
            return true;
        }
        return self.fp_to_int(i, t);
    }

    // A float to an integer: truncated, saturating (NaN is 0) unless unchecked, as the evaluator converts. To
    // 32 or 64 bits that is `trunc_sat` (0xFC 0..7) on the operand as it comes.
    fn fp_to_int(self: &mut Self, i: u32, t: Inst) bool {
        let fd = self.vt(t.a) == T_F64;
        let tb = type_bits(t.ty, 4);
        if t.aux != CV_UNCHECKED && (tb == 32 || tb == 64) {
            self.get(t.a);
            self.c.op(0xFC);
            self.c.uleb(ast::pick(tb == 64, 4u8, 0) + ast::pick(fd, 2u8, 0) + ast::pick(t.op == O_FPTOSI, 0u8, 1));
            self.obj().nontrapping_fptoint = true;
            self.put(i);
            return true;
        }
        let x = self.tmp(ast::pick(fd, w::F64, w::F32));
        self.get(t.a);
        self.c.local(w::LOCAL_SET, x);
        self.trunc_sat(x, fd, t.ty, t.op == O_FPTOSI, t.aux == CV_UNCHECKED);
        self.put(i);
        return true;
    }

    // Push float local `x` (f64 when `fd`) truncated to integer type `to` (signed `signed`): an i64 for
    // i64, else an i32 holding the canonical value. Saturating, NaN to 0, unless `unchecked`.
    fn trunc_sat(self: &mut Self, x: u32, fd: bool, to: u8, signed: bool, unchecked: bool) {
        let tb = type_bits(to, 4);
        let wide = to == T_I64;
        // The truncation: to i32 (signed for a narrow type, which fits either way) or i64.
        let tr = if wide {
            ast::pick(fd, w::I64_TRUNC_F64_S, w::I64_TRUNC_F32_S) + ast::pick(signed, 0u8, 1)
        } else {
            ast::pick(fd, w::I32_TRUNC_F64_S, w::I32_TRUNC_F32_S) + ast::pick(signed || tb < 32, 0u8, 1)
        };
        if unchecked {
            self.c.local(w::LOCAL_GET, x);
            self.c.op(tr);
            if !wide {
                self.canon(to);
            }
            return;
        }
        let rt = ast::pick(wide, w::I64, w::I32);
        let lo: f64 = if signed {
            -fpow2(tb - 1)
        } else {
            0.0
        };
        let hi: f64 = if signed {
            fpow2(tb - 1)
        } else {
            fpow2(tb)
        };
        let mn: u64 = if signed {
            (1u64 << (tb - 1) as u64).wrapping_neg()
        } else {
            0
        };
        let mx: u64 = if signed {
            (1u64 << (tb - 1) as u64) - 1
        } else {
            trunc_to(~0u64, tb)
        };
        // NaN: 0.
        self.c.local(w::LOCAL_GET, x);
        self.c.local(w::LOCAL_GET, x);
        self.c.op(ast::pick(fd, w::F64_NE, w::F32_NE));
        self.open_if();
        self.c.op(rt);
        self.int_const(wide, 0);
        self.c.op(w::ELSE);
        // At or below lo - 1: the minimum. The bounds compare in f64, where they are exact.
        self.c.local(w::LOCAL_GET, x);
        if !fd {
            self.c.op(w::F64_PROMOTE_F32);
        }
        self.c.f64_const(fl::f64_bits(lo - 1.0));
        self.c.op(w::F64_LE);
        self.open_if();
        self.c.op(rt);
        self.int_const(wide, trunc_to(mn, tb));
        self.c.op(w::ELSE);
        self.c.local(w::LOCAL_GET, x);
        if !fd {
            self.c.op(w::F64_PROMOTE_F32);
        }
        self.c.f64_const(fl::f64_bits(hi));
        self.c.op(w::F64_GE);
        self.open_if();
        self.c.op(rt);
        self.int_const(wide, trunc_to(mx, tb));
        self.c.op(w::ELSE);
        self.c.local(w::LOCAL_GET, x);
        self.c.op(tr);
        if !wide {
            self.canon(to);
        }
        self.c.op(w::END);
        self.c.op(w::END);
        self.c.op(w::END);
    }

    // An i32 (or i64 when `wide`) constant of bits `v`.
    fn int_const(self: &mut Self, wide: bool, v: u64) {
        if wide {
            self.c.i64_const(v as i64);
        } else {
            self.c.i32_const((v as u32) as i32);
        }
    }

    fn bitcast(self: &mut Self, i: u32, t: Inst) bool {
        let from = self.vt(t.a);
        let to = t.ty;
        if self.simd && self.cast_fits(t) {
            // A scalar is lane 0 of the vector; an i128 is in memory.
            let vin = is_vec(from) || from == T_I128;
            let sc = ast::pick(vin, to, from);
            let lt = ast::pick(is_float(sc), sc, ast::pick(type_bytes(sc, 4) == 8, T_I64, T_I32));
            self.vpre(i);
            if vin {
                self.vget(t.a);
            } else {
                self.get(t.a);
                self.lane_op(VL_SPLAT, lt);
            }
            if is_vec(to) || to == T_I128 {
                self.vpost(i);
            } else {
                self.lane_op(VL_EXTRACT, lt);
                self.c.byte(0);
                self.put(i);
            }
            return true;
        }
        let mf = pl::in_mem(from);
        let mt = pl::in_mem(to);
        if mf && mt {
            if self.home[i as usize] != NONE {
                let n = type_bytes(to, 4);
                let d = self.home[i as usize];
                let s = self.mhome(t.a);
                if d != s {
                    self.copy_mem(self.fp, d, self.fp, s, n);
                }
            }
            return true;
        }
        if mf {
            let s = self.mhome(t.a);
            self.c.local(w::LOCAL_GET, self.fp);
            self.load_op(to, s);
            self.put(i);
            return true;
        }
        if mt {
            if self.home[i as usize] != NONE {
                self.c.local(w::LOCAL_GET, self.fp);
                self.get(t.a);
                self.store_op(from, self.home[i as usize]);
            }
            return true;
        }
        self.get(t.a);
        if from == T_F32 && to != T_F32 {
            self.c.op(w::I32_REINTERPRET_F32);
        } else if from == T_F64 && to != T_F64 {
            self.c.op(w::I64_REINTERPRET_F64);
        } else if to == T_F32 && from != T_F32 {
            self.c.op(w::F32_REINTERPRET_I32);
        } else if to == T_F64 && from != T_F64 {
            self.c.op(w::F64_REINTERPRET_I64);
        }
        self.put(i);
        return true;
    }

    fn convert128(self: &mut Self, i: u32, t: Inst) bool {
        let op = t.op;
        let from = self.vt(t.a);
        let to = t.ty;
        if op == O_SEXT || op == O_ZEXT {
            if self.home[i as usize] == NONE {
                return true;
            }
            let h = self.home[i as usize];
            let lo = self.tmp(w::I64);
            self.get(t.a);
            if from != T_I64 {
                if op == O_SEXT {
                    self.sx(from);
                }
                self.c.op(ast::pick(op == O_SEXT, w::I64_EXTEND_I32_S, w::I64_EXTEND_I32_U));
            }
            self.c.local(w::LOCAL_SET, lo);
            self.c.local(w::LOCAL_GET, self.fp);
            self.c.local(w::LOCAL_GET, lo);
            self.store_op(T_I64, h);
            self.c.local(w::LOCAL_GET, self.fp);
            if op == O_SEXT {
                self.c.local(w::LOCAL_GET, lo);
                self.c.i64_const(63);
                self.c.op(w::I64_SHR_S);
            } else {
                self.c.i64_const(0);
            }
            self.store_op(T_I64, h + 8);
            return true;
        }
        if op == O_TRUNC {
            self.mword(t.a, 0);
            if to != T_I64 {
                self.c.op(w::I32_WRAP_I64);
                self.canon(to);
            }
            self.put(i);
            return true;
        }
        let name = pl::rt128_conv(op, from, to);
        if op == O_SITOFP || op == O_UITOFP {
            self.mword(t.a, 0);
            self.mword(t.a, 1);
            let rt = ast::pick(to == T_F64, w::F64, w::F32);
            self.call_rt(name, [w::I64, w::I64], [rt]);
            self.put(i);
            return true;
        }
        let h = self.home[i as usize];
        self.c.local(w::LOCAL_GET, self.fp);
        if h != NONE && h != 0 {
            self.c.i32_const(h as i32);
            self.c.op(w::I32_ADD);
        }
        self.get(t.a);
        let ft = ast::pick(from == T_F64, w::F64, w::F32);
        self.call_rt(name, [w::I32, ft], []);
        return true;
    }

    // An i128 operation on the halves, or through compiler-rt.
    fn int128(self: &mut Self, i: u32, t: Inst) bool {
        let op = t.op;
        let h = self.home[i as usize];
        if h == NONE {
            return true;
        }
        if op == O_MUL || op >= O_SDIV && op <= O_UREM {
            let name = pl::rt128_arith(op);
            self.c.local(w::LOCAL_GET, self.fp);
            self.c.i32_const(h as i32);
            self.c.op(w::I32_ADD);
            self.mword(t.a, 0);
            self.mword(t.a, 1);
            self.mword(t.b, 0);
            self.mword(t.b, 1);
            self.call_rt(name, [w::I32, w::I64, w::I64, w::I64, w::I64], []);
            return true;
        }
        let al = self.tmp(w::I64);
        let ah = self.tmp(w::I64);
        let bl = self.tmp(w::I64);
        let bh = self.tmp(w::I64);
        let rl = self.tmp(w::I64);
        let rh = self.tmp(w::I64);
        self.mword(t.a, 0);
        self.c.local(w::LOCAL_SET, al);
        self.mword(t.a, 1);
        self.c.local(w::LOCAL_SET, ah);
        if op != O_NEG && op != O_NOT {
            self.mword(t.b, 0);
            self.c.local(w::LOCAL_SET, bl);
            if op < O_SHL || op > O_ASHR {
                self.mword(t.b, 1);
                self.c.local(w::LOCAL_SET, bh);
            }
        }
        if op == O_ADD || op == O_SUB {
            let add = op == O_ADD;
            self.c.local(w::LOCAL_GET, al);
            self.c.local(w::LOCAL_GET, bl);
            self.c.op(ast::pick(add, w::I64_ADD, w::I64_SUB));
            self.c.local(w::LOCAL_SET, rl);
            self.c.local(w::LOCAL_GET, ah);
            self.c.local(w::LOCAL_GET, bh);
            self.c.op(ast::pick(add, w::I64_ADD, w::I64_SUB));
            // The carry (rl < al) or the borrow (al < bl).
            if add {
                self.c.local(w::LOCAL_GET, rl);
                self.c.local(w::LOCAL_GET, al);
            } else {
                self.c.local(w::LOCAL_GET, al);
                self.c.local(w::LOCAL_GET, bl);
            }
            self.c.op(w::I64_LT_U);
            self.c.op(w::I64_EXTEND_I32_U);
            self.c.op(ast::pick(add, w::I64_ADD, w::I64_SUB));
            self.c.local(w::LOCAL_SET, rh);
        } else if op == O_AND || op == O_OR || op == O_XOR {
            let o = if op == O_AND {
                w::I64_AND
            } else if op == O_OR {
                w::I64_OR
            } else {
                w::I64_XOR
            };
            self.c.local(w::LOCAL_GET, al);
            self.c.local(w::LOCAL_GET, bl);
            self.c.op(o);
            self.c.local(w::LOCAL_SET, rl);
            self.c.local(w::LOCAL_GET, ah);
            self.c.local(w::LOCAL_GET, bh);
            self.c.op(o);
            self.c.local(w::LOCAL_SET, rh);
        } else if op == O_NOT {
            self.c.local(w::LOCAL_GET, al);
            self.c.i64_const(-1);
            self.c.op(w::I64_XOR);
            self.c.local(w::LOCAL_SET, rl);
            self.c.local(w::LOCAL_GET, ah);
            self.c.i64_const(-1);
            self.c.op(w::I64_XOR);
            self.c.local(w::LOCAL_SET, rh);
        } else if op == O_NEG {
            self.c.i64_const(0);
            self.c.local(w::LOCAL_GET, al);
            self.c.op(w::I64_SUB);
            self.c.local(w::LOCAL_SET, rl);
            self.c.i64_const(0);
            self.c.local(w::LOCAL_GET, ah);
            self.c.op(w::I64_SUB);
            self.c.local(w::LOCAL_GET, al);
            self.c.i64_const(0);
            self.c.op(w::I64_NE);
            self.c.op(w::I64_EXTEND_I32_U);
            self.c.op(w::I64_SUB);
            self.c.local(w::LOCAL_SET, rh);
        } else {
            self.shift128(op, al, ah, bl, rl, rh);
        }
        self.c.local(w::LOCAL_GET, self.fp);
        self.c.local(w::LOCAL_GET, rl);
        self.store_op(T_I64, h);
        self.c.local(w::LOCAL_GET, self.fp);
        self.c.local(w::LOCAL_GET, rh);
        self.store_op(T_I64, h + 8);
        return true;
    }

    // `rl`, `rh` = (`al`, `ah`) shifted by `n` (below 128): the form below 64 bits, replaced at 64 and above.
    // `(x >> 1) >> (63 - n)` is `x >> (64 - n)` that stays 0 at n = 0.
    fn shift128(self: &mut Self, op: u8, al: u32, ah: u32, n: u32, rl: u32, rh: u32) {
        let left = op == O_SHL;
        let sh_hi = ast::pick(op == O_ASHR, w::I64_SHR_S, w::I64_SHR_U);
        if left {
            self.c.local(w::LOCAL_GET, al);
            self.c.local(w::LOCAL_GET, n);
            self.c.op(w::I64_SHL);
            self.c.local(w::LOCAL_SET, rl);
            self.c.local(w::LOCAL_GET, ah);
            self.c.local(w::LOCAL_GET, n);
            self.c.op(w::I64_SHL);
            self.c.local(w::LOCAL_GET, al);
            self.c.i64_const(1);
            self.c.op(w::I64_SHR_U);
            self.c.i64_const(63);
            self.c.local(w::LOCAL_GET, n);
            self.c.op(w::I64_SUB);
            self.c.op(w::I64_SHR_U);
            self.c.op(w::I64_OR);
            self.c.local(w::LOCAL_SET, rh);
        } else {
            self.c.local(w::LOCAL_GET, al);
            self.c.local(w::LOCAL_GET, n);
            self.c.op(w::I64_SHR_U);
            self.c.local(w::LOCAL_GET, ah);
            self.c.i64_const(1);
            self.c.op(w::I64_SHL);
            self.c.i64_const(63);
            self.c.local(w::LOCAL_GET, n);
            self.c.op(w::I64_SUB);
            self.c.op(w::I64_SHL);
            self.c.op(w::I64_OR);
            self.c.local(w::LOCAL_SET, rl);
            self.c.local(w::LOCAL_GET, ah);
            self.c.local(w::LOCAL_GET, n);
            self.c.op(sh_hi);
            self.c.local(w::LOCAL_SET, rh);
        }
        // 64 and above: one word moves, shifted by n - 64 (the count wasm takes modulo 64).
        self.c.local(w::LOCAL_GET, n);
        self.c.i64_const(64);
        self.c.op(w::I64_GE_U);
        self.open_if();
        self.c.op(w::BLOCK_EMPTY);
        if left {
            self.c.local(w::LOCAL_GET, al);
            self.c.local(w::LOCAL_GET, n);
            self.c.op(w::I64_SHL);
            self.c.local(w::LOCAL_SET, rh);
            self.c.i64_const(0);
            self.c.local(w::LOCAL_SET, rl);
        } else {
            self.c.local(w::LOCAL_GET, ah);
            self.c.local(w::LOCAL_GET, n);
            self.c.op(sh_hi);
            self.c.local(w::LOCAL_SET, rl);
            if op == O_ASHR {
                self.c.local(w::LOCAL_GET, ah);
                self.c.i64_const(63);
                self.c.op(w::I64_SHR_S);
            } else {
                self.c.i64_const(0);
            }
            self.c.local(w::LOCAL_SET, rh);
        }
        self.c.op(w::END);
    }

    // Whether address `v` is a stack slot (`O_SLOTADDR`) whose offset plus `off` fits an unsigned 32-bit
    // memarg offset (`wasm::memarg_slot_fold_holds`).
    const fn slot_addr_of(self: &Self, v: Value, off: i32, out_off: &mut u32) bool {
        if (v & (VPARAM | VFLAG)) != 0 || !self.remat[v as usize] {
            return false;
        }
        let at = self.b().insts[v as usize];
        if at.op != O_SLOTADDR {
            return false;
        }
        let sum = self.slot_off[at.a as usize] as i64 + off as i64;
        if sum < 0 || sum > 0xFFFFFFFF {
            return false;
        }
        *out_off = sum as u32;
        return true;
    }

    // Push the base address for a memory access at `v + off` and return its non-negative memarg offset.
    fn addr_push(self: &mut Self, v: Value, off: i32) u32 {
        let mut so: u32 = 0;
        if self.slot_addr_of(v, off, &mut so) {
            self.c.local(w::LOCAL_GET, self.fp);
            return so;
        }
        self.get(v);
        if off >= 0 {
            return off as u32;
        }
        self.c.i32_const(off);
        self.c.op(w::I32_ADD);
        return 0;
    }

    // Vector load `t` onto the stack: `v128.load`, `v128.load64_zero` or `v128.load32_zero`.
    fn vload_push(self: &mut Self, t: Inst) {
        let off = t.c as i32;
        let al = if t.op == O_LOAD {
            (t.aux & 15) as u32
        } else {
            15u32
        };
        let n = type_bytes(t.ty, 4);
        let mo = self.addr_push(t.a, off);
        self.sop(ast::pick(n == 16, w::V128_LOAD, ast::pick(n == 8, 0x5Du32, 0x5C)));
        self.c.memarg(ast::pick(al < log2u(n), al, log2u(n)), mo);
    }

    fn load(self: &mut Self, i: u32, t: Inst) bool {
        let off = t.c as i32;
        if self.vreg[i as usize] {
            self.vload_push(t);
            self.put(i);
            return true;
        }
        if pl::in_mem(t.ty) {
            if self.home[i as usize] == NONE {
                return true;
            }
            let nb = type_bytes(t.ty, 4);
            let mut so: u32 = 0;
            if self.slot_addr_of(t.a, off, &mut so) && so as u64 + nb as u64 <= 0xFFFFFFFF {
                self.copy_mem(self.fp, self.home[i as usize], self.fp, so, nb);
                return true;
            }
            let a = self.tmp(w::I32);
            self.addr_into(t.a, off, a);
            self.copy_mem(self.fp, self.home[i as usize], a, 0, nb);
            return true;
        }
        self.load_push(t);
        self.put(i);
        return true;
    }

    // Push the value of scalar load `t`.
    fn load_push(self: &mut Self, t: Inst) {
        let off = t.c as i32;
        let al = if t.op == O_LOAD {
            (t.aux & 15) as u32
        } else {
            15u32
        };
        let mo = self.addr_push(t.a, off);
        self.load_al(t.ty, mo, al);
    }

    // Extension `t` (`sext` or `zext`) of a narrow integer load its reader computes in place
    // (`lv::FOLD_SINK`) as one extending load: `i32.load8_s` and `i32.load16_s` for a signed extension to
    // 32 bits or fewer (a zero one is the load as it is), `i64.load8_s` to `i64.load32_u` to 64 bits. Whether
    // it pushed the value; a narrower result than 32 bits is the caller's to canonicalize.
    fn ext_load_push(self: &mut Self, t: Inst) bool {
        let v = t.a;
        if (v & (VPARAM | VFLAG)) != 0 || !self.lv.pfold[v as usize] || !self.lv.sunk[v as usize] {
            return false;
        }
        let x = self.b().insts[v as usize];
        if x.op != O_LOAD || x.ty != T_I8 && x.ty != T_I16 && x.ty != T_I32 {
            return false;
        }
        let sg = t.op == O_SEXT;
        let op = if t.ty == T_I64 {
            if x.ty == T_I8 {
                ast::pick(sg, w::I64_LOAD8_S, w::I64_LOAD8_U)
            } else if x.ty == T_I16 {
                ast::pick(sg, w::I64_LOAD16_S, w::I64_LOAD16_U)
            } else {
                ast::pick(sg, w::I64_LOAD32_S, w::I64_LOAD32_U)
            }
        } else if sg && x.ty == T_I8 {
            w::I32_LOAD8_S
        } else if sg && x.ty == T_I16 {
            w::I32_LOAD16_S
        } else {
            return false;
        };
        let off = x.c as i32;
        let al = (x.aux & 15) as u32;
        let mo = self.addr_push(x.a, off);
        let nat = log2u(type_bytes(x.ty, 4));
        self.c.op(op);
        self.c.memarg(ast::pick(al < nat, al, nat), mo);
        return true;
    }

    // Local `a` = the address in `v` plus `off`.
    fn addr_into(self: &mut Self, v: Value, off: i32, a: u32) {
        let mut so: u32 = 0;
        if self.slot_addr_of(v, off, &mut so) {
            self.c.local(w::LOCAL_GET, self.fp);
            if so != 0 {
                self.c.i32_const(so as i32);
                self.c.op(w::I32_ADD);
            }
            self.c.local(w::LOCAL_SET, a);
            return;
        }
        self.get(v);
        if off != 0 {
            self.c.i32_const(off);
            self.c.op(w::I32_ADD);
        }
        self.c.local(w::LOCAL_SET, a);
    }

    fn store(self: &mut Self, t: Inst) bool {
        let off = t.c as i32;
        let vt = self.vt(t.b);
        if self.res_local_n != 0 && t.op == O_STORE {
            let b = self.b();
            let rval = VPARAM | b.blocks[0].param_start + b.pool[b.sig as usize];
            if t.a == rval && off >= 0 {
                let uoff = off as u32;
                if self.me.ret.kind == wa::P_DIRECT {
                    if uoff == 0 {
                        self.get(t.b);
                        if vt == T_I8 || vt == T_I16 {
                            self.canon(vt);
                        }
                        self.c.local(w::LOCAL_SET, self.res_local[0]);
                        return true;
                    }
                } else {
                    let vsz = type_bytes(vt, 4);
                    for q in 0..self.res_local_n as usize {
                        let mty = self.me.mret_ty[q];
                        let moff = self.me.mret_off[q];
                        let msz = type_bytes(mty, 4);
                        if uoff == moff && vsz == msz && wa::wtype(vt) == wa::wtype(mty) {
                            self.get(t.b);
                            if vt == T_I8 || vt == T_I16 {
                                self.canon(vt);
                            }
                            self.c.local(w::LOCAL_SET, self.res_local[q]);
                            self.res_local_dirty[q] = ((1u32 << msz) - 1) as u8;
                            return true;
                        }
                        if !is_float(vt) && !pl::in_mem(vt) && !is_float(mty) && uoff >= moff && uoff + vsz <= moff + msz && vsz < msz && (mty == T_I64 || mty == T_I32) {
                            let sh = (uoff - moff) * 8;
                            let rl = self.res_local[q];
                            let single_blk = b.blocks.len() == 1;
                            let bbits = ((1u32 << vsz) - 1 << uoff - moff) as u8;
                            let first_w = single_blk && self.res_local_dirty[q] == 0;
                            let disj_w = single_blk && (self.res_local_dirty[q] & bbits) == 0;
                            if single_blk {
                                self.res_local_dirty[q] |= bbits;
                            }
                            if mty == T_I64 {
                                if !first_w {
                                    self.c.local(w::LOCAL_GET, rl);
                                    if !disj_w {
                                        let mask = (~((1u64 << (vsz * 8) as u64) - 1 << sh as u64)) as i64;
                                        self.c.i64_const(mask);
                                        self.c.op(w::I64_AND);
                                    }
                                }
                                self.get(t.b);
                                if vt == T_I8 || vt == T_I16 {
                                    self.canon(vt);
                                }
                                self.c.op(w::I64_EXTEND_I32_U);
                                if sh != 0 {
                                    self.c.i64_const(sh);
                                    self.c.op(w::I64_SHL);
                                }
                                if !first_w {
                                    self.c.op(w::I64_OR);
                                }
                                self.c.local(w::LOCAL_SET, rl);
                                return true;
                            }
                            if !first_w {
                                self.c.local(w::LOCAL_GET, rl);
                                if !disj_w {
                                    let mask = (~((1u32 << vsz * 8) - 1 << sh)) as i32;
                                    self.c.i32_const(mask);
                                    self.c.op(w::I32_AND);
                                }
                            }
                            self.get(t.b);
                            if vt == T_I8 || vt == T_I16 {
                                self.canon(vt);
                            }
                            if sh != 0 {
                                self.c.i32_const(sh as i32);
                                self.c.op(w::I32_SHL);
                            }
                            if !first_w {
                                self.c.op(w::I32_OR);
                            }
                            self.c.local(w::LOCAL_SET, rl);
                            return true;
                        }
                    }
                }
            }
        }
        let al = if t.op == O_STORE {
            (t.aux & 15) as u32
        } else {
            15u32
        };
        if self.mem_v(t.b) {
            let nb = type_bytes(vt, 4);
            let h = self.mhome(t.b);
            let mut so: u32 = 0;
            if self.slot_addr_of(t.a, off, &mut so) && so as u64 + nb as u64 <= 0xFFFFFFFF {
                self.copy_mem(self.fp, so, self.fp, h, nb);
                return true;
            }
            let a = self.tmp(w::I32);
            self.addr_into(t.a, off, a);
            self.copy_mem(a, 0, self.fp, h, nb);
            return true;
        }
        let o = self.addr_push(t.a, off);
        if is_vec(vt) {
            // `v128.store`, or `v128.store64_lane` or `v128.store32_lane` of lane 0.
            let n = type_bytes(vt, 4);
            self.get(t.b);
            self.sop(ast::pick(n == 16, w::V128_STORE, ast::pick(n == 8, 0x5Bu32, 0x5A)));
            self.c.memarg(ast::pick(al < log2u(n), al, log2u(n)), o);
            if n != 16 {
                self.c.byte(0);
            }
            return true;
        }
        self.get(t.b);
        self.store_al(vt, o, al);
        return true;
    }

    // O_ARMW and O_ACAS: plain memory operations (no threads).
    fn atomic(self: &mut Self, i: u32, t: Inst) bool {
        let ty = if t.op == O_ACAS {
            self.vt(t.b)
        } else {
            t.ty
        };
        let wide = ty == T_I64;
        let wt = ast::pick(wide, w::I64, w::I32);
        let off = if t.op == O_ARMW {
            t.c as i32
        } else {
            0
        };
        let used = self.lv.uses[i as usize] != 0;
        let a = self.tmp(w::I32);
        self.addr_into(t.a, off, a);
        if t.op == O_ACAS {
            self.c.local(w::LOCAL_GET, a);
            self.load_op(ty, 0);
            self.get(t.b);
            self.c.op(ast::pick(wide, w::I64_EQ, w::I32_EQ));
            let hit = if used {
                let h = self.tmp(w::I32);
                self.c.local(w::LOCAL_TEE, h);
                h
            } else {
                NONE
            };
            self.open_if();
            self.c.op(w::BLOCK_EMPTY);
            self.c.local(w::LOCAL_GET, a);
            self.get(t.c);
            self.store_op(ty, 0);
            self.c.op(w::END);
            if used {
                self.c.local(w::LOCAL_GET, hit);
                self.put(i);
            }
            return true;
        }
        let r = t.aux >> 4;
        if r == RMW_XCHG && !used {
            self.c.local(w::LOCAL_GET, a);
            self.get(t.b);
            self.store_op(ty, 0);
            return true;
        }
        let old = self.tmp(wt);
        self.c.local(w::LOCAL_GET, a);
        self.load_op(ty, 0);
        self.c.local(w::LOCAL_SET, old);
        self.c.local(w::LOCAL_GET, a);
        if r == RMW_XCHG {
            self.get(t.b);
        } else {
            self.c.local(w::LOCAL_GET, old);
            self.get(t.b);
            let o = if r == RMW_ADD {
                w::I32_ADD
            } else if r == RMW_SUB {
                w::I32_SUB
            } else if r == RMW_AND {
                w::I32_AND
            } else if r == RMW_OR {
                w::I32_OR
            } else {
                w::I32_XOR
            };
            self.c.op(
                if wide {
                    o + (w::I64_ADD - w::I32_ADD)
                } else {
                    o
                },
            );
        }
        self.store_op(ty, 0);
        if used {
            self.c.local(w::LOCAL_GET, old);
            self.put(i);
        }
        return true;
    }

    fn select_op(self: &mut Self, i: u32, t: Inst) bool {
        if self.simd && vfit(t.ty) {
            self.vpre(i);
            self.vget(t.b);
            self.vget(t.c);
            self.get_cond(t.a, false, true);
            self.c.op(w::SELECT);
            self.vpost(i);
            return true;
        }
        if pl::in_mem(t.ty) {
            let d = self.home[i as usize];
            if d == NONE {
                return true;
            }
            let n = type_bytes(t.ty, 4);
            let hb = self.mhome(t.b);
            let hc = self.mhome(t.c);
            self.get(t.a);
            self.open_if();
            self.c.op(w::BLOCK_EMPTY);
            if d != hb {
                self.copy_mem(self.fp, d, self.fp, hb, n);
            }
            self.c.op(w::ELSE);
            if d != hc {
                self.copy_mem(self.fp, d, self.fp, hc, n);
            }
            self.c.op(w::END);
            return true;
        }
        self.select_push(t);
        self.put(i);
        return true;
    }

    // Whether 32-bit select `t` is `c ? -1 : x` for strict comparisons `c` and `x` (`x` zero-extended or
    // not) of the same two values that never both hold: `a < b` and `a > b` (or `b < a`), signed or unsigned.
    const fn minus_or_bit(self: &Self, t: Inst) bool {
        let b = self.b();
        let mut z: u64 = 0;
        if t.ty != T_I32 || !self.const_of(t.b, &mut z) || z as u32 != 0xFFFFFFFF || (t.a & (VPARAM | VFLAG)) != 0 || (t.c & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let mut x = b.insts[t.c as usize];
        if x.op == O_ZEXT && (x.a & (VPARAM | VFLAG)) == 0 {
            x = b.insts[x.a as usize];
        }
        let c = b.insts[t.a as usize];
        if c.op != O_ICMP || x.op != O_ICMP {
            return false;
        }
        let other = if c.aux == C_SLT {
            C_SGT
        } else if c.aux == C_SGT {
            C_SLT
        } else if c.aux == C_ULT {
            C_UGT
        } else if c.aux == C_UGT {
            C_ULT
        } else {
            return false;
        };
        return x.a == c.a && x.b == c.b && x.aux == other || x.a == c.b && x.b == c.a && x.aux == c.aux;
    }

    // Push the value of scalar select `t`.
    fn select_push(self: &mut Self, t: Inst) {
        // A value or it plus 1 (`lv::FOLD_SINC`): the value plus the condition as 0 or 1 (inverted for the
        // false side).
        let s = self.inc_fold(t);
        if s != 0 {
            self.get(ast::pick(s == 1, t.c, t.b));
            self.get_cond(t.a, s == 2, false);
            if t.ty == T_I64 {
                self.c.op(w::I64_EXTEND_I32_U);
                self.c.op(w::I64_ADD);
            } else {
                self.c.op(w::I32_ADD);
            }
            return;
        }
        // -1 or a 0 or 1 that holds only when the condition does not (a three-way comparison): that bit less
        // the condition's.
        if self.minus_or_bit(t) {
            self.get(t.c);
            self.get_cond(t.a, false, false);
            self.c.op(w::I32_SUB);
            return;
        }
        // A constant true side under a comparison that folds in goes second, the comparison inverted: the
        // false side, computed last, may stay on the stack.
        let a = t.a;
        let swap = (a & (VPARAM | VFLAG)) == 0 && self.lv.pfold[a as usize] && self.b().insts[a as usize].op == O_ICMP && self.is_remat(
            t.b,
        ) && !self.is_remat(t.c);
        self.get(ast::pick(swap, t.c, t.b));
        self.get(ast::pick(swap, t.b, t.c));
        self.get_cond(a, swap, true);
        self.c.op(w::SELECT);
    }

    // The side (1 or 2) of select `t` that is the other side plus 1, that sum folded into it (`lv::FOLD_SINC`);
    // else 0.
    const fn inc_fold(self: &Self, t: Inst) u8 {
        let s = lv::inc_side(self.b(), t);
        return ast::pick(s != 0 && self.lv.pfold[ast::pick(s == 1, t.b, t.c) as usize], s, 0);
    }

    // Whether `v` rematerializes at each use.
    const fn is_remat(self: &Self, v: Value) bool {
        return (v & (VPARAM | VFLAG)) == 0 && self.remat[v as usize];
    }

    fn va_arg(self: &mut Self, i: u32, t: Inst) bool {
        let ty = t.ty;
        let (sz, al) = if ty == T_I128 {
            (16u32, 16u32)
        } else {
            (type_bytes(ty, 4).max(4), type_align(ty, 4).max(4))
        };
        let la = self.tmp(w::I32);
        let pa = self.tmp(w::I32);
        self.get(t.a);
        self.c.local(w::LOCAL_TEE, la);
        self.load_op(T_PTR, 0);
        if al > 4 {
            self.c.i32_const((al - 1) as i32);
            self.c.op(w::I32_ADD);
            self.c.i32_const(-(al as i32));
            self.c.op(w::I32_AND);
        }
        self.c.local(w::LOCAL_SET, pa);
        if pl::in_mem(ty) {
            if self.home[i as usize] != NONE {
                self.copy_mem(self.fp, self.home[i as usize], pa, 0, sz);
            }
        } else {
            self.c.local(w::LOCAL_GET, pa);
            self.load_op(ty, 0);
            self.put(i);
        }
        self.c.local(w::LOCAL_GET, la);
        self.c.local(w::LOCAL_GET, pa);
        self.c.i32_const(sz as i32);
        self.c.op(w::I32_ADD);
        self.store_op(T_PTR, 0);
        return true;
    }
}

// 2^k as an f64 (k at most 64).
const fn fpow2(k: u32) f64 {
    let mut x: f64 = 1.0;
    for _ in 0..k {
        x = x * 2.0;
    }
    return x;
}

// `v` truncated to `bits` bits.
const fn trunc_to(v: u64, bits: u32) u64 {
    if bits >= 64 {
        return v;
    }
    return v & (1u64 << bits as u64) - 1;
}

// ---- Control flow ----

extend Gen {
    // Whether a branch from block `s` to block `t` is a `br`: a back edge, or to a merge node.
    const fn brable(self: &Self, s: u32, t: u32) bool {
        return self.sh.back(s, t) || self.sh.merge(t);
    }

    // The `br` depth of the label a branch to block `t` takes (`back`: the loop it heads).
    fn depth(self: &mut Self, t: u32, back: bool) u32 {
        let kind = ast::pick(back, LB_LOOP, LB_BLOCK);
        let n = self.labels.len();
        for q in 0..n {
            let l = self.labels[n - 1 - q];
            if l.kind == kind && l.blk == t {
                return q as u32;
            }
        }
        let _ = self.refuse("internal: a branch to a block no label encloses");
        return 0;
    }

    fn open_if(self: &mut Self) {
        self.c.op(w::IF);
    }

    fn open(self: &mut Self, op: u8, kind: u8, blk: u32) {
        self.c.op(op);
        self.c.op(w::BLOCK_EMPTY);
        self.labels.push(Label { kind: kind, blk: blk, at: self.c.len() - 1 });
    }

    fn task(self: &mut Self, tk: Task) bool {
        if tk.kind == TK_TREE {
            let x = tk.a;
            let n = self.mk_at[x as usize + 1] - self.mk_at[x as usize];
            if self.sh.header[x as usize] {
                self.open(w::LOOP, LB_LOOP, x);
                self.tasks.push(Task { kind: TK_END, a: 0, b: 0, x: 0 });
            }
            self.tasks.push(Task { kind: TK_WITHIN, a: x, b: n, x: 0 });
            return true;
        }
        if tk.kind == TK_WITHIN {
            let x = tk.a;
            if tk.b != 0 {
                // The highest-numbered remaining merge child follows a block around the rest.
                let y = self.mk[(self.mk_at[x as usize] + tk.b - 1) as usize];
                self.open(w::BLOCK, LB_BLOCK, y);
                self.tasks.push(Task { kind: TK_TREE, a: y, b: 0, x: 0 });
                self.tasks.push(Task { kind: TK_END, a: 0, b: 0, x: 0 });
                self.tasks.push(Task { kind: TK_WITHIN, a: x, b: tk.b - 1, x: 0 });
                return true;
            }
            return self.block_code(x);
        }
        if tk.kind == TK_END {
            self.end_at.push(self.c.len());
            self.c.op(w::END);
            let l = self.labels.pop().unwrap();
            self.end_lb.push(l);
            if l.kind == LB_LOOP {
                self.loop_end = self.c.len();
                self.loop_at = l.at;
            }
            return true;
        }
        if tk.kind == TK_EDGE {
            return self.edge(tk.a, tk.b);
        }
        return self.switch_case(tk.x, tk.a, tk.b);
    }

    // The instructions of block `x`, then its terminator.
    fn block_code(self: &mut Self, x: u32) bool {
        let blk = self.b().blocks[x as usize];
        let dbg = self.p().debug;
        if self.cold_entry.len() != 0 && self.cold_entry[x as usize] {
            self.open_frame();
        }
        self.pend.truncate(0);
        // The previous instruction's code without control instructions, for `pre_push` (NONE: none).
        let mut pa0 = NONE;
        let mut ps0 = NONE;
        let ti = blk.start + blk.len - 1;
        for i in blk.start..ti {
            if dbg {
                self.row(self.b().locs[i as usize]);
            }
            let (a00, s00, o0) = (self.c.acc.len() as u32, self.c.len(), self.c.ctl.len());
            if !self.inst(i) {
                return false;
            }
            assert(self.lazy.0 == NONE || self.lazy.0 == i, "wasmgen: a sum's flag its reader did not read");
            self.end_inst();
            let ctl = self.c.ctl.len() != o0 || self.tail_ret == ti;
            let (a0, s0) = if !ctl && ps0 != NONE && ps0 < s00 {
                self.pre_push(pa0, ps0, a00, s00)
            } else {
                (a00, s00)
            };
            self.stack_order(a0, s0, ctl);
            if self.tail_ret == ti {
                break;
            }
            // When `pre_push` moved an operand before the previous instruction (`s0 != s00`), the operand
            // stack is non-empty at `s0`, so the next instruction must not pre-push at `s0` above it.
            if ctl || s0 != s00 {
                pa0 = NONE;
                ps0 = NONE;
            } else if s0 < self.c.len() {
                pa0 = a0;
                ps0 = s0;
            }
        }
        if self.tail_ret == ti {
            self.tail_ret = NONE;
            return true;
        }
        if dbg {
            self.row(self.b().locs[ti as usize]);
        }
        let (a0, s0) = (self.c.acc.len() as u32, self.c.len());
        let ok = self.terminator(x, ti);
        self.end_inst();
        self.stack_order(a0, s0, true);
        return ok;
    }

    // Whether commutative operands `a` and `b` read in the other order take more waiting writes off the
    // stack (`stack_order`: reads at the code's start take writes in the order they wait).
    fn swap_reads(self: &Self, a: Value, b: Value) bool {
        let pa = self.wait_pos(a);
        let pb = self.wait_pos(b);
        let ab = if pa == NONE {
            0
        } else if pb != NONE && pa < pb {
            2
        } else {
            1
        };
        let ba = if pb == NONE {
            0
        } else if pa != NONE && pb < pa {
            2
        } else {
            1
        };
        return ba > ab;
    }

    // The position in `pend` of the write of value `v`'s local, NONE when none waits (or `v` has no local). A
    // moved integer operation's (`lv::FOLD_SINK`) is its first operand's, which its code reads first.
    fn wait_pos(self: &Self, v: Value) u32 {
        if v != VNONE && (v & (VPARAM | VFLAG)) == 0 && self.lv.sunk[v as usize] {
            let t = self.b().insts[v as usize];
            let comm = t.op == O_ADD || t.op == O_MUL || t.op >= O_AND && t.op <= O_XOR;
            if is_int(t.ty) && t.op >= O_ADD && t.op <= O_ASHR {
                return self.wait_pos(ast::pick(comm && self.swap_reads(t.a, t.b), t.b, t.a));
            }
            return NONE;
        }
        if v == VNONE || (v & VFLAG) != 0 || (v & VPARAM) == 0 && (self.remat[v as usize] || self.lv.pfold[v as usize]) {
            return NONE;
        }
        let x = self.vx(v);
        if x == NONE || self.local_of[x as usize] == NONE {
            return NONE;
        }
        let l = self.local_of[x as usize] as u64;
        for k in 0..self.pend.len() {
            if (self.c.acc[self.pend[k] as usize] & 0xFFFFFFFF) == l {
                return k as u32;
            }
        }
        return NONE;
    }

    // An instruction's code (from local access `a0` and code byte `s0`, the previous one's from `pa0` and
    // `ps0`, neither with control instructions) that pushes a constant or a local's value first, then reads
    // the value whose write ends the previous code, the one write waiting (`pend`): that push goes before
    // the previous code, so the write and the read meet (`stack_order`, `stack_values`). The previous code
    // reads no waiting value nor that local, and the constant has no relocation. The current code's new
    // start.
    fn pre_push(self: &mut Self, pa0: u32, ps0: u32, a0: u32, s0: u32) (u32, u32) {
        let a1 = self.c.acc.len() as u32;
        if s0 >= self.c.len() || self.pend.len() != 1 || self.pend[0] + 1 != a0 || a0 == pa0 || (self.c.acc_op[(a0 - 1) as usize] & VW_OP) != w::LOCAL_SET {
            return (a0, s0);
        }
        let l = self.c.acc[(a0 - 1) as usize] & 0xFFFFFFFF;
        let op = self.c.bytes[s0 as usize];
        // The push's length and whether it is the code's first local access.
        let (lc, get) = if op == w::I32_CONST || op == w::I64_CONST {
            let mut k = s0 + 1;
            while k < self.c.len() && (self.c.bytes[k as usize] & 0x80) != 0 {
                k += 1;
            }
            (k + 1 - s0, false)
        } else if op == w::LOCAL_GET && a0 < a1 && (self.c.acc[a0 as usize] >> 32) as u32 == s0 && (self.c.acc[a0 as usize] & 0xFFFFFFFF) != l {
            (1 + uleb_len((self.c.acc[a0 as usize] & 0xFFFFFFFF) as u32), true)
        } else {
            return (a0, s0);
        };
        // The read of the value right after the push.
        let r = a0 + get as u32;
        if r >= a1 || (self.c.acc_op[r as usize] & VW_OP) != w::LOCAL_GET || (self.c.acc[r as usize] & 0xFFFFFFFF) != l || (self.c.acc[r as usize] >> 32) as u32 != s0 + lc {
            return (a0, s0);
        }
        if get {
            let x = self.c.acc[a0 as usize] & 0xFFFFFFFF;
            for q in pa0..a0 {
                if (self.c.acc[q as usize] & 0xFFFFFFFF) == x {
                    return (a0, s0);
                }
            }
        }
        for q in 0..self.held.len() / 3 {
            let g = self.held[3 * q + 1];
            if g >= pa0 && g < a0 {
                return (a0, s0);
            }
        }
        for q in 0..self.rels.len() {
            let o = self.rels[q].off;
            if o >= s0 && o < s0 + lc {
                return (a0, s0);
            }
        }
        // The push's bytes before the previous code; that code, its accesses, relocations and rows after.
        let mut tmp: [u8; 16] = [0; 16];
        for k in 0..lc {
            tmp[k as usize] = self.c.bytes[(s0 + k) as usize];
        }
        let mut k = s0;
        while k > ps0 {
            k -= 1;
            self.c.bytes[(k + lc) as usize] = self.c.bytes[k as usize];
        }
        for k in 0..lc {
            self.c.bytes[(ps0 + k) as usize] = tmp[k as usize];
        }
        for q in pa0..a0 {
            self.c.acc[q as usize] += lc as u64 << 32;
        }
        for q in 0..self.rels.len() {
            let o = self.rels[q].off;
            if o >= ps0 && o < s0 {
                self.rels.index_mut(q).off = o + lc;
            }
        }
        // The previous code's row stays at its start (the push takes its line); those in it and the current
        // code's at its start move with the code.
        for q in 0..self.rows.len() {
            let o = (self.rows[q] >> 32) as u32;
            if o > ps0 && o <= s0 {
                self.rows[q] += lc as u64 << 32;
            }
        }
        if !get {
            return (a0, s0 + lc);
        }
        // The push's access moves before the previous code's: those and the waiting write one later.
        let ga = self.c.acc[a0 as usize] & 0xFFFFFFFF | ps0 as u64 << 32;
        let gop = self.c.acc_op[a0 as usize];
        let mut q = a0;
        while q > pa0 {
            self.c.acc[q as usize] = self.c.acc[(q - 1) as usize];
            self.c.acc_op[q as usize] = self.c.acc_op[(q - 1) as usize];
            q -= 1;
        }
        self.c.acc[pa0 as usize] = ga;
        self.c.acc_op[pa0 as usize] = gop;
        for q in 0..self.held.len() {
            if self.held[q] >= pa0 && self.held[q] < a0 {
                self.held[q] += 1;
            }
        }
        self.pend[0] += 1;
        return (a0 + 1, s0 + lc);
    }

    // The code of one instruction, from local access `a0` and code byte `s0` (`ctl`: it holds control
    // instructions or ends the block): the values it reads first, in the order they were written, stay on the operand stack
    // (`held`) when the writes still on it (`pend`) end in them. Each instruction's code starts and ends at
    // an empty operand stack, so the code between a write and its read runs above the value: equal to the
    // code that reads it from the local. After control instructions, no written value waits; the
    // code's last access, the write of a value, waits for the instruction that reads it first (a value
    // of more reads keeps its write, as `local.tee`, for the others).
    fn stack_order(self: &mut Self, a0: u32, s0: u32, ctl: bool) {
        let a1 = self.c.acc.len() as u32;
        // The reads at the code's start, in a row, take waiting writes of their locals in the order they wait
        // (each local waits once): the first read's and those above it it matches stay on the stack, the other
        // writes above it leave the wait (no value of theirs is on the stack, none may come above these).
        let mut m: u32 = 0;
        let mut at = s0;
        let mut first: usize = self.pend.len();
        let mut prev: usize = 0;
        while a0 + m < a1 && m as usize < self.pend.len() {
            let g = a0 + m;
            let l = self.c.acc[g as usize] & 0xFFFFFFFF;
            if (self.c.acc_op[g as usize] & VW_OP) != w::LOCAL_GET || (self.c.acc[g as usize] >> 32) as u32 != at {
                break;
            }
            let mut p = NONE as usize;
            for k in (if m == 0 {
                0
            } else {
                prev + 1
            })..self.pend.len() {
                if (self.c.acc[self.pend[k] as usize] & 0xFFFFFFFF) == l {
                    p = k;
                }
            }
            if p == NONE as usize {
                break;
            }
            // A later read of the local before a write needs the value there; past control instructions, a
            // write may not run on the path of a later read. (A value of more reads keeps its write, a
            // `local.tee`.)
            let s = self.pend[p];
            let mut ok = true;
            let mut r = g + 1;
            while ok && (self.c.acc_op[s as usize] & VW_ONE) != 0 && r < a1 && ((self.c.acc[r as usize] & 0xFFFFFFFF) != l || ctl || (self.c.acc_op[r as usize] & VW_OP) != w::LOCAL_SET) {
                ok = (self.c.acc[r as usize] & 0xFFFFFFFF) != l;
                r += 1;
            }
            if !ok {
                break;
            }
            if m == 0 {
                first = p;
            }
            self.held.push(s);
            self.held.push(g);
            self.held.push(a0);
            prev = p;
            at += 1 + uleb_len(l as u32);
            m += 1;
        }
        self.pend.truncate(first);
        if ctl {
            self.pend.truncate(0);
        }
        // A write whose local the code reaches otherwise no longer waits: the read is not the value's.
        for r in a0 + m..a1 {
            let l = self.c.acc[r as usize] & 0xFFFFFFFF;
            let mut k: usize = 0;
            for q in 0..self.pend.len() {
                let s = self.pend[q];
                if (self.c.acc[s as usize] & 0xFFFFFFFF) != l {
                    self.pend[k] = s;
                    k += 1;
                }
            }
            self.pend.truncate(k);
        }
        if a1 > a0 {
            let s = a1 - 1;
            let l = (self.c.acc[s as usize] & 0xFFFFFFFF) as u32;
            let end = (self.c.acc[s as usize] >> 32) as u32 + 1 + uleb_len(l);
            if !ctl && (self.c.acc_op[s as usize] & ~VW_ONE) == (w::LOCAL_SET | VW_VALUE) && end == self.c.len() {
                if self.pend.len() == PEND_MAX {
                    let _ = self.pend.remove(0);
                }
                self.pend.push(s);
            }
        }
    }

    // A line row at the next code byte for location `loc` (a `lines` index) when it differs from the last.
    fn row(self: &mut Self, loc: u32) {
        pl::row(&mut self.rows, self.c.bytes.len() as u64, loc);
    }

    // Edge `e` of block `s`: the target's parameters, then a `br`, or the target's code inline.
    fn edge(self: &mut Self, s: u32, e: u32) bool {
        return self.edge_after(s, e, NONE);
    }

    // Like `edge(s, e)`, skipping any scalar move that `prev_e` (hoisted before a preceding `br_if`)
    // already performed with the identical source value and destination local.
    fn edge_after(self: &mut Self, s: u32, e: u32, prev_e: u32) bool {
        let t = self.b().edge_target(e);
        self.moves_after(e, prev_e);
        if self.brable(s, t) {
            let d = self.depth(t, self.sh.back(s, t));
            self.brs.push(self.c.len() as u64 << 32 | d as u64);
            self.c.op(w::BR);
            self.c.uleb(d);
            return true;
        }
        self.tasks.push(Task { kind: TK_TREE, a: t, b: 0, x: 0 });
        return true;
    }

    // Whether edge `prev_e` already wrote destination local `dst_l` with identical value `a`.
    const fn done_by_prev(self: &Self, prev_e: u32, a: Value, dst_l: u32) bool {
        if prev_e == NONE || dst_l == NONE {
            return false;
        }
        let b = self.b();
        let pt = b.edge_target(prev_e);
        let pblk = b.blocks[pt as usize];
        let ni = b.insts.len() as u32;
        let pn = b.edge_nargs(prev_e);
        for j in 0..pn {
            let pa = b.edge_arg(prev_e, j);
            let pl = self.local_of[(ni + pblk.param_start + j) as usize];
            if pl == dst_l && pa == a && !self.mem_v(pa) {
                return true;
            }
        }
        return false;
    }

    // The arguments of edge `e` into its target's parameters, as one parallel move: the scalars through the
    // stack, the memory values through the call area when several move.
    fn moves(self: &mut Self, e: u32) {
        self.moves_after(e, NONE);
    }

    fn moves_after(self: &mut Self, e: u32, prev_e: u32) {
        let b = self.b();
        let t = b.edge_target(e);
        let blk = b.blocks[t as usize];
        let n = b.edge_nargs(e);
        let ni = b.insts.len() as u32;
        let mut nmem: u32 = 0;
        for k in 0..n {
            if self.mem_v(b.edge_arg(e, k)) {
                nmem += 1;
            }
        }
        for k in 0..n {
            let a = b.edge_arg(e, k);
            let x = ni + blk.param_start + k;
            if !self.mem_v(a) && !self.in_place(a, x) && !self.done_by_prev(prev_e, a, self.local_of[x as usize]) {
                self.get(a);
            }
        }
        let mut k = n;
        while k > 0 {
            k -= 1;
            let a = b.edge_arg(e, k);
            let x = ni + blk.param_start + k;
            let l = self.local_of[x as usize];
            if self.mem_v(a) || self.in_place(a, x) || self.done_by_prev(prev_e, a, l) {
                continue;
            }
            if l == NONE {
                self.c.op(w::DROP);
            } else {
                self.c.local(w::LOCAL_SET, l);
                self.value_write(x);
            }
        }
        if nmem == 0 {
            return;
        }
        // Memory values: straight when one moves, else every source to the call area first.
        let mut at: u32 = 0;
        for k in 0..n {
            let a = b.edge_arg(e, k);
            let ty = self.vt(a);
            if !self.mem_v(a) {
                continue;
            }
            let src = self.mhome(a);
            let dst = self.home[(ni + blk.param_start + k) as usize];
            let sz = type_bytes(ty, 4);
            if dst == NONE {
                continue;
            }
            if nmem == 1 {
                if src != dst {
                    self.copy_mem(self.fp, dst, self.fp, src, sz);
                }
                return;
            }
            self.copy_mem(self.fp, at, self.fp, src, sz);
            at += sz + 15 & ~15u32;
        }
        at = 0;
        for k in 0..n {
            let a = b.edge_arg(e, k);
            let ty = self.vt(a);
            if !self.mem_v(a) {
                continue;
            }
            let dst = self.home[(ni + blk.param_start + k) as usize];
            let sz = type_bytes(ty, 4);
            if dst == NONE {
                continue;
            }
            self.copy_mem(self.fp, dst, self.fp, at, sz);
            at += sz + 15 & ~15u32;
        }
    }

    // Whether evaluating edge argument `a` (including any `pfold` / sunk operand tree or pending lazy
    // overflow flag) reads a local in `wr`.
    fn edge_arg_reads_wr(self: &Self, a: Value, wr: u64) bool {
        let b = self.b();
        let mut work = Vector::<Value>::new();
        work.push(a);
        let mut steps: u32 = 0;
        while let Some(raw) = work.pop() {
            let u = self.lv.seen(raw);
            if (u & VFLAG) != 0 && (u & VPARAM) == 0 && (u & ~VFLAG) == self.lazy.0 {
                let ls: [u32; 3] = [self.lazy.1, self.lazy.2, self.lazy.3];
                for j in 0..3usize {
                    let l = ls[j];
                    if l != NONE && l < 64 && (wr >> l as u64 & 1) != 0 {
                        return true;
                    }
                }
                continue;
            }
            if (u & (VPARAM | VFLAG)) == 0 && self.lv.pfold[u as usize] {
                steps += 1;
                if steps > 64 {
                    return true;
                }
                lver::uses_into(b, b.insts[u as usize], &mut work);
                continue;
            }
            if (u & (VPARAM | VFLAG)) == 0 && self.remat[u as usize] {
                continue;
            }
            let ux = self.vx(u);
            if ux != NONE {
                let ul = self.local_of[ux as usize];
                if ul != NONE && ul < 64 && (wr >> ul as u64 & 1) != 0 {
                    return true;
                }
            }
        }
        return false;
    }

    // Whether the moves of edge `e` (no memory value among its arguments) may run before the branch on the
    // path of edge `o` too: no value of a local they write is an argument of `o` or read in code its target
    // reaches (`dead_from`) where it may hold that local: a value whose definition does not strictly dominate
    // the target is not live there (edge `o` writes the target's own parameters). The locals they write; NONE
    // when they may not.
    fn early_moves(self: &mut Self, e: u32, o: u32) u32 {
        let b = self.b();
        let ni = b.insts.len() as u32;
        let ps = b.blocks[b.edge_target(e) as usize].param_start;
        let n = b.edge_nargs(e);
        let mut wr: u64 = 0;
        for k in 0..n {
            let a = b.edge_arg(e, k);
            let l = self.local_of[(ni + ps + k) as usize];
            if self.mem_v(a) || l >= 64 {
                return NONE;
            }
            if l != NONE && !self.in_place(a, ni + ps + k) {
                wr |= 1u64 << l as u64;
            }
        }
        if wr == 0 {
            return ast::pick(n != 0, 0, NONE);
        }
        for k in 0..b.edge_nargs(o) {
            if self.edge_arg_reads_wr(b.edge_arg(o, k), wr) {
                return NONE;
            }
        }
        let tg = b.edge_target(o);
        for v in 0..self.local_of.len() {
            let l = self.local_of[v];
            if l == NONE || l >= 64 || (wr >> l as u64 & 1) == 0 {
                continue;
            }
            let d = self.lv.def_blk[v];
            if d != NONE && d != tg && self.dominates(d, tg) && !self.dead_from(tg, v as u32) {
                return NONE;
            }
        }
        return wr.count_ones() as u32;
    }

    // Whether block `d` dominates block `k` (`k`'s dominators come before it in reverse postorder); true past
    // the walk budget (`dead_from` then answers).
    const fn dominates(self: &mut Self, d: u32, k: u32) bool {
        let mut x = k;
        // Each step goes one level up the dominator tree and takes one of the budget.
        while x != d && self.sh.rpo[x as usize] > self.sh.rpo[d as usize] {
            if self.budget == 0 {
                return true;
            }
            self.budget -= 1;
            x = self.sh.idom[x as usize];
        }
        return x == d;
    }

    // Whether argument `a` is in parameter `x`'s local already (`arg_local`).
    // Whether edge `e` moves no value: each argument already in its parameter's local.
    const fn no_moves(self: &Self, e: u32) bool {
        let b = self.b();
        let ps = b.insts.len() as u32 + b.blocks[b.edge_target(e) as usize].param_start;
        for k in 0..b.edge_nargs(e) {
            let a = b.edge_arg(e, k);
            if self.mem_v(a) || !self.in_place(a, ps + k) {
                return false;
            }
        }
        return true;
    }

    const fn in_place(self: &Self, a: Value, x: u32) bool {
        let ax = self.vx(a);
        return ax != NONE && self.local_of[x as usize] != NONE && self.local_of[ax as usize] == self.local_of[x as usize];
    }

    fn terminator(self: &mut Self, x: u32, i: u32) bool {
        let b = self.b();
        let t = b.insts[i as usize];
        let op = t.op;
        if op == O_JMP {
            return self.edge(x, t.a);
        }
        if op == O_BR {
            let tt = b.edge_target(t.b);
            let tf = b.edge_target(t.c);
            // A back edge and another edge to a label, neither moving a value: the back edge
            // branches (its condition inverted for free when the true edge is the other: a folded
            // comparison), the other's `br` after it, which may fall through (`dead_brs`).
            let cmp = (t.a & (VPARAM | VFLAG)) == 0 && self.lv.pfold[t.a as usize] && b.insts[t.a as usize].op == O_ICMP;
            let bt = self.sh.back(x, tt) && !self.sh.back(x, tf);
            let bf = self.sh.back(x, tf) && !self.sh.back(x, tt) && cmp;
            if bt || bf {
                let (eb, eo) = if bt {
                    (t.b, t.c)
                } else {
                    (t.c, t.b)
                };
                if self.no_moves(eb) && self.no_moves(eo) && self.brable(x, b.edge_target(eo)) {
                    self.get_cond(t.a, bf, true);
                    let d = self.depth(b.edge_target(eb), true);
                    self.c.op(w::BR_IF);
                    self.c.uleb(d);
                    return self.edge(x, eo);
                }
            }
            if self.brable(x, tt) && b.edge_nargs(t.b) == 0 {
                self.get(t.a);
                let d = self.depth(tt, self.sh.back(x, tt));
                self.c.op(w::BR_IF);
                self.c.uleb(d);
                return self.edge(x, t.c);
            }
            if self.brable(x, tf) && b.edge_nargs(t.c) == 0 {
                self.get_cond(t.a, true, true);
                let d = self.depth(tf, self.sh.back(x, tf));
                self.c.op(w::BR_IF);
                self.c.uleb(d);
                return self.edge(x, t.b);
            }
            // An edge with arguments to a label: the condition, the edge's moves above it, then a `br_if`,
            // when the other path reads none of the locals they write (a loop's back edge, its exit after);
            // of two such edges, the one that writes fewer.
            let wt = if self.brable(x, tt) {
                self.early_moves(t.b, t.c)
            } else {
                NONE
            };
            let wf = if self.brable(x, tf) {
                self.early_moves(t.c, t.b)
            } else {
                NONE
            };
            if wt != NONE || wf != NONE {
                let inv = wf < wt;
                let (e, o, tg) = if inv {
                    (t.c, t.b, tf)
                } else {
                    (t.b, t.c, tt)
                };
                self.get_cond(t.a, inv, true);
                self.moves(e);
                let d = self.depth(tg, self.sh.back(x, tg));
                self.c.op(w::BR_IF);
                self.c.uleb(d);
                return self.edge_after(x, o, e);
            }
            // The true edge inside an `if`; the false one after it.
            self.get(t.a);
            self.open(w::IF, LB_IF, NONE);
            self.tasks.push(Task { kind: TK_EDGE, a: x, b: t.c, x: 0 });
            self.tasks.push(Task { kind: TK_END, a: 0, b: 0, x: 0 });
            return self.edge(x, t.b);
        }
        if op == O_SWITCH {
            let (lo, span) = self.table_span(t);
            if span != 0 {
                return self.switch_table(x, i, lo, span);
            }
            return self.switch_case(x, i, 0);
        }
        if op == O_RET {
            return self.ret(t);
        }
        if op == O_PANIC {
            let p = self.p();
            let m = p.spell(p.msgs[b.msgs[t.a as usize] as usize]);
            let k = self.cstr(m);
            if t.b == VNONE {
                self.data_addr(k, 0);
                self.call_rt("__sc_panic", [w::I32], []);
            } else {
                // The lowest set lane of the mask.
                self.get(t.b);
                if self.vt(t.b) == T_I64 {
                    self.c.op(w::I64_CTZ);
                } else {
                    self.c.op(w::I32_CTZ);
                    self.c.op(w::I64_EXTEND_I32_U);
                }
                self.data_addr(k, 0);
                self.call_rt("__sc_lane_panic", [w::I64, w::I32], []);
            }
            self.c.op(w::UNREACHABLE);
            return true;
        }
        if op == O_UNREACHABLE {
            self.c.op(w::UNREACHABLE);
            return true;
        }
        return self.refuse("internal: a terminator the verifier rejects");
    }

    // The cases of switch instruction `i` from case `k`: a compare and a `br_if` per case that branches with
    // no arguments, an `if` around the others, the default edge last.
    fn switch_case(self: &mut Self, x: u32, i: u32, k0: u32) bool {
        let b = self.b();
        let t = b.insts[i as usize];
        let ty = self.vt(t.a);
        let wide = ty == T_I64;
        let bits = type_bits(ty, 4);
        let n = t.aux as u32;
        let mut k = k0;
        // Each case is compared once.
        while k < n {
            let e = b.switch_edge(t, k);
            let tg = b.edge_target(e);
            let cv = trunc_to(b.words[(t.b + k) as usize], bits);
            self.get(t.a);
            self.int_const(wide, cv);
            self.c.op(ast::pick(wide, w::I64_EQ, w::I32_EQ));
            if self.brable(x, tg) && b.edge_nargs(e) == 0 {
                let d = self.depth(tg, self.sh.back(x, tg));
                self.c.op(w::BR_IF);
                self.c.uleb(d);
                k += 1;
                continue;
            }
            self.open(w::IF, LB_IF, NONE);
            self.tasks.push(Task { kind: TK_SWITCH, a: i, b: k + 1, x: x });
            self.tasks.push(Task { kind: TK_END, a: 0, b: 0, x: 0 });
            return self.edge(x, e);
        }
        return self.edge(x, b.switch_edge(t, n));
    }

    // The lowest case value of switch `t` and the span to its highest, when a table over them is dense: 4
    // cases or more, the span at most 4 times their count. A span of 0 otherwise.
    const fn table_span(self: &Self, t: Inst) (u64, u32) {
        let b = self.b();
        let n = t.aux as u32;
        if n < 4 {
            return (0, 0);
        }
        let bits = type_bits(self.vt(t.a), 4);
        let mut lo = 0xFFFFFFFFFFFFFFFFu64;
        let mut hi: u64 = 0;
        for k in 0..n {
            let v = trunc_to(b.words[(t.b + k) as usize], bits);
            if v < lo {
                lo = v;
            }
            if v > hi {
                hi = v;
            }
        }
        if hi - lo >= 4 * n as u64 {
            return (0, 0);
        }
        return (lo, (hi - lo) as u32 + 1);
    }

    // Switch instruction `i` of block `x` through one `br_table` indexed by its value less `lo` (the
    // lowest case; `span` entries): an entry whose edge takes no argument to a label already open branches
    // there, any other edge takes a block, the innermost first, after whose end its moves and its target
    // follow. A value off the table takes the default edge.
    fn switch_table(self: &mut Self, x: u32, i: u32, lo: u64, span: u32) bool {
        let b = self.b();
        let t = b.insts[i as usize];
        let n = t.aux as u32;
        let ty = self.vt(t.a);
        let wide = ty == T_I64;
        let bits = type_bits(ty, 4);
        fill(&mut self.sw_tab, span as usize, n);
        // A later case of an equal value never matches, as in a chain of compares.
        let mut k = n;
        while k > 0 {
            k -= 1;
            self.sw_tab[(trunc_to(b.words[(t.b + k) as usize], bits) - lo) as usize] = k;
        }
        fill(&mut self.sw_blk, n as usize + 1, NONE);
        self.sw_case.truncate(0);
        for c in 0..n + 1 {
            let e = b.switch_edge(t, c);
            let tg = b.edge_target(e);
            if !self.brable(x, tg) || b.edge_nargs(e) != 0 {
                self.sw_blk[c as usize] = self.sw_case.len() as u32;
                self.sw_case.push(c);
            }
        }
        let m = self.sw_case.len() as u32;
        for _ in 0..m {
            self.open(w::BLOCK, LB_IF, NONE);
        }
        self.get(t.a);
        if wide {
            let d = self.tmp(w::I64);
            self.c.i64_const(lo as i64);
            self.c.op(w::I64_SUB);
            self.c.local(w::LOCAL_TEE, d);
            self.c.op(w::I32_WRAP_I64);
            self.c.i32_const(span as i32);
            self.c.local(w::LOCAL_GET, d);
            self.c.i64_const(span);
            self.c.op(w::I64_LT_U);
            self.c.op(w::SELECT);
        } else if lo != 0 {
            self.c.i32_const((lo as u32) as i32);
            self.c.op(w::I32_SUB);
        }
        self.c.op(w::BR_TABLE);
        self.c.uleb(span);
        for q in 0..span + 1 {
            let c = if q < span {
                self.sw_tab[q as usize]
            } else {
                n
            };
            let d = if self.sw_blk[c as usize] != NONE {
                self.sw_blk[c as usize]
            } else {
                let tg = b.edge_target(b.switch_edge(t, c));
                self.depth(tg, self.sh.back(x, tg))
            };
            self.c.uleb(d);
        }
        // Run last pushed first: the innermost block's end and its edge first.
        let mut j = m;
        while j > 0 {
            j -= 1;
            self.tasks.push(Task { kind: TK_EDGE, a: x, b: b.switch_edge(t, self.sw_case[j as usize]), x: 0 });
            self.tasks.push(Task { kind: TK_END, a: 0, b: 0, x: 0 });
        }
        return true;
    }

    // Return: the result where the convention returns it, the stack pointer restored.
    fn ret(self: &mut Self, t: Inst) bool {
        let r = self.me.ret;
        let b = self.b();
        let rt = b.pool[b.sig as usize + 2];
        if r.kind == wa::P_DIRECT && !r.leaf {
            self.get(t.a);
            if r.sext {
                self.sx(r.ty);
            }
        } else if r.kind == wa::P_DIRECT {
            if self.res_local_n != 0 {
                self.c.local(w::LOCAL_GET, self.res_local[0]);
            } else {
                self.c.local(w::LOCAL_GET, self.fp);
                self.load_op(r.ty, self.res_slot);
            }
        } else if r.kind == wa::P_MULTI && !r.leaf {
            self.mword(t.a, 0);
            self.mword(t.a, 1);
        } else if r.kind == wa::P_MULTI {
            if self.res_local_n != 0 {
                for k in 0..self.res_local_n as usize {
                    self.c.local(w::LOCAL_GET, self.res_local[k]);
                }
            } else {
                for k in 0..self.me.mret_n as usize {
                    self.c.local(w::LOCAL_GET, self.fp);
                    self.load_op(self.me.mret_ty[k], self.res_slot + self.me.mret_off[k]);
                }
            }
        } else if r.kind == wa::P_V128 {
            self.vget(t.a);
        } else if (r.kind == wa::P_I128 || r.kind == wa::P_REF) && (rt & AGG) == 0 {
            // A memory value: its bytes to the prepended pointer.
            let h = self.mhome(t.a);
            self.copy_mem(self.sret_local, 0, self.fp, h, type_bytes(self.vt(t.a), 4));
        }
        if self.shared_epilogue {
            let d = self.labels.len() as u32 - 1;
            self.ret_br_at = if d == 0 {
                self.c.len()
            } else {
                NONE
            };
            self.brs.push(self.c.len() as u64 << 32 | d as u64);
            self.c.op(w::BR);
            self.c.uleb(d);
            self.ret_end = self.c.len();
            return true;
        }
        self.epilogue();
        self.c.op(w::RETURN);
        self.ret_end = self.c.len();
        return true;
    }
}

// Peel constant-offset `O_PTRADD` chains (up to 8 steps) to `(base, total_offset)`.
const fn peel_ptr(b: &Body, v: Value) (Value, i64) {
    let mut x = v;
    let mut off: i64 = 0;
    for _ in 0..8 {
        if x == VNONE || (x & (VPARAM | VFLAG)) != 0 {
            break;
        }
        let t = b.insts[x as usize];
        if t.op != O_PTRADD || t.b != VNONE {
            break;
        }
        off += t.c as i32;
        x = t.a;
    }
    return (x, off);
}

// Whether two LIR return types (scalars or aggregate layout descriptors in `b.pool`) are identical.
const fn same_ret_type(b: &Body, a: u32, c: u32) bool {
    if a == c {
        return true;
    }
    if (a & AGG) == 0 || (c & AGG) == 0 {
        return false;
    }
    let la = (a & ~AGG) as usize;
    let lc = (c & ~AGG) as usize;
    if b.pool[la] != b.pool[lc] || b.pool[la + 1] != b.pool[lc + 1] || b.pool[la + 2] != b.pool[lc + 2] {
        return false;
    }
    let nl = b.pool[la + 2] as usize;
    for q in 0..nl {
        if b.pool[la + 3 + 2 * q] != b.pool[lc + 3 + 2 * q] || b.pool[la + 4 + 2 * q] != b.pool[lc + 4 + 2 * q] {
            return false;
        }
    }
    return true;
}

// Whether call `i` (`t`) in `blk` is in tail-return position:
// 0: not a tail return;
// 1: directly followed by `O_RET` (including zero-offset `ptradd` aliases of caller's `sret`);
// 2: followed only by a copy from a temporary result slot into caller's `sret` and then `O_RET`.
fn tail_call_kind(b: &Body, blk: Block, i: u32, t: Inst) u8 {
    if blk.len < 2 {
        return 0;
    }
    let ti = blk.start + blk.len - 1;
    if i >= ti {
        return 0;
    }
    let r = b.insts[ti as usize];
    if r.op != O_RET {
        return 0;
    }
    let np = b.pool[t.b as usize];
    let rt = b.pool[t.b as usize + 2];
    let mrt = b.pool[b.sig as usize + 2];
    if i + 1 == ti {
        if r.a == i && t.ty != T_NONE || r.a == VNONE && t.ty == T_NONE && (rt & AGG) == 0 && mrt == T_NONE as u32 {
            return 1;
        }
        if r.a == VNONE && t.ty == T_NONE && (rt & AGG) != 0 && same_ret_type(b, rt, mrt) {
            let own = VPARAM | b.blocks[0].param_start + b.pool[b.sig as usize];
            let (base, off) = peel_ptr(b, b.pool[(t.c + np) as usize]);
            if base == own && off == 0 {
                return 1;
            }
        }
        return 0;
    }
    if r.a != VNONE || t.ty != T_NONE || (rt & AGG) == 0 || !same_ret_type(b, rt, mrt) {
        return 0;
    }
    let own = VPARAM | b.blocks[0].param_start + b.pool[b.sig as usize];
    let (dbase, doff) = peel_ptr(b, b.pool[(t.c + np) as usize]);
    if dbase == VNONE || (dbase & (VPARAM | VFLAG)) != 0 || b.insts[dbase as usize].op != O_SLOTADDR || doff != 0 {
        return 0;
    }
    let sl = b.insts[dbase as usize].a;
    for k in 0..np {
        if slot_of(b, b.pool[(t.c + k) as usize]) == sl {
            return 0;
        }
    }
    let l = (rt & ~AGG) as usize;
    let size = b.pool[l];
    let nleaf = b.pool[l + 2];
    let mut copied_all = false;
    let mut cov: u64 = 0;
    let mut lds = Vector::<(u32, u32, u32)>::new();
    for j in i + 1..ti {
        let u = b.insts[j as usize];
        if u.op == O_ICONST || u.op == O_PTRADD || u.op == O_SLOTADDR {
            continue;
        }
        if u.op == O_MEMCPY {
            let (da, do1) = peel_ptr(b, u.a);
            let (sa, so1) = peel_ptr(b, u.b);
            let cb = const_bits(b, u.c);
            if da == own && do1 == 0 && (sa & (VPARAM | VFLAG)) == 0 && b.insts[sa as usize].op == O_SLOTADDR && b.insts[sa as usize].a == sl && so1 == 0 && cb.is_some() && cb.unwrap() == size as u64 {
                copied_all = true;
                continue;
            }
            return 0;
        }
        if u.op == O_LOAD {
            let (lb, lo) = peel_ptr(b, u.a);
            let off = lo + u.c as i32;
            let nb = type_bytes(u.ty, 4);
            if (lb & (VPARAM | VFLAG)) != 0 || b.insts[lb as usize].op != O_SLOTADDR || b.insts[lb as usize].a != sl || off < 0 || off + nb as i64 > size as i64 {
                return 0;
            }
            lds.push((j, off as u32, nb));
            continue;
        }
        if u.op == O_STORE {
            let (sb, so) = peel_ptr(b, u.a);
            let off = so + u.c as i32;
            if sb != own || off < 0 {
                return 0;
            }
            let nb = type_bytes(b.type_of(u.b), 4);
            let mut found = false;
            for q in 0..lds.len() {
                if lds[q].0 == u.b && lds[q].1 == off as u32 && lds[q].2 == nb {
                    found = true;
                    break;
                }
            }
            if !found {
                return 0;
            }
            if size <= 64 {
                for q in 0..nb {
                    cov |= 1u64 << (off as u32 + q) as u64;
                }
            }
            continue;
        }
        return 0;
    }
    if copied_all {
        return 2;
    }
    if size == 0 || size > 64 {
        return 0;
    }
    if nleaf != 0 {
        for q in 0..nleaf as usize {
            let loff = b.pool[l + 3 + 2 * q];
            let lb = type_bytes(b.pool[l + 4 + 2 * q] as u8, 4);
            for k in 0..lb {
                if (cov >> (loff + k) as u64 & 1) == 0 {
                    return 0;
                }
            }
        }
        return 2;
    }
    for k in 0..size {
        if (cov >> k as u64 & 1) == 0 {
            return 0;
        }
    }
    return 2;
}

const fn wasm_derived(d: &Vector<bool>, ni: usize, v: Value) bool {
    if v == VNONE || (v & VFLAG) != 0 {
        return false;
    }
    if (v & VPARAM) != 0 {
        return d[ni + (v & ~VPARAM) as usize];
    }
    return d[v as usize];
}

// ---- Calls ----

extend Gen {
    // Like `lver::frame_escapes(self.p(), b, [])`, excluding tail-call arguments whose bytes wasm loads onto
    // the operand stack before `epilogue()` (`P_SKIP`/`P_DIRECT`/`P_I128` aggregates) and temp return slots
    // elided or forwarded to caller's `sret` (`tail_call_kind == 2`).
    fn wasm_frame_escapes(self: &Self) bool {
        let pk = self.p();
        let b = self.b();
        if b.slots.len() == 0 {
            return false;
        }
        let ni = b.insts.len();
        let mut d = Vector::<bool>::new();
        d.resize_default(ni + b.params.len());
        let mut uses_ = Vector::<Value>::new();
        let mut edges = Vector::<u32>::new();
        for round in 0..9u32 {
            if round == 8 {
                return true;
            }
            let mut changed = false;
            for k in 0..b.blocks.len() {
                let bk = b.blocks[k];
                for i in bk.start..bk.start + bk.len {
                    let t = b.insts[i as usize];
                    let der = t.op == O_SLOTADDR || t.op == O_PTRADD && wasm_derived(&d, ni, t.a) || t.op == O_SELECT && (wasm_derived(
                        &d,
                        ni,
                        t.b,
                    ) || wasm_derived(&d, ni, t.c));
                    if der && !d[i as usize] {
                        d[i as usize] = true;
                        changed = true;
                    }
                }
                b.succ_edges(b.insts[(bk.start + bk.len - 1) as usize], &mut edges);
                for e in 0..edges.len() {
                    let tb = b.blocks[b.edge_target(edges[e]) as usize];
                    for q in 0..b.edge_nargs(edges[e]) {
                        let p = ni + (tb.param_start + q) as usize;
                        if wasm_derived(&d, ni, b.edge_arg(edges[e], q)) && !d[p] {
                            d[p] = true;
                            changed = true;
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }
        let mut csg = wa::WSig::new();
        for k in 0..b.blocks.len() {
            let bk = b.blocks[k];
            let end = b.insts[(bk.start + bk.len - 1) as usize].op;
            if end == O_PANIC || end == O_UNREACHABLE {
                continue;
            }
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op == O_PTRADD || t.op == O_SELECT || t.op == O_ICMP || t.op == O_LOAD || t.op == O_JMP || t.op == O_BR || t.op == O_SWITCH {
                    continue;
                }
                if t.op == O_STORE && wasm_derived(&d, ni, t.b) || (t.op == O_MEMCPY || t.op == O_MEMSET) && wasm_derived(
                    &d,
                    ni,
                    t.c,
                ) {
                    return true;
                }
                if t.op == O_STORE || t.op == O_MEMCPY || t.op == O_MEMSET {
                    continue;
                }
                if t.op == O_CALL || t.op == O_CALLIND {
                    let tpl = if t.op == O_CALL {
                        self.intrinsic(t.a)
                    } else {
                        ""
                    };
                    let tck = if b.tail_call && tpl.len() == 0 {
                        tail_call_kind(b, bk, i, t)
                    } else {
                        0u8
                    };
                    if tck != 0 {
                        let mv = t.op == O_CALL && self.is_mv(b.syms[t.a as usize] as usize);
                        wa::classify_mv(b, t.b, self.vregs, mv, &mut csg);
                        if t.op == O_CALLIND && wasm_derived(&d, ni, t.a) {
                            return true;
                        }
                        let np = b.pool[t.b as usize];
                        for q in 0..np {
                            let v = b.pool[(t.c + q) as usize];
                            if wasm_derived(&d, ni, v) {
                                if q >= csg.nfixed {
                                    return true;
                                }
                                let pa = csg.params[q as usize];
                                let pt = b.pool[(t.b + 3 + q) as usize];
                                if !((pt & AGG) != 0 && (pa.kind == wa::P_SKIP || pa.kind == wa::P_DIRECT || pa.kind == wa::P_I128)) {
                                    return true;
                                }
                            }
                        }
                        continue;
                    }
                    if t.op == O_CALL {
                        let esc = pk.syms[b.syms[t.a as usize] as usize].esc;
                        for q in 0..t.aux as u32 {
                            let v = b.pool[(t.c + q) as usize];
                            if wasm_derived(&d, ni, v) && (q >= 64 || (esc & 1u64 << q as u64) != 0) {
                                return true;
                            }
                        }
                        continue;
                    }
                }
                lver::uses(b, t, &mut uses_);
                for u in 0..uses_.len() {
                    if wasm_derived(&d, ni, uses_[u]) {
                        return true;
                    }
                }
            }
        }
        return false;
    }

    // The instructions of the intrinsic body symbol `s` names (`target::intrin`, `itpl`); empty for another
    // function.
    const fn intrinsic(self: &Self, s: u32) str<'static> {
        return self.itpl[s as usize];
    }

    // Whether `v` is an integer constant: its bits in `out`.
    const fn const_of(self: &Self, v: Value, out: &mut u64) bool {
        return lv::const_of(self.b(), v, out);
    }

    // Intrinsic `tpl` in place of call `t`, its arguments on the operand stack: its instructions, with
    // `local.get k` argument `k`. Arguments in order the instructions take as they are; else they go to
    // locals first.
    fn intrinsic_call(self: &mut Self, t: Inst, tpl: str) bool {
        let b = self.b();
        let np = b.pool[t.b as usize];
        let mut imm = Vector::<i64>::with_capacity(np as usize);
        let mut known = Vector::<bool>::with_capacity(np as usize);
        for k in 0..np {
            let mut u: u64 = 0;
            known.push(self.const_of(b.pool[(t.c + k) as usize], &mut u));
            imm.push(u as i64);
        }
        let mut text = String::new();
        if !intrin::expand(tpl, imm[0..imm.len()], known[0..known.len()], &mut text) {
            return self.refuse("an intrinsic's immediate argument of no constant value");
        }
        let mut lines = Vector::<str>::new();
        let mut it = text.as_str().split("\n");
        loop {
            switch it.next() {
                Some(l) => lines.push(l),
                None => {
                    break;
                },
            }
        }
        // The arguments on the stack: those the instructions read.
        let mut args = Vector::<u32>::new();
        for k in 0..np {
            if reads_arg(tpl, k) {
                args.push(k);
            }
        }
        let mut lead: usize = 0;
        while lead < lines.len() && lead < args.len() && lines[lead] == format("local.get {}", args[lead]).as_str() {
            lead += 1;
        }
        let mut rest = false;
        for q in lead..lines.len() {
            rest = rest || lines[q].starts_with("local.");
        }
        let mut body = String::new();
        if lead == args.len() && !rest {
            let mut has_ctl = false;
            for q in lead..lines.len() {
                has_ctl = has_ctl || wasm_ctl_or_local(lines[q]);
                body.push_str(lines[q]);
                body.push_byte(b'\n');
            }
            self.obj().simd = true;
            return self.asm_text_opt(&body, has_ctl);
        }
        let mut tmps = Vector::<u32>::new();
        fill(&mut tmps, np as usize, NONE);
        for q in 0..args.len() {
            let k = args[q];
            // A vector on the stack is a v128 (`wtype` gives a vector's by-reference form).
            let pa = self.cs.params[k as usize];
            tmps[k as usize] = self.tmp(
                if pa.kind == wa::P_V128 {
                    w::V128
                } else {
                    wa::wtype(pa.ty)
                },
            );
        }
        let mut q = args.len();
        while q > 0 {
            q -= 1;
            self.c.local(w::LOCAL_SET, tmps[args[q] as usize]);
        }
        let mut has_ctl = false;
        for q in 0..lines.len() {
            let l = lines[q];
            if !l.starts_with("local.get ") {
                has_ctl = has_ctl || wasm_ctl_or_local(l);
            }
        }
        self.obj().simd = true;
        if !has_ctl {
            for q in 0..lines.len() {
                let l = lines[q];
                if l.starts_with("local.get ") {
                    let n = l.slice(10, l.len()).parse_i64().unwrap_or(-1);
                    assert(
                        n >= 0 && n < np as i64 && tmps[n as usize] != NONE,
                        "wasm: an intrinsic reads its arguments alone",
                    );
                    self.c.local(w::LOCAL_GET, tmps[n as usize]);
                } else if l.trim().len() != 0 {
                    if !self.asm_text_opt(l, false) {
                        return false;
                    }
                }
            }
            return true;
        }
        for q in 0..lines.len() {
            let l = lines[q];
            if l.starts_with("local.get ") {
                let n = l.slice(10, l.len()).parse_i64().unwrap_or(-1);
                assert(
                    n >= 0 && n < np as i64 && tmps[n as usize] != NONE,
                    "wasm: an intrinsic reads its arguments alone",
                );
                body.format_into("local.get {}\n", tmps[n as usize]);
            } else {
                body.push_str(l);
                body.push_byte(b'\n');
            }
        }
        return self.asm_text(&body);
    }

    fn call(self: &mut Self, i: u32, t: Inst) bool {
        let b = self.b();
        let sig = t.b;
        let tpl = if t.op == O_CALL {
            self.intrinsic(t.a)
        } else {
            ""
        };
        // An intrinsic takes its vectors as v128 values.
        let mv = t.op == O_CALL && tpl.len() == 0 && self.is_mv(b.syms[t.a as usize] as usize);
        wa::classify_mv(b, sig, ast::pick(tpl.len() != 0, 16u32, self.vregs), mv, &mut self.cs);
        if self.cs.ret.kind == wa::P_MULTI && self.cs.mret_n > 1 {
            self.obj().multivalue = true;
        }
        let np = b.pool[sig as usize];
        let rt = b.pool[sig as usize + 2];
        // The call area: copies of memory values passed by reference, then the variadic buffer.
        let mut at: u32 = 0;
        let mut refs = Vector::<u32>::new();
        fill(&mut refs, np as usize, NONE);
        // The variadic arguments' copies too, before the buffer.
        for k in 0..ast::pick(self.cs.variadic, np, self.cs.nfixed) {
            let pa = self.cs.params[k as usize];
            let pt = b.pool[(sig + 3 + k) as usize];
            if pa.kind == wa::P_REF && (pt & AGG) == 0 {
                at = at + 15 & ~15u32;
                let v = b.pool[(t.c + k) as usize];
                let h = self.mhome(v);
                self.copy_mem(self.fp, at, self.fp, h, type_bytes(pa.ty, 4));
                refs[k as usize] = at;
                at += type_bytes(pa.ty, 4);
            }
        }
        let mut vbuf = NONE;
        if self.cs.variadic {
            at = at + 15 & ~15u32;
            vbuf = at;
            let mut pos: u32 = 0;
            for k in self.cs.nfixed..np {
                let pa = self.cs.params[k as usize];
                let pt = b.pool[(sig + 3 + k) as usize];
                let v = b.pool[(t.c + k) as usize];
                let (sz, al) = wa::va_slot(b, pt, self.vregs);
                pos = pos + al - 1 & ~(al - 1);
                let o = vbuf + pos;
                if pa.kind == wa::P_DIRECT && !pa.leaf {
                    self.c.local(w::LOCAL_GET, self.fp);
                    self.get(v);
                    let st = if narrow_mask(pa.ty) != 0 {
                        if pa.sext {
                            self.sx(pa.ty);
                        }
                        T_I32
                    } else {
                        pa.ty
                    };
                    self.store_op(st, o);
                } else if pa.kind == wa::P_DIRECT {
                    self.c.local(w::LOCAL_GET, self.fp);
                    self.get(v);
                    self.load_op(pa.ty, 0);
                    self.store_op(pa.ty, o);
                } else if pa.kind == wa::P_I128 && !pa.leaf {
                    let h = self.mhome(v);
                    self.copy_mem(self.fp, o, self.fp, h, 16);
                } else if pa.kind == wa::P_I128 {
                    let a = self.tmp(w::I32);
                    self.get(v);
                    self.c.local(w::LOCAL_SET, a);
                    self.copy_mem(self.fp, o, a, 0, 16);
                } else if pa.kind == wa::P_V128 {
                    let h = self.mhome(v);
                    self.copy_mem(self.fp, o, self.fp, h, 16);
                } else if pa.kind == wa::P_REF {
                    self.c.local(w::LOCAL_GET, self.fp);
                    if (pt & AGG) != 0 {
                        self.get(v);
                    } else {
                        self.c.local(w::LOCAL_GET, self.fp);
                        self.c.i32_const(refs[k as usize] as i32);
                        self.c.op(w::I32_ADD);
                    }
                    self.store_op(T_PTR, o);
                }
                pos += sz;
            }
        }
        let blk = b.blocks[self.lv.def_blk[i as usize] as usize];
        let tck = if b.tail_call && tpl.len() == 0 {
            tail_call_kind(b, blk, i, t)
        } else {
            0u8
        };
        let want_tail = tck != 0;
        let mut can_tail = false;
        let mut fwd_sret = false;
        if want_tail {
            let same_rt = same_ret_type(b, rt, b.pool[b.sig as usize + 2]);
            let same_ret = self.cs.ret.kind == self.me.ret.kind && self.cs.ret.ty == self.me.ret.ty && self.cs.ret.sext == self.me.ret.sext && self.cs.ret.leaf == self.me.ret.leaf && (!self.cs.ret.leaf || (rt & AGG) != 0 && same_rt);
            let mut same_mv = self.cs.ret.kind == wa::P_MULTI && self.me.ret.kind == wa::P_MULTI && self.cs.ret.leaf == self.me.ret.leaf && self.cs.mret_n == self.me.mret_n && (self.cs.ret.leaf && (rt & AGG) != 0 && same_rt || !self.cs.ret.leaf && rt == T_I128);
            if same_mv {
                for q in 0..self.cs.mret_n as usize {
                    same_mv = same_mv && self.cs.mret_ty[q] == self.me.mret_ty[q] && self.cs.mret_off[q] == self.me.mret_off[q];
                }
            }
            fwd_sret = self.cs.sret() && self.me.sret() && same_rt;
            can_tail = self.tail_ok && at == 0 && !self.cs.variadic && ((same_ret || same_mv) && !self.cs.sret() && !self.me.sret() || fwd_sret);
            if !can_tail {
                return self.refuse("tail call in '@tail_call' function cannot lower to wasm return_call");
            }
        }
        // The wasm arguments.
        if self.cs.sret() {
            if can_tail && fwd_sret {
                self.c.local(w::LOCAL_GET, self.sret_local);
            } else if (rt & AGG) != 0 {
                self.get(b.pool[(t.c + np) as usize]);
            } else {
                self.maddr(i);
            }
        }
        for k in 0..self.cs.nfixed {
            let pa = self.cs.params[k as usize];
            let v = b.pool[(t.c + k) as usize];
            if tpl.len() != 0 && !reads_arg(tpl, k) {
                continue; // an intrinsic's immediate
            }
            if pa.kind == wa::P_DIRECT && !pa.leaf {
                self.get(v);
                if pa.sext {
                    self.sx(pa.ty);
                }
            } else if pa.kind == wa::P_DIRECT {
                self.get(v);
                self.load_op(pa.ty, 0);
            } else if pa.kind == wa::P_I128 && !pa.leaf {
                self.mword(v, 0);
                self.mword(v, 1);
            } else if pa.kind == wa::P_I128 {
                self.get(v);
                self.load_op(T_I64, 0);
                self.get(v);
                self.load_op(T_I64, 8);
            } else if pa.kind == wa::P_REF {
                if refs[k as usize] != NONE {
                    self.c.local(w::LOCAL_GET, self.fp);
                    self.c.i32_const(refs[k as usize] as i32);
                    self.c.op(w::I32_ADD);
                } else {
                    self.get(v);
                }
            } else if pa.kind == wa::P_V128 {
                self.vget(v);
            }
        }
        if self.cs.variadic {
            if self.fp == NONE {
                self.c.i32_const(0);
            } else {
                self.c.local(w::LOCAL_GET, self.fp);
                if vbuf != 0 {
                    self.c.i32_const(vbuf as i32);
                    self.c.op(w::I32_ADD);
                }
            }
        }
        if tpl.len() != 0 {
            if !self.intrinsic_call(t, tpl) {
                return false;
            }
        } else if can_tail {
            if t.op == O_CALL {
                wa::encode(&self.cs, &mut self.enc);
                let ty = self.obj().type_index(&self.enc);
                let k = self.osym_of(t.a);
                self.epilogue();
                self.return_call_sym(k, ty);
            } else {
                wa::encode(&self.cs, &mut self.enc);
                let ty = self.obj().type_index(&self.enc);
                self.get(t.a);
                if self.table_sym == NONE {
                    self.table_sym = self.obj().sym("__indirect_function_table", wo::K_TABLE);
                    self.obj().syms.index_mut(self.table_sym as usize).flags = wo::F_UNDEFINED | wo::F_NO_STRIP;
                }
                self.epilogue();
                self.obj().tail_call = true;
                self.c.op(w::RETURN_CALL_INDIRECT);
                self.reloc(w::R_TYPE_INDEX_LEB, ty, 0);
                self.c.uleb5(ty);
                self.reloc(w::R_TABLE_NUMBER_LEB, self.table_sym, 0);
                self.c.uleb5(0);
            }
            self.tail_ret = blk.start + blk.len - 1;
            self.tail_end = self.c.len();
            return true;
        } else if t.op == O_CALL {
            wa::encode(&self.cs, &mut self.enc);
            let ty = self.obj().type_index(&self.enc);
            let k = self.osym_of(t.a);
            self.call_sym(k, ty);
        } else {
            wa::encode(&self.cs, &mut self.enc);
            let ty = self.obj().type_index(&self.enc);
            self.get(t.a);
            if self.table_sym == NONE {
                self.table_sym = self.obj().sym("__indirect_function_table", wo::K_TABLE);
                self.obj().syms.index_mut(self.table_sym as usize).flags = wo::F_UNDEFINED | wo::F_NO_STRIP;
            }
            self.c.op(w::CALL_INDIRECT);
            self.reloc(w::R_TYPE_INDEX_LEB, ty, 0);
            self.c.uleb5(ty);
            self.reloc(w::R_TABLE_NUMBER_LEB, self.table_sym, 0);
            self.c.uleb5(0);
        }
        // The result. A narrow one comes extended (the C ABI's `zeroext` and `signext`, `ret`): a signed one
        // back to its bits zero-extended.
        let r = self.cs.ret;
        if r.kind == wa::P_DIRECT && !r.leaf {
            if r.sext {
                self.canon(r.ty);
            }
            self.put(i);
        } else if r.kind == wa::P_DIRECT {
            let tv = self.tmp(wa::wtype(r.ty));
            self.c.local(w::LOCAL_SET, tv);
            self.get(b.pool[(t.c + np) as usize]);
            self.c.local(w::LOCAL_GET, tv);
            self.store_op(r.ty, 0);
        } else if r.kind == wa::P_MULTI && !r.leaf {
            if self.home[i as usize] == NONE {
                self.c.op(w::DROP);
                self.c.op(w::DROP);
            } else {
                let hi = self.tmp(w::I64);
                let lo = self.tmp(w::I64);
                self.c.local(w::LOCAL_SET, hi);
                self.c.local(w::LOCAL_SET, lo);
                let h = self.mhome(i);
                self.c.local(w::LOCAL_GET, self.fp);
                self.c.local(w::LOCAL_GET, lo);
                self.store_op(T_I64, h);
                self.c.local(w::LOCAL_GET, self.fp);
                self.c.local(w::LOCAL_GET, hi);
                self.store_op(T_I64, h + 8);
            }
        } else if r.kind == wa::P_MULTI {
            let n = self.cs.mret_n as usize;
            let mut tvs: [u32; 4] = [0; 4];
            let mut k = n;
            while k > 0 {
                k -= 1;
                tvs[k] = self.tmp(wa::wtype(self.cs.mret_ty[k]));
                self.c.local(w::LOCAL_SET, tvs[k]);
            }
            let al = b.pool[(rt & ~AGG) as usize + 1];
            let dst = b.pool[(t.c + np) as usize];
            if n == 1 {
                self.get(dst);
                self.c.local(w::LOCAL_GET, tvs[0]);
                self.store_al(self.cs.mret_ty[0], self.cs.mret_off[0], al);
            } else {
                let da = self.tmp(w::I32);
                self.get(dst);
                self.c.local(w::LOCAL_SET, da);
                for q in 0..n {
                    self.c.local(w::LOCAL_GET, da);
                    self.c.local(w::LOCAL_GET, tvs[q]);
                    self.store_al(self.cs.mret_ty[q], self.cs.mret_off[q], al);
                }
            }
        } else if r.kind == wa::P_V128 && !self.mem_x(i) {
            self.put(i);
        } else if r.kind == wa::P_V128 {
            let tv = self.tmp(w::V128);
            self.c.local(w::LOCAL_SET, tv);
            let h = self.mhome(i);
            self.c.local(w::LOCAL_GET, self.fp);
            self.c.local(w::LOCAL_GET, tv);
            self.c.simd(w::V128_STORE);
            self.c.memarg(4, h);
        }
        return true;
    }
}

// Whether intrinsic template `tpl` reads argument `k` (a line `local.get k`).
const fn reads_arg(tpl: str, k: u32) bool {
    let mut it = tpl.split("\n");
    loop {
        let l = switch it.next() {
            Some(x) => x,
            None => {
                return false;
            },
        };
        if l.starts_with("local.get ") && l.slice(10, l.len()).parse_i64().unwrap_or(-1) == k as i64 {
            return true;
        }
    }
}

// ---- Data ----

extend Gen {
    /// Define package data symbol `s` as a segment of the object.
    pub(package) fn data(self: &mut Self, s: u32, local: bool) bool {
        let p = self.p();
        let ps = p.syms[s as usize];
        let d = p.data[ps.def as usize];
        let mut zero = d.nrelocs == 0;
        for j in 0..d.nbytes {
            zero = zero && p.bytes[(d.bytes + j) as usize] == 0;
        }
        let nm = p.spell(ps.name);
        // Thread-locals are plain data: no threads.
        let name = if ps.sect != NONE {
            String::from_str(p.spell(ps.sect))
        } else if zero && !d.readonly {
            format(".bss.{}", nm)
        } else if d.readonly && d.nrelocs == 0 {
            format(".rodata.{}", nm)
        } else {
            format(".data.{}", nm)
        };
        let mut g = wo::WSeg {
            name: name,
            align_log2: d.align_log2,
            bytes: Vector::<u8>::with_capacity(d.size as usize),
            rels: Vector::<wo::WRel>::new(),
            retain: ps.used && !ps.no_retain,
        };
        let bs = p.data_bytes(&d);
        g.bytes.extend_from_slice(bs);
        ob::pad(&mut g.bytes, d.size);
        for j in 0..d.nrelocs {
            let r = p.relocs[(d.relocs + j) as usize];
            let k = self.pkg_osym(r.sym);
            if p.syms[r.sym as usize].kind == SK_FUNC {
                if r.addend != 0 {
                    return self.refuse("an offset into a function's address");
                }
                self.fn_type_known(r.sym, k);
                if self.err.len() != 0 {
                    return false;
                }
                g.rels.push(wo::WRel { kind: w::R_TABLE_INDEX_I32, off: r.offset, sym: k, addend: 0 });
            } else {
                g.rels.push(wo::WRel { kind: w::R_MEMORY_ADDR_I32, off: r.offset, sym: k, addend: r.addend as i32 });
            }
        }
        let k = self.pkg_osym(s);
        let o = self.obj();
        if o.syms[k as usize].def != wo::NONE {
            return self.refuse("data defined twice in one object");
        }
        // A copy of data no unit owns: as `ob::copy_flags` makes it.
        let mut fl = if local && (p.split & ob::SPLIT_DATA) != 0 {
            wo::F_WEAK | wo::F_HIDDEN
        } else if ps.linkage == SL_GLOBAL && !local {
            wo::F_HIDDEN
        } else {
            wo::F_LOCAL
        };
        if ps.used && !ps.no_retain {
            fl |= wo::F_NO_STRIP;
        }
        o.define_data(k, fl, g);
        return true;
    }
}

// ---- Vectors ----
//
// Vectors live in frame memory and their operations are lane loops (no simd128): an integer lane computes
// in an i64 local (loaded extended by its sign; the bit operations take it zero-extended) and stores its
// low bits, a float lane computes in a local of its type. The semantics are the evaluator's
// (`lir::eval`), as `a64gen`'s lane code follows them: a float min or max keeps one operand's bits, a
// float to integer conversion saturates unless unchecked, a failing lane panics with the lowest such
// lane.

extend Gen {
    // Instruction `i`'s home (a vector result).
    fn vdef(self: &mut Self, i: u32) u32 {
        let h = self.home[i as usize];
        if h == NONE {
            let _ = self.refuse("internal: a vector result without a home");
            return 0;
        }
        return h;
    }

    // Push lane `k` of memory value `v` (lanes of `lt`): an integer extended to i64 (signed `sg`), a float
    // as itself, or with `raw` a float's bits zero-extended to i64.
    fn ld_lane(self: &mut Self, v: Value, k: u32, lt: u8, sg: bool, raw: bool) {
        let eb = type_bytes(lt, 4);
        let off = self.mhome(v) + k * eb;
        self.c.local(w::LOCAL_GET, self.fp);
        self.lane_load(lt, sg, raw, off);
    }

    // The load of a lane of `lt` at offset `off` of the address on the stack (`ld_lane`'s kinds).
    fn lane_load(self: &mut Self, lt: u8, sg: bool, raw: bool, off: u32) {
        let eb = type_bytes(lt, 4);
        let al = log2u(eb);
        let op = if is_float(lt) && !raw {
            ast::pick(lt == T_F64, w::F64_LOAD, w::F32_LOAD)
        } else if eb == 1 {
            ast::pick(sg, w::I64_LOAD8_S, w::I64_LOAD8_U)
        } else if eb == 2 {
            ast::pick(sg, w::I64_LOAD16_S, w::I64_LOAD16_U)
        } else if eb == 4 {
            ast::pick(sg, w::I64_LOAD32_S, w::I64_LOAD32_U)
        } else {
            w::I64_LOAD
        };
        self.c.op(op);
        self.c.memarg(al, off);
    }

    fn ld_lane_to(self: &mut Self, l: u32, v: Value, k: u32, lt: u8, sg: bool, raw: bool) {
        self.ld_lane(v, k, lt, sg, raw);
        self.c.local(w::LOCAL_SET, l);
    }

    // Store local `l` (an i64 for an integer lane or with `raw`, else the float) as lane `k` of the vector
    // at frame offset `d`.
    fn st_lane(self: &mut Self, l: u32, d: u32, k: u32, lt: u8, raw: bool) {
        self.c.local(w::LOCAL_GET, self.fp);
        self.c.local(w::LOCAL_GET, l);
        self.lane_store(lt, raw, d + k * type_bytes(lt, 4));
    }

    // The store of the value on the stack as a lane of `lt` at offset `off` of the address under it.
    fn lane_store(self: &mut Self, lt: u8, raw: bool, off: u32) {
        let eb = type_bytes(lt, 4);
        let op = if is_float(lt) && !raw {
            ast::pick(lt == T_F64, w::F64_STORE, w::F32_STORE)
        } else if eb == 1 {
            w::I64_STORE8
        } else if eb == 2 {
            w::I64_STORE16
        } else if eb == 4 {
            w::I64_STORE32
        } else {
            w::I64_STORE
        };
        self.c.op(op);
        self.c.memarg(log2u(eb), off);
    }

    // Push scalar `v` as an i64 (zero-extended).
    fn get64(self: &mut Self, v: Value) {
        self.get(v);
        if wa::wtype(self.vt(v)) == w::I32 {
            self.c.op(w::I64_EXTEND_I32_U);
        }
    }

    fn vector(self: &mut Self, i: u32, t: Inst) bool {
        let op = t.op;
        if self.simd && op != O_VOP && self.vform(t) {
            return self.vinst(i, t);
        }
        if op == O_VOP {
            if self.simd && self.vop_form(t) {
                return self.vop_reg(i, t);
            }
            return self.refuse("an unlowered vector operation");
        }
        if op == O_SPLAT {
            // The scalar in a local, stored to each lane.
            let lt = lane_type(t.ty);
            let d = self.vdef(i);
            let l = if is_float(lt) {
                self.get(t.a);
                self.tmp(ast::pick(lt == T_F64, w::F64, w::F32))
            } else {
                self.get64(t.a);
                self.tmp(w::I64)
            };
            self.c.local(w::LOCAL_SET, l);
            for k in 0..lanes(t.ty) {
                self.st_lane(l, d, k, lt, false);
            }
            return true;
        }
        if op >= O_ADD && op <= O_NOT || op >= O_FADD && op <= O_FNEG || op == O_FSQRT {
            self.vec_arith(i, t);
            return true;
        }
        if op == O_MULHS || op == O_MULHU {
            self.vec_mulh(i, t);
            return true;
        }
        if op == O_VCMP {
            self.vcmp(i, t);
            return true;
        }
        if op == O_VINSERT {
            // The vector's lanes copied, then the scalar as lane `t.aux`.
            let lt = lane_type(t.ty);
            let d = self.vdef(i);
            let x = self.tmp(w::I64);
            for k in 0..lanes(t.ty) {
                self.ld_lane(t.a, k, lt, false, true);
                self.c.local(w::LOCAL_SET, x);
                self.st_lane(x, d, k, lt, true);
            }
            let l = if is_float(lt) {
                self.get(t.b);
                self.tmp(ast::pick(lt == T_F64, w::F64, w::F32))
            } else {
                self.get64(t.b);
                x
            };
            self.c.local(w::LOCAL_SET, l);
            self.st_lane(l, d, t.aux, lt, false);
            return true;
        }
        if op == O_VZIPLO || op == O_VZIPHI {
            // Lane 2k is lane h + k of `a`, lane 2k + 1 that of `b` (h: 0, or half the lanes).
            let lt = lane_type(t.ty);
            let n = lanes(t.ty);
            let h = if op == O_VZIPHI {
                n / 2
            } else {
                0
            };
            let d = self.vdef(i);
            let x = self.tmp(w::I64);
            for k in 0..n / 2 {
                self.ld_lane(t.a, h + k, lt, false, true);
                self.c.local(w::LOCAL_SET, x);
                self.st_lane(x, d, 2 * k, lt, true);
                self.ld_lane(t.b, h + k, lt, false, true);
                self.c.local(w::LOCAL_SET, x);
                self.st_lane(x, d, 2 * k + 1, lt, true);
            }
            return true;
        }
        if op == O_VMULW {
            // Lane k the product of lanes `h + k` of `a` and `b` extended.
            let lt = lane_type(t.ty);
            let nl = lane_type(self.vt(t.a));
            let sg = (t.aux & MULW_SIGNED) != 0;
            let n = lanes(t.ty);
            let h = ast::pick((t.aux & MULW_HIGH) != 0, n, 0u32);
            let d = self.vdef(i);
            let x = self.tmp(w::I64);
            for k in 0..n {
                self.ld_lane(t.a, h + k, nl, sg, false);
                self.ld_lane(t.b, h + k, nl, sg, false);
                self.c.op(w::I64_MUL);
                self.c.local(w::LOCAL_SET, x);
                self.st_lane(x, d, k, lt, false);
            }
            return true;
        }
        if op == O_VDOT {
            // Lane k of `a` plus the products of lanes `k * g` to `k * g + g - 1` of `b` and `c`.
            let lt = lane_type(t.ty);
            let nl = lane_type(self.vt(t.b));
            let sg = (t.aux & DOT_SIGNED) != 0;
            let n = lanes(t.ty);
            let g = lanes(self.vt(t.b)) / n;
            let d = self.vdef(i);
            let x = self.tmp(w::I64);
            for k in 0..n {
                self.ld_lane(t.a, k, lt, false, false);
                for j in 0..g {
                    self.ld_lane(t.b, k * g + j, nl, sg, false);
                    self.ld_lane(t.c, k * g + j, nl, sg, false);
                    self.c.op(w::I64_MUL);
                    self.c.op(w::I64_ADD);
                }
                self.c.local(w::LOCAL_SET, x);
                self.st_lane(x, d, k, lt, false);
            }
            return true;
        }
        if op == O_VSUMW {
            // Lane k of `a` plus lanes `k * g` to `k * g + g - 1` of `b` zero-extended.
            let lt = lane_type(t.ty);
            let nl = lane_type(self.vt(t.b));
            let n = lanes(t.ty);
            let g = lanes(self.vt(t.b)) / n;
            let d = self.vdef(i);
            let x = self.tmp(w::I64);
            let zero = zero_vec(self.b(), t.a);
            for k in 0..n {
                if zero {
                    self.c.i64_const(0);
                } else {
                    self.ld_lane(t.a, k, lt, false, false);
                }
                for j in 0..g {
                    self.ld_lane(t.b, k * g + j, nl, false, false);
                    self.c.op(w::I64_ADD);
                }
                self.c.local(w::LOCAL_SET, x);
                self.st_lane(x, d, k, lt, false);
            }
            return true;
        }
        if op == O_VUNZIP {
            // Lane k is lane 2k (2k + 1 for the odd lanes) of `a ++ b`.
            let lt = lane_type(t.ty);
            let n = lanes(t.ty);
            let d = self.vdef(i);
            let x = self.tmp(w::I64);
            for k in 0..n {
                let j = 2 * k + t.aux as u32;
                if j < n {
                    self.ld_lane(t.a, j, lt, false, true);
                } else {
                    self.ld_lane(t.b, j - n, lt, false, true);
                }
                self.c.local(w::LOCAL_SET, x);
                self.st_lane(x, d, k, lt, true);
            }
            return true;
        }
        if op == O_VSEL {
            // Per lane `c ^ ((b ^ c) & mask)` on the lanes' bits.
            let lt = lane_type(t.ty);
            let d = self.vdef(i);
            let x = self.tmp(w::I64);
            for k in 0..lanes(t.ty) {
                self.ld_lane(t.b, k, lt, false, true);
                self.ld_lane(t.c, k, lt, false, true);
                self.c.op(w::I64_XOR);
                self.ld_lane(t.a, k, lt, false, true);
                self.c.op(w::I64_AND);
                self.ld_lane(t.c, k, lt, false, true);
                self.c.op(w::I64_XOR);
                self.c.local(w::LOCAL_SET, x);
                self.st_lane(x, d, k, lt, true);
            }
            return true;
        }
        return self.refuse("a vector instruction the verifier rejects");
    }

    // Lane-wise comparison `t` into mask `i`, lane by lane: the comparison's 0 or 1 negated to the lane's
    // mask.
    fn vcmp(self: &mut Self, i: u32, t: Inst) {
        let vt = self.vt(t.a);
        let lt = lane_type(vt);
        let ml = lane_type(mask_type(vt));
        let c = t.aux;
        let d = self.vdef(i);
        let x = self.tmp(w::I64);
        let fd = ast::pick(lt == T_F64, w::F64_EQ - w::F32_EQ, 0);
        let fo = fcmp_op(c);
        let sg = c >= C_SLT && c <= C_SGE;
        for k in 0..lanes(vt) {
            self.c.i64_const(0);
            if is_float(lt) {
                self.ld_lane(t.a, k, lt, false, false);
                self.ld_lane(t.b, k, lt, false, false);
                self.c.op(fo + fd);
            } else {
                self.ld_lane(t.a, k, lt, sg, false);
                self.ld_lane(t.b, k, lt, sg, false);
                self.c.op(CMP_OPS[c as usize] + (w::I64_EQ - w::I32_EQ));
            }
            self.c.op(w::I64_EXTEND_I32_U);
            self.c.op(w::I64_SUB);
            self.c.local(w::LOCAL_SET, x);
            self.st_lane(x, d, k, ml, false);
        }
    }

    // Vector arithmetic: O_ADD .. O_NOT, O_FADD .. O_FNEG and O_FSQRT, lane by lane.
    fn vec_arith(self: &mut Self, i: u32, t: Inst) {
        let op = t.op;
        let lt = lane_type(t.ty);
        let n = lanes(t.ty);
        let d = self.vdef(i);
        if is_float(lt) {
            let ft = ast::pick(lt == T_F64, w::F64, w::F32);
            let fd = ast::pick(lt == T_F64, w::F64_ADD - w::F32_ADD, 0);
            let fa = self.tmp(ft);
            for k in 0..n {
                self.ld_lane(t.a, k, lt, false, false);
                if op == O_FNEG {
                    self.c.op(ast::pick(lt == T_F64, w::F64_NEG, w::F32_NEG));
                } else if op == O_FSQRT {
                    self.c.op(ast::pick(lt == T_F64, w::F64_SQRT, w::F32_SQRT));
                } else {
                    self.ld_lane(t.b, k, lt, false, false);
                    self.c.op(w::F32_ADD + (op - O_FADD) + fd);
                }
                self.c.local(w::LOCAL_SET, fa);
                self.st_lane(fa, d, k, lt, false);
            }
            return;
        }
        let sg = op == O_ASHR || op == O_SDIV || op == O_SREM;
        let x = self.tmp(w::I64);
        for k in 0..n {
            if op == O_NEG {
                self.c.i64_const(0);
                self.ld_lane(t.a, k, lt, false, false);
                self.c.op(w::I64_SUB);
            } else if op == O_NOT {
                self.ld_lane(t.a, k, lt, false, false);
                self.c.i64_const(-1);
                self.c.op(w::I64_XOR);
            } else {
                self.ld_lane(t.a, k, lt, sg, false);
                self.ld_lane(t.b, k, lt, sg && op != O_ASHR, false);
                self.c.op(INT_OPS[(op - O_ADD) as usize] + (w::I64_ADD - w::I32_ADD));
            }
            self.c.local(w::LOCAL_SET, x);
            self.st_lane(x, d, k, lt, false);
        }
    }
}

// ---- SIMD128 ----
//
// With simd128 (`simd`) a vector of 4, 8 or 16 bytes (`vfit`) computes in the low bytes of v128 values,
// whatever the bytes past it hold: an instruction with a SIMD128 form (`vform`) reads its vector operands
// from their v128 locals or their homes (`vget`; a home holds 16 bytes) and writes its result to its local
// or home (`vpre`, `vpost`); a conversion to or from a 32-byte vector reads or writes that vector's home.
// The lane loops above compute the other instructions, whose vectors `vec_homes` keeps in memory. The
// semantics are the lane loops': a float to integer conversion saturates (NaN to 0), a shift's count past
// the lane width is undefined.

// Per lane size (1, 2, 4, 8 bytes), the SIMD128 codes of the integer lanes (NOP: none). A shift's arithmetic
// form follows it, then its logical one; an extraction is the unsigned one.
const NOP: u32 = 0xFFFF;
const V_ADD: [u32; 4] = [0x6E, 0x8E, 0xAE, 0xCE];
const V_SUB: [u32; 4] = [0x71, 0x91, 0xB1, 0xD1];
const V_MUL: [u32; 4] = [NOP, 0x95, 0xB5, 0xD5];
const V_NEG: [u32; 4] = [0x61, 0x81, 0xA1, 0xC1];
const V_SHL: [u32; 4] = [0x6B, 0x8B, 0xAB, 0xCB];
const V_SPLAT: [u32; 4] = [0x0F, 0x10, 0x11, 0x12];
const V_EXTRACT: [u32; 4] = [0x16, 0x19, 0x1B, 0x1D];
const V_REPLACE: [u32; 4] = [0x17, 0x1A, 0x1C, 0x1E];
const V_EQ: [u32; 4] = [0x23, 0x2D, 0x37, 0xD6];
// Per narrow lane size (1, 2, 4 bytes): the products of the low lanes in lanes of twice the size, signed
// (+1: the high lanes; +2: unsigned); the low lanes extended to twice their size, signed (+1: the high
// lanes; +2: unsigned).
const V_EXTMUL: [u32; 3] = [0x9C, 0xBC, 0xDC];
// `i32x4.dot_i16x8_s`.
const V_DOT_I16: u32 = 0xBA;
// Relaxed SIMD's `i8x16.relaxed_swizzle`, and `i8x16.relaxed_laneselect` (then the 2-, 4- and 8-byte
// lanes').
const V_RELAXED_SWIZZLE: u32 = 0x100;
const V_LANESELECT: u32 = 0x109;
const V_EXTEND: [u32; 3] = [0x87, 0xA7, 0xC7];
// Per integer condition (C_EQ .. C_UGE), its comparison's offset from the lanes' `eq`: 1, 2 and 4-byte lanes
// (eq, ne, lt_s, lt_u, gt_s, gt_u, le_s, le_u, ge_s, ge_u), 8-byte lanes (eq, ne, lt_s, gt_s, le_s, ge_s).
const V_CMP: [u32; 10] = [0, 1, 2, 6, 4, 8, 3, 7, 5, 9];
const V_CMP64: [u32; 6] = [0, 1, 2, 4, 3, 5];

// The lane operations of `lane_op`.
const VL_SPLAT: u8 = 0;
const VL_EXTRACT: u8 = 1;
const VL_REPLACE: u8 = 2;

// Whether `t` is a vector of 4, 8 or 16 bytes: one a v128 value holds.
const fn vfit(t: u8) bool {
    let n = type_bytes(t, 4);
    return is_vec(t) && (n == 4 || n == 8 || n == 16);
}

// log2 of the bytes of scalar type `t`.
const fn size_log(t: u8) u32 {
    return log2u(type_bytes(t, 4));
}

extend Gen {
    // `vreg`: per value index, whether it is a vector in a v128 local (`vfit`): with simd128, one no
    // instruction defines or reads in memory. An instruction with a SIMD128 form (`vform`, `vop_form`), a
    // load, a store, a select, a bitcast of a vector to or from one of its size, a lane's extraction, a
    // call or a return that passes it as a v128, and an edge take either; an edge's argument and its
    // parameter live alike.
    fn vec_homes(self: &mut Self) {
        let b = self.b();
        let n = self.lv.end.len();
        let ni = b.insts.len();
        self.vreg.truncate(0);
        for x in 0..n {
            self.vreg.push(self.simd && vfit(self.xty(x as u32)));
        }
        if !self.simd {
            return;
        }
        let e0 = ni + b.blocks[0].param_start as usize;
        for k in 0..b.pool[b.sig as usize] as usize {
            if self.me.params[k].kind != wa::P_V128 {
                self.vreg[e0 + k] = false;
            }
        }
        for i in 0..ni {
            let t = b.insts[i];
            let op = t.op;
            if op == O_JMP || op == O_BR || op == O_SWITCH || op == O_LOAD || op == O_STORE || op == O_WCONST || op == O_VEXTRACT {
                continue;
            }
            if op == O_SELECT || op == O_BITCAST {
                if op == O_SELECT && vfit(t.ty) || op == O_BITCAST && self.cast_fits(t) {
                    continue;
                }
            } else if op == O_RET {
                if self.me.ret.kind == wa::P_V128 {
                    continue;
                }
            } else if op == O_CALL || op == O_CALLIND {
                self.call_homes(i as u32, t);
                continue;
            } else if op == O_VOP && self.vop_form(t) || (is_vec(t.ty) || op == O_VCMP) && op != O_VOP && op != O_VAARG && self.vform(
                t,
            ) {
                continue;
            }
            self.vreg[i] = false;
            lv::each_use(b, t, &mut self.uses);
            for k in 0..self.uses.len() {
                let x = self.vx(self.uses[k]);
                if x != NONE {
                    self.vreg[x as usize] = false;
                }
            }
        }
        // Each round unmarks a value or ends: at most n + 1 rounds.
        for _ in 0..n + 1 {
            let mut changed = false;
            for k in 0..b.blocks.len() {
                let bk = b.blocks[k];
                b.succ_edges(b.insts[(bk.start + bk.len - 1) as usize], &mut self.succ);
                for q in 0..self.succ.len() {
                    let e = self.succ[q];
                    let ps = ni as u32 + b.blocks[b.edge_target(e) as usize].param_start;
                    for j in 0..b.edge_nargs(e) {
                        let ax = self.vx(b.edge_arg(e, j));
                        if ax != NONE && self.vreg[ax as usize] != self.vreg[(ps + j) as usize] {
                            self.vreg[ax as usize] = false;
                            self.vreg[(ps + j) as usize] = false;
                            changed = true;
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }
    }

    // `vec_homes` of call `i`: a vector it passes or returns other than as a fixed v128 lives in memory.
    fn call_homes(self: &mut Self, i: u32, t: Inst) {
        let b = self.b();
        let tpl = if t.op == O_CALL {
            self.intrinsic(t.a)
        } else {
            ""
        };
        wa::classify(b, t.b, ast::pick(tpl.len() != 0, 16u32, self.vregs), &mut self.cs);
        if self.cs.ret.kind != wa::P_V128 {
            self.vreg[i as usize] = false;
        }
        let np = b.pool[t.b as usize];
        for k in 0..np {
            let x = self.vx(b.pool[(t.c + k) as usize]);
            if x != NONE && (k >= self.cs.nfixed || self.cs.params[k as usize].kind != wa::P_V128) {
                self.vreg[x as usize] = false;
            }
        }
        if t.op == O_CALLIND {
            let x = self.vx(t.a);
            if x != NONE {
                self.vreg[x as usize] = false;
            }
        }
    }

    // A SIMD128 instruction: the prefix and `code`.
    fn sop(self: &mut Self, code: u32) {
        self.c.simd(code);
        self.obj().simd = true;
        if code >= 0x100 {
            self.obj().relaxed_simd = true;
        }
    }

    // `v128.const` of the words `lo`, `hi`.
    fn vconst(self: &mut Self, lo: u64, hi: u64) {
        self.sop(w::V128_CONST);
        self.c.u64le(lo);
        self.c.u64le(hi);
    }

    // `i8x16.shuffle` of the two v128 values on the stack: result byte j is byte `idx[j]` of their 32 bytes.
    fn shuffle(self: &mut Self, idx: &[u8; 16]) {
        self.sop(w::I8X16_SHUFFLE);
        for j in 0..16usize {
            self.c.byte(idx[j]);
        }
    }

    // Push 16-byte value `v` as a v128: its local, or a load of its home.
    fn vget(self: &mut Self, v: Value) {
        if !self.mem_v(v) {
            self.get(v);
            return;
        }
        let h = self.mhome(v);
        self.c.local(w::LOCAL_GET, self.fp);
        self.sop(w::V128_LOAD);
        self.c.memarg(4, h);
    }

    // Push 16-byte value `v`, then a second operand for a shuffle that reads no lane of it: reuse `v`'s
    // own v128 local when it has one, else a single per-body dummy v128 local (wasm locals start as zero).
    fn vget_one(self: &mut Self, v: Value) {
        self.vget(v);
        let l = if !self.mem_v(v) {
            self.plain_local(v)
        } else {
            NONE
        };
        if l != NONE {
            self.c.local(w::LOCAL_GET, l);
            return;
        }
        if self.v128_dummy == NONE {
            self.v128_dummy = self.new_local(w::V128);
        }
        self.c.local(w::LOCAL_GET, self.v128_dummy);
    }

    // Before a 16-byte result of instruction `i` on the stack: its home's base, when it has one.
    fn vpre(self: &mut Self, i: u32) {
        if self.mem_x(i) && self.home[i as usize] != NONE {
            self.c.local(w::LOCAL_GET, self.fp);
        }
    }

    // Pop the 16-byte result of instruction `i` into its local or home (`vpre`).
    fn vpost(self: &mut Self, i: u32) {
        if !self.mem_x(i) {
            self.put(i);
        } else if self.home[i as usize] == NONE {
            self.c.op(w::DROP);
        } else {
            self.sop(w::V128_STORE);
            self.c.memarg(4, self.home[i as usize]);
        }
    }

    // The lane operation `kind` (VL_*) on lanes of `lt`; an extraction or a replacement takes its lane next.
    fn lane_op(self: &mut Self, kind: u8, lt: u8) {
        let code = if is_float(lt) {
            let f = ast::pick(lt == T_F64, 1u32, 0);
            if kind == VL_SPLAT {
                0x13 + f
            } else {
                0x1F + 2 * f + (kind - VL_EXTRACT) as u32
            }
        } else {
            let k = size_log(lt) as usize;
            if kind == VL_SPLAT {
                V_SPLAT[k]
            } else if kind == VL_EXTRACT {
                V_EXTRACT[k]
            } else {
                V_REPLACE[k]
            }
        };
        self.sop(code);
    }

    // Whether instruction `t` (not an O_VOP) has a SIMD128 form: its 16-byte vector operands and result may
    // live in v128 locals or in memory.
    const fn vform(self: &Self, t: Inst) bool {
        let op = t.op;
        if op >= O_SEXT && op <= O_UITOFP {
            return self.conv_form(t);
        }
        if op == O_VCMP {
            return vfit(self.vt(t.a));
        }
        if !vfit(t.ty) {
            return false;
        }
        if op == O_ADD || op == O_SUB || op == O_MUL || op >= O_AND && op <= O_XOR || op == O_NEG || op == O_NOT || op == O_VSUMW {
            return true;
        }
        if op == O_VMULW {
            return vfit(self.vt(t.a));
        }
        if op == O_VDOT {
            let eb = type_bytes(lane_type(self.vt(t.b)), 8);
            return type_bytes(lane_type(t.ty), 8) == 4 && (eb == 1 || eb == 2 && (t.aux & DOT_SIGNED) != 0);
        }
        if op == O_SHL || op == O_LSHR || op == O_ASHR {
            return self.uniform(t.b);
        }
        if op == O_MULHS || op == O_MULHU {
            return lane_type(t.ty) != T_I64;
        }
        return op >= O_FADD && op <= O_FNEG || op == O_FSQRT || op == O_SPLAT || op == O_VSEL || op == O_VINSERT || op == O_VZIPLO || op == O_VZIPHI || op == O_VUNZIP;
    }

    // Whether vector `v` holds one value in every lane: a splat, or a wide constant whose lanes repeat.
    const fn uniform(self: &Self, v: Value) bool {
        if (v & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let b = self.b();
        let t = b.insts[v as usize];
        if t.op == O_SPLAT {
            return true;
        }
        if t.op != O_WCONST || t.b != 2 || b.words[t.a as usize] != b.words[t.a as usize + 1] {
            return false;
        }
        let lb = type_bits(lane_type(t.ty), 4) as u64;
        let x = b.words[t.a as usize];
        return lb == 64 || (x >> lb | x << 64 - lb) == x;
    }

    // Push the i32 count of a shift by uniform vector `v` (lanes of `lt`): its lane 0.
    fn shift_count(self: &mut Self, v: Value, lt: u8) {
        let t = self.b().insts[v as usize];
        if t.op == O_WCONST {
            self.c.i32_const((self.b().words[t.a as usize] & 0x3F) as i32);
            return;
        }
        self.vget(v);
        self.lane_op(VL_EXTRACT, lt);
        self.c.byte(0);
        if lt == T_I64 {
            self.c.op(w::I32_WRAP_I64);
        }
    }

    // Instruction `i` (`vform`) in SIMD128.
    fn vinst(self: &mut Self, i: u32, t: Inst) bool {
        let op = t.op;
        if op >= O_SEXT && op <= O_UITOFP {
            self.vconv(i, t);
            return true;
        }
        self.vpre(i);
        self.vpush(i, t);
        self.vpost(i);
        return true;
    }

    // Instruction `i` (`vform`, not a conversion) onto the stack.
    fn vpush(self: &mut Self, i: u32, t: Inst) {
        let op = t.op;
        let lt = lane_type(t.ty);
        let k = size_log(lt) as usize;
        let mut idx: [u8; 16] = [0; 16];
        if op == O_VCMP {
            self.vcmp_reg(t);
        } else if op == O_SPLAT {
            self.get(t.a);
            self.lane_op(VL_SPLAT, lt);
        } else if op == O_VINSERT {
            self.vget(t.a);
            self.get(t.b);
            self.lane_op(VL_REPLACE, lt);
            self.c.byte(t.aux as u8);
        } else if op == O_VSEL {
            self.vget(t.b);
            self.vget(t.c);
            self.vget(t.a);
            // Of a lane mask (each lane all ones or 0) relaxed SIMD's lane select takes either bit of a
            // lane: the bit select's result.
            let mt = self.vt(t.a);
            if self.p().cpu_of(self.b()).relaxed && is_int(lane_type(mt)) && lane_mask(self.b(), t.a, lv::MASK_DEPTH) {
                self.sop(V_LANESELECT + type_bytes(lane_type(mt), 4).trailing_zeros() as u32);
            } else {
                self.sop(0x52);
            }
        } else if op == O_VZIPLO || op == O_VZIPHI || op == O_VUNZIP {
            // Lane j of a zip is lane j / 2 (plus half the lanes for the high halves) of `a` (j even) or `b`;
            // of an unzip lane 2j + aux of `a ++ b`. `b`'s lanes start at byte 16.
            let eb = type_bytes(lt, 4);
            let n = lanes(t.ty);
            let nr = 16 / eb;
            let h = ast::pick(op == O_VZIPHI, n / 2, 0);
            for j in 0..16u32 {
                let ln = j / eb;
                let s2 = 2 * ln + t.aux as u32;
                let src = if op != O_VUNZIP {
                    (ln & 1) * nr + h + ln / 2
                } else if s2 < n {
                    s2
                } else {
                    ast::pick(s2 < 2 * n, nr + s2 - n, 0)
                };
                idx[j as usize] = (src * eb + j % eb) as u8;
            }
            self.vget(t.a);
            self.vget(t.b);
            self.shuffle(&idx);
        } else if op == O_VSUMW && zero_vec(self.b(), t.a) {
            // A zero accumulator, which the sum does not read: the sums alone.
            self.vsum_pairs(t.b, lane_type(self.vt(t.b)), lt);
        } else if op == O_VSUMW {
            self.vget(t.a);
            self.vsum_pairs(t.b, lane_type(self.vt(t.b)), lt);
            self.sop(V_ADD[k]);
        } else if op == O_VDOT {
            let eb = type_bytes(lane_type(self.vt(t.b)), 4);
            let sg = (t.aux & DOT_SIGNED) != 0;
            let zero = zero_vec(self.b(), t.a);
            if eb == 2 {
                // `i32x4.dot_i16x8_s` of the operands, plus the accumulator.
                if !zero {
                    self.vget(t.a);
                }
                self.vget(t.b);
                self.vget(t.c);
                self.sop(V_DOT_I16);
                if !zero {
                    self.sop(V_ADD[k]);
                }
            } else {
                let (cb, kb) = const_byte_vec(self.b(), t.b);
                let (cc, kc) = const_byte_vec(self.b(), t.c);
                let b_i7 = cb && kb <= 127;
                let c_i7 = cc && kc <= 127;
                if sg && self.p().cpu_of(self.b()).relaxed && (b_i7 || c_i7) {
                    // `i32x4.relaxed_dot_i8x16_i7x16_add_s(signed_data, i7_const, acc)`.
                    let (sv, kv) = if c_i7 {
                        (t.b, t.c)
                    } else {
                        (t.c, t.b)
                    };
                    self.vget(sv);
                    self.vget(kv);
                    self.vget(t.a);
                    self.sop(0x113);
                } else if cb && kb == 1 || cc && kc == 1 {
                    let xv = if cb && kb == 1 {
                        t.c
                    } else {
                        t.b
                    };
                    if !zero {
                        self.vget(t.a);
                    }
                    self.vget(xv);
                    self.sop(ast::pick(sg, 0x7Cu32, 0x7D));
                    self.sop(ast::pick(sg, 0x7Eu32, 0x7F));
                    if !zero {
                        self.sop(V_ADD[k]);
                    }
                } else {
                    // General 1-byte dot product: `extmul_low`/`high` -> `extadd_pairwise` -> shuffle+add.
                    let u = ast::pick(!sg, 2u32, 0);
                    let pa = ast::pick(sg, 0x7Eu32, 0x7F);
                    let lo = self.tmp(w::V128);
                    let hi = self.tmp(w::V128);
                    self.vget(t.b);
                    self.vget(t.c);
                    self.sop(V_EXTMUL[0] + u);
                    self.sop(pa);
                    self.c.local(w::LOCAL_SET, lo);
                    self.vget(t.b);
                    self.vget(t.c);
                    self.sop(V_EXTMUL[0] + u + 1);
                    self.sop(pa);
                    self.c.local(w::LOCAL_SET, hi);
                    if !zero {
                        self.vget(t.a);
                    }
                    let even: [u8; 16] = [0, 1, 2, 3, 8, 9, 10, 11, 16, 17, 18, 19, 24, 25, 26, 27];
                    let odd: [u8; 16] = [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31];
                    self.c.local(w::LOCAL_GET, lo);
                    self.c.local(w::LOCAL_GET, hi);
                    self.shuffle(&even);
                    self.c.local(w::LOCAL_GET, lo);
                    self.c.local(w::LOCAL_GET, hi);
                    self.shuffle(&odd);
                    self.sop(V_ADD[k]);
                    if !zero {
                        self.sop(V_ADD[k]);
                    }
                }
            }
        } else if op == O_VMULW {
            // `extmul` of the operands' low or high lanes, unsigned 2 past the signed form.
            self.vget(t.a);
            self.vget(t.b);
            self.sop(
                V_EXTMUL[k - 1] + ast::pick((t.aux & MULW_SIGNED) == 0, 2u32, 0) + ast::pick(
                    (t.aux & MULW_HIGH) != 0,
                    1u32,
                    0,
                ),
            );
        } else if op == O_MULHS || op == O_MULHU {
            // The double-width products of the low and high lanes, then each one's high half.
            let u = ast::pick(op == O_MULHU, 2u32, 0);
            let eb = 1u32 << k as u32;
            self.vget(t.a);
            self.vget(t.b);
            self.sop(V_EXTMUL[k] + u);
            self.vget(t.a);
            self.vget(t.b);
            self.sop(V_EXTMUL[k] + u + 1);
            for j in 0..16u32 {
                idx[j as usize] = (j / eb * 2 * eb + eb + j % eb) as u8;
            }
            self.shuffle(&idx);
        } else if op >= O_FADD && op <= O_FNEG || op == O_FSQRT {
            let f = lt == T_F64;
            let swap = (op == O_FADD || op == O_FMUL) && self.swap_reads(t.a, t.b);
            self.vget(ast::pick(swap, t.b, t.a));
            if op == O_FNEG {
                self.sop(ast::pick(f, 0xEDu32, 0xE1));
            } else if op == O_FSQRT {
                self.sop(ast::pick(f, 0xEFu32, 0xE3));
            } else {
                self.vget(ast::pick(swap, t.a, t.b));
                self.sop(ast::pick(f, 0xF0u32, 0xE4) + (op - O_FADD) as u32);
            }
        } else if op == O_NOT {
            self.vget(t.a);
            self.sop(0x4D);
        } else if op == O_NEG {
            self.vget(t.a);
            self.sop(V_NEG[k]);
        } else if op >= O_SHL && op <= O_ASHR {
            self.vget(t.a);
            self.shift_count(t.b, lt);
            self.sop(V_SHL[k] + ast::pick(op == O_SHL, 0, ast::pick(op == O_ASHR, 1u32, 2)));
        } else if op == O_MUL && k == 0 {
            // Bytes: the low bytes of the 16-bit products.
            self.vget(t.a);
            self.vget(t.b);
            self.sop(V_EXTMUL[0] + 2);
            self.vget(t.a);
            self.vget(t.b);
            self.sop(V_EXTMUL[0] + 3);
            for j in 0..16u32 {
                idx[j as usize] = (2 * j) as u8;
            }
            self.shuffle(&idx);
        } else {
            // A commutative operation reads the value the instruction before computed first: it stays on the
            // stack (`stack_values`).
            let swap = op != O_SUB && (t.b & (VPARAM | VFLAG)) == 0 && t.b + 1 == i;
            self.vget(ast::pick(swap, t.b, t.a));
            self.vget(ast::pick(swap, t.a, t.b));
            let code = if op == O_ADD {
                V_ADD[k]
            } else if op == O_SUB {
                V_SUB[k]
            } else if op == O_MUL {
                V_MUL[k]
            } else if op == O_AND {
                0x4Eu32
            } else if op == O_OR {
                0x50u32
            } else {
                0x51u32
            };
            self.sop(code);
        }
    }

    // The lane-wise comparison `t` of 16-byte vectors (`O_VCMP`): its mask on the stack. Unsigned 8-byte lanes
    // compare as signed with their sign bits flipped.
    fn vcmp_reg(self: &mut Self, t: Inst) {
        let lt = lane_type(self.vt(t.a));
        let c = t.aux;
        if is_float(lt) {
            self.vget(t.a);
            self.vget(t.b);
            let off = (fcmp_op(c) - w::F32_EQ) as u32;
            self.sop(ast::pick(lt == T_F64, 0x47u32, 0x41) + off);
            return;
        }
        let k = size_log(lt) as usize;
        if lt != T_I64 {
            self.vget(t.a);
            self.vget(t.b);
            self.sop(V_EQ[k] + V_CMP[c as usize]);
            return;
        }
        let un = c >= C_ULT;
        let sc = if un {
            c - 4
        } else {
            c
        };
        self.vget(t.a);
        if un {
            self.vconst(1u64 << 63, 1u64 << 63);
            self.sop(0x51);
        }
        self.vget(t.b);
        if un {
            self.vconst(1u64 << 63, 1u64 << 63);
            self.sop(0x51);
        }
        self.sop(V_EQ[3] + V_CMP64[sc as usize]);
    }

    // Push 16-byte integer vector `v` (lanes of `nl`) with its runs of adjacent lanes summed into lanes of
    // `lt`, zero-extended (`O_VSUMW`): each step doubles the lane width, at most three.
    fn vsum_pairs(self: &mut Self, v: Value, nl: u8, lt: u8) {
        self.vget(v);
        let mut eb = type_bytes(nl, 4);
        while eb < type_bytes(lt, 4) {
            if eb == 1 {
                self.sop(0x7D);
            } else if eb == 2 {
                self.sop(0x7F);
            } else {
                // Each 8-byte lane: its low 4 bytes plus its high 4.
                let x = self.tmp(w::V128);
                self.c.local(w::LOCAL_TEE, x);
                self.vconst(0xFFFFFFFF, 0xFFFFFFFF);
                self.sop(0x4E);
                self.c.local(w::LOCAL_GET, x);
                self.c.i32_const(32);
                self.sop(V_SHL[3] + 2);
                self.sop(V_ADD[3]);
            }
            eb *= 2;
        }
    }

    // Whether bitcast `t` has a SIMD128 form: between a vector that fits a v128 (`vfit`) and a vector or an
    // i128 of its size, or a scalar of its size (lane 0).
    const fn cast_fits(self: &Self, t: Inst) bool {
        let from = self.vt(t.a);
        let n = type_bytes(t.ty, 4);
        if n != type_bytes(from, 4) || !vfit(t.ty) && !vfit(from) {
            return false;
        }
        let other = ast::pick(vfit(t.ty), from, t.ty);
        return is_vec(other) || other == T_I128 || is_float(other) || other == T_I32 || other == T_I64;
    }

    const fn conv_form(self: &Self, t: Inst) bool {
        return conv_form_of(self.b(), t);
    }

    // Push vector `v` (lanes of `fl`, at most 16 bytes) as a v128 of its low lanes extended to `te` bytes
    // (signed `sg`): a vector of 8 bytes in memory takes the first step in its load (`i16x8.load8x8_s` ..);
    // each step doubles the lane width, at most three.
    fn vext_low(self: &mut Self, v: Value, fl: u8, sg: bool, te: u32) {
        let mut e = type_bytes(fl, 4);
        if !self.mem_v(v) || type_bytes(self.vt(v), 4) != 8 || e >= te {
            self.vget(v);
        } else {
            self.c.local(w::LOCAL_GET, self.fp);
            self.sop(1 + 2 * log2u(e) + ast::pick(sg, 0u32, 1));
            self.c.memarg(3, self.mhome(v));
            e *= 2;
        }
        while e < te {
            self.sop(V_EXTEND[log2u(e) as usize] + ast::pick(sg, 0u32, 2));
            e *= 2;
        }
    }

    // Conversion `t` (`conv_form`) into instruction `i`.
    fn vconv(self: &mut Self, i: u32, t: Inst) {
        let op = t.op;
        let st = self.vt(t.a);
        let fl = lane_type(st);
        let fb = type_bytes(st, 4);
        let tb = type_bytes(t.ty, 4);
        let fe = type_bytes(fl, 4);
        let te = type_bytes(lane_type(t.ty), 4);
        let sg = op == O_SEXT || op == O_SITOFP || op == O_FPTOSI;
        let mut idx: [u8; 16] = [0; 16];
        if tb == 32 {
            // A widening of 16 bytes: the low lanes' result, then the high lanes'.
            let h = self.home[i as usize];
            if h == NONE {
                return;
            }
            let x = self.vlocal(t.a);
            for j in 0..16u32 {
                idx[j as usize] = (8 + j % 8) as u8;
            }
            for half in 0..2u32 {
                self.c.local(w::LOCAL_GET, self.fp);
                self.c.local(w::LOCAL_GET, x);
                if op == O_SEXT || op == O_ZEXT {
                    self.sop(V_EXTEND[log2u(fe) as usize] + half + ast::pick(sg, 0u32, 2));
                } else {
                    if half == 1 {
                        self.c.local(w::LOCAL_GET, x);
                        self.shuffle(&idx);
                    }
                    self.sop(
                        if op == O_FPEXT {
                            0x5Fu32
                        } else {
                            ast::pick(sg, 0xFEu32, 0xFF)
                        },
                    );
                }
                self.sop(w::V128_STORE);
                self.c.memarg(4, h + 16 * half);
            }
            return;
        }
        self.vpre(i);
        if fb == 32 {
            // A narrowing of 32 bytes: each half's lanes, then the bytes of both.
            let h = self.mhome(t.a);
            for half in 0..2u32 {
                self.c.local(w::LOCAL_GET, self.fp);
                self.sop(w::V128_LOAD);
                self.c.memarg(4, h + 16 * half);
                if op == O_FPTRUNC {
                    self.sop(0x5E);
                } else if op != O_TRUNC {
                    self.sop(ast::pick(sg, 0xFCu32, 0xFD));
                }
            }
            for j in 0..16u32 {
                idx[j as usize] = if op == O_TRUNC {
                    (j / te * fe + j % te) as u8
                } else {
                    (j + ast::pick(j >= 8, 8u32, 0)) as u8
                };
            }
            self.shuffle(&idx);
        } else if op == O_SEXT || op == O_ZEXT {
            self.vext_low(t.a, fl, sg, te);
        } else if op == O_TRUNC {
            // Each lane's low bytes.
            self.vget_one(t.a);
            for j in 0..16u32 {
                idx[j as usize] = (j / te % (16 / fe) * fe + j % te) as u8;
            }
            self.shuffle(&idx);
        } else if op == O_FPEXT {
            self.vget(t.a);
            self.sop(0x5F);
        } else if op == O_FPTRUNC {
            self.vget(t.a);
            self.sop(0x5E);
        } else if op == O_SITOFP || op == O_UITOFP {
            if te == 8 && fe == 8 {
                // Exact 64-bit integer to f64 via 32-bit magic-exponent split (single rounding).
                let x = self.vlocal(t.a);
                // hi = ((x >> 32) ^ (sg ? 0x80000000 : 0)) | 0x4530000000000000 - bias.
                self.c.local(w::LOCAL_GET, x);
                self.c.i32_const(32);
                self.sop(V_SHL[3] + 2);
                if sg {
                    self.vconst(0x0000000080000000, 0x0000000080000000);
                    self.sop(0x51);
                }
                self.vconst(0x4530000000000000, 0x4530000000000000);
                self.sop(0x50);
                let bias: u64 = ast::pick(sg, 0x4530000080100000u64, 0x4530000000100000);
                self.vconst(bias, bias);
                self.sop(0xF1); // f64x2.sub
                // lo = (x & 0xFFFFFFFF) | 0x4330000000000000.
                self.c.local(w::LOCAL_GET, x);
                self.vconst(0x00000000FFFFFFFF, 0x00000000FFFFFFFF);
                self.sop(0x4E);
                self.vconst(0x4330000000000000, 0x4330000000000000);
                self.sop(0x50);
                self.sop(0xF0); // f64x2.add
            } else if te == 8 {
                self.vget(t.a);
                self.sop(ast::pick(sg, 0xFEu32, 0xFF));
            } else {
                self.vext_low(t.a, fl, sg, 4);
                self.sop(ast::pick(sg, 0xFAu32, 0xFB));
            }
        } else {
            self.vget(t.a);
            self.sop(ast::pick(fe == 8, ast::pick(sg, 0xFCu32, 0xFD), ast::pick(sg, 0xF8u32, 0xF9)));
        }
        self.vpost(i);
    }
}

// Per narrow lane size (1, 2, 4 bytes): the signed minimum (+1: unsigned; +2: the maximums); per size (1, 2
// bytes) the signed saturating sum (+1: unsigned; +3: the differences).
const V_MIN: [u32; 3] = [0x76, 0x96, 0xB6];
const V_SAT: [u32; 2] = [0x6F, 0x8F];

extend Gen {
    // A local holding 16-byte value `v`: its own, or a scratch one loaded from its home.
    fn vlocal(self: &mut Self, v: Value) u32 {
        let x = self.vx(v);
        if !self.mem_v(v) && x != NONE && self.local_of[x as usize] != NONE {
            return self.local_of[x as usize];
        }
        let l = self.tmp(w::V128);
        self.vget(v);
        self.c.local(w::LOCAL_SET, l);
        return l;
    }

    const fn cast_inst(self: &Self, t: Inst) Inst {
        return cast_inst_of(self.b(), t);
    }

    const fn vop_form(self: &Self, t: Inst) bool {
        return vop_form_of(self.p().cpu_of(self.b()), self.b(), t);
    }

    // Masked pointer access `t` of `mask_v128` into instruction `i`: constant full mask uses `v128.load`/`store`;
    // constant contiguous 4/8/12-byte prefixes use `load/store64_lane` & `32_lane`; general constant or dynamic
    // masks use per-lane `v128.load/store<bits>_lane` (guarded by `if` when dynamic).
    fn vmask_reg(self: &mut Self, i: u32, t: Inst) {
        let b = self.b();
        let store = (t.aux & VOP_CODE) as u32 == core::OP_SIMD + core::SIMD_STORE_MASKED_PTR as u32;
        let vv = b.pool[t.a as usize + 2];
        let vt = self.vt(vv);
        let n = lanes(vt);
        let eb = type_bytes(lane_type(vt), 4);
        let nb = type_bytes(vt, 4);
        let lane = log2u(eb);
        let mv = b.pool[t.a as usize + 1];
        let mut km: u64 = 0;
        let known = self.const_of(mv, &mut km);
        let full = trunc_to(~0u64, n);
        let p = self.tmp(w::I32);
        self.get(b.pool[t.a as usize]);
        self.c.local(w::LOCAL_SET, p);
        if known {
            km = trunc_to(km, n);
            let every = km == full;
            let ones = km.count_ones() as u32;
            let pb = ones * eb;
            let prefix = km != 0 && !every && km == (1u64 << ones as u64) - 1 && (pb == 4 || pb == 8 || pb == 12);
            if store {
                if km == 0 {
                    return;
                }
                let l = self.vlocal(vv);
                if every && nb == 16 {
                    self.c.local(w::LOCAL_GET, p);
                    self.c.local(w::LOCAL_GET, l);
                    self.sop(w::V128_STORE);
                    self.c.memarg(0, 0);
                    return;
                }
                if every && nb == 8 || prefix && (pb == 8 || pb == 12) {
                    self.c.local(w::LOCAL_GET, p);
                    self.c.local(w::LOCAL_GET, l);
                    self.sop(0x58 + 3);
                    self.c.memarg(0, 0);
                    self.c.byte(0);
                    if prefix && pb == 12 {
                        self.c.local(w::LOCAL_GET, p);
                        self.c.local(w::LOCAL_GET, l);
                        self.sop(0x58 + 2);
                        self.c.memarg(0, 8);
                        self.c.byte(2);
                    }
                    return;
                }
                if prefix && pb == 4 {
                    self.c.local(w::LOCAL_GET, p);
                    self.c.local(w::LOCAL_GET, l);
                    self.sop(0x58 + 2);
                    self.c.memarg(0, 0);
                    self.c.byte(0);
                    return;
                }
                for k in 0..n {
                    if (km >> k as u64 & 1) == 0 {
                        continue;
                    }
                    self.c.local(w::LOCAL_GET, p);
                    self.c.local(w::LOCAL_GET, l);
                    self.sop(0x58 + lane);
                    self.c.memarg(0, k * eb);
                    self.c.byte(k as u8);
                }
                return;
            }
            self.vpre(i);
            if km == 0 {
                self.vget(vv);
            } else if every && nb == 16 {
                self.c.local(w::LOCAL_GET, p);
                self.sop(w::V128_LOAD);
                self.c.memarg(0, 0);
            } else if every && nb == 8 || prefix && (pb == 8 || pb == 12) {
                if prefix && pb == 12 {
                    self.c.local(w::LOCAL_GET, p);
                }
                self.c.local(w::LOCAL_GET, p);
                self.vget(vv);
                self.sop(0x54 + 3);
                self.c.memarg(0, 0);
                self.c.byte(0);
                if prefix && pb == 12 {
                    self.sop(0x54 + 2);
                    self.c.memarg(0, 8);
                    self.c.byte(2);
                }
            } else if prefix && pb == 4 {
                self.c.local(w::LOCAL_GET, p);
                self.vget(vv);
                self.sop(0x54 + 2);
                self.c.memarg(0, 0);
                self.c.byte(0);
            } else {
                for _ in 0..ones {
                    self.c.local(w::LOCAL_GET, p);
                }
                self.vget(vv);
                for k in 0..n {
                    if (km >> k as u64 & 1) != 0 {
                        self.sop(0x54 + lane);
                        self.c.memarg(0, k * eb);
                        self.c.byte(k as u8);
                    }
                }
            }
            self.vpost(i);
            return;
        }
        let m = self.tmp(w::I32);
        self.get(mv);
        if self.vt(mv) == T_I64 {
            self.c.op(w::I32_WRAP_I64);
        }
        self.c.local(w::LOCAL_SET, m);
        if store {
            let l = self.vlocal(vv);
            for k in 0..n {
                self.c.local(w::LOCAL_GET, m);
                self.c.i32_const((1u32 << k) as i32);
                self.c.op(w::I32_AND);
                self.c.op(w::IF);
                self.c.op(w::BLOCK_EMPTY);
                self.c.local(w::LOCAL_GET, p);
                self.c.local(w::LOCAL_GET, l);
                self.sop(0x58 + lane);
                self.c.memarg(0, k * eb);
                self.c.byte(k as u8);
                self.c.op(w::END);
            }
            return;
        }
        self.vpre(i);
        let acc = self.tmp(w::V128);
        self.vget(vv);
        self.c.local(w::LOCAL_SET, acc);
        for k in 0..n {
            self.c.local(w::LOCAL_GET, m);
            self.c.i32_const((1u32 << k) as i32);
            self.c.op(w::I32_AND);
            self.c.op(w::IF);
            self.c.op(w::BLOCK_EMPTY);
            self.c.local(w::LOCAL_GET, p);
            self.c.local(w::LOCAL_GET, acc);
            self.sop(0x54 + lane);
            self.c.memarg(0, k * eb);
            self.c.byte(k as u8);
            self.c.local(w::LOCAL_SET, acc);
            self.c.op(w::END);
        }
        self.c.local(w::LOCAL_GET, acc);
        self.vpost(i);
    }

    fn vop_reg(self: &mut Self, i: u32, t: Inst) bool {
        let b = self.b();
        let code = (t.aux & VOP_CODE) as u32;
        let sg = (t.aux & VOP_SIGNED) != 0;
        let a = b.pool[t.a as usize];
        if code == core::OP_CAST {
            self.vconv(i, self.cast_inst(t));
            return true;
        }
        if code == core::OP_SIMD + core::SIMD_LOAD_MASKED_PTR as u32 || code == core::OP_SIMD + core::SIMD_STORE_MASKED_PTR as u32 {
            self.vmask_reg(i, t);
            return true;
        }
        let lt = lane_type(self.vt(a));
        let k = size_log(lt) as usize;
        if code == core::OP_SHL_SCALAR || code == core::OP_SHR_SCALAR {
            self.vpre(i);
            self.vget(a);
            self.get(b.pool[t.a as usize + 1]);
            if self.vt(b.pool[t.a as usize + 1]) == T_I64 {
                self.c.op(w::I32_WRAP_I64);
            }
            self.sop(V_SHL[k] + ast::pick(code == core::OP_SHL_SCALAR, 0, ast::pick(sg, 1u32, 2)));
            self.vpost(i);
            return true;
        }
        let c = (code - core::OP_SIMD) as u8;
        let rule = core::simd_op(c).rule;
        if c >= core::SIMD_CMP_EQ && c <= core::SIMD_CMP_GE && !is_vec(t.ty) {
            // A comparison's bits (`vop_form`): the lane mask's signs by `bitmask` (0x64 with the lane
            // size's log times 0x20: `i8x16`, `i16x8`, `i32x4`, `i64x2`). A signed `lt` with zeros is the
            // first operand's signs.
            let (cc, p, q) = mask_cmp_of(b, t).unwrap();
            if cc == C_SLT && zero_vec(b, q) {
                self.vget(p);
            } else {
                self.vcmp_reg(Inst { op: O_VCMP, ty: mask_type(self.vt(p)), aux: cc, a: p, b: q, c: VNONE });
            }
            self.sop(0x64 + 0x20 * k as u32);
            if t.ty == T_I64 {
                self.c.op(w::I64_EXTEND_I32_U);
            }
            self.put(i);
            return true;
        }
        if rule == core::SR_REDUCE {
            self.vreduce_reg(i, c, a, lt, sg);
            return true;
        }
        if rule == core::SR_MASKED {
            let n = lanes(t.ty);
            let eb = type_bytes(lane_type(t.ty), 4);
            let sym = self.ce_lut(c == core::SIMD_COMPRESS, n, eb);
            let idx = self.tmp(w::V128);
            self.vpre(i);
            self.data_addr(sym, 0);
            self.get(a);
            if self.vt(a) == T_I64 {
                self.c.op(w::I32_WRAP_I64);
            }
            self.c.i32_const(((1u32 << n) - 1) as i32);
            self.c.op(w::I32_AND);
            self.c.i32_const(4);
            self.c.op(w::I32_SHL);
            self.c.op(w::I32_ADD);
            self.sop(w::V128_LOAD);
            self.c.memarg(4, 0);
            self.c.local(w::LOCAL_SET, idx);
            // bitselect(fill, swizzle(v, idx), idx >>s 7): 0xFF picks fill, 0..15 picks swizzle.
            self.vget(b.pool[t.a as usize + 2]);
            self.vget(b.pool[t.a as usize + 1]);
            self.c.local(w::LOCAL_GET, idx);
            self.sop(w::I8X16_SWIZZLE);
            self.c.local(w::LOCAL_GET, idx);
            self.c.i32_const(7);
            self.sop(V_SHL[0] + 1);
            self.sop(0x52);
            self.vpost(i);
            return true;
        }
        self.vpre(i);
        if c == core::SIMD_SWIZZLE_ZERO && t.c == VNONE {
            // Indices below 16: relaxed SIMD's swizzle gives the exact one's lanes.
            let ix = b.pool[t.a as usize + 1];
            self.vget(a);
            self.vget(ix);
            self.sop(
                ast::pick(self.p().cpu_of(self.b()).relaxed && small_bytes(b, ix), V_RELAXED_SWIZZLE, w::I8X16_SWIZZLE),
            );
            self.vpost(i);
            return true;
        }
        if rule == core::SR_INDEX {
            // Lane j is lane idx[j] of `a` (`a ++ b` for a shuffle, `b`'s lanes from byte 16). Of three
            // vectors, a second shuffle takes the third's lanes (from byte 16) beside the first's others.
            let eb = type_bytes(lt, 4);
            let n = lanes(self.vt(a));
            let cnt = b.pool[t.c as usize];
            let mut idx: [u8; 16] = [0; 16];
            let mut idx3: [u8; 16] = [0; 16];
            for j in 0..16u32 {
                let x = if j / eb < cnt {
                    b.pool[(t.c + 1 + j / eb) as usize]
                } else {
                    0
                };
                let y = ast::pick(x < 2 * n, x, 0);
                idx[j as usize] = (ast::pick(y < n, y, 16 / eb + y - n) * eb + j % eb) as u8;
                idx3[j as usize] = if x < 2 * n {
                    j as u8
                } else {
                    (16 + (x - 2 * n) * eb + j % eb) as u8
                };
            }
            if t.b >= 2 {
                self.vget(a);
                self.vget(b.pool[t.a as usize + 1]);
            } else {
                self.vget_one(a);
            }
            self.shuffle(&idx);
            if t.b == 3 {
                self.vget(b.pool[t.a as usize + 2]);
                self.shuffle(&idx3);
            }
        } else if rule == core::SR_BITCAST {
            self.vget(a);
        } else if rule == core::SR_HALF {
            if c == core::SIMD_LOW_HALF {
                self.vget(a);
            } else {
                let hb = type_bytes(t.ty, 4);
                let mut idx: [u8; 16] = [0; 16];
                for j in 0..16u32 {
                    idx[j as usize] = ast::pick(j < hb, hb + j, 0) as u8;
                }
                self.vget_one(a);
                self.shuffle(&idx);
            }
        } else if rule == core::SR_CONCAT {
            let hb = type_bytes(self.vt(a), 4);
            let mut idx: [u8; 16] = [0; 16];
            for j in 0..16u32 {
                idx[j as usize] = if j < hb {
                    j as u8
                } else if j < 2 * hb {
                    (16 + j - hb) as u8
                } else {
                    0
                };
            }
            self.vget(a);
            self.vget(b.pool[t.a as usize + 1]);
            self.shuffle(&idx);
        } else if c == core::SIMD_FMA {
            self.vget(a);
            self.vget(b.pool[t.a as usize + 1]);
            self.vget(b.pool[t.a as usize + 2]);
            self.sop(ast::pick(lt == T_F64, 0x107u32, 0x105));
        } else if c == core::SIMD_BSWAP {
            // Byte j of a lane from byte eb - 1 - j.
            let eb = type_bytes(lt, 4);
            let mut idx: [u8; 16] = [0; 16];
            for j in 0..16u32 {
                idx[j as usize] = (j / eb * eb + eb - 1 - j % eb) as u8;
            }
            self.vget_one(a);
            self.shuffle(&idx);
        } else if c == core::SIMD_POPCNT {
            // Per byte, then sums of pairs up to the lane: `i16x8.extadd_pairwise_i8x16_u`,
            // `i32x4.extadd_pairwise_i16x8_u`, and low+high 32-bit halves for 64-bit lanes.
            let eb = type_bytes(lt, 4);
            self.vget(a);
            self.sop(w::I8X16_POPCNT);
            if eb >= 2 {
                self.sop(w::I16X8_EXTADD_PAIRWISE_I8X16_U);
            }
            if eb >= 4 {
                self.sop(w::I32X4_EXTADD_PAIRWISE_I16X8_U);
            }
            if eb == 8 {
                let x = self.tmp(w::V128);
                self.c.local(w::LOCAL_TEE, x);
                self.vconst(0x00000000FFFFFFFF, 0x00000000FFFFFFFF);
                self.sop(0x4E);
                self.c.local(w::LOCAL_GET, x);
                self.c.i32_const(32);
                self.sop(V_SHL[3] + 2);
                self.sop(V_ADD[3]);
            }
        } else {
            let y = if t.b == 2 {
                b.pool[t.a as usize + 1]
            } else {
                VNONE
            };
            self.vec_rule(c, a, y, lt, sg, (t.aux & VOP_NUMBER) != 0);
        }
        self.vpost(i);
        return true;
    }

    // Push the lane rule `c` (`core::SR_VEC`) of 16-byte vectors `a` and `y` (VNONE for one operand), lanes
    // of `lt` (signed `sg`); `number`: a float minimum's or maximum's `a` holds no NaN (VOP_NUMBER).
    fn vec_rule(self: &mut Self, c: u8, a: Value, y: Value, lt: u8, sg: bool, number: bool) {
        let k = size_log(lt) as usize;
        let f = ast::pick(lt == T_F64, 1u32, 0);
        if is_float(lt) && (c == core::SIMD_MIN || c == core::SIMD_MAX || c == core::SIMD_MINIMUM || c == core::SIMD_MAXIMUM) {
            self.float_minmax(c, a, y, lt == T_F64, number);
            return;
        }
        if c == core::SIMD_MIN || c == core::SIMD_MAX || c == core::SIMD_ABS_DIFF {
            let x = self.vlocal(a);
            let z = self.vlocal(y);
            if c == core::SIMD_ABS_DIFF {
                // The larger lane less the smaller.
                self.int_minmax(x, z, lt, sg, true);
                self.int_minmax(x, z, lt, sg, false);
                self.sop(V_SUB[k]);
            } else {
                self.int_minmax(x, z, lt, sg, c == core::SIMD_MAX);
            }
            return;
        }
        if !is_float(lt) && c == core::SIMD_WRAP_MUL && k == 0 {
            let x = self.vlocal(a);
            let z = self.vlocal(y);
            self.c.local(w::LOCAL_GET, x);
            self.c.local(w::LOCAL_GET, z);
            self.sop(V_EXTMUL[0] + 2);
            self.c.local(w::LOCAL_GET, x);
            self.c.local(w::LOCAL_GET, z);
            self.sop(V_EXTMUL[0] + 3);
            let mut idx: [u8; 16] = [0; 16];
            for j in 0..16u32 {
                idx[j as usize] = (2 * j) as u8;
            }
            self.shuffle(&idx);
            return;
        }
        self.vget(a);
        if y != VNONE {
            self.vget(y);
        }
        let code = if is_float(lt) {
            if c == core::SIMD_ABS {
                0xE0 + 12 * f
            } else if c == core::SIMD_SQRT {
                0xE3 + 12 * f
            } else if c == core::SIMD_CEIL {
                ast::pick(f == 1, 0x74u32, 0x67)
            } else if c == core::SIMD_FLOOR {
                ast::pick(f == 1, 0x75u32, 0x68)
            } else if c == core::SIMD_TRUNC {
                ast::pick(f == 1, 0x7Au32, 0x69)
            } else {
                ast::pick(f == 1, 0x94u32, 0x6A)
            }
        } else if c == core::SIMD_WRAP_ADD {
            V_ADD[k]
        } else if c == core::SIMD_WRAP_SUB {
            V_SUB[k]
        } else if c == core::SIMD_WRAP_MUL {
            V_MUL[k]
        } else if c == core::SIMD_WRAP_NEG {
            V_NEG[k]
        } else if c == core::SIMD_SAT_ADD || c == core::SIMD_SAT_SUB {
            V_SAT[k] + ast::pick(c == core::SIMD_SAT_SUB, 3u32, 0) + ast::pick(sg, 0u32, 1)
        } else if sg {
            // A signed lane's absolute value, the lowest value its own.
            0x60 + 0x20 * k as u32
        } else {
            // An unsigned lane is its absolute value.
            NOP
        };
        if code != NOP {
            self.sop(code);
        }
    }

    // Push the lane-wise minimum (`max`: maximum) of v128 locals `x` and `z` (lanes of `lt`, signed `sg`).
    // 8-byte lanes select by a comparison, unsigned ones with their sign bits flipped.
    fn int_minmax(self: &mut Self, x: u32, z: u32, lt: u8, sg: bool, max: bool) {
        let k = size_log(lt) as usize;
        if k < 3 {
            self.c.local(w::LOCAL_GET, x);
            self.c.local(w::LOCAL_GET, z);
            self.sop(V_MIN[k] + ast::pick(max, 2u32, 0) + ast::pick(sg, 0u32, 1));
            return;
        }
        // bitselect(x, z, x > z) is the maximum; bitselect(z, x, x > z) the minimum.
        self.c.local(w::LOCAL_GET, ast::pick(max, x, z));
        self.c.local(w::LOCAL_GET, ast::pick(max, z, x));
        let ls: [u32; 2] = [x, z];
        for q in 0..2usize {
            self.c.local(w::LOCAL_GET, ls[q]);
            if !sg {
                self.vconst(1u64 << 63, 1u64 << 63);
                self.sop(0x51);
            }
        }
        self.sop(V_EQ[3] + V_CMP64[C_SGT as usize]);
        self.sop(0x52);
    }

    // Push the float lane rule `c` (SIMD_MIN, SIMD_MAX, SIMD_MINIMUM, SIMD_MAXIMUM) of 16-byte vectors `a`
    // and `y` (f64 lanes when `dd`) by the lane loops' `fminmax`: SIMD128's `min` or `max`, which orders -0
    // below +0, past the NaNs. SIMD_MIN and SIMD_MAX take the other operand of a NaN, and of two NaNs `a`
    // with its quiet bit set; SIMD_MINIMUM and SIMD_MAXIMUM take a NaN operand, `a` first. An `a` without a
    // NaN (`number`) is the result where `y` holds one.
    fn float_minmax(self: &mut Self, c: u8, a: Value, y: Value, dd: bool, number: bool) {
        let x = self.vlocal(a);
        let z = self.vlocal(y);
        let ne = ast::pick(dd, 0x48u32, 0x42);
        let num = c == core::SIMD_MIN || c == core::SIMD_MAX;
        if num && number {
            self.c.local(w::LOCAL_GET, x);
            self.c.local(w::LOCAL_GET, x);
            self.c.local(w::LOCAL_GET, z);
            self.sop(ast::pick(dd, 0xF4u32, 0xE8) + ast::pick(c == core::SIMD_MIN, 0u32, 1));
            self.c.local(w::LOCAL_GET, z);
            self.c.local(w::LOCAL_GET, z);
            self.sop(ne);
            self.sop(0x52);
            return;
        }
        let an = self.tmp(w::V128);
        self.c.local(w::LOCAL_GET, x);
        self.c.local(w::LOCAL_GET, x);
        self.sop(ne);
        self.c.local(w::LOCAL_SET, an);
        // `a`'s lanes where the second mask holds (SIMD_MIN, SIMD_MAX: `y`'s NaNs; else `a`'s).
        self.c.local(w::LOCAL_GET, x);
        if num {
            self.c.local(w::LOCAL_GET, an);
            let qb = ast::pick(dd, 1u64 << 51, 0x0040000000400000);
            self.vconst(qb, qb);
            self.sop(0x4E);
            self.sop(0x50);
        }
        // `y`'s lanes where the first holds (SIMD_MIN, SIMD_MAX: `a`'s NaNs; else `y`'s), else the minimum or
        // maximum.
        self.c.local(w::LOCAL_GET, z);
        self.c.local(w::LOCAL_GET, x);
        self.c.local(w::LOCAL_GET, z);
        self.sop(ast::pick(dd, 0xF4u32, 0xE8) + ast::pick(c == core::SIMD_MIN || c == core::SIMD_MINIMUM, 0u32, 1));
        for q in 0..2u32 {
            if num == (q == 0) {
                self.c.local(w::LOCAL_GET, an);
            } else {
                self.c.local(w::LOCAL_GET, z);
                self.c.local(w::LOCAL_GET, z);
                self.sop(ne);
            }
            self.sop(0x52);
        }
    }

    // Whether every use of instruction `i`'s value tests whether it is 0: a branch's or a select's condition,
    // a comparison with 0 for (in)equality. One pass over the body answers for every value.
    fn truth_only(self: &mut Self, i: u32) bool {
        let b = self.b();
        let n = b.insts.len();
        if self.not_truth.len() == 0 {
            fill(&mut self.not_truth, n, false);
            for j in 0..n {
                let t = b.insts[j];
                let us = self.lv.uses_of(j as u32);
                for u in 0..us.len() {
                    let x = us[u];
                    if (x & (VPARAM | VFLAG)) != 0 || x == VNONE {
                        continue;
                    }
                    // A condition's comparison folded into it reads `x` there. A select that adds its
                    // condition (`inc_fold`) reads it whole.
                    let at_cond = t.op == O_BR || t.op == O_SELECT && t.b != x && t.c != x && self.inc_fold(t) == 0;
                    let c = if at_cond && (t.a & (VPARAM | VFLAG)) == 0 && self.lv.pfold[t.a as usize] {
                        b.insts[t.a as usize]
                    } else {
                        t
                    };
                    let mut k: u64 = 1;
                    let other = ast::pick(c.a == x, c.b, c.a);
                    let zero_cmp = c.op == O_ICMP && (c.aux == C_EQ || c.aux == C_NE) && self.const_of(other, &mut k) && k == 0;
                    let cond = at_cond && t.a == x;
                    if !zero_cmp && !cond {
                        self.not_truth[x as usize] = true;
                        continue;
                    }
                    // A second read of `x` in one instruction (an edge's argument) reads it whole.
                    let mut occ: u32 = 0;
                    for q in 0..us.len() {
                        occ += ast::pick(us[q] == x, 1u32, 0);
                    }
                    if occ != 1 {
                        self.not_truth[x as usize] = true;
                    }
                }
            }
        }
        return self.lv.uses[i as usize] != 0 && !self.not_truth[i as usize];
    }

    // Reduction `c` (`vop_form`) of vector `a` (lanes of `lt`, signed `sg`) into instruction `i`:
    // each step folds the upper half of the lanes it has left into the lower half, at most four; then lane 0.
    fn vreduce_reg(self: &mut Self, i: u32, c: u8, a: Value, lt: u8, sg: bool) {
        let eb = type_bytes(lt, 4);
        let k = size_log(lt) as usize;
        let f = ast::pick(lt == T_F64, 1u32, 0);
        let add = c == core::SIMD_REDUCE_ADD || c == core::SIMD_REDUCE_ADD_ORD || c == core::SIMD_REDUCE_ADD_TREE;
        let code = if is_float(lt) {
            ast::pick(add, 0xE4u32, 0xE6) + 12 * f
        } else if add {
            V_ADD[k]
        } else if c == core::SIMD_REDUCE_AND {
            0x4Eu32
        } else if c == core::SIMD_REDUCE_OR {
            0x50u32
        } else if c == core::SIMD_REDUCE_XOR {
            0x51u32
        } else {
            V_MUL[k]
        };
        // An `or` of 16 bytes whose uses test it against 0 alone: whether a lane is not 0 (in an 8-byte vector,
        // the register's upper lanes are not its own).
        if c == core::SIMD_REDUCE_OR && type_bytes(self.vt(a), 4) == 16 && self.truth_only(i) {
            self.vget(a);
            self.sop(0x53);
            if lt == T_I64 {
                self.c.op(w::I64_EXTEND_I32_U);
            }
            self.put(i);
            return;
        }
        if c == core::SIMD_REDUCE_AND && type_bytes(self.vt(a), 4) == 16 && self.truth_only(i) && lane_mask(
            self.b(),
            a,
            lv::MASK_DEPTH,
        ) {
            self.vget(a);
            self.sop(0x63 + 0x20 * k as u32);
            if lt == T_I64 {
                self.c.op(w::I64_EXTEND_I32_U);
            }
            self.put(i);
            return;
        }
        let pair = (c == core::SIMD_REDUCE_MIN || c == core::SIMD_REDUCE_MAX) && k == 3;
        let acc = self.tmp(w::V128);
        let s = self.tmp(w::V128);
        // The first step reads a vector in its own local there (no copy to `acc`).
        let own = if pair || self.mem_v(a) {
            NONE
        } else {
            self.plain_local(a)
        };
        let mut src = ast::pick(own != NONE, own, acc);
        self.vget(a);
        let mut idx: [u8; 16] = [0; 16];
        let mut h = lanes(self.vt(a)) / 2;
        while h != 0 {
            for j in 0..16u32 {
                idx[j as usize] = (j + h * eb & 15) as u8;
            }
            if src == acc {
                self.c.local(ast::pick(pair, w::LOCAL_SET, w::LOCAL_TEE), acc);
            }
            self.c.local(w::LOCAL_GET, src);
            if pair {
                self.c.local(w::LOCAL_GET, acc);
                self.shuffle(&idx);
                self.c.local(w::LOCAL_SET, s);
                self.int_minmax(acc, s, lt, sg, c == core::SIMD_REDUCE_MAX);
            } else {
                self.c.local(w::LOCAL_GET, src);
                self.shuffle(&idx);
                if c == core::SIMD_REDUCE_MIN || c == core::SIMD_REDUCE_MAX {
                    self.sop(V_MIN[k] + ast::pick(c == core::SIMD_REDUCE_MAX, 2u32, 0) + ast::pick(sg, 0u32, 1));
                } else {
                    self.sop(code);
                }
            }
            src = acc;
            h /= 2;
        }
        self.lane_op(VL_EXTRACT, lt);
        self.c.byte(0);
        self.put(i);
    }
}

// ---- Inline assembly ----

extend Gen {
    // The text of body message `m`.
    const fn msg_text(self: &Self, m: u32) str {
        let p = self.p();
        return p.spell(p.msgs[self.b().msgs[m as usize] as usize]);
    }

    // Inline assembly (`O_ASM`) without operands: its instructions in place, which leave the operand
    // stack as they find it. A template that names operands has no form here.
    fn asm_inst(self: &mut Self, t: Inst) bool {
        let b = self.b();
        if asm_nout(b, t.c) + asm_nin(b, t.c) != 0 {
            return self.refuse("inline assembly with operands on wasm");
        }
        let tpl = String::from_str(self.msg_text(asm_template(b, t.c)));
        return self.asm_text(&tpl);
    }

    // Assemble template `text` onto the code, its symbols as relocations.
    fn asm_text(self: &mut Self, text: str) bool {
        return self.asm_text_opt(text, true);
    }

    fn asm_text_opt(self: &mut Self, text: str, mark_asm: bool) bool {
        if mark_asm {
            self.asm_code = true;
        }
        let mut sts = Vector::<asmr::Stmt>::new();
        asmr::statements(text, true, &mut sts);
        let none = Vector::<asmr::WasmType>::new();
        for k in 0..sts.len() {
            let body = sts[k].body.as_str();
            if sts[k].labels.len() != 0 || body.len() != 0 && body.byte_at(0) == b'.' {
                return self.refuse("inline assembly with a label or a directive on wasm");
            }
            if body.len() == 0 {
                continue;
            }
            let at = self.c.len();
            let mut fx = Vector::<wasm_asm::Fix>::new();
            let mut e = String::new();
            if !wasm_asm::assemble(body, &mut self.c.bytes, &mut fx, &mut e) {
                self.err.format_into("inline assembly: {}", e.as_str());
                return false;
            }
            if self.c.len() > at {
                let b0 = self.c.bytes[at as usize];
                if b0 == 0xFD || b0 == 0xFC {
                    let mut p = at as usize + 1;
                    let mut sub: u32 = 0;
                    let mut sh: u32 = 0;
                    while p < self.c.bytes.len() && sh < 28 {
                        let c = self.c.bytes[p];
                        p += 1;
                        sub |= (c & 0x7F) as u32 << sh;
                        if (c & 0x80) == 0 {
                            break;
                        }
                        sh += 7;
                    }
                    if b0 == 0xFD {
                        self.obj().simd = true;
                        if sub >= 0x100 {
                            self.obj().relaxed_simd = true;
                        }
                    } else if sub <= 7 {
                        self.obj().nontrapping_fptoint = true;
                    } else if sub >= 8 && sub <= 14 {
                        self.obj().bulk = true;
                    }
                } else if b0 == w::RETURN_CALL || b0 == w::RETURN_CALL_INDIRECT {
                    self.obj().tail_call = true;
                }
            }
            for q in 0..fx.len() {
                let mut rel = wo::WRel { kind: 0, off: 0, sym: 0, addend: 0 };
                if !asmr::wasm_reloc(self.obj(), &fx[q], at + fx[q].at, &none, &mut rel, &mut e) {
                    self.err.format_into("inline assembly: {}", e.as_str());
                    return false;
                }
                self.rels.push(rel);
            }
        }
        return true;
    }

    // A naked function: its templates' code alone, then the body's `end`.
    fn naked(self: &mut Self, s: u32) bool {
        self.c.clear();
        self.rels.truncate(0);
        self.rows.truncate(0);
        self.locals.truncate(0);
        let b = self.b();
        for i in 0..b.insts.len() {
            if b.insts[i].op != O_ASM {
                continue;
            }
            let tpl = String::from_str(self.msg_text(asm_template(b, b.insts[i].c)));
            if !self.asm_text(&tpl) {
                return false;
            }
        }
        self.c.op(w::END);
        return self.finish(s);
    }
}

/// Whether the wasm generator keeps `O_VOP` or vector conversion `t` for SIMD128 lowering.
pub(package) const fn keeps_vop(cpu: Cpu, b: &Body, _i: u32, t: Inst) bool {
    if cpu.vector < 16 {
        return false;
    }
    if t.op == O_VOP {
        return vop_form_of(cpu, b, t);
    }
    return conv_form_of(b, t);
}

const fn conv_form_of(b: &Body, t: Inst) bool {
    let op = t.op;
    let st = b.type_of(t.a);
    if !is_vec(st) || !is_vec(t.ty) {
        return false;
    }
    let fb = type_bytes(st, 4);
    let tb = type_bytes(t.ty, 4);
    let fe = type_bytes(lane_type(st), 4);
    let te = type_bytes(lane_type(t.ty), 4);
    if fb == 32 || tb == 32 {
        let wide = op == O_SEXT || op == O_ZEXT || op == O_FPEXT || (op == O_SITOFP || op == O_UITOFP) && fe == 4;
        let narrow = op == O_TRUNC || op == O_FPTRUNC || (op == O_FPTOSI || op == O_FPTOUI) && te == 4;
        return fb == 16 && tb == 32 && wide && te == 2 * fe || fb == 32 && tb == 16 && narrow && fe == 2 * te;
    }
    if fb > 16 || tb > 16 {
        return false;
    }
    if op == O_SITOFP || op == O_UITOFP {
        return te == 4 && fe <= 4 || te == 8 && (fe == 4 || fe == 8);
    }
    if op == O_FPTOSI || op == O_FPTOUI {
        return te == 4 && (fe == 4 || fe == 8);
    }
    return true;
}

const fn cast_inst_of(b: &Body, t: Inst) Inst {
    let a = b.pool[t.a as usize];
    let fl = lane_type(b.type_of(a));
    let tl = lane_type(t.ty);
    let fe = type_bytes(fl, 4);
    let te = type_bytes(tl, 4);
    let sg = (t.aux & VOP_SIGNED) != 0;
    let op = if is_float(fl) && is_float(tl) {
        ast::pick(fe < te, O_FPEXT, ast::pick(fe > te, O_FPTRUNC, 0))
    } else if is_float(tl) {
        ast::pick(sg, O_SITOFP, O_UITOFP)
    } else if is_float(fl) {
        ast::pick((t.aux & VOP_DSIGNED) != 0, O_FPTOSI, O_FPTOUI)
    } else {
        ast::pick(fe < te, ast::pick(sg, O_SEXT, O_ZEXT), ast::pick(fe > te, O_TRUNC, 0))
    };
    return Inst { op: op, ty: t.ty, aux: 0, a: a, b: 0, c: 0 };
}

const fn mask_v128_of(b: &Body, t: Inst) bool {
    if t.b != 3 || t.c != VNONE {
        return false;
    }
    let vt = b.type_of(b.pool[t.a as usize + 2]);
    let nb = type_bytes(vt, 4);
    return vfit(vt) && (nb == 16 || nb == 8);
}

const fn vop_form_of(cpu: Cpu, b: &Body, t: Inst) bool {
    let code = (t.aux & VOP_CODE) as u32;
    if t.b == 0 {
        return false;
    }
    let t0 = b.type_of(b.pool[t.a as usize]);
    if code == core::OP_CAST {
        let ct = cast_inst_of(b, t);
        return ct.op != 0 && conv_form_of(b, ct);
    }
    if code == core::OP_SHL_SCALAR || code == core::OP_SHR_SCALAR {
        return vfit(t0) && t0 == t.ty;
    }
    if code < core::OP_SIMD || code >= core::OP_CMP_LANES {
        return false;
    }
    let c = (code - core::OP_SIMD) as u8;
    let rule = core::simd_op(c).rule;
    if c == core::SIMD_LOAD_MASKED_PTR || c == core::SIMD_STORE_MASKED_PTR {
        return mask_v128_of(b, t);
    }
    if c == core::SIMD_SWIZZLE_ZERO && t.c == VNONE {
        return t.b == 2 && t.ty == t0 && lane_type(t0) == T_I8 && type_bytes(t0, 4) == 16 && b.type_of(
            b.pool[t.a as usize + 1],
        ) == t0;
    }
    if rule == core::SR_INDEX {
        let two = c == core::SIMD_SHUFFLE && (t.b == 2 || t.b == 3) && b.type_of(b.pool[t.a as usize + 1]) == t0 && (t.b == 2 || b.type_of(
            b.pool[t.a as usize + 2],
        ) == t0);
        return (c == core::SIMD_SWIZZLE && t.b == 1 || two) && t.c != VNONE && vfit(t0) && vfit(t.ty) && lane_type(t0) == lane_type(
            t.ty,
        );
    }
    if rule == core::SR_MASKED {
        return t.b == 3 && t.c == VNONE && vfit(t.ty) && lanes(t.ty) <= 4 && b.type_of(b.pool[t.a as usize + 1]) == t.ty && b.type_of(
            b.pool[t.a as usize + 2],
        ) == t.ty;
    }
    if t.c != VNONE || !vfit(t0) {
        return false;
    }
    if c >= core::SIMD_CMP_EQ && c <= core::SIMD_CMP_GE && !is_vec(t.ty) {
        return type_bytes(t0, 4) == 16 && is_int(t.ty) && mask_cmp_of(b, t).is_some();
    }
    if rule == core::SR_BITCAST {
        return vfit(t.ty) && type_bytes(t.ty, 4) == type_bytes(t0, 4);
    }
    if rule == core::SR_HALF {
        return t.b == 1 && vfit(t.ty) && type_bytes(t0, 4) == 2 * type_bytes(t.ty, 4);
    }
    if rule == core::SR_CONCAT {
        return t.b == 2 && vfit(t.ty) && b.type_of(b.pool[t.a as usize + 1]) == t0 && type_bytes(t.ty, 4) == 2 * type_bytes(
            t0,
            4,
        );
    }
    let lt = lane_type(t0);
    let fl = is_float(lt);
    if rule == core::SR_REDUCE {
        let tree = c == core::SIMD_REDUCE_ADD_TREE || c == core::SIMD_REDUCE_MUL_TREE;
        let mul = c == core::SIMD_REDUCE_MUL || c == core::SIMD_REDUCE_MUL_ORD || c == core::SIMD_REDUCE_MUL_TREE;
        let any = c == core::SIMD_REDUCE_ADD || c == core::SIMD_REDUCE_ADD_ORD || c >= core::SIMD_REDUCE_AND && c <= core::SIMD_REDUCE_XOR || c == core::SIMD_REDUCE_MIN || c == core::SIMD_REDUCE_MAX;
        return t.ty == lt && t.b == 1 && (tree || !fl && (any || mul && lt != T_I8));
    }
    if rule != core::SR_VEC && c != core::SIMD_ABS_DIFF || t.ty != t0 || t.b >= 2 && b.type_of(b.pool[t.a as usize + 1]) != t0 || t.b > 3 || t.b == 3 && (c != core::SIMD_FMA || b.type_of(
        b.pool[t.a as usize + 2],
    ) != t0) {
        return false;
    }
    if fl {
        return c == core::SIMD_MIN || c == core::SIMD_MAX || c == core::SIMD_MINIMUM || c == core::SIMD_MAXIMUM || c == core::SIMD_ABS || c >= core::SIMD_SQRT && c <= core::SIMD_ROUND_EVEN || c == core::SIMD_FMA && cpu.relaxed;
    }
    let eb = type_bytes(lt, 4);
    if t.b == 1 && (c == core::SIMD_POPCNT && eb <= 8 || c == core::SIMD_BSWAP && eb > 1) {
        return true;
    }
    return c == core::SIMD_WRAP_ADD || c == core::SIMD_WRAP_SUB || c == core::SIMD_WRAP_NEG || c == core::SIMD_WRAP_MUL || c == core::SIMD_MIN || c == core::SIMD_MAX || c == core::SIMD_WRAP_ABS || c == core::SIMD_ABS && (t.aux & VOP_SIGNED) == 0 || (c == core::SIMD_SAT_ADD || c == core::SIMD_SAT_SUB) && eb <= 2 || c == core::SIMD_ABS_DIFF && eb <= 8;
}
