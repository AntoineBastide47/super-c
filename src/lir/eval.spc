// The LIR evaluator: runs a package's bodies with the host data model, so the lowering can be checked
// against the CTFE interpreter (`ir::interp`) and an optimizer pass against its input. Memory is
// byte-addressed per object: each stack slot, heap block, data symbol and function is an object, and a
// pointer is `object << 32 | offset`, so an access outside its object, through a freed object or through
// null is an error, as in the interpreter, while a pointer still converts to an integer and back. Calls
// run on an explicit frame stack. The C library and runtime routines the interpreter models are modeled
// here alike; any other extern call ends the run as FFI. Steps, memory and call depth are budgeted.
import std::spec::arith as arith;
import lir::ir as *;
import lir::ir as ir;
import lir::print as lprint;
import ir::interp as iri;
import ast::ast as ast;
import std::float as fl;
import math;
import stdlib;
import ir::core as core;

/// How a run ended (`Outcome.kind`): the interpreter's trap kinds (`ir::interp::IT_TRAP_*`), or one of these.
pub(package) const EV_OK: u8 = 0;
/// An extern call or inline assembly the evaluator does not model.
pub(package) const EV_FFI: u8 = 100;
/// An instruction the evaluator cannot run: a malformed body or an unsupported operation.
pub(package) const EV_ERROR: u8 = 101;

/// The end of a run: its kind, the message, the location of the instruction that ended it (a panic, a
/// trap, the failing access), and a scalar result.
pub(package) struct Outcome {
    pub(package) kind: u8,
    pub(package) msg: String,
    pub(package) loc: Loc,
    /// The location of the outermost frame's instruction when the run ended (the test's statement).
    pub(package) top: Loc,
    pub(package) value: u64,
}

// Object kinds.
const OB_STACK: u8 = 0;
const OB_HEAP: u8 = 1;
const OB_DATA: u8 = 2;
const OB_FUNC: u8 = 3;

// An object: `size` bytes at `base` of its arena (the stack arena for a slot, the heap arena else).
struct Obj {
    pub(package) base: u64,
    pub(package) size: u64,
    pub(package) kind: u8,
    pub(package) live: bool,
    pub(package) sym: u32, // a data or function object's symbol
}

// One call: its body, the next instruction, its values' first word, and where its result goes.
struct Frame {
    pub(package) body: u32,
    pub(package) pc: u32,
    pub(package) vbase: u32,
    pub(package) obj0: u32, // the object of its slot 0
    pub(package) stack_mark: u64, // the stack arena's length at entry
    pub(package) ret_word: u32, // the caller's word for the result, NONE without one
    pub(package) ret_ty: u8,
    pub(package) va: u32, // its variadic arguments' first word in `vargs`
    pub(package) nva: u32,
    pub(package) va_ty: u32, // their types' first entry in `vatys`
}

// Per body, the first word of each value: instructions, then block parameters.
struct Words {
    pub(package) off: Vector<u32>,
    pub(package) total: u32,
}

/// The evaluator over one package.
pub(package) struct Eval {
    pkg: *const Package,
    ptr_bytes: u32,
    pub(package) max_steps: u64,
    pub(package) max_bytes: u64,
    pub(package) max_depth: u32,
    /// The value of `SYS_SVE`: whether the evaluated processor has SVE (the masked last iterations run).
    pub(package) sve: bool,
    steps: u64,
    objs: Vector<Obj>,
    stack: Vector<u8>,
    heap: Vector<u8>,
    vals: Vector<u64>,
    frames: Vector<Frame>,
    words: Vector<Words>, // per body, built on first call
    sym_obj: Vector<u32>, // per symbol, its object, 0 before its first address
    icode: Vector<u8>, // per symbol, the routine the evaluator models (`IC_*`), Ic::NONE for none
    vargs: Vector<u64>,
    vatys: Vector<u8>,
    tmp: Vector<u64>,
    succ: Vector<u32>,
    trace: bool, // SC_LIR_TRACE: print each call with its argument words and each return with its result words
    acct_on: bool, // the allocation accounting (`sc_bs_alloc_enable`) is on
    acct_calls: u64, // the malloc, calloc and realloc calls counted
    acct_bytes: u64, // the bytes they requested
    out: Outcome,
}

extend Obj as Copy {}
extend Frame as Copy {}

extend Eval {
    pub(package) fn new(pkg: &Package) Eval {
        let mut e = Eval {
            pkg: pkg,
            ptr_bytes: pkg.ptr_bytes,
            max_steps: 50000000,
            max_bytes: 1u64 << 30,
            max_depth: 4096,
            sve: true,
            trace: stdlib::getenv("SC_LIR_TRACE") != null,
            out: Outcome { kind: EV_OK },
        };
        // Object 0 is null.
        e.objs.push(Obj { base: 0, size: 0, kind: OB_HEAP, live: false, sym: NONE });
        e.sym_obj.resize_default(pkg.syms.len());
        e.icode.reserve(pkg.syms.len());
        for i in 0..pkg.syms.len() {
            e.icode.push(
                if pkg.syms[i].kind == SK_FUNC {
                    icode_of(pkg.spell(pkg.syms[i].name))
                } else {
                    Ic::NONE
                },
            );
        }
        e.words.reserve(pkg.bodies.len());
        for _ in 0..pkg.bodies.len() {
            e.words.push(Words { off: Vector::<u32>::new(), total: NONE });
        }
        return e;
    }

    /// Run function symbol `sym` with the scalar arguments `args` (one word each) from the package's
    /// initial memory; the outcome.
    pub(package) fn run(self: &mut Self, sym: u32, args: []u64) Outcome {
        self.acct_on = false;
        self.acct_calls = 0;
        self.acct_bytes = 0;
        self.out.kind = EV_OK;
        self.out.msg.clear();
        self.out.loc = Loc { file: 0, line: 0, col: 0 };
        self.out.top = self.out.loc;
        self.out.value = 0;
        self.steps = 0;
        self.frames.truncate(0);
        self.vals.truncate(0);
        self.objs.truncate(1);
        self.stack.truncate(0);
        self.heap.truncate(0);
        for k in 0..self.sym_obj.len() {
            self.sym_obj[k] = 0;
        }
        let pk_ptr = self.pkg;
        let pk = unsafe &*pk_ptr;
        if sym as usize >= pk.syms.len() {
            self.stop(EV_ERROR, "no such symbol");
            return self.result();
        }
        let s = pk.syms[sym as usize];
        if s.kind != SK_FUNC || s.def == NONE {
            self.stop(EV_FFI, pk.spell(s.name));
            return self.result();
        }
        self.tmp.truncate(0);
        for i in 0..args.len() {
            self.tmp.push(args[i]);
        }
        if self.enter(pk, s.def, NONE, T_NONE, 0) {
            self.exec(pk);
        }
        return self.result();
    }

    const fn pk(self: &Self) &Package {
        return unsafe &*self.pkg;
    }

    fn result(self: &mut Self) Outcome {
        return Outcome {
            kind: self.out.kind,
            msg: self.out.msg.clone(),
            loc: self.out.loc,
            top: self.out.top,
            value: self.out.value,
        };
    }

    fn stop(self: &mut Self, kind: u8, msg: str) bool {
        if self.out.kind == EV_OK {
            self.out.kind = kind;
            self.out.msg.push_str(msg);
            if self.frames.len() != 0 {
                self.out.loc = self.frame_loc(self.frames.len() - 1);
                self.out.top = self.frame_site(0);
            }
        }
        return false;
    }

    // The location of frame `fi`'s current instruction.
    const fn frame_loc(self: &Self, fi: usize) Loc {
        let f = self.frames[fi];
        let b = &self.pk().bodies[f.body as usize];
        let mut i: u32 = 0;
        if f.pc != 0 {
            i = f.pc - 1;
        }
        if i as usize < b.locs.len() {
            return b.lines[b.locs[i as usize] as usize];
        }
        return Loc { file: 0, line: 0, col: 0 };
    }

    // The location of frame `fi`'s current statement: its instruction's, or the call that instruction was
    // inlined from.
    const fn frame_site(self: &Self, fi: usize) Loc {
        let f = self.frames[fi];
        let b = &self.pk().bodies[f.body as usize];
        let i = if f.pc != 0 {
            f.pc - 1
        } else {
            0u32
        };
        if i as usize < b.inl.len() && b.inl[i as usize] != 0 {
            return b.lines[b.inl[i as usize] as usize];
        }
        return self.frame_loc(fi);
    }

    // The value words of body `bi`.
    fn words_of(self: &mut Self, pk: &Package, bi: u32) {
        if self.words[bi as usize].total != NONE {
            return;
        }
        let b = &pk.bodies[bi as usize];
        let ptr = self.ptr_bytes;
        let mut off = Vector::<u32>::with_capacity(b.insts.len() + b.params.len());
        let mut n: u32 = 0;
        for i in 0..b.insts.len() {
            off.push(n);
            // A checked operation's flag is the word after its value (of one word).
            n += value_words(b.insts[i].ty, ptr) + ast::pick(op_info(b.insts[i].op).form == F_OVF, 1u32, 0);
        }
        for i in 0..b.params.len() {
            off.push(n);
            n += value_words(b.params[i], ptr);
        }
        self.words[bi as usize] = Words { off: off, total: n };
    }

    // Push a frame for body `bi` with the arguments in `tmp` (one word each, wide values in order) as its
    // entry parameters; its result goes to the caller's word `ret_word`.
    fn enter(self: &mut Self, pk: &Package, bi: u32, ret_word: u32, ret_ty: u8, nfixed_words: u32) bool {
        if self.frames.len() as u32 >= self.max_depth {
            return self.stop(iri::IT_TRAP_BUDGET_DEPTH, "call depth exceeded");
        }
        self.words_of(pk, bi);
        if self.trace {
            for q in 0..pk.syms.len() {
                if pk.syms[q].def == bi && pk.syms[q].kind == SK_FUNC {
                    eprint("lir-trace {} {}", self.frames.len(), pk.spell(pk.syms[q].name));
                }
            }
            for q in 0..self.tmp.len() {
                eprint(" {}", self.tmp[q]);
            }
            eprint("\n");
        }
        let vbase = self.vals.len() as u32;
        let total = self.words[bi as usize].total;
        self.vals.resize_default(self.vals.len() + total as usize);
        let b = &pk.bodies[bi as usize];
        let obj0 = self.objs.len() as u32;
        let mark = self.stack.len() as u64;
        for k in 0..b.slots.len() {
            let sl = b.slots[k];
            let al = 1u64 << sl.align_log2 as u64;
            let base = self.stack.len() as u64 + al - 1 & ~(al - 1);
            self.stack.resize_default(base as usize + sl.size as usize);
            self.objs.push(Obj { base: base, size: sl.size, kind: OB_STACK, live: true, sym: NONE });
        }
        if self.stack.len() as u64 + self.heap.len() as u64 > self.max_bytes {
            return self.stop(iri::IT_TRAP_BUDGET_MEMORY, "memory budget exceeded");
        }
        let entry = b.blocks[0];
        let words = &self.words[bi as usize];
        let mut w: usize = 0;
        for k in 0..entry.param_len as u32 {
            let pi = entry.param_start + k;
            let at = vbase + words.off[b.insts.len() + pi as usize];
            let nw = value_words(b.params[pi as usize], self.ptr_bytes);
            for j in 0..nw {
                if w >= self.tmp.len() {
                    return self.stop(EV_ERROR, "a call passes fewer arguments than its callee takes");
                }
                self.vals[(at + j) as usize] = self.tmp[w];
                w += 1;
            }
        }
        // The words past the fixed parameters are the variadic arguments.
        let va = self.vargs.len() as u32;
        let nva = (self.tmp.len() - w) as u32;
        for j in w..self.tmp.len() {
            self.vargs.push(self.tmp[j]);
        }
        let _ = nfixed_words;
        self.frames.push(
            Frame {
                body: bi,
                pc: entry.start,
                vbase: vbase,
                obj0: obj0,
                stack_mark: mark,
                ret_word: ret_word,
                ret_ty: ret_ty,
                va: va,
                nva: nva,
                va_ty: self.vatys.len() as u32,
            },
        );
        return true;
    }

    // Leave the top frame: its slots die, its values and variadic words go, and its result (in `tmp`)
    // reaches the caller.
    fn leave(self: &mut Self, pk: &Package) {
        let f = self.frames[self.frames.len() - 1];
        let b = &pk.bodies[f.body as usize];
        for k in 0..b.slots.len() {
            self.objs.index_mut((f.obj0 + k as u32) as usize).live = false;
        }
        self.stack.truncate(f.stack_mark as usize);
        self.vals.truncate(f.vbase as usize);
        self.vargs.truncate(f.va as usize);
        self.vatys.truncate(f.va_ty as usize);
        self.frames.truncate(self.frames.len() - 1);
        if self.trace {
            eprint("lir-trace {} ret", self.frames.len());
            for q in 0..self.tmp.len() {
                eprint(" {}", self.tmp[q]);
            }
            eprint("\n");
        }
        if f.ret_word != NONE {
            for j in 0..self.tmp.len() {
                self.vals[f.ret_word as usize + j] = self.tmp[j];
            }
        } else if self.tmp.len() != 0 && self.frames.len() == 0 {
            self.out.value = self.tmp[0];
        }
    }

    // The first word of value `v` of the top frame.
    const fn word(self: &Self, f: &Frame, b: &Body, v: Value) u32 {
        let w = &self.words[f.body as usize];
        if (v & VPARAM) != 0 {
            return f.vbase + w.off[b.insts.len() + (v & ~VPARAM) as usize];
        }
        if (v & VFLAG) != 0 {
            return f.vbase + w.off[(v & ~VFLAG) as usize] + 1;
        }
        return f.vbase + w.off[v as usize];
    }

    const fn val(self: &Self, f: &Frame, b: &Body, v: Value) u64 {
        return self.vals[self.word(f, b, v) as usize];
    }

    fn exec(self: &mut Self, pk: &Package) {
        // Each step runs one instruction; the step budget bounds the loop (`step`).
        while self.frames.len() != 0 && self.out.kind == EV_OK {
            let _ = self.step(pk);
        }
    }

    fn step(self: &mut Self, pk: &Package) bool {
        let fi = self.frames.len() - 1;
        let f = self.frames[fi];
        let b = &pk.bodies[f.body as usize];
        let t = b.insts[f.pc as usize];
        // The budget counts the instructions the native code runs: a constant or an address the code
        // generators compute at each use (`codegen::live::remat_inst`), which the lowering defines in the
        // entry block, runs in none.
        let tls = t.op == O_SYMADDR && pk.syms[b.syms[t.a as usize] as usize].kind == SK_TLS;
        if t.op != O_ICONST && t.op != O_FCONST && t.op != O_SLOTADDR && (t.op != O_SYMADDR || tls) {
            self.steps += 1;
            if self.steps > self.max_steps {
                return self.stop(iri::IT_TRAP_BUDGET_STEPS, "step budget exceeded");
            }
        }
        self.frames.index_mut(fi).pc = f.pc + 1;
        let ptr = self.ptr_bytes;
        let dst = if t.ty != T_NONE {
            self.word(&f, b, f.pc)
        } else {
            NONE
        };
        let op = t.op;
        if op == O_ICONST || op == O_FCONST {
            self.vals[dst as usize] = t.b as u64 << 32 | t.a as u64;
            return true;
        }
        if op == O_WCONST {
            for k in 0..t.b {
                self.vals[(dst + k) as usize] = b.words[(t.a + k) as usize];
            }
            return true;
        }
        if op == O_SYMADDR {
            let o = self.sym_object(pk, b.syms[t.a as usize]);
            if o == 0 {
                return false;
            }
            self.vals[dst as usize] = (o as u64 << 32).wrapping_add(((t.b as i32) as i64) as u64);
            return true;
        }
        if op == O_SLOTADDR {
            self.vals[dst as usize] = (f.obj0 + t.a) as u64 << 32;
            return true;
        }
        if op >= O_ADD && op <= O_NOT {
            if is_vec(t.ty) {
                return self.vec_int(&f, b, t, dst);
            }
            if t.ty == T_I128 {
                return self.int128(&f, b, t, dst);
            }
            return self.int_op(
                op,
                t.ty,
                self.val(&f, b, t.a),
                if t.b != VNONE && op != O_NEG && op != O_NOT {
                    self.val(&f, b, t.b)
                } else {
                    0
                },
                dst,
            );
        }
        if op == O_SPLAT {
            let lb = type_bits(lane_type(t.ty), ptr);
            let x = self.val(&f, b, t.a);
            for k in 0..lanes(t.ty) {
                set_lane(&mut self.vals, dst, k, lb, x);
            }
            return true;
        }
        if op == O_VCMP {
            let vt = b.type_of(t.a);
            let lt = lane_type(vt);
            let lb = type_bits(lt, ptr);
            let wa = self.word(&f, b, t.a);
            let wb = self.word(&f, b, t.b);
            for k in 0..lanes(vt) {
                let x = get_lane(&self.vals, wa, k, lb);
                let y = get_lane(&self.vals, wb, k, lb);
                let holds = if is_float(lt) {
                    fcmp(t.aux, to_f64(lt, x), to_f64(lt, y))
                } else {
                    icmp(t.aux, lt, ptr, x, y)
                };
                set_lane(&mut self.vals, dst, k, lb, ast::pick(holds, ~0u64, 0u64));
            }
            return true;
        }
        if op == O_VEXTRACT {
            let vt = b.type_of(t.a);
            let wa = self.word(&f, b, t.a);
            self.vals[dst as usize] = get_lane(&self.vals, wa, t.aux, type_bits(lane_type(vt), ptr));
            return true;
        }
        if op == O_VINSERT {
            let wa = self.word(&f, b, t.a);
            let x = self.val(&f, b, t.b);
            self.copy_words(dst, wa, value_words(t.ty, ptr));
            set_lane(&mut self.vals, dst, t.aux, type_bits(lane_type(t.ty), ptr), x);
            return true;
        }
        if op == O_VZIPLO || op == O_VZIPHI {
            let lb = type_bits(lane_type(t.ty), ptr);
            let n = lanes(t.ty);
            let wa = self.word(&f, b, t.a);
            let wb = self.word(&f, b, t.b);
            let h = ast::pick(op == O_VZIPHI, n / 2, 0u32);
            for k in 0..n / 2 {
                let x = get_lane(&self.vals, wa, h + k, lb);
                let y = get_lane(&self.vals, wb, h + k, lb);
                set_lane(&mut self.vals, dst, 2 * k, lb, x);
                set_lane(&mut self.vals, dst, 2 * k + 1, lb, y);
            }
            return true;
        }
        if op == O_VUNZIP {
            let lb = type_bits(lane_type(t.ty), ptr);
            let n = lanes(t.ty);
            let wa = self.word(&f, b, t.a);
            let wb = self.word(&f, b, t.b);
            for k in 0..n {
                let j = 2 * k + t.aux as u32;
                let x = if j < n {
                    get_lane(&self.vals, wa, j, lb)
                } else {
                    get_lane(&self.vals, wb, j - n, lb)
                };
                set_lane(&mut self.vals, dst, k, lb, x);
            }
            return true;
        }
        if op == O_VSUMW || op == O_VDOT {
            let lb = type_bits(lane_type(t.ty), ptr);
            let nb = type_bits(lane_type(b.type_of(t.b)), ptr);
            let n = lanes(t.ty);
            let g = lanes(b.type_of(t.b)) / n;
            let wa = self.word(&f, b, t.a);
            let wb = self.word(&f, b, t.b);
            let wc = if op == O_VDOT {
                self.word(&f, b, t.c)
            } else {
                0u32
            };
            for k in 0..n {
                let mut x = get_lane(&self.vals, wa, k, lb);
                for j in 0..g {
                    let y = get_lane(&self.vals, wb, k * g + j, nb);
                    let addend = if op == O_VSUMW {
                        y
                    } else {
                        let z = get_lane(&self.vals, wc, k * g + j, nb);
                        ast::pick(
                            (t.aux & DOT_SIGNED) != 0,
                            sign_extend(y, nb).wrapping_mul(sign_extend(z, nb)) as u64,
                            y.wrapping_mul(z),
                        )
                    };
                    x = x.wrapping_add(addend);
                }
                set_lane(&mut self.vals, dst, k, lb, x);
            }
            return true;
        }
        if op == O_VMULW {
            let lb = type_bits(lane_type(t.ty), ptr);
            let nb = lb / 2;
            let h = ast::pick((t.aux & MULW_HIGH) != 0, lanes(t.ty), 0u32);
            let wa = self.word(&f, b, t.a);
            let wb = self.word(&f, b, t.b);
            for k in 0..lanes(t.ty) {
                let x = get_lane(&self.vals, wa, h + k, nb);
                let y = get_lane(&self.vals, wb, h + k, nb);
                let p = ast::pick((t.aux & MULW_SIGNED) != 0, (sign_extend(x, nb) * sign_extend(y, nb)) as u64, x * y);
                set_lane(&mut self.vals, dst, k, lb, p);
            }
            return true;
        }
        if op == O_HTOF {
            self.vals[dst as usize] = half_to_f32_bits(self.val(&f, b, t.a) as u32 & 0xFFFF);
            return true;
        }
        if op == O_FTOH {
            self.vals[dst as usize] = f32_bits_to_half(self.val(&f, b, t.a) as u32);
            return true;
        }
        if op == O_VSEL {
            let wm = self.word(&f, b, t.a);
            let wx = self.word(&f, b, t.b);
            let wy = self.word(&f, b, t.c);
            for q in 0..value_words(t.ty, ptr) {
                let m = self.vals[(wm + q) as usize];
                self.vals[(dst + q) as usize] = self.vals[(wx + q) as usize] & m | self.vals[(wy + q) as usize] & ~m;
            }
            return true;
        }
        if op == O_MULHU || op == O_MULHS {
            if is_vec(t.ty) {
                let lb = type_bits(lane_type(t.ty), ptr);
                let wa = self.word(&f, b, t.a);
                let wb = self.word(&f, b, t.b);
                for k in 0..lanes(t.ty) {
                    let r = mul_high(
                        op == O_MULHS,
                        get_lane(&self.vals, wa, k, lb),
                        get_lane(&self.vals, wb, k, lb),
                        lb,
                    );
                    set_lane(&mut self.vals, dst, k, lb, r);
                }
                return true;
            }
            self.vals[dst as usize] = mul_high(
                op == O_MULHS,
                self.val(&f, b, t.a),
                self.val(&f, b, t.b),
                type_bits(t.ty, ptr),
            );
            return true;
        }
        if op == O_BITREV {
            let bits = type_bits(t.ty, ptr);
            self.vals[dst as usize] = self.val(&f, b, t.a).reverse_bits() >> (64 - bits) as u64;
            return true;
        }
        if op == O_BSWAP {
            let bits = type_bits(t.ty, ptr);
            self.vals[dst as usize] = self.val(&f, b, t.a).swap_bytes() >> (64 - bits) as u64;
            return true;
        }
        if op == O_CLZ || op == O_CTZ || op == O_POPCNT {
            let bits = type_bits(t.ty, ptr);
            let x = trunc_bits(self.val(&f, b, t.a), bits);
            self.vals[dst as usize] = if op == O_POPCNT {
                x.count_ones() as u64
            } else if x == 0 {
                bits
            } else if op == O_CLZ {
                (x.leading_zeros() - (64 - bits as usize)) as u64
            } else {
                x.trailing_zeros() as u64
            };
            return true;
        }
        if op == O_ADDO || op == O_SUBO || op == O_MULO {
            let x = self.val(&f, b, t.a);
            let y = self.val(&f, b, t.b);
            self.vals[dst as usize + 1] = overflows(op, t.ty, ptr, t.aux == OV_SIGNED, x, y) as u64;
            return self.int_op(op - (O_ADDO - O_ADD), t.ty, x, y, dst);
        }
        if op == O_ICMP {
            let ty = b.type_of(t.a);
            if ty == T_I128 {
                let wa = self.word(&f, b, t.a);
                let wb = self.word(&f, b, t.b);
                self.vals[dst as usize] = icmp128(
                    t.aux,
                    self.vals[wa as usize],
                    self.vals[wa as usize + 1],
                    self.vals[wb as usize],
                    self.vals[wb as usize + 1],
                ) as u64;
                return true;
            }
            self.vals[dst as usize] = icmp(t.aux, ty, ptr, self.val(&f, b, t.a), self.val(&f, b, t.b)) as u64;
            return true;
        }
        if op == O_FCMP {
            let ty = b.type_of(t.a);
            self.vals[dst as usize] = fcmp(t.aux, to_f64(ty, self.val(&f, b, t.a)), to_f64(ty, self.val(&f, b, t.b))) as u64;
            return true;
        }
        if op >= O_FADD && op <= O_FNEG || op == O_FSQRT {
            if is_vec(t.ty) {
                return self.vec_float(&f, b, t, dst);
            }
            self.vals[dst as usize] = float_op(
                op,
                t.ty,
                self.val(&f, b, t.a),
                if op != O_FNEG && op != O_FSQRT {
                    self.val(&f, b, t.b)
                } else {
                    0
                },
            );
            return true;
        }
        if op >= O_SEXT && op <= O_INTTOPTR {
            return self.convert(&f, b, t, dst);
        }
        if op == O_SECRET || op == O_PUBLIC {
            self.copy_words(dst, self.word(&f, b, t.a), value_words(t.ty, ptr));
            return true;
        }
        if op == O_ASSUME {
            return true;
        }
        if op == O_PTRADD {
            let mut p = self.val(&f, b, t.a);
            if t.b != VNONE {
                let ix = sign_extend(self.val(&f, b, t.b), type_bits(b.type_of(t.b), ptr));
                p = p.wrapping_add((ix as u64).wrapping_mul(scale_of(t)));
            }
            self.vals[dst as usize] = p.wrapping_add(((t.c as i32) as i64) as u64);
            return true;
        }
        if op == O_LOAD || op == O_ALOAD {
            let p = self.val(&f, b, t.a).wrapping_add(((t.c as i32) as i64) as u64);
            if op == O_LOAD && (t.aux & MEM_BLOCK) != 0 {
                return self.load_block(p, t.ty, dst);
            }
            return self.load(p, t.ty, dst);
        }
        if op == O_STORE || op == O_ASTORE {
            let p = self.val(&f, b, t.a).wrapping_add(((t.c as i32) as i64) as u64);
            return self.store(p, b.type_of(t.b), self.word(&f, b, t.b));
        }
        if op == O_ARMW {
            let p = self.val(&f, b, t.a).wrapping_add(((t.c as i32) as i64) as u64);
            if !self.load(p, t.ty, dst) {
                return false;
            }
            let old = self.vals[dst as usize];
            let v = self.val(&f, b, t.b);
            let nv = switch t.aux >> 4 {
                ir::RMW_XCHG => v,
                ir::RMW_ADD => old.wrapping_add(v),
                ir::RMW_SUB => old.wrapping_sub(v),
                ir::RMW_AND => old & v,
                ir::RMW_OR => old | v,
                _ => old ^ v,
            };
            return self.store1(p, t.ty, trunc_bits(nv, type_bits(t.ty, ptr)));
        }
        if op == O_ACAS {
            let p = self.val(&f, b, t.a);
            let ty = b.type_of(t.b);
            let mut old: u64 = 0;
            if !self.load1(p, ty, &mut old) {
                return false;
            }
            let hit = old == self.val(&f, b, t.b);
            if hit && !self.store1(p, ty, self.val(&f, b, t.c)) {
                return false;
            }
            self.vals[dst as usize] = hit as u64;
            return true;
        }
        if op == O_FENCE || op == O_VAEND {
            return true;
        }
        if op == O_MEMCPY {
            return self.copy_bytes(self.val(&f, b, t.a), self.val(&f, b, t.b), self.val(&f, b, t.c));
        }
        if op == O_MEMSET {
            return self.set_bytes(self.val(&f, b, t.a), self.val(&f, b, t.b) as u8, self.val(&f, b, t.c));
        }
        if op == O_FMA {
            let x = self.val(&f, b, t.a);
            let y = self.val(&f, b, t.b);
            let z = self.val(&f, b, t.c);
            self.vals[dst as usize] = if t.ty == T_F32 {
                fl::f32_bits(
                    math::fmaf(fl::f32_from_bits(x as u32), fl::f32_from_bits(y as u32), fl::f32_from_bits(z as u32)),
                )
            } else {
                fl::f64_bits(math::fma(fl::f64_from_bits(x), fl::f64_from_bits(y), fl::f64_from_bits(z)))
            };
            return true;
        }
        if op == O_SELECT {
            let sw = self.word(&f, b, ast::pick(self.val(&f, b, t.a) != 0, t.b, t.c));
            self.copy_words(dst, sw, value_words(t.ty, ptr));
            return true;
        }
        if op == O_RETADDR {
            return self.stop(iri::IT_TRAP_UNSUPPORTED, "a return address has no evaluated value");
        }
        if op == O_SYS {
            // A spin hint and the barriers change no value; the processor's other operations the evaluator
            // does not model, as an extern call.
            if t.aux == SYS_SPIN || t.aux == SYS_BARRIER || t.aux == SYS_KEEP || sys_is_prefetch(t.aux) || t.aux == SYS_SFENCE {
                return true;
            }
            if t.aux == SYS_SVE {
                self.vals[dst as usize] = self.sve as u64;
                return true;
            }
            return self.stop(EV_FFI, "a system operation");
        }
        if op == O_ASM {
            // An empty template without outputs runs nothing (a compiler barrier); other machine code the
            // evaluator does not model, as an extern call.
            if asm_nout(b, t.c) == 0 && pk.spell(pk.msgs[b.msgs[asm_template(b, t.c) as usize] as usize]).trim().len() == 0 {
                return true;
            }
            return self.stop(EV_FFI, "inline assembly");
        }
        if op == O_CALL || op == O_CALLIND {
            return self.call(pk, &f, b, t, dst);
        }
        if op == O_VOP {
            return self.vop(&f, b, t, dst);
        }
        if op == O_VASTART {
            // A va_list holds the frame's first variadic word and the next one to read.
            return self.store1(self.val(&f, b, t.a), T_I64, f.va as u64 << 32);
        }
        if op == O_VAARG {
            let p = self.val(&f, b, t.a);
            let mut st: u64 = 0;
            if !self.load1(p, T_I64, &mut st) {
                return false;
            }
            let base = (st >> 32) as u32;
            let k = st as u32;
            let nw = value_words(t.ty, ptr);
            if base != f.va || k + nw > f.nva {
                return self.stop(EV_ERROR, "va_arg past the variadic arguments");
            }
            for j in 0..nw {
                self.vals[(dst + j) as usize] = self.vargs[(base + k + j) as usize];
            }
            return self.store1(p, T_I64, base as u64 << 32 | (k + nw) as u64);
        }
        if op == O_JMP {
            return self.take(&f, b, t.a);
        }
        if op == O_BR {
            return self.take(&f, b, ast::pick(self.val(&f, b, t.a) != 0, t.b, t.c));
        }
        if op == O_SWITCH {
            let v = self.val(&f, b, t.a);
            let bits = type_bits(b.type_of(t.a), ptr);
            for k in 0..t.aux as u32 {
                if trunc_bits(b.words[(t.b + k) as usize], bits) == v {
                    return self.take(&f, b, b.switch_edge(t, k));
                }
            }
            return self.take(&f, b, b.switch_edge(t, t.aux));
        }
        if op == O_RET {
            self.tmp.truncate(0);
            if t.a != VNONE {
                let w = self.word(&f, b, t.a);
                for k in 0..value_words(b.type_of(t.a), ptr) {
                    self.tmp.push(self.vals[(w + k) as usize]);
                }
            }
            self.leave(pk);
            return true;
        }
        if op == O_PANIC {
            let m = pk.spell(pk.msgs[b.msgs[t.a as usize] as usize]);
            if t.b == VNONE {
                return self.stop(iri::IT_TRAP_PANIC, m);
            }
            let lane = self.val(&f, b, t.b).trailing_zeros();
            return self.stop(iri::IT_TRAP_PANIC, format("lane {}: {}", lane, m).as_str());
        }
        if op == O_UNREACHABLE {
            return self.stop(EV_ERROR, "unreachable reached");
        }
        return self.stop(EV_ERROR, "an unknown opcode");
    }

    // Take edge `e` of the top frame: its arguments (read first) become its target's parameters.
    fn take(self: &mut Self, f: &Frame, b: &Body, e: u32) bool {
        let tb = b.edge_target(e);
        let blk = b.blocks[tb as usize];
        let ptr = self.ptr_bytes;
        self.tmp.truncate(0);
        for k in 0..b.edge_nargs(e) {
            let v = b.edge_arg(e, k);
            let w = self.word(f, b, v);
            for j in 0..value_words(b.type_of(v), ptr) {
                self.tmp.push(self.vals[(w + j) as usize]);
            }
        }
        let mut x: usize = 0;
        for k in 0..blk.param_len as u32 {
            let pv = VPARAM | blk.param_start + k;
            let w = self.word(f, b, pv);
            for j in 0..value_words(b.params[(blk.param_start + k) as usize], ptr) {
                self.vals[(w + j) as usize] = self.tmp[x];
                x += 1;
            }
        }
        self.frames.index_mut(self.frames.len() - 1).pc = blk.start;
        return true;
    }

    // A 128-bit integer operation: each value is two words, the low one first.
    fn int128(self: &mut Self, f: &Frame, b: &Body, t: Inst, dst: u32) bool {
        let op = t.op;
        let wa = self.word(f, b, t.a);
        let xl = self.vals[wa as usize];
        let xh = self.vals[wa as usize + 1];
        let mut yl: u64 = 0;
        let mut yh: u64 = 0;
        if op != O_NEG && op != O_NOT {
            let wb = self.word(f, b, t.b);
            yl = self.vals[wb as usize];
            yh = self.vals[wb as usize + 1];
        }
        let (trap, rl, rh) = int128_fold(op, xl, xh, yl, yh);
        if trap == FOLD_DIV_ZERO {
            return self.stop(iri::IT_TRAP_UB_DIV_ZERO, "division by zero");
        }
        if trap == FOLD_OVERFLOW {
            return self.stop(iri::IT_TRAP_UB_OVERFLOW, "arithmetic overflow");
        }
        if trap == FOLD_SHIFT {
            return self.stop(iri::IT_TRAP_UB_SHIFT, "shift out of range");
        }
        self.vals[dst as usize] = rl;
        self.vals[dst as usize + 1] = rh;
        return true;
    }

    fn int_op(self: &mut Self, op: u8, ty: u8, x: u64, y: u64, dst: u32) bool {
        let mut r: u64 = 0;
        let trap = int_fold(op, ty, self.ptr_bytes, x, y, &mut r);
        if trap == FOLD_DIV_ZERO {
            return self.stop(iri::IT_TRAP_UB_DIV_ZERO, "division by zero");
        }
        if trap == FOLD_OVERFLOW {
            return self.stop(iri::IT_TRAP_UB_OVERFLOW, "arithmetic overflow");
        }
        if trap == FOLD_SHIFT {
            return self.stop(iri::IT_TRAP_UB_SHIFT, "shift out of range");
        }
        self.vals[dst as usize] = r;
        return true;
    }

    fn convert(self: &mut Self, f: &Frame, b: &Body, t: Inst, dst: u32) bool {
        let ptr = self.ptr_bytes;
        let from = b.type_of(t.a);
        if is_vec(from) && t.op != O_BITCAST {
            return self.vec_convert(f, b, t, dst);
        }
        if t.op == O_BITCAST {
            let w = self.word(f, b, t.a);
            for k in 0..value_words(t.ty, ptr) {
                self.vals[(dst + k) as usize] = self.vals[(w + k) as usize];
            }
            return true;
        }
        let x = self.val(f, b, t.a);
        if t.ty == T_I128 && (t.op == O_SEXT || t.op == O_ZEXT) {
            // The low word extended to 64 bits, the high word its sign or 0.
            let fb = type_bits(from, ptr);
            let lo = if t.op == O_SEXT {
                sign_extend(x, fb) as u64
            } else {
                trunc_bits(x, fb)
            };
            self.vals[dst as usize] = lo;
            self.vals[dst as usize + 1] = ast::pick(t.op == O_SEXT && lo >> 63 != 0, 0xFFFFFFFFFFFFFFFFu64, 0);
            return true;
        }
        if from == T_I128 && t.op == O_TRUNC {
            self.vals[dst as usize] = trunc_bits(x, type_bits(t.ty, ptr));
            return true;
        }
        if from == T_I128 || t.ty == T_I128 {
            return self.stop(EV_ERROR, "an i128 float conversion is not evaluated");
        }
        let mut r: u64 = 0;
        if !scalar_convert(t.op, t.aux, from, t.ty, ptr, x, &mut r) {
            return self.stop(iri::IT_TRAP_UB_OVERFLOW, "arithmetic overflow");
        }
        self.vals[dst as usize] = r;
        return true;
    }

    // ---- Memory ----

    // The object and offset of pointer `p` for an access of `n` bytes, or an error stop.
    fn locate(self: &mut Self, p: u64, n: u64, out_base: &mut u64, heap: &mut bool) bool {
        let o = (p >> 32) as u32;
        let off = p & 0xFFFFFFFF;
        if o == 0 {
            return self.stop(iri::IT_TRAP_UB_NULL_DEREF, "null dereference");
        }
        if o as usize >= self.objs.len() {
            return self.stop(iri::IT_TRAP_UB_OOB, "out-of-bounds access");
        }
        let ob = self.objs[o as usize];
        if ob.kind == OB_DATA && !ob.live {
            return self.stop(iri::IT_TRAP_UB_OOB, "out-of-bounds access");
        }
        if !ob.live {
            return self.stop(
                iri::IT_TRAP_UB_USE_AFTER_FREE,
                ast::pick(ob.kind == OB_STACK, "use after return", "use after free"),
            );
        }
        if off + n > ob.size {
            return self.stop(iri::IT_TRAP_UB_OOB, "out-of-bounds access");
        }
        *out_base = ob.base + off;
        *heap = ob.kind != OB_STACK;
        return true;
    }

    // Read a value of type `ty` at `p` into the words from `dst`.
    fn load(self: &mut Self, p: u64, ty: u8, dst: u32) bool {
        let n = type_bytes(ty, self.ptr_bytes) as u64;
        return self.load_bytes(p, ty, dst, n);
    }

    // `load` of a MEM_BLOCK vector: the bytes of the object of its first byte, 0 for those past its end.
    fn load_block(self: &mut Self, p: u64, ty: u8, dst: u32) bool {
        let n = type_bytes(ty, self.ptr_bytes) as u64;
        let o = (p >> 32) as usize;
        let off = p & 0xFFFFFFFF;
        let have = if o != 0 && o < self.objs.len() && off < self.objs[o].size {
            n.min(self.objs[o].size - off)
        } else {
            n
        };
        return self.load_bytes(p, ty, dst, have);
    }

    // `load` of the first `have` bytes of the value, the rest 0.
    fn load_bytes(self: &mut Self, p: u64, ty: u8, dst: u32, have: u64) bool {
        let ptr = self.ptr_bytes;
        let n = type_bytes(ty, ptr) as u64;
        let mut base: u64 = 0;
        let mut heap = false;
        if !self.locate(p, have, &mut base, &mut heap) {
            return false;
        }
        let nw = value_words(ty, ptr);
        for k in 0..nw {
            let mut w: u64 = 0;
            let lo = k as u64 * 8;
            let hi = ast::pick(lo + 8 < n, lo + 8, n);
            let mut j = hi;
            while j > lo {
                j -= 1;
                let byte = if j >= have {
                    0u8
                } else if heap {
                    self.heap[(base + j) as usize]
                } else {
                    self.stack[(base + j) as usize]
                };
                w = w << 8 | byte as u64;
            }
            self.vals[(dst + k) as usize] = w;
        }
        return true;
    }

    const fn copy_words(self: &mut Self, dst: u32, src: u32, nw: u32) {
        for k in 0..nw {
            self.vals[(dst + k) as usize] = self.vals[(src + k) as usize];
        }
    }

    fn load1(self: &mut Self, p: u64, ty: u8, out: &mut u64) bool {
        let w0 = self.vals.len() as u32;
        self.vals.push(0);
        let ok = self.load(p, ty, w0);
        *out = self.vals[w0 as usize];
        self.vals.truncate(w0 as usize);
        return ok;
    }

    fn store1(self: &mut Self, p: u64, ty: u8, v: u64) bool {
        self.tmp.truncate(0);
        self.tmp.push(v);
        return self.store_words(p, ty);
    }

    const fn mem_get(self: &Self, heap: bool, at: u64) u8 {
        if heap {
            return self.heap[at as usize];
        }
        return self.stack[at as usize];
    }

    const fn mem_put(self: &mut Self, heap: bool, at: u64, v: u8) {
        if heap {
            self.heap[at as usize] = v;
        } else {
            self.stack[at as usize] = v;
        }
    }

    // Write the value of type `ty` in the words from `src` at `p`.
    fn store(self: &mut Self, p: u64, ty: u8, src: u32) bool {
        let nw = value_words(ty, self.ptr_bytes);
        self.tmp.truncate(0);
        for k in 0..nw {
            self.tmp.push(self.vals[(src + k) as usize]);
        }
        return self.store_words(p, ty);
    }

    // Write the value of type `ty` in `tmp` at `p`.
    fn store_words(self: &mut Self, p: u64, ty: u8) bool {
        let n = type_bytes(ty, self.ptr_bytes) as u64;
        let mut base: u64 = 0;
        let mut heap = false;
        if !self.locate(p, n, &mut base, &mut heap) {
            return false;
        }
        for j in 0..n {
            self.mem_put(heap, base + j, (self.tmp[(j / 8) as usize] >> j % 8 * 8) as u8);
        }
        return true;
    }

    fn byte_at(self: &mut Self, p: u64, out: &mut u8) bool {
        let mut base: u64 = 0;
        let mut heap = false;
        if !self.locate(p, 1, &mut base, &mut heap) {
            return false;
        }
        *out = self.mem_get(heap, base);
        return true;
    }

    // Copy `n` bytes from `src` to `dst`; the regions may overlap (memmove), and a zero count touches
    // nothing.
    fn copy_bytes(self: &mut Self, dst: u64, src: u64, n: u64) bool {
        if n == 0 {
            return true;
        }
        let mut sb: u64 = 0;
        let mut sh = false;
        let mut db: u64 = 0;
        let mut dh = false;
        if !self.locate(src, n, &mut sb, &mut sh) || !self.locate(dst, n, &mut db, &mut dh) {
            return false;
        }
        // Within one arena, copy away from the overlap: forward when the destination is below the source.
        let back = sh == dh && db > sb;
        for k in 0..n {
            let j = ast::pick(back, n - 1 - k, k);
            let c = self.mem_get(sh, sb + j);
            self.mem_put(dh, db + j, c);
        }
        return true;
    }

    fn set_bytes(self: &mut Self, dst: u64, v: u8, n: u64) bool {
        if n == 0 {
            return true;
        }
        let mut db: u64 = 0;
        let mut dh = false;
        if !self.locate(dst, n, &mut db, &mut dh) {
            return false;
        }
        for j in 0..n {
            self.mem_put(dh, db + j, v);
        }
        return true;
    }

    // A new heap object of `n` bytes, zeroed; its pointer, 0 past the memory budget.
    fn heap_new(self: &mut Self, n: u64, kind: u8, sym: u32) u64 {
        if self.stack.len() as u64 + self.heap.len() as u64 + n > self.max_bytes || n > 0xFFFFFFFF {
            let _ = self.stop(iri::IT_TRAP_BUDGET_MEMORY, "memory budget exceeded");
            return 0;
        }
        let base = self.heap.len() as u64 + 15 & ~15u64;
        self.heap.resize_default((base + n) as usize);
        self.objs.push(Obj { base: base, size: n, kind: kind, live: true, sym: sym });
        return (self.objs.len() - 1) as u64 << 32;
    }

    // The object of symbol `s`, made on first use: a function's (no bytes), or a data symbol's with its
    // initial bytes and relocations; 0 after an error stop (an extern data symbol).
    fn sym_object(self: &mut Self, pk: &Package, s: u32) u32 {
        if self.sym_obj[s as usize] != 0 {
            return self.sym_obj[s as usize];
        }
        let sy = pk.syms[s as usize];
        if sy.kind == SK_FUNC {
            self.objs.push(Obj { base: 0, size: 0, kind: OB_FUNC, live: true, sym: s });
            self.sym_obj[s as usize] = self.objs.len() as u32 - 1;
            return self.sym_obj[s as usize];
        }
        if sy.def == NONE {
            let _ = self.stop(EV_FFI, pk.spell(sy.name));
            return 0;
        }
        let d = pk.data[sy.def as usize];
        let p = self.heap_new(d.size, OB_DATA, s);
        if p == 0 {
            return 0;
        }
        let o = (p >> 32) as u32;
        self.sym_obj[s as usize] = o;
        let base = self.objs[o as usize].base;
        for j in 0..d.nbytes {
            self.heap[(base + j as u64) as usize] = pk.bytes[(d.bytes + j) as usize];
        }
        for k in 0..d.nrelocs {
            let r = pk.relocs[(d.relocs + k) as usize];
            let to = self.sym_object(pk, r.sym);
            if to == 0 {
                return 0;
            }
            self.tmp.truncate(0);
            self.tmp.push((to as u64 << 32).wrapping_add(r.addend as u64));
            if !self.store_words(p + r.offset as u64, T_PTR) {
                return 0;
            }
        }
        if d.readonly {
            // Read-only data stays readable; a store through it is a constant's mutation, which the
            // lowering never emits.
        }
        return o;
    }

    // ---- Calls ----

    fn call(self: &mut Self, pk: &Package, f: &Frame, b: &Body, t: Inst, dst: u32) bool {
        let ptr = self.ptr_bytes;
        let mut s: u32 = NONE;
        if t.op == O_CALL {
            s = b.syms[t.a as usize];
        } else {
            let pv = self.val(f, b, t.a);
            let o = (pv >> 32) as u32;
            if o == 0 || o as usize >= self.objs.len() || self.objs[o as usize].kind != OB_FUNC || (pv & 0xFFFFFFFF) != 0 {
                return self.stop(iri::IT_TRAP_UB_NULL_DEREF, "a call through a pointer to no function");
            }
            s = self.objs[o as usize].sym;
        }
        self.tmp.truncate(0);
        for k in 0..t.aux as u32 {
            let v = b.pool[(t.c + k) as usize];
            let w = self.word(f, b, v);
            for j in 0..value_words(b.type_of(v), ptr) {
                self.tmp.push(self.vals[(w + j) as usize]);
            }
        }
        // A routine the interpreter models runs as modeled, even where the package defines it (the
        // runtime's allocator and traps are Super-C).
        let sy = pk.syms[s as usize];
        let ic = self.icode[s as usize];
        if ic != Ic::NONE {
            return self.intercept(ic, pk.spell(sy.name), t.ty, dst);
        }
        if sy.def != NONE && sy.kind == SK_FUNC {
            return self.enter(pk, sy.def, dst, t.ty, 0);
        }
        return self.stop(EV_FFI, pk.spell(sy.name));
    }

    // The routines the interpreter models (`icode_of`): the C heap and memory routines, the traps, the
    // runtime's arithmetic and bit-count primitives, and libm.
    // Value word `dst` (NONE: an unused result) takes `v`.
    const fn put(self: &mut Self, dst: u32, v: u64) {
        if dst != NONE {
            self.vals[dst as usize] = v;
        }
    }

    // An arm64 SHA3 or SHA512 instruction's intrinsic (`Ic::A64_CRYPTO`) on the argument words in `tmp`:
    // 16-byte vectors of two words each (lane 0 first), `vxarq_u64`'s rotation last. Arm's pseudocode;
    // the two-word result at `dst`.
    fn a64_crypto(self: &mut Self, name0: str, dst: u32) bool {
        let name = if name0.starts_with("__sc_x_") {
            name0.slice(7, name0.len())
        } else {
            name0
        };
        let w = self.tmp.as_slice();
        let mut r: [u64; 2] = [0, 0];
        for k in 0..2usize {
            if name == "veor3q_u8" {
                r[k] = w[k] ^ w[2 + k] ^ w[4 + k];
            } else if name == "vbcaxq_u8" {
                r[k] = w[k] ^ w[2 + k] & ~w[4 + k];
            } else if name == "vrax1q_u64" {
                r[k] = w[k] ^ w[2 + k].rotate_left(1);
            } else if name == "vxarq_u64" {
                r[k] = (w[k] ^ w[2 + k]).rotate_right((w[4] & 63) as u32);
            } else if name == "vsha512su0q_u64" {
                let x = if k == 0 {
                    w[1]
                } else {
                    w[2]
                };
                r[k] = w[k].wrapping_add(x.rotate_right(1) ^ x.rotate_right(8) ^ x >> 7);
            } else if name == "vsha512su1q_u64" {
                let x = w[2 + k];
                r[k] = w[k].wrapping_add(x.rotate_right(19) ^ x.rotate_right(61) ^ x >> 6).wrapping_add(w[4 + k]);
            }
        }
        if name == "vsha512hq_u64" {
            let s1 = fn(x: u64) u64 {
                return x.rotate_right(14) ^ x.rotate_right(18) ^ x.rotate_right(41);
            };
            r[1] = (w[5] & w[2] ^ ~w[5] & w[3]).wrapping_add(s1(w[5])).wrapping_add(w[1]);
            let t = r[1].wrapping_add(w[4]);
            r[0] = (t & w[5] ^ ~t & w[2]).wrapping_add(s1(t)).wrapping_add(w[0]);
        } else if name == "vsha512h2q_u64" {
            let s0 = fn(x: u64) u64 {
                return x.rotate_right(28) ^ x.rotate_right(34) ^ x.rotate_right(39);
            };
            let maj = fn(x: u64, y: u64, z: u64) u64 {
                return x & y | (x | y) & z;
            };
            r[1] = maj(w[2], w[5], w[4]).wrapping_add(s0(w[4])).wrapping_add(w[1]);
            r[0] = maj(r[1], w[4], w[5]).wrapping_add(s0(r[1])).wrapping_add(w[0]);
        }
        if dst != NONE {
            self.vals[dst as usize] = r[0];
            self.vals[dst as usize + 1] = r[1];
        }
        return true;
    }

    fn intercept(self: &mut Self, ic: u8, name: str, rt: u8, dst: u32) bool {
        if ic == Ic::A64_CRYPTO {
            return self.a64_crypto(name, dst);
        }
        // Every modeled routine takes at most four words.
        let n = self.tmp.len();
        let mut args: [u64; 4] = [0, 0, 0, 0];
        for k in 0..n.min(4) {
            args[k] = self.tmp[k];
        }
        switch ic {
            Ic::MALLOC | Ic::ALIGNED | Ic::CALLOC => {
                let sz = ast::pick(ic == Ic::CALLOC, args[0].wrapping_mul(args[1]), args[0]);
                self.count_alloc(sz);
                let p = self.heap_new(sz, OB_HEAP, NONE);
                self.put(dst, p);
                return p != 0;
            },
            Ic::ACCT_ON => {
                self.acct_on = args[0] as u32 != 0;
                return true;
            },
            Ic::ACCT_ENABLED => {
                self.put(dst, self.acct_on as u64);
                return true;
            },
            Ic::ACCT_SNAPSHOT => {
                // calls, bytes, one thread, no shared line.
                let words: [u64; 4] = [self.acct_calls, self.acct_bytes, 1, 0];
                for k in 0..4u64 {
                    if !self.store1(args[0] + k * 8, T_I64, words[k as usize]) {
                        return false;
                    }
                }
                return true;
            },
            Ic::REALLOC => {
                self.count_alloc(args[1]);
                let old = args[0];
                let np = self.heap_new(args[1], OB_HEAP, NONE);
                if np == 0 {
                    return false;
                }
                if old != 0 {
                    let o = (old >> 32) as u32;
                    if o as usize >= self.objs.len() || self.objs[o as usize].kind != OB_HEAP || (old & 0xFFFFFFFF) != 0 {
                        return self.stop(iri::IT_TRAP_UB_OOB, "realloc of no heap block");
                    }
                    if !self.objs[o as usize].live {
                        return self.stop(iri::IT_TRAP_UB_USE_AFTER_FREE, "use after free");
                    }
                    if !self.copy_bytes(np, old, self.objs[o as usize].size.min(args[1])) {
                        return false;
                    }
                    self.objs.index_mut(o as usize).live = false;
                }
                self.put(dst, np);
                return true;
            },
            Ic::FREE => {
                let p = args[0];
                if p == 0 {
                    return true;
                }
                let o = (p >> 32) as u32;
                if o as usize >= self.objs.len() || self.objs[o as usize].kind != OB_HEAP || (p & 0xFFFFFFFF) != 0 {
                    return self.stop(iri::IT_TRAP_UB_OOB, "free of no heap block");
                }
                if !self.objs[o as usize].live {
                    return self.stop(iri::IT_TRAP_UB_DOUBLE_FREE, "double free");
                }
                self.objs.index_mut(o as usize).live = false;
                return true;
            },
            Ic::MEMCPY | Ic::MEMSET => {
                self.put(dst, args[0]);
                return if ic == Ic::MEMCPY {
                    self.copy_bytes(args[0], args[1], args[2])
                } else {
                    self.set_bytes(args[0], args[1] as u8, args[2])
                };
            },
            Ic::MEMCMP => {
                let mut r: i32 = 0;
                for j in 0..args[2] {
                    let mut x: u8 = 0;
                    let mut y: u8 = 0;
                    if !self.byte_at(args[0] + j, &mut x) || !self.byte_at(args[1] + j, &mut y) {
                        return false;
                    }
                    if x != y {
                        r = ast::pick(x < y, -1i32, 1);
                        break;
                    }
                }
                self.put(dst, r as u32);
                return true;
            },
            Ic::STRLEN => {
                let mut m = String::new();
                if !self.cstring(args[0], &mut m) {
                    return false;
                }
                self.put(dst, m.len() as u64);
                return true;
            },
            Ic::STRCMP => {
                let mut x = String::new();
                let mut y = String::new();
                if !self.cstring(args[0], &mut x) || !self.cstring(args[1], &mut y) {
                    return false;
                }
                let r: i32 = ast::pick(x.as_str() < y.as_str(), -1i32, ast::pick(x.as_str() == y.as_str(), 0i32, 1i32));
                self.put(dst, r as u32);
                return true;
            },
            Ic::ABORT => {
                return self.stop(iri::IT_TRAP_PANIC, "abort reached at compile time");
            },
            Ic::PANIC => {
                let mut m = String::new();
                if !self.cstring(args[0], &mut m) {
                    return false;
                }
                return self.stop(iri::IT_TRAP_PANIC, &m);
            },
            Ic::PANIC_STR => {
                let mut m = String::new();
                for j in 0..args[1] {
                    let mut c: u8 = 0;
                    if !self.byte_at(args[0] + j, &mut c) {
                        return false;
                    }
                    m.push_byte(c);
                }
                return self.stop(iri::IT_TRAP_PANIC, &m);
            },
            Ic::ASSERT => {
                return self.stop(iri::IT_TRAP_PANIC, "assertion failed");
            },
            Ic::TRAP_ORDER => {
                return self.stop(iri::IT_TRAP_PANIC, "invalid memory order");
            },
            Ic::INDEX_BOUNDS => {
                let m = format("index out of bounds: the index is {} but the length is {}", args[0], args[1]);
                return self.stop(iri::IT_TRAP_UB_OOB, &m);
            },
            Ic::VEC_BOUNDS => {
                let m = format("index out of bounds: {} lanes from {} but the length is {}", args[0], args[1], args[2]);
                return self.stop(iri::IT_TRAP_UB_OOB, &m);
            },
            Ic::LANE_BOUNDS => {
                let mut m = format("lane {}: index out of bounds: the index is {}", args[0], args[1]);
                if (args[3] & 1) != 0 {
                    m.format_into(" + {}", args[0]);
                }
                m.format_into(" but the length is {}", args[2]);
                return self.stop(iri::IT_TRAP_UB_OOB, &m);
            },
            Ic::LANE_PANIC => {
                let mut t = String::new();
                if !self.cstring(args[1], &mut t) {
                    return false;
                }
                let m = format("lane {}: {}", args[0], t.as_str());
                return self.stop(iri::IT_TRAP_PANIC, &m);
            },
            Ic::ZST_DIFF => {
                return self.stop(iri::IT_TRAP_PANIC, "pointer distance on a zero-sized element type");
            },
            Ic::OVERFLOW => {
                return self.stop(iri::IT_TRAP_UB_OVERFLOW, "arithmetic overflow");
            },
            Ic::DIV_ZERO => {
                return self.stop(iri::IT_TRAP_UB_DIV_ZERO, "division by zero");
            },
            Ic::ZERO | Ic::PREEMPT => {
                self.put(dst, ast::pick(ic == Ic::ZERO, 0u64, 2048u64));
                return true;
            },
            Ic::WRAP => {
                let x = args[0];
                let y = args[1];
                let rv = switch name {
                    "sc_mulo_u64" => ov64(O_MULO, false, x, y) as u64,
                    "sc_mulo_i64" => ov64(O_MULO, true, x, y) as u64,
                    "sc_wadd64" => x.wrapping_add(y),
                    "sc_wsub64" => x.wrapping_sub(y),
                    "sc_wmul64" => x.wrapping_mul(y),
                    "sc_wshl64" => x.wrapping_shl(y as u32),
                    "sc_wshr64" => x.wrapping_shr(y as u32),
                    _ => (x as i64).wrapping_shr(y as u32) as u64,
                };
                self.put(dst, rv);
                return true;
            },
            Ic::BITS => {
                let x = args[0];
                let rv = (switch name {
                    "sc_ctz64" => x.trailing_zeros(),
                    "sc_clz64" => x.leading_zeros(),
                    _ => x.count_ones(),
                }) as u64;
                self.put(dst, rv);
                return true;
            },
            _ => {},
        }
        // libm: a trailing `f` selects the f32 function.
        let f32suf = name.len() > 1 && name.ends_with("f") && rt == T_F32;
        let base = if f32suf {
            name.slice(0, name.len() - 1)
        } else {
            name
        };
        if (rt == T_F32 || rt == T_F64) && n >= 1 && n <= 3 {
            let mut x: [f64; 3] = [0.0, 0.0, 0.0];
            for k in 0..n {
                x[k] = if f32suf {
                    fl::f32_from_bits(args[k] as u32)
                } else {
                    fl::f64_from_bits(args[k])
                };
            }
            let mut r = iri::DblRes { ok: false, v: 0.0 };
            if n == 1 {
                r = if f32suf {
                    iri::libm1f(base, x[0] as f32)
                } else {
                    iri::libm1(base, x[0])
                };
            } else if n == 2 {
                r = if f32suf {
                    iri::libm2f(base, x[0] as f32, x[1] as f32)
                } else {
                    iri::libm2(base, x[0], x[1])
                };
            } else if base == "fma" {
                r = iri::DblRes {
                    ok: true,
                    v: if f32suf {
                        math::fmaf(x[0] as f32, x[1] as f32, x[2] as f32)
                    } else {
                        math::fma(x[0], x[1], x[2])
                    },
                };
            }
            if r.ok {
                let rv = if f32suf {
                    fl::f32_bits(r.v as f32) as u64
                } else {
                    fl::f64_bits(r.v)
                };
                self.put(dst, rv);
                return true;
            }
        }
        return self.stop(EV_FFI, name);
    }

    // The NUL-terminated string at `p` into `out`.
    fn cstring(self: &mut Self, p: u64, out: &mut String) bool {
        // An offset has 32 bits, so a string ends, or leaves its object, within 2^32 bytes.
        for k in 0..0x100000000u64 {
            let mut c: u8 = 0;
            if !self.byte_at(p + k, &mut c) {
                return false;
            }
            if c == 0 {
                return true;
            }
            out.push_byte(c);
        }
        return self.stop(iri::IT_TRAP_UB_OOB, "out-of-bounds access");
    }

    // ---- Vectors ----

    fn vec_int(self: &mut Self, f: &Frame, b: &Body, t: Inst, dst: u32) bool {
        let ptr = self.ptr_bytes;
        let lt = lane_type(t.ty);
        let n = lanes(t.ty);
        let lb = type_bits(lt, ptr);
        let wa = self.word(f, b, t.a);
        let wb = if t.b != VNONE && t.op != O_NEG && t.op != O_NOT {
            self.word(f, b, t.b)
        } else {
            NONE
        };
        let w0 = self.vals.len() as u32;
        self.vals.push(0);
        for k in 0..n {
            let x = get_lane(&self.vals, wa, k, lb);
            let y = if wb != NONE {
                get_lane(&self.vals, wb, k, lb)
            } else {
                0
            };
            if !self.int_op(t.op, lt, x, y, w0) {
                return false;
            }
            let r = self.vals[w0 as usize];
            set_lane(&mut self.vals, dst, k, lb, r);
        }
        self.vals.truncate(w0 as usize);
        return true;
    }

    const fn vec_float(self: &mut Self, f: &Frame, b: &Body, t: Inst, dst: u32) bool {
        let lt = lane_type(t.ty);
        let n = lanes(t.ty);
        let lb = type_bits(lt, 8);
        let wa = self.word(f, b, t.a);
        let wb = if t.op != O_FNEG && t.op != O_FSQRT {
            self.word(f, b, t.b)
        } else {
            NONE
        };
        for k in 0..n {
            let x = get_lane(&self.vals, wa, k, lb);
            let y = if wb != NONE {
                get_lane(&self.vals, wb, k, lb)
            } else {
                0
            };
            set_lane(&mut self.vals, dst, k, lb, float_op(t.op, lt, x, y));
        }
        return true;
    }

    fn vec_convert(self: &mut Self, f: &Frame, b: &Body, t: Inst, dst: u32) bool {
        let from = b.type_of(t.a);
        let fl = lane_type(from);
        let tl = lane_type(t.ty);
        let n = lanes(from);
        let wa = self.word(f, b, t.a);
        let fb = type_bits(fl, 8);
        let tb = type_bits(tl, 8);
        for k in 0..n {
            let mut r: u64 = 0;
            if !scalar_convert(t.op, t.aux, fl, tl, 8, get_lane(&self.vals, wa, k, fb), &mut r) {
                return self.stop(iri::IT_TRAP_UB_OVERFLOW, "arithmetic overflow");
            }
            set_lane(&mut self.vals, dst, k, tb, r);
        }
        return true;
    }

    // ---- Vector operations ----

    // A `vop`: the portable vector operation of its code over its operands' lanes, as the CTFE
    // interpreter's lane rules define it; a lane that traps traps at the lowest lane.
    fn vop(self: &mut Self, f: &Frame, b: &Body, t: Inst, dst: u32) bool {
        let code = (t.aux & VOP_CODE) as u32;
        let sg = (t.aux & VOP_SIGNED) != 0;
        let dsg = (t.aux & VOP_DSIGNED) != 0;
        let mut w: [u32; 4] = [0, 0, 0, 0];
        let mut ty: [u8; 4] = [T_NONE, T_NONE, T_NONE, T_NONE];
        for k in 0..ast::pick(t.b < 4, t.b, 4) {
            let v = b.pool[(t.a + k) as usize];
            w[k as usize] = self.word(f, b, v);
            ty[k as usize] = b.type_of(v);
        }
        if code == core::OP_CAST {
            return self.vcast(t, w[0], ty[0], dst);
        }
        if code == core::OP_REM && is_vec(ty[0]) && is_float(lane_type(ty[0])) {
            let lt = lane_type(ty[0]);
            let lb = type_bits(lt, 8);
            for i in 0..lanes(ty[0]) {
                let x = to_f64(lt, get_lane(&self.vals, w[0], i, lb));
                let y = to_f64(lt, get_lane(&self.vals, w[1], i, lb));
                let r = if lt == T_F32 {
                    iri::libm2f("fmodf", x as f32, y as f32).v
                } else {
                    iri::libm2("fmod", x, y).v
                };
                set_lane(&mut self.vals, dst, i, lb, from_f64(lt, r));
            }
            return true;
        }
        if (code == core::OP_SHL_SCALAR || code == core::OP_SHR_SCALAR) && is_vec(ty[0]) {
            let lt = lane_type(ty[0]);
            let lb = type_bits(lt, 8);
            let k = self.vals[w[1] as usize] & lb as u64 - 1;
            for i in 0..lanes(ty[0]) {
                let x = get_lane(&self.vals, w[0], i, lb);
                let r = if code == core::OP_SHL_SCALAR {
                    x << k
                } else if sg {
                    (sign_extend(x, lb) >> k as i64) as u64
                } else {
                    x >> k
                };
                set_lane(&mut self.vals, dst, i, lb, r);
            }
            return true;
        }
        let sc = core::op_simd_code(code);
        if sc < 0 {
            return self.stop(EV_ERROR, "a vector operation the lowering does not make");
        }
        let c = sc as u8;
        let rule = core::simd_op(c).rule;
        if rule == core::SR_LOAD || rule == core::SR_STORE {
            return self.vmem(t, c, &w, &ty, dst);
        }
        if rule == core::SR_MLOAD || rule == core::SR_MSTORE {
            return self.vmem_masked(t, c, &w, &ty, dst);
        }
        if rule == core::SR_REDUCE || rule == core::SR_DOT {
            return self.vreduce(t, c, sg, &w, &ty, dst);
        }
        if rule == core::SR_INDEX || rule == core::SR_RT_INDEX || rule == core::SR_MASKED {
            return self.vrearrange(b, t, c, &w, &ty, dst);
        }
        if rule == core::SR_WIDEN_HALF || rule == core::SR_DOT4 {
            return self.vwiden(t, c, sg, dsg, &w, &ty, dst);
        }
        return self.vlanes(t, c, sg, dsg, &w, &ty, dst);
    }

    const fn vwiden(self: &mut Self, t: Inst, c: u8, sg: bool, dsg: bool, w: &[u32; 4], ty: &[u8; 4], dst: u32) bool {
        let rlt = lane_type(t.ty);
        let rn = lanes(t.ty);
        let rlb = type_bits(rlt, 8);
        if c == core::SIMD_DOT4_ADD {
            let ab = type_bits(lane_type(ty[1]), 8);
            let bb = type_bits(lane_type(ty[2]), 8);
            for i in 0..rn {
                let mut acc = get_lane(&self.vals, w[0], i, rlb);
                for k in 0..4u32 {
                    let av = lane_val(get_lane(&self.vals, w[1], 4 * i + k, ab), ab, sg) as u64;
                    let bv = lane_val(get_lane(&self.vals, w[2], 4 * i + k, bb), bb, dsg) as u64;
                    acc = acc.wrapping_add(av.wrapping_mul(bv));
                }
                set_lane(&mut self.vals, dst, i, rlb, acc);
            }
            return true;
        }
        let lb = type_bits(lane_type(ty[0]), 8);
        let off = ast::pick(c == core::SIMD_WIDEN_ADD_HI || c == core::SIMD_WIDEN_MUL_HI, rn, 0u32);
        for i in 0..rn {
            let res: u64 = if c == core::SIMD_WIDEN_ADD_LO || c == core::SIMD_WIDEN_ADD_HI {
                let a = lane_val(get_lane(&self.vals, w[0], off + i, lb), lb, sg) as u64;
                let bv = lane_val(get_lane(&self.vals, w[1], off + i, lb), lb, sg) as u64;
                a.wrapping_add(bv)
            } else if c == core::SIMD_WIDEN_MUL_LO || c == core::SIMD_WIDEN_MUL_HI {
                let a = lane_val(get_lane(&self.vals, w[0], off + i, lb), lb, sg) as u64;
                let bv = lane_val(get_lane(&self.vals, w[1], off + i, lb), lb, sg) as u64;
                a.wrapping_mul(bv)
            } else if c == core::SIMD_PAIRWISE_ADD_WIDEN {
                let a0 = lane_val(get_lane(&self.vals, w[0], 2 * i, lb), lb, sg) as u64;
                let a1 = lane_val(get_lane(&self.vals, w[0], 2 * i + 1, lb), lb, sg) as u64;
                a0.wrapping_add(a1)
            } else {
                let a0 = lane_val(get_lane(&self.vals, w[0], 2 * i, lb), lb, sg) as u64;
                let b0 = lane_val(get_lane(&self.vals, w[1], 2 * i, lb), lb, sg) as u64;
                let a1 = lane_val(get_lane(&self.vals, w[0], 2 * i + 1, lb), lb, sg) as u64;
                let b1 = lane_val(get_lane(&self.vals, w[1], 2 * i + 1, lb), lb, sg) as u64;
                a0.wrapping_mul(b0).wrapping_add(a1.wrapping_mul(b1))
            };
            set_lane(&mut self.vals, dst, i, rlb, res);
        }
        return true;
    }

    // A conversion of each lane of the vector at word `w` (type `from`) to the result's lane type.
    fn vcast(self: &mut Self, t: Inst, w: u32, from: u8, dst: u32) bool {
        let fl = lane_type(from);
        let tl = lane_type(t.ty);
        let fs = (t.aux & VOP_SIGNED) != 0;
        let ts = (t.aux & VOP_DSIGNED) != 0;
        let unchecked = (t.aux & VOP_UNCHECKED) != 0;
        let fb = type_bits(fl, 8);
        let tb = type_bits(tl, 8);
        let op = if is_float(fl) && is_float(tl) {
            ast::pick(fb < tb, O_FPEXT, ast::pick(fb > tb, O_FPTRUNC, O_ZEXT))
        } else if is_float(fl) {
            ast::pick(ts, O_FPTOSI, O_FPTOUI)
        } else if is_float(tl) {
            ast::pick(fs, O_SITOFP, O_UITOFP)
        } else if fb < tb && fs {
            O_SEXT
        } else {
            O_ZEXT
        };
        for i in 0..lanes(from) {
            let mut r: u64 = 0;
            if !scalar_convert(
                op,
                ast::pick(unchecked, CV_UNCHECKED, 0),
                fl,
                tl,
                8,
                get_lane(&self.vals, w, i, fb),
                &mut r,
            ) {
                return self.stop(iri::IT_TRAP_UB_OVERFLOW, "arithmetic overflow");
            }
            set_lane(&mut self.vals, dst, i, tb, r);
        }
        return true;
    }
}

/// The text of an outcome for a report: its kind, message and location.
pub(package) fn outcome_text(p: &Package, o: &Outcome, out: &mut String) {
    out.format_into("kind {} \"{}\"", o.kind, o.msg.as_str());
    if o.loc.line != 0 {
        out.format_into(" at {}:{}:{}", p.spell(p.files[o.loc.file as usize]), o.loc.line, o.loc.col);
    }
}

// The words a value of type `t` takes.
/// `int_fold`'s outcomes: the result, or the trap the operation raises.
pub(package) const FOLD_OK: u8 = 0;
pub(package) const FOLD_DIV_ZERO: u8 = 1;
pub(package) const FOLD_OVERFLOW: u8 = 2;
pub(package) const FOLD_SHIFT: u8 = 3;

/// Integer operation `op` (`O_ADD` to `O_NOT`; `O_NEG` and `O_NOT` read `x` alone) of a scalar integer
/// or pointer type `ty` on `x` and `y` into `out`, truncated to the type: the evaluator's arithmetic,
/// which the optimizer folds with. FOLD_OK, or the trap it raises (and `out` unchanged).
pub(package) const fn int_fold(op: u8, ty: u8, ptr: u32, x: u64, y: u64, out: &mut u64) u8 {
    let bits = type_bits(ty, ptr);
    let sx = sign_extend(x, bits);
    let sy = sign_extend(y, bits);
    let mut r: u64 = 0;
    switch op {
        ir::O_ADD => {
            r = x.wrapping_add(y);
        },
        ir::O_SUB => {
            r = x.wrapping_sub(y);
        },
        ir::O_MUL => {
            r = x.wrapping_mul(y);
        },
        ir::O_SDIV | ir::O_SREM => {
            if sy == 0 {
                return FOLD_DIV_ZERO;
            }
            if sy == -1 && sx == sign_extend(1u64 << (bits - 1) as u64, bits) {
                return FOLD_OVERFLOW;
            }
            r = if op == O_SDIV {
                (sx / sy) as u64
            } else {
                (sx % sy) as u64
            };
        },
        ir::O_UDIV | ir::O_UREM => {
            if y == 0 {
                return FOLD_DIV_ZERO;
            }
            r = if op == O_UDIV {
                x / y
            } else {
                x % y
            };
        },
        ir::O_AND => {
            r = x & y;
        },
        ir::O_OR => {
            r = x | y;
        },
        ir::O_XOR => {
            r = x ^ y;
        },
        ir::O_SHL | ir::O_LSHR | ir::O_ASHR => {
            if y >= bits as u64 {
                return FOLD_SHIFT;
            }
            if op == O_SHL {
                r = x << y;
            } else if op == O_LSHR {
                r = x >> y;
            } else {
                r = (sx >> y as i64) as u64;
            }
        },
        ir::O_NEG => {
            r = 0u64.wrapping_sub(x);
        },
        _ => {
            r = ~x;
        },
    }
    *out = trunc_bits(r, bits);
    return FOLD_OK;
}

const fn value_words(t: u8, ptr: u32) u32 {
    if t == T_NONE {
        return 0;
    }
    return (type_bytes(t, ptr) + 7) / 8;
}

// `x` truncated to its low `bits` bits.
/// The f32 encoding of IEEE binary16 encoding `h`: exact; a NaN quiet, its payload's bits on top (as
/// FCVT and VCVTPH2PS give it).
pub(package) const fn half_to_f32_bits(h: u32) u32 {
    let s = (h & 0x8000) << 16;
    let e = h >> 10 & 0x1F;
    let m = h & 0x3FF;
    if e == 0x1F {
        return s | 0x7F800000 | m << 13 | ast::pick(m != 0, 0x400000u32, 0u32);
    }
    if e != 0 {
        return s | e + 112 << 23 | m << 13;
    }
    if m == 0 {
        return s;
    }
    // A subnormal, normalized: each step moves the significand's top bit up one, at most 10 steps.
    let mut k: u32 = 0;
    let mut n = m;
    while (n & 0x400) == 0 {
        n <<= 1;
        k += 1;
    }
    return s | 113 - k << 23 | (n & 0x3FF) << 13;
}

/// The IEEE binary16 encoding of f32 encoding `x`, rounded to nearest, ties to even; a NaN quiet, the top
/// bits of its payload kept (as FCVT and VCVTPS2PH give it).
pub(package) const fn f32_bits_to_half(x: u32) u32 {
    let s = x >> 16 & 0x8000;
    let e = (x >> 23 & 0xFF) as i32;
    let m = x & 0x7FFFFF;
    if e == 0xFF {
        return s | ast::pick(m != 0, 0x7E00 | m >> 13 & 0x1FF, 0x7C00u32);
    }
    // An f32 below 2^-126 lies far below half the smallest binary16 step (2^-25): zero.
    if e == 0 {
        return s;
    }
    let sig = m | 0x800000;
    // The binary16 exponent field; at 0 or below, the result is subnormal and keeps fewer bits.
    let he = e - 127 + 15;
    let sh = if he >= 1 {
        13i32
    } else {
        14 - he
    };
    if sh > 24 {
        return s;
    }
    let mut r = sig >> sh as u32;
    let rem = sig & (1u32 << sh as u32) - 1;
    let half = 1u32 << (sh - 1) as u32;
    if rem > half || rem == half && (r & 1) != 0 {
        r += 1;
    }
    if he < 1 {
        // A subnormal that rounds up to 0x400 is the smallest normal: its field bits say so.
        return s | r;
    }
    // A significand that rounds up to 2^11 moves the exponent up one.
    let mut ef = he as u32;
    if r == 0x800 {
        r = 0x400;
        ef += 1;
    }
    if ef >= 0x1F {
        return s | 0x7C00;
    }
    return s | ef << 10 | r & 0x3FF;
}

// The 128-bit product of `x` and `y`: its low and high words.
/// Integer operation `op` (`O_ADD` to `O_NOT`) on 128-bit `x` and `y` (low and high words; `O_NEG` and
/// `O_NOT` read `x` alone): FOLD_OK and the result's words, or the trap it raises. The evaluator's
/// arithmetic, which the optimizer folds with.
pub(package) const fn int128_fold(op: u8, xl: u64, xh: u64, yl: u64, yh: u64) (u8, u64, u64) {
    let mut rl: u64 = 0;
    let mut rh: u64 = 0;
    if op == O_ADD {
        rl = xl.wrapping_add(yl);
        rh = xh.wrapping_add(yh).wrapping_add((rl < xl) as u64);
    } else if op == O_SUB {
        rl = xl.wrapping_sub(yl);
        rh = xh.wrapping_sub(yh).wrapping_sub((xl < yl) as u64);
    } else if op == O_MUL {
        let (pl, ph) = mul64(xl, yl);
        rl = pl;
        rh = ph.wrapping_add(xl.wrapping_mul(yh)).wrapping_add(xh.wrapping_mul(yl));
    } else if op >= O_SDIV && op <= O_UREM {
        let signed = op == O_SDIV || op == O_SREM;
        let xn = signed && xh >> 63 != 0;
        let yn = signed && yh >> 63 != 0;
        if signed && xh == 0x8000000000000000 && xl == 0 && yl == 0xFFFFFFFFFFFFFFFF && yh == 0xFFFFFFFFFFFFFFFF {
            return (FOLD_OVERFLOW, 0, 0);
        }
        // Magnitudes divided; the quotient negative when the signs differ, the remainder with the dividend's.
        let (al, ah) = neg_if(xn, xl, xh);
        let (bl, bh) = neg_if(yn, yl, yh);
        // The divisor's magnitude is 0 where the divisor is.
        if bl == 0 && bh == 0 {
            return (FOLD_DIV_ZERO, 0, 0);
        }
        let d = divmod128(al, ah, bl, bh);
        if op == O_SDIV || op == O_UDIV {
            let (u, v) = neg_if(xn != yn, d.ql, d.qh);
            rl = u;
            rh = v;
        } else {
            let (u, v) = neg_if(xn, d.rl, d.rh);
            rl = u;
            rh = v;
        }
    } else if op == O_AND {
        rl = xl & yl;
        rh = xh & yh;
    } else if op == O_OR {
        rl = xl | yl;
        rh = xh | yh;
    } else if op == O_XOR {
        rl = xl ^ yl;
        rh = xh ^ yh;
    } else if op == O_SHL || op == O_LSHR || op == O_ASHR {
        if yh != 0 || yl >= 128 {
            return (FOLD_SHIFT, 0, 0);
        }
        let (u, v) = shift128(op, xl, xh, yl as u32);
        rl = u;
        rh = v;
    } else if op == O_NEG {
        let (u, v) = neg_if(true, xl, xh);
        rl = u;
        rh = v;
    } else {
        rl = ~xl;
        rh = ~xh;
    }
    return (FOLD_OK, rl, rh);
}

const fn mul64(x: u64, y: u64) (u64, u64) {
    let (x0, x1) = (x & 0xFFFFFFFF, x >> 32);
    let (y0, y1) = (y & 0xFFFFFFFF, y >> 32);
    let p00 = x0 * y0;
    let p01 = x0 * y1;
    let p10 = x1 * y0;
    let mid = (p00 >> 32) + (p01 & 0xFFFFFFFF) + (p10 & 0xFFFFFFFF);
    return (mid << 32 | p00 & 0xFFFFFFFF, x1 * y1 + (p01 >> 32) + (p10 >> 32) + (mid >> 32));
}

// The 128-bit value `(l, h)`, negated when `neg`.
const fn neg_if(neg: bool, l: u64, h: u64) (u64, u64) {
    if !neg {
        return (l, h);
    }
    return (0u64.wrapping_sub(l), (~h).wrapping_add((l == 0) as u64));
}

// `(l, h)` shifted by `n` (below 128) by shift operation `op`.
const fn shift128(op: u8, l: u64, h: u64, n: u32) (u64, u64) {
    if n == 0 {
        return (l, h);
    }
    let fill = ast::pick(op == O_ASHR && h >> 63 != 0, 0xFFFFFFFFFFFFFFFFu64, 0);
    if n >= 64 {
        let k = (n - 64) as u64;
        if op == O_SHL {
            return (0, l << k);
        }
        let hi = if op == O_ASHR {
            (h as i64 >> k as i64) as u64
        } else {
            h >> k
        };
        return (hi, fill);
    }
    let k = n as u64;
    if op == O_SHL {
        return (l << k, h << k | l >> 64 - k);
    }
    let hi = if op == O_ASHR {
        (h as i64 >> k as i64) as u64
    } else {
        h >> k
    };
    return (l >> k | h << 64 - k, hi);
}

// Bit `i` of the 128-bit value of `al`, `ah` (in bit 0, with the bits above it).
const fn bit_at(al: u64, ah: u64, i: u32) u64 {
    return if i >= 64 {
        ah >> (i - 64) as u64
    } else {
        al >> i as u64
    };
}

// The words of a quotient and a remainder.
struct DivWords {
    ql: u64,
    qh: u64,
    rl: u64,
    rh: u64,
}

// One step of `divmod128` on the words of the quotient and the remainder, at the dividend's bit `i`.
const fn div_step(i: u32, al: u64, ah: u64, bl: u64, bh: u64, ql: u64, qh: u64, rl: u64, rh: u64) DivWords
    requires i < 128
    ensures |s| as128(s.rl, s.rh) == r_next(as128(al, ah), as128(bl, bh), as128(rl, rh), i as usize)
    ensures |s| as128(s.ql, s.qh) == q_next(as128(al, ah), as128(bl, bh), as128(rl, rh), as128(ql, qh), i as usize)
{
    // r = r << 1 | bit i of a.
    let b = bit_at(al, ah, i) & 1;
    let l = rl << 1 | b;
    let h = rh << 1 | rl >> 63;
    div_bit_words(al, ah, i);
    div_shift_in_words(rl, rh, b);
    div_cmp_words(l, h, bl, bh);
    if h > bh || h == bh && l >= bl {
        div_sub_words(l, h, bl, bh);
        div_set_words(ql, qh, i);
        let bw = (l < bl) as u64;
        let nl = l.wrapping_sub(bl);
        let nh = h.wrapping_sub(bh).wrapping_sub(bw);
        if i >= 64 {
            return DivWords { ql: ql, qh: qh | 1u64 << (i - 64) as u64, rl: nl, rh: nh };
        }
        return DivWords { ql: ql | 1u64 << i as u64, qh: qh, rl: nl, rh: nh };
    }
    return DivWords { ql: ql, qh: qh, rl: l, rh: h };
}

// The unsigned quotient and remainder of `(al, ah)` by `(bl, bh)` (not 0), one bit per step.
const fn divmod128(al: u64, ah: u64, bl: u64, bh: u64) DivWords
    requires bl != 0 || bh != 0
    ensures |d| as128(d.rl, d.rh) < as128(bl, bh)
    ensures |d| as128(d.rl, d.rh) as int + as128(bl, bh) as int * as128(d.ql, d.qh) as int == as128(al, ah) as int
{
    let mut s = DivWords { ql: 0, qh: 0, rl: 0, rh: 0 };
    words_nonzero(bl, bh);
    for k in 0..128u32
        invariant as128(s.rl, s.rh) < as128(bl, bh) && lowz(as128(s.ql, s.qh), (128 - k) as usize)
        invariant as128(s.rl, s.rh) as int + as128(bl, bh) as int * sh(as128(s.ql, s.qh), (128 - k) as usize) as int == sh(
            as128(al, ah),
            (128 - k) as usize,
        ) as int
    {
        let i = 127 - k;
        step_holds(as128(al, ah), as128(bl, bh), as128(s.rl, s.rh), as128(s.ql, s.qh), i as usize);
        s = div_step(i, al, ah, bl, bh, s.ql, s.qh, s.rl, s.rh);
    }
    assert sh(as128(s.ql, s.qh), 0) == as128(s.ql, s.qh) && sh(as128(al, ah), 0) == as128(al, ah) by {};
    return s;
}

// Condition `c` between the 128-bit values `(xl, xh)` and `(yl, yh)`.
pub(package) const fn icmp128(c: u16, xl: u64, xh: u64, yl: u64, yh: u64) bool {
    if c == C_EQ || c == C_NE {
        return (xl == yl && xh == yh) == (c == C_EQ);
    }
    let signed = c == C_SLT || c == C_SLE || c == C_SGT || c == C_SGE;
    let less = xh != yh && (signed && xh as i64 < yh as i64 || !signed && xh < yh) || xh == yh && xl < yl;
    let eq = xl == yl && xh == yh;
    if c == C_SLT || c == C_ULT {
        return less;
    }
    if c == C_SLE || c == C_ULE {
        return less || eq;
    }
    if c == C_SGT || c == C_UGT {
        return !less && !eq;
    }
    return !less;
}

// Lane `k` of `bits`-bit lanes of the vector whose words start at `w`.
const fn get_lane(vals: &Vector<u64>, w: u32, k: u32, bits: u32) u64 {
    let bit = k as u64 * bits as u64;
    return trunc_bits(vals[(w as u64 + bit / 64) as usize] >> bit % 64, bits);
}

// The high `bits` bits of the `2 * bits`-bit product of the low `bits` bits of `x` and `y`, signed when
// `signed` (`O_MULHS`, else `O_MULHU`).
pub(package) const fn mul_high(signed: bool, x: u64, y: u64, bits: u32) u64 {
    if signed {
        let p = sign_extend(x, bits) as i128 * sign_extend(y, bits);
        return trunc_bits((p >> bits as usize) as u64, bits);
    }
    return (trunc_bits(x, bits) as u128 * trunc_bits(y, bits) >> bits as usize) as u64;
}

const fn set_lane(vals: &mut Vector<u64>, w: u32, k: u32, bits: u32, v: u64) {
    let bit = k as u64 * bits as u64;
    let at = (w as u64 + bit / 64) as usize;
    let sh = bit % 64;
    let mask = trunc_bits(0xFFFFFFFFFFFFFFFFu64, bits) << sh;
    vals[at] = vals[at] & ~mask | trunc_bits(v, bits) << sh;
}

// Whether `op` (add, subtract, multiply) of the `ty` integers `x` and `y` leaves the type's range.
/// Whether checked operation `op` (`O_ADDO`, `O_SUBO`, `O_MULO`) of `x` and `y` of type `ty` overflows.
pub(package) const fn overflows(op: u8, ty: u8, ptr: u32, signed: bool, x: u64, y: u64) bool {
    let bits = type_bits(ty, ptr);
    if signed {
        let a = sign_extend(x, bits);
        let c = sign_extend(y, bits);
        if bits == 64 {
            return ov64(op, true, x, y);
        }
        let r = if op == O_ADDO {
            a.wrapping_add(c)
        } else if op == O_SUBO {
            a.wrapping_sub(c)
        } else {
            a.wrapping_mul(c)
        };
        return r != sign_extend(r as u64, bits);
    }
    if bits == 64 {
        return ov64(op, false, x, y);
    }
    if op == O_SUBO {
        return y > x;
    }
    let r = if op == O_ADDO {
        x.wrapping_add(y)
    } else {
        x.wrapping_mul(y)
    };
    return r != trunc_bits(r, bits);
}

// Whether 64-bit `op` of `x` and `y` overflows.
const fn ov64(op: u8, signed: bool, x: u64, y: u64) bool {
    if signed {
        let a = (x as i64) as i128;
        let c = (y as i64) as i128;
        let r = switch op {
            ir::O_ADDO => a + c,
            ir::O_SUBO => a - c,
            _ => a * c,
        };
        return r < i64::MIN || r > i64::MAX;
    }
    if op == O_SUBO {
        return x < y;
    }
    let r = if op == O_ADDO {
        x as u128 + y
    } else {
        x as u128 * y
    };
    return r > u64::MAX;
}

pub(package) const fn icmp(c: u16, ty: u8, ptr: u32, x: u64, y: u64) bool {
    let bits = type_bits(ty, ptr);
    let a = sign_extend(x, bits);
    let d = sign_extend(y, bits);
    return switch c {
        ir::C_EQ => x == y,
        ir::C_NE => x != y,
        ir::C_SLT => a < d,
        ir::C_SLE => a <= d,
        ir::C_SGT => a > d,
        ir::C_SGE => a >= d,
        ir::C_ULT => x < y,
        ir::C_ULE => x <= y,
        ir::C_UGT => x > y,
        _ => x >= y,
    };
}

const fn fcmp(c: u16, x: f64, y: f64) bool {
    let uno = x != x || y != y;
    if c == C_UNO || c == C_UEQ || c == C_UNE {
        return uno || c == C_UEQ && x == y || c == C_UNE && x != y;
    }
    if uno {
        return false;
    }
    return switch c {
        ir::C_OEQ => x == y,
        ir::C_ONE => x != y,
        ir::C_OLT => x < y,
        ir::C_OLE => x <= y,
        ir::C_OGT => x > y,
        _ => x >= y,
    };
}

/// Float comparison `c` of encoded `ty` (`T_F32` or `T_F64`) values `x` and `y`.
pub(package) const fn fcmp_bits(c: u16, ty: u8, x: u64, y: u64) bool {
    return fcmp(c, to_f64(ty, x), to_f64(ty, y));
}

const fn to_f64(ty: u8, w: u64) f64 {
    return ast::pick(ty == T_F32, fl::f32_from_bits(w as u32), fl::f64_from_bits(w));
}

/// A float operation on f32 rounds to f32. A NaN result is the first NaN operand quieted, else the
/// positive quiet NaN, as LLVM folds it: the host's own NaN (x86's is negative) never shows.
pub(package) const fn float_op(op: u8, ty: u8, x: u64, y: u64) u64 {
    if ty == T_F32 {
        let a = fl::f32_from_bits(x as u32);
        let c = fl::f32_from_bits(y as u32);
        let r = switch op {
            ir::O_FADD => a + c,
            ir::O_FSUB => a - c,
            ir::O_FMUL => a * c,
            ir::O_FDIV => a / c,
            ir::O_FSQRT => a.sqrt(),
            _ => -a,
        };
        if r == r || op == O_FNEG {
            return fl::f32_bits(r);
        }
        return ast::pick(a != a, x | 0x400000, ast::pick(c != c, y | 0x400000, 0x7FC00000u64));
    }
    let a = fl::f64_from_bits(x);
    let c = fl::f64_from_bits(y);
    let r = switch op {
        ir::O_FADD => a + c,
        ir::O_FSUB => a - c,
        ir::O_FMUL => a * c,
        ir::O_FDIV => a / c,
        ir::O_FSQRT => a.sqrt(),
        _ => -a,
    };
    if r == r || op == O_FNEG {
        return fl::f64_bits(r);
    }
    return ast::pick(a != a, x | 0x8000000000000, ast::pick(c != c, y | 0x8000000000000, 0x7FF8000000000000u64));
}

// Integer conversion `op` (`O_SEXT`, `O_ZEXT`, `O_TRUNC`, `O_PTRTOINT`, `O_INTTOPTR`) of `x` from `from` to
// `to`.
pub(package) const fn int_convert(op: u8, from: u8, to: u8, ptr: u32, x: u64) u64 {
    let tb = type_bits(to, ptr);
    if op == O_SEXT {
        return trunc_bits(sign_extend(x, type_bits(from, ptr)) as u64, tb);
    }
    return trunc_bits(x, tb);
}

// Scalar conversion `op` of `x` from `from` to `to`; false for an unchecked float conversion out of range.
pub(package) const fn scalar_convert(op: u8, aux: u16, from: u8, to: u8, ptr: u32, x: u64, out: &mut u64) bool {
    let fb = type_bits(from, ptr);
    let tb = type_bits(to, ptr);
    if op == O_SEXT || op == O_ZEXT || op == O_TRUNC || op == O_PTRTOINT || op == O_INTTOPTR {
        *out = int_convert(op, from, to, ptr, x);
        return true;
    }
    if op == O_FPEXT {
        *out = fl::f64_bits(fl::f32_from_bits(x as u32));
        return true;
    }
    if op == O_FPTRUNC {
        *out = fl::f32_bits(fl::f64_from_bits(x) as f32);
        return true;
    }
    if op == O_SITOFP || op == O_UITOFP {
        let v: f64 = if op == O_SITOFP {
            sign_extend(x, fb) as f64
        } else {
            x as f64
        };
        // A 64-bit integer converts with one rounding, straight to f32 when that is the result.
        if to == T_F32 {
            let r: f32 = if op == O_SITOFP {
                sign_extend(x, fb) as f32
            } else {
                x as f32
            };
            *out = fl::f32_bits(r);
        } else {
            *out = fl::f64_bits(v);
        }
        return true;
    }
    // A float to an integer: truncate, saturating (NaN is 0) unless unchecked.
    let v = to_f64(from, x);
    let signed = op == O_FPTOSI;
    let lo: f64 = if signed {
        -2.0f64.powi((tb - 1) as i32)
    } else {
        0.0
    };
    let hi: f64 = if signed {
        2.0f64.powi((tb - 1) as i32)
    } else {
        2.0f64.powi(tb as i32)
    };
    if v != v || v <= lo - 1.0 || v >= hi {
        if aux == CV_UNCHECKED {
            return false;
        }
        if v != v {
            *out = 0;
        } else if v < 0.0 {
            *out = trunc_bits(ast::pick(signed, (1u64 << (tb - 1) as u64).wrapping_neg(), 0), tb);
        } else {
            *out = trunc_bits(ast::pick(signed, (1u64 << (tb - 1) as u64) - 1, 0xFFFFFFFFFFFFFFFFu64), tb);
        }
        return true;
    }
    if signed {
        *out = trunc_bits((v as i64) as u64, tb);
    } else {
        *out = trunc_bits(v as u64, tb);
    }
    return true;
}

const fn wrap_name(n: str) bool {
    return n == "sc_wadd64" || n == "sc_wsub64" || n == "sc_wmul64" || n == "sc_wshl64" || n == "sc_wshr64" || n == "sc_wsar64" || n == "sc_mulo_u64" || n == "sc_mulo_i64";
}

// The routines the evaluator models.
struct Ic {}

extend Ic {
    const NONE: u8 = 0;
    const MALLOC: u8 = 1;
    const CALLOC: u8 = 2;
    const REALLOC: u8 = 3;
    const FREE: u8 = 4;
    const MEMCPY: u8 = 5;
    const MEMSET: u8 = 6;
    const MEMCMP: u8 = 7;
    const STRLEN: u8 = 8;
    const STRCMP: u8 = 9;
    const ABORT: u8 = 10;
    const PANIC: u8 = 11;
    const PANIC_STR: u8 = 12;
    const ASSERT: u8 = 13;
    const TRAP_ORDER: u8 = 14;
    const ZST_DIFF: u8 = 15;
    const OVERFLOW: u8 = 16;
    const DIV_ZERO: u8 = 17;
    const ZERO: u8 = 18;
    const PREEMPT: u8 = 19;
    const WRAP: u8 = 20;
    const BITS: u8 = 21;
    const LIBM: u8 = 22;
    const ALIGNED: u8 = 23; // sc_lk_aligned_alloc(n, align)
    const ACCT_ON: u8 = 24; // std::testing::bench_sys's allocation accounting switch
    const ACCT_ENABLED: u8 = 25;
    const ACCT_SNAPSHOT: u8 = 26;
    const INDEX_BOUNDS: u8 = 27; // __sc_index_bounds(i, n)
    const VEC_BOUNDS: u8 = 28; // __sc_vec_bounds(w, i, n)
    const LANE_BOUNDS: u8 = 29; // __sc_lane_bounds(lane, x, n, start)
    const LANE_PANIC: u8 = 30; // __sc_lane_panic(lane, m)
    const A64_CRYPTO: u8 = 31; // arm64's SHA3 and SHA512 instructions (`a64_crypto`)
}

/// Whether the evaluator runs function `name` as it models it, not its body.
pub(package) const fn modeled(name: str) bool {
    return icode_of(name) != Ic::NONE;
}

/// Whether the inliner must keep direct calls to `name` out of line: modeled runtime, libc, and
/// trap routines whose symbolic call name the optimizer or evaluator relies on, excluding pure
/// wrapping integer (`Ic::WRAP`) and bit-count (`Ic::BITS`) helpers whose bodies inline into
/// native operations.
pub(package) const fn keep_call(name: str) bool {
    let c = icode_of(name);
    return c != Ic::NONE && c != Ic::WRAP && c != Ic::BITS;
}

/// Whether `name` is a modeled heap allocation routine (`malloc`, `calloc`, `realloc`, or their
/// leak-checked/aligned wrappers; excludes `free` so destructors still inline cleanly).
pub(package) const fn is_alloc(name: str) bool {
    let c = icode_of(name);
    return switch c {
        Ic::MALLOC | Ic::CALLOC | Ic::REALLOC | Ic::ALIGNED => true,
        _ => false,
    };
}

/// Whether `name` is a coroutine preemption or cancellation runtime hook.
pub(package) const fn is_preempt(name: str) bool {
    return name == "__sc_preempt_check" || name == "__sc_cancel_tick";
}

/// Whether `name` is a modeled trap, panic, bounds-check, or abort routine.
pub(package) const fn is_trap(name: str) bool {
    let c = icode_of(name);
    return switch c {
        Ic::ABORT | Ic::PANIC | Ic::PANIC_STR | Ic::ASSERT | Ic::TRAP_ORDER | Ic::ZST_DIFF | Ic::OVERFLOW | Ic::DIV_ZERO | Ic::INDEX_BOUNDS | Ic::VEC_BOUNDS | Ic::LANE_BOUNDS | Ic::LANE_PANIC => true,
        _ => false,
    };
}

// The routine function symbol `name` names (`__sc_x_<c name>` is a C library name's alias).
const fn icode_of(name0: str) u8 {
    let name = if name0.starts_with("__sc_x_") {
        name0.slice(7, name0.len())
    } else {
        name0
    };
    let c = switch name {
        "malloc" | "sc_lk_malloc" | "sc_lk_malloc_idx" => Ic::MALLOC,
        "calloc" | "sc_lk_calloc" => Ic::CALLOC,
        "realloc" | "sc_lk_realloc" => Ic::REALLOC,
        "free" | "sc_lk_free" | "sc_lk_aligned_free" | "sc_lk_free_sized" => Ic::FREE,
        "sc_lk_aligned_alloc" => Ic::ALIGNED,
        "bench_sys__sc_bs_alloc_enable" => Ic::ACCT_ON,
        "bench_sys__sc_bs_alloc_enabled" => Ic::ACCT_ENABLED,
        "bench_sys__sc_bs_alloc_snapshot" => Ic::ACCT_SNAPSHOT,
        "memcpy" | "memmove" => Ic::MEMCPY,
        "memset" => Ic::MEMSET,
        "memcmp" => Ic::MEMCMP,
        "strlen" => Ic::STRLEN,
        "strcmp" => Ic::STRCMP,
        "abort" => Ic::ABORT,
        "__sc_panic" => Ic::PANIC,
        "__sc_panic_str" => Ic::PANIC_STR,
        "__sc_assert_fail" | "__sc_assert_vals" => Ic::ASSERT,
        "__sc_trap_order" => Ic::TRAP_ORDER,
        "__sc_index_bounds" => Ic::INDEX_BOUNDS,
        "__sc_vec_bounds" => Ic::VEC_BOUNDS,
        "__sc_lane_bounds" => Ic::LANE_BOUNDS,
        "__sc_lane_panic" => Ic::LANE_PANIC,
        "__sc_zst_ptrdiff" => Ic::ZST_DIFF,
        "sc_int_overflow" | "sc_int_div_overflow" => Ic::OVERFLOW,
        "sc_int_div_zero" => Ic::DIV_ZERO,
        "sc_has_i128" | "sc_has_f128" | "sc_has_f16" | "__sc_cancel_tick" | "sc_cpu__detect" => Ic::ZERO,
        "veor3q_u8" | "vbcaxq_u8" | "vrax1q_u64" | "vxarq_u64" | "vsha512hq_u64" | "vsha512h2q_u64" | "vsha512su0q_u64" | "vsha512su1q_u64" => Ic::A64_CRYPTO,
        "__sc_preempt_check" => Ic::PREEMPT,
        "sc_ctz64" | "sc_clz64" | "sc_popcount64" => Ic::BITS,
        _ => ast::pick(wrap_name(name), Ic::WRAP, Ic::NONE),
    };
    if c != Ic::NONE {
        return c;
    }
    let base = if name.len() > 1 && name.ends_with("f") {
        name.slice(0, name.len() - 1)
    } else {
        name
    };
    if iri::libm1(name, 1.0).ok || iri::libm2(name, 1.0, 1.0).ok || iri::libm1(base, 1.0).ok || iri::libm2(
        base,
        1.0,
        1.0,
    ).ok || base == "fma" {
        return Ic::LIBM;
    }
    return Ic::NONE;
}

extend Eval {
    // The element-wise operations: comparisons and choices, integer and float lane rules, the lane
    // count changes (halves, concatenation, narrowing) and `bitcast`.
    fn vlanes(self: &mut Self, t: Inst, c: u8, sg: bool, dsg: bool, w: &[u32; 4], ty: &[u8; 4], dst: u32) bool {
        let rule = core::simd_op(c).rule;
        // The vector the lanes come from: the choice's first, else operand 0, else the result.
        let vt = if rule == core::SR_CHOOSE {
            ty[1]
        } else if rule == core::SR_ANY {
            t.ty
        } else {
            ty[0]
        };
        let lt = lane_type(vt);
        let lb = type_bits(lt, 8);
        let n = lanes(vt);
        let fl = is_float(lt);
        if rule == core::SR_BITCAST {
            // Lanes are little-endian bytes in the words: the same bits.
            for k in 0..value_words(t.ty, 8) {
                self.vals[(dst + k) as usize] = self.vals[(w[0] + k) as usize];
            }
            return true;
        }
        if rule == core::SR_HALF || rule == core::SR_CONCAT {
            let rn = lanes(t.ty);
            for i in 0..rn {
                let x = if rule == core::SR_CONCAT && i >= n {
                    get_lane(&self.vals, w[1], i - n, lb)
                } else if c == core::SIMD_HIGH_HALF {
                    get_lane(&self.vals, w[0], i + rn, lb)
                } else {
                    get_lane(&self.vals, w[0], i, lb)
                };
                set_lane(&mut self.vals, dst, i, lb, x);
            }
            return true;
        }
        let mask = rule == core::SR_MASK || rule == core::SR_CHANGED;
        let rlt = if mask || !is_vec(t.ty) {
            lt
        } else {
            lane_type(t.ty)
        };
        let rlb = type_bits(rlt, 8);
        let mut bits: u64 = 0;
        for i in 0..n {
            let a = if rule == core::SR_CHOOSE {
                get_lane(&self.vals, w[1], i, lb)
            } else if rule == core::SR_ANY {
                0
            } else {
                get_lane(&self.vals, w[0], i, lb)
            };
            // Operand 1: a lane, or one scalar for every lane (a count).
            let c2 = if rule == core::SR_CHOOSE {
                get_lane(&self.vals, w[2], i, lb)
            } else if ty[1] != T_NONE && is_vec(ty[1]) {
                get_lane(&self.vals, w[1], i, type_bits(lane_type(ty[1]), 8))
            } else if ty[1] != T_NONE {
                self.vals[w[1] as usize]
            } else {
                0
            };
            let c3 = if ty[2] != T_NONE && is_vec(ty[2]) {
                get_lane(&self.vals, w[2], i, lb)
            } else {
                0
            };
            let mut bit = false;
            let mut r: u64 = 0;
            if c == core::SIMD_IOTA {
                r = if fl {
                    from_f64(lt, i as f64)
                } else {
                    i
                };
            } else if c >= core::SIMD_CMP_EQ && c <= core::SIMD_CMP_GE {
                bit = lane_cmp(c, a, c2, lt, sg);
            } else if c == core::SIMD_CHOOSE {
                r = ast::pick((self.vals[w[0] as usize] >> i as u64 & 1) != 0, a, c2);
            } else if c == core::SIMD_CAST_CHANGED {
                bit = lane_changed(
                    a,
                    lt,
                    sg,
                    get_lane(&self.vals, w[1], i, type_bits(lane_type(ty[1]), 8)),
                    lane_type(ty[1]),
                    dsg,
                );
            } else if fl {
                r = lane_float(c, (t.aux & VOP_NUM) != 0, a, c2, c3, lt, &mut bit);
            } else if !self.lane_int(c, a, c2, lt, sg, rlt, dsg, &mut r, &mut bit) {
                // The trap names its lane, as a lane check does.
                let m = replace(&mut self.out.msg, format("lane {}: ", i));
                self.out.msg.push_string(&m);
                return false;
            }
            if mask {
                bits = bits | ast::pick(bit, 1u64, 0) << i as u64;
            } else {
                set_lane(&mut self.vals, dst, i, rlb, r);
            }
        }
        if mask {
            self.vals[dst as usize] = bits;
        }
        return true;
    }

    // Integer lane rule `c` on lanes `a`, `c2` (bits) of `lt`, signed `sg`, into `r` (a lane of `rlt`,
    // signed `rsg`) or the mask bit `bit`; false when the lane traps.
    fn lane_int(
        self: &mut Self,
        c: u8,
        a0: u64,
        c20: u64,
        lt: u8,
        sg: bool,
        rlt: u8,
        rsg: bool,
        r: &mut u64,
        bit: &mut bool,
    ) bool {
        let w = type_bits(lt, 8);
        let a = lane_val(a0, w, sg);
        let c2 = lane_val(c20, w, sg);
        let u = trunc_bits(a0, w);
        let min = if sg {
            (1u64 << (w - 1) as u64).wrapping_neg() as i64
        } else {
            0
        };
        let max = if sg {
            ((1u64 << (w - 1) as u64) - 1) as i64
        } else {
            trunc_bits(0xFFFFFFFFFFFFFFFFu64, w) as i64
        };
        let k = c20 & w as u64 - 1;
        let lt_ = if sg {
            a < c2
        } else {
            a as u64 < c2 as u64
        };
        if c >= core::SIMD_WRAP_ADD && c <= core::SIMD_WRAP_MUL || c >= core::SIMD_OVF_ADD && c <= core::SIMD_SAT_SUB {
            let add = c == core::SIMD_WRAP_ADD || c == core::SIMD_OVF_ADD || c == core::SIMD_SAT_ADD;
            let sub = c == core::SIMD_WRAP_SUB || c == core::SIMD_OVF_SUB || c == core::SIMD_SAT_SUB;
            let oc = ast::pick(add, O_ADDO, ast::pick(sub, O_SUBO, O_MULO));
            let ua = a as u64;
            let uc = c2 as u64;
            let mut v = if add {
                ua.wrapping_add(uc)
            } else if sub {
                ua.wrapping_sub(uc)
            } else {
                ua.wrapping_mul(uc)
            } as i64;
            let o = ov64(oc, sg, ua, uc) || w < 64 && if sg {
                sign_extend(trunc_bits(v as u64, w), w) != v
            } else {
                v as u64 >> w as u64 != 0
            };
            if c >= core::SIMD_OVF_ADD && c <= core::SIMD_OVF_MUL {
                *bit = o;
                return true;
            }
            if c == core::SIMD_SAT_ADD && o {
                v = ast::pick(sg && c2 < 0, min, max);
            } else if c == core::SIMD_SAT_SUB && o {
                v = ast::pick(sg && c2 < 0, max, min);
            }
            *r = trunc_bits(v as u64, w);
            return true;
        }
        if c == core::SIMD_ABS && sg && a == min {
            return self.stop(iri::IT_TRAP_UB_OVERFLOW, core::lane_trap_msg(core::RV_SIMD, c, false));
        }
        if c == core::SIMD_NARROW_CHECKED {
            let rw = type_bits(rlt, 8);
            let fits = if !sg && a < 0 {
                !rsg && rw == 64
            } else if !rsg && rw == 64 {
                a >= 0 || !sg
            } else {
                lane_fits(a, rw, rsg)
            };
            if !fits {
                return self.stop(iri::IT_TRAP_UB_OVERFLOW, core::lane_trap_msg(core::RV_SIMD, c, false));
            }
            *r = trunc_bits(a as u64, rw);
            return true;
        }
        if c == core::SIMD_NARROW_SAT {
            let rw = type_bits(rlt, 8);
            let rmax = ast::pick(rsg, (1u64 << (rw - 1) as u64) - 1, trunc_bits(0xFFFFFFFFFFFFFFFFu64, rw)) as i64;
            let rmin = ast::pick(rsg, (1u64 << (rw - 1) as u64).wrapping_neg() as i64, 0);
            let v = ast::pick(a < 0 && sg && !rsg, 0, a);
            let big = ast::pick(sg, v > rmax, v as u64 > rmax as u64);
            *r = trunc_bits(ast::pick(big, rmax, ast::pick(sg && v < rmin, rmin, v)) as u64, rw);
            return true;
        }
        if c == core::SIMD_BITREV || c == core::SIMD_BSWAP {
            let step = ast::pick(c == core::SIMD_BSWAP, 8u64, 1);
            let mut x: u64 = 0;
            let mut j: u64 = 0;
            for _ in 0..64 {
                if j >= w as u64 {
                    break;
                }
                x = x | (u >> j & (1u64 << step) - 1) << w as u64 - step - j;
                j += step;
            }
            *r = trunc_bits(x, w);
            return true;
        }
        let v: i64 = switch c {
            core::SIMD_WRAP_NEG => a.wrapping_neg(),
            core::SIMD_WRAP_SHL => (u << k) as i64,
            core::SIMD_WRAP_SHR => ast::pick(sg, a >> k as i64, (u >> k) as i64),
            core::SIMD_MIN => ast::pick(lt_, a, c2),
            core::SIMD_MAX => ast::pick(lt_, c2, a),
            core::SIMD_ABS | core::SIMD_WRAP_ABS => ast::pick(sg && a < 0, a.wrapping_neg(), a),
            core::SIMD_ABS_DIFF => {
                let d = ast::pick(
                    ast::pick(sg, a > c2, a as u64 > c2 as u64),
                    (a as u64).wrapping_sub(c2 as u64),
                    (c2 as u64).wrapping_sub(a as u64),
                );
                *r = trunc_bits(d, type_bits(rlt, 8));
                return true;
            },
            core::SIMD_CLZ => (u.leading_zeros() as u64 - (64 - w as u64)) as i64,
            core::SIMD_CTZ => ast::pick(u == 0, w, u.trailing_zeros() as u64) as i64,
            core::SIMD_POPCNT => u.count_ones() as i64,
            core::SIMD_ROTL => (u << k | u >> (w as u64 - k & w as u64 - 1)) as i64,
            core::SIMD_ROTR => (u >> k | u << (w as u64 - k & w as u64 - 1)) as i64,
            _ => {
                return self.stop(EV_ERROR, "an integer vector operation the evaluator does not model");
            },
        };
        *r = trunc_bits(v as u64, w);
        return true;
    }
}

// Lane bits `x` of `w` bits as a value: sign-extended for a signed lane.
const fn lane_val(x: u64, w: u32, sg: bool) i64 {
    return ast::pick(sg, sign_extend(x, w), trunc_bits(x, w) as i64);
}

// Whether `v` fits a lane of `w` bits (signed `sg`).
const fn lane_fits(v: i64, w: u32, sg: bool) bool {
    if w >= 64 {
        return sg || v >= 0;
    }
    return ast::pick(sg, sign_extend(trunc_bits(v as u64, w), w) == v, v >= 0 && v as u64 >> w as u64 == 0);
}

// Comparison `c` (SIMD_CMP_EQ to SIMD_CMP_GE) of lanes `a`, `b` of `lt`.
const fn lane_cmp(c: u8, a: u64, b: u64, lt: u8, sg: bool) bool {
    if is_float(lt) {
        let x = to_f64(lt, a);
        let y = to_f64(lt, b);
        return switch c {
            core::SIMD_CMP_EQ => x == y,
            core::SIMD_CMP_NE => x != y,
            core::SIMD_CMP_LT => x < y,
            core::SIMD_CMP_LE => x <= y,
            core::SIMD_CMP_GT => x > y,
            _ => x >= y,
        };
    }
    let w = type_bits(lt, 8);
    let x = lane_val(a, w, sg);
    let y = lane_val(b, w, sg);
    let less = ast::pick(sg, x < y, x as u64 < y as u64);
    return switch c {
        core::SIMD_CMP_EQ => x == y,
        core::SIMD_CMP_NE => x != y,
        core::SIMD_CMP_LT => less,
        core::SIMD_CMP_LE => less || x == y,
        core::SIMD_CMP_GT => !less && x != y,
        _ => !less,
    };
}

// Whether casting lane `a` of `bt` (signed `bs`) to lane `d` of `rt` (signed `rs`) changed its value,
// or `a` is a NaN (the interpreter's `lane_changed`).
fn lane_changed(a: u64, bt: u8, bs: bool, d: u64, rt: u8, rs: bool) bool {
    let ff = is_float(bt);
    let tf = is_float(rt);
    if ff && tf {
        let x = to_f64(bt, a);
        return x != x || to_f64(rt, d) != x;
    }
    // The exact float range of the integer side: [lo, hi).
    let ib = ast::pick(ff, rt, bt);
    let isg = ast::pick(ff, rs, bs);
    let iw = type_bits(ib, 8) as i32 - ast::pick(isg, 1i32, 0);
    let hi = math::ldexp(1.0, iw);
    let lo = if isg {
        0.0 - hi
    } else {
        0.0
    };
    if ff {
        let x = to_f64(bt, a);
        return !(x >= lo && x < hi && math::trunc(x) == x);
    }
    let av = lane_val(a, type_bits(bt, 8), bs);
    if tf {
        let y = to_f64(rt, d);
        let back = if bs {
            y as i64
        } else {
            (y as u64) as i64
        };
        return !(y >= lo && y < hi && back == av);
    }
    let rw = type_bits(rt, 8);
    if !bs && av < 0 {
        return !(!rs && rw == 64);
    }
    if !rs && rw == 64 {
        return !(av >= 0 || !bs);
    }
    return !lane_fits(av, rw, rs);
}

// Float lane rule `c` on lanes `a`, `c2`, `c3` (bits) of `lt`: the result lane's bits, or a mask code's
// lane bit in `bit` (the interpreter's `lane_float`, `fminmax` and `fsign_lane`).
fn lane_float(c: u8, num: bool, a0: u64, c20: u64, c30: u64, lt: u8, bit: &mut bool) u64 {
    let f32l = lt == T_F32;
    let a = to_f64(lt, a0);
    let c2 = to_f64(lt, c20);
    let c3 = to_f64(lt, c30);
    let sb = ast::pick(f32l, 1u64 << 31, 1u64 << 63);
    if c == core::SIMD_ABS {
        return a0 & ~sb;
    }
    if c == core::SIMD_COPYSIGN {
        return a0 & ~sb | c20 & sb;
    }
    if c == core::SIMD_MIN || c == core::SIMD_MAX || c == core::SIMD_MINIMUM || c == core::SIMD_MAXIMUM {
        let lo = c == core::SIMD_MIN || c == core::SIMD_MINIMUM;
        let nan = c >= core::SIMD_MINIMUM;
        if !nan && a != a && c2 != c2 {
            // Two NaNs: `a` with its quiet bit set (IEEE 754 minimumNumber).
            return a0 | ast::pick(f32l, 1u64 << 22, 1u64 << 51);
        }
        let pick_a = fminmax(a, c2, lo, nan);
        let res = ast::pick(pick_a, a0, c20);
        if nan && (pick_a && a != a || !pick_a && c2 != c2) {
            return res | ast::pick(f32l, 1u64 << 22, 1u64 << 51);
        }
        return res;
    }
    let minn = ast::pick(f32l, 1.1754943508222875e-38, 2.2250738585072014e-308);
    let maxf = ast::pick(f32l, 3.4028234663852886e38, 1.7976931348623157e308);
    let ab = math::fabs(a);
    if c >= core::SIMD_IS_NAN && c <= core::SIMD_IS_SIGN_NEG {
        *bit = (switch c {
            core::SIMD_IS_NAN => a != a,
            core::SIMD_IS_INF => ab > maxf,
            core::SIMD_IS_FINITE => ab <= maxf,
            core::SIMD_IS_NORMAL => ab >= minn && ab <= maxf,
            core::SIMD_IS_SUBNORMAL => ab != 0.0 && ab < minn,
            _ => (a0 & sb) != 0,
        });
        return 0;
    }
    if c == core::SIMD_FMA && f32l {
        // `fmaf`: the product of two f32 lanes is exact in f64, the sum's error exact (two-sum), and
        // the sum rounded to odd keeps the one f32 rounding.
        let p = a * c2;
        let s = p + c3;
        let bb = s - p;
        let e = p - (s - bb) + (c3 - bb);
        let sbits = fl::f64_bits(s);
        let fin = s == s && math::fabs(s) <= 1.7976931348623157e308;
        let r = if e != 0.0 && fin && (sbits & 1) == 0 {
            fl::f64_from_bits(ast::pick(e > 0.0 == s > 0.0, sbits + 1, sbits - 1))
        } else {
            s
        };
        return from_f64(lt, r);
    }
    let r = switch c {
        core::SIMD_SQRT => math::sqrt(a),
        core::SIMD_CEIL => math::ceil(a),
        core::SIMD_FLOOR => math::floor(a),
        core::SIMD_TRUNC => math::trunc(a),
        core::SIMD_ROUND_EVEN => ast::pick(num, math::round(a), math::nearbyint(a)),
        core::SIMD_FMA => math::fma(a, c2, c3),
        _ => 0.0,
    };
    return from_f64(lt, r);
}

// IEEE 754-2019 minimumNumber (`min`, else maximumNumber) of `a`, `c`, or with `nan` minimum
// (maximum): whether `a` is the kept operand.
const fn fminmax(a: f64, c: f64, min: bool, nan: bool) bool {
    if a != a || c != c {
        return ast::pick(nan, a != a, c != c);
    }
    if a != c {
        return a < c == min;
    }
    return fl::f64_bits(a) >> 63 != 0 == min;
}

// `x` as the bits of a lane of float type `lt` (an f32 lane rounds once).
const fn from_f64(lt: u8, x: f64) u64 {
    if lt == T_F32 {
        return fl::f32_bits(x as f32);
    }
    return fl::f64_bits(x);
}

extend Eval {
    // The element of type `lt` `k` elements past address `p`, read into (`load`) or written from lane
    // `i` of the vector at word `vw`.
    fn lane_mem(self: &mut Self, p: u64, k: u64, lt: u8, vw: u32, i: u32, load: bool) bool {
        let lb = type_bits(lt, 8);
        let at = p + k * (lb / 8) as u64;
        let w0 = self.vals.len() as u32;
        self.vals.push(0);
        let ok = if load {
            self.load(at, lt, w0)
        } else {
            self.vals[w0 as usize] = get_lane(&self.vals, vw, i, lb);
            self.store(at, lt, w0)
        };
        if ok && load {
            let x = self.vals[w0 as usize];
            set_lane(&mut self.vals, vw, i, lb, x);
        }
        self.vals.truncate(w0 as usize);
        return ok;
    }

    // `load`, `store` and their raw forms: N elements from the slice's pointer at the checked start,
    // or through the pointer.
    fn vmem(self: &mut Self, t: Inst, c: u8, w: &[u32; 4], ty: &[u8; 4], dst: u32) bool {
        let ptr = self.ptr_bytes;
        let raw = c == core::SIMD_LOAD_RAW || c == core::SIMD_STORE_RAW;
        let load = c == core::SIMD_LOAD || c == core::SIMD_LOAD_RAW;
        let mut p = self.vals[w[0] as usize];
        let mut start: u64 = 0;
        if !raw {
            // Operand 0 is the slice view's address: its pointer is the first field.
            if !self.load1(p, T_PTR, &mut p) {
                return false;
            }
            start = trunc_bits(self.vals[w[1] as usize], ptr * 8);
        }
        let vt = ast::pick(load, t.ty, ty[ast::pick(raw, 1usize, 2)]);
        let vw = ast::pick(load, dst, w[ast::pick(raw, 1usize, 2)]);
        for i in 0..lanes(vt) {
            if !self.lane_mem(p, start + i as u64, lane_type(vt), vw, i, load) {
                return false;
            }
        }
        return true;
    }

    // The masked, partial and gather forms: every active lane is checked before the first access,
    // and the lowest failing one traps; an inactive lane never touches its element.
    fn vmem_masked(self: &mut Self, t: Inst, c: u8, w: &[u32; 4], ty: &[u8; 4], dst: u32) bool {
        let ptr = self.ptr_bytes;
        let op = core::simd_op(c);
        let ar = op.arity as usize;
        let store = op.rule == core::SR_MSTORE;
        let vt = ty[ar - 1];
        let vw0 = w[ar - 1];
        let lt = lane_type(vt);
        let n = lanes(vt);
        let ptrs = c == core::SIMD_GATHER_PTR || c == core::SIMD_SCATTER_PTR;
        let gat = c == core::SIMD_GATHER || c == core::SIMD_SCATTER || c == core::SIMD_GATHER_UNCHECKED;
        let sl = c < core::SIMD_GATHER_PTR;
        let unchecked = c == core::SIMD_GATHER_UNCHECKED || c == core::SIMD_SCATTER && (t.aux & VOP_UNCHECKED) != 0;
        let mut p = self.vals[w[0] as usize];
        let mut len: u64 = 0;
        if sl && (!unchecked && !self.load1(p + ptr as u64, ast::pick(ptr == 8, T_I64, T_I32), &mut len) || !self.load1(
            p,
            T_PTR,
            &mut p,
        )) {
            return false;
        }
        let start = if sl && !gat {
            trunc_bits(self.vals[w[1] as usize], ptr * 8)
        } else {
            0
        };
        // The index vector of a gather or scatter.
        let iw = w[1];
        let ib = if gat {
            type_bits(lane_type(ty[1]), 8)
        } else {
            0
        };
        let mut act: u64 = if c == core::SIMD_LOAD_OR {
            0
        } else {
            self.vals[w[ar - 2] as usize]
        };
        if c == core::SIMD_LOAD_OR {
            for i in 0..n {
                if start <= len && i as u64 < len - start {
                    act = act | 1u64 << i as u64;
                }
            }
        }
        if n < 64 {
            act = act & (1u64 << n as u64) - 1;
        }
        let count = act.count_ones() as u64;
        if c == core::SIMD_COMPRESS_STORE && (start > len || count > len - start) {
            let mut m = String::new();
            m.format_into("index out of bounds: {} lanes from {} but the length is {}", count, start, len);
            return self.stop(iri::IT_TRAP_UB_OOB, &m);
        }
        if sl && !unchecked && c != core::SIMD_COMPRESS_STORE {
            for i in 0..n {
                let ix = if gat {
                    get_lane(&self.vals, iw, i, ib)
                } else {
                    start
                };
                let bad = if gat {
                    ix >= len
                } else {
                    start > len || i as u64 >= len - start
                };
                if (act >> i as u64 & 1) != 0 && bad {
                    let mut m = String::new();
                    if gat {
                        m.format_into("lane {}: index out of bounds: the index is {} but the length is {}", i, ix, len);
                    } else {
                        m.format_into(
                            "lane {}: index out of bounds: the index is {} + {} but the length is {}",
                            i,
                            start,
                            i,
                            len,
                        );
                    }
                    return self.stop(iri::IT_TRAP_UB_OOB, &m);
                }
            }
        }
        // A load starts from the fallback lanes.
        if !store {
            self.copy_words(dst, vw0, value_words(t.ty, ptr));
        }
        let vw = ast::pick(store, vw0, dst);
        let mut k: u64 = 0;
        for i in 0..n {
            if (act >> i as u64 & 1) == 0 {
                continue;
            }
            let mut base = p;
            let at = if ptrs {
                // Lane i's pointer: element i of the pointer array at operand 0's address.
                if !self.load1(p + i as u64 * ptr as u64, T_PTR, &mut base) {
                    return false;
                }
                0
            } else if gat {
                get_lane(&self.vals, iw, i, ib)
            } else if c == core::SIMD_COMPRESS_STORE {
                start + k
            } else {
                start + i as u64
            };
            k += 1;
            if !self.lane_mem(base, at, lt, vw, i, !store && c != core::SIMD_COMPRESS_STORE) {
                return false;
            }
        }
        if c == core::SIMD_COMPRESS_STORE && t.ty != T_NONE {
            self.put(dst, count);
        }
        return true;
    }
}

extend Eval {
    // The reductions and `dot` over the lanes of operand 0 (and 1): a left-to-right fold, the
    // halving tree, the lowest extreme lane, or the exact-result test.
    fn vreduce(self: &mut Self, t: Inst, c: u8, sg: bool, w: &[u32; 4], ty: &[u8; 4], dst: u32) bool {
        let vt = ty[0];
        let lt = lane_type(vt);
        let lb = type_bits(lt, 8);
        let n = lanes(vt);
        let fl = is_float(lt);
        if c == core::SIMD_REDUCE_ADD_OVF || c == core::SIMD_REDUCE_MUL_OVF {
            self.put(dst, ast::pick(exact_fits(c == core::SIMD_REDUCE_ADD_OVF, &self.vals, w[0], n, lb, sg), 0u64, 1));
            return true;
        }
        if c >= core::SIMD_ARG_MIN && c <= core::SIMD_ARG_MAX_NUM {
            // The lowest lane whose value beats every lane before it; a NaN lane never does, and -0.0
            // is below +0.0.
            let min = c == core::SIMD_ARG_MIN || c == core::SIMD_ARG_MIN_NUM;
            let mut best = n;
            for i in 0..n {
                let l = get_lane(&self.vals, w[0], i, lb);
                if fl && to_f64(lt, l) != to_f64(lt, l) {
                    continue;
                }
                if best == n {
                    best = i;
                    continue;
                }
                let o = get_lane(&self.vals, w[0], best, lb);
                let beats = if fl {
                    let x = to_f64(lt, l);
                    let y = to_f64(lt, o);
                    let xs = l >> (lb - 1) as u64 != 0;
                    let ys = o >> (lb - 1) as u64 != 0;
                    x != y && x < y == min || x == y && xs != ys && xs == min
                } else {
                    let x = lane_val(l, lb, sg);
                    let y = lane_val(o, lb, sg);
                    x != y && ast::pick(sg, x < y, x as u64 < y as u64) == min
                };
                if beats {
                    best = i;
                }
            }
            self.put(dst, best);
            return true;
        }
        // The accumulator's type: the result's (`dot` widens each product to it).
        let at = t.ty;
        let ab = type_bits(at, 8);
        let add = c == core::SIMD_REDUCE_ADD || c == core::SIMD_REDUCE_ADD_ORD || c == core::SIMD_REDUCE_ADD_TREE || c == core::SIMD_DOT;
        let mul = c == core::SIMD_REDUCE_MUL || c == core::SIMD_REDUCE_MUL_ORD || c == core::SIMD_REDUCE_MUL_TREE;
        // Lane i as the accumulator's type: for `dot` the product, rounded or wrapped there.
        let w0 = self.vals.len() as u32;
        for i in 0..n {
            let mut a = get_lane(&self.vals, w[0], i, lb);
            if c == core::SIMD_DOT {
                let q0 = get_lane(&self.vals, w[1], i, lb);
                if fl {
                    let p = from_f64(at, to_f64(lt, a));
                    let q = from_f64(at, to_f64(lt, q0));
                    a = float_op(O_FMUL, at, p, q);
                } else {
                    let p = lane_val(a, lb, sg) as u64;
                    let q = lane_val(q0, lb, sg) as u64;
                    a = trunc_bits(p.wrapping_mul(q), ab);
                }
            }
            self.vals.push(a);
        }
        let fop = ast::pick(add, O_FADD, O_FMUL);
        if c == core::SIMD_REDUCE_ADD_TREE || c == core::SIMD_REDUCE_MUL_TREE {
            // Halves: lane i of the lower half with lane i of the upper, until one lane.
            let mut h = n / 2;
            while h != 0 {
                for i in 0..h {
                    let x = float_op(fop, at, self.vals[(w0 + i) as usize], self.vals[(w0 + i + h) as usize]);
                    self.vals[(w0 + i) as usize] = x;
                }
                h = h / 2;
            }
            let r = self.vals[w0 as usize];
            self.vals.truncate(w0 as usize);
            self.put(dst, r);
            return true;
        }
        let ffold = fl && (add || mul);
        let mut acc = if ffold {
            from_f64(at, ast::pick(add, -0.0, 1.0))
        } else if c == core::SIMD_DOT {
            0
        } else {
            self.vals[w0 as usize]
        };
        let from = ast::pick(ffold || c == core::SIMD_DOT, 0u32, 1);
        for i in from..n {
            let a = self.vals[(w0 + i) as usize];
            if ffold {
                acc = float_op(fop, at, acc, a);
            } else if fl {
                // min_num, max_num, minimum, maximum: the lane rule, the kept operand itself.
                let lo = c == core::SIMD_REDUCE_MIN_NUM || c == core::SIMD_REDUCE_MINIMUM;
                acc = ast::pick(fminmax(to_f64(at, acc), to_f64(at, a), lo, c >= core::SIMD_REDUCE_MINIMUM), acc, a);
            } else if c == core::SIMD_REDUCE_AND {
                acc = acc & a;
            } else if c == core::SIMD_REDUCE_OR {
                acc = acc | a;
            } else if c == core::SIMD_REDUCE_XOR {
                acc = acc ^ a;
            } else if add {
                acc = trunc_bits(acc.wrapping_add(a), ab);
            } else if mul {
                acc = trunc_bits(acc.wrapping_mul(a), ab);
            } else {
                let x = lane_val(acc, ab, sg);
                let y = lane_val(a, ab, sg);
                let less = ast::pick(sg, y < x, y as u64 < x as u64);
                acc = ast::pick(less == (c == core::SIMD_REDUCE_MIN), a, acc);
            }
        }
        self.vals.truncate(w0 as usize);
        self.put(dst, acc);
        return true;
    }

    // The index forms (`swizzle`, `shuffle`, `swizzle_or_zero`, `swizzle_oob`) and `compress`,
    // `expand`.
    const fn vrearrange(self: &mut Self, b: &Body, t: Inst, c: u8, w: &[u32; 4], ty: &[u8; 4], dst: u32) bool {
        let rule = core::simd_op(c).rule;
        let vt = ast::pick(rule == core::SR_MASKED, ty[1], ty[0]);
        let lt = lane_type(vt);
        let lb = type_bits(lt, 8);
        let n = lanes(vt);
        if rule == core::SR_MASKED {
            // compress: the active lanes of v from position 0; expand: active lane i takes the next
            // packed lane. The rest come from `fill`.
            for i in 0..n {
                let x = get_lane(&self.vals, w[2], i, lb);
                set_lane(&mut self.vals, dst, i, lb, x);
            }
            let m = self.vals[w[0] as usize];
            let mut k: u32 = 0;
            for i in 0..n {
                if (m >> i as u64 & 1) != 0 {
                    let (to, from) = if c == core::SIMD_COMPRESS {
                        (k, i)
                    } else {
                        (i, k)
                    };
                    let x = get_lane(&self.vals, w[1], from, lb);
                    set_lane(&mut self.vals, dst, to, lb, x);
                    k += 1;
                }
            }
            return true;
        }
        let swz2 = c == core::SIMD_SWIZZLE2_ZERO || c == core::SIMD_SWIZZLE2_OOB;
        let oob = c == core::SIMD_SWIZZLE_OOB || c == core::SIMD_SWIZZLE2_OOB;
        let iop = ast::pick(swz2, 2usize, 1usize);
        let cnt = if rule == core::SR_INDEX {
            b.pool[t.c as usize]
        } else {
            lanes(ty[iop])
        };
        let ib = if rule == core::SR_RT_INDEX {
            type_bits(lane_type(ty[iop]), 8)
        } else {
            0
        };
        let lim: u64 = ast::pick(swz2, 2 * n as u64, n);
        let mut bits: u64 = 0;
        for i in 0..cnt {
            let k = if rule == core::SR_INDEX {
                b.pool[(t.c + 1 + i) as usize] as u64
            } else {
                get_lane(&self.vals, w[iop], i, ib)
            };
            if oob {
                bits = bits | ast::pick(k >= lim, 1u64, 0) << i as u64;
                continue;
            }
            let x = if k < n as u64 {
                get_lane(&self.vals, w[0], k as u32, lb)
            } else if (c == core::SIMD_SHUFFLE || c == core::SIMD_SWIZZLE2_ZERO) && k < 2 * n as u64 {
                get_lane(&self.vals, w[1], (k - n as u64) as u32, lb)
            } else if c == core::SIMD_SHUFFLE {
                // Of three vectors (`lir::loops`' groups of every third element).
                get_lane(&self.vals, w[2], (k - 2 * n as u64) as u32, lb)
            } else {
                0
            };
            set_lane(&mut self.vals, dst, i, lb, x);
        }
        if oob {
            self.put(dst, bits);
        }
        return true;
    }
}

// Whether the exact sum (`add`) or product of the `n` integer lanes of `lb` bits (signed `sg`) at
// word `w` fits their type. The sum runs in 128 bits (`hi`:`lo`); a product with no zero lane only
// grows in magnitude, so one past 64 bits never fits.
const fn exact_fits(add: bool, vals: &Vector<u64>, w: u32, n: u32, lb: u32, sg: bool) bool {
    let mut lo: u64 = ast::pick(add, 0u64, 1);
    let mut hi: i64 = 0;
    let mut neg = false;
    let mut over = false;
    for i in 0..n {
        let a = lane_val(get_lane(vals, w, i, lb), lb, sg);
        if add {
            let s = lo.wrapping_add(a as u64);
            hi = hi + ast::pick(sg && a < 0, -1i64, 0) + ast::pick(s < lo, 1i64, 0);
            lo = s;
            continue;
        }
        let mag = ast::pick(sg && a < 0, (a as u64).wrapping_neg(), a as u64);
        if mag == 0 {
            return true;
        }
        neg = neg != (sg && a < 0);
        over = over || lo > 0xFFFFFFFFFFFFFFFFu64 / mag;
        lo = lo.wrapping_mul(mag);
    }
    if add {
        return ast::pick(
            sg,
            hi == lo as i64 >> 63 && lane_fits(lo as i64, lb, true),
            hi == 0 && (lb == 64 || lo >> lb as u64 == 0),
        );
    }
    let mut lim = 1u64 << (lb - 1) as u64;
    if !sg {
        lim = lim - 1 + lim;
    }
    return !over && (!sg && lo <= lim || sg && (lo < lim || neg && lo == lim));
}

extend Eval {
    // Count one malloc-family call of `n` bytes when the accounting is on.
    const fn count_alloc(self: &mut Self, n: u64) {
        if self.acct_on {
            self.acct_calls += 1;
            self.acct_bytes = self.acct_bytes.wrapping_add(n);
        }
    }
}

// `float_op`: a NaN with its quiet bit set is a NaN, the result `float_op` gives for a NaN operand.
lemma quiet_holds(v: f64, u: f32)
    requires v != v && u != u
    ensures f64::from_bits(v.to_bits() | 0x8000000000000) != f64::from_bits(v.to_bits() | 0x8000000000000)
    ensures f32::from_bits(u.to_bits() | 0x400000) != f32::from_bits(u.to_bits() | 0x400000)
    ensures f64::from_bits(0x7FF8000000000000) != f64::from_bits(0x7FF8000000000000)
    ensures f32::from_bits(0x7FC00000) != f32::from_bits(0x7FC00000)
{}

// ---- The 128-bit arithmetic, proved ----

// A 64-bit word's split at bit 32.
lemma split32(v: u64)
    ensures v as int == (v >> 32) as int * 4294967296 + (v & 0xFFFFFFFF) as int
{}
// The schoolbook product of two numbers of two 32-bit digits.
lemma expand(x1: int, x0: int, y1: int, y0: int)
    ensures (x1 * 4294967296 + x0) * (y1 * 4294967296 + y0) == x1 * y1 * 18446744073709551616 + (x0 * y1 + x1 * y0) * 4294967296 + x0 * y0
{}

// The carries of the middle digits: the low word and the high word of the sum.
lemma carries(a: int, ph0: int, pl0: int, ph1: int, pl1: int, ph2: int, pl2: int, mh: int, ml: int)
    requires ph0 + pl1 + pl2 == mh * 4294967296 + ml
    ensures (a + ph1 + ph2 + mh) * 18446744073709551616 + (ml * 4294967296 + pl0) == a * 18446744073709551616 + (ph1 * 4294967296 + pl1 + (ph2 * 4294967296 + pl2)) * 4294967296 + (ph0 * 4294967296 + pl0)
{}

// The words of the product of `x` and `y`: `x * y == hi * 2^64 + lo`.
lemma mul64_value(x: u64, y: u64)
    ensures x as int * y as int == mul64(x, y).1 as int * 18446744073709551616 + mul64(x, y).0 as int
{
    let (x0, x1) = (x & 0xFFFFFFFF, x >> 32);
    let (y0, y1) = (y & 0xFFFFFFFF, y >> 32);
    split32(x);
    split32(y);
    expand(x1 as int, x0 as int, y1 as int, y0 as int);
    let p00 = x0 * y0;
    let p01 = x0 * y1;
    let p10 = x1 * y0;
    split32(p00);
    split32(p01);
    split32(p10);
    let mid = (p00 >> 32) + (p01 & 0xFFFFFFFF) + (p10 & 0xFFFFFFFF);
    split32(mid);
    assert (mid << 32 | p00 & 0xFFFFFFFF) as int == (mid & 0xFFFFFFFF) as int * 4294967296 + (p00 & 0xFFFFFFFF) as int by {};
    carries(
        (x1 * y1) as int,
        (p00 >> 32) as int,
        (p00 & 0xFFFFFFFF) as int,
        (p01 >> 32) as int,
        (p01 & 0xFFFFFFFF) as int,
        (p10 >> 32) as int,
        (p10 & 0xFFFFFFFF) as int,
        (mid >> 32) as int,
        (mid & 0xFFFFFFFF) as int,
    );
}

// `mul64`, by 32-bit halves: the product's low word and its high word, `mul_high`'s 64-bit form.
pub(package) lemma mul64_holds(x: u64, y: u64)
    ensures mul64(x, y).0 == x.wrapping_mul(y)
    ensures mul64(x, y).1 == mul_high(false, x, y, 64)
{
    mul64_value(x, y);
}

// The 128-bit value of words `l` and `h`, unsigned and signed.
spec fn v128(l: u64, h: u64) int {
    return h as int * 18446744073709551616 + l as int;
}

spec fn s128(l: u64, h: u64) int {
    return (h as i64) as int * 18446744073709551616 + l as int;
}

// 2^128.
spec fn m128() int {
    return 340282366920938463463374607431768211456;
}

// The words of `int128_fold`'s result.
spec fn f_lo(op: u8, xl: u64, xh: u64, yl: u64, yh: u64) u64 {
    let (_, l, _) = int128_fold(op, xl, xh, yl, yh);
    return l;
}

spec fn f_hi(op: u8, xl: u64, xh: u64, yl: u64, yh: u64) u64 {
    let (_, _, h) = int128_fold(op, xl, xh, yl, yh);
    return h;
}

// A word sum and its carry; a word difference and its borrow.
lemma carry64(a: u64, b: u64)
    ensures a.wrapping_add(b) as int + if a.wrapping_add(b) < a {
        18446744073709551616
    } else {
        0
    } == a as int + b as int
    ensures a.wrapping_sub(b) as int == a as int - b as int + if a < b {
        18446744073709551616
    } else {
        0
    }
{}

// `int128_fold`'s sum and difference: the 128-bit result modulo 2^128.
lemma add128_holds(xl: u64, xh: u64, yl: u64, yh: u64)
    ensures v128(f_lo(O_ADD, xl, xh, yl, yh), f_hi(O_ADD, xl, xh, yl, yh)) == v128(xl, xh) + v128(yl, yh) || v128(
        f_lo(O_ADD, xl, xh, yl, yh),
        f_hi(O_ADD, xl, xh, yl, yh),
    ) == v128(xl, xh) + v128(yl, yh) - m128()
{
    carry64(xl, yl);
    carry64(xh, yh);
    carry64(xh.wrapping_add(yh), (xl.wrapping_add(yl) < xl) as u64);
}

lemma sub128_holds(xl: u64, xh: u64, yl: u64, yh: u64)
    ensures v128(f_lo(O_SUB, xl, xh, yl, yh), f_hi(O_SUB, xl, xh, yl, yh)) == v128(xl, xh) - v128(yl, yh) || v128(
        f_lo(O_SUB, xl, xh, yl, yh),
        f_hi(O_SUB, xl, xh, yl, yh),
    ) == v128(xl, xh) - v128(yl, yh) + m128()
{
    carry64(xl, yl);
    carry64(xh, yh);
    carry64(xh.wrapping_sub(yh), (xl < yl) as u64);
}

// A wrapped word product and sum: the exact value less its multiple of 2^64.
lemma wrap64(a: u64, b: u64)
    ensures a.wrapping_mul(b) as int == a as int * b as int - a as int * b as int / 18446744073709551616 * 18446744073709551616
    ensures a.wrapping_add(b) as int == a as int + b as int - (a as int + b as int) / 18446744073709551616 * 18446744073709551616
{}

// The words of a product of two 128-bit values, as the product less the multiple `k` of 2^128.
lemma mul_digits(xl: int, xh: int, yl: int, yh: int, pl: int, ph: int, rh: int, w: int)
    requires xl * yl == ph * 18446744073709551616 + pl
    requires rh == ph + xl * yh + xh * yl - w * 18446744073709551616
    ensures (xh * 18446744073709551616 + xl) * (yh * 18446744073709551616 + yl) - (rh * 18446744073709551616 + pl) == (xh * yh + w) * m128()
{}

// `int128_fold`'s product: the 128-bit product modulo 2^128.
lemma mul128_holds(xl: u64, xh: u64, yl: u64, yh: u64)
    ensures v128(f_lo(O_MUL, xl, xh, yl, yh), f_hi(O_MUL, xl, xh, yl, yh)) == v128(xl, xh) * v128(yl, yh) % m128()
{
    mul64_value(xl, yl);
    let (pl, ph) = mul64(xl, yl);
    let a = xl.wrapping_mul(yh);
    let b = xh.wrapping_mul(yl);
    let s1 = ph.wrapping_add(a);
    wrap64(xl, yh);
    wrap64(xh, yl);
    wrap64(ph, a);
    wrap64(s1, b);
    let w = xl as int * yh as int / 18446744073709551616 + xh as int * yl as int / 18446744073709551616 + (ph as int + a as int) / 18446744073709551616 + (s1 as int + b as int) / 18446744073709551616;
    mul_digits(xl as int, xh as int, yl as int, yh as int, pl as int, ph as int, s1.wrapping_add(b) as int, w);
    arith::mul_nonneg(v128(xl, xh), v128(yl, yh));
    arith::mul_nonneg(xh as int * yh as int, 1);
    arith::mod_unique(v128(xl, xh) * v128(yl, yh), xh as int * yh as int + w, v128(pl, s1.wrapping_add(b)), m128());
}

// The words of `neg_if`'s negation.
spec fn n_lo(l: u64, h: u64) u64 {
    let (a, _) = neg_if(true, l, h);
    return a;
}

spec fn n_hi(l: u64, h: u64) u64 {
    let (_, b) = neg_if(true, l, h);
    return b;
}

// `neg_if`'s negation, and `int128_fold`'s: 2^128 less the value (0 for 0).
lemma neg128_holds(l: u64, h: u64)
    ensures v128(n_lo(l, h), n_hi(l, h)) == if v128(l, h) == 0 {
        0
    } else {
        m128() - v128(l, h)
    }
    ensures f_lo(O_NEG, l, h, 0, 0) == n_lo(l, h) && f_hi(O_NEG, l, h, 0, 0) == n_hi(l, h)
{
    words_eq(l, h, 0, 0);
    assert ~h == 0xFFFFFFFFFFFFFFFF - h by {};
    if l == 0 {
        assert (~h).wrapping_add(1) as int == if h == 0 {
            0
        } else {
            18446744073709551616 - h as int
        } by {};
    } else {
        assert 0u64.wrapping_sub(l) as int == 18446744073709551616 - l as int by {};
    }
}

// Two-digit numbers in base 2^64 compare by their high digits, then their low ones.
lemma digits_order(a: int, b: int, l1: int, l2: int)
    requires l1 >= 0 && l1 < 18446744073709551616 && l2 >= 0 && l2 < 18446744073709551616
    ensures a * 18446744073709551616 + l1 < b * 18446744073709551616 + l2 == (a < b || a == b && l1 < l2)
    ensures a * 18446744073709551616 + l1 == b * 18446744073709551616 + l2 == (a == b && l1 == l2)
{
    if a < b {
        assert a * 18446744073709551616 + 18446744073709551616 <= b * 18446744073709551616 by {};
    }
    if b < a {
        assert b * 18446744073709551616 + 18446744073709551616 <= a * 18446744073709551616 by {};
    }
}

// Two pairs of words are equal where their values are.
lemma words_eq(xl: u64, xh: u64, yl: u64, yh: u64)
    ensures v128(xl, xh) == v128(yl, yh) == (xl == yl && xh == yh)
    ensures s128(xl, xh) == s128(yl, yh) == (xl == yl && xh == yh)
{
    digits_order(xh as int, yh as int, xl as int, yl as int);
    digits_order((xh as i64) as int, (yh as i64) as int, xl as int, yl as int);
    assert (xh as i64) as int == (yh as i64) as int == (xh == yh) by {};
}

// `icmp128`: the order of the 128-bit values, unsigned and signed.
lemma icmp128_holds(xl: u64, xh: u64, yl: u64, yh: u64)
    ensures icmp128(C_EQ, xl, xh, yl, yh) == (v128(xl, xh) == v128(yl, yh))
    ensures icmp128(C_ULT, xl, xh, yl, yh) == v128(xl, xh) < v128(yl, yh) && icmp128(C_ULE, xl, xh, yl, yh) == v128(
        xl,
        xh,
    ) <= v128(yl, yh)
    ensures icmp128(C_SLT, xl, xh, yl, yh) == s128(xl, xh) < s128(yl, yh) && icmp128(C_SLE, xl, xh, yl, yh) == s128(
        xl,
        xh,
    ) <= s128(yl, yh)
    ensures icmp128(C_UGT, xl, xh, yl, yh) == v128(xl, xh) > v128(yl, yh) && icmp128(C_UGE, xl, xh, yl, yh) == v128(
        xl,
        xh,
    ) >= v128(yl, yh)
    ensures icmp128(C_SGT, xl, xh, yl, yh) == s128(xl, xh) > s128(yl, yh) && icmp128(C_SGE, xl, xh, yl, yh) == s128(
        xl,
        xh,
    ) >= s128(yl, yh)
    ensures icmp128(C_NE, xl, xh, yl, yh) == (v128(xl, xh) != v128(yl, yh))
{
    words_eq(xl, xh, yl, yh);
    digits_order(xh as int, yh as int, xl as int, yl as int);
    digits_order(yh as int, xh as int, yl as int, xl as int);
    digits_order((xh as i64) as int, (yh as i64) as int, xl as int, yl as int);
    digits_order((yh as i64) as int, (xh as i64) as int, yl as int, xl as int);
    assert (xh as i64) as int < (yh as i64) as int == xh as i64 < yh as i64 by {};
    assert (xh as i64) as int == (yh as i64) as int == (xh == yh) by {};
}

// The words as one 128-bit integer.
const fn as128(l: u64, h: u64) u128 {
    return h as u128 << 64usize | l;
}

// An arithmetic shift of a 128-bit value: its logical shift, with the bits shifted in set when the value
// is negative.
lemma ashr128_fill(v: u128, n: usize)
    requires n < 128
    ensures (v as i128 >> n) as u128 == (v >> n | if v >> 127usize != 0 {
        ~(0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFu128 >> n)
    } else {
        0u128
    })
{}

// A shift by `64 - k` (`k` 1 to 63) is one by 1, then one by `63 - k`.
lemma cross64(l: u64, h: u64, k: u64)
    requires k >= 1 && k < 64
    ensures l >> 64 - k == l >> 1 >> 63 - k && h << 64 - k == h << 1 << 63 - k
{}

// The words of `shift128`'s result.
spec fn sh_lo(op: u8, l: u64, h: u64, n: u32) u64 {
    let (a, _) = shift128(op, l, h, n);
    return a;
}

spec fn sh_hi(op: u8, l: u64, h: u64, n: u32) u64 {
    let (_, b) = shift128(op, l, h, n);
    return b;
}

// `shift128`: the 128-bit shifts of the words' value (an arithmetic shift as `i128`'s), below 64 and from
// 64.
lemma shift128_in(l: u64, h: u64, n: u32)
    requires n < 64
    ensures as128(sh_lo(O_SHL, l, h, n), sh_hi(O_SHL, l, h, n)) == as128(l, h) << n as usize
    ensures as128(sh_lo(O_LSHR, l, h, n), sh_hi(O_LSHR, l, h, n)) == as128(l, h) >> n as usize
    ensures as128(sh_lo(O_ASHR, l, h, n), sh_hi(O_ASHR, l, h, n)) == (as128(l, h) as i128 >> n as usize) as u128
{
    if n != 0 {
        cross64(l, h, n);
    }
    ashr_in(l, h, n);
}

lemma shift128_past(l: u64, h: u64, n: u32)
    requires n >= 64 && n < 128
    ensures as128(sh_lo(O_SHL, l, h, n), sh_hi(O_SHL, l, h, n)) == as128(l, h) << n as usize
    ensures as128(sh_lo(O_LSHR, l, h, n), sh_hi(O_LSHR, l, h, n)) == as128(l, h) >> n as usize
    ensures as128(sh_lo(O_ASHR, l, h, n), sh_hi(O_ASHR, l, h, n)) == (as128(l, h) as i128 >> n as usize) as u128
{
    ashr_past(l, h, n);
}

// The arithmetic shifts apart: their 128-bit constants make a proof's numbers wide, the others' stay narrow.
lemma ashr_in(l: u64, h: u64, n: u32)
    requires n < 64
    ensures as128(sh_lo(O_ASHR, l, h, n), sh_hi(O_ASHR, l, h, n)) == (as128(l, h) as i128 >> n as usize) as u128
{
    if n != 0 {
        cross64(l, h, n);
    }
    ashr128_fill(as128(l, h), n as usize);
}

lemma ashr_past(l: u64, h: u64, n: u32)
    requires n >= 64 && n < 128
    ensures as128(sh_lo(O_ASHR, l, h, n), sh_hi(O_ASHR, l, h, n)) == (as128(l, h) as i128 >> n as usize) as u128
{
    ashr128_fill(as128(l, h), n as usize);

    assert as128(sh_lo(O_ASHR, l, h, n), sh_hi(O_ASHR, l, h, n)) == (as128(l, h) >> n as usize | if as128(l, h) >> 127usize != 0 {
        ~(0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFu128 >> n as usize)
    } else {
        0u128
    }) by {};
}

// ---- The long division ----

// `x >> s`, 0 from 128 on.
spec fn sh(x: u128, s: usize) u128 {
    return if s >= 128 {
        0u128
    } else {
        x >> s
    };
}

// Whether the bits of `x` below `s` are 0.
spec fn lowz(x: u128, s: usize) bool {
    return if s >= 128 {
        x == 0
    } else {
        x >> s << s == x
    };
}

lemma low_bit(x: u128)
    ensures (x >> 1usize << 1usize | x & 1) == x
{}

// The dividend's bits from `i` on: those from `i + 1` on, then bit `i`.
lemma prefix_bits(a: u128, i: usize)
    requires i < 128
    ensures sh(a, i) == (sh(a, i + 1) << 1usize | a >> i & 1)
    ensures sh(a, i + 1) < 1u128 << 127 - i
{
    low_bit(a >> i);
    if i < 127 {
        assert a >> i >> 1usize == a >> i + 1 by {};
        assert sh(a, i + 1) == a >> i + 1 by {};
    }
}

// The quotient's bits from `i` on, with bit `i` set or not.
lemma quotient_bits(q: u128, i: usize)
    requires i < 128 && lowz(q, i + 1)
    ensures sh(q | 1u128 << i, i) == (sh(q, i + 1) << 1usize | 1)
    ensures sh(q, i) == sh(q, i + 1) << 1usize
    ensures lowz(q | 1u128 << i, i) && lowz(q, i)
    ensures sh(q, i + 1) < 1u128 << 127usize
{
    low_bit(q >> i);
    low_bit((q | 1u128 << i) >> i);
    assert 1u128 << i >> i == 1 by {};
    assert (q | 1u128 << i) >> i == (q >> i | 1) by {};
    if i < 127 {
        assert q >> i >> 1usize == q >> i + 1 by {};
        assert sh(q, i + 1) == q >> i + 1 by {};
        assert q >> i + 1 << i + 1 == q by {};
        assert q >> i == q >> i + 1 << 1usize by {};
        assert q >> i + 1 << 1usize << i == q >> i + 1 << i + 1 by {};
        assert q >> i << i == q by {};
    } else {
        assert q == 0 by {};
        assert q >> i << i == q by {};
    }
    assert (q >> i | 1) << i == (q >> i << i | 1u128 << i) by {};
    assert (q | 1u128 << i) >> i << i == (q | 1u128 << i) by {};
}

lemma twice(x: u128, b: u128)
    requires x < 1u128 << 127usize && b <= 1
    ensures (x << 1usize | b) as int == 2 * x as int + b as int
{
    assert (x << 1usize | b) == x * 2 + b by {};
}

// One step on the values: the remainder doubled, with the dividend's bit `i`, less the divisor where it
// holds it, and then the quotient's bit `i` set.
spec fn r_next(a: u128, b: u128, r: u128, i: usize) u128
    requires i < 128
{
    let t = r << 1usize | a >> i & 1;
    return if t >= b {
        t - b
    } else {
        t
    };
}

spec fn q_next(a: u128, b: u128, r: u128, q: u128, i: usize) u128
    requires i < 128
{
    return if (r << 1usize | a >> i & 1) >= b {
        q | 1u128 << i
    } else {
        q
    };
}

// The step keeps the invariant: `r < b`, and `r + b * q'` is the dividend's bits from `i` on, with `q'` the
// quotient's bits from `i` on, those below 0.
lemma step_holds(a: u128, b: u128, r: u128, q: u128, i: usize)
    requires i < 128 && b != 0 && r < b && lowz(q, i + 1)
    requires r as int + b as int * sh(q, i + 1) as int == sh(a, i + 1) as int
    ensures r_next(a, b, r, i) < b && lowz(q_next(a, b, r, q, i), i)
    ensures r_next(a, b, r, i) as int + b as int * sh(q_next(a, b, r, q, i), i) as int == sh(a, i) as int
{
    prefix_bits(a, i);
    quotient_bits(q, i);
    let bit = a >> i & 1;
    arith::mul_nonneg(b as int, sh(q, i + 1) as int);
    assert r <= sh(a, i + 1) by {};
    assert r < 1u128 << 127usize by {};
    assert bit <= 1 by {};
    twice(r, bit);
    twice(sh(a, i + 1), bit);
    twice(sh(q, i + 1), 1);
    twice(sh(q, i + 1), 0);
    let t = r << 1usize | bit;
    if t >= b {
        assert r_next(a, b, r, i) as int == t as int - b as int by {};
        assert sh(q_next(a, b, r, q, i), i) as int == 2 * sh(q, i + 1) as int + 1 by {};
    } else {
        assert r_next(a, b, r, i) == t by {};
        assert sh(q_next(a, b, r, q, i), i) as int == 2 * sh(q, i + 1) as int by {};
    }
}

// The word forms of the step, on the values.
lemma div_bit_words(al: u64, ah: u64, i: u32)
    requires i < 128
    ensures (bit_at(al, ah, i) & 1) as u128 == (as128(al, ah) >> i as usize & 1)
{
    if i >= 64 {
        assert as128(al, ah) >> i as usize == ah >> (i - 64) as u64 by {};
    }
}

lemma div_shift_in_words(rl: u64, rh: u64, b: u64)
    requires b <= 1
    ensures as128(rl << 1 | b, rh << 1 | rl >> 63) == (as128(rl, rh) << 1usize | b)
{}

lemma div_cmp_words(l: u64, h: u64, bl: u64, bh: u64)
    ensures (h > bh || h == bh && l >= bl) == as128(l, h) >= as128(bl, bh)
{}

lemma div_sub_words(l: u64, h: u64, bl: u64, bh: u64)
    requires as128(l, h) >= as128(bl, bh)
    ensures as128(l.wrapping_sub(bl), h.wrapping_sub(bh).wrapping_sub((l < bl) as u64)) == as128(l, h) - as128(bl, bh)
{}

lemma div_set_words(ql: u64, qh: u64, i: u32)
    requires i < 128
    ensures i < 64 || as128(ql, qh | 1u64 << (i - 64) as u64) == (as128(ql, qh) | 1u128 << i as usize)
    ensures i >= 64 || as128(ql | 1u64 << i as u64, qh) == (as128(ql, qh) | 1u128 << i as usize)
{}

lemma words_nonzero(l: u64, h: u64)
    requires l != 0 || h != 0
    ensures as128(l, h) > 0 && as128(0, 0) == 0
{}

// `int128_fold`'s unsigned quotient and remainder: the 128-bit `/` and `%`.
lemma udiv128_holds(xl: u64, xh: u64, yl: u64, yh: u64)
    requires yl != 0 || yh != 0
    ensures as128(f_lo(O_UDIV, xl, xh, yl, yh), f_hi(O_UDIV, xl, xh, yl, yh)) == as128(xl, xh) / as128(yl, yh)
    ensures as128(f_lo(O_UREM, xl, xh, yl, yh), f_hi(O_UREM, xl, xh, yl, yh)) == as128(xl, xh) % as128(yl, yh)
{
    let d = divmod128(xl, xh, yl, yh);
    words_nonzero(yl, yh);
    arith::mod_unique(as128(xl, xh) as int, as128(d.ql, d.qh) as int, as128(d.rl, d.rh) as int, as128(yl, yh) as int);
    assert as128(f_lo(O_UDIV, xl, xh, yl, yh), f_hi(O_UDIV, xl, xh, yl, yh)) == as128(d.ql, d.qh) by {};
    assert as128(f_lo(O_UREM, xl, xh, yl, yh), f_hi(O_UREM, xl, xh, yl, yh)) == as128(d.rl, d.rh) by {};
}

// The words' value as an integer, unsigned and signed.
lemma as128_value(l: u64, h: u64)
    ensures as128(l, h) as int == v128(l, h)
    ensures (as128(l, h) as i128) as int == s128(l, h)
    ensures h >> 63 != 0 == s128(l, h) < 0
    ensures s128(l, h) == if h >> 63 != 0 {
        v128(l, h) - m128()
    } else {
        v128(l, h)
    }
{
    assert as128(l, h) as int == v128(l, h) by {};
    if h >> 63 != 0 {
        assert (h as i64) as int == h as int - 18446744073709551616 by {};
        assert as128(l, h) >= 170141183460469231731687303715884105728 by {};
        assert (as128(l, h) as i128) as int == as128(l, h) as int - m128() by {};
    } else {
        assert (h as i64) as int == h as int by {};
        assert as128(l, h) < 170141183460469231731687303715884105728 by {};
        assert (as128(l, h) as i128) as int == as128(l, h) as int by {};
    }
}

// The words of `neg_if`'s result.
spec fn ng_lo(neg: bool, l: u64, h: u64) u64 {
    let (a, _) = neg_if(neg, l, h);
    return a;
}

spec fn ng_hi(neg: bool, l: u64, h: u64) u64 {
    let (_, b) = neg_if(neg, l, h);
    return b;
}

// The magnitude of the signed value of `l`, `h`: its words negated where it is negative.
lemma magnitude(l: u64, h: u64)
    ensures as128(ng_lo(h >> 63 != 0, l, h), ng_hi(h >> 63 != 0, l, h)) as int == if (as128(l, h) as i128) as int < 0 {
        -((as128(l, h) as i128) as int)
    } else {
        (as128(l, h) as i128) as int
    }
{
    as128_value(l, h);
    neg128_holds(l, h);
    as128_value(ng_lo(h >> 63 != 0, l, h), ng_hi(h >> 63 != 0, l, h));
    if h >> 63 != 0 {
        assert ng_lo(true, l, h) == n_lo(l, h) && ng_hi(true, l, h) == n_hi(l, h) by {};
    } else {
        assert ng_lo(false, l, h) == l && ng_hi(false, l, h) == h by {};
    }
}

// The truncated quotient and remainder of `x` by `y` (not 0) are the only `q`, `r` with `x == q * y + r`,
// `|r| < |y|` and `r` 0 or of `x`'s sign.
lemma trunc_unique(x: int, y: int, q: int, r: int)
    requires y != 0 && x == q * y + r
    requires r == 0 || r > 0 == x > 0
    requires r < y || r < -y
    requires -r < y || -r < -y
    ensures x / y == q && x % y == r
{
    let q0 = x / y;
    let r0 = x % y;
    assert x == q0 * y + r0 by {};
    if q0 > q {
        arith::mul_le(
            1,
            q0 - q,
            if y > 0 {
                y
            } else {
                -y
            },
        );
    } else if q0 < q {
        arith::mul_le(
            1,
            q - q0,
            if y > 0 {
                y
            } else {
                -y
            },
        );
    }
}

// A magnitude below 2^127 (2^127 itself for the quotient of the least value by 1) negated or not, read
// as `i128`.
lemma signed_words(neg: bool, l: u64, h: u64)
    requires as128(l, h) as int < 170141183460469231731687303715884105728 || neg && as128(l, h) as int == 170141183460469231731687303715884105728
    ensures (as128(ng_lo(neg, l, h), ng_hi(neg, l, h)) as i128) as int == if neg {
        -(as128(l, h) as int)
    } else {
        as128(l, h) as int
    }
{
    as128_value(l, h);
    neg128_holds(l, h);
    as128_value(ng_lo(neg, l, h), ng_hi(neg, l, h));
    if neg {
        assert ng_lo(true, l, h) == n_lo(l, h) && ng_hi(true, l, h) == n_hi(l, h) by {};
    } else {
        assert ng_lo(false, l, h) == l && ng_hi(false, l, h) == h by {};
    }
}

// Truncated division from that of the magnitudes: `a` and `b` of `x` and `y`, `q` and `r` their quotient
// and remainder. The quotient's sign is the product's of the signs, the remainder's the dividend's.
lemma signed_division(x: int, y: int, b: int, q: int, r: int)
    requires y != 0 && b == if y < 0 {
        -y
    } else {
        y
    }
    requires if x < 0 {
        -x
    } else {
        x
    } == r + b * q
    requires 0 <= r && r < b && q >= 0
    ensures x / y == if x < 0 != y < 0 {
        -q
    } else {
        q
    }
    ensures x % y == if x < 0 {
        -r
    } else {
        r
    }
{
    arith::mul_nonneg(b, q);
    trunc_unique(
        x,
        y,
        if x < 0 != y < 0 {
            -q
        } else {
            q
        },
        if x < 0 {
            -r
        } else {
            r
        },
    );
}

// The words `int128_fold` gives a signed quotient and remainder: the magnitudes' (`divmod128`) negated
// where the signs say.
lemma sdiv_words(xl: u64, xh: u64, yl: u64, yh: u64)
    requires ng_lo(yh >> 63 != 0, yl, yh) != 0 || ng_hi(yh >> 63 != 0, yl, yh) != 0
    requires !(xh == 0x8000000000000000 && xl == 0 && yl == 0xFFFFFFFFFFFFFFFF && yh == 0xFFFFFFFFFFFFFFFF)
    ensures f_lo(O_SDIV, xl, xh, yl, yh) == ng_lo(
        xh >> 63 != 0 != (yh >> 63 != 0),
        divmod128(
            ng_lo(xh >> 63 != 0, xl, xh),
            ng_hi(xh >> 63 != 0, xl, xh),
            ng_lo(yh >> 63 != 0, yl, yh),
            ng_hi(yh >> 63 != 0, yl, yh),
        ).ql,
        divmod128(
            ng_lo(xh >> 63 != 0, xl, xh),
            ng_hi(xh >> 63 != 0, xl, xh),
            ng_lo(yh >> 63 != 0, yl, yh),
            ng_hi(yh >> 63 != 0, yl, yh),
        ).qh,
    )
    ensures f_hi(O_SDIV, xl, xh, yl, yh) == ng_hi(
        xh >> 63 != 0 != (yh >> 63 != 0),
        divmod128(
            ng_lo(xh >> 63 != 0, xl, xh),
            ng_hi(xh >> 63 != 0, xl, xh),
            ng_lo(yh >> 63 != 0, yl, yh),
            ng_hi(yh >> 63 != 0, yl, yh),
        ).ql,
        divmod128(
            ng_lo(xh >> 63 != 0, xl, xh),
            ng_hi(xh >> 63 != 0, xl, xh),
            ng_lo(yh >> 63 != 0, yl, yh),
            ng_hi(yh >> 63 != 0, yl, yh),
        ).qh,
    )
    ensures f_lo(O_SREM, xl, xh, yl, yh) == ng_lo(
        xh >> 63 != 0,
        divmod128(
            ng_lo(xh >> 63 != 0, xl, xh),
            ng_hi(xh >> 63 != 0, xl, xh),
            ng_lo(yh >> 63 != 0, yl, yh),
            ng_hi(yh >> 63 != 0, yl, yh),
        ).rl,
        divmod128(
            ng_lo(xh >> 63 != 0, xl, xh),
            ng_hi(xh >> 63 != 0, xl, xh),
            ng_lo(yh >> 63 != 0, yl, yh),
            ng_hi(yh >> 63 != 0, yl, yh),
        ).rh,
    )
    ensures f_hi(O_SREM, xl, xh, yl, yh) == ng_hi(
        xh >> 63 != 0,
        divmod128(
            ng_lo(xh >> 63 != 0, xl, xh),
            ng_hi(xh >> 63 != 0, xl, xh),
            ng_lo(yh >> 63 != 0, yl, yh),
            ng_hi(yh >> 63 != 0, yl, yh),
        ).rl,
        divmod128(
            ng_lo(xh >> 63 != 0, xl, xh),
            ng_hi(xh >> 63 != 0, xl, xh),
            ng_lo(yh >> 63 != 0, yl, yh),
            ng_hi(yh >> 63 != 0, yl, yh),
        ).rh,
    )
{}

// A quotient of a magnitude of at most 2^127 is below 2^127, but for 2^127 by 1.
lemma quotient_bound(a: int, b: int, q: int, r: int)
    requires 0 <= a && a <= 170141183460469231731687303715884105728 && b >= 1 && 0 <= r && r < b && q >= 0
    requires a == r + b * q
    ensures q < 170141183460469231731687303715884105728 || q == a && b == 1
{
    arith::mul_le(1, b, q);
    if b >= 2 {
        arith::mul_le(2, b, q);
    }
}

// The signed quotient and remainder from the magnitudes' (`ql`, `qh`, `rl`, `rh`, as `divmod128` gives
// them), negated where the signs say.
lemma sdiv_value(xl: u64, xh: u64, yl: u64, yh: u64, ql: u64, qh: u64, rl: u64, rh: u64)
    requires yl != 0 || yh != 0
    requires !(xh == 0x8000000000000000 && xl == 0 && yl == 0xFFFFFFFFFFFFFFFF && yh == 0xFFFFFFFFFFFFFFFF)
    requires as128(rl, rh) < as128(ng_lo(yh >> 63 != 0, yl, yh), ng_hi(yh >> 63 != 0, yl, yh))
    requires as128(rl, rh) as int + as128(ng_lo(yh >> 63 != 0, yl, yh), ng_hi(yh >> 63 != 0, yl, yh)) as int * as128(
        ql,
        qh,
    ) as int == as128(ng_lo(xh >> 63 != 0, xl, xh), ng_hi(xh >> 63 != 0, xl, xh)) as int
    ensures (as128(ng_lo(xh >> 63 != 0 != (yh >> 63 != 0), ql, qh), ng_hi(xh >> 63 != 0 != (yh >> 63 != 0), ql, qh)) as i128) as int == (as128(
        xl,
        xh,
    ) as i128) as int / (as128(yl, yh) as i128) as int
    ensures (as128(ng_lo(xh >> 63 != 0, rl, rh), ng_hi(xh >> 63 != 0, rl, rh)) as i128) as int == (as128(xl, xh) as i128) as int % (as128(
        yl,
        yh,
    ) as i128) as int
{
    let xn = xh >> 63 != 0;
    let yn = yh >> 63 != 0;
    magnitude(xl, xh);
    magnitude(yl, yh);
    as128_value(xl, xh);
    as128_value(yl, yh);
    words_nonzero(yl, yh);
    let a = as128(ng_lo(xn, xl, xh), ng_hi(xn, xl, xh)) as int;
    let b = as128(ng_lo(yn, yl, yh), ng_hi(yn, yl, yh)) as int;
    let q = as128(ql, qh) as int;
    let r = as128(rl, rh) as int;
    assert (as128(yl, yh) as i128) as int != 0 && (as128(yl, yh) as i128) as int < 0 == yn && (as128(xl, xh) as i128) as int < 0 == xn by {};
    assert a <= 170141183460469231731687303715884105728 && b >= 1 by {};
    quotient_bound(a, b, q, r);
    assert q < 170141183460469231731687303715884105728 || xn != yn by {};
    signed_division((as128(xl, xh) as i128) as int, (as128(yl, yh) as i128) as int, b, q, r);
    signed_words(xn != yn, ql, qh);
    signed_words(xn, rl, rh);
}

// `int128_fold`'s signed quotient and remainder: `i128`'s `/` and `%` (truncated toward zero), the least
// value by -1 excluded (`FOLD_OVERFLOW`).
lemma sdiv128_holds(xl: u64, xh: u64, yl: u64, yh: u64)
    requires yl != 0 || yh != 0
    requires !(xh == 0x8000000000000000 && xl == 0 && yl == 0xFFFFFFFFFFFFFFFF && yh == 0xFFFFFFFFFFFFFFFF)
    ensures (as128(f_lo(O_SDIV, xl, xh, yl, yh), f_hi(O_SDIV, xl, xh, yl, yh)) as i128) as int == (as128(xl, xh) as i128) as int / (as128(
        yl,
        yh,
    ) as i128) as int
    ensures (as128(f_lo(O_SREM, xl, xh, yl, yh), f_hi(O_SREM, xl, xh, yl, yh)) as i128) as int == (as128(xl, xh) as i128) as int % (as128(
        yl,
        yh,
    ) as i128) as int
{
    let al = ng_lo(xh >> 63 != 0, xl, xh);
    let ah = ng_hi(xh >> 63 != 0, xl, xh);
    let bl = ng_lo(yh >> 63 != 0, yl, yh);
    let bh = ng_hi(yh >> 63 != 0, yl, yh);
    magnitude(yl, yh);
    as128_value(yl, yh);
    words_nonzero(yl, yh);
    assert bl != 0 || bh != 0 by {};
    let d = divmod128(al, ah, bl, bh);
    sdiv_words(xl, xh, yl, yh);
    sdiv_value(xl, xh, yl, yh, d.ql, d.qh, d.rl, d.rh);
}

// ---- Binary16, checked overflow, mul_high, fcmp and int_fold proved ----

// Every binary16 encoding round-trips through `half_to_f32_bits` and `f32_bits_to_half` when not NaN,
// preserves its sign bit, ±0 and ±inf, and quiets every NaN.
@prove_exhaustive
lemma half_roundtrip_holds(h: u16)
    ensures half_to_f32_bits(h) >> 31 == h as u32 >> 15
    ensures (h & 0x7FFF) > 0x7C00 || f32_bits_to_half(half_to_f32_bits(h)) == h
    ensures (h & 0x7FFF) <= 0x7C00 || (half_to_f32_bits(h) & 0x7FC00000) == 0x7FC00000 && (f32_bits_to_half(
        half_to_f32_bits(h),
    ) & 0x7E00) == 0x7E00
{}

// `ov64` equals exact out-of-range checks in unbounded `int` for signed and unsigned 64-bit ops.
lemma ov64_holds(x: u64, y: u64)
    ensures ov64(O_ADDO, false, x, y) == x as int + y as int > u64::MAX as int
    ensures ov64(O_SUBO, false, x, y) == x as int < y as int
    ensures ov64(O_MULO, false, x, y) == x as int * y as int > u64::MAX as int
    ensures ov64(O_ADDO, true, x, y) == ((x as i64) as int + (y as i64) as int < i64::MIN as int || (x as i64) as int + (y as i64) as int > i64::MAX as int)
    ensures ov64(O_SUBO, true, x, y) == ((x as i64) as int - (y as i64) as int < i64::MIN as int || (x as i64) as int - (y as i64) as int > i64::MAX as int)
    ensures ov64(O_MULO, true, x, y) == ((x as i64) as int * (y as i64) as int < i64::MIN as int || (x as i64) as int * (y as i64) as int > i64::MAX as int)
{}

// `overflows` on unsigned `O_ADDO`, `O_SUBO`, `O_MULO` at each integer width against exact `int`.
lemma overflows_u_8(x: u64, y: u64)
    requires x <= 0xFF && y <= 0xFF
    ensures overflows(O_ADDO, T_I8, 8, false, x, y) == x as int + y as int > 0xFF
    ensures overflows(O_SUBO, T_I8, 8, false, x, y) == x < y
    ensures overflows(O_MULO, T_I8, 8, false, x, y) == x as int * y as int > 0xFF
{}

lemma overflows_u_16(x: u64, y: u64)
    requires x <= 0xFFFF && y <= 0xFFFF
    ensures overflows(O_ADDO, T_I16, 8, false, x, y) == x as int + y as int > 0xFFFF
    ensures overflows(O_SUBO, T_I16, 8, false, x, y) == x < y
    ensures overflows(O_MULO, T_I16, 8, false, x, y) == x as int * y as int > 0xFFFF
{}

lemma overflows_u_32(x: u64, y: u64)
    requires x <= 0xFFFFFFFF && y <= 0xFFFFFFFF
    ensures overflows(O_ADDO, T_I32, 8, false, x, y) == x as int + y as int > 0xFFFFFFFF
    ensures overflows(O_SUBO, T_I32, 8, false, x, y) == x < y
    ensures overflows(O_MULO, T_I32, 8, false, x, y) == x as int * y as int > 0xFFFFFFFF
{}

lemma overflows_u_64(x: u64, y: u64)
    ensures overflows(O_ADDO, T_I64, 8, false, x, y) == x as int + y as int > u64::MAX as int
    ensures overflows(O_SUBO, T_I64, 8, false, x, y) == x < y
    ensures overflows(O_MULO, T_I64, 8, false, x, y) == x as int * y as int > u64::MAX as int
{
    ov64_holds(x, y);
}

// `sign_extend(r, bits) != r` iff `r` lies outside the signed `bits`-bit range.
lemma sign_extend_range(r: i64, bits: u32, lo: i64, hi: i64)
    requires bits == 8 && lo == -128 && hi == 127 || bits == 16 && lo == -32768 && hi == 32767 || bits == 32 && lo == -2147483648 && hi == 2147483647
    ensures r != sign_extend(r as u64, bits) == (r < lo || r > hi)
{
    if bits == 8 {} else if bits == 16 {} else {}
}

// Signed `i64` arithmetic on 32-bit values never wraps.
lemma i64_arith_exact(a: i64, c: i64)
    requires a >= -2147483648 && a <= 2147483647 && c >= -2147483648 && c <= 2147483647
    ensures a.wrapping_add(c) as int == a as int + c as int
    ensures a.wrapping_sub(c) as int == a as int - c as int
    ensures a.wrapping_mul(c) as int == a as int * c as int
{}

// `overflows` on signed `O_ADDO`, `O_SUBO`, `O_MULO` at each integer width against exact `int`.
lemma overflows_s_8(x: u64, y: u64)
    requires x <= 0xFF && y <= 0xFF
    ensures overflows(O_ADDO, T_I8, 8, true, x, y) == (sign_extend(x, 8) as int + sign_extend(y, 8) as int < -128 || sign_extend(
        x,
        8,
    ) as int + sign_extend(y, 8) as int > 127)
    ensures overflows(O_SUBO, T_I8, 8, true, x, y) == (sign_extend(x, 8) as int - sign_extend(y, 8) as int < -128 || sign_extend(
        x,
        8,
    ) as int - sign_extend(y, 8) as int > 127)
    ensures overflows(O_MULO, T_I8, 8, true, x, y) == (sign_extend(x, 8) as int * sign_extend(y, 8) as int < -128 || sign_extend(
        x,
        8,
    ) as int * sign_extend(y, 8) as int > 127)
{
    let a = sign_extend(x, 8);
    let c = sign_extend(y, 8);
    i64_arith_exact(a, c);
    sign_extend_range(a.wrapping_add(c), 8, -128, 127);
    sign_extend_range(a.wrapping_sub(c), 8, -128, 127);
    sign_extend_range(a.wrapping_mul(c), 8, -128, 127);
}

lemma overflows_s_16(x: u64, y: u64)
    requires x <= 0xFFFF && y <= 0xFFFF
    ensures overflows(O_ADDO, T_I16, 8, true, x, y) == (sign_extend(x, 16) as int + sign_extend(y, 16) as int < -32768 || sign_extend(
        x,
        16,
    ) as int + sign_extend(y, 16) as int > 32767)
    ensures overflows(O_SUBO, T_I16, 8, true, x, y) == (sign_extend(x, 16) as int - sign_extend(y, 16) as int < -32768 || sign_extend(
        x,
        16,
    ) as int - sign_extend(y, 16) as int > 32767)
    ensures overflows(O_MULO, T_I16, 8, true, x, y) == (sign_extend(x, 16) as int * sign_extend(y, 16) as int < -32768 || sign_extend(
        x,
        16,
    ) as int * sign_extend(y, 16) as int > 32767)
{
    let a = sign_extend(x, 16);
    let c = sign_extend(y, 16);
    i64_arith_exact(a, c);
    sign_extend_range(a.wrapping_add(c), 16, -32768, 32767);
    sign_extend_range(a.wrapping_sub(c), 16, -32768, 32767);
    sign_extend_range(a.wrapping_mul(c), 16, -32768, 32767);
}

lemma overflows_s_32(x: u64, y: u64)
    requires x <= 0xFFFFFFFF && y <= 0xFFFFFFFF
    ensures overflows(O_ADDO, T_I32, 8, true, x, y) == (sign_extend(x, 32) as int + sign_extend(y, 32) as int < -2147483648 || sign_extend(
        x,
        32,
    ) as int + sign_extend(y, 32) as int > 2147483647)
    ensures overflows(O_SUBO, T_I32, 8, true, x, y) == (sign_extend(x, 32) as int - sign_extend(y, 32) as int < -2147483648 || sign_extend(
        x,
        32,
    ) as int - sign_extend(y, 32) as int > 2147483647)
    ensures overflows(O_MULO, T_I32, 8, true, x, y) == (sign_extend(x, 32) as int * sign_extend(y, 32) as int < -2147483648 || sign_extend(
        x,
        32,
    ) as int * sign_extend(y, 32) as int > 2147483647)
{
    let a = sign_extend(x, 32);
    let c = sign_extend(y, 32);
    i64_arith_exact(a, c);
    sign_extend_range(a.wrapping_add(c), 32, -2147483648, 2147483647);
    sign_extend_range(a.wrapping_sub(c), 32, -2147483648, 2147483647);
    sign_extend_range(a.wrapping_mul(c), 32, -2147483648, 2147483647);
}

lemma overflows_s_64(x: u64, y: u64)
    ensures overflows(O_ADDO, T_I64, 8, true, x, y) == ((x as i64) as int + (y as i64) as int < i64::MIN as int || (x as i64) as int + (y as i64) as int > i64::MAX as int)
    ensures overflows(O_SUBO, T_I64, 8, true, x, y) == ((x as i64) as int - (y as i64) as int < i64::MIN as int || (x as i64) as int - (y as i64) as int > i64::MAX as int)
    ensures overflows(O_MULO, T_I64, 8, true, x, y) == ((x as i64) as int * (y as i64) as int < i64::MIN as int || (x as i64) as int * (y as i64) as int > i64::MAX as int)
{
    ov64_holds(x, y);
}

// `mul_high` unsigned equals floor((x * y) / 2^bits) for 8, 16, 32 and 64 bits.
lemma mul_high_u_8(x: u64, y: u64)
    requires x <= 0xFF && y <= 0xFF
    ensures mul_high(false, x, y, 8) as int == x as int * y as int / 256
{}

lemma mul_high_u_16(x: u64, y: u64)
    requires x <= 0xFFFF && y <= 0xFFFF
    ensures mul_high(false, x, y, 16) as int == x as int * y as int / 65536
{}

lemma mul_high_u_32(x: u64, y: u64)
    requires x <= 0xFFFFFFFF && y <= 0xFFFFFFFF
    ensures mul_high(false, x, y, 32) as int == x as int * y as int / 4294967296
{}

lemma mul_high_u_64(x: u64, y: u64)
    ensures mul_high(false, x, y, 64) as int == x as int * y as int / 18446744073709551616
{
    mul64_holds(x, y);
    mul64_value(x, y);
}

// `fcmp` IEEE-754 laws: NaN ordering, negation duality, and symmetry.
lemma fcmp_laws(x: f64, y: f64)
    ensures !(x != x || y != y) || !fcmp(C_OEQ, x, y) && !fcmp(C_ONE, x, y) && !fcmp(C_OLT, x, y) && !fcmp(C_OLE, x, y) && !fcmp(
        C_OGT,
        x,
        y,
    ) && !fcmp(C_OGE, x, y) && fcmp(C_UNO, x, y) && fcmp(C_UEQ, x, y) && fcmp(C_UNE, x, y)
    ensures fcmp(C_OEQ, x, y) == !fcmp(C_UNE, x, y)
    ensures fcmp(C_ONE, x, y) == !fcmp(C_UEQ, x, y)
    ensures fcmp(C_OEQ, x, y) == fcmp(C_OEQ, y, x) && fcmp(C_ONE, x, y) == fcmp(C_ONE, y, x)
    ensures fcmp(C_OLT, x, y) == fcmp(C_OGT, y, x) && fcmp(C_OLE, x, y) == fcmp(C_OGE, y, x)
    ensures !fcmp(C_OLT, x, x) && !fcmp(C_OGT, x, x) && !fcmp(C_ONE, x, x) && fcmp(C_UEQ, x, x)
    ensures fcmp(C_OLT, -x, -y) == fcmp(C_OGT, x, y) && fcmp(C_OLE, -x, -y) == fcmp(C_OGE, x, y)
    ensures fcmp(C_OEQ, -x, -y) == fcmp(C_OEQ, x, y) && fcmp(C_UNE, -x, -y) == fcmp(C_UNE, x, y)
{}

spec fn fold_trap(op: u8, ty: u8, x: u64, y: u64) u8 {
    let mut r: u64 = 0;
    return int_fold(op, ty, 8, x, y, &mut r);
}

spec fn fold_val(op: u8, ty: u8, x: u64, y: u64) u64 {
    let mut r: u64 = 0;
    let _ = int_fold(op, ty, 8, x, y, &mut r);
    return r;
}

// `int_fold` trap conditions and division-remainder identity.
lemma int_fold_laws(ty: u8, x: u64, y: u64)
    requires ty >= T_I8 && ty <= T_I64
    requires x == trunc_bits(x, type_bits(ty, 8)) && y == trunc_bits(y, type_bits(ty, 8))
    ensures fold_trap(O_UDIV, ty, x, 0) == FOLD_DIV_ZERO && fold_trap(O_SDIV, ty, x, 0) == FOLD_DIV_ZERO
    ensures fold_trap(O_UREM, ty, x, 0) == FOLD_DIV_ZERO && fold_trap(O_SREM, ty, x, 0) == FOLD_DIV_ZERO
    ensures y < type_bits(ty, 8) as u64 || fold_trap(O_SHL, ty, x, y) == FOLD_SHIFT && fold_trap(O_LSHR, ty, x, y) == FOLD_SHIFT && fold_trap(
        O_ASHR,
        ty,
        x,
        y,
    ) == FOLD_SHIFT
    ensures y == 0 || fold_trap(O_UDIV, ty, x, y) == FOLD_OK && fold_trap(O_UREM, ty, x, y) == FOLD_OK && fold_val(
        O_UDIV,
        ty,
        x,
        y,
    ) as int * y as int + fold_val(O_UREM, ty, x, y) as int == x as int && fold_val(O_UREM, ty, x, y) < y
{}
