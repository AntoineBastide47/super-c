// LIR for tools: the machine-level IR every native backend starts from, as a program a tool reads, builds,
// checks, evaluates, compiles to an object and loads. The text form (`text`, `parse`) is the exchange form
// and the simplest way to build code: a tool writes functions as text, parses them, verifies them, and runs
// them. The schema follows the compiler version: a program's text from one version may not parse in another.
import api::errors as *;
import lir::ir as lir;
import lir::axioms as laxioms;
import lir::config as lcfg;
import lir::parse as lparse;
import lir::print as lprint;
import lir::verify as lverify;
import lir::eval as leval;
import ast::ast as ast;
import target::native as native;
import target::table as tgt;
import module::loader as loader;
import driver::script as script;
import driver::test as dtest;
import ir::cpu_features as cf;
import std::platform::fs;
import std::platform::dylib;
import std::platform::process;
import atomic;
import link::link as lk;
import build_system::manifest as bman;

/// Current LIR text schema version (`lir v1 ptr ...`).
pub const SCHEMA_VERSION: u32 = lir::TEXT_VERSION;

/// Machine scalar types for the programmatic LIR builder.
pub const T_NONE: u8 = lir::T_NONE;
pub const T_I8: u8 = lir::T_I8;
pub const T_I16: u8 = lir::T_I16;
pub const T_I32: u8 = lir::T_I32;
pub const T_I64: u8 = lir::T_I64;
pub const T_I128: u8 = lir::T_I128;
pub const T_F32: u8 = lir::T_F32;
pub const T_F64: u8 = lir::T_F64;
pub const T_PTR: u8 = lir::T_PTR;

/// Integer and float comparison codes for `icmp` / `fcmp` and `ret_rel`.
pub const C_EQ: u16 = lir::C_EQ;
pub const C_NE: u16 = lir::C_NE;
pub const C_SLT: u16 = lir::C_SLT;
pub const C_SLE: u16 = lir::C_SLE;
pub const C_SGT: u16 = lir::C_SGT;
pub const C_SGE: u16 = lir::C_SGE;
pub const C_ULT: u16 = lir::C_ULT;
pub const C_ULE: u16 = lir::C_ULE;
pub const C_UGT: u16 = lir::C_UGT;
pub const C_UGE: u16 = lir::C_UGE;
pub const C_OEQ: u16 = lir::C_OEQ;
pub const C_ONE: u16 = lir::C_ONE;
pub const C_OLT: u16 = lir::C_OLT;
pub const C_OLE: u16 = lir::C_OLE;
pub const C_OGT: u16 = lir::C_OGT;
pub const C_OGE: u16 = lir::C_OGE;

/// Effect flags (`ExtSummary.fx`).
pub const FX_READ: u8 = lir::FX_READ;
pub const FX_WRITE: u8 = lir::FX_WRITE;
pub const FX_ARG: u8 = lir::FX_ARG;
pub const FX_STALL: u8 = lir::FX_STALL;
pub const FX_PREEMPT: u8 = lir::FX_PREEMPT;

/// Return-summary axiom flags (`ExtSummary.ret_flags` / `FnBuilder::set_ret_seed`).
pub const RET_NONNULL: u16 = lir::RET_NONNULL;
pub const RET_BOOL: u16 = lir::RET_BOOL;
pub const RET_RANGE: u16 = lir::RET_RANGE;
pub const RET_REL: u16 = lir::RET_REL;
pub const RET_REL2: u16 = lir::RET_REL2;
pub const RET_FLOAT_NONNAN: u16 = lir::RET_FLOAT_NONNAN;
pub const RET_FLOAT_FINITE: u16 = lir::RET_FLOAT_FINITE;
pub const RET_FLOAT_NONNEG: u16 = lir::RET_FLOAT_NONNEG;
pub const RET_FLOAT_NONEG0: u16 = lir::RET_FLOAT_NONEG0;

/// Relational operator codes for `add_rel` / `add_field_rel`.
pub const REL_EQ: u8 = lir::REL_EQ as u8;
pub const REL_NE: u8 = lir::REL_NE as u8;
pub const REL_LT: u8 = lir::REL_LT as u8;
pub const REL_LE: u8 = lir::REL_LE as u8;

/// Float class flags for `FnBuilder::assume_float`.
pub const AF_NONNAN: u16 = lir::AF_NONNAN;
pub const AF_FINITE: u16 = lir::AF_FINITE;
pub const AF_NONNEG: u16 = lir::AF_NONNEG;
pub const AF_NO_NEG0: u16 = lir::AF_NO_NEG0;

/// Proved instruction flags (`ARITH_*`, `DIV_EXACT`, `SH_EXACT`, `CNT_NONZERO`).
pub const ARITH_NUW: u16 = lir::ARITH_NUW;
pub const ARITH_NSW: u16 = lir::ARITH_NSW;
pub const DIV_EXACT: u16 = lir::DIV_EXACT;
pub const SH_EXACT: u16 = lir::SH_EXACT;
pub const CNT_NONZERO: u16 = lir::CNT_NONZERO;

/// Binary arithmetic/bitwise opcodes for `FnBuilder::binop`.
pub const OP_ADD: u8 = lir::O_ADD;
pub const OP_SUB: u8 = lir::O_SUB;
pub const OP_MUL: u8 = lir::O_MUL;
pub const OP_SDIV: u8 = lir::O_SDIV;
pub const OP_UDIV: u8 = lir::O_UDIV;
pub const OP_SREM: u8 = lir::O_SREM;
pub const OP_UREM: u8 = lir::O_UREM;
pub const OP_AND: u8 = lir::O_AND;
pub const OP_OR: u8 = lir::O_OR;
pub const OP_XOR: u8 = lir::O_XOR;
pub const OP_SHL: u8 = lir::O_SHL;
pub const OP_LSHR: u8 = lir::O_LSHR;
pub const OP_ASHR: u8 = lir::O_ASHR;

/// Options controlling `Program::optimize`.
pub struct OptOptions {
    /// Target OS (`macos`, `linux`, `windows`, `wasm`); empty uses the host OS.
    pub os: String,
    /// Target ISA (`aarch64`, `x86_64`, `wasm32`); empty uses the host ISA.
    pub isa: String,
    /// Optimization level: `0`..`3`, `4` (`-Os`), `5` (`-Oz`).
    pub opt_level: i32,
    /// Optional x86-64 level (`x86-64`, `x86-64-v2`, `x86-64-v3`, `x86-64-v4`, `+` variants).
    pub cpu: String,
    /// Comma-separated CPU feature overrides (`+feat,-feat`).
    pub features: String,
    /// Position-independent code.
    pub pic: bool,
    /// Whole-program mode: internalize non-exported definitions, prune dead functions, and merge identical bodies.
    pub whole_program: bool,
    /// Enable fast-math float rewrites package-wide.
    pub fast_math: bool,
    /// Worker threads (`0` or `1`: single-threaded).
    pub jobs: u32,
    /// Raw `CG_*` flags forced on/off beyond `opt_level` defaults.
    pub cg_on: u64,
    pub cg_off: u64,
}

extend OptOptions {
    /// Default options for the host target at optimization level `opt_level`.
    pub fn for_host(opt_level: i32) OptOptions {
        return OptOptions {
            os: String::new(),
            isa: String::new(),
            opt_level: opt_level,
            cpu: String::new(),
            features: String::new(),
            pic: false,
            whole_program: false,
            fast_math: false,
            jobs: 1,
            cg_on: 0,
            cg_off: 0,
        };
    }

    /// Default options for explicit target `(os, isa)` at optimization level `opt_level`.
    pub fn for_target(os: str, isa: str, opt_level: i32) OptOptions {
        return OptOptions {
            os: String::from_str(os),
            isa: String::from_str(isa),
            opt_level: opt_level,
            cpu: String::new(),
            features: String::new(),
            pic: false,
            whole_program: false,
            fast_math: false,
            jobs: 1,
            cg_on: 0,
            cg_off: 0,
        };
    }
}

/// Proved effect and return-value summary for a declared-only (`ext`) function.
@derive(Copy)
pub struct ExtSummary {
    pub fx: u8,
    pub ret_flags: u16,
    pub ret_rel: u32,
    pub wargs: u64,
    pub esc: u64,
    pub ret_lo: i64,
    pub ret_hi: i64,
    pub rel0: u64,
    pub rel1: u64,
}

/// Encode a `ret_rel` word (`(cond + 1) << 16 | param_idx`) for `ExtSummary::ret_rel` or `FnBuilder::set_ret_seed`.
pub const fn encode_ret_rel(cond: u16, param_idx: u16) u32 {
    return cond as u32 + 1 << 16 | param_idx as u32;
}

/// A LIR program: its symbols, data and function bodies.
pub struct Program {
    p: lir::Package,
}

/// How an evaluation ended: normally with the function's result word, or with a trap (a panic, an
/// out-of-bounds or freed access, a budget) and its message.
pub struct Evaluation {
    pub value: u64,
    pub trapped: bool,
    pub message: String,
}

extend Program {
    /// An empty program for a data model with `ptr_bytes`-byte pointers (8 on 64-bit targets).
    pub fn new(ptr_bytes: u32) Program {
        return Program { p: lir::Package::new(ptr_bytes) };
    }

    /// The program the LIR text form `text` spells; `ParseFailed` with the parser's message when it spells
    /// none.
    pub fn parse(text: str) Result<Program, ApiError> {
        let mut err = String::new();
        return switch lparse::parse(text, &mut err) {
            Some(p) => Ok(Program { p: p }),
            None => Err(ApiError::new(Code::ParseFailed, &err)),
        };
    }

    /// The program in the LIR text form.
    pub fn text(self: &Self) String {
        let mut out = String::new();
        lprint::print_package(&self.p, &mut out);
        return out;
    }

    /// The names of the functions the program defines, in symbol order.
    pub fn functions(self: &Self) Vector<String> {
        let mut out = Vector::<String>::new();
        for i in 0..self.p.syms.len() {
            let y = self.p.syms[i];
            if y.kind == lir::SK_FUNC && y.def != lir::NONE {
                out.push(String::from_str(self.p.spell(y.name)));
            }
        }
        return out;
    }

    /// The text form of function `name`, or None when the program defines no such function.
    pub fn function_text(self: &Self, name: str) Option<String> {
        let s = self.p.find_symbol(name);
        if s == lir::NONE || self.p.syms[s as usize].kind != lir::SK_FUNC || self.p.syms[s as usize].def == lir::NONE {
            return None;
        }
        let mut out = String::new();
        lprint::print_body(&self.p, name, &self.p.bodies[self.p.syms[s as usize].def as usize], &mut out);
        return Some(out);
    }

    /// Check every function body and declared-only function summary: SSA form, types, block parameters,
    /// axioms, and every call against its callee's signature. `VerificationFailed` with the verifier's
    /// message for the first rule violation.
    pub fn verify(self: &Self) Result<Unit, ApiError> {
        let mut v = lverify::Verifier::new();
        if !v.check_ext_summaries(&self.p) {
            return Err(ApiError::new(Code::VerificationFailed, &v.err));
        }
        for i in 0..self.p.syms.len() {
            let y = self.p.syms[i];
            if y.kind != lir::SK_FUNC || y.def == lir::NONE {
                continue;
            }
            let name = self.p.spell(y.name);
            let b = &self.p.bodies[y.def as usize];
            if !v.check(&self.p, name, b) || !v.check_calls(&self.p, name, b) {
                return Err(ApiError::new(Code::VerificationFailed, &v.err));
            }
        }
        return Ok(Unit {});
    }

    /// Run the full LIR optimizer (`lir::run`, internalization/pruning when `opts.whole_program`, cold
    /// outlining, and function merging) in place using `opts`. Verifies the program before optimizing.
    pub fn optimize(self: &mut Self, opts: &OptOptions) Result<Unit, ApiError> {
        let o = if opts.os.len() == 0 {
            tgt::host_os()
        } else {
            tgt::axis_index(&opts.os, false)
        };
        let i = if opts.isa.len() == 0 {
            tgt::host_isa()
        } else {
            tgt::axis_index(&opts.isa, true)
        };
        if o < 0 || i < 0 || !native::supported(o, i) {
            return Err(ApiError::new(Code::UnsupportedCapability, "no native backend compiles for this target"));
        }
        if self.p.ptr_bytes != tgt::isa(i).ptr_bytes as u32 {
            return Err(ApiError::new(Code::InvalidArgument, "the program's pointer size is not the target's"));
        }
        if opts.opt_level < 0 || opts.opt_level > bman::OPT_Z {
            return Err(ApiError::new(Code::InvalidArgument, "opt_level must be 0..=3, 4 (-Os), or 5 (-Oz)"));
        }
        let mut fs = tgt::baseline(o, i);
        let mut cerr = String::new();
        if opts.cpu.len() != 0 && !cf::level(&opts.cpu, i, true, &mut fs, &mut cerr) {
            return Err(ApiError::new(Code::InvalidArgument, &cerr));
        }
        if opts.features.len() != 0 && !cf::apply(&opts.features, o, i, true, &mut fs, &mut cerr) {
            return Err(ApiError::new(Code::InvalidArgument, &cerr));
        }
        let closed = cf::close(fs);
        self.verify()?;
        let on = opts.cg_on | ast::pick(opts.fast_math, bman::CG_FAST_MATH, 0u64);
        let cg = bman::cg_effective(opts.opt_level, on, opts.cg_off);
        lcfg::optimize_package(&mut self.p, o, i, closed, opts.opt_level, cg, opts.pic, opts.whole_program, opts.jobs);
        return Ok(Unit {});
    }

    /// Lower every supplied axiom (`O_ASSUME`, entry `range`/`rel`/`frange`/`frel`/`bool`/`ref nonnull`,
    /// return `retseed`, and extern summary postconditions) into runtime `O_PANIC` trap checks and clear
    /// the corresponding axiom metadata so a subsequent optimizer pass cannot fold the traps away.
    pub fn check_axioms(self: &mut Self) Result<Unit, ApiError> {
        self.verify()?;
        laxioms::check_package(&mut self.p);
        return Ok(Unit {});
    }

    /// Attach a proved effect and return-value summary to declared-only function symbol `name`.
    pub fn set_ext_summary(self: &mut Self, name: str, sum: ExtSummary) Result<Unit, ApiError> {
        let s = self.p.find_symbol(name);
        if s == lir::NONE || self.p.syms[s as usize].kind != lir::SK_FUNC || self.p.syms[s as usize].def != lir::NONE {
            return Err(ApiError::new(Code::InvalidArgument, "no undefined function symbol of this name exists"));
        }
        let _ = self.p.set_ext_summary(
            s,
            lir::BodySum {
                fx: sum.fx,
                ret_flags: sum.ret_flags,
                ret_rel: sum.ret_rel,
                wargs: sum.wargs,
                esc: sum.esc,
                ret_lo: sum.ret_lo,
                ret_hi: sum.ret_hi,
                rel0: sum.rel0,
                rel1: sum.rel1,
            },
        );
        return Ok(Unit {});
    }

    /// Declare a function symbol `name` without defining its body.
    pub fn declare_fn(self: &mut Self, name: str, local: bool, ext: bool) Result<u32, ApiError> {
        let s = self.p.add_symbol(name, lir::SK_FUNC, ast::pick(local, lir::SL_LOCAL, lir::SL_GLOBAL));
        if s == lir::NONE {
            return Err(ApiError::new(Code::InvalidArgument, "a symbol of this name is already declared"));
        }
        self.p.syms.index_mut(s as usize).ext = ext;
        return Ok(s);
    }

    /// Declare and define a static data symbol `name`.
    pub fn declare_data(self: &mut Self, name: str, local: bool, readonly: bool, bytes: Slice<u8>, align_log2: u8) Result<
        u32,
        ApiError
    > {
        let s = self.p.add_symbol(name, lir::SK_DATA, ast::pick(local, lir::SL_LOCAL, lir::SL_GLOBAL));
        if s == lir::NONE {
            return Err(ApiError::new(Code::InvalidArgument, "a symbol of this name is already declared"));
        }
        let empty = Vector::<lir::Reloc>::new();
        let _ = self.p.add_data(s, bytes.len() as u32, align_log2, readonly, bytes, &empty);
        return Ok(s);
    }

    /// Start building the body of declared-or-new function `name` with scalar signature `params -> ret`.
    /// Creates entry block `0` with one block parameter per signature parameter and selects it.
    pub fn begin_fn(self: &mut Self, name: str, params: Slice<u8>, ret: u8) Result<FnBuilder, ApiError> {
        let mut s = self.p.find_symbol(name);
        if s == lir::NONE {
            s = self.p.add_symbol(name, lir::SK_FUNC, lir::SL_GLOBAL);
        }
        if self.p.syms[s as usize].kind != lir::SK_FUNC || self.p.syms[s as usize].def != lir::NONE {
            return Err(ApiError::new(Code::InvalidArgument, "symbol is not an undefined function"));
        }
        let mut b = lir::Body::new();
        let mut ps = Vector::<u32>::with_capacity(params.len());
        for k in 0..params.len() {
            ps.push(params[k]);
        }
        b.sig = b.signature(&ps, params.len() as u32, false, ret);
        let b0 = b.add_block(params);
        b.begin(b0);
        return Ok(FnBuilder { sym: s, ptr_bytes: self.p.ptr_bytes, body: b });
    }

    /// Verify and install a finished `FnBuilder` into the program.
    pub fn finish_fn(self: &mut Self, fb: FnBuilder) Result<Unit, ApiError> {
        let nm = String::from_str(self.p.spell(self.p.syms[fb.sym as usize].name));
        let mut v = lverify::Verifier::new();
        if !v.check(&self.p, &nm, &fb.body) {
            return Err(ApiError::new(Code::VerificationFailed, &v.err));
        }
        if !self.p.define(fb.sym, &fb.body) {
            return Err(ApiError::new(Code::InvalidArgument, "function symbol could not be defined"));
        }
        return Ok(Unit {});
    }

    /// Move every symbol, data definition and body of `other` into this program; a name both define keeps
    /// this program's definition. `InvalidArgument` when the data models differ.
    pub fn absorb(self: &mut Self, other: &Program) Result<Unit, ApiError> {
        if !self.p.absorb(&other.p) {
            return Err(ApiError::new(Code::InvalidArgument, "the programs have different pointer sizes"));
        }
        return Ok(Unit {});
    }

    // The program of package `p`, which it takes; `take_package` gives it back and leaves the program empty.
    pub(package) const fn of_package(p: lir::Package) Program {
        return Program { p: p };
    }

    pub(package) fn take_package(self: &mut Self) lir::Package {
        let pb = self.p.ptr_bytes;
        return replace(&mut self.p, lir::Package::new(pb));
    }

    // The package itself, to read.
    pub(package) const fn raw(self: &Self) &lir::Package {
        return &self.p;
    }

    // The package itself, to build in with the calls the lowering makes (`lir::ir::Package::add_symbol`,
    // `Body::new`, `define`); `verify` afterwards.
    pub(package) const fn raw_mut(self: &mut Self) &mut lir::Package {
        return &mut self.p;
    }

    /// Run function `name` from the program's initial memory with one word per argument, under the
    /// evaluator's budgets (steps, memory, call depth). A call of an extern function the evaluator does not
    /// model traps. `InvalidArgument` when the program defines no function `name`.
    pub fn evaluate(self: &Self, name: str, args: Slice<u64>) Result<Evaluation, ApiError> {
        let s = self.p.find_symbol(name);
        if s == lir::NONE || self.p.syms[s as usize].def == lir::NONE {
            return Err(ApiError::new(Code::InvalidArgument, "the program defines no such function"));
        }
        let mut e = leval::Eval::new(&self.p);
        let o = e.run(s, args);
        let mut msg = String::new();
        if o.kind != leval::EV_OK {
            leval::outcome_text(&self.p, &o, &mut msg);
        }
        return Ok(Evaluation { value: o.value, trapped: o.kind != leval::EV_OK, message: msg });
    }

    /// The object file of every function and data definition for operating system `os` (`macos`, `linux`,
    /// `windows`, `wasm`) and instruction set `isa` (`aarch64`, `x86_64`, `wasm32`): Mach-O, ELF, COFF or a
    /// relocatable wasm module. `UnsupportedCapability` for a target without a native backend;
    /// `InvalidArgument` when the program's pointer size is not the target's; `VerificationFailed` with the
    /// backend's reason for a body it does not compile.
    pub fn object(self: &Self, os: str, isa: str) Result<Vector<u8>, ApiError> {
        let o = tgt::axis_index(os, false);
        let i = tgt::axis_index(isa, true);
        if o < 0 || i < 0 || !native::supported(o, i) {
            return Err(ApiError::new(Code::UnsupportedCapability, "no native backend compiles for this target"));
        }
        if self.p.ptr_bytes != tgt::isa(i).ptr_bytes as u32 {
            return Err(ApiError::new(Code::InvalidArgument, "the program's pointer size is not the target's"));
        }
        return self.object_for(o, i);
    }

    fn object_for(self: &Self, os: i32, isa: i32) Result<Vector<u8>, ApiError> {
        let mut funcs = Vector::<u32>::new();
        let mut datas = Vector::<u32>::new();
        for k in 0..self.p.syms.len() {
            let y = self.p.syms[k];
            if y.def == lir::NONE {
                continue;
            }
            if y.kind == lir::SK_FUNC {
                funcs.push(k as u32);
            } else {
                datas.push(k as u32);
            }
        }
        let mut out = Vector::<u8>::new();
        let mut err = String::new();
        if native::needs_prepare(&self.p, os, isa) {
            let mut tmp = lir::Package::new(self.p.ptr_bytes);
            let _ = tmp.absorb(&self.p);
            tmp.cpu = self.p.cpu;
            tmp.debug = self.p.debug;
            if !native::prepare(&mut tmp, os, isa, &mut err) {
                return Err(ApiError::new(Code::VerificationFailed, &err));
            }
            let mut fs2 = Vector::<u32>::new();
            let mut ds2 = Vector::<u32>::new();
            for k in 0..tmp.syms.len() {
                let y = tmp.syms[k];
                if y.def == lir::NONE {
                    continue;
                }
                if y.kind == lir::SK_FUNC {
                    fs2.push(k as u32);
                } else {
                    ds2.push(k as u32);
                }
            }
            if !native::object(&tmp, os, isa, &fs2, &ds2, "", &mut out, &mut err) {
                return Err(ApiError::new(Code::VerificationFailed, &err));
            }
            return Ok(out);
        }
        if !native::object(&self.p, os, isa, &funcs, &datas, "", &mut out, &mut err) {
            return Err(ApiError::new(Code::VerificationFailed, &err));
        }
        return Ok(out);
    }

    /// Compile the program for the host, link it into a shared library with the compiler's own linker and load
    /// it into this process; its global functions are then callable through `Library::symbol`. An extern
    /// function the program calls resolves against the system's C library.
    pub fn load(self: &Self) Result<Library, ApiError> {
        let obj = self.object_for(tgt::host_os(), tgt::host_isa())?;
        let base = switch fs::temp_dir() {
            Ok(t) => t,
            Err(e) => {
                return Err(ApiError::io(e, ""));
            },
        };
        // One directory per load: the process id and a counter name it.
        let dir = format("{}/superc_lir_{}_{}", base.as_str(), process::pid().unwrap_or(0), next_load());
        let _ = fs::remove_all(&dir);
        if let Err(e) = fs::mkdir_all(&dir) {
            return Err(ApiError::io(e, &dir));
        }
        let op = format("{}/program.o", dir.as_str());
        let lib = format("{}/{}", dir.as_str(), shared_name());
        if let Err(e) = write_bytes(&op, &obj) {
            let _ = fs::remove_all(&dir);
            return Err(ApiError::io(e, &op));
        }
        let mut args = Vector::<String>::new();
        args.push(String::from_str("-shared"));
        args.push(String::from_str("-o"));
        args.push(lib.clone());
        args.push(op);
        let mut why = String::new();
        if lk::link_args(tgt::host_os(), tgt::host_isa(), &args, false, 1, null, &mut why) != lk::LINKED {
            let _ = fs::remove_all(&dir);
            return Err(
                ApiError::new(Code::VerificationFailed, format("the program does not link: {}", why.as_str()).as_str()),
            );
        }
        return switch unsafe dylib::open(&lib) {
            Ok(l) => Ok(Library { lib: Some(l), dir: dir }),
            Err(e) => {
                let _ = fs::remove_all(&dir);
                Err(ApiError::io(e, &lib))
            },
        };
    }
}

/// The LIR of program `path` (a script: one file and its imports), std read from `std_dir`: the program the
/// compiler builds for the host, every function and data definition the program reaches, lowered and checked
/// as `SC_LIR=1` lowers them. The emitted C goes to a scratch directory the call removes. `SemanticFailed` when
/// the program does not compile.
pub fn of_program(path: str, std_dir: str) Result<Program, ApiError> {
    let base = switch fs::temp_dir() {
        Ok(t) => t,
        Err(e) => {
            return Err(ApiError::io(e, ""));
        },
    };
    let out_dir = format("{}/superc_lirp_{}_{}", base.as_str(), process::pid().unwrap_or(0), next_load());
    let mut text = String::new();
    let topts = dtest::TestOpts {};
    let os = tgt::host_os();
    let isa = tgt::host_isa();
    let so = script::ScriptOpts {
        path: path,
        std_dir: std_dir,
        ce_steps: 0,
        ce_mem: 0,
        topts: &topts,
        out_bin: "",
        target: os,
        arch: isa,
        features: cf::close(tgt::baseline(os, isa)),
        simd_width: 0,
        simd_dispatch: "",
        bootstrap_tags: false,
        lint: false,
        jobs: 1,
        out_dir: out_dir.as_str(),
        sysroot: "",
        profile: "debug",
        opt: bman::OPT_NONE,
        cg_on: 0,
        cg_off: 0,
        lir_out: &mut text,
        opt_report: "",
        layout_report: "",
        emit_dts: "",
        no_trusted_code: null,
        forbid_capabilities: null,
    };
    let rc = script::run_script(&so);
    let _ = fs::remove_all(&out_dir);
    if rc != 0 || text.len() == 0 {
        return Err(ApiError::at(Code::SemanticFailed, "the program does not compile", path, 0, 0));
    }
    return Program::parse(&text);
}

// Write `bytes` to a new file `path`.
fn write_bytes(path: str, bytes: Slice<u8>) Result<Unit, IoError> {
    let mut f = fs::open(path, fs::OpenOptions { write: true, create: true, truncate: true, mode: 0o644 })?;
    f.write_all(bytes)?;
    return f.close();
}

// Loads made by this process, for the directory names: threads of a library user may load at once.
static mut LOADS: u64 = 0;

// The number of a new load, 1 for the first.
fn next_load() u64 {
    return unsafe atomic::add_u64(&mut LOADS, 1, 0) + 1;
}

// The host's file name of a shared library.
fn shared_name() str<'static> {
    return switch PLATFORM {
        Windows => "program.dll",
        MacOS | IOS => "program.dylib",
        _ => "program.so",
    };
}

/// A loaded program. Dropping it unloads it and removes its files: every function pointer taken from it
/// dangles after.
pub struct Library {
    lib: Option<dylib::Library>,
    dir: String,
}

extend Library {
    /// The address of global symbol `name`: a function to cast to its signature's `fn` type, or data.
    pub unsafe fn symbol(self: &Self, name: str) Result<*mut void, ApiError> {
        return switch &self.lib {
            Some(l) => switch l.symbol(name) {
                Ok(a) => Ok(a),
                Err(e) => Err(ApiError::io(e, name)),
            },
            None => Err(ApiError::new(Code::Internal, "the library is not loaded")),
        };
    }
}

extend Library as Free {
    pub fn free(self: &mut Self) {
        if let Some(l) = replace(&mut self.lib, Option::<dylib::Library>::None) {
            let _ = unsafe l.close();
        }
        let _ = fs::remove_all(&self.dir);
        self.dir.free();
    }
}

/// Programmatic builder for one LIR function body and its axioms (`Program::begin_fn` -> `Program::finish_fn`).
pub struct FnBuilder {
    sym: u32,
    ptr_bytes: u32,
    body: lir::Body,
}

extend FnBuilder {
    /// Block `blk`'s parameter `idx` as a value ID.
    pub const fn param(self: &Self, blk: u32, idx: u32) u32 {
        return self.body.param(blk, idx);
    }

    /// Append a new basic block taking block parameters of scalar types `params`; returns its block ID.
    pub fn add_block(self: &mut Self, params: Slice<u8>) u32 {
        return self.body.add_block(params);
    }

    /// Begin emitting instructions into block `blk`.
    pub fn begin_block(self: &mut Self, blk: u32) {
        self.body.begin(blk);
    }

    /// Record a proved integer range axiom `[lo, hi]` on entry parameter `param`.
    pub fn add_range(self: &mut Self, param: u32, signed: bool, lo: i64, hi: i64) {
        self.body.ranges.push(param as u64 << 1 | signed as u64);
        self.body.ranges.push(lo as u64);
        self.body.ranges.push(hi as u64);
    }

    /// Record a proved return-value integer range axiom `[lo, hi]`.
    pub fn add_ret_range(self: &mut Self, signed: bool, lo: i64, hi: i64) {
        self.body.ranges.push(lir::RET_RANGE_PARAM << 1 | signed as u64);
        self.body.ranges.push(lo as u64);
        self.body.ranges.push(hi as u64);
    }

    /// Record a proved pairwise parameter relation `p<k1> <op> p<k2>` (`REL_*`).
    pub fn add_rel(self: &mut Self, k1: u32, k2: u32, signed: bool, op: u8) {
        self.body.rels.push(k1 as u64 << 36 | k2 as u64 << 12 | signed as u64 << 8 | op as u64);
    }

    /// Record a proved return-to-parameter relation (`ret <op> p<k>` when `ret_first`, else `p<k> <op> ret`).
    pub fn add_ret_rel(self: &mut Self, k: u32, ret_first: bool, signed: bool, op: u8) {
        let (a, b) = if ret_first {
            (lir::REL_RET_PARAM, k as u64)
        } else {
            (k as u64, lir::REL_RET_PARAM)
        };
        self.body.rels.push(a << 36 | b << 12 | signed as u64 << 8 | op as u64);
    }

    /// Record a proved integer range (or non-null `T_PTR` with `lo >= 1`) on field `*(p<param> + off)` of type `ty`.
    pub fn add_field_range(self: &mut Self, param: u32, off: u32, ty: u8, signed: bool, lo: i64, hi: i64) {
        self.body.field_ranges.push(param as u64 << 40 | off as u64 << 8 | ty as u64 << 1 | signed as u64);
        self.body.field_ranges.push(lo as u64);
        self.body.field_ranges.push(hi as u64);
    }

    /// Record a proved field relation (`f1`/`f2`: true if endpoint is `p<k> + off`; pass `k = 0x7FFFFF` with `f = false` for `ret`).
    pub fn add_field_rel(
        self: &mut Self,
        f1: bool,
        k1: u32,
        off1: u32,
        f2: bool,
        k2: u32,
        off2: u32,
        ty: u8,
        signed: bool,
        op: u8,
    ) {
        let w0 = ast::pick(f1, lir::FREL_IS_FIELD, 0u64) | k1 as u64 << lir::FREL_K_SHIFT | off1 as u64 << lir::FREL_OFF_SHIFT | ty as u64 << 9 | signed as u64 << 8 | op as u64;
        let w1 = ast::pick(f2, lir::FREL_IS_FIELD, 0u64) | k2 as u64 << lir::FREL_K_SHIFT | off2 as u64 << lir::FREL_OFF_SHIFT;
        self.body.field_rels.push(w0);
        self.body.field_rels.push(w1);
    }

    /// Mark entry parameter `param` (`< 64`, `T_I8`) as holding `0` or `1`.
    pub const fn set_bool_param(self: &mut Self, param: u32) {
        if param < 64 {
            self.body.bools |= 1u64 << param as u64;
        }
    }

    /// Record reference/aliasing facts for entry pointer parameter `param`.
    pub fn set_ref_param(self: &mut Self, param: u32, bytes: u32, noalias: bool, readonly: bool, nonnull: bool) {
        let mut r = bytes & lir::REF_BYTES;
        if noalias {
            r |= lir::REF_NOALIAS;
        }
        if readonly {
            r |= lir::REF_READONLY;
        }
        if nonnull {
            r |= lir::REF_NONNULL;
        }
        if self.body.refs.len() <= param as usize {
            self.body.refs.resize_default(param as usize + 1);
        }
        self.body.refs.set(param as usize, r);
    }

    /// Mark the body as proved total (panic-free and finite-terminating).
    pub const fn set_total(self: &mut Self, total: bool) {
        if total {
            self.body.pflags |= lir::PF_TOTAL;
        } else {
            self.body.pflags &= ~lir::PF_TOTAL;
        }
    }

    /// Seed proved return summary facts (`RET_*`, `encode_ret_rel`, signed `[lo, hi]`).
    pub const fn set_ret_seed(self: &mut Self, flags: u16, rel: u32, lo: i64, hi: i64) {
        self.body.seed_ret_flags = flags;
        self.body.seed_ret_rel = rel;
        self.body.seed_ret_lo = lo;
        self.body.seed_ret_hi = hi;
    }

    /// Emit an integer or pointer constant.
    pub fn iconst(self: &mut Self, ty: u8, val: u64) u32 {
        let m = lir::mask_of(lir::type_bits(ty, self.ptr_bytes));
        let k = val & m;
        return self.body.emit(
            lir::Inst { op: lir::O_ICONST, ty: ty, aux: 0, a: k as u32, b: (k >> 32) as u32, c: lir::VNONE },
            0,
        );
    }

    /// Emit a floating-point constant from raw IEEE-754 bits.
    pub fn fconst(self: &mut Self, ty: u8, bits: u64) u32 {
        return self.body.emit(
            lir::Inst { op: lir::O_FCONST, ty: ty, aux: 0, a: bits as u32, b: (bits >> 32) as u32, c: lir::VNONE },
            0,
        );
    }

    /// Emit a binary arithmetic/bitwise instruction (`OP_*`) with optional proved flags (`ARITH_*`/`DIV_EXACT`/`SH_EXACT`).
    pub fn binop(self: &mut Self, op: u8, ty: u8, flags: u16, a: u32, b: u32) u32 {
        return self.body.emit(lir::Inst { op: op, ty: ty, aux: flags, a: a, b: b, c: lir::VNONE }, 0);
    }

    /// Emit an integer comparison (`C_EQ..C_UGE`) producing `T_I8`.
    pub fn icmp(self: &mut Self, cond: u16, a: u32, b: u32) u32 {
        return self.body.emit(lir::Inst { op: lir::O_ICMP, ty: lir::T_I8, aux: cond, a: a, b: b, c: lir::VNONE }, 0);
    }

    /// Emit a float comparison (`C_OEQ..C_UNO`) producing `T_I8`.
    pub fn fcmp(self: &mut Self, cond: u16, a: u32, b: u32) u32 {
        return self.body.emit(lir::Inst { op: lir::O_FCMP, ty: lir::T_I8, aux: cond, a: a, b: b, c: lir::VNONE }, 0);
    }

    /// Emit a memory load `*(ptr + off)` of type `ty` with alignment `1 << align_log2`.
    pub fn load(self: &mut Self, ty: u8, ptr: u32, off: u32, align_log2: u8) u32 {
        return self.body.emit(
            lir::Inst { op: lir::O_LOAD, ty: ty, aux: align_log2 as u16 & 15, a: ptr, b: lir::VNONE, c: off },
            0,
        );
    }

    /// Emit a memory store `*(ptr + off) = val` with alignment `1 << align_log2`.
    pub fn store(self: &mut Self, val: u32, ptr: u32, off: u32, align_log2: u8) {
        let _ = self.body.emit(
            lir::Inst { op: lir::O_STORE, ty: lir::T_NONE, aux: align_log2 as u16 & 15, a: ptr, b: val, c: off },
            0,
        );
    }

    /// Emit a conditional axiom `assume cond` (`cond: T_I8` proved non-zero).
    pub fn assume_cond(self: &mut Self, cond: u32) {
        let _ = self.body.emit(
            lir::Inst { op: lir::O_ASSUME, ty: lir::T_NONE, aux: lir::AK_COND, a: cond, b: lir::VNONE, c: lir::VNONE },
            0,
        );
    }

    /// Emit a float class axiom `assume.float.<flags> val` (`AF_*`).
    pub fn assume_float(self: &mut Self, val: u32, flags: u16) {
        let _ = self.body.emit(
            lir::Inst {
                op: lir::O_ASSUME,
                ty: lir::T_NONE,
                aux: lir::AK_FLOAT | flags & 0xF,
                a: val,
                b: lir::VNONE,
                c: lir::VNONE,
            },
            0,
        );
    }

    /// Emit a pointer alignment axiom `assume.align.(1<<log2) ptr` (`log2` in `1..=30`).
    pub fn assume_align(self: &mut Self, ptr: u32, log2: u8) {
        let _ = self.body.emit(
            lir::Inst {
                op: lir::O_ASSUME,
                ty: lir::T_NONE,
                aux: lir::AK_ALIGN | log2 as u16 & 0x3F,
                a: ptr,
                b: lir::VNONE,
                c: lir::VNONE,
            },
            0,
        );
    }

    /// Emit a direct call to symbol `callee` declared in `prog`.
    pub fn call(self: &mut Self, prog: &Program, callee: str, params: Slice<u8>, ret: u8, args: Slice<u32>) Result<
        u32,
        ApiError
    > {
        let gs = prog.p.find_symbol(callee);
        if gs == lir::NONE || prog.p.syms[gs as usize].kind != lir::SK_FUNC {
            return Err(ApiError::new(Code::InvalidArgument, "callee function symbol is not declared"));
        }
        let mut ls: u32 = lir::NONE;
        for i in 0..self.body.syms.len() {
            if self.body.syms[i] == gs {
                ls = i as u32;
                break;
            }
        }
        if ls == lir::NONE {
            ls = self.body.syms.len() as u32;
            self.body.syms.push(gs);
        }
        let mut ps = Vector::<u32>::with_capacity(params.len());
        for k in 0..params.len() {
            ps.push(params[k]);
        }
        let sg = self.body.signature(&ps, params.len() as u32, false, ret);
        let al = self.body.pool_list(args);
        return Ok(
            self.body.emit(lir::Inst { op: lir::O_CALL, ty: ret, aux: args.len() as u16, a: ls, b: sg, c: al }, 0),
        );
    }

    /// Emit an unconditional jump `jmp target(args...)`.
    pub fn jmp(self: &mut Self, target: u32, args: Slice<u32>) {
        let e = self.body.edge(target, args);
        let _ = self.body.emit(
            lir::Inst { op: lir::O_JMP, ty: lir::T_NONE, aux: 0, a: e, b: lir::VNONE, c: lir::VNONE },
            0,
        );
    }

    /// Emit a conditional branch `br cond, t_blk(t_args...), f_blk(f_args...)`.
    pub fn br(self: &mut Self, cond: u32, t_blk: u32, t_args: Slice<u32>, f_blk: u32, f_args: Slice<u32>) {
        let et = self.body.edge(t_blk, t_args);
        let ef = self.body.edge(f_blk, f_args);
        let _ = self.body.emit(lir::Inst { op: lir::O_BR, ty: lir::T_NONE, aux: 0, a: cond, b: et, c: ef }, 0);
    }

    /// Emit a value return `ret val`.
    pub fn ret(self: &mut Self, val: u32) {
        let _ = self.body.emit(
            lir::Inst { op: lir::O_RET, ty: lir::T_NONE, aux: 0, a: val, b: lir::VNONE, c: lir::VNONE },
            0,
        );
    }

    /// Emit a void return `ret`.
    pub fn ret_void(self: &mut Self) {
        let _ = self.body.emit(
            lir::Inst { op: lir::O_RET, ty: lir::T_NONE, aux: 0, a: lir::VNONE, b: lir::VNONE, c: lir::VNONE },
            0,
        );
    }

    /// Emit a panic terminator with message `msg`.
    pub fn panic(self: &mut Self, prog: &mut Program, msg: str) {
        let gm = prog.p.add_message(msg);
        let mut lm: u32 = lir::NONE;
        for i in 0..self.body.msgs.len() {
            if self.body.msgs[i] == gm {
                lm = i as u32;
                break;
            }
        }
        if lm == lir::NONE {
            lm = self.body.msgs.len() as u32;
            self.body.msgs.push(gm);
        }
        let _ = self.body.emit(
            lir::Inst { op: lir::O_PANIC, ty: lir::T_NONE, aux: 0, a: lm, b: lir::VNONE, c: lir::VNONE },
            0,
        );
    }

    /// Emit an `unreachable` terminator.
    pub fn unreachable(self: &mut Self) {
        let _ = self.body.emit(
            lir::Inst { op: lir::O_UNREACHABLE, ty: lir::T_NONE, aux: 0, a: lir::VNONE, b: lir::VNONE, c: lir::VNONE },
            0,
        );
    }
}
