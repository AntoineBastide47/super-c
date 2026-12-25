// Public LIR program builder, parser, verifier, optimizer, interpreter, and native JIT/object API.
// Wraps `lir::*` with stable type/opcode/condition/effect constants, `FnBuilder` construction,
// `Program::optimize`/`verify`/`evaluate`/`object`/`load`, and `of_program` source compilation.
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
import driver::script as script;
import driver::test as dtest;
import ir::cpu_features as cf;
import std::platform::fs;
import std::platform::dylib;
import std::platform::process;
import atomic;
import link::link as lk;
import build_system::manifest as bman;

/// Version number of the textual LIR schema (`Program::parse` / `Program::text`).
pub const SCHEMA_VERSION: u32 = lir::TEXT_VERSION;

/// Void/no-value LIR type tag.
pub const T_NONE: u8 = lir::T_NONE;
/// 8-bit integer LIR type tag.
pub const T_I8: u8 = lir::T_I8;
/// 16-bit integer LIR type tag.
pub const T_I16: u8 = lir::T_I16;
/// 32-bit integer LIR type tag.
pub const T_I32: u8 = lir::T_I32;
/// 64-bit integer LIR type tag.
pub const T_I64: u8 = lir::T_I64;
/// 128-bit integer LIR type tag.
pub const T_I128: u8 = lir::T_I128;
/// 32-bit IEEE float LIR type tag.
pub const T_F32: u8 = lir::T_F32;
/// 64-bit IEEE float LIR type tag.
pub const T_F64: u8 = lir::T_F64;
/// Target-width pointer LIR type tag.
pub const T_PTR: u8 = lir::T_PTR;

/// Integer equality comparison condition (`==`).
pub const C_EQ: u16 = lir::C_EQ;
/// Integer inequality comparison condition (`!=`).
pub const C_NE: u16 = lir::C_NE;
/// Signed less-than comparison condition.
pub const C_SLT: u16 = lir::C_SLT;
/// Signed less-than-or-equal comparison condition.
pub const C_SLE: u16 = lir::C_SLE;
/// Signed greater-than comparison condition.
pub const C_SGT: u16 = lir::C_SGT;
/// Signed greater-than-or-equal comparison condition.
pub const C_SGE: u16 = lir::C_SGE;
/// Unsigned less-than comparison condition.
pub const C_ULT: u16 = lir::C_ULT;
/// Unsigned less-than-or-equal comparison condition.
pub const C_ULE: u16 = lir::C_ULE;
/// Unsigned greater-than comparison condition.
pub const C_UGT: u16 = lir::C_UGT;
/// Unsigned greater-than-or-equal comparison condition.
pub const C_UGE: u16 = lir::C_UGE;
/// Ordered floating-point equality comparison condition.
pub const C_OEQ: u16 = lir::C_OEQ;
/// Ordered floating-point inequality comparison condition.
pub const C_ONE: u16 = lir::C_ONE;
/// Ordered floating-point less-than comparison condition.
pub const C_OLT: u16 = lir::C_OLT;
/// Ordered floating-point less-than-or-equal comparison condition.
pub const C_OLE: u16 = lir::C_OLE;
/// Ordered floating-point greater-than comparison condition.
pub const C_OGT: u16 = lir::C_OGT;
/// Ordered floating-point greater-than-or-equal comparison condition.
pub const C_OGE: u16 = lir::C_OGE;

/// Effect flag: callee may read memory.
pub const FX_READ: u8 = lir::FX_READ;
/// Effect flag: callee may write memory.
pub const FX_WRITE: u8 = lir::FX_WRITE;
/// Effect flag: memory effects are confined to pointer arguments.
pub const FX_ARG: u8 = lir::FX_ARG;
/// Effect flag: callee may block or stall indefinitely.
pub const FX_STALL: u8 = lir::FX_STALL;
/// Effect flag: callee may yield or preempt execution.
pub const FX_PREEMPT: u8 = lir::FX_PREEMPT;

/// Return-fact flag: return pointer is non-null.
pub const RET_NONNULL: u16 = lir::RET_NONNULL;
/// Return-fact flag: return value is boolean (`0` or `1`).
pub const RET_BOOL: u16 = lir::RET_BOOL;
/// Return-fact flag: return value lies in `[ret_lo, ret_hi]`.
pub const RET_RANGE: u16 = lir::RET_RANGE;
/// Return-fact flag: return value satisfies `ret_rel` against a parameter.
pub const RET_REL: u16 = lir::RET_REL;
/// Return-fact flag: return value satisfies `rel0`/`rel1` two-operand relations.
pub const RET_REL2: u16 = lir::RET_REL2;
/// Return-fact flag: float return value is never NaN.
pub const RET_FLOAT_NONNAN: u16 = lir::RET_FLOAT_NONNAN;
/// Return-fact flag: float return value is finite (no NaN or infinity).
pub const RET_FLOAT_FINITE: u16 = lir::RET_FLOAT_FINITE;
/// Return-fact flag: float return value is non-negative.
pub const RET_FLOAT_NONNEG: u16 = lir::RET_FLOAT_NONNEG;
/// Return-fact flag: float return value is never `-0.0`.
pub const RET_FLOAT_NONEG0: u16 = lir::RET_FLOAT_NONEG0;

/// Relational predicate tag: equal (`==`).
pub const REL_EQ: u8 = lir::REL_EQ as u8;
/// Relational predicate tag: not equal (`!=`).
pub const REL_NE: u8 = lir::REL_NE as u8;
/// Relational predicate tag: less than (`<`).
pub const REL_LT: u8 = lir::REL_LT as u8;
/// Relational predicate tag: less than or equal (`<=`).
pub const REL_LE: u8 = lir::REL_LE as u8;

/// Float assumption flag: value is not NaN.
pub const AF_NONNAN: u16 = lir::AF_NONNAN;
/// Float assumption flag: value is finite.
pub const AF_FINITE: u16 = lir::AF_FINITE;
/// Float assumption flag: value is non-negative.
pub const AF_NONNEG: u16 = lir::AF_NONNEG;
/// Float assumption flag: value is not `-0.0`.
pub const AF_NO_NEG0: u16 = lir::AF_NO_NEG0;

/// Arithmetic flag: no unsigned wrap (UB on unsigned overflow).
pub const ARITH_NUW: u16 = lir::ARITH_NUW;
/// Arithmetic flag: no signed wrap (UB on signed overflow).
pub const ARITH_NSW: u16 = lir::ARITH_NSW;
/// Division flag: exact division (remainder is zero).
pub const DIV_EXACT: u16 = lir::DIV_EXACT;
/// Shift flag: exact right shift (no non-zero bits shifted out).
pub const SH_EXACT: u16 = lir::SH_EXACT;
/// Bit-count flag: input operand is non-zero.
pub const CNT_NONZERO: u16 = lir::CNT_NONZERO;

/// Binary opcode: integer addition.
pub const OP_ADD: u8 = lir::O_ADD;
/// Binary opcode: integer subtraction.
pub const OP_SUB: u8 = lir::O_SUB;
/// Binary opcode: integer multiplication.
pub const OP_MUL: u8 = lir::O_MUL;
/// Binary opcode: signed integer division.
pub const OP_SDIV: u8 = lir::O_SDIV;
/// Binary opcode: unsigned integer division.
pub const OP_UDIV: u8 = lir::O_UDIV;
/// Binary opcode: signed integer remainder.
pub const OP_SREM: u8 = lir::O_SREM;
/// Binary opcode: unsigned integer remainder.
pub const OP_UREM: u8 = lir::O_UREM;
/// Binary opcode: bitwise AND.
pub const OP_AND: u8 = lir::O_AND;
/// Binary opcode: bitwise OR.
pub const OP_OR: u8 = lir::O_OR;
/// Binary opcode: bitwise XOR.
pub const OP_XOR: u8 = lir::O_XOR;
/// Binary opcode: shift left.
pub const OP_SHL: u8 = lir::O_SHL;
/// Binary opcode: logical shift right.
pub const OP_LSHR: u8 = lir::O_LSHR;
/// Binary opcode: arithmetic shift right.
pub const OP_ASHR: u8 = lir::O_ASHR;

/// Target and optimization-pipeline settings passed to `Program::optimize`.
pub struct OptOptions {
    /// Target operating system axis name (empty defaults to the host OS).
    pub os: String,
    /// Target instruction-set architecture axis name (empty defaults to the host ISA).
    pub isa: String,
    /// Optimization level (`0` = none, `1`–`3` = increasing optimization passes).
    pub opt_level: i32,
    /// Target CPU microarchitecture name passed to instruction selection (empty for baseline).
    pub cpu: String,
    /// Comma-separated target CPU feature overrides (`+feat`/`-feat`).
    pub features: String,
    /// Emit position-independent code suitable for shared libraries and PIE executables.
    pub pic: bool,
    /// Enable whole-program interprocedural optimizations assuming no external callers to internal symbols.
    pub whole_program: bool,
    /// Permit non-IEEE-754 floating-point reassociation and reciprocal approximations.
    pub fast_math: bool,
    /// Maximum worker threads used during parallel optimization (`1` = single-threaded).
    pub jobs: u32,
    /// Bitmask of codegen/optimization flags explicitly forced on.
    pub cg_on: u64,
    /// Bitmask of codegen/optimization flags explicitly forced off.
    pub cg_off: u64,
}

extend OptOptions {
    /// Return optimization options targeting the host OS and ISA at `opt_level`.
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

    /// Return optimization options targeting explicit `(os, isa)` at `opt_level`.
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

/// External-callee effect and return-value summary attached via `Program::set_ext_summary`.
@derive(Copy)
pub struct ExtSummary {
    /// Bitmask of `FX_*` memory and scheduling effects (`FX_READ`, `FX_WRITE`, `FX_ARG`, `FX_STALL`, `FX_PREEMPT`).
    pub fx: u8,
    /// Bitmask of `RET_*` return-value invariants (`RET_NONNULL`, `RET_RANGE`, `RET_REL`, `RET_FLOAT_*`, etc.).
    pub ret_flags: u16,
    /// Packed `(cond, param_idx)` descriptor built by `encode_ret_rel`, active when `RET_REL` is set.
    pub ret_rel: u32,
    /// Bitmask of pointer parameter indices (`bit i`) whose pointees may be written by the callee.
    pub wargs: u64,
    /// Bitmask of pointer parameter indices (`bit i`) that may escape (be stored or returned) by the callee.
    pub esc: u64,
    /// Inclusive signed lower bound of the return value when `RET_RANGE` is set.
    pub ret_lo: i64,
    /// Inclusive signed upper bound of the return value when `RET_RANGE` is set.
    pub ret_hi: i64,
    /// First packed two-operand return relation descriptor used when `RET_REL2` is set.
    pub rel0: u64,
    /// Second packed two-operand return relation descriptor used when `RET_REL2` is set.
    pub rel1: u64,
}

/// Pack a `(cond, param_idx)` return-relation descriptor for `ExtSummary::ret_rel` and `FnBuilder::set_ret_seed`.
pub const fn encode_ret_rel(cond: u16, param_idx: u16) u32 {
    return cond as u32 + 1 << 16 | param_idx as u32;
}

/// Owned LIR compilation unit supporting parsing, building, verification, optimization, evaluation, and codegen.
pub struct Program {
    p: lir::Package,
}

/// Result of interpreting a LIR function via `Program::evaluate`.
pub struct Evaluation {
    /// Raw 64-bit return register value (zero-extended for narrower integer/pointer types; undefined if `trapped`).
    pub value: u64,
    /// True when interpretation aborted on a runtime trap (for example, division by zero or invalid memory access).
    pub trapped: bool,
    /// Human-readable trap diagnostic when `trapped == true`, or empty on normal return.
    pub message: String,
}

extend Program {
    /// Construct an empty LIR program for targets with `ptr_bytes`-byte pointers (`4` or `8`).
    pub fn new(ptr_bytes: u32) Program {
        return Program { p: lir::Package::new(ptr_bytes) };
    }

    /// Parse textual LIR (`SCHEMA_VERSION`) into a `Program`.
    /// Errors: `ParseFailed` with the parser diagnostic on syntax error.
    pub fn parse(text: str) Result<Program, ApiError> {
        let mut err = String::new();
        return switch lparse::parse(text, &mut err) {
            Some(p) => Ok(Program { p: p }),
            None => Err(ApiError::new(Code::ParseFailed, &err)),
        };
    }

    /// Print the entire program in canonical textual LIR format.
    pub fn text(self: &Self) String {
        let mut out = String::new();
        lprint::print_package(&self.p, &mut out);
        return out;
    }

    /// Return the symbol names of all defined functions in package symbol order.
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

    /// Print the textual LIR of defined function `name`, or `None` if undefined.
    pub fn function_text(self: &Self, name: str) Option<String> {
        let s = self.p.find_symbol(name);
        if s == lir::NONE || self.p.syms[s as usize].kind != lir::SK_FUNC || self.p.syms[s as usize].def == lir::NONE {
            return None;
        }
        let mut out = String::new();
        lprint::print_body(&self.p, name, &self.p.bodies[self.p.syms[s as usize].def as usize], &mut out);
        return Some(out);
    }

    /// Run structural, SSA, call-signature, and external-summary verification on every defined function.
    /// Errors: `VerificationFailed` on the first invariant violation.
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

    /// Verify and optimize the program in place for the target and flags in `opts`.
    /// Errors: `UnsupportedCapability`, `InvalidArgument`, or `VerificationFailed`.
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

    /// Verify the program and check its LIR axiom annotations.
    /// Errors: `VerificationFailed` if verification fails.
    pub fn check_axioms(self: &mut Self) Result<Unit, ApiError> {
        self.verify()?;
        laxioms::check_package(&mut self.p);
        return Ok(Unit {});
    }

    /// Attach external-callee summary `sum` to undefined function symbol `name`.
    /// Errors: `InvalidArgument` if `name` is not an undefined function symbol.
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

    /// Declare a function symbol `name` with local or global linkage (`ext` marks external C ABI) and return its ID.
    /// Errors: `InvalidArgument` if `name` is already declared.
    pub fn declare_fn(self: &mut Self, name: str, local: bool, ext: bool) Result<u32, ApiError> {
        let s = self.p.add_symbol(name, lir::SK_FUNC, ast::pick(local, lir::SL_LOCAL, lir::SL_GLOBAL));
        if s == lir::NONE {
            return Err(ApiError::new(Code::InvalidArgument, "a symbol of this name is already declared"));
        }
        self.p.syms.index_mut(s as usize).ext = ext;
        return Ok(s);
    }

    /// Define a static data symbol `name` initialized with `bytes` aligned to `1 << align_log2` and return its ID.
    /// Errors: `InvalidArgument` if `name` is already declared.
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

    /// Start building the body of function `name` with signature `(params) -> ret`, declaring it if absent.
    /// Errors: `InvalidArgument` if `name` is already defined or is not a function symbol.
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

    /// Verify and commit a finished `FnBuilder` body into this `Program`.
    /// Errors: `VerificationFailed` if the body fails LIR verification, or `InvalidArgument`.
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

    /// Merge all symbols, functions, and data from `other` into `self`.
    /// Errors: `InvalidArgument` if pointer widths differ.
    pub fn absorb(self: &mut Self, other: &Program) Result<Unit, ApiError> {
        if !self.p.absorb(&other.p) {
            return Err(ApiError::new(Code::InvalidArgument, "the programs have different pointer sizes"));
        }
        return Ok(Unit {});
    }

    pub(package) const fn of_package(p: lir::Package) Program {
        return Program { p: p };
    }

    pub(package) fn take_package(self: &mut Self) lir::Package {
        let pb = self.p.ptr_bytes;
        return replace(&mut self.p, lir::Package::new(pb));
    }

    pub(package) const fn raw(self: &Self) &lir::Package {
        return &self.p;
    }

    pub(package) const fn raw_mut(self: &mut Self) &mut lir::Package {
        return &mut self.p;
    }

    /// Interpret defined function `name` with raw `u64` `args` in the LIR evaluator.
    /// Errors: `InvalidArgument` if `name` is not defined.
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

    /// Compile the program to a native object file byte buffer for `(os, isa)`.
    /// Errors: `UnsupportedCapability`, `InvalidArgument` (pointer width mismatch), or `VerificationFailed`.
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

    fn emit_object_from(p: &lir::Package, os: i32, isa: i32) Result<Vector<u8>, ApiError> {
        let mut funcs = Vector::<u32>::new();
        let mut datas = Vector::<u32>::new();
        for k in 0..p.syms.len() {
            let y = p.syms[k];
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
        if !native::object(p, os, isa, &funcs, &datas, "", &mut out, &mut err) {
            return Err(ApiError::new(Code::VerificationFailed, &err));
        }
        return Ok(out);
    }

    fn object_for(self: &Self, os: i32, isa: i32) Result<Vector<u8>, ApiError> {
        if native::needs_prepare(&self.p, os, isa) {
            let mut tmp = lir::Package::new(self.p.ptr_bytes);
            let _ = tmp.absorb(&self.p);
            tmp.cpu = self.p.cpu;
            tmp.debug = self.p.debug;
            let mut err = String::new();
            if !native::prepare(&mut tmp, os, isa, &mut err) {
                return Err(ApiError::new(Code::VerificationFailed, &err));
            }
            return Self::emit_object_from(&tmp, os, isa);
        }
        return Self::emit_object_from(&self.p, os, isa);
    }

    /// Compile, link into a temporary shared library, and load it into the current process.
    /// Ownership: dropping the returned `Library` unloads it and deletes its temporary directory.
    /// Errors: `VerificationFailed` on codegen/link failure, or `Io`.
    pub fn load(self: &Self) Result<Library, ApiError> {
        let obj = self.object_for(tgt::host_os(), tgt::host_isa())?;
        let base = switch fs::temp_dir() {
            Ok(t) => t,
            Err(e) => {
                return Err(ApiError::io(e, ""));
            },
        };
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

/// Compile Super-C source file `path` (with `std_dir`) for the host target and parse its emitted LIR.
/// Errors: `SemanticFailed` if compilation fails, `ParseFailed`, or `Io`.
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

fn write_bytes(path: str, bytes: Slice<u8>) Result<Unit, IoError> {
    let mut f = fs::open(path, fs::OpenOptions { write: true, create: true, truncate: true, mode: 0o644 })?;
    f.write_all(bytes)?;
    return f.close();
}

static mut LOADS: u64 = 0;

fn next_load() u64 {
    return unsafe atomic::add_u64(&mut LOADS, 1, 0) + 1;
}

fn shared_name() str<'static> {
    return switch PLATFORM {
        Windows => "program.dll",
        MacOS | IOS => "program.dylib",
        _ => "program.so",
    };
}

/// Loaded shared library produced by `Program::load`; unloads and cleans up its temp directory on drop.
pub struct Library {
    lib: Option<dylib::Library>,
    dir: String,
}

extend Library {
    /// Resolve raw symbol address `name` inside the loaded library.
    /// Safety: caller must cast the pointer only to the exact ABI signature of `name` and never use it after `self` drops.
    /// Errors: `Io` if lookup fails, or `Internal` if the library is unloaded.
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
    /// Close the loaded library and remove its temporary directory.
    pub fn free(self: &mut Self) {
        if let Some(l) = replace(&mut self.lib, Option::<dylib::Library>::None) {
            let _ = unsafe l.close();
        }
        let _ = fs::remove_all(&self.dir);
        self.dir.free();
    }
}

/// Imperative SSA instruction and block builder created by `Program::begin_fn` and committed via `Program::finish_fn`.
pub struct FnBuilder {
    sym: u32,
    ptr_bytes: u32,
    body: lir::Body,
}

extend FnBuilder {
    /// Return the SSA value ID of block `blk`'s `idx`-th parameter.
    pub const fn param(self: &Self, blk: u32, idx: u32) u32 {
        return self.body.param(blk, idx);
    }

    /// Allocate a new basic block with parameter types `params` and return its block ID.
    pub fn add_block(self: &mut Self, params: Slice<u8>) u32 {
        return self.body.add_block(params);
    }

    /// Set `blk` as the active insertion block for subsequent emitted instructions.
    pub fn begin_block(self: &mut Self, blk: u32) {
        self.body.begin(blk);
    }

    /// Record a known `[lo, hi]` value range (signed or unsigned) for parameter `param`.
    pub fn add_range(self: &mut Self, param: u32, signed: bool, lo: i64, hi: i64) {
        self.body.ranges.push(param as u64 << 1 | signed as u64);
        self.body.ranges.push(lo as u64);
        self.body.ranges.push(hi as u64);
    }

    /// Record a known `[lo, hi]` range contract on the function's return value.
    pub fn add_ret_range(self: &mut Self, signed: bool, lo: i64, hi: i64) {
        self.body.ranges.push(lir::RET_RANGE_PARAM << 1 | signed as u64);
        self.body.ranges.push(lo as u64);
        self.body.ranges.push(hi as u64);
    }

    /// Record a relational precondition `param[k1] <op> param[k2]` using `REL_*`.
    pub fn add_rel(self: &mut Self, k1: u32, k2: u32, signed: bool, op: u8) {
        self.body.rels.push(k1 as u64 << 36 | k2 as u64 << 12 | signed as u64 << 8 | op as u64);
    }

    /// Record a return-value relation against parameter `k` (`ret <op> param[k]` when `ret_first`, else `param[k] <op> ret`).
    pub fn add_ret_rel(self: &mut Self, k: u32, ret_first: bool, signed: bool, op: u8) {
        let (a, b) = if ret_first {
            (lir::REL_RET_PARAM, k as u64)
        } else {
            (k as u64, lir::REL_RET_PARAM)
        };
        self.body.rels.push(a << 36 | b << 12 | signed as u64 << 8 | op as u64);
    }

    /// Record a known `[lo, hi]` range for the `ty`-typed field at byte offset `off` from pointer parameter `param`.
    pub fn add_field_range(self: &mut Self, param: u32, off: u32, ty: u8, signed: bool, lo: i64, hi: i64) {
        self.body.field_ranges.push(param as u64 << 40 | off as u64 << 8 | ty as u64 << 1 | signed as u64);
        self.body.field_ranges.push(lo as u64);
        self.body.field_ranges.push(hi as u64);
    }

    /// Record a relational precondition between two parameters or pointer-parameter fields (`f1`/`f2` select field vs direct param).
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

    /// Mark parameter `param` (`< 64`) as holding a boolean (`0` or `1`).
    pub const fn set_bool_param(self: &mut Self, param: u32) {
        if param < 64 {
            self.body.bools |= 1u64 << param as u64;
        }
    }

    /// Annotate pointer parameter `param` with dereferenceable `bytes` and `noalias`/`readonly`/`nonnull` flags.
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

    /// Mark whether this function is total (terminates without trapping on valid inputs).
    pub const fn set_total(self: &mut Self, total: bool) {
        if total {
            self.body.pflags |= lir::PF_TOTAL;
        } else {
            self.body.pflags &= ~lir::PF_TOTAL;
        }
    }

    /// Seed initial return-value summary facts (`RET_*`, `encode_ret_rel`, `[lo, hi]`) for the optimizer.
    pub const fn set_ret_seed(self: &mut Self, flags: u16, rel: u32, lo: i64, hi: i64) {
        self.body.seed_ret_flags = flags;
        self.body.seed_ret_rel = rel;
        self.body.seed_ret_lo = lo;
        self.body.seed_ret_hi = hi;
    }

    /// Emit an integer constant of type `ty` masked to `ty`'s bit width.
    pub fn iconst(self: &mut Self, ty: u8, val: u64) u32 {
        let m = lir::mask_of(lir::type_bits(ty, self.ptr_bytes));
        let k = val & m;
        return self.body.emit(
            lir::Inst { op: lir::O_ICONST, ty: ty, aux: 0, a: k as u32, b: (k >> 32) as u32, c: lir::VNONE },
            0,
        );
    }

    /// Emit a floating-point constant of type `ty` from raw IEEE-754 `bits`.
    pub fn fconst(self: &mut Self, ty: u8, bits: u64) u32 {
        return self.body.emit(
            lir::Inst { op: lir::O_FCONST, ty: ty, aux: 0, a: bits as u32, b: (bits >> 32) as u32, c: lir::VNONE },
            0,
        );
    }

    /// Emit binary operation `op` (`OP_*`) on `(a, b)` with result type `ty` and arithmetic flags.
    pub fn binop(self: &mut Self, op: u8, ty: u8, flags: u16, a: u32, b: u32) u32 {
        return self.body.emit(lir::Inst { op: op, ty: ty, aux: flags, a: a, b: b, c: lir::VNONE }, 0);
    }

    /// Emit integer comparison `cond` (`C_*`) returning a `T_I8` boolean value.
    pub fn icmp(self: &mut Self, cond: u16, a: u32, b: u32) u32 {
        return self.body.emit(lir::Inst { op: lir::O_ICMP, ty: lir::T_I8, aux: cond, a: a, b: b, c: lir::VNONE }, 0);
    }

    /// Emit floating-point comparison `cond` (`C_O*`) returning a `T_I8` boolean value.
    pub fn fcmp(self: &mut Self, cond: u16, a: u32, b: u32) u32 {
        return self.body.emit(lir::Inst { op: lir::O_FCMP, ty: lir::T_I8, aux: cond, a: a, b: b, c: lir::VNONE }, 0);
    }

    /// Emit a load of type `ty` at `ptr + off` with alignment `1 << (align_log2 & 15)`.
    pub fn load(self: &mut Self, ty: u8, ptr: u32, off: u32, align_log2: u8) u32 {
        return self.body.emit(
            lir::Inst { op: lir::O_LOAD, ty: ty, aux: align_log2 as u16 & 15, a: ptr, b: lir::VNONE, c: off },
            0,
        );
    }

    /// Emit a store of `val` to `ptr + off` with alignment `1 << (align_log2 & 15)`.
    pub fn store(self: &mut Self, val: u32, ptr: u32, off: u32, align_log2: u8) {
        let _ = self.body.emit(
            lir::Inst { op: lir::O_STORE, ty: lir::T_NONE, aux: align_log2 as u16 & 15, a: ptr, b: val, c: off },
            0,
        );
    }

    /// Emit an optimizer assumption asserting boolean SSA value `cond` is non-zero.
    pub fn assume_cond(self: &mut Self, cond: u32) {
        let _ = self.body.emit(
            lir::Inst { op: lir::O_ASSUME, ty: lir::T_NONE, aux: lir::AK_COND, a: cond, b: lir::VNONE, c: lir::VNONE },
            0,
        );
    }

    /// Emit an optimizer assumption asserting float SSA value `val` satisfies `AF_*` `flags`.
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

    /// Emit an optimizer assumption asserting pointer `ptr` is aligned to `1 << (log2 & 63)` bytes.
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

    /// Emit a direct call to declared function `callee` in `prog` with signature `(params) -> ret` and `args`.
    /// Errors: `InvalidArgument` if `callee` is not a declared function symbol in `prog`.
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

    /// Terminate the active block with an unconditional jump to `target` passing block `args`.
    pub fn jmp(self: &mut Self, target: u32, args: Slice<u32>) {
        let e = self.body.edge(target, args);
        let _ = self.body.emit(
            lir::Inst { op: lir::O_JMP, ty: lir::T_NONE, aux: 0, a: e, b: lir::VNONE, c: lir::VNONE },
            0,
        );
    }

    /// Terminate the active block with a conditional branch on `cond` to `(t_blk, t_args)` or `(f_blk, f_args)`.
    pub fn br(self: &mut Self, cond: u32, t_blk: u32, t_args: Slice<u32>, f_blk: u32, f_args: Slice<u32>) {
        let et = self.body.edge(t_blk, t_args);
        let ef = self.body.edge(f_blk, f_args);
        let _ = self.body.emit(lir::Inst { op: lir::O_BR, ty: lir::T_NONE, aux: 0, a: cond, b: et, c: ef }, 0);
    }

    /// Terminate the active block by returning SSA value `val`.
    pub fn ret(self: &mut Self, val: u32) {
        let _ = self.body.emit(
            lir::Inst { op: lir::O_RET, ty: lir::T_NONE, aux: 0, a: val, b: lir::VNONE, c: lir::VNONE },
            0,
        );
    }

    /// Terminate the active block with a void return.
    pub fn ret_void(self: &mut Self) {
        let _ = self.body.emit(
            lir::Inst { op: lir::O_RET, ty: lir::T_NONE, aux: 0, a: lir::VNONE, b: lir::VNONE, c: lir::VNONE },
            0,
        );
    }

    /// Terminate the active block with a runtime panic interning message `msg` in `prog`.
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

    /// Terminate the active block as statically unreachable.
    pub fn unreachable(self: &mut Self) {
        let _ = self.body.emit(
            lir::Inst { op: lir::O_UNREACHABLE, ty: lir::T_NONE, aux: 0, a: lir::VNONE, b: lir::VNONE, c: lir::VNONE },
            0,
        );
    }
}
