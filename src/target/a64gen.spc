// The arm64 code generator: LIR bodies to machine code in one pass per body (after TPDE, Schwarz, Kamm
// and Engelke 2025), into an object (`codegen::obj`).
//
// Values: an integer up to 64 bits or a pointer lives in an x register, a float in a v register; an i128
// or a vector lives in its stack slot. A register's upper bits beyond an i8, i16 or i32 value are
// undefined: an operation that reads them extends first. Registers are allocated greedily as the
// instructions encode; a value dies at its last use in the block that ends its live range, a value live
// past its block is in its home (a stack slot, or a callee-saved register held for its whole range
// when it is defined in a loop) before the block's branch, and a block whose only predecessor falls
// through to it keeps the register state. Constants and symbol and slot addresses rematerialize at each
// use.
//
// Registers: x0..x15 and v0..v7, v16..v29 are allocated; x19..x28 and v8..v15 hold loop values; x16
// (data) and x17 (addresses), v30 and v31 are scratch; x18 is reserved; x29 is the frame pointer, x30 the
// link register. Frame (from sp up): the outgoing stack arguments, the LIR slots, the spills and memory
// values, the callee-saved registers, then x29 and x30, which x29 points at.
import lir::ir as *;
import codegen::live as lv;
import lir::switches as sws;
import codegen::place;
import codegen::place as *;
import lir::verify as lver;
import codegen::obj as ob;
import codegen::dwarf as dw;
import target::a64 as a;
import target::aapcs64 as cc;
import codegen::abi as ab;
import ir::core as core;
import std::float as fl;
import target::assembler as asmr;
import target::intrin as intrin;
import target::table as tgt;

// MRS x16, DIT; MSR DIT, #1; MSR DIT, #0; ISB (Arm ARM: DIT, ISB).
const MRS_DIT_IP0: u32 = 0xD53B42B0;
const MSR_DIT_1: u32 = 0xD503415F;
const MSR_DIT_0: u32 = 0xD503405F;
const ISB: u32 = 0xD5033FDF;
import ast::ast as ast;

// `Gen::zero_quads` counts at most this many runs of four stores of 0.
const ZERO_QUADS: u32 = 8;
const V0: u8 = 32; // register number of v0: x registers are 0..31

// The register number of part `pa`.
// The SVE comparison into p0 governed by p7 of each LIR condition (`C_*` order; `pred_mask` takes an integer
// one, or a float `oeq`, `une`, `olt` .. `oge`): its encoding of p0, p7 and size 0, and whether its operands
// swap (`a < b` is `b > a`); 0 for none.
const SVE_CMP: [(u32, bool); 18] = [
    (0x2400A000, false), // eq: CMPEQ
    (0x2400A010, false), // ne: CMPNE
    (0x24008010, true), // slt: CMPGT
    (0x24008000, true), // sle: CMPGE
    (0x24008010, false), // sgt
    (0x24008000, false), // sge
    (0x24000010, true), // ult: CMPHI
    (0x24000000, true), // ule: CMPHS
    (0x24000010, false), // ugt
    (0x24000000, false), // uge
    (0x65006000, false), // oeq: FCMEQ
    (0, false), // one
    (0x65004010, true), // olt: FCMGT
    (0x65004000, true), // ole: FCMGE
    (0x65004010, false), // ogt
    (0x65004000, false), // oge
    (0, false), // ueq
    (0x65006010, false), // une: FCMNE
];

const fn preg(pa: ab::Part) u8 {
    return pa.reg + ast::pick(pa.v, V0, 0);
}

// Register sets: bit `r` for register number `r`.
const XALLOC: u64 = 0xFFFF;
const XFIX: u64 = 0x1FF80000;
// The lower register of each pair of callee-saved registers `finish` saves together: x19/x20 to x27/x28,
// d8/d9 to d14/d15.
const PAIRS: u64 = 0x0AA80000 | 0x55u64 << 40;
// The caller-saved x registers a value may hold for its whole range: x9..x15 (no argument register); in
// a body that calls nothing, x0..x8 too; in one whose every call saves the homes around it (a rare
// block's), x2..x8 too (`Gen.scr`).
const XSCR: u64 = 0xFE00;
const XSCR_LEAF: u64 = 0xFFFF;
const XSCR_RARE: u64 = 0xFFFC;

// The caller-saved v registers a value may hold for its whole range: v16..v29.
const fn vscr() u64 {
    return 0x3FFFu64 << 48;
}

// The `bsl` of template text `tx` (`bsl <mask>, <true>, <false>`) as the instruction that writes the same
// result over its true operand (`k` 1: `bif <true>, <false>, <mask>`) or its false one (`k` 2:
// `bit <false>, <true>, <mask>`).
fn select_form(tx: str, k: u32) String {
    let ops = tx.slice(4, tx.len());
    let c1 = ops.find(", ") as usize;
    let rest = ops.slice(c1 + 2, ops.len());
    let c2 = rest.find(", ") as usize;
    let mask = ops.slice(0, c1);
    let yes = rest.slice(0, c2);
    let no = rest.slice(c2 + 2, rest.len());
    let mut s = String::new();
    if k == 1 {
        s.push_str("bif ");
        s.push_str(yes);
        s.push_str(", ");
        s.push_str(no);
    } else {
        s.push_str("bit ");
        s.push_str(no);
        s.push_str(", ");
        s.push_str(yes);
    }
    s.push_str(", ");
    s.push_str(mask);
    return s;
}

// The allocatable v registers: v0..v7 and v16..v29.
const fn valloc() u64 {
    return 0xFFu64 << 32 | 0x3FFFu64 << 48;
}

// The v registers for loop values: v8..v15.
const fn vfix() u64 {
    return 0xFFu64 << 40;
}

// A pending condition: the flags hold the result of the instruction before, which a branch or select
// right after reads instead of a value.
struct Cond {
    pub(package) inst: u32, // the instruction whose value (or flag) it stands for, NONE without one
    pub(package) cc: u32, // the condition code
}

extend Cond as Copy {}

/// The arm64 generator of one object.
// `Gen.salias`: the slot's bytes are the caller's result memory.
const SLOT_RET: u32 = NONE - 1;

pub(package) struct Gen {
    pub(package) cr: place::Core,
    pkg: *const Package,
    apple: bool,
    // An ELF object: a shared object's global symbols through the GOT, thread-locals through TLS
    // descriptors, the frames' unwind rules for `.eh_frame`.
    elf: bool,
    vregs: u32, // the package's `vec_regs`
    stepping: bool, // the current instruction's result may take the register of an operand it read (`def_step`)
    code: Vector<u32>,
    nuse: Vector<Value>, // `need`'s scratch
    nuse2: Vector<Value>,
    clob: u64, // the caller-saved registers the current call writes: all, or an intrinsic's
    /// The temporaries `reg` rebuilt a value in this instruction: value index << 8 | register. One holds
    /// its value while its bit is in `tmps`.
    remat: Vector<u64>,
    arrm: Vector<u64>, // `plan_homes`: per parameter of the signature, the x registers it arrives in
    pin: u64, // the registers of the aggregate parameters a call takes as they arrive (`pass_parts`), held until it
    csr: u64, // callee-saved registers the body uses
    vcs_tmp: u64, // the callee-saved v registers `alloc` gave a loop's values: a call writes their upper halves
    rows: Vector<u64>, // with debug information, per change of location: its code word << 32 | its `lines` index
    rparts: u64, // the registers of the result parts when stores move values into them (`rstore`), which `alloc` takes last
    rload: Vector<u32>, // per call, the loads after it its result's registers give (`res_relays`)
    rslot: Vector<bool>, // per slot, whether a call's result relays it (`rload`): no memory
    suse: Vector<u32>, // per slot, the uses of its addresses (`place::slot_uses`)
    cur: u32, // the instruction being compiled
    paired: u32, // the last access the one before it took into an `ldp` or `stp` (NONE: none)
    landed: u32, // the code position the last branch `here` patched jumps to (NONE: none)
    ist: u32, // the code position where the current instruction's code starts
    ctmp: Vector<u64>, // `place::calls_of`'s scratch
    // The condition value whose flags the block's last test set (a bool's `tst`, `select_op` and
    // `cond_test`; a folded comparison, `folded_cmp`), NONE; the code index and word of the test's last
    // instruction, and the condition on its flags.
    btest_x: u32,
    btest_at: u32,
    btest_w: u32,
    btest_cc: u32,
    stepped: Vector<u32>, // accesses paired early and pointer steps taken as post-index updates
    taken: Vector<u64>, // the loads of a register-passed aggregate that take its registers (`parts_taken`): part << 32 | load
    csave: Vector<u8>, // the scratch homes saved around a call (`save_scratch`)
    csown: Vector<u32>, // per register of `csave`, the value it held
    // The values a call reads from another place until its instruction (`late_away`), where each was, the
    // scratch registers that hold them, and the registers they left: these still own them.
    lwas: Vector<u32>,
    lva: Vector<Va>,
    llock: u64,
    lreg: u64,
    csoff: i64, // the stack offset of their run of bytes
    cssize: u32, // its size
    rarec: Vector<bool>, // per instruction, a call that returns in a rare block (`call_tables`)
    cret: Vector<bool>, // per instruction, a call that returns (`clobbers`, not `dead_end`; `call_tables`)
    tick: Vector<u8>, // per instruction, how a tick thunk takes it (`place::tick_calls`; `call_tables`)
    tks: (u32, u32), // the package symbols of the tick's runtime functions (`place::tick_syms`)
    hform: Vector<bool>, // per instruction, whether it computes in binary16 (`half_forms`)
    kcon: Vector<(u64, u64, u32)>, // the body's 16-byte read-only constants: their words, their symbol
    scr: u64, // the x registers that may be scratch homes (`plan_homes`): XSCR_LEAF, XSCR_RARE or XSCR
    arr: u64, // during `entry`: the x registers of the parameters it has not placed yet (`free_wide`)
    wparams: Vector<u32>, // the parameters the current terminator's edges write
    want: Vector<u8>, // per value, its request to `Live::plan`
    lconst: Vector<bool>, // per instruction, a constant a loop keeps in a register (`Live::loop_consts`)
    regc: Vector<bool>, // per instruction, whether a loop's product or division reads it (`plan_homes`)
    vmem: Vector<bool>, // per value, a vector some instruction reads or writes in memory (`vec_homes`)
    cpre: Vector<u32>, // per instruction index, the calls that return before it (`call_tables`)
    cpos: Vector<u32>, // per layout position, the blocks before it that hold one
    // As `cpre` and `cpos` for the instructions that may write an argument register: a call (a sibling or
    // an intrinsic one too), a return, a panic, a system operation, a variadic access, a thread-local getter.
    hpre: Vector<u32>,
    hpos: Vector<u32>,
    cond: Cond, // the flags the instruction just compiled left for the next one
    pend: Cond, // the flags the instruction being compiled may read
    // Frame.
    slot_off: Vector<u32>,
    // Per slot, the memory its bytes are (`slot_mem`): NONE its own, a memory parameter's value index
    // (`place::Core::slot_alias`), or SLOT_RET the caller's result memory (`place::Core::result_slot`);
    // `ret_load`: the load of that slot the returns read, which loads nothing.
    salias: Vector<u32>,
    into_store: u32, // the store after a call that put its result in the store's slot (`result_into`)
    sahome: Vector<u64>, // per aliased slot, the parameter's home kind << 32 | its offset, kept past its range
    ret_load: u32,
    max_align: u32,
    // Without a frame pointer, nothing reaches the caller's frame through x29: the body keeps no frame
    // record when its code calls nothing (`finish`).
    frameless: bool,
    sret_off: i64, // the slot of x8 for a vector result in memory, -1 when none
    // The parameter each of x0..x8 arrived with when the entry moved it into its home (`entry_reg`), NONE
    // for none, valid while the code ends at `arr_at` (no instruction ran since) in block `arr_blk`. At
    // the start of a block one edge enters with moves that wait for the frame (`entry_code`), the value
    // each of those moves took out of such a register (`left`: block, register, value index): the
    // register still holds it.
    arrived: Vector<u32>,
    arr_at: u32,
    arr_blk: u32,
    left: Vector<(u32, u8, u32)>,
    canary: i64, // the stack canary's slot above the LIR slots, -1 when none
    dit: i64, // the slot of PSTATE.DIT's value at the entry of a constant-time body (`dit_on`), -1 when none
    // The register save area of a variadic body under the standard convention (x0..x7 at its start,
    // then q0..q7), NONE when none.
    va_save: u32,
    // Labels.
    /// The parameters of the late edges' targets with their homes as each target starts: value index, home
    /// (`lv::Live::late`); their stubs move into those homes after the ranges ended.
    late_va: Vector<(u32, Va)>,
    stubs_out: bool, // the late edges' stubs are in the code
    blk_at: Vector<u32>, // per block, its first word, NONE before it is compiled
    // Per block, 1 + a register its one entry, a `cbz`, leaves 0 (+ 256 for all 64 bits), else 0; the
    // current block's (NOREG: none), 0 until its first word (`zat`): a constant 0 there needs no move.
    zin: Vector<u32>,
    zreg: u8,
    zwide: bool,
    zat: u32,
    // The lane mask whose SVE predicate p0 holds at element size `psz` (`masked_pred`; VNONE: none), set at
    // word `pat` of the current block: a later access of its block takes it while no call came between.
    pv: Value,
    psz: u32,
    pat: u32,
    // The comparison p0 holds (`pred_mask`: its code and operands; C_COUNT: lane mask `pa`'s nonzero lanes).
    pc: u16,
    pa: Value,
    pb: Value,
    fix: Vector<u64>, // word << 32 | block: a branch to patch
    // A conditional branch to a block is an inverted one over a `B`: the function is past the 1 MiB a
    // conditional branch reaches (`func`).
    far: bool,
    // Shrink-wrapping: the frame is set up on the edges into the blocks laid out last and taken down on
    // the edges out (`shrinkable`); the warm code, which calls nothing, keeps no value in memory and no
    // callee-saved register, has none. Whether the body is compiled so, whether it touched the frame in a
    // warm block (`frame_use`: the body is compiled again without), and whether that try failed.
    shrink: bool,
    shrink_bad: bool,
    no_shrink: bool,
    laid: bool, // `shrinkable` made the body's layout, with no block put last
    // The moves of the edges into the framed code that need the frame (`entry_code`), each with its jump
    // to the edge's target: their words (`ecode`), each edge's first word (`eat`), their branches and
    // relocations at positions in `ecode` (`efix`, `erels`), and whether one is being made (`framing`).
    // They go before the first framed block, where the framed code starts (`fat`, NONE until then).
    ecode: Vector<u32>,
    eat: Vector<u32>,
    efix: Vector<u64>,
    erels: Vector<CRel>,
    framing: bool,
    fat: u32,
    // Stack parameters read through sp, the body tried as one that keeps no frame (`sp_args`; else, or once
    // that try fails, `no_sp_args`, through x29).
    sp_args: bool,
    no_sp_args: bool,
    again: bool, // the next `func` compiles the body it compiled last again (`unshrunk`, `far`, `fp_args`)
    prot: bool, // the body has a stack canary (`lver::protected`)
    opf: u8, // the body's `lv::op_flags`
    epi: Vector<u32>, // branches to the epilogue
    // The sibling calls (`sibling`): the word of each one's branch << 32 | its callee's object symbol
    // (NONE: the callee in x16); whether the body may make them; the return they replace.
    tails: Vector<u64>,
    // `call`'s scratch, per argument: an intrinsic's constants (`cimm`, `cknown`), a renamed argument
    // register (`cren`), a reference that moves with the scalars (`crefmv`), the moved and clean values.
    cimm: Vector<i64>,
    cknown: Vector<bool>,
    cren: Vector<bool>,
    crefmv: Vector<bool>,
    cmoved: Vector<bool>,
    cclean: Vector<bool>,
    tail_ret: u32,
    rels: Vector<CRel>,
    osym: place::Osyms, // the object symbols of the package symbols (`place::osym_of`)
    // Per symbol of the body at hand, its intrinsic's instructions (`intrin::of_symbols`); per signature
    // a call of it takes, its layout (`call_layout`: `lays[lay_at[s]]` for signature `s`, NONE before its
    // first call; the first `nlay`).
    itpl: Vector<str<'static>>,
    lays: Vector<ab::CallLayout>,
    lay_at: Vector<u32>,
    nlay: usize,
    mv: Vector<Mv>,
    local: bool, // the function compiling is a local copy
    // The function compiling is the copy of run-time level `copy_k` (`Package.copy_flags`; 0 for none), or
    // the body under the stub (`stub`) that picks a copy of `stub_levels`.
    copy_k: u32,
    stub: bool,
    stub_levels: Vector<u32>,
    cs: ob::CStrs, // the object's C strings
}

// Whether `Gen::own_need` counts the registers of vector instruction `t` (its result or an operand is a
// vector in a v register) by its operands: the kinds with at least 5000 measured cases, none over the
// count, on the compiler, the test suite, the benchmarks, the vector kernels and a generated program per
// lane type that uses every `std::simd` operation at every lane count (28 million instructions). The
// lane-wise arithmetic, the bit operations, the left shift, loads, stores, calls, bit casts, wide
// constants, splats, comparisons, selects, interleaves and lane reads and writes; of the vector
// operations a minimum, a maximum, a sum of the lanes and the shifts by a scalar.
const fn counted_vec(t: Inst) bool {
    let op = t.op;
    if op == O_VOP {
        let c = (t.aux & VOP_CODE) as u32;
        if c == core::OP_SHL_SCALAR || c == core::OP_SHR_SCALAR {
            return true;
        }
        if c < core::OP_SIMD || c >= core::OP_CMP_LANES {
            return false;
        }
        let k = (c - core::OP_SIMD) as u8;
        return k == core::SIMD_MIN || k == core::SIMD_MAX || k == core::SIMD_REDUCE_ADD;
    }
    return op == O_WCONST || op >= O_ADD && op <= O_MUL || op >= O_AND && op <= O_SHL || op >= O_FADD && op <= O_FMUL || op == O_BITCAST || op == O_LOAD || op == O_STORE || op == O_CALL || op >= O_SPLAT && op <= O_VUNZIP || op >= O_VZIPLO && op <= O_VINSERT;
}

extend Gen {
    pub(package) fn new(pkg: &Package, o: &mut ob::Obj, apple: bool, elf: bool) Gen {
        return Gen {
            cr: place::Core::new(pkg, o, 64),
            pkg: pkg,
            apple: apple,
            elf: elf,
            vregs: pkg.vec_regs,
            stepping: false,
            code: Vector::<u32>::new(),
            nuse: Vector::<Value>::new(),
            nuse2: Vector::<Value>::new(),
            clob: ~0u64,
            remat: Vector::<u64>::new(),
            pin: 0,
            csr: 0,
            vcs_tmp: 0,
            rows: Vector::<u64>::new(),
            rparts: 0,
            rload: Vector::<u32>::new(),
            rslot: Vector::<bool>::new(),
            suse: Vector::<u32>::new(),
            cur: 0,
            paired: NONE,
            landed: NONE,
            ist: 0,
            ctmp: Vector::<u64>::new(),
            btest_x: NONE,
            btest_at: 0,
            btest_w: 0,
            btest_cc: 0,
            stepped: Vector::<u32>::new(),
            arrm: Vector::<u64>::new(),
            taken: Vector::<u64>::new(),
            csave: Vector::<u8>::new(),
            csown: Vector::<u32>::new(),
            lwas: Vector::<u32>::new(),
            lva: Vector::<Va>::new(),
            llock: 0,
            lreg: 0,
            csoff: 0,
            cssize: 0,
            rarec: Vector::<bool>::new(),
            cret: Vector::<bool>::new(),
            tick: Vector::<u8>::new(),
            tks: place::tick_syms(pkg),
            hform: Vector::<bool>::new(),
            kcon: Vector::<(u64, u64, u32)>::new(),
            scr: XSCR,
            arr: 0,
            wparams: Vector::<u32>::new(),
            want: Vector::<u8>::new(),
            lconst: Vector::<bool>::new(),
            regc: Vector::<bool>::new(),
            vmem: Vector::<bool>::new(),
            cpre: Vector::<u32>::new(),
            cpos: Vector::<u32>::new(),
            hpre: Vector::<u32>::new(),
            hpos: Vector::<u32>::new(),
            cond: Cond { inst: NONE, cc: 0 },
            pend: Cond { inst: NONE, cc: 0 },
            slot_off: Vector::<u32>::new(),
            salias: Vector::<u32>::new(),
            into_store: NONE,
            sahome: Vector::<u64>::new(),
            ret_load: NONE,
            max_align: 16,
            frameless: false,
            sret_off: -1,
            arrived: Vector::new(),
            arr_at: NONE,
            arr_blk: 0,
            left: Vector::<(u32, u8, u32)>::new(),
            canary: -1,
            dit: -1,
            va_save: NONE,
            late_va: Vector::<(u32, Va)>::new(),
            stubs_out: false,
            blk_at: Vector::<u32>::new(),
            zin: Vector::<u32>::new(),
            zreg: NOREG,
            zwide: false,
            zat: 0,
            pv: VNONE,
            psz: 0,
            pat: 0,
            pc: C_COUNT,
            pa: VNONE,
            pb: VNONE,
            fix: Vector::<u64>::new(),
            far: false,
            shrink: false,
            shrink_bad: false,
            no_shrink: false,
            laid: false,
            ecode: Vector::<u32>::new(),
            eat: Vector::<u32>::new(),
            efix: Vector::<u64>::new(),
            erels: Vector::<CRel>::new(),
            framing: false,
            fat: NONE,
            sp_args: false,
            no_sp_args: false,
            again: false,
            prot: false,
            opf: 0,
            epi: Vector::<u32>::new(),
            tails: Vector::<u64>::new(),
            cimm: Vector::<i64>::new(),
            cknown: Vector::<bool>::new(),
            cren: Vector::<bool>::new(),
            crefmv: Vector::<bool>::new(),
            cmoved: Vector::<bool>::new(),
            cclean: Vector::<bool>::new(),
            tail_ret: NONE,
            rels: Vector::<CRel>::new(),
            osym: place::Osyms::new(),
            itpl: Vector::<str<'static>>::new(),
            lays: Vector::<ab::CallLayout>::new(),
            lay_at: Vector::<u32>::new(),
            nlay: 0,
            mv: Vector::<Mv>::new(),
            local: false,
            copy_k: 0,
            stub: false,
            stub_levels: Vector::<u32>::new(),
            cs: ob::CStrs::new(),
        };
    }

    /// Use `t`, a cleared table, as the object symbols of the package symbols (`place::Osyms`).
    pub(package) const fn use_osyms(self: &mut Self, t: place::Osyms) {
        self.osym = t;
    }

    /// The table of object symbols, cleared for the next object's generator.
    pub(package) fn take_osyms(self: &mut Self) place::Osyms {
        let mut t = replace(&mut self.osym, place::Osyms::new());
        t.clear();
        return t;
    }

    fn emit(self: &mut Self, w: u32) {
        self.code.push(w);
    }

    // ---- Values ----

    // Whether `v` is an instruction value the generator recomputes at each use.
    const fn remat_inst(self: &Self, v: Value) bool {
        return lv::remat_inst(unsafe &*self.pkg, self.cr.b(), v);
    }

    // Whether `t` adds the two lanes of a vector it reads in its register (`lv::FOLD_LANE_PAIR`).
    const fn lane_pair(self: &Self, t: Inst) bool {
        return lv::lane_pair(self.cr.b(), t) && self.cr.lv.pfold[t.a as usize];
    }

    // Whether body symbol `s` is a thread-local variable.
    const fn tls_sym(self: &Self, s: u32) bool {
        return lv::tls_sym(unsafe &*self.pkg, self.cr.b(), s);
    }

    // ---- Registers ----

    // A free register of file `vreg`, evicting another value's when none is.
    fn alloc(self: &mut Self, vreg: bool) u8 {
        let set = if vreg {
            valloc()
        } else {
            XALLOC
        };
        let open = set & ~(self.cr.lock | self.cr.tmps | self.cr.fixed_busy);
        // A vector value takes v16 to v29 first: no argument and no intrinsic's template uses them.
        let high = open & ~self.cr.held & vscr();
        if vreg && high != 0 {
            return high.trailing_zeros() as u8;
        }
        // In a loop, a callee-saved vector register before v0 to v7, which each intrinsic's template and call
        // may write (`loop_csv`).
        let cv = if vreg {
            self.loop_csv(0)
        } else {
            NOREG
        };
        if cv != NOREG {
            return cv;
        }
        // The result parts' registers last: the values the return takes there go there (`ret_part`).
        let pref = open & ~self.cr.held & ~self.rparts;
        if pref != 0 {
            return pref.trailing_zeros() as u8;
        }
        if (open & ~self.cr.held) != 0 {
            let r = (open & ~self.cr.held).trailing_zeros() as u32;
            return r as u8;
        }
        let busy = open & self.cr.held;
        if busy != 0 {
            let r = self.cheapest(busy);
            self.evict(r);
            return r;
        }
        assert(false, "a64gen: every register is locked");
        return 0;
    }

    // In a warm block of a loop, a callee-saved vector register outside `taken` that no value holds, which the
    // prologue then saves once (its upper half is a call's to write: `vcs_tmp`); NOREG when none is free.
    const fn loop_csv(self: &mut Self, taken: u64) u8 {
        let blk = self.cr.lv.order[self.cr.pos as usize] as usize;
        let csv = vfix() & ~(taken | self.cr.lock | self.cr.tmps | self.cr.fixed_busy | self.cr.held);
        if csv == 0 || self.cr.lv.inner[blk] == NONE || self.cr.lv.rare[blk] {
            return NOREG;
        }
        let r = csv.trailing_zeros() as u8;
        self.csr |= bit(r);
        self.vcs_tmp |= bit(r);
        self.frame_use(a::SP);
        return r;
    }

    // Whether `loop_csv` has a register outside `taken`.
    const fn loop_csv_free(self: &Self, taken: u64) bool {
        let blk = self.cr.lv.order[self.cr.pos as usize] as usize;
        let csv = vfix() & ~(taken | self.cr.lock | self.cr.tmps | self.cr.fixed_busy | self.cr.held);
        return csv != 0 && self.cr.lv.inner[blk] != NONE && !self.cr.lv.rare[blk];
    }

    // Free register `r`: its value moves to its home first when the home lacks it.
    fn evict(self: &mut Self, r: u8) {
        let x = self.cr.owner[r as usize];
        if x == NONE {
            return;
        }
        let va = self.cr.va[x as usize];
        if va.home == H_FIXED {
            return;
        }
        if va.dirty && (self.cr.live_on(x) || self.cr.read_now(x)) {
            self.spill(x);
        }
        self.cr.va.index_mut(x as usize).reg = NOREG;
        self.cr.va.index_mut(x as usize).dirty = false;
        self.cr.set_owner(r, NONE);
    }

    // Prefer no store, then the value whose next use is farthest away.
    const fn cheapest(self: &Self, set: u64) u8 {
        let mut best = NOREG;
        let mut score: u64 = 0;
        let mut left = set;
        while left != 0 {
            let r = left.trailing_zeros() as u8;
            left &= left - 1;
            let x = self.cr.owner[r as usize];
            let stores = self.cr.va[x as usize].dirty && (self.cr.live_on(x) || self.cr.read_now(x));
            let cost = (!stores) as u64 << 32 | self.cr.lv.next[x as usize] as u64;
            if best == NOREG || cost > score {
                best = r;
                score = cost;
            }
        }
        return best;
    }

    // Store value `x`'s register to its home, giving it a stack slot first.
    fn spill(self: &mut Self, x: u32) {
        let va = self.cr.va[x as usize];
        if va.reg == NOREG || !va.dirty {
            return;
        }
        let t = self.cr.xty(x);
        let n = type_bytes(t, self.cr.ptr);
        if va.home == H_NONE {
            // A step takes the slot of the parameter it replaces (`step_slot`): the one of the two that ends
            // last frees it.
            let px = step_slot(self.cr.b(), &self.cr.lv, &self.cr.va, x);
            let off = if px != NONE {
                self.cr.shared.push(ast::pick(self.cr.lv.end[x as usize] >= self.cr.lv.end[px as usize], px, x));
                self.cr.va[px as usize].off as u32
            } else {
                self.cr.slot_alloc(n, n)
            };
            self.cr.va.index_mut(x as usize).home = H_SLOT;
            self.cr.va.index_mut(x as usize).off = off as i32;
        }
        let off = self.cr.va[x as usize].off;
        self.mem(mkind(t, false), false, va.reg, a::SP, off);
        self.cr.va.index_mut(x as usize).dirty = false;
    }

    // A temporary register of file `vreg` for the current instruction.
    fn tmp(self: &mut Self, vreg: bool) u8 {
        let r = self.alloc(vreg);
        self.cr.tmps |= bit(r);
        let mut k: usize = 0;
        while k < self.remat.len() {
            if (self.remat[k] & 0xFF) as u8 == r {
                let _ = self.remat.swap_remove(k);
            } else {
                k += 1;
            }
        }
        return r;
    }

    // A register for the result of value `v`: its fixed register when it has one, else the one the next
    // instruction reads it in (`next_reg`), else a free one.
    fn def(self: &mut Self, v: Value) u8 {
        let x = self.cr.vx(v);
        let va = self.cr.va[x as usize];
        if va.home == H_FIXED {
            self.cr.lock |= bit(va.reg);
            self.cr.va.index_mut(x as usize).clean = false;
            return va.reg;
        }
        let r = self.seg_take(x);
        if r != NOREG {
            self.cr.lock |= bit(r);
            return r;
        }
        let vr = is_v(self.cr.vt(v)) || in_vreg(self.cr.vt(v));
        // The callee of the indirect call next in its block, its only use: in a register no argument takes,
        // which the call branches through with no move.
        if !vr && self.callee_next(v) {
            let free = XSCR & ~(self.cr.held | self.cr.lock | self.cr.tmps | self.cr.fixed_busy);
            if free != 0 {
                let r = free.trailing_zeros() as u8;
                self.cr.bind(x, r);
                return r;
            }
        }
        let n = self.next_reg(v, 0);
        if n != NOREG && (self.cr.fixed_busy & bit(n)) != 0 {
            // A jump's parameter home (`jump_reg`): `v` holds it until the jump, which moves nothing; the
            // parameter keeps the register's ownership.
            self.cr.lock |= bit(n);
            let va = self.cr.va.index_mut(x as usize);
            va.reg = n;
            va.dirty = true;
            va.clean = false;
            return n;
        }
        if n != NOREG {
            self.cr.bind(x, n);
            return n;
        }
        let r2 = self.alloc(vr);
        self.cr.bind(x, r2);
        return r2;
    }

    // Whether value `v` is the callee of the indirect call right after it in its block, and nothing else
    // there reads it (`def`).
    const fn callee_next(self: &Self, v: Value) bool {
        if (v & (VPARAM | VFLAG)) != 0 || self.cr.lv.uses[v as usize] != 1 {
            return false;
        }
        let b = self.cr.b();
        let bk = b.blocks[self.cr.lv.def_blk[v as usize] as usize];
        if v + 1 >= bk.start + bk.len {
            return false;
        }
        let t = b.insts[v as usize + 1];
        return t.op == O_CALLIND && t.a == v;
    }

    // The register of the result part that the run of result stores before the `ret` of value `v`'s block
    // moves `v` into (`rstore`), when that store is `v`'s only use: `v` is there for it. NOREG else.
    const fn ret_part(self: &Self, v: Value) u8 {
        if (v & (VPARAM | VFLAG)) != 0 || self.cr.rstore.len() == 0 || self.cr.lv.uses[v as usize] != 1 {
            return NOREG;
        }
        let b = self.cr.b();
        let bk = b.blocks[self.cr.lv.def_blk[v as usize] as usize];
        let end = bk.start + bk.len - 1;
        if b.insts[end as usize].op != O_RET {
            return NOREG;
        }
        // The run, back from the `ret`: at most the block's instructions.
        let mut j = end;
        while j > v + 1 && self.cr.rstore[j as usize - 1] != 0 {
            j -= 1;
            if b.insts[j as usize].b == v {
                let pa = self.cr.self_lay.parts[(self.cr.self_lay.ret.p0 + self.cr.rstore[j as usize] - 1) as usize];
                return preg(pa);
            }
        }
        return NOREG;
    }

    // The register the instruction after instruction `v` in its block takes `v` in, when that is `v`'s
    // only use: a call's scalar register argument, or the result; or the result part a store before the
    // return moves it into (`ret_part`); so `v` is there for it. NOREG when not, or when a value or the
    // current instruction holds that register (but one in `free`).
    fn next_reg(self: &mut Self, v: Value, free: u64) u8 {
        if (v & (VPARAM | VFLAG)) != 0 {
            return NOREG;
        }
        // A result part the return takes it in.
        let rp = self.ret_part(v);
        if rp != NOREG {
            return if ((self.cr.held | self.cr.lock | self.cr.fixed_busy | self.cr.tmps) & ~free & bit(rp)) == 0 && ((XALLOC | valloc()) & bit(
                rp,
            )) != 0 {
                rp
            } else {
                NOREG
            };
        }
        let b = self.cr.b();
        let bk = b.blocks[self.cr.lv.def_blk[v as usize] as usize];
        let bits = type_bits(self.cr.vt(v), self.cr.ptr);
        // A scalar float takes a v register, and a vector one whole (`whole_vreg`).
        let vv = in_vreg(self.cr.vt(v));
        let fv = self.cr.vt(v) == T_F32 || self.cr.vt(v) == T_F64 || vv;
        // A comparison's 0 or 1 (`cset`), or a chain of them (`lv::FOLD_CCMP`), fills its register whatever its
        // width.
        let flag = b.insts[v as usize].op == O_ICMP || b.insts[v as usize].op == O_FCMP || self.cr.lv.conj[v as usize] != 0;
        // A zero extension of `v` alone that the block returns next extends it in the return's register.
        let ext = zext_returned(b, bk, v);
        // A result the block stores, then returns, is in the return's register for both.
        let st = store_returned(b, bk, v);
        if v + 1 >= bk.start + bk.len || self.cr.lv.uses[v as usize] != 1 + st as u32 || self.cr.lv.end[v as usize] != self.cr.pos || !is_int(
            self.cr.vt(v),
        ) && self.cr.vt(v) != T_PTR && !fv || bits < 32 && !flag && !ext || bits > 64 && !vv || self.cr.va[v as usize].home != H_NONE {
            return NOREG;
        }
        let t = b.insts[v as usize + 1 + ext as usize + st as usize];
        // A conversion of `v` alone that keeps its bits in its register (an extension in place, a truncation,
        // a cast between a pointer and an integer, a pointer's copy: `PTR_NONNULL`), whose result has a
        // register home: `v` is made in that home, taken now, and the conversion moves nothing.
        let w = v + 1;
        let keeps = t.op == O_ZEXT || t.op == O_SEXT || t.op == O_TRUNC || t.op == O_PTRTOINT || t.op == O_INTTOPTR || t.op == O_BITCAST || t.op == O_PTRADD && t.b == VNONE && t.c == 0;
        if !ext && !st && keeps && t.a == v && !fv && (is_int(t.ty) || t.ty == T_PTR) && type_bits(t.ty, self.cr.ptr) <= 64 && self.homed(
            w,
        ) {
            let wa = self.cr.va[w as usize];
            let r = if wa.home == H_FIXED {
                wa.reg
            } else if wa.home == H_NONE {
                self.seg_take(w)
            } else {
                NOREG
            };
            return ast::pick(r != NOREG && ((self.cr.lock | self.cr.tmps) & bit(r)) == 0, r, NOREG);
        }
        let mut r = NOREG;
        if t.op == O_RET {
            let rl = self.cr.self_lay.ret;
            if t.a == v + ext as u32 && rl.kind == ab::L_REG && rl.n == 1 && self.cr.self_lay.parts[rl.p0 as usize].v == fv && (!vv || self.cr.self_lay.whole_vreg(
                rl,
                self.cr.vt(v),
            )) {
                r = self.cr.self_lay.parts[rl.p0 as usize].reg + ast::pick(fv, V0, 0);
            }
        } else if t.op == O_CALL && self.intrinsic(t.a).len() == 0 || t.op == O_CALLIND && t.a != v {
            // Not `call_layout`: a call being compiled may define `v` (`relay_result`) and still read `lay`.
            let lay = &self.lays[self.lay_index(t)];
            let np = b.pool[t.b as usize];
            let nops = np + ((b.pool[t.b as usize + 2] & AGG) != 0) as u32;
            for k in 0..nops {
                if b.pool[(t.c + k) as usize] != v {
                    continue;
                }
                if r != NOREG || k == np || lay.locs[k as usize].kind != ab::L_REG || lay.locs[k as usize].n != 1 || (b.pool[(t.b + 3 + k) as usize] & AGG) != 0 {
                    return NOREG;
                }
                let pa = lay.parts[lay.locs[k as usize].p0 as usize];
                if pa.v != fv || vv && !lay.whole_vreg(lay.locs[k as usize], self.cr.vt(v)) {
                    return NOREG;
                }
                r = pa.reg + ast::pick(fv, V0, 0);
            }
        } else if t.op == O_JMP {
            // A later block's parameter takes its home here, at the first edge into it, so `v` is defined
            // there (`def_fwd` does the same).
            let tg = b.edge_target(t.a);
            if self.cr.lv.pos[tg as usize] != NONE && self.cr.lv.pos[tg as usize] > self.cr.pos {
                let tb = b.blocks[tg as usize];
                for q in 0..b.edge_nargs(t.a) {
                    if b.edge_arg(t.a, q) == v {
                        self.param_home(b.insts.len() as u32 + tb.param_start + q);
                    }
                }
            }
            return self.cr.jump_reg(b, t, v);
        }
        if r == NOREG || ((self.cr.held | self.cr.lock | self.cr.fixed_busy | self.cr.tmps) & ~free & bit(r)) != 0 || ((XALLOC | valloc()) & bit(
            r,
        )) == 0 {
            return NOREG;
        }
        return r;
    }

    // `def_step` of instruction `i` into the register the next instruction takes it in (`next_reg`) when a
    // value that dies at `i`, or a constant `i` reads (`remat`), holds that register: `i`'s one machine
    // instruction reads it before it writes. NOREG when not.
    fn take_dying(self: &mut Self, i: u32) u8 {
        let mut free: u64 = 0;
        for k in 0..self.cr.dying.len() {
            let x = self.cr.dying[k];
            let va = self.cr.va[x as usize];
            // A plan's register is free of the plan's values until the next one is made.
            if va.reg != NOREG && ((XALLOC | valloc()) & bit(va.reg)) != 0 && self.cr.owner[va.reg as usize] == x {
                free |= bit(va.reg);
            }
        }
        for k in 0..self.remat.len() {
            let r = self.remat[k] as u8;
            if (self.cr.tmps & bit(r)) != 0 && ((XALLOC | valloc()) & bit(r)) != 0 {
                free |= bit(r);
            }
        }
        if free == 0 || self.cr.va[i as usize].home != H_NONE || self.homed(i) {
            return NOREG;
        }
        let r = self.next_reg(i, free);
        if r == NOREG || (free & bit(r)) == 0 {
            return NOREG;
        }
        // `next_reg` may have bound `r` to the conversion's result that takes `i`'s bits (`seg_take`): the
        // dying value left the register then, and that result keeps it.
        if (self.cr.tmps & bit(r)) != 0 {
            self.cr.tmps &= ~bit(r);
        } else if self.cr.dies(self.cr.owner[r as usize]) {
            self.drop_reg(self.cr.owner[r as usize]);
        }
        self.cr.bind(i, r);
        return r;
    }

    // Value index `x`, which dies at the current instruction, gives up its register to the result. A
    // plan's register stays a home to its block's end (`lv::Live::bmask`).
    fn drop_reg(self: &mut Self, x: u32) {
        self.cr.va.index_mut(x as usize).reg = NOREG;
        self.cr.va.index_mut(x as usize).dirty = false;
    }

    // Whether register aggregate argument `v` (layout `loc`), at an address in a register that no value read
    // after the call's parallel move is (`late`), loads its parts in that move: each of 1, 2, 4 or 8 bytes
    // (a vector one of 4, 8 or 16). The register stays live until the move reads it.
    const fn parts_moved(self: &Self, v: Value, loc: ab::ALoc, late: &Vector<u32>) bool {
        let x = self.cr.vx(v);
        if loc.kind != ab::L_REG || self.cr.va[x as usize].reg == NOREG || self.cr.va[x as usize].reg >= V0 || self.frame_addr(
            v,
        ).0 {
            return false;
        }
        for q in 0..late.len() {
            if late[q] == x {
                return false;
            }
        }
        for q in 0..loc.n as u32 {
            let n = self.cr.lay.parts[(loc.p0 + q) as usize].size as u32;
            let ok = if self.cr.lay.parts[(loc.p0 + q) as usize].v {
                n == 4 || n == 8 || n == 16
            } else {
                n == 1 || n == 2 || n == 4 || n == 8
            };
            if !ok {
                return false;
            }
        }
        return true;
    }

    // A register for the result of value `v` that holds operand `a`'s bits (in `ra`), for an instruction
    // that only gives them another type: `ra` itself when `a` dies here and `v` takes no fixed home, else
    // a copy of it.
    fn def_from(self: &mut Self, v: Value, a: Value, ra: u8) u8 {
        if self.takes(v, a, ra) {
            return ra;
        }
        // `a` is read: the plan's register for `v` may be `ra`.
        self.stepping = true;
        let rd = self.def(v);
        self.move_reg(self.cr.vt(v), rd, ra);
        return rd;
    }

    // Whether value `v`, which takes no fixed home, takes register `ra` of its operand `a`: `ra` holds a
    // temporary, or `a`, which dies here (a value of the plan: in a register no other takes in the block).
    // Bound to it when so.
    fn takes(self: &mut Self, v: Value, a: Value, ra: u8) bool {
        let x = self.cr.vx(v);
        let xa = self.cr.vx(a);
        let t = self.cr.vt(v);
        let fixed = self.cr.va[x as usize].home == H_FIXED || self.homed(x);
        if fixed || ((XALLOC | valloc()) & bit(ra)) == 0 || (is_v(t) || is_vec(t)) != ra >= V0 {
            return false;
        }
        let own = self.cr.owner[ra as usize];
        let temp = own == NONE && (self.cr.tmps & bit(ra)) != 0;
        // A value of the plan gives its register when no other takes it in the block (`lv::Live::solo`).
        let dies = own == xa && self.cr.lv.uses[xa as usize] == 0 && self.cr.lv.end[xa as usize] == self.cr.pos && (!self.cr.lv.seg_val(
            xa,
        ) || (self.cr.lv.solo[self.cr.pos as usize] & bit(ra)) != 0);
        if !temp && !dies {
            return false;
        }
        if dies {
            self.drop_reg(xa);
        }
        self.cr.tmps &= ~bit(ra);
        self.cr.bind(x, ra);
        return true;
    }

    // `def` of instruction `i`, one machine instruction that reads its operands before it writes its
    // result: the fixed register of a parameter the back edge ending `i`'s block passes `i` to
    // (`Live::back_param`), when nothing in the block reads that parameter after `i` (a loop counter's
    // step, an accumulator), so the edge's move vanishes. The parameter's old value is dead from `i` on.
    // Only for an `i` that dies in its block with no register of the plan and does not live across a call
    // (the register may be caller-saved).
    fn def_step(self: &mut Self, i: u32) u8 {
        // The operands are read: the plan's register for `i` may be the one of an operand that ends here.
        self.stepping = true;
        let rd = self.take_dying(i);
        if rd != NOREG {
            return rd;
        }
        let px = self.step_param(i);
        if px == NONE {
            return self.def(i);
        }
        return self.step_into(i, px);
    }

    // The value index of the parameter `def_step` gives result `i` the register of, NONE for none.
    fn step_param(self: &mut Self, i: u32) u32 {
        let b = self.cr.b();
        let k = self.cr.lv.def_blk[i as usize];
        let bk = b.blocks[k as usize];
        let tm = b.insts[(bk.start + bk.len - 1) as usize];
        // Only a value that ends in its block, with no register of the plan.
        if self.cr.lv.end[i as usize] != self.cr.pos || self.cr.lv.pos[k as usize] != self.cr.pos || self.cr.va[i as usize].home != H_NONE || self.crosses_call(
            i,
        ) || self.cr.lv.seg_val(i) {
            return NONE;
        }
        let px = self.cr.lv.back_param(b, tm, i, self.cr.pos);
        if px == NONE || self.cr.va[px as usize].home != H_FIXED || self.cr.lv.end[px as usize] < self.cr.pos || self.cr.lv.reads_after(
            b,
            k,
            i,
            VPARAM | px - b.insts.len() as u32,
        ) {
            return NONE;
        }
        return px;
    }

    // Result `i` in the register of parameter `px` (`step_param`), as a temporary from here: a value the
    // plan puts there before the edge moves it out (`vacate_temp`), to its home when it has no other copy.
    fn step_into(self: &mut Self, i: u32, px: u32) u8 {
        let r = self.cr.va[px as usize].reg;
        self.cr.bind(i, r);
        return r;
    }

    // Whether the plan holds value index `x` in a register in the current block.
    const fn homed(self: &Self, x: u32) bool {
        return self.cr.lv.seg_val(x) && self.cr.lv.seg_of(x, self.cr.pos) != NONE;
    }

    // Plan the homes (`Live::plan`) over each value's request: none in memory or rematerialized; a callee-saved
    // register for a value a call that returns runs in the range of (v8..v15 keep only their low 8 bytes: no vector
    // asks); either for one that lives past its block or a block parameter (a flag: callee-saved only); none for the
    // others, which temporaries hold (an entry parameter that dies in the entry block stays in the register it arrives
    // in). A vector of 16 bytes that lives past its block or is a block parameter, which no call that returns runs in
    // the range of and no instruction reads or writes in memory (`vec_homes`: a loop's accumulator, a value splat
    // before the loop), asks a caller-saved v register, else one of v8..v15, whose low 8 bytes, all a caller keeps,
    // the prologue saves. x19..x28 and v8..v15; six of x9..x15 and twelve of v16..v29, the others left to
    // temporaries.
    fn plan_homes(self: &mut Self) {
        let b = self.cr.b();
        let n = self.cr.lv.end.len();
        let ni = b.insts.len();
        let nv = ni + b.params.len();
        self.cr.lv.loop_consts(b, &mut self.lconst);
        // A loop's product, division or multiply-add, which takes no immediate, keeps its constant in a
        // register (`regc`) instead of building it at each use.
        fill(&mut self.regc, ni, false);
        for k in 0..b.blocks.len() {
            if self.cr.lv.inner[k] == NONE || self.cr.lv.pos[k] == NONE {
                continue;
            }
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op == O_MUL || t.op >= O_SDIV && t.op <= O_UREM || t.op == O_MULHU || t.op == O_MULHS {
                    if (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE {
                        self.regc[t.a as usize] = true;
                    }
                    if (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE {
                        self.regc[t.b as usize] = true;
                    }
                }
            }
        }
        // An integer that one instruction builds stays rematerialized but for `regc`; one of three or more
        // instructions that several blocks read is kept in a register too, loop or not.
        for x in 0..ni {
            let t = b.insts[x];
            if t.op != O_ICONST {
                continue;
            }
            let n = self.imm_insts(t.b as u64 << 32 | t.a as u64, type_bytes(t.ty, self.cr.ptr) == 8);
            if n < 2 {
                self.lconst[x] = self.lconst[x] && self.regc[x];
            } else if n >= 3 && self.cr.lv.uses[x] >= 2 && self.cr.lv.def_blk[x] != NONE && self.cr.lv.pos[self.cr.lv.def_blk[x] as usize] != NONE && self.cr.lv.end[x] > self.cr.lv.pos[self.cr.lv.def_blk[x] as usize] {
                self.lconst[x] = true;
            }
        }
        self.vec_homes();
        // A body that calls nothing that returns (no instruction `clobbers` but one before a trap, no
        // thread-local address's getter) and runs no system operation or variadic access: its homes may
        // take x0..x8; x2..x8 when every call saves the homes around it (`rarec`), as a call's result
        // arrives in x0 and x1, where a home saved around it (`save_scratch`) would come back, or calls a
        // getter, which keeps x1..x15 (`sym_addr`). A call right before the return of its result, a sibling
        // call's shape, comes back to no code of the body (`call_tail_shape`; one that stays a call makes
        // the shrink try fail).
        let mut leaf = true;
        let mut rare = true;
        let mut masked = false;
        let tail = unsafe (*self.pkg).tail;
        for x in 0..ni {
            let t = b.insts[x];
            let calls = self.cret[x];
            let other = t.op == O_SYS || t.op == O_VASTART || t.op == O_VAARG;
            let getter = t.op == O_SYMADDR && !self.remat_inst(x as u32);
            leaf = leaf && !calls && !other && !getter;
            rare = rare && !(calls && !self.rarec[x] && !(tail && self.cr.call_tail_shape(x as u32, t))) && !other;
            masked = masked || Gen::masked_gp(b, t);
        }
        self.scr = if leaf {
            XSCR_LEAF
        } else if rare {
            XSCR_RARE
        } else {
            XSCR
        };
        self.want.truncate(0);
        for x in 0..n {
            let t = self.cr.xty(x as u32);
            let d = self.cr.lv.def_blk[x];
            let mut w: u8 = 0;
            if in_vreg(t) && x < nv && !self.vmem[x] && d != NONE && self.cr.lv.pos[d as usize] != NONE && (self.cr.lv.end[x] > self.cr.lv.pos[d as usize] || x >= ni && d != 0) && !self.crosses_call(
                x as u32,
            ) {
                w = lv::WANT_SCRATCH | lv::WANT_CALLEE | lv::WANT_V;
            }
            if !in_mem(t) && d != NONE && self.cr.lv.pos[d as usize] != NONE && !(x < ni && self.remat_inst(x as u32) && !self.lconst[x]) {
                // A caller-saved register holds a value only in the blocks where no call runs while it lives
                // (`lv::Live::calm`): a value that lives across a call asks for both classes too.
                if x >= nv && self.cr.lv.end[x] > self.cr.lv.pos[d as usize] {
                    w = lv::WANT_CALLEE;
                } else if x < nv && self.crosses_call(x as u32) || self.cr.lv.end[x] > self.cr.lv.pos[d as usize] || x >= ni && x < nv && d != 0 {
                    w = lv::WANT_CALLEE | lv::WANT_SCRATCH;
                }
                if is_v(t) {
                    w |= lv::WANT_V;
                }
                // A constant a loop keeps in a register is rebuilt elsewhere: no segment.
                if x < ni && self.remat_inst(x as u32) {
                    w |= lv::WANT_WHOLE;
                }
            }
            // Shrink-wrapped, the warm code saves no callee-saved register (the plan gives one in the framed
            // blocks alone): a value that asks for one asks for a scratch one too.
            if self.shrink && (w & lv::WANT_CALLEE) != 0 {
                w |= lv::WANT_SCRATCH;
            }
            self.want.push(w);
        }
        // A value that dies in its block as an edge's argument asks too: in the register of the parameter
        // the edge passes it to, the edge moves nothing.
        for p in 0..self.cr.lv.order.len() {
            let k = self.cr.lv.order[p];
            let bk = b.blocks[k as usize];
            let t = b.insts[(bk.start + bk.len - 1) as usize];
            for e in 0..edge_count(t) {
                let ed = edge_of(b, t, e);
                for j in 0..b.edge_nargs(ed) {
                    let av = b.edge_arg(ed, j);
                    if av == VNONE || (av & VFLAG) != 0 {
                        continue;
                    }
                    let a = self.cr.vx(av);
                    if self.want[a as usize] != 0 || self.cr.lv.def_blk[a as usize] != k {
                        continue;
                    }
                    let ty = self.cr.xty(a);
                    if in_mem(ty) || a as usize < ni && (self.cr.lv.pfold[a as usize] || self.remat_inst(a)) {
                        continue;
                    }
                    let mut w = lv::WANT_CALLEE | lv::WANT_SCRATCH;
                    if is_v(ty) {
                        w |= lv::WANT_V;
                    }
                    self.want[a as usize] = w;
                }
            }
        }
        // An aggregate parameter whose memory is the body's (its parts arrive in registers or on the stack;
        // a result no pointer of the caller's holds) is that memory's address, which each use computes.
        let e0 = b.blocks[0].param_start as usize;
        let sn = b.pool[b.sig as usize] as usize;
        for k in 0..sn {
            let kd = self.cr.self_lay.locs[k].kind;
            if (b.pool[b.sig as usize + 3 + k] & AGG) != 0 && kd != ab::L_REF_REG && kd != ab::L_REF_STACK {
                self.want[ni + e0 + k] = 0;
            }
        }
        if (b.pool[b.sig as usize + 2] & AGG) != 0 && self.cr.self_lay.ret.kind != ab::L_SRET {
            self.want[ni + e0 + sn] = 0;
        }
        // The value the one entry into a loop passes a header parameter that asks for a home (`Live::
        // entry_partner`), when that edge is its one use and it asked for none, asks for the parameter's: it
        // shares that register, made there with no move, and a preheader of more such values than temporaries
        // spills none. Not a conversion that keeps its operand's bits, which takes that register (`def_over`).
        for x in ni..nv {
            if (self.want[x] & (lv::WANT_CALLEE | lv::WANT_SCRATCH)) == 0 {
                continue;
            }
            let y = self.cr.lv.entry_partner(b, x as u32);
            if y == NONE || y as usize >= ni || self.cr.lv.count[y as usize] != 1 || lv::free_conv(
                b.insts[y as usize].op,
            ) || self.want[y as usize] != 0 || self.vmem[y as usize] || self.remat_inst(y) && !self.lconst[y as usize] || self.crosses_call(
                y,
            ) {
                continue;
            }
            self.want[y as usize] = self.want[x];
        }
        // Six of x0..x15 stay for temporaries in a leaf (no call's arguments, no masked vector access),
        // ten of them else.
        let xs: u32 = ast::pick(self.scr != XSCR && !masked, 10, 6);
        // Twelve scratch homes of v16..v29 (the others, v30, v31 and v0..v7 stay for temporaries) and eight
        // callee-saved ones, v8..v15, twenty in all.
        let (xc, vc, vs) = (10u32, 8u32, 12u32);
        // Per block, the caller-saved registers its instructions' most (`need`) leaves homes (`lv::Live::scap`),
        // its first and last call that writes them (`cpre`; `lv::Live::cfirst`, `clast`), and its first and
        // last instruction that writes an argument register no home there survives (`lv::Live::wfirst`,
        // `wlast`): those that make a body no leaf, but a call saved around (`rarec`).
        self.cr.lv.scap.truncate(0);
        self.cr.lv.cfirst.truncate(0);
        self.cr.lv.rcall.truncate(0);
        self.cr.lv.rat.truncate(0);
        self.cr.lv.clast.truncate(0);
        self.cr.lv.wfirst.truncate(0);
        self.cr.lv.wlast.truncate(0);
        for p in 0..self.cr.lv.order.len() {
            let bk = b.blocks[self.cr.lv.order[p] as usize];
            let mut bn: u32 = 4;
            let mut cf = NONE;
            let mut cl = NONE;
            let mut wf = NONE;
            let mut wl = NONE;
            self.cr.lv.rat.push(self.cr.lv.rcall.len() as u32);
            for i in bk.start..bk.start + bk.len {
                bn = bn.max(self.need(i));
                if self.rarec[i as usize] {
                    self.cr.lv.rcall.push(i);
                }
                if self.cpre[i as usize + 1] != self.cpre[i as usize] {
                    cf = ast::pick(cf == NONE, i, cf);
                    cl = i;
                }
                if self.wide(i) {
                    wf = ast::pick(wf == NONE, i, wf);
                    wl = i;
                }
            }
            self.cr.lv.scap.push(XALLOC.count_ones() as u32 - bn.min(XALLOC.count_ones() as u32));
            self.cr.lv.cfirst.push(cf);
            self.cr.lv.clast.push(cl);
            self.cr.lv.wfirst.push(wf);
            self.cr.lv.wlast.push(wl);
        }
        self.cr.lv.rat.push(self.cr.lv.rcall.len() as u32);
        // The calls before each instruction that write the caller-saved homes (`cpre`), and the
        // instructions that write the argument registers (as `wfirst`).
        self.cr.lv.ccount.truncate(0);
        self.cr.lv.ccount.extend_copy(&self.cpre);
        fill(&mut self.cr.lv.wcount, ni + 1, 0);
        for i in 0..ni {
            self.cr.lv.wcount[i + 1] = self.cr.lv.wcount[i] + self.wide(i as u32) as u32;
        }
        // An intrinsic whose template writes its result over a vector argument in the register both arrive
        // in: the plan may give them one register (`Live::cover`), which `call` renames the template's to.
        // A call reads its arguments before it returns: its result may take the register of any.
        fill(&mut self.cr.lv.cover, ni, NONE);
        for i in 0..ni {
            let t = b.insts[i];
            if t.op == O_CALL && self.intrinsic(t.a).len() != 0 {
                self.cr.lv.cover[i] = self.call_over(t);
            } else if t.op == O_CALL || t.op == O_CALLIND {
                self.cr.lv.cover[i] = lv::COVER_ALL;
            }
        }
        // A scalar the body returns from a register: the plan gives it that register when it can.
        fill(&mut self.cr.lv.rhint, n, lv::REG_NONE);
        let rl = self.cr.self_lay.ret;
        if rl.kind == ab::L_REG && rl.n == 1 {
            let pa = self.cr.self_lay.parts[rl.p0 as usize];
            for k in 0..b.blocks.len() {
                let t = term(b, k as u32);
                if self.cr.lv.pos[k] == NONE || t.op != O_RET || t.a == VNONE || (t.a & VFLAG) != 0 {
                    continue;
                }
                let ty = self.cr.vt(t.a);
                if !in_mem(ty) && is_v(ty) == pa.v {
                    self.cr.lv.rhint[self.cr.vx(t.a) as usize] = preg(pa);
                }
            }
        }
        // The registers each parameter of the signature arrives in, and the result pointer's.
        let np = b.pool[b.sig as usize];
        self.arrm.truncate(0);
        fill(&mut self.cr.lv.part_in, n, lv::REG_NONE);
        self.cr.lv.part_quiet = 0;
        self.cr.lv.quiet_out = 0;
        let mut quiet: u64 = 0;
        for k in 0..np {
            let loc = self.cr.self_lay.locs[k as usize];
            let x = ni as u32 + b.blocks[0].param_start + k;
            // A scalar float arrives in a v register.
            let fl = loc.kind == ab::L_REG && loc.n == 1 && self.cr.self_lay.parts[loc.p0 as usize].v && !in_mem(
                self.cr.xty(x),
            );
            let m = if fl {
                bit(preg(self.cr.self_lay.parts[loc.p0 as usize]))
            } else {
                self.arrives(k)
            };
            self.arrm.push(m);
            if k < 64 && m != 0 && (m & m - 1) == 0 && self.quiet_param(x) {
                quiet |= 1u64 << k as u64;
            }
            if k < 64 && m != 0 && (m & m - 1) == 0 && self.quiet_warm(x) {
                self.cr.lv.quiet_out |= 1u64 << k as u64;
            }
            // The loads that take an aggregate's part registers (`parts_taken`, which the entry decides
            // the same way): each is in its part's register when it is made.
            let mark = self.taken.len();
            if (b.pool[(b.sig + 3 + k) as usize] & AGG) != 0 && loc.kind == ab::L_REG && place::parts_taken(
                b,
                &self.cr.lv,
                &self.cr.self_lay,
                self.cr.ptr,
                Gen::clobbers,
                x,
                loc,
                &mut self.taken,
                &mut self.cr.uses,
            ) {
                for q in mark..self.taken.len() {
                    let i = self.taken[q] as u32;
                    let part = (self.taken[q] >> 32) as u32;
                    if (part & place::SPAN) != 0 {
                        continue;
                    }
                    let r = preg(self.cr.self_lay.parts[(loc.p0 + part) as usize]);
                    self.cr.lv.part_in[i as usize] = r;
                    if self.quiet_param(i) {
                        self.cr.lv.part_quiet |= bit(r);
                    }
                }
            }
            self.taken.truncate(mark);
        }
        if (b.pool[b.sig as usize + 2] & AGG) != 0 && self.cr.self_lay.ret.kind == ab::L_SRET {
            self.arrm.push(bit(8));
        }
        let sets = lv::Sets {
            xc: XFIX,
            xs: self.scr,
            xw: ast::pick(self.scr == XSCR, XSCR_RARE & ~XSCR, 0u64),
            vc: vfix(),
            vs: vscr(),
            xa: (0xFFu64 | 0xFFu64 << 32) & ~self.scr & ~ast::pick(self.scr == XSCR, XSCR_RARE, 0u64),
            vu: 0,
            first: 0,
            pair: PAIRS,
        };
        self.cr.lv.assign(
            b,
            &self.want,
            lv::Caps { xc: xc, xs: xs, xj: 16, vc: vc, vs: vs, vj: vc + vs, vu: 0 },
            sets,
            &self.arrm,
            quiet,
        );
        // The callee-saved registers the plan holds: shrink-wrapped, in the framed blocks alone.
        for s in 0..self.cr.lv.seg_r.len() {
            let m = bit(self.cr.lv.seg_r[s]) & (XFIX | vfix());
            self.csr |= m;
            assert(
                !self.shrink || m == 0 || self.cr.lv.seg_framed(s as u32),
                "a64gen: a callee-saved home in a block without the frame",
            );
        }
        for x in 0..ni {
            if self.lconst[x] && self.cr.lv.seg_val(x as u32) {
                self.cr.va.index_mut(x).home = H_NONE;
            }
        }
    }

    // `vmem`: per value, whether it is a vector some instruction defines or reads in memory: any but a
    // vector load, a lane-wise operation with a Neon form (its operands too), a bitcast between register
    // vectors, a store of it, and an edge argument (a return reads its vector in memory).
    fn vec_homes(self: &mut Self) {
        let b = self.cr.b();
        let ni = b.insts.len();
        self.vmem.truncate(0);
        self.vmem.resize_default(self.cr.lv.end.len());
        // Only a vector is read or defined in memory.
        if !lv::has_vectors(b) {
            return;
        }
        for i in 0..ni {
            let t = b.insts[i];
            let mut un = false;
            let reg_op = is_vec(t.ty) && (t.op >= O_ADD && t.op <= O_NOT || t.op >= O_FADD && t.op <= O_FNEG || t.op == O_FSQRT) && neon_of_op(
                t.op,
                lane_type(t.ty),
                &mut un,
            ) != NONE || (t.op == O_SPLAT || t.op == O_VSEL || t.op == O_VUNZIP || t.op == O_VZIPLO || t.op == O_VZIPHI || t.op == O_WCONST || t.op == O_VINSERT || t.op == O_VSUMW || t.op == O_VMULW) && in_vreg(
                t.ty,
            ) || self.dot_reg(t) || (t.op == O_VCMP || t.op == O_VEXTRACT) && in_vreg(self.cr.vt(t.a)) || t.op == O_VOP && self.vop_reg(
                t,
            ) || self.conv_reg(t) || (t.op == O_LSHR || t.op == O_ASHR || t.op == O_MULHS || t.op == O_MULHU) && is_vec(
                t.ty,
            ) && in_vreg(t.ty) || t.op == O_BITCAST && in_vreg(t.ty) && in_vreg(self.cr.vt(t.a));
            // An intrinsic's template reads its arguments and writes its result in v registers when the call
            // passes them whole there (`call` renames them in place).
            let intr = t.op == O_CALL && self.intrinsic(t.a).len() != 0;
            if intr {
                self.call_layout(t);
            }
            let ret_reg = intr && self.cr.lay.whole_vreg(self.cr.lay.ret, t.ty);
            if is_vec(t.ty) && !reg_op && t.op != O_LOAD && !ret_reg {
                self.vmem[i] = true;
            }
            if t.op == O_RET && t.a != VNONE && is_vec(self.cr.vt(t.a)) && !self.cr.self_lay.whole_vreg(
                self.cr.self_lay.ret,
                self.cr.vt(t.a),
            ) {
                // A returned vector no one register takes is read in memory.
                self.vmem[self.cr.vx(t.a) as usize] = true;
            }
            if reg_op || is_terminator(t.op) || lv::lane0_op(b, &self.cr.lv.pfold, t) {
                continue;
            }
            // A call takes a vector argument it passes whole in a register from that register, an intrinsic's
            // template too.
            let call = t.op == O_CALL || t.op == O_CALLIND;
            if call && !intr {
                self.call_layout(t);
            }
            lv::each_use(b, t, &mut self.cr.uses);
            for k in 0..self.cr.uses.len() {
                let u = self.cr.uses[k];
                if t.op == O_STORE && u == t.b || call && self.cr.whole_arg(t, u) {
                    continue;
                }
                let x = self.cr.vx(u);
                if x != NONE && is_vec(self.cr.xty(x)) {
                    self.vmem[x as usize] = true;
                }
            }
        }
    }

    // Whether `vop` `t` computes in v registers (`vlanes`' register forms, a bitcast, a shift by a scalar):
    // its vector operands and result need no memory.
    const fn vop_reg(self: &Self, t: Inst) bool {
        let code = (t.aux & VOP_CODE) as u32;
        if lv::lane_perm(self.cr.b(), t) != 0 || lv::lane_slide(self.cr.b(), t) != 0 {
            return in_vreg(t.ty);
        }
        if self.tbl_shuffle(t) || self.tbl_swizzle(t) {
            return true;
        }
        if t.b == 0 || t.c != VNONE {
            return false;
        }
        let t0 = self.cr.vt(self.cr.b().pool[t.a as usize]);
        if code == core::OP_SHL_SCALAR || code == core::OP_SHR_SCALAR {
            return in_vreg(t.ty) && t0 == t.ty;
        }
        if code < core::OP_SIMD || code >= core::OP_CMP_LANES {
            return false;
        }
        let c = (code - core::OP_SIMD) as u8;
        let rule = core::simd_op(c).rule;
        if rule == core::SR_BITCAST {
            return in_vreg(t.ty) && in_vreg(t0) && type_bytes(t.ty, 8) == type_bytes(t0, 8);
        }
        if rule == core::SR_HALF {
            return type_bytes(t0, 8) == 16 && type_bytes(t.ty, 8) == 8;
        }
        if c == core::SIMD_GATHER_UNCHECKED {
            return Gen::gather_reg(self.cr.b(), t);
        }
        if c == core::SIMD_LOAD_MASKED_PTR || c == core::SIMD_STORE_MASKED_PTR {
            return Gen::masked_reg(self.cr.b(), t);
        }
        if c == core::SIMD_ABS_DIFF {
            return in_vreg(t.ty) && in_vreg(t0) && type_bytes(lane_type(t0), 8) < 8;
        }
        if c == core::SIMD_POPCNT || c == core::SIMD_CLZ || c == core::SIMD_BSWAP {
            return in_vreg(t.ty) && t0 == t.ty && bits_in_reg(c, type_bytes(lane_type(t0), 8));
        }
        if rule == core::SR_CHOOSE {
            return in_vreg(t.ty) && lanes(t.ty) >= 2;
        }
        if rule == core::SR_REDUCE {
            return reduce_in_reg(c, t0, t.ty);
        }
        let lt = lane_type(t0);
        if rule == core::SR_MASK {
            let fl = is_float(lt);
            let test = c >= core::SIMD_CMP_EQ && c <= core::SIMD_CMP_GE || fl && (c == core::SIMD_IS_NAN || c == core::SIMD_IS_INF || c == core::SIMD_IS_FINITE || c == core::SIMD_IS_SIGN_NEG);
            return test && in_vreg(t0) && lanes(t0) >= 2;
        }
        let mut un = false;
        let mut fma = false;
        return rule == core::SR_VEC && in_vreg(t.ty) && neon_of_simd(
            c,
            lt,
            (t.aux & VOP_SIGNED) != 0,
            (t.aux & VOP_NUM) != 0,
            &mut un,
            &mut fma,
        ) != NONE;
    }

    // Whether a call that returns (`clobbers`) runs while value index `x` (an instruction's or a
    // parameter's) lives: after its definition and before its last use in its own block, or in a block
    // of its range after its own.
    const fn crosses_call(self: &Self, x: u32) bool {
        let b = self.cr.b();
        let ni = b.insts.len() as u32;
        let d = self.cr.lv.def_blk[x as usize];
        let dp = self.cr.lv.pos[d as usize];
        let e = self.cr.lv.end[x as usize];
        let bk = b.blocks[d as usize];
        let from = if x < ni {
            x + 1
        } else {
            bk.start
        };
        if e <= dp {
            return self.cpre[self.cr.lv.last[x as usize] as usize] > self.cpre[from as usize];
        }
        // In its last block, up to its last use when its range ends there (`last_read`).
        let l = self.cr.lv.last_read(b, x);
        let tail = if l != NONE {
            self.cpre[l as usize] > self.cpre[b.blocks[self.cr.lv.order[e as usize] as usize].start as usize]
        } else {
            self.cpos[e as usize + 1] > self.cpos[e as usize]
        };
        return self.cpre[(bk.start + bk.len) as usize] > self.cpre[from as usize] || self.cpos[e as usize] > self.cpos[dp as usize + 1] || tail;
    }

    // Whether instruction `i` is in a rare block (`Live::rare`): when it calls, the scratch homes that live past
    // it are saved around it (`save_scratch`), so it counts as no call for the homes.
    const fn rare(self: &Self, i: u32) bool {
        return self.cr.lv.rare[self.cr.lv.def_blk[i as usize] as usize];
    }

    // Whether instruction `i` writes an argument register no home there survives: a call that returns,
    // but one saved around (`rarec`), a system operation, a variadic access, a thread-local getter.
    const fn wide(self: &Self, i: u32) bool {
        let t = self.cr.b().insts[i as usize];
        return self.cret[i as usize] && !self.rarec[i as usize] || t.op == O_SYS || t.op == O_VASTART || t.op == O_VAARG || t.op == O_SYMADDR && !self.remat_inst(
            i,
        );
    }

    // Before instruction `i` of a rare block that calls and returns: the scratch homes whose values live
    // past it, and the 16-byte vectors in v8..v15 that do (`kept_low`) (`csave`, the x registers first),
    // into one run of stack bytes at `csoff`, two registers of a file per `stp`. Not a value its range
    // alone keeps (`Live::dead_past`). Before another call that writes the caller-saved homes (`cpre`):
    // the homes the plan holds across calls (`Live::seg_past`) whose values live past it. The count saved.
    fn save_scratch(self: &mut Self, i: u32) usize {
        let all = self.rarec[i as usize];
        if !all && (self.cpre[i as usize + 1] == self.cpre[i as usize] || self.cr.lv.seg_past.len() == 0) {
            return 0;
        }
        let mut m = self.cr.held & self.cr.fixed_busy & (XSCR_LEAF | vscr() | ast::pick(all, vfix(), 0u64));
        let mut nx: u32 = 0;
        // Each step clears one register's bit: at most 64 steps.
        while m != 0 {
            let r = m.trailing_zeros() as u8;
            m &= m - 1;
            let x = self.cr.owner[r as usize];
            if self.kept_low(r, x) {
                continue;
            }
            let lives = if all {
                self.cr.live_on(x) && !self.cr.lv.dead_past(self.cr.b(), x, i)
            } else {
                self.cr.lv.seg_past[x as usize] && self.cr.seg_lives_past(x, i)
            };
            if lives {
                self.csave.push(r);
                self.csown.push(x);
                nx += (r < V0) as u32;
            }
        }
        let n = self.csave.len();
        if n == 0 {
            return 0;
        }
        let nv = n as u32 - nx;
        // The v registers start at the next 16 bytes.
        self.cssize = if nv == 0 {
            8 * nx
        } else {
            (8 * nx + 15 & ~15u32) + 16 * nv
        };
        self.csoff = self.cr.slot_alloc(self.cssize, ast::pick(nv == 0, 8u32, 16u32));
        self.scratch_run(false, nx);
        return n;
    }

    // Whether callee home `r` (one of v8..v15) holds value index `x` whole for a callee: in its low 8 bytes, all
    // AAPCS64 keeps. A 16-byte vector there is saved around a rare block's call (`save_scratch`).
    const fn kept_low(self: &Self, r: u8, x: u32) bool {
        return (bit(r) & vfix()) != 0 && type_bytes(self.cr.xty(x), self.cr.ptr) <= 8;
    }

    // Store (or `load`) the registers of `csave`, the first `nx` of them x registers, in their run at
    // `csoff`: from the stack pointer when every pair's offset fits its 7 bits, else from x17 set to the
    // run's start. A load leaves out a register that no longer holds its value (`scratch_gone`).
    fn scratch_run(self: &mut Self, load: bool, nx: u32) {
        let n = self.csave.len() as u32;
        let vat = 8 * nx as i64 + 15 & ~15i64;
        let near = (self.csoff + 8 * nx as i64) / 8 <= 64 && (self.csoff + vat + 16 * (n - nx) as i64) / 16 <= 64;
        let mut base = a::SP;
        let mut d = self.csoff;
        if !near && n > 1 {
            self.add_off(a::IP1 as u8, a::SP, self.csoff);
            base = a::IP1;
            d = 0;
        }
        self.frame_use(a::SP);
        let mut k: u32 = 0;
        // Each step takes one register or two: at most the registers saved.
        while k < n {
            let r = self.csave[k as usize];
            let v = k >= nx;
            let m = ast::pick(v, a::M_VQ, a::M_X);
            let off = if v {
                d + vat + 16 * (k - nx) as i64
            } else {
                d + 8 * k as i64
            };
            if load && self.scratch_gone(k) {
                k += 1;
                continue;
            }
            let two = k + 1 < n && k + 1 >= nx == v;
            if two && !(load && self.scratch_gone(k + 1)) {
                self.emit(a::ldstp(m, load, 2, r as u32 & 31, self.csave[k as usize + 1] as u32 & 31, base, off as i32));
                k += 2;
            } else {
                self.mem(m, load, r, base, off);
                k += 1;
            }
        }
    }

    // Whether register `csave[k]` no longer holds the value saved from it after the current instruction:
    // the value's segment ended there and the result may hold the register, or the result is there while
    // the parameter keeps the register's ownership (`jump_reg`).
    const fn scratch_gone(self: &Self, k: u32) bool {
        let r = self.csave[k as usize];
        return self.cr.owner[r as usize] != self.csown[k as usize] || self.cr.va[self.cur as usize].reg == r;
    }

    // After the instruction `save_scratch` saved `n` registers around: those registers back.
    fn restore_scratch(self: &mut Self, n: usize) {
        if n == 0 {
            return;
        }
        let mut nx: u32 = 0;
        for k in 0..n {
            nx += (self.csave[k] < V0) as u32;
        }
        self.scratch_run(true, nx);
        self.cr.free_slots.push(self.cssize as u64 << 32 | (self.csoff as u32) as u64);
        self.csave.truncate(0);
        self.csown.truncate(0);
    }

    // Whether instruction `i`, a rare block's call right after one whose saved registers are not back yet,
    // keeps them saved: it reads none of their values, and every scratch home whose value lives past it is
    // among them with that value. The restore then waits for `i`'s end.
    fn keeps_saved(self: &mut Self, i: u32) bool {
        if !self.rarec[i as usize] {
            return false;
        }
        let us = self.cr.lv.uses_of(i);
        for q in 0..us.len() {
            let x = self.cr.vx(us[q]);
            for k in 0..self.csown.len() {
                if self.csown[k] == x {
                    return false;
                }
            }
        }
        let mut m = self.cr.held & self.cr.fixed_busy & (XSCR_LEAF | vscr() | vfix());
        // Each step clears one register's bit: at most 64 steps.
        while m != 0 {
            let r = m.trailing_zeros() as u8;
            m &= m - 1;
            let x = self.cr.owner[r as usize];
            if !self.kept_low(r, x) && self.cr.live_on(x) && !self.cr.lv.dead_past(self.cr.b(), x, i) {
                let mut found = false;
                for k in 0..self.csave.len() {
                    found = found || self.csave[k] == r && self.csown[k] == x;
                }
                if !found {
                    return false;
                }
            }
        }
        return true;
    }

    // `cpre` and `cpos`: the calls that return to a use (`clobbers`, not `dead_end`)
    // before each instruction index, and the blocks holding one before each layout position.
    // `hform`, with FEAT_FP16 (`Package.half`): an `fadd`, `fsub`, `fmul` or `fdiv` of two f32 values that
    // `O_HTOF`s give, whose one use is an `O_FTOH`, computes in binary16, and so does that `O_FTOH` (a move
    // out of the H register) and each such `O_HTOF` whose every use is such an operation (a move into the H
    // register): the same result, which binary16 rounds once either way. Each round unmarks the operations
    // with an operand that keeps its f32 form, at most one round per instruction.
    fn half_forms(self: &mut Self) {
        let b = self.cr.b();
        let ni = b.insts.len();
        self.hform.truncate(0);
        self.hform.resize_default(ni);
        if self.cpu().half != HALF_ARITH {
            return;
        }
        // Each value's uses: `Live::folds`' counts.
        let nuse = &self.cr.lv.count;
        let mut ops = Vector::<u32>::new();
        for i in 0..ni {
            let t = b.insts[i];
            if t.op == O_FTOH && (t.a & (VPARAM | VFLAG)) == 0 {
                let u = b.insts[t.a as usize];
                if u.op >= O_FADD && u.op <= O_FDIV && u.ty == T_F32 && half_conv_of(b, u.a) && half_conv_of(b, u.b) {
                    ops.push(i as u32);
                }
            }
        }
        for q in 0..ops.len() {
            let r = b.insts[ops[q] as usize].a as usize;
            if nuse[r] == 1 {
                self.hform[r] = true;
                self.hform[ops[q] as usize] = true;
            }
        }
        let mut uses = Vector::<u32>::new();
        for _ in 0..ni + 1 {
            // Each conversion is binary16 when the marked operations are all its uses.
            uses.truncate(0);
            uses.resize_default(ni);
            for q in 0..ops.len() {
                let r = b.insts[ops[q] as usize].a as usize;
                if self.hform[r] {
                    uses[b.insts[r].a as usize] += 1;
                    uses[b.insts[r].b as usize] += 1;
                }
            }
            for i in 0..ni {
                if b.insts[i].op == O_HTOF {
                    self.hform[i] = uses[i] != 0 && uses[i] == nuse[i];
                }
            }
            let mut changed = false;
            for q in 0..ops.len() {
                let r = b.insts[ops[q] as usize].a as usize;
                let u = b.insts[r];
                if self.hform[r] && !(self.hform[u.a as usize] && self.hform[u.b as usize]) {
                    self.hform[r] = false;
                    self.hform[ops[q] as usize] = false;
                    changed = true;
                }
            }
            if !changed {
                return;
            }
        }
        assert(false, "a64gen: the binary16 forms do not settle");
    }

    fn call_tables(self: &mut Self) {
        let b = self.cr.b();
        let ni = b.insts.len();
        fill(&mut self.cpre, ni + 1, 0);
        fill(&mut self.hpre, ni + 1, 0);
        self.rarec.truncate(0);
        self.rarec.resize_default(ni);
        fill(&mut self.cret, ni, false);
        place::tick_calls(b, &self.cr.lv, self.tks.0, self.tks.1, &mut self.tick);
        for i in 0..ni {
            // A tick call a thunk takes writes no home (`tick_call`).
            if self.tick[i] != 0 {
                continue;
            }
            // An intrinsic's template writes x0, x1 and v0 to v4 and its arguments' registers: no
            // scratch home.
            let t = b.insts[i];
            let cl = Gen::clobbers(b, t);
            self.hpre[i + 1] = (cl || t.op == O_PANIC || t.op == O_SYS || t.op == O_VASTART || t.op == O_VAARG || t.op == O_SYMADDR && !self.remat_inst(
                i as u32,
            )) as u32;
            if !cl {
                continue;
            }
            let intr = t.op == O_CALL && self.intrinsic(t.a).len() != 0;
            // A sibling call does not come back: the body around it may be a leaf.
            let c = !lv::dead_end(unsafe &*self.pkg, b, &self.cr.lv, i, &mut self.cr.uses) && !(t.op == O_CALL && !intr && self.sib_shape(
                i as u32,
                t,
            )) && !self.cr.mem_tail(i as u32, t);
            self.cret[i] = c;
            if c && self.rare(i as u32) {
                self.rarec[i] = true;
            } else if c && !intr {
                self.cpre[i + 1] = 1;
            }
        }
        let nq = self.cr.lv.order.len();
        fill(&mut self.cpos, nq + 1, 0);
        fill(&mut self.hpos, nq + 1, 0);
        for q in 0..nq {
            let bk = b.blocks[self.cr.lv.order[q] as usize];
            self.cpos[q + 1] = self.cpos[q];
            self.hpos[q + 1] = self.hpos[q];
            for i in bk.start..bk.start + bk.len {
                if self.cpre[i as usize + 1] != 0 {
                    self.cpos[q + 1] = self.cpos[q] + 1;
                }
                if self.hpre[i as usize + 1] != 0 {
                    self.hpos[q + 1] = self.hpos[q] + 1;
                }
            }
            self.cpos[q + 1] = self.cpos[q + 1].min(self.cpos[q] + 1);
            self.hpos[q + 1] = self.hpos[q + 1].min(self.hpos[q] + 1);
        }
        for i in 0..ni {
            self.cpre[i + 1] += self.cpre[i];
            self.hpre[i + 1] += self.hpre[i];
        }
    }

    // Shrink-wrapped, whether nothing writes an argument register in the blocks without the frame (`hpos`,
    // as `quiet_param`): the plan may leave entry parameter value index `x`, which is read, in the
    // register it arrives in through those blocks (`lv::Live::quiet_out`).
    const fn quiet_warm(self: &Self, x: u32) bool {
        if !self.shrink || self.cr.lv.pos[0] != 0 || self.cr.lv.uses[x as usize] == 0 {
            return false;
        }
        for q in 0..self.cr.lv.order.len() {
            if self.cr.lv.after[self.cr.lv.order[q] as usize] {
                return self.hpos[q] == 0;
            }
        }
        return false;
    }

    // Whether nothing writes the argument register entry parameter value index `x` arrives in before its
    // range ends (`hpre`, as `quiet_arg`): the plan may leave it there. A return is no such write: it
    // writes its result where no path reads the parameter after.
    const fn quiet_param(self: &Self, x: u32) bool {
        let b = self.cr.b();
        if self.cr.lv.def_blk[x as usize] != 0 || self.cr.lv.pos[0] != 0 || self.cr.lv.uses[x as usize] == 0 {
            return false;
        }
        let e = self.cr.lv.end[x as usize];
        let l = self.cr.lv.last_read(b, x);
        let tail = if l != NONE {
            self.hpre[l as usize + 1] == self.hpre[b.blocks[self.cr.lv.order[e as usize] as usize].start as usize]
        } else {
            self.hpos[e as usize + 1] == self.hpos[e as usize]
        };
        return self.hpos[e as usize] == 0 && tail;
    }

    // Whether instruction `t` of `b` may call a function that returns, which writes the caller-saved
    // registers: a call, inline assembly, a float vector remainder (`fmod` per lane), a copy or a fill of
    // the C library's routine (not `inline_mem`), an i128 division or conversion. Another vector operation calls only a lane's trap, which does not
    // return.
    const fn clobbers(b: &Body, t: Inst) bool {
        let op = t.op;
        let fmod = op == O_VOP && (t.aux & VOP_CODE) as u32 == core::OP_REM && t.b != 0 && is_float(
            lane_type(b.type_of(b.pool[t.a as usize])),
        );
        if op == O_CALL || op == O_CALLIND || op == O_ASM || fmod || (op == O_MEMCPY || op == O_MEMSET) && !inline_mem(
            b,
            t,
        ) {
            return true;
        }
        if op >= O_SDIV && op <= O_UREM {
            return t.ty == T_I128;
        }
        if op >= O_FPTOSI && op <= O_UITOFP {
            return t.ty == T_I128 || b.type_of(t.a) == T_I128;
        }
        return false;
    }

    // ---- Register segments (`lv::Live::segments`, `place::Core`) ----

    // The register of the segment that holds value index `x` through its own block; NOREG when none does.
    // A parameter: the first edge into the block, or the entry, opens the segment, which holds `x` from
    // there; a later edge finds the register (`place::Core::pva`) and binds nothing: the segment may have
    // ended since. An instruction: its definition, the one caller, binds it (`seg_block`).
    fn seg_take(self: &mut Self, x: u32) u8 {
        if !self.cr.lv.seg_val(x) {
            return NOREG;
        }
        let s = self.cr.lv.seg_of(x, self.cr.lv.pos[self.cr.lv.def_blk[x as usize] as usize]);
        if s == NONE {
            return NOREG;
        }
        let r = self.cr.seg_reg[s as usize];
        // A parameter is bound at its block's start (`seg_block`; the entry's: `entry_reg`); the edges
        // write its register.
        let ni = self.cr.b().insts.len();
        if x as usize >= ni && x as usize < ni + self.cr.b().params.len() {
            return r;
        }
        // A flag holds its register from its block's start: the instruction that sets it binds it.
        if x as usize >= ni {
            self.seg_bind(s);
            return r;
        }
        // An operand the instruction reads holds the register: only an emitter that read its operands
        // (`def_step`) writes over it; another's result moves there after the instruction (`settle`).
        let o = self.cr.owner[r as usize];
        if o != NONE && o != x && !self.stepping && self.cr.read_now(o) {
            return NOREG;
        }
        // Made before its own instruction (a pair's second access, a call result's part): the register
        // may hold a value that ends in between, so it moves there at its place too.
        if x > self.cur && !self.early(x, r) {
            return NOREG;
        }
        self.seg_bind(s);
        return r;
    }

    // Whether instruction `x`, made at the current instruction, an earlier one of its block, may take the
    // plan's register `r` now: no value holds `r` (but one of the plan with no read left, or none left in
    // the block: the plan gives `x` the register there, so that value leaves the block in another place),
    // and no instruction up to `x` takes `r` by the plan.
    const fn early(self: &Self, x: u32, r: u8) bool {
        let o = self.cr.owner[r as usize];
        if o != NONE && o != x && (self.cr.va[o as usize].home != H_FIXED || self.cr.lv.uses[o as usize] != 0) {
            if !self.cr.lv.seg_val(o) {
                return false;
            }
            let l = self.cr.lv.read_last(o, self.cr.pos);
            if l != NONE && l > self.cur {
                return false;
            }
        }
        for j in self.cur..x {
            if !self.cr.lv.seg_val(j) {
                continue;
            }
            let s = self.cr.lv.seg_of(j, self.cr.pos);
            if s != NONE && self.cr.seg_reg[s as usize] == r {
                return false;
            }
        }
        return true;
    }

    // Segment `s`'s value is in the plan's register from here (`place::Core::seg_in`): a temporary there
    // leaves it first.
    fn seg_bind(self: &mut Self, s: u32) {
        self.vacate_temp(self.cr.seg_reg[s as usize]);
        self.cr.seg_in(s);
    }

    // The plan's register `r` holds a value of the plan from here: a temporary's value there goes to its
    // home.
    fn vacate_temp(self: &mut Self, r: u8) {
        let o = self.cr.owner[r as usize];
        if o == NONE || self.cr.va[o as usize].home == H_FIXED {
            return;
        }
        // A temporary with no read left, which the current instruction read already: it only leaves.
        if !self.cr.live_on(o) && (self.stepping || !self.cr.read_now(o)) {
            self.cr.va.index_mut(o as usize).reg = NOREG;
            self.cr.va.index_mut(o as usize).dirty = false;
            self.cr.set_owner(r, NONE);
            return;
        }
        self.evict(r);
    }

    // An edge's move writes the plan's register `r`: a temporary there that lives on goes to its home; one
    // that ends at this terminator stays, as the terminator and its moves still read it.
    fn vacate_live(self: &mut Self, r: u8) {
        let o = self.cr.owner[r as usize];
        if o != NONE && self.cr.va[o as usize].home != H_FIXED && self.cr.live_on(o) {
            self.evict(r);
        }
    }

    // Instruction `i`, whose value is not in the plan's register for its block (`seg_take` refused it, or it
    // arrived in a register: `entry_reg`), moves there.
    fn settle(self: &mut Self, i: u32) {
        if !self.cr.lv.seg_val(i) || self.cr.lv.uses[i as usize] == 0 {
            return;
        }
        let s = self.cr.lv.seg_of(i, self.cr.pos);
        if s == NONE || self.cr.seg_holds(s) {
            return;
        }
        let r = self.cr.seg_reg[s as usize];
        let va = self.cr.va[i as usize];
        // The plan's register may be the one it arrived in: it is there already. Else an operand the
        // instruction read for the last time leaves it (the instruction is emitted: `stepping`).
        if va.reg != r || self.cr.owner[r as usize] != i {
            self.stepping = true;
            self.vacate_temp(r);
            if va.reg != NOREG {
                self.move_reg(self.cr.xty(i), r, va.reg);
            } else {
                self.materialize(i, r);
            }
        }
        self.cr.seg_in(s);
    }

    // At the start of block `k` (layout position `q`), the register state set: the segments' values change
    // places (`place::Core::seg_leave`, `seg_in`). A segment that no edge opened opens here. An instruction
    // of `k` takes its segment's register at its definition (`seg_take`): until then the register holds no
    // value, which an instruction that saves the registers around itself (`save_scratch`) would bring back
    // over the result. A parameter of `k` that keeps a stack home is stored there, once per entry; an entry
    // parameter that arrived in memory is loaded.
    fn seg_block(self: &mut Self, q: u32, k: u32) {
        self.cr.seg_leave(q);
        let ni = self.cr.b().insts.len() as u32;
        for j in self.cr.lv.sin_at[q as usize]..self.cr.lv.sin_at[q as usize + 1] {
            let s = self.cr.lv.sin[j as usize];
            let x = self.cr.lv.seg_x[s as usize];
            let r = self.cr.seg_reg[s as usize];
            let was = self.cr.va[x as usize];
            let own = x >= ni && self.cr.lv.def_blk[x as usize] == k;
            let t = self.cr.xty(x);
            if !self.cr.seg_holds(s) && (x >= ni || self.cr.lv.def_blk[x as usize] != k) {
                self.seg_bind(s);
                if own && was.home == H_ARG && was.reg == NOREG {
                    self.mem(mkind(t, true), true, r, self.arg_base(), was.off);
                }
                // An entry parameter whose parts the entry stored into a slot.
                if own && was.home == H_SLOT && was.reg == NOREG {
                    self.mem(mkind(t, true), true, r, a::SP, was.off);
                    continue;
                }
            }
            if own && self.cr.lv.seg_mem[x as usize] && self.cr.sv_home[x as usize] != H_ARG {
                let off = self.cr.seg_slot(x);
                self.mem(mkind(t, false), false, r, a::SP, off);
            }
        }
    }

    // After the instruction that defines a segment's value in the segment's register: its stack home,
    // written once, when it keeps one (`lv::Live::seg_mem`).
    fn seg_store(self: &mut Self) {
        let i = self.cur;
        if !self.cr.lv.seg_val(i) || !self.cr.lv.seg_mem[i as usize] {
            return;
        }
        let va = self.cr.va[i as usize];
        if va.home != H_FIXED || va.reg == NOREG {
            return;
        }
        let off = self.cr.seg_slot(i);
        self.mem(mkind(self.cr.xty(i), false), false, va.reg, a::SP, off);
    }

    // Before a terminator's branch, for its edge `e`: each segment the edge enters is open, and a value
    // that enters one from a temporary register is in its stack home first when it keeps one.
    fn seg_edge(self: &mut Self, e: u32) {
        if self.cr.lv.segd.len() == 0 {
            return;
        }
        let b = self.cr.b();
        let k = b.edge_target(e);
        let q = self.cr.lv.pos[k as usize] as usize;
        for j in self.cr.lv.sin_at[q]..self.cr.lv.sin_at[q + 1] {
            let s = self.cr.lv.sin[j as usize];
            let x = self.cr.lv.seg_x[s as usize];
            // The target defines it: a parameter opens its segment as it takes its home (`param_home`).
            if self.cr.lv.def_blk[x as usize] == k {
                continue;
            }
            if self.cr.seg_holds(s) {
                continue;
            }
            if self.cr.va[x as usize].dirty && self.cr.lv.seg_mem[x as usize] {
                self.spill(x);
            }
            self.vacate_live(self.cr.seg_reg[s as usize]);
        }
    }

    // Value `v` in a register of its file, locked for the current instruction.
    fn reg(self: &mut Self, v: Value) u8 {
        // Lane 0 of a vector its user reads in the vector's register (`lv::FOLD_LANE0`), a spilled one
        // loaded into a vector temporary.
        if (v & (VPARAM | VFLAG)) == 0 && v != VNONE && self.cr.lv.pfold[v as usize] {
            let w = lv::lane0_of(self.cr.b(), v);
            if w != VNONE {
                let s = if self.cr.va[self.cr.vx(w) as usize].reg != NOREG {
                    NOREG
                } else {
                    self.tmp(true)
                };
                return self.vec_use(w, s);
            }
        }
        let x = self.cr.vx(v);
        let va = self.cr.va[x as usize];
        if va.reg != NOREG {
            self.cr.lock |= bit(va.reg);
            return va.reg;
        }
        // The register holds the whole value `v` is a view of (`lv::FOLD_VIEW`).
        let t = self.cr.vt(self.cr.lv.seen(v));
        if va.home == H_REMAT || va.home == H_SPADDR || va.home == H_FPADDR {
            // Once per instruction: a second operand of the same value reads the first one's register.
            for k in 0..self.remat.len() {
                let e = self.remat[k];
                if (e >> 8) as u32 == x && (self.cr.tmps & bit(e as u8)) != 0 {
                    return e as u8;
                }
            }
            let r = self.tmp(is_v(t) || in_vreg(t));
            self.materialize(v, r);
            self.remat.push(x as u64 << 8 | r as u64);
            return r;
        }
        // A vector of a v register's size reloads into a v register.
        let r = self.alloc(is_v(t) || in_vreg(t));
        if va.home == H_SLOT {
            self.mem(mkind(t, true), true, r, a::SP, va.off);
        } else if va.home == H_ARG {
            self.mem(mkind(t, true), true, r, self.arg_base(), va.off);
        } else {
            assert(false, "a64gen: a value with no register and no home");
        }
        self.cr.bind(x, r);
        self.cr.va.index_mut(x as usize).dirty = false;
        return r;
    }

    // Value `v`'s bits into register `r` (of its file), without binding `r` to it.
    fn materialize(self: &mut Self, v: Value, r: u8) {
        let x = self.cr.vx(v);
        let va = self.cr.va[x as usize];
        let t = self.cr.vt(v);
        if va.home == H_SPADDR || va.home == H_FPADDR {
            self.add_off(r, ast::pick(va.home == H_SPADDR, a::SP, a::FP), va.off);
            return;
        }
        if va.reg != NOREG {
            self.move_reg(t, r, va.reg);
            return;
        }
        if va.home == H_SLOT || va.home == H_ARG {
            self.mem(
                mkind(t, true),
                true,
                r,
                if va.home == H_SLOT {
                    a::SP
                } else {
                    self.arg_base()
                },
                va.off,
            );
            return;
        }
        let i = self.cr.b().insts[v as usize];
        // A 0 the block's entry left in `r`, before any of its words.
        if i.op == O_ICONST && i.a == 0 && i.b == 0 && r == self.zreg && self.code.len() as u32 == self.zat && (self.zwide || type_bytes(
            t,
            self.cr.ptr,
        ) < 8) {
            return;
        }
        if i.op == O_ICONST {
            self.mov_imm(r, i.b as u64 << 32 | i.a as u64, type_bytes(t, self.cr.ptr) == 8);
        } else if i.op == O_FCONST {
            self.fconst(r, t == T_F64, i.b as u64 << 32 | i.a as u64);
        } else if i.op == O_SLOTADDR && self.salias[i.a as usize] != NONE {
            let (b, o) = self.slot_mem(i.a, 0);
            self.add_off(r, b, o);
        } else if i.op == O_SLOTADDR {
            self.add_off(r, a::SP, self.slot_off[i.a as usize]);
        } else {
            self.sym_addr(r, i.a, i.b as i32);
        }
    }

    // Value `v` (an integer `bits` wide, 8 or 16) into register `r`, extended to 32 bits: a constant as
    // its extension, a value whose upper bits are zero as it is when `signed` is off.
    fn materialize_ext(self: &mut Self, v: Value, r: u8, signed: bool, bits: u32) {
        let mut k: u64 = 0;
        if self.cr.const_of(v, &mut k) {
            let lo = k & (1u64 << bits as u64) - 1;
            let neg = signed && (lo >> (bits - 1) as u64 & 1) != 0;
            self.mov_imm(
                r,
                if neg {
                    lo | 0xFFFFFFFF << bits as u64 & 0xFFFFFFFF
                } else {
                    lo
                },
                false,
            );
            return;
        }
        let x = self.cr.vx(v);
        let va = self.cr.va[x as usize];
        // A narrow load zero-extends.
        let clean = va.reg != NOREG && va.clean && !self.cr.narrow(v) || va.reg == NOREG && (va.home == H_SLOT || va.home == H_ARG) || self.cr.lv.zero_param(
            self.cr.b(),
            v,
        ) || self.arrived_ext(v, false);
        // In a register and to extend: the extension reads it.
        if va.reg != NOREG && (signed || !clean) {
            if signed {
                self.emit(a::sxt(false, r, va.reg, bits));
            } else {
                self.emit(a::uxt(r, va.reg, bits));
            }
            return;
        }
        self.materialize(v, r);
        if signed {
            self.emit(a::sxt(false, r, r, bits));
        } else if !clean {
            self.emit(a::uxt(r, r, bits));
        }
    }

    // Copy register `src` to `dst` (type `t`'s file).
    fn move_reg(self: &mut Self, t: u8, dst: u8, src: u8) {
        if dst == src {
            return;
        }
        if is_vec(t) {
            self.emit(a::vmov(type_bytes(t, 8) == 16, dst - V0, src - V0));
        } else if is_v(t) {
            self.emit(a::fmov(t == T_F64, dst - V0, src - V0));
        } else {
            // The last word copied `dst` into `src` within this code, which nothing enters between: both
            // hold the value already.
            let n = self.code.len();
            // The current block's start (NONE in the entry code, before the blocks).
            let at = if self.cr.pos as usize < self.cr.lv.order.len() {
                self.blk_at[self.cr.lv.order[self.cr.pos as usize] as usize]
            } else {
                NONE
            };
            if n != 0 && !self.cr.stubbing && at < n as u32 && self.landed != n as u32 && self.code[n - 1] == a::mov_reg(
                true,
                src,
                dst,
            ) {
                return;
            }
            self.emit(a::mov_reg(true, dst, src));
        }
    }

    // ---- Instruction bookkeeping ----

    // Count the uses of instruction `i` and note the values that die at it.
    fn begin_inst(self: &mut Self, i: u32) {
        self.cur = i;
        self.pend = self.cond;
        self.cond = Cond { inst: NONE, cc: 0 };
        let t = self.cr.b().insts[i as usize];
        self.cr.uses.truncate(0);
        self.cr.uses.extend_from_slice(self.cr.lv.uses_of(i));
        for k in 0..self.cr.uses.len() {
            let x = self.cr.vx(self.cr.uses[k]);
            self.cr.use_once(x);
        }
        // Code that may branch past a lane reads a vector from its home: a vector in a register reaches
        // it first, but for the instructions with register forms (`vop`, `vec_arith` and `vec_mulh` sync their others;
        // a splat of a lane, `lv::FOLD_LANE`; a sum of two lanes, `lv::FOLD_LANE_PAIR`) and calls (a vector passed in
        // memory goes through `mloc`).
        let reg_form = t.op == O_STORE || t.op == O_SPLAT || t.op == O_VOP || t.op == O_CALL || t.op == O_CALLIND || is_vec(
            t.ty,
        ) && (t.op >= O_ADD && t.op <= O_NOT || t.op >= O_FADD && t.op <= O_FNEG || t.op == O_FSQRT || t.op == O_MULHS || t.op == O_MULHU || t.op == O_VCMP || t.op == O_VSEL || t.op == O_VUNZIP || t.op == O_VZIPLO || t.op == O_VZIPHI || t.op == O_VINSERT || t.op == O_VSUMW || t.op == O_VMULW) || self.dot_reg(
            t,
        ) || t.op == O_VEXTRACT || self.conv_reg(t) || t.op == O_BITCAST && in_vreg(self.cr.vt(t.a)) && (in_vreg(t.ty) || is_int(
            t.ty,
        ) && type_bytes(t.ty, 8) == 8) || self.lane_pair(t) || lv::lane0_op(self.cr.b(), &self.cr.lv.pfold, t);
        if !reg_form && !is_terminator(t.op) {
            for k in 0..self.cr.uses.len() {
                self.sync(self.cr.uses[k]);
            }
        }
        if is_terminator(t.op) {
            // Its edges write their targets' parameters, which free after the moves when that was the last.
            lv::each_edge_param(self.cr.b(), t, &mut self.wparams);
            for k in 0..self.wparams.len() {
                self.cr.use_once(self.wparams[k]);
            }
        }
    }

    // The x0..x15 registers instruction `i` holds at once besides the homes (`end_inst` checks it;
    // `plan_homes` leaves each block its instructions' most): 8 for a result or an operand computed in
    // memory (`mem_val`: an i128, a vector outside a v register), assembly, a system operation or a vector
    // instruction of a kind `counted_vec` does not list; for any other, a lane-wise instruction or a
    // vector operation on v registers too (one more for that one, 8 at most), its
    // general operands (a folded operand's
    // own in its place; not its edges' arguments, which move into homes), its result (and an overflow
    // check's flag) and two temporaries (a constant operand's, an offset's), at least 4;
    // the entry's first instruction also the registers its parameters arrive in, which a body whose homes
    // may take them holds until then (`entry_pins`).
    fn need(self: &mut Self, i: u32) u32 {
        let pins = ast::pick(i == self.cr.b().blocks[0].start, self.entry_pins(), 0u32);
        return self.own_need(i) + pins;
    }

    // The x registers a body whose homes may take x0..x8 (`scr`) holds as its parameters arrive: theirs and
    // the result pointer's.
    const fn entry_pins(self: &Self) u32 {
        if self.scr == XSCR {
            return 0;
        }
        let b = self.cr.b();
        let mut m: u64 = ast::pick(self.cr.self_lay.ret.kind == ab::L_SRET, bit(8), 0u64);
        for k in 0..b.pool[b.sig as usize] {
            let loc = self.cr.self_lay.locs[k as usize];
            if loc.kind == ab::L_REG || loc.kind == ab::L_REF_REG {
                for q in 0..loc.n as u32 {
                    let pa = self.cr.self_lay.parts[(loc.p0 + q) as usize];
                    if !pa.v {
                        m |= bit(pa.reg);
                    }
                }
            }
        }
        return m.count_ones() as u32;
    }

    // Whether value `v` is computed in memory: an i128, or a vector that no v register holds (one wider than
    // 16 bytes, or one an instruction reads or writes in memory: `vmem`). Its instructions run lane by lane
    // through general registers.
    const fn mem_val(self: &Self, v: Value) bool {
        let t = self.cr.vt(v);
        return t == T_I128 || is_vec(t) && (!in_vreg(t) || self.vmem[self.cr.vx(v) as usize]);
    }

    // `need` without the entry's parameters.
    fn own_need(self: &mut Self, i: u32) u32 {
        let b = self.cr.b();
        let t = b.insts[i as usize];
        if self.mem_val(i) || t.op == O_ASM || t.op == O_SYS {
            return 8;
        }
        lver::uses(b, t, &mut self.nuse);
        // An overflow check's flag takes a register of its own; a vector operation keeps one spare (the
        // templates of some take all the rule counts), and at most the 8 it had.
        let mut n: u32 = 1 + (t.op == O_ADDO || t.op == O_SUBO || t.op == O_MULO || t.op == O_VOP) as u32;
        // Whether the instruction computes on vectors: its result or an operand is one.
        let mut vec = is_vec(t.ty);
        // Each step takes one operand, a folded one's operands in its place: the list stops growing at 64.
        let mut k: usize = 0;
        while k < self.nuse.len() {
            let v = self.nuse[k];
            k += 1;
            let vt = self.cr.vt(v);
            if v != VNONE && self.mem_val(v) {
                return 8;
            }
            vec = vec || is_vec(vt);
            if (v & (VPARAM | VFLAG)) == 0 && v != VNONE && self.cr.lv.pfold[v as usize] && self.nuse.len() < 64 {
                lver::uses(b, b.insts[v as usize], &mut self.nuse2);
                for j in 0..self.nuse2.len() {
                    self.nuse.push(self.nuse2[j]);
                }
                continue;
            }
            n += (!is_v(vt) && !in_vreg(vt)) as u32;
        }
        // A vector instruction of a kind not in the measured set keeps the 8 every one had.
        if vec && !counted_vec(t) {
            return 8;
        }
        return (n + 2).max(4).min(ast::pick(t.op == O_VOP, 8u32, 64u32));
    }

    // End the current instruction: its locks and temporaries end and its dead values free.
    fn end_inst(self: &mut Self) {
        // A value a zero extension is a view of (`lv::Live::wide`) holds zeros above its bits from here on.
        let w = self.cr.va[self.cur as usize];
        if self.cr.lv.wide_at(self.cur) && w.reg != NOREG && !w.clean {
            let bits = type_bits(self.cr.b().insts[self.cur as usize].ty, self.cr.ptr);
            if bits == 32 {
                self.emit(a::mov_reg(false, w.reg, w.reg));
            } else {
                self.emit(a::uxt(w.reg, w.reg, bits));
            }
            self.cr.va.index_mut(self.cur as usize).clean = true;
        }
        if self.cr.va[self.cur as usize].home != H_FIXED {
            self.settle(self.cur);
        }
        self.stepping = false;
        self.seg_store();
        self.cr.lv.advance(self.cr.b(), self.cur);
        // `plan_homes` leaves `need` registers of x0..x15 to each instruction.
        let used = ((self.cr.lock | self.cr.tmps) & ~self.cr.fixed_busy & XALLOC).count_ones() as u32;
        assert(used <= self.need(self.cur), "a64gen: an instruction takes more registers than `need`");
        self.cr.lock = 0;
        self.cr.tmps = 0;
        self.remat.truncate(0);
        for k in 0..self.cr.dying.len() {
            self.cr.release(self.cr.dying[k]);
        }
        self.cr.dying.truncate(0);
    }

    // Whether no block falls into layout position `q`: the code so far ends with a branch that nothing
    // falls past (`b`, `br` or `ret`), no branch lands past it (`here`: a far conditional branch over that
    // `b` to the block at `q`), and the block before `q` has code (an empty one falls through).
    const fn ends_jump(self: &Self, q: u32) bool {
        let n = self.code.len();
        if n == 0 || q == 0 || self.blk_at[self.cr.lv.order[q as usize - 1] as usize] == n as u32 || self.landed == n as u32 {
            return false;
        }
        let w = self.code[n - 1];
        return (w & 0xFC000000) == 0x14000000 || w == a::RET || (w & 0xFFFFFC1F) == 0xD61F0000;
    }

    // The late edges' stubs (`lv::Live::late`): each edge's moves into its target's parameter homes as the
    // target started (`late_va`), then a jump to the target. The parameters' state comes back after.
    fn late_stubs(self: &mut Self) {
        self.stubs_out = true;
        self.cr.stubbing = true;
        let nb = self.cr.b().blocks.len();
        let mut cur = Vector::<Va>::with_capacity(self.late_va.len());
        for j in 0..self.late_va.len() {
            let (x, va) = self.late_va[j];
            cur.push(self.cr.va[x as usize]);
            let w = self.cr.va.index_mut(x as usize);
            *w = va;
            w.dirty = false;
            if va.home != H_FIXED {
                w.reg = NOREG;
            }
        }
        for q in 0..self.cr.lv.late.len() {
            let e = self.cr.lv.late[q] as u32;
            // An earlier stub of an edge alike (one target, the same arguments) serves: each is entered with
            // the late homes.
            let mut same = NONE;
            for p in 0..q {
                if same == NONE && same_edge(self.cr.b(), self.cr.lv.late[p] as u32, e) {
                    same = p as u32;
                }
            }
            if same != NONE {
                self.blk_at[nb + q] = self.blk_at[nb + same as usize];
                continue;
            }
            self.blk_at[nb + q] = self.code.len() as u32;
            self.edge_moves(e);
            self.goto(self.cr.b().edge_target(e), true);
        }
        for j in 0..self.late_va.len() {
            self.cr.va.set(self.late_va[j].0 as usize, cur[j]);
        }
        self.cr.stubbing = false;
    }

    // ---- Frame ----

    // ---- Encoding helpers ----

    // `rd` = `base` + `off` (base may be sp).
    fn add_off(self: &mut Self, rd: u8, base: u32, off: i64) {
        self.frame_use(base);
        if off >= 0 && off < 4096 {
            self.emit(a::add_imm(true, rd, base, off as u32));
        } else if off < 0 && off > -4096 {
            self.emit(a::sub_imm(true, rd, base, (-off) as u32));
        } else if off >= 0 && off < 1 << 24 && (off & 0xFFF) == 0 {
            self.emit(a::addsub_imm(true, 0, false, rd, base, (off >> 12) as u32, true));
        } else {
            self.mov_imm(a::IP1 as u8, off as u64, true);
            self.emit(a::addsub_ext(true, 0, false, rd, base, a::IP1, 3, 0));
        }
    }

    // A load (`load`) or store of access `m` between register `rt` and memory at `base` + `off`. A
    // base or offset that does not encode goes through x17.
    // The address of load or store `i` that folds its `ptradd` (`Live::fold`): its base and index
    // registers, whether the index scales by the access's size, and how the access extends the index
    // (`a::ldst_ext`: 3 not, 2 `uxtw`, 6 `sxtw`, for an extension `lv::FOLD_XIDX` folds).
    fn folded(self: &mut Self, i: u32) (u32, u32, bool, u32) {
        let p = self.cr.b().insts[self.cr.b().insts[i as usize].a as usize];
        // A frame address at offset 0 is its frame register: the register-offset form takes sp as its base.
        let (fr, fb, fo) = self.frame_addr(p.a);
        let rn = if fr && fo == 0 {
            self.frame_use(fb);
            fb
        } else {
            self.reg(p.a) as u32
        };
        if (p.b & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[p.b as usize] {
            let x = self.cr.b().insts[p.b as usize];
            let rm = self.reg(x.a);
            return (rn, rm, scale_of(p) != 1, ast::pick(x.op == O_ZEXT, 2u32, 6u32));
        }
        let rm = self.reg(p.b);
        return (rn, rm, scale_of(p) != 1, 3);
    }

    // An access `m` of register `rt` at `rn` + `rm` extended by `opt` (`a::ldst_ext`), scaled by its size
    // when `scaled`.
    fn mem_ix(self: &mut Self, m: u32, load: bool, rt: u8, rn: u32, rm: u32, scaled: bool, opt: u32) {
        // The register number within its file (v0 is 32).
        let r = rt as u32 & 31;
        self.emit(a::ldst_ext(m, load, r, rn, rm, scaled, opt));
    }

    fn mem(self: &mut Self, m: u32, load: bool, rt: u8, base: u32, off: i64) {
        self.frame_use(base);
        // The register number within its file (v0 is 32).
        let r = rt as u32 & 31;
        if a::uimm_fits(m, off) {
            self.emit(a::ldst_uimm(m, load, r, base, off as u32));
        } else if off >= -256 && off < 256 {
            self.emit(a::ldst_unscaled(m, load, r, base, off as i32));
        } else {
            // The register-offset form takes sp as its base.
            self.mov_imm(a::IP1 as u8, off as u64, true);
            self.emit(a::ldst_reg(m, load, r, base, a::IP1, false));
        }
    }

    // Whether a `bytes`-byte access at value `v` + `off` reads or writes a defined data symbol aligned
    // for it, `v` its address recomputed at each use: then `s` and `add`, the symbol and the offset,
    // which the access's page offset takes (`mem_sym`).
    const fn sym_mem(self: &Self, v: Value, off: i64, bytes: u32, s: &mut u32, add: &mut i64) bool {
        if (v & (VPARAM | VFLAG)) != 0 || self.cr.va[v as usize].home != H_REMAT || self.cr.va[v as usize].reg != NOREG {
            return false;
        }
        let it = self.cr.b().insts[v as usize];
        if it.op != O_SYMADDR {
            return false;
        }
        let p = unsafe &*self.pkg;
        let sy = self.cr.b().syms[it.a as usize];
        let ps = p.syms[sy as usize];
        if ps.kind != SK_DATA || ps.ext || !p.defines(sy) || self.got_global(ps) {
            return false;
        }
        let k = (it.b as i32) as i64 + off;
        if k < 0 || 1u32 << p.data_align(sy) < bytes || k % bytes as i64 != 0 {
            return false;
        }
        *s = it.a;
        *add = k;
        return true;
    }

    // A load (`load`) or store of access `m` between register `rt` and symbol `s` + `add` (`sym_mem`):
    // its page into x17, its page offset in the access.
    fn mem_sym(self: &mut Self, m: u32, load: bool, rt: u8, s: u32, add: i64) {
        // The register number within its file (v0 is 32).
        let r = rt as u32 & 31;
        let os = self.osym_of(s);
        self.reloc(a::R_PAGE21, os, add);
        self.emit(a::adr(true, a::IP1, 0));
        self.reloc(a::R_PAGEOFF12, os, add);
        self.emit(a::ldst_uimm(m, load, r, a::IP1, 0));
    }

    // `rd` = `v` (64-bit when `sf`), in the fewest instructions.
    // The instructions `mov_imm` takes for `v`.
    fn imm_insts(self: &mut Self, v: u64, sf: bool) u32 {
        let n = self.code.len();
        self.mov_imm(a::IP0 as u8, v, sf);
        let k = (self.code.len() - n) as u32;
        self.code.truncate(n);
        return k;
    }

    fn mov_imm(self: &mut Self, rd: u8, v0: u64, sf: bool) {
        let v = if sf {
            v0
        } else {
            v0 & 0xFFFFFFFF
        };
        let nh: u32 = ast::pick(sf, 4, 2);
        let mut zeros: u32 = 0;
        let mut ones: u32 = 0;
        for k in 0..nh {
            let h = v >> (16 * k) as u64 & 0xFFFF;
            if h == 0 {
                zeros += 1;
            } else if h == 0xFFFF {
                ones += 1;
            }
        }
        if zeros < nh - 1 && ones < nh - 1 {
            let li = a::logical_imm(v, sf);
            if li != 0xFFFFFFFF {
                self.emit(a::logic_imm(sf, 1, rd, a::ZR, li));
                return;
            }
        }
        // A 64-bit value of three or four halfwords besides the all-zero or all-one ones: ORR of a logical
        // immediate that differs from it in one halfword, then MOVK of that halfword, when there is one.
        if sf && nh - zeros.max(ones) >= 3 {
            for k in 0..4u32 {
                let h = v >> (16 * k) as u64 & 0xFFFF;
                for j in 0..4u32 {
                    let c = v & ~(0xFFFFu64 << (16 * k) as u64) | (v >> (16 * j) as u64 & 0xFFFF) << (16 * k) as u64;
                    let li = a::logical_imm(c, true);
                    if j != k && li != 0xFFFFFFFF {
                        self.emit(a::logic_imm(true, 1, rd, a::ZR, li));
                        self.emit(a::movw(true, 3, rd, h as u32, k));
                        return;
                    }
                }
            }
        }
        // MOVN when more halfwords are all ones than all zeros.
        let inv = ones > zeros;
        let skip: u64 = ast::pick(inv, 0xFFFF, 0);
        let mut first = true;
        for k in 0..nh {
            let h = v >> (16 * k) as u64 & 0xFFFF;
            if h == skip {
                continue;
            }
            if first {
                let imm = if inv {
                    ~h & 0xFFFF
                } else {
                    h
                };
                self.emit(a::movw(sf, ast::pick(inv, 0u32, 2u32), rd, imm as u32, k));
                first = false;
            } else {
                self.emit(a::movw(sf, 3, rd, h as u32, k));
            }
        }
        if first {
            self.emit(a::movw(sf, ast::pick(inv, 0u32, 2u32), rd, 0, 0));
        }
    }

    // v register `r` = the float of bits `bits` (`d` double).
    fn fconst(self: &mut Self, r: u8, d: bool, bits: u64) {
        let i8 = a::fp_imm8(d, bits);
        if i8 != 0xFFFFFFFF {
            self.emit(a::fmov_imm(d, r - V0, i8));
            return;
        }
        if bits == 0 {
            self.emit(a::fmov_gv(d, true, r - V0, a::ZR));
            return;
        }
        self.mov_imm(a::IP0 as u8, bits, d);
        self.emit(a::fmov_gv(d, true, r - V0, a::IP0));
    }

    // The code section of a `@cold` function (`Sym.cold`): apart from the other functions', which the
    // linker lays out together.
    const fn cold_text(self: &Self) str<'static> {
        return if self.elf {
            ".text.unlikely"
        } else {
            "__TEXT,__text_cold"
        };
    }

    // Register `r` = the address of body symbol `s` plus `addend`.
    fn sym_addr(self: &mut Self, r: u8, s: u32, addend: i64) {
        let os = self.osym_of(s);
        let p = unsafe &*self.pkg;
        let ps = p.syms[self.cr.b().syms[s as usize] as usize];
        if ps.kind == SK_TLS && self.elf {
            // The TLS descriptor's function returns the variable's offset from the thread pointer in x0
            // and keeps every other register but x30; x16 holds the function, x17 the thread pointer.
            // The reference is thread-local too, also to a variable another object defines.
            self.cr.obj().syms.index_mut(os as usize).flags |= ob::SF_TLS;
            self.reloc(a::R_TLSDESC_PAGE21, os, 0);
            self.emit(a::adr(true, 0, 0));
            self.reloc(a::R_TLSDESC_LD64, os, 0);
            self.emit(a::ldst_uimm(a::M_X, true, a::IP0, 0, 0));
            self.reloc(a::R_TLSDESC_ADD, os, 0);
            self.emit(a::add_imm(true, 0, 0, 0));
            self.reloc(a::R_TLSDESC_CALL, os, 0);
            self.emit(a::blr(a::IP0));
            self.emit(a::mrs_tp(a::IP1));
            self.emit(a::addsub_reg(true, 0, false, r, a::IP1, 0, 0, 0));
            self.add_imm_any(r, addend);
            return;
        }
        if ps.kind == SK_TLS {
            // The descriptor's getter returns the address in x0 and keeps every other register but x16,
            // x17 and x30.
            self.reloc(a::R_TLV_PAGE21, os, 0);
            self.emit(a::adr(true, 0, 0));
            self.reloc(a::R_TLV_PAGEOFF12, os, 0);
            self.emit(a::ldst_uimm(a::M_X, true, 0, 0, 0));
            self.emit(a::ldst_uimm(a::M_X, true, a::IP0, 0, 0));
            self.emit(a::blr(a::IP0));
            if r != 0 {
                self.emit(a::mov_reg(true, r, 0));
            }
            self.add_imm_any(r, addend);
            return;
        }
        if ps.ext || self.got_global(ps) {
            // Maybe in a shared library: through its address slot.
            self.reloc(a::R_GOT_PAGE21, os, 0);
            self.emit(a::adr(true, r, 0));
            self.reloc(a::R_GOT_PAGEOFF12, os, 0);
            self.emit(a::ldst_uimm(a::M_X, true, r, r, 0));
            self.add_imm_any(r, addend);
            return;
        }
        self.reloc(a::R_PAGE21, os, addend);
        self.emit(a::adr(true, r, 0));
        self.reloc(a::R_PAGEOFF12, os, addend);
        self.emit(a::add_imm(true, r, r, 0));
    }

    // Whether package symbol `ps` is a global one an ELF shared object reaches through the GOT: another
    // object may interpose it.
    const fn got_global(self: &Self, ps: Sym) bool {
        return self.elf && unsafe (*self.pkg).pic && ps.linkage == SL_GLOBAL;
    }

    // `r` += `k` (any constant).
    fn add_imm_any(self: &mut Self, r: u8, k: i64) {
        if k != 0 {
            self.add_off(r, r, k);
        }
    }

    fn reloc(self: &mut Self, kind: u8, sym: u32, addend: i64) {
        self.rels.push(CRel { at: self.code.len() as u32, kind: kind, sym: sym, addend: addend });
    }

    // The object symbol of body symbol `s`.
    fn osym_of(self: &mut Self, s: u32) u32 {
        return place::osym_of(unsafe &*self.pkg, self.cr.b(), self.cr.obj(), &mut self.osym, s);
    }
}

extend Gen as Mover {
    fn moves(self: &mut Self) &mut Vector<Mv> {
        return &mut self.mv;
    }

    // One move of `bytes` bytes (`v`: a float or memory value) from `src` to `dst`.
    fn do_move(self: &mut Self, src: Lc, dst: Lc, v: bool, bytes: u32) {
        if src.kind == LC_MEM && dst.kind == LC_MEM {
            self.copy_mem(dst.reg, dst.off, src.reg, src.off, bytes);
            return;
        }
        if v && bytes == 16 && src.kind != LC_VAL {
            // A vector register's 16 bytes.
            if dst.kind == LC_REG && src.kind == LC_REG {
                self.emit(a::vmov(true, dst.reg - V0, src.reg - V0));
            } else if dst.kind == LC_REG {
                self.mem(a::M_VQ, true, dst.reg, src.reg, src.off);
            } else {
                self.mem(a::M_VQ, false, src.reg, dst.reg, dst.off);
            }
            return;
        }
        let t = if v && bytes == 4 {
            T_F32
        } else if v && bytes == 8 {
            T_F64
        } else {
            int_type(bytes)
        };
        if dst.kind == LC_REG {
            if src.kind == LC_REG {
                self.move_reg(t, dst.reg, src.reg);
            } else if src.kind == LC_MEM {
                self.mem(mkind(t, true), true, dst.reg, src.reg, src.off);
            } else {
                self.materialize(self.xval(src.val), dst.reg);
            }
            return;
        }
        // Into memory through a scratch register; a 0 of the general file from the zero register.
        let s = if v {
            V0 + 30
        } else {
            a::IP0 as u8
        };
        let mut k: u64 = 1;
        let r = if src.kind == LC_REG {
            src.reg
        } else if !v && self.cr.const_of(self.xval(src.val), &mut k) && k == 0 {
            a::ZR as u8
        } else {
            self.materialize(self.xval(src.val), s);
            s
        };
        self.mem(mkind(t, false), false, r, dst.reg, dst.off);
    }

    fn scratch(self: &mut Self, m: Mv) Lc {
        // A caller-saved register of the move's file that no argument or result uses (x9..x15, v16..v29: a
        // call may have set an argument register outside the moves), holds nothing and no pending move
        // names.
        let set = if !m.v {
            XSCR
        } else if m.bytes <= 16 {
            vscr()
        } else {
            0u64
        };
        let open = set & ~(self.cr.held | self.cr.lock | self.cr.tmps | self.cr.fixed_busy | move_regs(&self.mv));
        if open != 0 {
            return Lc { kind: LC_REG, reg: open.trailing_zeros() as u8, off: 0, val: NONE };
        }
        let s = self.cr.slot_alloc(64, 16) as i32;
        return Lc { kind: LC_MEM, reg: a::SP as u8, off: s, val: NONE };
    }
}

extend Gen as Relays {
    fn body(self: &Self) &'static Body {
        return self.cr.b();
    }

    fn live(self: &mut Self) &mut lv::Live {
        return &mut self.cr.lv;
    }

    fn lay_call(self: &mut Self, t: Inst) bool {
        if t.op == O_CALL && self.intrinsic(t.a).len() != 0 {
            return false;
        }
        self.call_layout(t);
        return true;
    }

    fn layout(self: &Self) &ab::CallLayout {
        return &self.cr.lay;
    }

    fn ptr(self: &Self) u32 {
        return self.cr.ptr;
    }

    fn source(self: &Self, x: u32) Lc {
        return self.loc_of(x);
    }

    fn vreg0(self: &Self) u8 {
        return V0;
    }
}

// The memory access kind of type `t` (`load`: an integer below 64 bits loads zero-extended).
const fn mkind(t: u8, load: bool) u32 {
    let _ = load;
    if is_vec(t) {
        return ast::pick(type_bytes(t, 8) == 16, a::M_VQ, a::M_VD);
    }
    if t == T_F32 {
        return a::M_VS;
    }
    if t == T_F64 {
        return a::M_VD;
    }
    if t == T_I8 {
        return a::M_B;
    }
    if t == T_I16 {
        return a::M_H;
    }
    return ast::pick(t == T_I32, a::M_W, a::M_X);
}

// The instructions the flags `f` (`CPU_SCALAR`) save on instruction `t` of body `b`
// (`place::copy_levels`): LSE 3 on a read-modify-write or a compare-and-swap (one instruction for an
// exclusive load, the operation, an exclusive store and its retry branch), RCPC 1 on an acquire load (no
// instruction, a weaker order); CSSC 3 on a scalar count of set bits (CNT for a vector round trip of
// four), 1 on one of trailing zeros (CTZ for RBIT and CLZ). Its minimum, maximum and absolute value
// (`min_max`, `abs_select`) save one comparison each: none counted.
const fn copy_differs(_b: &Body, t: Inst, f: u32) u32 {
    if (f & CPU_LSE) != 0 && (t.op == O_ARMW || t.op == O_ACAS) {
        return 3;
    }
    if (f & CPU_RCPC) != 0 && t.op == O_ALOAD && (t.aux & 7) == MO_ACQUIRE {
        return 1;
    }
    if (f & CPU_CSSC) == 0 || is_vec(t.ty) {
        return 0;
    }
    return ast::pick(t.op == O_POPCNT, 3u32, (t.op == O_CTZ) as u32);
}

// ---- Functions ----

extend Gen {
    /// Compile the body of package function symbol `s` into the object. False (with `err`) when the
    /// body uses what the generator does not compile. A body whose code a run-time level's flags change
    /// (`place::copy_levels`, `copy_differs`: LSE and RCPC, CSSC) compiles once per such level, a local
    /// copy `<name>.l<k>` with the level's flags, then without them as `<name>.base`; a stub under the
    /// function's own name branches to the copy of the highest level the CPU has (`level_entry`), the
    /// arguments as the caller left them.
    pub(package) fn func(self: &mut Self, s: u32, local: bool) bool {
        let p = unsafe &*self.pkg;
        let b = &p.bodies[p.syms[s as usize].def as usize];
        let mut lv = replace(&mut self.stub_levels, Vector::<u32>::new());
        place::copy_levels(p, b, copy_differs, &mut lv);
        if lv.len() == 0 {
            self.stub_levels = lv;
            return self.func_once(s, local);
        }
        let mut ok = true;
        for q in 0..lv.len() {
            self.copy_k = lv[q];
            ok = ok && self.func_once(s, local);
        }
        self.copy_k = 0;
        self.stub_levels = lv;
        if !ok {
            return false;
        }
        self.stub = true;
        let ok2 = self.func_once(s, local);
        self.stub = false;
        return ok2;
    }

    // The processor facts of the body compiling: its own, with a run-time copy's level flags.
    const fn cpu(self: &Self) Cpu {
        let p = unsafe &*self.pkg;
        let c = p.cpu_of(self.cr.b());
        if self.copy_k == 0 {
            return c;
        }
        return c.with_flags(p.copy_flags[self.copy_k as usize - 1]);
    }

    fn func_once(self: &mut Self, s: u32, local: bool) bool {
        self.local = local;
        let p = unsafe &*self.pkg;
        let ps = p.syms[s as usize];
        self.cr.bp = &p.bodies[ps.def as usize];
        self.kcon.truncate(0);
        let b = self.cr.b();
        self.cr.lv.fold_max = 16;
        self.cr.lv.three = true;
        self.cr.lv.fold_ops = lv::FOLD_CMP | lv::FOLD_TST | lv::FOLD_MADD | lv::FOLD_UBFX | lv::FOLD_ROT | lv::FOLD_ROT_NARROW | lv::FOLD_CCMP | lv::FOLD_SHAMT | lv::FOLD_SHAMT_EXT | lv::FOLD_CSEL | lv::FOLD_MULL | lv::FOLD_SHOP | lv::FOLD_FCMP | lv::FOLD_NOT | lv::FOLD_XBFX | lv::FOLD_BFI | lv::FOLD_XIDX | lv::FOLD_VMLA | lv::FOLD_VWADD | lv::FOLD_VSHIMM_ALL | lv::FOLD_TRUNC | lv::FOLD_TRUNC_ONCE | lv::FOLD_ADC | lv::FOLD_PAIR | lv::FOLD_LANE | lv::FOLD_LANE0 | lv::FOLD_LANE_MUL | lv::FOLD_ZSHL | lv::FOLD_LANE_PAIR | lv::FOLD_XUSE | lv::FOLD_VIEW | lv::FOLD_FJOIN | lv::FOLD_LD3 | lv::FOLD_PRED;
        self.cr.lv.pred_all = self.cpu().vpred;
        self.cr.lv.ext_args = self.apple;
        // A compilation again (`again`: without shrink-wrapping, or with far branches) keeps the relays, the
        // canary and the analysis of the body but its layout.
        if self.again {
            self.again = false;
            self.cr.lv.after.truncate(0);
        } else {
            intrin::of_symbols(unsafe &*self.pkg, b, "aarch64", &mut self.itpl);
            fill(&mut self.lay_at, b.pool.len(), NONE);
            self.nlay = 0;
            arg_relays(self);
            self.prot = lver::protected(unsafe (*self.pkg).protect, b);
            self.opf = lv::op_flags(b);
            self.cr.lv.after.truncate(0);
            self.cr.lv.analyze(b);
        }
        if !b.naked {
            cc::classify(b, b.sig, self.cr.ptr, self.apple, self.vregs, &mut self.cr.self_lay);
            if self.cr.self_lay.unknown {
                return self.cr.refuse("the signature passes an aggregate whose C class is unknown");
            }
            // Sibling calls leave the frame first: none with a canary to check, variadic arguments in it, or
            // the address of a slot or of an aggregate parameter that arrives in registers that may outlive
            // it. `shrinkable` reads it: a call that stays one needs the frame.
            place::held_params(b, &self.cr.self_lay, &mut self.cr.pheld);
            self.cr.tail_ok = unsafe (*self.pkg).tail && !self.prot && !self.dit_on() && (self.opf & lv::OP_VASTART) == 0 && place::tail_candidate(
                b,
            ) && !lver::frame_escapes(b, &self.cr.pheld);
        }
        // The layout once shrink-wrapping chose the blocks it puts last (`shrinkable`, `after`), which made
        // it when it read the live ranges and chose none (`laid`).
        self.laid = false;
        self.shrink = !self.no_shrink && self.shrinkable();
        self.shrink_bad = false;
        self.ecode.truncate(0);
        self.eat.truncate(0);
        self.efix.truncate(0);
        self.erels.truncate(0);
        self.fat = NONE;
        if !self.laid {
            self.cr.lv.relayout(b);
        }
        if self.shrink {
            // A shrink-wrapped body places no code past its blocks: each late edge moves in place.
            self.cr.lv.late.truncate(0);
        }
        // The entry's code (a variadic body's register save area) is the entry block's (`frame_use`).
        self.cr.pos = self.cr.lv.pos[0];
        let n = self.cr.lv.end.len();
        self.cr.va.truncate(0);
        self.cr.va.reserve(n);
        for _ in 0..n {
            self.cr.va.push(Va { reg: NOREG, home: H_NONE, dirty: false, clean: false, off: 0 });
        }
        for k in 0..b.insts.len() {
            if self.remat_inst(k as u32) {
                self.cr.va.index_mut(k).home = H_REMAT;
            }
        }
        fill(&mut self.cr.owner, 64, NONE);
        self.cr.held = 0;
        // Past the blocks, one per late edge: its stub (`lv::Live::late`).
        fill(&mut self.blk_at, b.blocks.len() + self.cr.lv.late.len(), NONE);
        fill(&mut self.zin, b.blocks.len(), 0);
        self.cr.join_tables();
        self.late_va.truncate(0);
        self.stubs_out = self.cr.lv.late.len() == 0;
        self.code.truncate(0);
        self.landed = NONE;
        self.fix.truncate(0);
        self.epi.truncate(0);
        self.tails.truncate(0);
        self.tail_ret = NONE;
        fill(&mut self.arrived, 9, NONE);
        self.arr_at = NONE;
        self.arr_blk = 0;
        self.left.truncate(0);
        self.rels.truncate(0);
        self.cr.free_slots.truncate(0);
        self.taken.truncate(0);
        self.cr.shared.truncate(0);
        self.cr.dying.truncate(0);
        self.cr.lock = 0;
        self.cr.tmps = 0;
        self.cr.fixed_busy = 0;
        self.csr = 0;
        self.vcs_tmp = 0;
        self.rows.truncate(0);
        self.cond = Cond { inst: NONE, cc: 0 };
        if b.naked {
            return self.naked(s);
        }
        self.frame_layout();
        self.pass_parts();
        self.cr.bucket_ends();
        self.call_tables();
        self.half_forms();
        self.plan_homes();
        self.cr.seg_reset();
        if self.shrink && self.cr.lv.homeless(&self.want) {
            return self.unshrunk(s, local);
        }
        // The return address, the variadic arguments and an over-aligned frame are reached through x29;
        // inline assembly may name it. So are stack parameters, but in a body tried as one that keeps no
        // frame: sp is where the caller left it (`fp_args` once that fails).
        self.frameless = unsafe (*self.pkg).omit_fp && self.max_align <= 16 && (self.opf & (lv::OP_RETADDR | lv::OP_VASTART | lv::OP_ASM)) == 0;
        let mut stacked = false;
        for k in 0..self.cr.self_lay.locs.len() {
            let kd = self.cr.self_lay.locs[k].kind;
            stacked = stacked || kd == ab::L_STACK || kd == ab::L_REF_STACK;
        }
        // A try through sp fails on a frame that already holds slots or spills, or on a call that links
        // (`calls_before`): none is made then.
        self.sp_args = stacked && self.frameless && !self.no_sp_args && self.canary < 0 && !self.shrink && self.cr.spill_base + self.cr.spill_top == 0 && !self.links();
        self.frameless = self.frameless && (!stacked || self.sp_args);
        // The entry's code runs in the entry block, warm: its frame use fails the shrink-wrapped try.
        self.cr.pos = self.cr.lv.pos[0];
        self.cr.fixed_busy |= self.cr.lv.bmask[self.cr.pos as usize];
        if self.cr.err.len() != 0 || !self.entry() {
            return false;
        }
        for q in 0..self.cr.lv.order.len() {
            if self.shrink && self.fat == NONE && self.cr.lv.after[self.cr.lv.order[q] as usize] {
                self.entry_flush(self.cr.lv.order[q]);
            }
            if !self.block(q as u32) {
                return false;
            }
        }
        // The segments whose spans end with the last block give their registers up.
        if self.cr.lv.segd.len() != 0 {
            self.cr.seg_leave(self.cr.lv.order.len() as u32);
        }
        self.cr.fixed_busy &= self.pin;
        assert(self.cr.fixed_busy == 0, "a64gen: a register home outlives its value");
        if !self.stubs_out {
            self.late_stubs();
        }
        if self.shrink && (self.shrink_bad || self.warm_calls()) {
            return self.unshrunk(s, local);
        }
        if self.sp_args && (self.cr.spill_base + self.cr.spill_top != 0 || self.csr != 0 || self.calls_before(
            self.code.len() as u32,
        )) {
            return self.fp_args(s, local);
        }
        if self.finish(s) {
            return true;
        }
        if self.cr.err.len() != 0 || self.far {
            return false;
        }
        // A conditional branch out of range: once more, every one of them over a `B`.
        self.far = true;
        self.again = true;
        let ok = self.func_once(s, local);
        self.far = false;
        return ok;
    }

    // Whether a call that returns, in a laid-out block, branches with a link (`BL`, `BLR`; `call_tables`'
    // `cret`, and a tick thunk's call): an intrinsic's does not, nor a sibling call's.
    fn links(self: &mut Self) bool {
        let b = self.cr.b();
        for i in 0..b.insts.len() {
            let t = b.insts[i];
            if !self.cret[i] && self.tick[i] == 0 || self.cr.lv.pos[self.cr.lv.def_blk[i] as usize] == NONE {
                continue;
            }
            if t.op == O_CALL && self.intrinsic(t.a).len() == 0 || t.op == O_CALLIND && !self.sib_shape(i as u32, t) {
                return true;
            }
        }
        return false;
    }

    // Function `s`, tried with its stack parameters read through sp, needs a frame: once more, through x29.
    fn fp_args(self: &mut Self, s: u32, local: bool) bool {
        self.no_sp_args = true;
        self.again = true;
        let ok = self.func_once(s, local);
        self.no_sp_args = false;
        return ok;
    }

    // The base register of the stack parameters: sp in a body that keeps no frame (`sp_args`), else x29.
    const fn arg_base(self: &Self) u32 {
        return ast::pick(self.sp_args, a::SP, a::FP);
    }

    // The warm code of shrink-wrapped function `s` needs the frame: once more, with the frame set up at the
    // entry.
    fn unshrunk(self: &mut Self, s: u32, local: bool) bool {
        self.no_shrink = true;
        self.again = true;
        let ok = self.func_once(s, local);
        self.no_shrink = false;
        return ok;
    }

    // Whether the body may set its frame up in some blocks alone (`shrink`): every call (one that does not
    // return too: it needs the frame's alignment) is in a rare block (`Live::rare`), or the frame on the
    // edges into those blocks costs less than one at the entry: those edges, and the edges back out of
    // those blocks for half, run at most half as often as the entry (`Live::frame_half`; a body of more
    // than WARM_SIZE instructions has at most WARM_CALLS calls outside rare blocks); or, with at most WARM_CALLS such calls, the values live past them are
    // saved around them (`Live::frame_pays`) or hold callee-saved registers there (`Live::frame_keeps`),
    // by the live ranges of a layout made here (`laid` when it stands); there is one, and the body reads
    // no return
    // address, variadic argument or inline assembly, runs no system operation, aligns no slot past 16
    // bytes and has no canary. Those blocks, and the rare blocks connected to one with a call by edges
    // between rare blocks, set the frame up: `Live::after`, which the layout puts after the others.
    fn shrinkable(self: &mut Self) bool {
        let b = self.cr.b();
        if self.prot || self.opf != 0 || self.dit_on() {
            return false;
        }
        for k in 0..b.slots.len() {
            if b.slots[k].align_log2 > 4 {
                return false;
            }
        }
        let mut framed = Vector::<bool>::new();
        framed.resize_default(b.blocks.len());
        let mut any = false;
        // The instructions outside rare blocks that need the frame: the first WARM_CALLS, and whether there
        // are more.
        let mut warm = Vector::<u32>::new();
        let mut more = false;
        for i in 0..b.insts.len() {
            let t = b.insts[i];
            let d = self.cr.lv.def_blk[i];
            // A vector operation's lane trap and a panic call too: their blocks need the frame. A copy or a
            // call that may be a sibling call does not (`tail_ok`, `mem_tail_shape`, `call_tail_shape`).
            if d == NONE || self.cr.lv.rpo[d as usize] == NONE || !Gen::clobbers(b, t) && !(t.op == O_VOP && !lv::reduces(
                t,
            )) && t.op != O_PANIC || self.cr.tail_ok && (self.cr.mem_tail_shape(i as u32, t) || self.cr.call_tail_shape(
                i as u32,
                t,
            )) {
                continue;
            }
            if !self.cr.lv.rare[d as usize] {
                if warm.len() as u32 < lv::WARM_CALLS {
                    warm.push(i as u32);
                } else if b.insts.len() as u32 > lv::WARM_SIZE {
                    return false;
                } else {
                    more = true;
                }
            }
            framed[d as usize] = true;
            any = true;
        }
        if !any {
            return false;
        }
        self.cr.lv.set_after(b, &framed);
        if warm.len() == 0 {
            return true;
        }
        let into = self.cr.lv.after_into(b);
        if !self.cr.lv.frame_pays(into, 0) {
            self.cr.lv.after.truncate(0);
            return false;
        }
        let out = self.cr.lv.after_out(b);
        if self.cr.lv.frame_half(into, out) {
            return true;
        }
        if more {
            self.cr.lv.after.truncate(0);
            return false;
        }
        // What those instructions save around them (`Live::around_cost`: two registers per `stp`), and the
        // most values live past one, by the live ranges of the layout with no block put last: a range
        // there ends at the value's last read, not past the blocks put last that do not read it.
        self.cr.lv.after.truncate(0);
        self.cr.lv.relayout(b);
        let mut around: u64 = 0;
        let mut most: u32 = 0;
        for q in 0..warm.len() {
            let d = self.cr.lv.def_blk[warm[q] as usize];
            let n = self.cr.lv.lives_across(unsafe &*self.pkg, b, d, warm[q]);
            around += self.cr.lv.around_cost(d, n, 2);
            most = most.max(n);
        }
        if !self.cr.lv.frame_pays(into, around) && !self.cr.lv.frame_keeps(into, out, most, 2) {
            self.laid = true;
            return false;
        }
        self.cr.lv.set_after(b, &framed);
        return true;
    }

    // Under `shrink`, a stack or frame address `base` (sp, x29) in a warm block, but in the moves that
    // run once the frame is set up (`entry_code`): the try fails.
    const fn frame_use(self: &mut Self, base: u32) {
        if self.shrink && !self.framing && (base == a::SP || base == a::FP) && self.cr.pos as usize < self.cr.lv.order.len() && !self.cr.lv.after[self.cr.lv.order[self.cr.pos as usize] as usize] {
            self.shrink_bad = true;
        }
    }

    // Whether the warm code (the words before the first rare block) branches with a link (`BL`, `BLR`):
    // it would lose the return address its frame does not save.
    const fn warm_calls(self: &Self) bool {
        return self.calls_before(self.rare_at());
    }

    // Whether a code word before `to` is a `BL` or a `BLR`.
    const fn calls_before(self: &Self, to: u32) bool {
        return self.calls_in(0, to);
    }

    // Whether a code word from `from` to `to` is a `BL` or a `BLR`.
    // p0 = comparison `c` of the vectors `v` and `w` of `n` lanes of 1 << `sz` bytes (`pred_mask`), or (`c`
    // C_COUNT) lane mask `v`'s nonzero lanes, under PTRUE p7 of those lanes.
    fn set_pred(self: &mut Self, c: u16, v: Value, w: Value, sz: u32, n: u32) {
        let rm = self.vec_use(v, V0 + 30) as u32 - V0 as u32;
        // PTRUE's patterns VL1 to VL8 are 1 to 8, VL16 is 9.
        self.emit(a::sve_ptrue(sz, 7, ast::pick(n <= 8, n, 9u32)));
        if c != C_COUNT {
            let rw = self.vec_use(w, V0 + 31) as u32 - V0 as u32;
            let (base, swap) = SVE_CMP[c as usize];
            self.emit(base | sz << 22 | ast::pick(swap, rm, rw) << 16 | 7u32 << 10 | ast::pick(swap, rw, rm) << 5);
        } else {
            self.emit(a::sve_cmpne_imm(sz, 0, 7, rm, 0));
        }
        self.pv = VNONE;
        self.psz = sz;
        self.pat = self.code.len() as u32;
        self.pc = c;
        self.pa = v;
        self.pb = w;
    }

    // Whether p0 holds lane mask `m` at element size `sz`: the comparison or the lane mask whose predicate
    // a masked access of the block set (`pv`, `pc`), no call between.
    const fn holds_pred(self: &Self, m: Value, sz: u32) bool {
        if self.pa == VNONE || self.psz != sz || self.calls_in(self.pat, self.code.len() as u32) {
            return false;
        }
        if self.pc == C_COUNT {
            return m == self.pa;
        }
        if (m & (VPARAM | VFLAG)) != 0 || m == VNONE {
            return false;
        }
        let t = self.cr.b().insts[m as usize];
        return t.op == O_VCMP && t.aux == self.pc && t.a == self.pa && t.b == self.pb;
    }

    const fn calls_in(self: &Self, from: u32, to: u32) bool {
        for w in from..to {
            let x = self.code[w as usize];
            if (x & 0xFC000000) == 0x94000000 || (x & 0xFFFFFC1F) == 0xD63F0000 {
                return true;
            }
        }
        return false;
    }

    // The first word of the framed code: the moves of the edges into it (`entry_flush`), then the blocks
    // that set the frame up, which the layout puts last (`Live::after`); the code's length when there is
    // none.
    const fn rare_at(self: &Self) u32 {
        return ast::pick(self.fat != NONE, self.fat, self.code.len() as u32);
    }

    // Before block `k`, the first one that sets the frame up: the framed code starts here, with the moves
    // of the edges into it (`entry_code`). The last one's jump goes when `k` is its target.
    fn entry_flush(self: &mut Self, k: u32) {
        let base = self.code.len() as u32;
        self.fat = base;
        let ne = self.efix.len();
        if ne != 0 && (self.efix[ne - 1] >> 32) as usize + 1 == self.ecode.len() && self.efix[ne - 1] as u32 == k {
            let _ = self.efix.pop();
            let _ = self.ecode.pop();
        }
        let nb = self.blk_at.len() - self.eat.len();
        for j in 0..self.eat.len() {
            self.blk_at[nb + j] = base + self.eat[j];
        }
        for j in 0..self.efix.len() {
            self.fix.push(self.efix[j] + (base as u64 << 32));
        }
        for j in 0..self.erels.len() {
            let r = self.erels[j];
            self.rels.push(CRel { at: r.at + base, kind: r.kind, sym: r.sym, addend: r.addend });
        }
        self.code.extend_copy(&self.ecode);
    }

    // The outgoing argument area (the largest call's stack arguments), then the LIR slots; spills follow.
    fn frame_layout(self: &mut Self) {
        let b = self.cr.b();
        let mut out: u32 = 0;
        for k in 0..b.insts.len() {
            let t = b.insts[k];
            if t.op == O_CALL || t.op == O_CALLIND {
                self.call_layout(t);
                if self.cr.lay.unknown {
                    let _ = self.cr.refuse("a call passes an aggregate whose C class is unknown");
                }
                if self.cr.lay.stack_bytes > out {
                    out = self.cr.lay.stack_bytes;
                }
            }
        }
        self.max_align = 16;
        self.sret_off = -1;
        // A slot whose stores relay (`arg_relays`) or that a call's result in registers relays to the loads
        // after it (`res_relays`) has no memory access.
        self.res_relays();
        fill(&mut self.rslot, b.slots.len(), false);
        for i in 0..b.insts.len() {
            if self.rload[i] != 0 {
                let t = b.insts[i];
                self.rslot[b.insts[b.pool[(t.c + b.pool[t.b as usize]) as usize] as usize].a as usize] = true;
            }
        }
        fill(&mut self.cr.lv.slot_al, b.slots.len(), 0);
        for k in 0..b.slots.len() {
            if self.rslot[k] || self.cr.lv.relays_slot(b, k as u32) {
                continue;
            }
            let al = 1u32 << b.slots[k].align_log2 as u32;
            if al > self.max_align {
                self.max_align = al;
            }
            self.cr.lv.slot_al.set(k, al);
        }
        let mut at = self.cr.lv.place_slots(unsafe &*self.pkg, b, out, &mut self.slot_off);
        self.va_save = NONE;
        if !self.apple && (b.pool[b.sig as usize + 1] & SIG_VARIADIC) != 0 {
            // x0..x7 (64 bytes), then q0..q7 (128 bytes).
            at = at + 15 & ~15u32;
            self.va_save = at;
            at += 192;
        }
        // The canary between the slots and the spills and saved registers above them.
        self.canary = -1;
        if self.prot {
            at = at + 7 & ~7u32;
            self.canary = at;
            at += 8;
        }
        self.dit = -1;
        if self.dit_on() {
            at = at + 7 & ~7u32;
            self.dit = at;
            at += 8;
        }
        self.cr.spill_base = at + 15 & ~15u32;
        self.cr.spill_top = 0;
    }

    // `salias` and `ret_load`, once the entry parameters have their homes.
    fn slot_aliases(self: &mut Self) {
        let b = self.cr.b();
        let ni = b.insts.len() as u32;
        fill(&mut self.salias, b.slots.len(), NONE);
        fill(&mut self.sahome, b.slots.len(), 0);
        self.into_store = NONE;
        self.ret_load = NONE;
        let e0 = b.blocks[0];
        for q in e0.param_start..e0.param_start + e0.param_len as u32 {
            let x = ni + q;
            let h = self.cr.va[x as usize].home;
            if in_mem(self.cr.xty(x)) && (h == H_REF || h == H_ARG) {
                let s = self.cr.slot_alias(x);
                if s != NONE && self.salias[s as usize] == NONE {
                    self.salias.set(s as usize, x);
                    self.sahome.set(s as usize, h as u64 << 32 | (self.cr.va[x as usize].off as u32) as u64);
                }
            }
        }
        if self.sret_off >= 0 {
            let (s, l) = self.cr.result_slot();
            if s != NONE && self.salias[s as usize] == NONE {
                self.salias.set(s as usize, SLOT_RET);
                self.ret_load = l;
            }
        }
    }

    // The base register and offset of byte `off` of slot `s` whose bytes are other memory (`salias`): the
    // parameter's home (through x17 for the caller's memory), or the result memory through x17.
    fn slot_mem(self: &mut Self, s: u32, off: i64) (u32, i64) {
        let x = self.salias[s as usize];
        if x == SLOT_RET {
            self.mem(a::M_X, true, (a::IP0 + 1) as u8, a::SP, self.sret_off);
            return (a::IP0 + 1, off);
        }
        // The parameter's home as it arrived: its range may have ended (it lends the slot its bytes).
        let h = self.sahome[s as usize];
        let o = ((h as u32) as i32) as i64;
        if (h >> 32) as u8 == H_REF {
            self.mem(a::M_X, true, (a::IP0 + 1) as u8, a::SP, o);
            return (a::IP0 + 1, off);
        }
        return (self.arg_base(), o + off);
    }

    // Whether by-reference entry parameter `x`, a memory value whose address register `r` holds, stays in
    // the caller's memory (`H_REF`: the address saved to a slot of its own), as whole stores alone read it
    // (`place::Core::stored_only`): each copies from there, where a copy into a slot of its own would
    // copy it once more.
    fn ref_home(self: &mut Self, x: u32, r: u8) bool {
        if !self.cr.stored_only(x) {
            return false;
        }
        let off = self.cr.slot_alloc(8, 8);
        self.mem(a::M_X, false, r, a::SP, off);
        self.cr.va.index_mut(x as usize).home = H_REF;
        self.cr.va.index_mut(x as usize).off = off as i32;
        return true;
    }

    // The entry block's parameters where the calling convention passes them.
    fn entry(self: &mut Self) bool {
        let b = self.cr.b();
        if self.canary >= 0 {
            self.guard(a::IP0 as u8);
            self.mem(a::M_X, false, a::IP0 as u8, a::SP, self.canary);
        }
        if self.dit >= 0 {
            // DIT's value into its slot; set unless it is (bit 24), then a barrier, so that no later
            // instruction runs before it holds (Arm: DIT, data-independent timing).
            let skip = self.dit_supported();
            self.emit(MRS_DIT_IP0);
            self.mem(a::M_X, false, a::IP0 as u8, a::SP, self.dit);
            self.emit(a::tbz(true, a::IP0, 24, 12));
            self.emit(MSR_DIT_1);
            self.emit(ISB);
            self.dit_patch(skip);
        }
        self.ret_stores();
        if self.va_save != NONE {
            // The argument registers the fixed parameters leave, where `va_arg` reads them.
            for r in self.cr.self_lay.named_gp as u32..8 {
                self.mem(a::M_X, false, r as u8, a::SP, self.va_save + 8 * r);
            }
            for r in self.cr.self_lay.named_vr as u32..8 {
                self.mem(a::M_VQ, false, V0 + r as u8, a::SP, self.va_save + 64 + 16 * r);
            }
        }
        let np = b.pool[b.sig as usize];
        let ni = b.insts.len() as u32;
        let e0 = b.blocks[0].param_start;
        // A home in x0..x8 (`leaf`) takes no register a parameter arrives in; nor does a segment's in a body
        // whose other homes keep out of them (`arr`), while that parameter is not placed.
        let mut pins: u64 = ast::pick(self.cr.self_lay.ret.kind == ab::L_SRET, bit(8), 0u64);
        for k in 0..np {
            pins |= self.arrives(k);
        }
        if self.scr != XSCR {
            self.cr.lock |= pins;
        } else {
            self.arr = pins;
        }
        for k in 0..np {
            // The parameter before is placed.
            if k != 0 {
                self.arr &= ~self.arrives(k - 1);
            }
            let x = ni + e0 + k;
            let pt = b.pool[(b.sig + 3 + k) as usize];
            let loc = self.cr.self_lay.locs[k as usize];
            let t = self.cr.xty(x);
            let agg = (pt & AGG) != 0;
            // Above the frame record (x29 + 16), or at sp in a body that keeps no frame.
            let above: u32 = ast::pick(self.sp_args, 0, 16);
            if loc.kind == ab::L_STACK {
                let home = if !agg {
                    H_ARG
                } else if self.sp_args {
                    H_SPADDR
                } else {
                    H_FPADDR
                };
                self.cr.va.index_mut(x as usize).home = home;
                self.cr.va.index_mut(x as usize).off = (above + loc.off) as i32;
            } else if loc.kind == ab::L_REF_STACK {
                if !agg && in_mem(t) {
                    // A wide vector: the caller's bytes where they are (`ref_home`), else copied through the
                    // pointer on the stack into the value's slot (x17 holds the pointer; the copy goes through
                    // x16 and v30).
                    let sz = type_bytes(t, self.cr.ptr);
                    self.mem(a::M_X, true, (a::IP0 + 1) as u8, self.arg_base(), above + loc.off);
                    if self.ref_home(x, (a::IP0 + 1) as u8) {
                        continue;
                    }
                    let off = self.cr.slot_alloc(sz, 16);
                    self.copy_mem(a::SP, off, a::IP0 + 1, 0, sz);
                    self.cr.va.index_mut(x as usize).home = H_SLOT;
                    self.cr.va.index_mut(x as usize).off = off as i32;
                    continue;
                }
                self.cr.va.index_mut(x as usize).home = H_ARG;
                self.cr.va.index_mut(x as usize).off = (above + loc.off) as i32;
            } else if loc.kind == ab::L_REF_REG {
                let r = self.cr.self_lay.parts[loc.p0 as usize].reg;
                if agg {
                    self.entry_reg(x, r);
                } else {
                    // A wide vector: the caller's bytes where they are (`ref_home`), else copied into the
                    // value's slot.
                    if self.ref_home(x, r) {
                        continue;
                    }
                    let sz = type_bytes(t, self.cr.ptr);
                    let off = self.cr.slot_alloc(sz, 16);
                    self.copy_mem(a::SP, off, r, 0, sz);
                    self.cr.va.index_mut(x as usize).home = H_SLOT;
                    self.cr.va.index_mut(x as usize).off = off as i32;
                }
            } else if agg && (self.cr.va[x as usize].home == H_PASSED || self.parts_taken(x, loc)) {
                continue;
            } else if agg || in_mem(t) && !self.cr.self_lay.whole_vreg(loc, t) {
                // Register parts into a slot: the aggregate's memory, or the memory value.
                let (size, _) = ab::size_align(b, pt, self.cr.ptr);
                let off = self.cr.slot_alloc(size + 7 & ~7u32, 16);
                for q in 0..loc.n as u32 {
                    let pa = self.cr.self_lay.parts[(loc.p0 + q) as usize];
                    self.store_part(pa, a::SP, off as i64 + pa.off as i64);
                }
                self.cr.va.index_mut(x as usize).home = ast::pick(agg, H_SPADDR, H_SLOT);
                self.cr.va.index_mut(x as usize).off = off as i32;
            } else {
                let pa = self.cr.self_lay.parts[loc.p0 as usize];
                self.entry_reg(x, preg(pa));
            }
        }
        // A parameter of 8 or 16 bits in a register that a loop reads zero-extended (`loop_zext`): extended in
        // place once, as the bits above its type are free, so no use in the loop extends it again.
        for k in 0..np {
            let x = ni + e0 + k;
            let t = self.cr.xty(x);
            let v = self.cr.va[x as usize];
            if is_int(t) && (t == T_I8 || t == T_I16) && v.reg != NOREG && v.reg < V0 && (v.home == H_NONE || v.home == H_FIXED) && self.loop_zext(
                VPARAM | e0 + k,
            ) {
                self.emit(a::uxt(v.reg, v.reg, type_bits(t, self.cr.ptr)));
                self.cr.va.index_mut(x as usize).clean = true;
            }
        }
        self.arr &= bit(8);
        // An aggregate result: its memory is x8's, or a slot the return reads.
        let rt = b.pool[b.sig as usize + 2];
        if (rt & AGG) == 0 && self.cr.self_lay.ret.kind == ab::L_SRET {
            // A vector result in memory: the return copies it to x8's memory.
            self.sret_off = self.cr.slot_alloc(8, 8);
            self.mem(a::M_X, false, 8, a::SP, self.sret_off);
        }
        if (rt & AGG) != 0 {
            let x = ni + e0 + np;
            if self.cr.self_lay.ret.kind == ab::L_SRET {
                self.entry_reg(x, 8);
            } else if !self.cr.ret_moved() {
                let (size, _) = ab::size_align(b, rt, self.cr.ptr);
                let off = self.cr.slot_alloc(size + 7 & ~7u32, 16);
                self.cr.va.index_mut(x as usize).home = H_SPADDR;
                self.cr.va.index_mut(x as usize).off = off as i32;
            }
        }
        self.slot_aliases();
        self.arr = 0;
        // Not for an entry block that is a loop's header, which a branch enters with other values.
        self.arr_at = if self.cr.lv.npred[0] == 0 {
            self.code.len() as u32
        } else {
            NONE
        };
        return true;
    }

    // The x registers parameter `k` of the signature arrives in.
    const fn arrives(self: &Self, k: u32) u64 {
        let loc = self.cr.self_lay.locs[k as usize];
        let mut m: u64 = 0;
        if loc.kind == ab::L_REG || loc.kind == ab::L_REF_REG {
            for q in 0..loc.n as u32 {
                let pa = self.cr.self_lay.parts[(loc.p0 + q) as usize];
                if !pa.v {
                    m |= bit(pa.reg);
                }
            }
        }
        return m;
    }

    // Whether an instruction of a loop reads value `v` zero-extended: compares it unsigned or for equality,
    // extends it, shifts it right logically or divides it unsigned.
    const fn loop_zext(self: &Self, v: Value) bool {
        let b = self.cr.b();
        for k in 0..b.blocks.len() {
            if self.cr.lv.inner[k] == NONE {
                continue;
            }
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                let op = t.op;
                let reads = t.a == v || t.b == v && (op == O_ICMP || op == O_UDIV || op == O_UREM);
                if reads && (op == O_ICMP && (t.aux <= C_NE || t.aux >= C_ULT && t.aux <= C_UGE) || op == O_ZEXT || op == O_LSHR && t.a == v || op == O_UDIV || op == O_UREM) {
                    return true;
                }
            }
        }
        return false;
    }

    // Whether the aggregate parameter `x`, passed in registers (`loc`), is read only by loads of the entry
    // block that each read one part whole, before any instruction that may call (which writes the argument
    // registers): each load then takes its part's register (`taken`), and the aggregate needs no memory.
    fn parts_taken(self: &mut Self, x: u32, loc: ab::ALoc) bool {
        let mark = self.taken.len();
        if !place::parts_taken(
            self.cr.b(),
            &self.cr.lv,
            &self.cr.self_lay,
            self.cr.ptr,
            Gen::clobbers,
            x,
            loc,
            &mut self.taken,
            &mut self.cr.uses,
        ) {
            return false;
        }
        for q in mark..self.taken.len() {
            let i = self.taken[q] as u32;
            let part = (self.taken[q] >> 32) as u32;
            let pa = self.cr.self_lay.parts[(loc.p0 + (part & ~place::SPAN)) as usize];
            if (part & place::SPAN) != 0 {
                // Two 8-byte vector parts as one vector in the first's register: INS Vd.D[1], Vn.D[0].
                let p1 = self.cr.self_lay.parts[(loc.p0 + (part & ~place::SPAN) + 1) as usize];
                self.emit(0x6E180400 | p1.reg as u32 << 5 | pa.reg as u32);
            }
            self.entry_reg(i, preg(pa));
        }
        return true;
    }

    // The aggregate parameters whose one use is an argument of a call (no intrinsic) that takes it by
    // value in registers of the same parts (`place::parts_passed`): that call takes the parts from the
    // registers they arrive in, held until it (`pin`, in `fixed_busy`), and the parameter (`H_PASSED`)
    // takes no memory.
    fn pass_parts(self: &mut Self) {
        let b = self.cr.b();
        self.pin = 0;
        let ni = b.insts.len() as u32;
        let e0 = b.blocks[0].param_start;
        for k in 0..b.pool[b.sig as usize] {
            let pl = self.cr.self_lay.locs[k as usize];
            let x = ni + e0 + k;
            if (b.pool[(b.sig + 3 + k) as usize] & AGG) == 0 || pl.kind != ab::L_REG {
                continue;
            }
            let i = place::parts_passed(b, &self.cr.lv, Gen::clobbers, x, &mut self.cr.uses);
            if i == NONE {
                continue;
            }
            let t = b.insts[i as usize];
            if t.op == O_CALL && self.intrinsic(t.a).len() != 0 {
                continue;
            }
            // A thread-local address's getter before it writes x0 (`sym_addr`).
            let mut getter = false;
            for q in b.blocks[0].start..i {
                getter = getter || b.insts[q as usize].op == O_SYMADDR && !self.remat_inst(q);
            }
            if getter {
                continue;
            }
            self.call_layout(t);
            let mut same = false;
            for j in 0..b.pool[t.b as usize] {
                let cl = self.cr.lay.locs[j as usize];
                if b.pool[(t.c + j) as usize] != (VPARAM | e0 + k) || (b.pool[(t.b + 3 + j) as usize] & AGG) == 0 || cl.kind != ab::L_REG || cl.n != pl.n {
                    continue;
                }
                same = true;
                for p in 0..pl.n as u32 {
                    let pa = self.cr.lay.parts[(cl.p0 + p) as usize];
                    let ps = self.cr.self_lay.parts[(pl.p0 + p) as usize];
                    same = same && pa.off == ps.off && pa.size == ps.size && pa.v == ps.v;
                }
            }
            if !same {
                continue;
            }
            for p in 0..pl.n as u32 {
                let ps = self.cr.self_lay.parts[(pl.p0 + p) as usize];
                self.pin |= bit(preg(ps));
            }
            self.cr.va.index_mut(x as usize).home = H_PASSED;
            self.cr.va.index_mut(x as usize).off = k as i32;
        }
        self.cr.fixed_busy |= self.pin;
    }

    // Parameter value index `x` arrives in register `r`.
    fn entry_reg(self: &mut Self, x: u32, r: u8) {
        if self.cr.lv.uses[x as usize] == 0 {
            return;
        }
        let t = self.cr.xty(x);
        // A load that takes its part's register moves to the plan's at its place (`settle`): that register
        // may hold another value until then. A parameter is bound here.
        let f = if x as usize < self.cr.b().insts.len() {
            NOREG
        } else {
            self.seg_take(x)
        };
        if f != NOREG {
            self.seg_bind(self.cr.lv.seg_of(x, self.cr.pos));
            self.move_reg(t, f, r);
            if r <= 8 {
                self.arrived[r as usize] = x;
            }
            return;
        }
        self.cr.set_owner(r, x);
        let va = self.cr.va.index_mut(x as usize);
        va.reg = r;
        va.dirty = true;
    }

    // Whether register `r` still holds value index `x`, the parameter that arrived in it: in the entry block,
    // no instruction ran since the entry moved it into its home (a later block may start at that position
    // when the entry block emits no code). Or the value an edge's move took out of it: in the block that
    // edge alone enters, no instruction ran since (`left`).
    const fn arrived_in(self: &Self, x: u32, r: u8) bool {
        return r <= 8 && self.code.len() as u32 == self.arr_at && self.cr.lv.def_blk[self.cur as usize] == self.arr_blk && self.arrived[r as usize] == x;
    }

    // Compile the block at layout position `q`.
    fn block(self: &mut Self, q: u32) bool {
        // The late edges' stubs at the first place no block falls into, once their targets are compiled.
        if !self.stubs_out && self.ends_jump(q) && self.cr.late_ready(q) {
            self.late_stubs();
        }
        self.cr.pos = q;
        self.btest_x = NONE;
        self.pv = VNONE;
        self.pa = VNONE;
        let k = self.cr.lv.order[q as usize];
        let b = self.cr.b();
        self.blk_at[k as usize] = self.code.len() as u32;
        // The plan's registers of this block are homes through it: no temporary takes one.
        self.cr.fixed_busy = self.cr.fixed_busy & self.pin | self.cr.lv.bmask[q as usize];
        if !self.continues(q) {
            let mut m = self.cr.held;
            // Each step clears one register's bit: at most 64 steps.
            while m != 0 {
                let r = m.trailing_zeros() as u8;
                m &= m - 1;
                let x = self.cr.owner[r as usize];
                if self.cr.va[x as usize].home != H_FIXED {
                    self.cr.va.index_mut(x as usize).reg = NOREG;
                    self.cr.va.index_mut(x as usize).dirty = false;
                    self.cr.set_owner(r, NONE);
                }
            }
            self.cr.join_in(q, k);
        }
        if self.cr.lv.segd.len() != 0 {
            self.seg_block(q, k);
        }
        // A late edge's target: its parameters' homes, for its stub.
        for j in 0..self.cr.lv.late.len() {
            if b.edge_target(self.cr.lv.late[j] as u32) == k {
                let bk = b.blocks[k as usize];
                for p in bk.param_start..bk.param_start + bk.param_len as u32 {
                    let x = b.insts.len() as u32 + p;
                    self.late_va.push((x, self.cr.va[x as usize]));
                }
                break;
            }
        }
        let bk = b.blocks[k as usize];
        let zk = if k as usize < self.zin.len() {
            self.zin[k as usize]
        } else {
            0
        };
        self.zreg = if zk == 0 {
            NOREG
        } else {
            (zk - 1 & 255) as u8
        };
        self.zwide = zk > 256;
        self.zat = self.code.len() as u32;
        // The registers the one edge into the block took values out of (`left`) hold them still, when the
        // block's start left no code.
        if self.zat == self.blk_at[k as usize] {
            let mut any = false;
            for j in 0..self.left.len() {
                let (lk, r, x) = self.left[j];
                if lk != k {
                    continue;
                }
                if !any {
                    fill(&mut self.arrived, 9, NONE);
                    any = true;
                }
                self.arrived[r as usize] = x;
            }
            if any {
                self.arr_at = self.zat;
                self.arr_blk = k;
            }
        }
        let dbg = unsafe (*self.pkg).debug;
        // The registers a rare block's call saved and left saved for the call right after it (`keeps_saved`).
        let mut kept: usize = 0;
        for i in bk.start..bk.start + bk.len {
            if kept != 0 && !self.keeps_saved(i) {
                self.restore_scratch(kept);
                kept = 0;
            }
            if dbg {
                place::row(&mut self.rows, self.code.len() as u64, b.locs[i as usize]);
            }
            self.ist = self.code.len() as u32;
            self.begin_inst(i);
            if self.paired != NONE && i <= self.paired {
                if i == self.paired {
                    self.paired = NONE;
                }
                self.end_inst();
                continue;
            }
            let mut took = false;
            for q in 0..self.stepped.len() {
                took = took || self.stepped[q] == i;
            }
            if took {
                self.stepped.retain(|j: &u32| *j != i);
                self.end_inst();
                continue;
            }
            // The saves write no register: what the argument registers hold stands (`arrived_in`).
            let fresh = self.code.len() as u32 == self.arr_at;
            let saved = if kept != 0 {
                kept
            } else {
                self.save_scratch(i)
            };
            kept = 0;
            if fresh {
                self.arr_at = self.code.len() as u32;
            }
            if !self.inst(i) {
                return false;
            }
            if saved != 0 && self.rarec[i as usize] && i + 1 < bk.start + bk.len && self.rarec[i as usize + 1] {
                kept = saved;
            } else {
                self.restore_scratch(saved);
            }
            self.end_inst();
        }
        // The values whose range ends here.
        for j in self.cr.ends_at[q as usize]..self.cr.ends_at[q as usize + 1] {
            let x = self.cr.ends[j as usize];
            if self.cr.va[x as usize].reg != NOREG || self.cr.va[x as usize].home == H_SLOT || self.cr.va[x as usize].home == H_FIXED {
                self.cr.release(x);
            }
        }
        return true;
    }

    // Whether the block at position `q` keeps the register state: its only predecessor is the block
    // before it in the layout.
    const fn continues(self: &Self, q: u32) bool {
        return self.cr.lv.continues(self.cr.b(), q);
    }

    // Before a block's branch: every value live into a successor that does not keep the register state
    // is in its home. A value is live into the block at position `s` when its range holds `s` and starts
    // before it.
    fn spill_live_out(self: &mut Self) {
        let b = self.cr.b();
        let k = self.cr.lv.order[self.cr.pos as usize];
        let t = b.insts[(b.blocks[k as usize].start + b.blocks[k as usize].len - 1) as usize];
        let ne = edge_count(t);
        let mut m = self.cr.held;
        // Each step clears one register's bit: at most 64 steps.
        while m != 0 {
            let r = m.trailing_zeros() as u8;
            m &= m - 1;
            let x = self.cr.owner[r as usize];
            if !self.cr.va[x as usize].dirty || self.cr.lv.end[x as usize] <= self.cr.pos {
                continue;
            }
            let dp = self.cr.lv.pos[self.cr.lv.def_blk[x as usize] as usize];
            let mut need = false;
            for e in 0..ne {
                let sb = b.edge_target(edge_of(b, t, e));
                let sp = self.cr.lv.pos[sb as usize];
                if sp == self.cr.pos + 1 && self.continues(sp) {
                    continue;
                }
                need = need || dp < sp && sp <= self.cr.lv.end[x as usize];
            }
            if need {
                self.spill(x);
            }
        }
    }

    // The homes of the parameters terminator `t`'s edges write, chosen before its branch: what a home's
    // register held moves to its own home on every path.
    fn edge_homes(self: &mut Self, t: Inst) {
        let b = self.cr.b();
        let ni = b.insts.len() as u32;
        let ne = edge_count(t);
        for e in 0..ne {
            let ed = edge_of(b, t, e);
            // A late edge's target takes its homes at an edge after the loop.
            if self.cr.lv.late_index(self.cr.lv.order[self.cr.pos as usize], ed) != NONE {
                continue;
            }
            self.seg_edge(ed);
            let tb = b.blocks[b.edge_target(ed) as usize];
            for q in 0..tb.param_len as u32 {
                let x = ni + tb.param_start + q;
                self.param_home(x);
            }
        }
    }

    // The home of block parameter value index `x`, chosen at the first edge into its block: the plan's
    // register, else a stack slot.
    fn param_home(self: &mut Self, x: u32) {
        // The plan's register, which the edges write: its block's start binds the parameter. A temporary
        // leaves it first.
        if self.cr.lv.seg_val(x) {
            let s = self.cr.lv.seg_of(x, self.cr.lv.pos[self.cr.lv.def_blk[x as usize] as usize]);
            if s != NONE {
                if !self.cr.stubbing {
                    self.vacate_live(self.cr.seg_reg[s as usize]);
                }
                return;
            }
        }
        if self.cr.va[x as usize].home != H_NONE {
            return;
        }
        let t = self.cr.xty(x);
        let px = back_share(self.cr.b(), &self.cr.lv, &self.cr.va, x);
        if px != NONE {
            // The header parameter keeps the slot: its range holds this block's.
            let pva = self.cr.va[px as usize];
            let va = self.cr.va.index_mut(x as usize);
            va.home = pva.home;
            va.dirty = false;
            va.off = pva.off;
            self.cr.shared.push(x);
            return;
        }
        let n = type_bytes(t, self.cr.ptr);
        let off = self.cr.slot_alloc(n, type_align(t, self.cr.ptr));
        self.cr.va.index_mut(x as usize).home = H_SLOT;
        self.cr.va.index_mut(x as usize).off = off as i32;
    }

    // The location value index `x` is read from now.
    const fn loc_of(self: &Self, x: u32) Lc {
        return place::loc_of(&self.cr.va, x, a::SP as u8, self.arg_base() as u8);
    }

    // Move edge `e`'s arguments into its target's parameter homes. Shrink-wrapped, moves that need the
    // frame, from a block without it (an edge `entry_code` was not asked for), make the try fail.
    fn edge_moves(self: &mut Self, e: u32) {
        if !self.edge_list(e) {
            return;
        }
        if !self.framing && self.frame_edge(e) && self.frame_moves() {
            self.shrink_bad = true;
        }
        resolve_moves(self);
    }

    // Whether edge `e` goes from a block without the frame into one that sets it up (`shrink`).
    const fn frame_edge(self: &Self, e: u32) bool {
        let k = self.cr.b().edge_target(e);
        return self.crosses(k) && self.cr.lv.after[k as usize];
    }

    // Whether a pending move (`mv`) needs the frame: it writes a callee-saved register, which the frame's
    // setup saves, or reads or writes the stack.
    const fn frame_moves(self: &Self) bool {
        for i in 0..self.mv.len() {
            let m = self.mv[i];
            if m.src.kind == LC_MEM || m.dst.kind == LC_MEM || m.dst.kind == LC_REG && (bit(m.dst.reg) & (XFIX | vfix())) != 0 {
                return true;
            }
        }
        return false;
    }

    // Edge `e` into the framed code, when its moves need the frame (`frame_moves`): the moves and the jump
    // to its target, made now for the code that starts the framed code (`ecode`, `entry_flush`): the edge's
    // branch goes there, through the frame's setup. That code's place as a block (`blk_at`); NONE when
    // the moves stay with the branch.
    fn entry_code(self: &mut Self, e: u32) u32 {
        if !self.frame_edge(e) || !self.edge_list(e) || !self.frame_moves() {
            return NONE;
        }
        let at = self.blk_at.len() as u32;
        self.blk_at.push(NONE);
        self.eat.push(self.ecode.len() as u32);
        let code = replace(&mut self.code, replace(&mut self.ecode, Vector::<u32>::new()));
        let nf = self.fix.len();
        let nr = self.rels.len();
        // No position of the block's code is one of this code's.
        let (zat, arr_at, landed) = (self.zat, self.arr_at, self.landed);
        self.zat = NONE;
        self.arr_at = NONE;
        self.landed = NONE;
        // The edge alone enters its target: an argument register a move reads, and none writes, still
        // holds the moved value when the target starts (`left`).
        let k = self.cr.b().edge_target(e);
        if self.cr.lv.npred[k as usize] == 1 {
            for i in 0..self.mv.len() {
                let m = self.mv[i];
                let mut kept = m.src.kind == LC_REG && m.src.reg <= 8 && m.dst.kind == LC_REG && m.dst.val != NONE;
                for j in 0..self.mv.len() {
                    kept = kept && !(self.mv[j].dst.kind == LC_REG && self.mv[j].dst.reg == m.src.reg);
                }
                if kept {
                    self.left.push((k, m.src.reg, m.dst.val));
                }
            }
        }
        self.framing = true;
        resolve_moves(self);
        self.goto(k, true);
        self.framing = false;
        self.zat = zat;
        self.arr_at = arr_at;
        self.landed = landed;
        for j in nf..self.fix.len() {
            self.efix.push(self.fix[j]);
        }
        self.fix.truncate(nf);
        for j in nr..self.rels.len() {
            self.erels.push(self.rels[j]);
        }
        self.rels.truncate(nr);
        self.ecode = replace(&mut self.code, code);
        return at;
    }

    // The code edge `e`'s branch goes to in place of its target, as a block (`blk_at`): a late edge's stub
    // past the blocks (`lv::Live::late`), or the moves that wait for the frame (`entry_code`). NONE: its
    // target.
    fn stub_of(self: &mut Self, e: u32) u32 {
        let li = self.cr.lv.late_index(self.cr.lv.order[self.cr.pos as usize], e);
        if li != NONE {
            return self.cr.b().blocks.len() as u32 + li;
        }
        return self.entry_code(e);
    }

    // Edge `e`'s moves and the jump to its target (`force`: also when the target follows).
    fn edge_jump(self: &mut Self, e: u32, force: bool) {
        let s = self.entry_code(e);
        if s != NONE {
            self.goto(s, true);
            return;
        }
        self.edge_moves(e);
        self.goto(self.cr.b().edge_target(e), force);
    }

    // The pending moves (`mv`) of edge `e`: its arguments into its target's parameter homes, and the values
    // that enter a segment. Whether the edge may move.
    fn edge_list(self: &mut Self, e: u32) bool {
        let b = self.cr.b();
        let n = b.edge_nargs(e);
        if n == 0 && !self.cr.seg_enters(e) {
            return false;
        }
        let tb = b.blocks[b.edge_target(e) as usize];
        let ni = b.insts.len() as u32;
        self.mv.truncate(0);
        for q in 0..n {
            let px = ni + tb.param_start + q;
            self.param_home(px);
            let av = b.edge_arg(e, q);
            let ax = self.cr.vx(av);
            // Passed to itself, it stays, but a parameter with segments that is not where its block holds it.
            if ax == px && !self.cr.seg_moved(px) {
                continue;
            }
            let t = self.cr.xty(px);
            let pva = self.cr.pva(px);
            let dst = if pva.home == H_FIXED {
                Lc { kind: LC_REG, reg: pva.reg, off: 0, val: px }
            } else {
                Lc { kind: LC_MEM, reg: a::SP as u8, off: pva.off, val: px }
            };
            // A home the argument shares (`back_share`, `step_slot`) already holds it.
            let src = self.loc_of(ax);
            let ava = self.cr.va[ax as usize];
            if src.kind == dst.kind && src.reg == dst.reg && src.off == dst.off && src.kind != LC_VAL || dst.kind == LC_MEM && ava.home == H_SLOT && ava.off == dst.off && !ava.dirty {
                continue;
            }
            self.mv.push(
                Mv { src: src, dst: dst, v: is_v(t) || in_mem(t), bytes: type_bytes(t, self.cr.ptr), done: false },
            );
        }
        self.cr.seg_moves(e, a::SP as u8, self.arg_base() as u8, &mut self.mv);
        return true;
    }

    // The value of value index `x` (an instruction or a parameter).
    const fn xval(self: &Self, x: u32) Value {
        let ni = self.cr.b().insts.len() as u32;
        if x < ni {
            return x;
        }
        return VPARAM | x - ni;
    }

    // Copy `n` bytes from `sb` + `so` to `db` + `do` (registers or sp) through x16 and v30.
    fn copy_mem(self: &mut Self, db: u32, do0: i64, sb: u32, so0: i64, n: u32) {
        let mut at: u32 = 0;
        // Chunks of 32 (one LDP and one STP of q30 and q31, as clang's, where the pair forms reach both
        // offsets), 16, 8, 4, 2 and 1 bytes: at most n / 16 + 4 steps.
        while at < n {
            let left = n - at;
            if left >= 32 && qpair_fits(so0 + at as i64) && qpair_fits(do0 + at as i64) {
                self.frame_use(sb);
                self.frame_use(db);
                self.emit(a::ldstp(a::M_VQ, true, 2, 30, 31, sb, (so0 + at as i64) as i32));
                self.emit(a::ldstp(a::M_VQ, false, 2, 30, 31, db, (do0 + at as i64) as i32));
                at += 32;
                continue;
            }
            let step = chunk(left, 16);
            let m = ast::pick(step == 16, a::M_VQ, size_kind(step));
            let r = if m == a::M_VQ {
                V0 + 30
            } else {
                a::IP0 as u8
            };
            self.mem(m, true, r, sb, so0 + at as i64);
            self.mem(m, false, r, db, do0 + at as i64);
            at += step;
        }
    }

    // Store register part `pa` (an argument or result register) to memory at `base` + `off`.
    fn store_part(self: &mut Self, pa: ab::Part, base: u32, off: i64) {
        if pa.v {
            let m = if pa.size == 4 {
                a::M_VS
            } else if pa.size == 8 {
                a::M_VD
            } else {
                a::M_VQ
            };
            self.mem(m, false, V0 + pa.reg, base, off);
            return;
        }
        self.store_bytes(pa.reg, base, off, pa.size);
    }

    // Load register part `pa` from memory at `base` + `off`.
    fn load_part(self: &mut Self, pa: ab::Part, base: u32, off: i64) {
        if pa.v {
            let m = if pa.size == 4 {
                a::M_VS
            } else if pa.size == 8 {
                a::M_VD
            } else {
                a::M_VQ
            };
            self.mem(m, true, V0 + pa.reg, base, off);
            return;
        }
        self.load_bytes(pa.reg, base, off, pa.size);
    }

    // Store the low `n` (1 to 8) bytes of x register `r`; x16 holds the shifted pieces of an odd size.
    fn store_bytes(self: &mut Self, r: u8, base: u32, off: i64, n: u32) {
        if n == 1 || n == 2 || n == 4 || n == 8 {
            self.mem(size_kind(n), false, r, base, off);
            return;
        }
        let mut at: u32 = 0;
        let mut src = r;
        // Pieces of 4, 2, then 1 bytes.
        for _ in 0..3 {
            let left = n - at;
            if left == 0 {
                break;
            }
            let step = chunk(left, 4);
            self.mem(size_kind(step), false, src, base, off + at as i64);
            at += step;
            if at < n {
                self.emit(a::lsr_imm(true, a::IP0, src, 8 * step));
                src = a::IP0 as u8;
            }
        }
    }

    // Load `n` (1 to 8) bytes into x register `r`, zero-extended; x16 holds the upper pieces of an odd
    // size.
    fn load_bytes(self: &mut Self, r: u8, base: u32, off: i64, n: u32) {
        if n == 1 || n == 2 || n == 4 || n == 8 {
            self.mem(size_kind(n), true, r, base, off);
            return;
        }
        let mut at: u32 = 0;
        // Pieces of 4, 2, then 1 bytes.
        for _ in 0..3 {
            let left = n - at;
            if left == 0 {
                break;
            }
            let step = chunk(left, 4);
            if at == 0 {
                self.mem(size_kind(step), true, r, base, off);
            } else {
                self.mem(size_kind(step), true, a::IP0 as u8, base, off + at as i64);
                self.emit(a::logic_reg(true, 1, false, r, r, a::IP0, 0, 8 * at));
            }
            at += step;
        }
    }
}

// The access kind of an `n`-byte integer (1, 2, 4 or 8).
const fn size_kind(n: u32) u32 {
    if n == 1 {
        return a::M_B;
    }
    if n == 2 {
        return a::M_H;
    }
    return ast::pick(n == 4, a::M_W, a::M_X);
}

// ---- Instructions ----

// The arm64 condition of integer comparison `c`.
const fn icond(c: u16) u32 {
    let cc: [u32; 10] = [a::EQ, a::NE, a::LT, a::LE, a::GT, a::GE, a::LO, a::LS, a::HI, a::HS];
    return cc[(c as usize).min(9)];
}

// The arm64 condition of float comparison `c` after FCMP; a second one ORs in (`*c2`) for `one` and
// `ueq`, else NONE.
const fn fcond(c: u16, c2: &mut u32) u32 {
    *c2 = NONE;
    if c == C_OEQ {
        return a::EQ;
    }
    if c == C_UNE {
        return a::NE;
    }
    if c == C_OLT {
        return a::MI;
    }
    if c == C_OLE {
        return a::LS;
    }
    if c == C_OGT {
        return a::GT;
    }
    if c == C_OGE {
        return a::GE;
    }
    if c == C_UNO {
        return a::VS;
    }
    if c == C_ONE {
        *c2 = a::GT;
        return a::MI;
    }
    // C_UEQ
    *c2 = a::VS;
    return a::EQ;
}

// Whether comparison `c` orders signed integers.
const fn signed_cond(c: u16) bool {
    return c >= C_SLT && c <= C_SGE;
}

extend Gen {
    // Compile instruction `i`. False (with `err`) when it is outside what the generator compiles.
    fn inst(self: &mut Self, i: u32) bool {
        let t = self.cr.b().insts[i as usize];
        let op = t.op;
        if self.cr.va[i as usize].home == H_REMAT {
            return true;
        }
        if self.cr.lv.seen(i) != i {
            return true; // its readers read its value (`lv::FOLD_VIEW`)
        }
        if op == O_FCONST {
            let r = self.def(i);
            self.fconst(r, t.ty == T_F64, t.b as u64 << 32 | t.a as u64);
            return true;
        }
        if op == O_ICONST {
            let r = self.def(i);
            self.mov_imm(r, t.b as u64 << 32 | t.a as u64, type_bytes(t.ty, self.cr.ptr) == 8);
            return true;
        }
        if (op == O_SPLAT || op == O_WCONST) && self.cr.lv.pfold[i as usize] {
            // Its shifts take it as an immediate (`lv::FOLD_VSHIMM_ALL`), or the masked loads it is the
            // fallback of zero their other lanes themselves (`lv::FOLD_PRED`).
            return true;
        }
        if op == O_VEXTRACT && self.cr.lv.pfold[i as usize] {
            return true; // its splat reads the lane (`lv::FOLD_LANE`)
        }
        if op == O_WCONST && in_vreg(t.ty) {
            self.wconst_reg(i, t);
            return true;
        }
        if op == O_WCONST {
            let off = self.cr.mdef(i);
            // A zero word is xzr's.
            for k in 0..t.b {
                let w = self.cr.b().words[(t.a + k) as usize];
                let r = if w == 0 {
                    a::ZR as u8
                } else {
                    a::IP0 as u8
                };
                if w != 0 {
                    self.mov_imm(r, w, true);
                }
                self.mem(a::M_X, false, r, a::SP, off + 8 * k as i64);
            }
            return true;
        }
        if op == O_SYMADDR && !self.tls_sym(t.a) {
            // An address a loop keeps in a register (`Live::loop_consts`).
            let rd = self.def(i);
            self.sym_addr(rd, t.a, t.b as i32);
            return true;
        }
        if op == O_SYMADDR {
            // A thread-local variable's address: the getter call clobbers x0.
            self.evict(0);
            self.cr.lock |= bit(0);
            self.sym_addr(0, t.a, t.b as i32);
            let x = self.cr.vx(i);
            if self.homed(x) {
                let rd = self.def(i);
                self.emit(a::mov_reg(true, rd, 0));
            } else {
                self.cr.bind(x, 0);
            }
            return true;
        }
        if op == O_SPLAT {
            self.splat(i, t);
            return true;
        }
        if op == O_VCMP {
            // Unless SVE selects read it alone (`lv::Live::pred_sels`).
            if !self.cr.lv.pfold[i as usize] {
                self.vcmp(i, t);
            }
            return true;
        }
        if op == O_VSEL {
            self.vsel(i, t);
            return true;
        }
        if op == O_VUNZIP {
            self.vunzip(i, t);
            return true;
        }
        if op == O_VSUMW {
            self.vsumw(i, t);
            return true;
        }
        if op == O_VDOT {
            self.vdot(i, t);
            return true;
        }
        if op == O_VMULW {
            // Unless a sum or difference accumulates it (`lv::FOLD_VMLA`).
            if !self.cr.lv.pfold[i as usize] {
                self.vmulw(i, t);
            }
            return true;
        }
        if op == O_VZIPLO || op == O_VZIPHI {
            // Unless a sum widens it (`lv::FOLD_VWADD`).
            if !self.cr.lv.pfold[i as usize] {
                self.vzip(i, t);
            }
            return true;
        }
        if op == O_VEXTRACT || op == O_VINSERT {
            self.vlane(i, t);
            return true;
        }
        if op == O_HTOF || op == O_FTOH {
            self.half_conv(i, t);
            return true;
        }
        // A sum with a carry (`lv::FOLD_ADC`): its folded sum computes nothing; it adds with the carry.
        if self.cr.lv.carry[i as usize] == lv::CARRY_PART {
            return true;
        }
        if self.cr.lv.carry[i as usize] == lv::CARRY_ADC || self.cr.lv.carry[i as usize] == lv::CARRY_ADCS {
            self.adc(i, t);
            return true;
        }
        if self.cr.lv.carry[i as usize] == lv::CARRY_JOIN {
            // Unless the next sum adds with it: the carry the flags hold.
            if !self.cr.lv.pfold[i as usize] {
                self.carry_set(i);
            }
            return true;
        }
        if op >= O_ADD && op <= O_NOT {
            let done = self.int_op(i, t);
            // A 32-bit operation (a `w` register's) clears the bits above.
            if t.ty == T_I32 && !self.cr.lv.pfold[i as usize] {
                self.cr.va.index_mut(i as usize).clean = true;
            }
            return done;
        }
        if op >= O_ADDO && op <= O_MULO {
            return self.ovf_op(i, t);
        }
        if op >= O_CLZ && op <= O_POPCNT {
            self.bit_count(i, t);
            return true;
        }
        if op == O_BITREV {
            // A 32-bit reversal puts the bits of a narrower type at the top: shifted down.
            let bits = type_bits(t.ty, self.cr.ptr);
            let r = self.reg(t.a) as u32;
            let rd = self.def_step(i) as u32;
            self.emit(a::dp1(bits == 64, a::DP1_RBIT, rd, r));
            if bits < 32 {
                self.emit(a::lsr_imm(false, rd, rd, 32 - bits));
            }
            // A 32-bit operation clears the bits above.
            self.cr.va.index_mut(i as usize).clean = bits < 64;
            return true;
        }
        if op == O_BSWAP {
            let bits = type_bits(t.ty, self.cr.ptr);
            let r = self.reg(t.a) as u32;
            let rd = self.def_step(i) as u32;
            let opc = if bits == 16 {
                a::DP1_REV16
            } else if bits == 32 {
                a::DP1_REV32
            } else {
                a::DP1_REV64
            };
            self.emit(a::dp1(bits == 64, opc, rd, r));
            return true;
        }
        if op == O_ICMP {
            return self.icmp(i, t);
        }
        if op == O_FCMP {
            if self.cr.lv.pfold[i as usize] {
                return true; // each select or branch on it compares (`folded_cmp`)
            }
            assert(!is_vec(self.cr.vt(t.a)), "a64gen: a vector comparison the verifier rejects");
            let d = self.cr.vt(t.a) == T_F64;
            let ra = self.reg(t.a);
            if self.fzero(t.b) {
                self.emit(a::fcmp_zero(d, ra - V0));
            } else {
                let rb = self.reg(t.b);
                self.emit(a::fcmp(d, ra - V0, rb - V0));
            }
            let mut c2: u32 = NONE;
            let c = fcond(t.aux, &mut c2);
            self.cond_value(i, c, c2);
            return true;
        }
        if op == O_FMA {
            let ra = self.reg(t.a);
            let rb = self.reg(t.b);
            let rc = self.reg(t.c);
            let rd = self.def_step(i);
            self.emit(a::fmadd(t.ty == T_F64, false, rd - V0, ra - V0, rb - V0, rc - V0));
            return true;
        }
        if op == O_MULHU || op == O_MULHS {
            if is_vec(t.ty) {
                self.vec_mulh(i, t);
                return true;
            }
            // 64 bits: UMULH or SMULH; fewer: the extended operands' 64-bit product (UMULL or SMULL, which
            // read 32 bits), shifted down.
            let bits = type_bits(t.ty, self.cr.ptr);
            let sgn = op == O_MULHS;
            if bits == 64 {
                let ra = self.reg(t.a);
                let rb = self.reg(t.b);
                let rd = self.def_step(i);
                self.emit(a::mulh(sgn, rd, ra, rb));
                return true;
            }
            let ra = if bits == 32 {
                self.reg(t.a)
            } else {
                self.ext(t.a, sgn, bits)
            };
            let rb = if bits == 32 {
                self.reg(t.b)
            } else {
                self.ext(t.b, sgn, bits)
            };
            let rd = self.def_step(i);
            self.emit(a::mull(sgn, rd, ra, rb));
            if sgn {
                self.emit(a::asr_imm(true, rd, rd, bits));
            } else {
                self.emit(a::lsr_imm(true, rd, rd, bits));
            }
            return true;
        }
        if op >= O_FADD && op <= O_FNEG || op == O_FSQRT {
            if is_vec(t.ty) {
                return self.vec_arith(i, t);
            }
            let d = t.ty == T_F64;
            if self.lane_pair(t) {
                // The two lanes of a vector (`lv::FOLD_LANE_PAIR`): FADDP (scalar), sz the lanes' size.
                let rv = self.vec_use(self.cr.b().insts[t.a as usize].a, V0 + 30);
                let rd = self.def_step(i);
                self.emit(0x7E30D800 | a::on(d, 1u32 << 22) | (rv - V0) as u32 << 5 | (rd - V0) as u32);
                return true;
            }
            let ra = self.reg(t.a);
            if op == O_FNEG || op == O_FSQRT {
                let rd = self.def_step(i);
                self.emit(
                    a::fp1(d, a::on(op == O_FNEG, a::FP_NEG) | a::on(op == O_FSQRT, a::FP_SQRT), rd - V0, ra - V0),
                );
                return true;
            }
            let rb = self.reg(t.b);
            let rd = self.def_step(i);
            let f = if op == O_FADD {
                a::FP_ADD
            } else if op == O_FSUB {
                a::FP_SUB
            } else if op == O_FMUL {
                a::FP_MUL
            } else {
                a::FP_DIV
            };
            if self.hform[i as usize] {
                self.emit(a::fp2_h(f, rd - V0, ra - V0, rb - V0));
                return true;
            }
            self.emit(a::fp2(d, f, rd - V0, ra - V0, rb - V0));
            return true;
        }
        if op >= O_SEXT && op <= O_INTTOPTR {
            return self.convert(i, t);
        }
        if op == O_PTRADD {
            return self.ptradd(i, t);
        }
        if op == O_LOAD {
            return self.load(i, t);
        }
        if op == O_STORE {
            return self.store(t);
        }
        if op == O_MEMCPY || op == O_MEMSET {
            return self.mem_block(i, t);
        }
        if op >= O_ALOAD && op <= O_FENCE {
            return self.atomic(i, t);
        }
        if op == O_SELECT {
            return self.select_op(i, t);
        }
        if op == O_RETADDR {
            let rd = self.def(i);
            self.mem(a::M_X, true, rd, a::FP, 8);
            return true;
        }
        if op == O_CALL || op == O_CALLIND {
            return self.call(i, t);
        }
        if op == O_VOP {
            return self.vop(i, t);
        }
        if op == O_VASTART {
            let ra = self.reg(t.a);
            self.add_off(a::IP0 as u8, a::FP, 16 + (self.cr.self_lay.named_bytes + 7 & ~7u32) as i64);
            self.mem(a::M_X, false, a::IP0 as u8, ra, 0);
            if self.va_save != NONE {
                // The standard `va_list`: the stack position, the ends of the two save areas, and the
                // negative offsets of the first variadic register in each.
                self.add_off(a::IP0 as u8, a::SP, self.va_save + 64);
                self.mem(a::M_X, false, a::IP0 as u8, ra, 8);
                self.add_off(a::IP0 as u8, a::SP, self.va_save + 192);
                self.mem(a::M_X, false, a::IP0 as u8, ra, 16);
                self.mov_imm(a::IP0 as u8, (-8 * (8 - self.cr.self_lay.named_gp as i64)) as u64, false);
                self.mem(a::M_W, false, a::IP0 as u8, ra, 24);
                self.mov_imm(a::IP0 as u8, (-16 * (8 - self.cr.self_lay.named_vr as i64)) as u64, false);
                self.mem(a::M_W, false, a::IP0 as u8, ra, 28);
            }
            return true;
        }
        if op == O_VAARG {
            return self.va_arg(i, t);
        }
        if op == O_SYS {
            return self.sys(i, t);
        }
        if op == O_ASM {
            // Its clobbers may take the predicates.
            self.pv = VNONE;
            self.pa = VNONE;
            return self.asm_inst(i, t);
        }
        if op == O_VAEND {
            return true;
        }
        return self.terminator(i, t);
    }

    // Store vector `v` to its home when its register holds what the home lacks.
    fn sync(self: &mut Self, v: Value) {
        if in_vreg(self.cr.vt(v)) {
            self.spill(self.cr.vx(v));
        }
    }

    // Where memory value `v` is: a base register and offset; a vector whose register holds what its home
    // lacks is stored there first.
    fn mloc(self: &mut Self, v: Value) (u32, i64) {
        self.spill(self.cr.vx(v));
        let va = self.cr.va[self.cr.vx(v) as usize];
        if va.home == H_ARG {
            return (self.arg_base(), va.off);
        }
        // In the caller's memory (`ref_home`): only a store reads it, whose address is in no scratch register.
        if va.home == H_REF {
            self.mem(a::M_X, true, (a::IP0 + 1) as u8, a::SP, va.off);
            return (a::IP0 + 1, 0);
        }
        assert(va.home == H_SLOT, "a64gen: a memory value without a slot");
        return (a::SP, va.off);
    }

    // Whether address `v` is a slot or frame address no register holds (`addr`'s folds), with the frame's
    // register and the offset; else false, x17 and 0 (the caller puts `v` there).
    const fn frame_addr(self: &Self, v: Value) (bool, u32, i64) {
        let x = self.cr.vx(v);
        let va = self.cr.va[x as usize];
        if va.home == H_SPADDR {
            return (true, a::SP, va.off);
        }
        if va.home == H_FPADDR {
            return (true, a::FP, va.off);
        }
        if va.home == H_REMAT && va.reg == NOREG && (v & (VPARAM | VFLAG)) == 0 {
            let it = self.cr.b().insts[v as usize];
            if it.op == O_SLOTADDR && self.salias[it.a as usize] == NONE {
                return (true, a::SP, self.slot_off[it.a as usize]);
            }
        }
        return (false, a::IP1, 0);
    }

    // The address `v` + `off` as a base register and an offset: a slot or frame address folds in.
    fn addr(self: &mut Self, v: Value, off: i64) (u32, i64) {
        let x = self.cr.vx(v);
        let va = self.cr.va[x as usize];
        if va.home == H_SPADDR {
            return (a::SP, va.off as i64 + off);
        }
        if va.home == H_FPADDR {
            return (a::FP, va.off as i64 + off);
        }
        if va.home == H_REMAT && va.reg == NOREG {
            let it = self.cr.b().insts[v as usize];
            if it.op == O_SLOTADDR && self.salias[it.a as usize] != NONE {
                return self.slot_mem(it.a, off);
            }
            if it.op == O_SLOTADDR {
                return (a::SP, self.slot_off[it.a as usize] as i64 + off);
            }
        }
        return (self.reg(v), off);
    }

    // Value `v` (an integer of `bits` bits, 8 or 16) in a register extended to 32 bits: a constant moved
    // in as its extension (`materialize_ext`).
    fn ext(self: &mut Self, v: Value, signed: bool, bits: u32) u8 {
        let mut k: u64 = 0;
        if self.cr.const_of(v, &mut k) {
            let d = self.tmp(false);
            self.materialize_ext(v, d, signed, bits);
            return d;
        }
        let s = self.cr.narrow_src(v);
        let r = self.reg(s);
        let x = self.cr.vx(v);
        if s == v && (!signed && self.cr.va[x as usize].clean && !self.cr.narrow(v) || self.arrived_ext(v, signed)) {
            return r;
        }
        // The value's own register, whose bits above the value's are no value: extended in place, once for
        // every reader after this one. They are all in this block (a later block's reader may come by
        // another path), or the value is in the plan's register in the block that defines it: every later
        // reader comes through here, and the value stays extended where the plan moves it (`place::Core::
        // seg_in`; its stack home is read back extended). Not a parameter that arrived sign-extended, which
        // its signed readers take as it is.
        let here = self.cr.lv.end[x as usize] == self.cr.pos || self.cr.va[x as usize].home == H_FIXED && self.cr.lv.def_blk[x as usize] == self.cr.lv.order[self.cr.pos as usize];
        if s == v && !signed && self.cr.va[x as usize].reg == r && here && !self.arrived_ext(v, true) && !self.cr.narrow(
            v,
        ) {
            self.emit(a::uxt(r, r, bits));
            self.cr.va.index_mut(x as usize).clean = true;
            return r;
        }
        let d = self.tmp(false);
        if signed {
            self.emit(a::sxt(false, d, r, bits));
        } else {
            self.emit(a::uxt(d, r, bits));
        }
        return d;
    }

    // Whether `v` is an entry parameter of 8 or 16 bits in a register that the caller extended to 32 bits as
    // `signed` asks (Apple's arm64 convention: sign-extended when the signature says so, `SIG_SEXT`, else
    // zero-extended).
    const fn arrived_ext(self: &Self, v: Value, signed: bool) bool {
        if !self.apple || (v & (VPARAM | VFLAG)) != VPARAM {
            return false;
        }
        let b = self.cr.b();
        let k = (v & ~VPARAM) as usize;
        let np = b.pool[b.sig as usize] as usize;
        if k >= np || b.blocks[0].param_start != 0 || k >= b.blocks[0].param_len as usize || self.cr.self_lay.locs[k].kind != ab::L_REG {
            return false;
        }
        let f = b.pool[b.sig as usize + 3 + k];
        let ty = self.cr.vt(v);
        return (ty == T_I8 || ty == T_I16) && (f & AGG) == 0 && (f & SIG_SEXT) != 0 == signed;
    }

    // Whether the next instruction of the block reads value `x` (its only use) as a condition: a `br` or
    // a `select`.
    const fn fusable(self: &Self, i: u32, v: Value) bool {
        let x = self.cr.vx(v);
        if self.cr.lv.uses[x as usize] != 1 {
            return false;
        }
        return self.cr.next_reads(i, v);
    }

    // The result of comparison instruction `i` is condition `c` (or `c2`): left in the flags for the
    // next instruction, or set into the value's register.
    fn cond_value(self: &mut Self, i: u32, c: u32, c2: u32) {
        if c2 == NONE && self.fusable(i, i) {
            self.cond = Cond { inst: self.cr.vx(i), cc: c };
            return;
        }
        // The compare read the operands: a dying one's register or a temporary (a constant it built) may take
        // the flag.
        self.cr.lock &= ~self.cr.tmps;
        self.cr.tmps = 0;
        let rd = self.def_step(i);
        self.emit(a::cset(false, rd, c));
        if c2 != NONE {
            self.emit(a::csel(false, 0, 1, rd, rd, a::ZR, a::invert(c2)));
        } else if self.cr.next_reads(i, i) {
            // The value has other uses; the branch or select after reads the flags all the same.
            self.cond = Cond { inst: self.cr.vx(i), cc: c };
        }
        self.cr.va.index_mut(i as usize).clean = true;
    }

    fn icmp(self: &mut Self, i: u32, t: Inst) bool {
        if self.cr.lv.pfold[i as usize] {
            return true; // each select or branch on it compares (`folded_cmp`)
        }
        let ty = self.cr.vt(t.a);
        assert(!is_vec(ty), "a64gen: a vector comparison the verifier rejects");
        if ty == T_I128 {
            return self.icmp128(i, t);
        }
        let c = self.compare(t);
        self.cond_value(i, c, NONE);
        return true;
    }

    // The flags of the comparison condition value `v` folds into its select or branch (`lv::FOLD_CMP`),
    // set here; NONE when it does not fold. A comparison an earlier select of the block made, with no
    // write of the flags since, is not made again.
    fn folded_cmp(self: &mut Self, v: Value) u32 {
        if (v & (VPARAM | VFLAG)) != 0 || !self.cr.lv.pfold[v as usize] {
            return NONE;
        }
        if self.btest_x == self.cr.vx(v) && self.flags_kept(self.btest_at, self.btest_w) {
            return self.btest_cc;
        }
        let cc = if self.cr.lv.conj[v as usize] != 0 {
            self.conj_flags(v)
        } else {
            self.compare(self.cr.b().insts[v as usize])
        };
        self.tested(self.cr.vx(v), cc);
        return cc;
    }

    // The flags hold condition `cc` of value index `x` from the instruction just written on.
    const fn tested(self: &mut Self, x: u32, cc: u32) {
        self.btest_x = x;
        self.btest_at = self.code.len() as u32 - 1;
        self.btest_w = self.code[self.btest_at as usize];
        self.btest_cc = cc;
    }

    // The flags of `and` or `or` `v` of flags folded into conditional comparisons (`lv::FOLD_CCMP`): its
    // chain operand's flags (or its first comparison's), then its comparison when they let it run (`ccmp`),
    // else flags that decide it (false for an `and`, true for an `or`). The condition on them. Each
    // comparison's operands stay locked until it is emitted only: a chain of CCMP_MAX comparisons of
    // spilled values would lock two registers each, past the ones `alloc` has. A later load or spill
    // between two comparisons leaves the flags as they are.
    fn conj_flags(self: &mut Self, v: Value) u32 {
        let l0 = self.cr.lock;
        let t = self.cr.b().insts[v as usize];
        let b_leaf = self.cr.lv.conj[t.b as usize] == 0;
        // A `tst` (a comparison of a folded `and`) compares first: no conditional comparison tests bits.
        let b_tst = (t.b & (VPARAM | VFLAG)) == 0 && {
            let x = self.cr.b().insts[t.b as usize];
            (x.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[x.a as usize] && self.cr.b().insts[x.a as usize].op == O_AND
        };
        let (first, leaf) = if b_leaf && !b_tst {
            (t.a, t.b)
        } else {
            (t.b, t.a)
        };
        let c1 = if self.cr.lv.conj[first as usize] != 0 {
            self.conj_flags(first)
        } else {
            self.compare(self.cr.b().insts[first as usize])
        };
        let l = self.cr.b().insts[leaf as usize];
        // The leaf's extensions free after its comparison: a long chain's temporaries do not add up.
        let t0 = self.cr.tmps;
        let c = l.aux;
        let ty = self.cr.vt(l.a);
        let bits = type_bits(ty, self.cr.ptr);
        let sf = bits == 64;
        let signed = signed_cond(c);
        let ra = if bits < 32 {
            self.ext(l.a, signed, bits)
        } else {
            self.reg(l.a)
        } as u32;
        let lc = icond(c);
        let and = t.op == O_AND;
        let run = if and {
            c1
        } else {
            a::invert(c1)
        };
        let nzcv = if and {
            a::nzcv_for(a::invert(lc))
        } else {
            a::nzcv_for(lc)
        };
        let mut k: u64 = 0;
        if self.cr.const_of(l.b, &mut k) {
            let kv: i64 = if signed {
                sign_extend(k, bits)
            } else {
                k as i64
            };
            if kv >= 0 && kv < 32 || kv < 0 && kv > -32 {
                let m = if kv < 0 {
                    -kv
                } else {
                    kv
                };
                self.emit(a::ccmp(sf, kv < 0, true, ra, m as u32, nzcv, run));
                self.cr.tmps = t0;
                self.cr.lock = l0;
                return lc;
            }
        }
        let rb = if bits < 32 {
            self.ext(l.b, signed, bits)
        } else {
            self.reg(l.b)
        } as u32;
        self.emit(a::ccmp(sf, false, false, ra, rb, nzcv, run));
        self.cr.tmps = t0;
        self.cr.lock = l0;
        return lc;
    }

    // How a use extends value `v`, a 64-bit extension of a 32-bit value that folds into its uses
    // (`lv::FOLD_XUSE`, `lv::FOLD_XIDX`): 2 `uxtw`, 6 `sxtw` (`a::addsub_ext`'s option); 0 when `v` is none.
    const fn ext_use(self: &Self, v: Value) u32 {
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || !self.cr.lv.pfold[v as usize] {
            return 0;
        }
        let x = self.cr.b().insts[v as usize];
        if x.op != O_ZEXT && x.op != O_SEXT || x.ty != T_I64 || self.cr.vt(x.a) != T_I32 {
            return 0;
        }
        return ast::pick(x.op == O_ZEXT, 2u32, 6u32);
    }

    // Comparison `t` of integers of at most 64 bits, or of scalar floats, into the flags: its condition. A folded `and` compared
    // with 0 is a test (`lv::FOLD_TST`).
    fn compare(self: &mut Self, t: Inst) u32 {
        // A float comparison of one condition (`lv::FOLD_FCMP`).
        if t.op == O_FCMP {
            let d = self.cr.vt(t.a) == T_F64;
            let ra = self.reg(t.a);
            if self.fzero(t.b) {
                self.emit(a::fcmp_zero(d, ra - V0));
            } else {
                let rb = self.reg(t.b);
                self.emit(a::fcmp(d, ra - V0, rb - V0));
            }
            let mut c2: u32 = NONE;
            return fcond(t.aux, &mut c2);
        }
        let c = t.aux;
        let ty = self.cr.vt(t.a);
        let bits = type_bits(ty, self.cr.ptr);
        if (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] && self.cr.b().insts[t.a as usize].op == O_AND {
            let n = self.cr.b().insts[t.a as usize];
            let ra = self.reg(n.a);
            let mut m: u64 = 0;
            let li = if self.cr.const_of(n.b, &mut m) {
                a::logical_imm(m, bits == 64)
            } else {
                0xFFFFFFFFu32
            };
            if li != 0xFFFFFFFF {
                self.emit_cmp(a::logic_imm(bits == 64, 3, a::ZR, ra, li));
            } else {
                let rb = self.reg(n.b);
                self.emit_cmp(a::logic_reg(bits == 64, 3, false, a::ZR, ra, rb, 0, 0));
            }
            return icond(c);
        }
        // An operand that is a folded extension of a 32-bit value (`lv::FOLD_XUSE`): the comparison extends
        // its register, as the second operand (the conditions mirrored when it is the first).
        let xb = self.ext_use(t.b);
        if xb != 0 {
            let ra = self.reg(t.a);
            let rm = self.reg(self.cr.b().insts[t.b as usize].a);
            self.emit_cmp(a::addsub_ext(true, 1, true, a::ZR, ra, rm, xb, 0));
            return icond(c);
        }
        let xa = self.ext_use(t.a);
        if xa != 0 {
            let rb = self.reg(t.b);
            let rm = self.reg(self.cr.b().insts[t.a as usize].a);
            self.emit_cmp(a::addsub_ext(true, 1, true, a::ZR, rb, rm, xa, 0));
            return icond(mirror(c));
        }
        let sf = bits == 64;
        let small = bits < 32;
        let signed = signed_cond(c);
        let mut k: u64 = 0;
        // A narrow value's equality with 0 tests its low bits (`tst`), with no extension.
        if small && (c == C_EQ || c == C_NE) && self.cr.const_of(t.b, &mut k) && (k & (1u64 << bits as u64) - 1) == 0 {
            let r = self.reg(self.cr.narrow_src(t.a));
            self.emit_cmp(a::logic_imm(false, 3, a::ZR, r, a::logical_imm((1u64 << bits as u64) - 1, false)));
            return icond(c);
        }
        let ra = if small {
            self.ext(t.a, signed, bits)
        } else {
            self.reg(t.a)
        };
        if self.cr.const_of(t.b, &mut k) {
            let kv: i64 = if signed {
                sign_extend(k, bits)
            } else {
                k as i64
            };
            if kv == 0 {
                let fc = self.set_flags(ra, sf, c);
                if fc != NONE {
                    return fc;
                }
            }
            if kv >= 0 && kv < 4096 {
                self.emit_cmp(a::cmp_imm(sf, ra, kv as u32));
                return icond(c);
            }
            if kv < 0 && kv > -4096 {
                self.emit_cmp(a::cmn_imm(sf, ra, (-kv) as u32));
                return icond(c);
            }
            // An unsigned or equality constant of the register's width whose negation is small: `cmn` adds
            // that negation, which sets every flag `cmp` with the constant would (`x + n` carries exactly
            // when `x >= 2^w - n`).
            let neg = 0u64.wrapping_sub(k) & mask_of(bits);
            if !signed && !small && neg != 0 && neg < 4096 {
                self.emit_cmp(a::cmn_imm(sf, ra, neg as u32));
                return icond(c);
            }
            // An unsigned bound at a power of two, which no `cmp` immediate holds: `x > 2^j - 1` and
            // `x >= 2^j` hold when a bit from j up is set, a run of ones `tst` takes (LLVM's lowering).
            let m = mask_of(bits);
            let lo = ast::pick(c == C_UGT || c == C_ULE, k, k.wrapping_sub(1));
            if (c == C_UGT || c == C_ULE || c == C_UGE || c == C_ULT) && k >= 4096 && k <= m && lo < m && (lo & lo + 1) == 0 {
                self.emit_cmp(a::logic_imm(sf, 3, a::ZR, ra, a::logical_imm(m & ~lo, sf)));
                return icond(ast::pick(c == C_UGT || c == C_UGE, C_NE, C_EQ));
            }
        }
        let rb = if small {
            self.ext(t.b, signed, bits)
        } else {
            self.reg(t.b)
        };
        // The block's last instruction subtracted these registers (either way): it sets the flags (`subs`).
        let n = self.code.len();
        let bk = self.cr.lv.order[self.cr.pos as usize];
        if !small && n != 0 && self.blk_at[bk as usize] < n as u32 {
            let w = self.code[n - 1];
            let rd = w & 31;
            let (rn, rm) = (w >> 5 & 31, w >> 16 & 31);
            let sub = (w & 0xFFE0FC00) == (a::addsub_reg(sf, 1, false, 0, 0, 0, 0, 0) & 0xFFE0FC00);
            if sub && rd != 31 && rd != ra as u32 && rd != rb as u32 && (rn == ra as u32 && rm == rb as u32 || rn == rb as u32 && rm == ra as u32) {
                self.code[n - 1] = w | 1u32 << 29;
                return icond(
                    if rn == ra as u32 {
                        c
                    } else {
                        mirror(c)
                    },
                );
            }
        }
        self.emit_cmp(a::addsub_reg(sf, 1, true, a::ZR, ra, rb, 0, 0));
        return icond(c);
    }

    // A comparison of register `r` (64 bits: `sf`) with 0 under condition `c`, when the block's last
    // instruction wrote `r` by an `add`, `sub`, `and` or `bic`: that instruction sets the flags in its place
    // (`adds`, `subs`, `ands`, `bics`), and the condition on them is returned; NONE when it does not apply.
    // An addition or subtraction may set V, so only `==`, `!=`, `< 0` (MI) and `>= 0` (PL) read its
    // flags; a logical one clears V, so every signed condition does.
    const fn set_flags(self: &mut Self, r: u32, sf: bool, c: u16) u32 {
        let k = self.cr.lv.order[self.cr.pos as usize];
        let n = self.code.len();
        if n == 0 || self.blk_at[k as usize] >= n as u32 {
            return NONE;
        }
        let w = self.code[n - 1];
        if (w & 31) != r || r == 31 || w >> 31 != 0 != sf {
            return NONE;
        }
        let arith = (w & 0x3F200000) == 0x0B000000 || (w & 0x3F800000) == 0x11000000;
        let logic = (w & 0x7F000000) == 0x0A000000 || (w & 0x7F800000) == 0x12000000;
        let cc = if c == C_EQ || c == C_NE {
            icond(c)
        } else if c == C_SLT && arith {
            a::MI
        } else if c == C_SGE && arith {
            a::PL
        } else if (c == C_SLT || c == C_SLE || c == C_SGT || c == C_SGE) && logic {
            icond(c)
        } else {
            NONE
        };
        if cc == NONE || !arith && !logic {
            return NONE;
        }
        // The S bit of an addition or subtraction, opc 11 (ANDS) of a logical operation.
        self.code[n - 1] = w | ast::pick(arith, 0x20000000u32, 0x60000000u32);
        return cc;
    }

    // Compare `w`, unless it starts a block whose one predecessor ends with `w` and a `b.cond` (to
    // elsewhere, falling through here): the flags hold its result already.
    fn emit_cmp(self: &mut Self, w: u32) {
        let k = self.cr.lv.order[self.cr.pos as usize];
        let n = self.code.len();
        let nf = self.fix.len();
        if self.blk_at[k as usize] == n as u32 && self.cr.lv.npred[k as usize] == 1 && n >= 2 && self.code[n - 2] == w && (self.code[n - 1] & 0xFF000010) == 0x54000000 && nf != 0 && (self.fix[nf - 1] >> 32) as usize == n - 1 {
            return;
        }
        // The same comparison earlier in the block, only conditional selects and moves since (a `cset`
        // reads the flags), none of which writes its operands: the flags hold.
        let rn = w >> 5 & 31;
        let rm = w >> 16 & 31;
        let mut q = n;
        while q > self.blk_at[k as usize] as usize && n - q < 8 {
            q -= 1;
            let c = self.code[q];
            if c == w {
                return;
            }
            let csel = (c & 0x1FE00000) == 0x1A800000;
            let movw = (c & 0x1F800000) == 0x12800000;
            let mov = (c & 0x7F200000) == 0x2A000000;
            if !csel && !movw && !mov || (c & 31) == rn || (c & 31) == rm {
                break;
            }
        }
        self.emit(w);
    }

    // An i128 comparison: equality by XOR, order by a 128-bit subtraction (operands swapped for `>` and
    // `<=`).
    fn icmp128(self: &mut Self, i: u32, t: Inst) bool {
        let c = t.aux;
        let (lo_a, hi_a) = self.load128(t.a);
        let (lo_b, hi_b) = self.load128(t.b);
        if c == C_EQ || c == C_NE {
            self.emit(a::logic_reg(true, 2, false, lo_a, lo_a, lo_b, 0, 0));
            self.emit(a::logic_reg(true, 2, false, hi_a, hi_a, hi_b, 0, 0));
            self.emit(a::logic_reg(true, 1, false, lo_a, lo_a, hi_a, 0, 0));
            self.emit(a::cmp_imm(true, lo_a, 0));
            self.cond_value(i, icond(c), NONE);
            return true;
        }
        let swap = c == C_SGT || c == C_SLE || c == C_UGT || c == C_ULE;
        let l1 = ast::pick(swap, lo_b, lo_a);
        let h1 = ast::pick(swap, hi_b, hi_a);
        let l2 = ast::pick(swap, lo_a, lo_b);
        let h2 = ast::pick(swap, hi_a, hi_b);
        self.emit(a::addsub_reg(true, 1, true, a::ZR, l1, l2, 0, 0));
        self.emit(a::adc(true, 1, true, a::ZR, h1, h2));
        let cc = if c == C_SLT || c == C_SGT {
            a::LT
        } else if c == C_SGE || c == C_SLE {
            a::GE
        } else if c == C_ULT || c == C_UGT {
            a::LO
        } else {
            a::HS
        };
        self.cond_value(i, cc, NONE);
        return true;
    }

    // Memory value `v` (an i128) into two temporaries: its low and high words.
    fn load128(self: &mut Self, v: Value) (u8, u8) {
        let lo = self.tmp(false);
        let hi = self.tmp(false);
        let (base, off) = self.mloc(v);
        self.mem(a::M_X, true, lo, base, off);
        self.mem(a::M_X, true, hi, base, off + 8);
        return (lo, hi);
    }

    // Store two words as i128 instruction `i`'s value.
    fn store128(self: &mut Self, i: u32, lo: u8, hi: u8) {
        let off = self.cr.mdef(i);
        self.mem(a::M_X, false, lo, a::SP, off);
        self.mem(a::M_X, false, hi, a::SP, off + 8);
    }

    // clz: CLZ; ctz: RBIT then CLZ; popcnt: CNT over the bytes in v30 (of 4 bytes but at 64 bits), summed
    // by ADDV. With FEAT_CSSC ctz and popcnt are CTZ and CNT of the general register. An operand under
    // 32 bits is zero-extended, but for ctz, whose bit set at the width (making 0 count the width) hides
    // the bits above it. The count, at most the width, is `clean`.
    fn bit_count(self: &mut Self, i: u32, t: Inst) {
        let bits = type_bits(t.ty, self.cr.ptr);
        let sf = bits == 64;
        let cssc = self.cpu().cssc;
        let mut r = if bits < 32 && t.op != O_CTZ {
            self.ext(t.a, false, bits) as u32
        } else {
            self.reg(t.a) as u32
        };
        if t.op == O_CTZ && bits < 32 {
            self.emit(a::logic_imm(false, 1, a::IP0, r, a::logical_imm(1u64 << bits as u64, false)));
            r = a::IP0;
        }
        let rd = self.def_step(i) as u32;
        self.cr.va.index_mut(i as usize).clean = true;
        if cssc && t.op != O_CLZ {
            self.emit(a::dp1(sf, ast::pick(t.op == O_CTZ, a::DP1_CTZ, a::DP1_CNT), rd, r));
            return;
        }
        if t.op == O_POPCNT {
            // A 32-bit move for a narrower count: the register's bits above 32 are no part of the value.
            self.emit(a::fmov_gv(sf, true, 30, r));
            self.emit(a::cnt8b(30, 30));
            self.emit(a::addv8b(30, 30));
            self.emit(a::fmov_gv(false, false, rd, 30));
            return;
        }
        if t.op == O_CTZ {
            self.emit(a::dp1(sf, a::DP1_RBIT, rd, r));
            r = rd;
        }
        self.emit(a::dp1(sf, a::DP1_CLZ, rd, r));
        if t.op == O_CLZ && bits < 32 {
            self.emit(a::addsub_imm(false, 1, false, rd, rd, 32 - bits, false));
        }
    }

    // The trailing zeros of 64-bit register `rn` into `rd`: CTZ with FEAT_CSSC, else RBIT then CLZ.
    fn ctz64(self: &mut Self, rd: u32, rn: u32) {
        if self.cpu().cssc {
            self.emit(a::dp1(true, a::DP1_CTZ, rd, rn));
            return;
        }
        self.emit(a::dp1(true, a::DP1_RBIT, rd, rn));
        self.emit(a::dp1(true, a::DP1_CLZ, rd, rd));
    }

    // The set bits of 64-bit register `rn` into `rd`: CNT with FEAT_CSSC, else CNT of its bytes in v30
    // summed by ADDV.
    fn popcnt64(self: &mut Self, rd: u32, rn: u32) {
        if self.cpu().cssc {
            self.emit(a::dp1(true, a::DP1_CNT, rd, rn));
            return;
        }
        self.emit(a::fmov_gv(true, true, 30, rn));
        self.emit(a::cnt8b(30, 30));
        self.emit(a::addv8b(30, 30));
        self.emit(a::fmov_gv(false, false, rd, 30));
    }

    // Whether value `v` is an instruction that folds into its use (`lv::FOLD_*`).
    const fn folds_in(self: &Self, v: Value) bool {
        return v != VNONE && (v & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[v as usize];
    }

    // Rotation `i` of value `xv`, 8 or 16 `bits` wide (`lv::FOLD_ROT_NARROW`), on the 32-bit register: by
    // constant `kr` to the left, the value zero-extended shifted both ways and joined (LSR, then ORR of the
    // LSL); by register `amt` (right when `right`), the register filled with the value's copies (ORR with
    // itself shifted by 8 and 16, or by 16), which a 32-bit RORV rotates as the narrow value: the copies
    // repeat every `bits` bits, so a rotation by n modulo 32 is one by n modulo `bits`, and RORV reads the
    // amount's low 5 bits only. A left rotation rotates right by the negation. The scratch registers take
    // the steps, so the result, written last, may take an operand's register; the bits above the width
    // hold the copies (not `clean`).
    fn rotate_narrow(self: &mut Self, i: u32, xv: Value, rot: lv::Rotation, kr: u32, right: bool, bits: u32) bool {
        let xz = self.ext(xv, false, bits) as u32;
        if rot.amt == VNONE {
            let rd = self.def_step(i) as u32;
            self.emit(a::lsr_imm(false, a::IP0, xz, bits - kr));
            self.emit(a::logic_reg(false, 1, false, rd, a::IP0, xz, 0, kr));
            return true;
        }
        let rn = self.reg(lv::rot_amount(self.cr.b(), &self.cr.lv.pfold, rot)) as u32;
        let rd = self.def_step(i) as u32;
        self.emit(a::logic_reg(false, 1, false, a::IP1, xz, xz, 0, bits));
        if bits == 8 {
            self.emit(a::logic_reg(false, 1, false, a::IP1, a::IP1, a::IP1, 0, 16));
        }
        if right {
            self.emit(a::dp2(false, a::DP2_RORV, rd, a::IP1, rn));
        } else {
            self.emit(a::addsub_reg(false, 1, false, a::IP0, a::ZR, rn, 0, 0));
            self.emit(a::dp2(false, a::DP2_RORV, rd, a::IP1, a::IP0));
        }
        return true;
    }

    fn int_op(self: &mut Self, i: u32, t: Inst) bool {
        let ty = t.ty;
        let op = t.op;
        if is_vec(ty) {
            return self.vec_arith(i, t);
        }
        if self.cr.lv.pfold[i as usize] {
            return true; // its use computes it (`lv::FOLD_*`)
        }
        if self.cr.lv.conj[i as usize] != 0 {
            let c = self.conj_flags(i);
            self.cond_value(i, c, NONE);
            return true;
        }
        let jp = self.cr.lv.join_part(self.cr.b(), i);
        if jp != VNONE {
            // The flags of the folded comparisons, then the other operand (0 or 1) where they let it decide,
            // else 0 (`and`) or 1 (`or`) (`lv::FOLD_FJOIN`).
            let y = ast::pick(t.a == jp, t.b, t.a);
            let c = if self.cr.lv.conj[jp as usize] != 0 {
                self.conj_flags(jp)
            } else {
                self.compare(self.cr.b().insts[jp as usize])
            };
            let ry = self.reg(y) as u32;
            let clean = self.cr.va[self.cr.vx(y) as usize].clean && !self.cr.narrow(y);
            let rd = self.def_step(i) as u32;
            if op == O_AND {
                self.emit(a::csel(false, 0, 0, rd, ry, a::ZR, c));
            } else {
                self.emit(a::csel(false, 0, 1, rd, ry, a::ZR, a::invert(c)));
            }
            self.cr.va.index_mut(i as usize).clean = clean;
            return true;
        }
        if ty == T_I128 {
            return self.int128(i, t);
        }
        let bits = type_bits(ty, self.cr.ptr);
        let sf = bits == 64;
        let small = bits < 32;
        if op == O_NEG || op == O_NOT {
            let ra = self.reg(t.a);
            let rd = self.def_step(i);
            if op == O_NEG {
                self.emit(a::addsub_reg(sf, 1, false, rd, a::ZR, ra, 0, 0));
            } else {
                self.emit(a::logic_reg(sf, 1, true, rd, a::ZR, ra, 0, 0));
            }
            return true;
        }
        // A rotation whose shifts fold into it (`lv::FOLD_ROT`), before the folded product a sum may take:
        // ROR by an immediate, or RORV by a register, of a left rotation by its negation.
        let rot = if (op == O_OR || op == O_XOR || op == O_ADD) && self.folds_in(t.a) && self.folds_in(t.b) {
            lv::rotate_of(self.cr.b(), i)
        } else {
            lv::Rotation { x: VNONE, y: VNONE, amt: VNONE, src: VNONE, k: 0, right: false }
        };
        if rot.x != VNONE {
            let xv = rot.x;
            let amt = rot.amt;
            let kr = rot.k;
            let right = rot.right;
            if bits < 32 {
                return self.rotate_narrow(i, xv, rot, kr, right, bits);
            }
            let ra = self.reg(xv) as u32;
            if amt == VNONE {
                // EXTR of `x:y` (ROR when they are one value).
                let ry = self.reg(rot.y) as u32;
                let rd = self.def_step(i) as u32;
                self.emit(a::extr(sf, rd, ra, ry, (bits - kr) % bits));
                return true;
            }
            let n = lv::rot_amount(self.cr.b(), &self.cr.lv.pfold, rot);
            let rn = self.reg(n) as u32;
            let rd = self.def_step(i) as u32;
            if right {
                self.emit(a::dp2(sf, a::DP2_RORV, rd, ra, rn));
            } else {
                self.emit(a::addsub_reg(sf, 1, false, a::IP0, a::ZR, rn, 0, 0));
                self.emit(a::dp2(sf, a::DP2_RORV, rd, ra, a::IP0));
            }
            return true;
        }
        // A product of a folded 32-bit extension and another or a constant (`lv::FOLD_MULL`): `umull` or
        // `smull`.
        if op == O_MUL && (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] {
            let e = lv::mull_ext(self.cr.b(), t);
            let rn = self.reg(self.cr.b().insts[t.a as usize].a) as u32;
            let rm = if self.cr.lv.pfold[t.b as usize] {
                self.reg(self.cr.b().insts[t.b as usize].a)
            } else {
                self.reg(t.b)
            } as u32;
            let rd = self.def_step(i) as u32;
            self.emit(a::mull(e == O_SEXT, rd, rn, rm));
            return true;
        }
        // A field inserted, its three instructions folded (`lv::FOLD_BFI`): BFI into a copy of the value it
        // keeps the other bits of.
        if op == O_OR && (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] && (t.b & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.b as usize] {
            let f = lv::bfi_of(self.cr.b(), t);
            if f.x != VNONE {
                let rx = self.reg(f.x) as u32;
                let rv = self.reg(f.v) as u32;
                let rd = self.def_step(i) as u32;
                let r = ast::pick(rd == rv && rd != rx, a::IP0, rd);
                if r != rx {
                    self.emit(a::mov_reg(sf, r, rx));
                }
                self.emit(a::bitfield(sf, 1, r, rv, (bits - f.s) % bits, f.w - 1));
                if r != rd {
                    self.emit(a::mov_reg(sf, rd, r));
                }
                return true;
            }
        }
        // An inverted operand (`lv::FOLD_NOT`): BIC, ORN or EON.
        let nv = lv::not_side(self.cr.b(), &self.cr.lv.pfold, t);
        if nv != VNONE {
            let o = ast::pick(nv == t.b, t.a, t.b);
            let rn = self.reg(o) as u32;
            let rm = self.reg(lv::inversion(self.cr.b(), nv)) as u32;
            let rd = self.def_step(i) as u32;
            let opc = if op == O_AND {
                0u32
            } else if op == O_OR {
                1u32
            } else {
                2u32
            };
            self.emit(a::logic_reg(sf, opc, true, rd, rn, rm, 0, 0));
            return true;
        }
        // A field of a folded left shift (`lv::FOLD_XBFX`): `(x << l) >> k` is SBFX or UBFX of bits k - l up.
        if (op == O_LSHR || op == O_ASHR) && (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] && self.cr.b().insts[t.a as usize].op == O_SHL {
            let s = self.cr.b().insts[t.a as usize];
            let mut l: u64 = 0;
            let mut k: u64 = 0;
            let _ = self.cr.const_of(s.b, &mut l);
            let _ = self.cr.const_of(t.b, &mut k);
            let rn = self.reg(s.a) as u32;
            let rd = self.def_step(i) as u32;
            self.emit(a::bitfield(sf, ast::pick(op == O_ASHR, 0u32, 2u32), rd, rn, (k - l) as u32, bits - 1 - l as u32));
            self.cr.va.index_mut(i as usize).clean = op == O_LSHR;
            return true;
        }
        // An operand shifted by a constant (`lv::FOLD_SHOP`): the shifted register form, but for a mask of the
        // low bits of a right shift within the width, which `ubfx` takes (`lv::FOLD_UBFX`, below).
        let sv = lv::shop_side(self.cr.b(), &self.cr.lv.pfold, t);
        let mut km: u64 = 0;
        let mut ks: u64 = 0;
        let field = op == O_AND && sv == t.a && self.cr.const_of(t.b, &mut km) && km != 0 && km != u64::MAX && (km & km + 1) == 0 && self.cr.b().insts[sv as usize].op == O_LSHR && self.cr.const_of(
            self.cr.b().insts[sv as usize].b,
            &mut ks,
        ) && ks + (km + 1).trailing_zeros() as u64 <= bits as u64;
        if sv != VNONE && !field {
            let s = self.cr.b().insts[sv as usize];
            let o = ast::pick(sv == t.b, t.a, t.b);
            let mut amt: u64 = 0;
            let _ = self.cr.const_of(s.b, &mut amt);
            let kind = (s.op - O_SHL) as u32;
            let rn = self.reg(o) as u32;
            let rm = self.reg(s.a) as u32;
            let rd = self.def_step(i) as u32;
            if op == O_ADD || op == O_SUB {
                self.emit(a::addsub_reg(sf, (op == O_SUB) as u32, false, rd, rn, rm, kind, amt as u32));
            } else {
                let opc = if op == O_AND {
                    0u32
                } else if op == O_OR {
                    1u32
                } else {
                    2u32
                };
                self.emit(a::logic_reg(sf, opc, false, rd, rn, rm, kind, amt as u32));
            }
            return true;
        }
        // A folded product added or subtracted (`lv::FOLD_MADD`), or added to.
        if op == O_ADD && (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] && self.cr.b().insts[t.a as usize].op == O_MUL {
            let m = self.cr.b().insts[t.a as usize];
            let ra = self.reg(t.b);
            let rn = self.reg(m.a);
            let rm = self.reg(m.b);
            let rd = self.def_step(i);
            self.emit(a::madd(sf, false, rd, rn, rm, ra));
            return true;
        }
        if (op == O_ADD || op == O_SUB) && (t.b & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.b as usize] {
            let m = self.cr.b().insts[t.b as usize];
            let ra = self.reg(t.a);
            let rn = self.reg(m.a);
            let rm = self.reg(m.b);
            let rd = self.def_step(i);
            self.emit(a::madd(sf, op == O_SUB, rd, rn, rm, ra));
            return true;
        }
        let mut k: u64 = 0;
        let kc = self.cr.const_of(t.b, &mut k);
        // A field of a folded shift (`lv::FOLD_UBFX`): `ubfx`.
        if kc && op == O_AND && (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] {
            let s = self.cr.b().insts[t.a as usize];
            let mut sh: u64 = 0;
            let _ = self.cr.const_of(s.b, &mut sh);
            let w = (k + 1).trailing_zeros() as u32;
            let rn = self.reg(s.a);
            let rd = self.def_step(i);
            self.emit(a::bitfield(sf, 2, rd, rn, sh as u32, sh as u32 + w - 1));
            self.cr.va.index_mut(i as usize).clean = true;
            return true;
        }
        if kc && (op == O_ADD || op == O_SUB) {
            let kv = sign_extend(k, bits);
            let neg = op == O_SUB;
            if kv > -(1 << 24) && kv < 1 << 24 {
                let m = if kv < 0 {
                    -kv
                } else {
                    kv
                };
                // 12 bits, or 12 bits shifted left by 12.
                let high = m >= 4096 && (m & 0xFFF) == 0;
                if m < 4096 || high {
                    let ra = self.reg(t.a);
                    let rd = self.def_step(i);
                    let sub = neg != kv < 0;
                    self.emit(
                        a::addsub_imm(
                            sf,
                            ast::pick(sub, 1u32, 0u32),
                            false,
                            rd,
                            ra,
                            ast::pick(high, m >> 12, m) as u32,
                            high,
                        ),
                    );
                    return true;
                }
            }
        }
        // The top bit of the width added or subtracted flips it: `eor` of that bit, no move of the constant.
        if kc && (op == O_ADD || op == O_SUB) && (k & mask_of(bits)) == 1u64 << (bits - 1) as u64 {
            let ra = self.reg(t.a);
            let rd = self.def_step(i);
            self.emit(a::logic_imm(sf, 2, rd, ra, a::logical_imm(1u64 << (bits - 1) as u64, sf)));
            return true;
        }
        if kc && (op == O_AND || op == O_OR || op == O_XOR) {
            let li = a::logical_imm(k, sf);
            if li != 0xFFFFFFFF {
                let ra = self.reg(t.a);
                let rd = self.def_step(i);
                let opc = if op == O_AND {
                    0u32
                } else if op == O_OR {
                    1u32
                } else {
                    2u32
                };
                self.emit(a::logic_imm(sf, opc, rd, ra, li));
                // A mask within the width clears the bits above it; an `or` or `xor` of one keeps them clear.
                if small && (k & 0xFFFFFFFF) >> bits as u64 == 0 && (op == O_AND || self.cr.va[self.cr.vx(t.a) as usize].clean && !self.cr.narrow(
                    t.a,
                )) {
                    self.cr.va.index_mut(i as usize).clean = true;
                }
                return true;
            }
        }
        if kc && (op == O_SHL || op == O_LSHR || op == O_ASHR) && k < bits as u64 {
            let ra = self.reg(lv::shl_source(self.cr.b(), &self.cr.lv.pfold, t.a));
            let rd = self.def_step(i);
            let s = k as u32;
            if op == O_SHL {
                self.emit(a::lsl_imm(sf, rd, ra, s));
            } else if small {
                self.emit(a::bitfield(false, ast::pick(op == O_LSHR, 2u32, 0u32), rd, ra, s, bits - 1));
            } else if op == O_LSHR {
                self.emit(a::lsr_imm(sf, rd, ra, s));
            } else {
                self.emit(a::asr_imm(sf, rd, ra, s));
            }
            return true;
        }
        // A product by 2^s + 1 is a shifted sum, by 2^s - 1 a shift and a difference (LLVM's lowering).
        if kc && op == O_MUL {
            let m = if bits >= 64 {
                k
            } else {
                k & (1u64 << bits as u64) - 1
            };
            if m >= 3 && (m - 1 & m - 2) == 0 {
                let ra = self.reg(t.a) as u32;
                let rd = self.def_step(i) as u32;
                self.emit(a::addsub_reg(sf, 0, false, rd, ra, ra, 0, (m - 1).trailing_zeros() as u32));
                return true;
            }
            if m >= 7 && m < 1u64 << (bits - 1) as u64 && (m & m + 1) == 0 {
                let ra = self.reg(t.a) as u32;
                let rd = self.def_step(i) as u32;
                self.emit(a::lsl_imm(sf, a::IP0, ra, (m + 1).trailing_zeros() as u32));
                self.emit(a::addsub_reg(sf, 1, false, rd, a::IP0, ra, 0, 0));
                return true;
            }
        }
        let div = op >= O_SDIV && op <= O_UREM;
        let sgn = op == O_SDIV || op == O_SREM || op == O_ASHR;
        let ext_a = small && (div || op == O_LSHR || op == O_ASHR);
        // 0 - b reads the zero register (`neg`).
        let mut kz: u64 = 0;
        let zsub = op == O_SUB && self.cr.const_of(t.a, &mut kz) && kz == 0;
        let ra = if ext_a {
            self.ext(t.a, sgn, bits)
        } else if zsub {
            a::ZR as u8
        } else {
            self.reg(t.a)
        };
        let rb = if small && div {
            self.ext(t.b, sgn, bits)
        } else if op >= O_SHL && op <= O_ASHR {
            self.reg(lv::shift_amount(self.cr.b(), &self.cr.lv.pfold, t.b))
        } else {
            self.reg(t.b)
        };
        // An `and` of a value whose bits above the type are 0, an `or` or `xor` of two: so are the result's.
        let ca = self.cr.va[self.cr.vx(t.a) as usize].clean && !self.cr.narrow(t.a);
        let cb = self.cr.va[self.cr.vx(t.b) as usize].clean && !self.cr.narrow(t.b);
        let rd = self.def_step(i);
        let xa = ra as u32;
        let xb = rb as u32;
        let xd = rd as u32;
        if op == O_ADD {
            self.emit(a::addsub_reg(sf, 0, false, xd, xa, xb, 0, 0));
        } else if op == O_SUB {
            self.emit(a::addsub_reg(sf, 1, false, xd, xa, xb, 0, 0));
        } else if op == O_MUL {
            self.emit(a::mul(sf, xd, xa, xb));
        } else if op == O_AND || op == O_OR || op == O_XOR {
            let opc = if op == O_AND {
                0u32
            } else if op == O_OR {
                1u32
            } else {
                2u32
            };
            self.emit(a::logic_reg(sf, opc, false, xd, xa, xb, 0, 0));
            if small && (op == O_AND && (ca || cb) || ca && cb) {
                self.cr.va.index_mut(i as usize).clean = true;
            }
        } else if op == O_SHL {
            self.emit(a::dp2(sf, a::DP2_LSLV, xd, xa, xb));
        } else if op == O_LSHR {
            self.emit(a::dp2(sf, a::DP2_LSRV, xd, xa, xb));
        } else if op == O_ASHR {
            self.emit(a::dp2(sf, a::DP2_ASRV, xd, xa, xb));
        } else {
            let d = ast::pick(op == O_SDIV || op == O_SREM, a::DP2_SDIV, a::DP2_UDIV);
            if op == O_SDIV || op == O_UDIV {
                self.emit(a::dp2(sf, d, xd, xa, xb));
            } else {
                self.emit(a::dp2(sf, d, a::IP0, xa, xb));
                self.emit(a::madd(sf, true, xd, a::IP0, xb, xa));
            }
        }
        return true;
    }

    // i128 arithmetic on two-word memory values; division and remainder call compiler-rt. A join of two
    // words (`lv::FOLD_PAIR`) stores them.
    fn int128(self: &mut Self, i: u32, t: Inst) bool {
        let op = t.op;
        let (wl, wh) = lv::pair_join(self.cr.b(), &self.cr.lv.pfold, i);
        if wl != VNONE {
            let rl = self.reg(wl);
            let rh = self.reg(wh);
            self.store128(i, rl, rh);
            return true;
        }
        if op >= O_SDIV && op <= O_UREM {
            let name = if op == O_SDIV {
                "__divti3"
            } else if op == O_UDIV {
                "__udivti3"
            } else if op == O_SREM {
                "__modti3"
            } else {
                "__umodti3"
            };
            return self.rt_call128(i, name, t.a, t.b);
        }
        let (al, ah) = self.load128(t.a);
        if op == O_NEG {
            self.emit(a::addsub_reg(true, 1, true, al, a::ZR, al, 0, 0));
            self.emit(a::adc(true, 1, false, ah, a::ZR, ah));
            self.store128(i, al, ah);
            return true;
        }
        if op == O_NOT {
            self.emit(a::logic_reg(true, 1, true, al, a::ZR, al, 0, 0));
            self.emit(a::logic_reg(true, 1, true, ah, a::ZR, ah, 0, 0));
            self.store128(i, al, ah);
            return true;
        }
        if op == O_SHL || op == O_LSHR || op == O_ASHR {
            // The shift count: the amount's low word.
            let (base, off) = self.mloc(t.b);
            let n = self.tmp(false);
            self.mem(a::M_X, true, n, base, off);
            self.shift128(op, al, ah, n);
            self.store128(i, al, ah);
            return true;
        }
        let (bl, bh) = self.load128(t.b);
        let al32 = al as u32;
        let ah32 = ah as u32;
        let bl32 = bl as u32;
        let bh32 = bh as u32;
        if op == O_ADD {
            self.emit(a::addsub_reg(true, 0, true, al32, al32, bl32, 0, 0));
            self.emit(a::adc(true, 0, false, ah32, ah32, bh32));
        } else if op == O_SUB {
            self.emit(a::addsub_reg(true, 1, true, al32, al32, bl32, 0, 0));
            self.emit(a::adc(true, 1, false, ah32, ah32, bh32));
        } else if op == O_MUL {
            self.emit(a::mulh(false, a::IP0, al32, bl32));
            self.emit(a::madd(true, false, a::IP0, al32, bh32, a::IP0));
            self.emit(a::madd(true, false, ah32, ah32, bl32, a::IP0));
            self.emit(a::mul(true, al32, al32, bl32));
        } else {
            let opc = if op == O_AND {
                0u32
            } else if op == O_OR {
                1u32
            } else {
                2u32
            };
            self.emit(a::logic_reg(true, opc, false, al32, al32, bl32, 0, 0));
            self.emit(a::logic_reg(true, opc, false, ah32, ah32, bh32, 0, 0));
        }
        self.store128(i, al, ah);
        return true;
    }

    // Shift the i128 in `lo`, `hi` by register `n` (below 128) in place.
    fn shift128(self: &mut Self, op: u8, lo: u8, hi: u8, n: u8) {
        let l = lo as u32;
        let h = hi as u32;
        let c = n as u32;
        let t = a::IP0;
        let u = a::IP1;
        if op == O_SHL {
            // hi = hi << n | lo >> (64 - n); lo <<= n; past 64 the low word moves up.
            self.emit(a::logic_reg(true, 1, true, u, a::ZR, c, 0, 0));
            self.emit(a::lsr_imm(true, t, l, 1));
            self.emit(a::dp2(true, a::DP2_LSRV, t, t, u));
            self.emit(a::dp2(true, a::DP2_LSLV, h, h, c));
            self.emit(a::logic_reg(true, 1, false, h, h, t, 0, 0));
            self.emit(a::dp2(true, a::DP2_LSLV, l, l, c));
            self.emit(a::logic_imm(true, 3, a::ZR, c, a::logical_imm(64, true)));
            self.emit(a::csel(true, 0, 0, h, l, h, a::NE));
            self.emit(a::csel(true, 0, 0, l, a::ZR, l, a::NE));
            return;
        }
        // lo = lo >> n | hi << (64 - n); hi >>= n; past 64 the high word moves down.
        self.emit(a::logic_reg(true, 1, true, u, a::ZR, c, 0, 0));
        self.emit(a::lsl_imm(true, t, h, 1));
        self.emit(a::dp2(true, a::DP2_LSLV, t, t, u));
        self.emit(a::dp2(true, a::DP2_LSRV, l, l, c));
        self.emit(a::logic_reg(true, 1, false, l, l, t, 0, 0));
        let sh = ast::pick(op == O_ASHR, a::DP2_ASRV, a::DP2_LSRV);
        self.emit(a::dp2(true, sh, t, h, c));
        if op == O_ASHR {
            self.emit(a::asr_imm(true, u, h, 63));
        } else {
            self.emit(a::mov_reg(true, u, a::ZR));
        }
        self.emit(a::logic_imm(true, 3, a::ZR, c, a::logical_imm(64, true)));
        self.emit(a::csel(true, 0, 0, l, t, l, a::NE));
        self.emit(a::csel(true, 0, 0, h, u, t, a::NE));
    }

    fn ovf_op(self: &mut Self, i: u32, t: Inst) bool {
        let ty = t.ty;
        let op = t.op;
        let signed = t.aux == OV_SIGNED;
        let bits = type_bits(ty, self.cr.ptr);
        let sf = bits == 64;
        let mut cc = a::NE;
        if bits < 32 {
            let ra = self.ext(t.a, signed, bits);
            let rb = self.ext(t.b, signed, bits);
            let rd = self.def(i) as u32;
            if op == O_ADDO {
                self.emit(a::addsub_reg(false, 0, false, rd, ra, rb, 0, 0));
            } else if op == O_SUBO {
                self.emit(a::addsub_reg(false, 1, false, rd, ra, rb, 0, 0));
            } else {
                self.emit(a::mul(false, rd, ra, rb));
            }
            // Overflow: the 32-bit result differs from its own extension of the low bits.
            let opt = ast::pick(signed, 4u32, 0u32) + ast::pick(bits == 16, 1u32, 0u32);
            self.emit(a::addsub_ext(false, 1, true, a::ZR, rd, rd, opt, 0));
        } else {
            let mut k: u64 = 0;
            let imm = (op == O_ADDO || op == O_SUBO) && self.cr.const_of(t.b, &mut k) && k < 4096;
            // A register form reads xzr for 0 (`negs`); the immediate form's 31 is sp.
            let ra = if imm {
                self.reg(t.a)
            } else {
                self.reg_or_zr(t.a, t.ty)
            } as u32;
            let rb = if imm {
                a::ZR
            } else {
                self.reg(t.b) as u32
            };
            let rd = self.def_step(i) as u32;
            if op == O_ADDO || op == O_SUBO {
                let sub = op == O_SUBO;
                if imm {
                    self.emit(a::addsub_imm(sf, sub as u32, true, rd, ra, k as u32, false));
                } else {
                    self.emit(a::addsub_reg(sf, sub as u32, true, rd, ra, rb, 0, 0));
                }
                cc = if signed {
                    a::VS
                } else if sub {
                    a::LO
                } else {
                    a::HS
                };
            } else if !sf {
                self.emit(a::mull(signed, rd, ra, rb));
                if signed {
                    self.emit(a::addsub_ext(true, 1, true, a::ZR, rd, rd, 6, 0));
                } else {
                    self.emit(a::logic_imm(true, 3, a::ZR, rd, a::logical_imm(0xFFFFFFFF00000000u64, true)));
                }
            } else if signed {
                self.emit(a::mulh(true, a::IP0, ra, rb));
                self.emit(a::mul(true, rd, ra, rb));
                self.emit(a::addsub_reg(true, 1, true, a::ZR, a::IP0, rd, 2, 63));
            } else {
                // The product only when read (`checked_mul`'s test reads the flag alone).
                self.emit(a::mulh(false, a::IP0, ra, rb));
                if self.cr.lv.uses[self.cr.vx(i) as usize] != 0 {
                    self.emit(a::mul(true, rd, ra, rb));
                }
                self.emit(a::cmp_imm(true, a::IP0, 0));
            }
        }
        self.flag_set(i, cc);
        return true;
    }

    // The flag of instruction `i`, condition `cc`: kept for the sum with it (`lv::FOLD_ADC`), for the branch
    // right after, or set into its own register.
    fn flag_set(self: &mut Self, i: u32, cc: u32) {
        let f = self.cr.lv.flag_of[i as usize];
        if f != NONE {
            if self.cr.lv.carry[i as usize] == lv::CARRY_LO {
                // The flags hold it.
            } else if self.fusable(i, VFLAG | i) {
                self.cond = Cond { inst: f, cc: cc };
            } else if self.cr.lv.uses[f as usize] != 0 {
                // The plan's register for it, else a temporary.
                let mut r = NOREG;
                if self.cr.lv.seg_val(f) {
                    r = self.seg_take(f);
                }
                if r == NOREG {
                    r = self.alloc(false);
                    self.cr.bind(f, r);
                }
                self.emit(a::cset(false, r, cc));
                self.cr.va.index_mut(f as usize).clean = true;
            }
        }
    }

    // Sum or difference `i` (`t`) with the carry or borrow of the `addo` or `subo` before it, which the
    // flags hold (`lv::FOLD_ADC`): `adc` or `sbc` of its folded sum's or difference's operands, `adcs` or
    // `sbcs` for a link of a chain (`lv::CARRY_ADCS`); of a word and xzr when no sum folds (`lv::adc_word`).
    // A link's carry that no next link takes: set into its register.
    fn adc(self: &mut Self, i: u32, t: Inst) {
        let b = self.cr.b();
        let sub = t.op == O_SUB || t.op == O_SUBO;
        let w = lv::adc_word(b, &self.cr.lv.carry, i);
        let (ra, rb) = if w != VNONE {
            (self.reg_or_zr(w, t.ty) as u32, a::ZR)
        } else {
            let h = ast::pick(
                (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.carry[t.a as usize] == lv::CARRY_PART && b.insts[t.a as usize].op != O_ZEXT,
                t.a,
                t.b,
            );
            let s = b.insts[h as usize];
            (self.reg_or_zr(s.a, t.ty) as u32, self.reg_or_zr(s.b, t.ty) as u32)
        };
        let rd = self.def_step(i) as u32;
        let sets = self.cr.lv.carry[i as usize] == lv::CARRY_ADCS;
        self.emit(a::adc(type_bits(t.ty, self.cr.ptr) == 64, sub as u32, sets, rd, ra, rb));
        if sets && self.cr.lv.carry[i as usize + 1] != lv::CARRY_PART {
            self.flag_set(i, ast::pick(sub, a::LO, a::HS));
        }
    }

    // The join `i` of a chain's carries that no sum takes, or its test against 0 (`lv::CARRY_JOIN`): the
    // carry, or the borrow, of the sum before it, which the flags hold.
    fn carry_set(self: &mut Self, i: u32) {
        let (l, eq) = lv::join_link(self.cr.b(), i);
        let sub = self.cr.b().insts[l as usize].op == O_SUBO;
        self.cond_value(i, ast::pick(sub != eq, a::LO, a::HS), NONE);
    }

    fn convert(self: &mut Self, i: u32, t: Inst) bool {
        if self.cr.lv.pfold[i as usize] {
            return true; // its use computes it (`lv::FOLD_ROT`: a rotation's amount)
        }
        let op = t.op;
        let from = self.cr.vt(t.a);
        let to = t.ty;
        if is_vec(from) || is_vec(to) {
            // Vectors of one size in v registers: the bits stay in the register.
            if op == O_BITCAST && in_vreg(from) && in_vreg(to) {
                let ra = self.reg(t.a);
                let _ = self.def_from(i, t.a, ra);
                return true;
            }
            if op == O_BITCAST && in_mem(from) && in_mem(to) {
                let (base, off) = self.mloc(t.a);
                let d = self.cr.mdef(i);
                self.copy_mem(a::SP, d, base, off, type_bytes(to, self.cr.ptr));
                return true;
            }
            if op == O_BITCAST && in_vreg(from) && is_int(to) && type_bytes(to, 8) == type_bytes(from, 8) {
                // An 8-byte vector in a v register as an integer: FMOV of its D register.
                let ra = self.reg(t.a);
                let rd = self.def(i);
                self.emit(a::fmov_gv(true, false, rd, ra - V0));
                return true;
            }
            if op == O_BITCAST {
                // A vector and a scalar of one size: through memory.
                if in_mem(from) {
                    let (base, off) = self.mloc(t.a);
                    let rd = self.def(i);
                    self.mem(mkind(to, true), true, rd, base, off);
                } else {
                    let ra = self.reg(t.a);
                    let d = self.cr.mdef(i);
                    self.mem(mkind(from, false), false, ra, a::SP, d);
                }
                return true;
            }
            self.vec_convert(i, t);
            return true;
        }
        if from == T_I128 || to == T_I128 {
            return self.convert128(i, t);
        }
        let fb = type_bits(from, self.cr.ptr);
        let tb = type_bits(to, self.cr.ptr);
        // A zero extension of a value whose register holds nothing above its bits (a byte load's, say)
        // gives it another type.
        if op == O_ZEXT && self.cr.va[self.cr.vx(t.a) as usize].clean && !self.cr.narrow(t.a) {
            let ra = self.reg(t.a);
            let _ = self.def_from(i, t.a, ra);
            self.cr.va.index_mut(i as usize).clean = true;
            return true;
        }
        // A 32-bit extension of a parameter the caller extended so (`arrived_ext`) is its register; the bits
        // above 32 are unknown (not `clean`).
        if (op == O_SEXT || op == O_ZEXT) && tb == 32 && self.arrived_ext(t.a, op == O_SEXT) {
            let ra = self.reg(t.a);
            let _ = self.def_from(i, t.a, ra);
            return true;
        }
        if op == O_SEXT || op == O_ZEXT {
            let ra = self.reg(t.a) as u32;
            let rd = self.def_step(i);
            if op == O_SEXT {
                self.emit(a::sxt(tb == 64, rd, ra, fb));
            } else if fb == 32 {
                self.emit(a::mov_reg(false, rd, ra));
            } else {
                self.emit(a::uxt(rd, ra, fb));
            }
            self.cr.va.index_mut(i as usize).clean = op == O_ZEXT;
            return true;
        }
        if op == O_TRUNC || op == O_PTRTOINT || op == O_INTTOPTR || op == O_BITCAST && !is_v(from) && !is_v(to) {
            let ra = self.reg(t.a);
            // A truncation that several comparisons read alone (`lv::Live::xtrunc`) is made extended: they
            // compare it as it is.
            if self.cr.lv.xtrunc[i as usize] {
                let rd = if self.takes(i, t.a, ra) {
                    ra
                } else {
                    // The operand is read: the plan's register for the result may be its register.
                    self.stepping = true;
                    self.def(i)
                };
                self.emit(a::uxt(rd, ra, tb));
                self.cr.va.index_mut(i as usize).clean = true;
                return true;
            }
            let _ = self.def_from(i, t.a, ra);
            return true;
        }
        if op == O_BITCAST {
            let ra = self.reg(t.a);
            let rd = self.def_step(i);
            if is_v(from) {
                self.emit(a::fmov_gv(from == T_F64, false, rd, ra - V0));
            } else {
                self.emit(a::fmov_gv(to == T_F64, true, rd - V0, ra));
            }
            return true;
        }
        if op == O_FPEXT || op == O_FPTRUNC {
            let ra = self.reg(t.a);
            let rd = self.def_step(i);
            self.emit(a::fcvt(op == O_FPEXT, rd - V0, ra - V0));
            return true;
        }
        if op == O_SITOFP || op == O_UITOFP {
            let signed = op == O_SITOFP;
            let ra = if fb < 32 {
                self.ext(t.a, signed, fb)
            } else {
                self.reg(t.a)
            };
            let rd = self.def_step(i);
            self.emit(a::cvtf(fb == 64, to == T_F64, signed, rd - V0, ra));
            return true;
        }
        // A float to an integer: FCVTZ saturates and takes NaN to 0; an i8 or i16 clamps after.
        let signed = op == O_FPTOSI;
        let ra = self.reg(t.a);
        let rd = self.def_step(i) as u32;
        self.emit(a::fcvtz(tb == 64, from == T_F64, signed, rd, ra - V0));
        if tb < 32 && t.aux != CV_UNCHECKED {
            self.clamp_lane(rd as u8, tb, signed);
        }
        return true;
    }

    // Conversions to and from i128: extensions and truncation inline, floats through compiler-rt.
    fn convert128(self: &mut Self, i: u32, t: Inst) bool {
        let op = t.op;
        let from = self.cr.vt(t.a);
        let to = t.ty;
        if op == O_SEXT || op == O_ZEXT {
            let fb = type_bits(from, self.cr.ptr);
            let ra = self.reg(t.a) as u32;
            let lo = self.tmp(false);
            let hi = self.tmp(false);
            if op == O_SEXT {
                self.emit(a::sxt(true, lo, ra, ast::pick(fb == 64, 64u32, fb)));
                self.emit(a::asr_imm(true, hi, lo, 63));
            } else {
                if fb == 64 {
                    self.emit(a::mov_reg(true, lo, ra));
                } else if fb == 32 {
                    self.emit(a::mov_reg(false, lo, ra));
                } else {
                    self.emit(a::uxt(lo, ra, fb));
                }
                self.emit(a::mov_reg(true, hi, a::ZR));
            }
            self.store128(i, lo, hi);
            return true;
        }
        if op == O_TRUNC {
            // The low word, or the high one (`lv::FOLD_PAIR`).
            let h = lv::pair_high(self.cr.b(), &self.cr.lv.pfold, i);
            let (base, off) = self.mloc(ast::pick(h == VNONE, t.a, h));
            let rd = self.def(i);
            self.mem(a::M_X, true, rd, base, off + ast::pick(h == VNONE, 0i64, 8i64));
            return true;
        }
        if op == O_BITCAST {
            let (base, off) = self.mloc(t.a);
            let d = self.cr.mdef(i);
            self.copy_mem(a::SP, d, base, off, 16);
            return true;
        }
        let d = to == T_F64;
        let fd = from == T_F64;
        let name = if op == O_SITOFP && d {
            "__floattidf"
        } else if op == O_SITOFP {
            "__floattisf"
        } else if op == O_UITOFP && d {
            "__floatuntidf"
        } else if op == O_UITOFP {
            "__floatuntisf"
        } else if op == O_FPTOSI && fd {
            "__fixdfti"
        } else if op == O_FPTOSI {
            "__fixsfti"
        } else if fd {
            "__fixunsdfti"
        } else {
            "__fixunssfti"
        };
        return self.rt_call128(i, name, t.a, VNONE);
    }

    fn ptradd(self: &mut Self, i: u32, t: Inst) bool {
        if self.cr.lv.pfold[i as usize] {
            return true; // its one load or store addresses through its operands
        }
        let off = (t.c as i32) as i64;
        if t.b == VNONE && (t.a & (VPARAM | VFLAG)) == 0 && self.cr.va[t.a as usize].home == H_REMAT && self.cr.va[t.a as usize].reg == NOREG {
            let it = self.cr.b().insts[t.a as usize];
            let p = unsafe &*self.pkg;
            if it.op == O_SYMADDR && !self.tls_sym(it.a) && !p.syms[self.cr.b().syms[it.a as usize] as usize].ext {
                // The offset joins the symbol's in its relocations.
                let rd = self.def(i);
                self.sym_addr(rd, it.a, (it.b as i32) as i64 + off);
                return true;
            }
        }
        let (base, boff) = self.addr(t.a, 0);
        // Every form below reads the base.
        self.frame_use(base);
        if t.b == VNONE && off + boff == 0 && base != a::SP && base != a::FP {
            // The pointer itself (a reference's copy of it, `PTR_NONNULL`): its register when it dies here.
            let _ = self.def_from(i, t.a, base as u8);
            return true;
        }
        if t.b == VNONE {
            // A pointer's step takes the register of the loop parameter it passes to (`def_step`).
            let rd = self.def_step(i);
            self.add_off(rd, base, boff + off);
            return true;
        }
        let scale = scale_of(t);
        // An index that is a folded extension of a 32-bit value (`lv::FOLD_XUSE`): the sum extends its
        // register and shifts it by up to 4; another scale, which fits 32 bits, multiplies it as it is
        // (SMADDL, UMADDL).
        let xi = self.ext_use(t.b);
        if xi != 0 {
            let rw = self.reg(self.cr.b().insts[t.b as usize].a) as u32;
            // A base in a register: the one instruction that reads it and the index writes the result,
            // which may take the register of either.
            let rd = if base == a::SP || base == a::FP && boff != 0 {
                self.def(i)
            } else {
                self.def_step(i)
            } as u32;
            if scale != 0 && (scale & scale - 1) == 0 && scale <= 16 {
                let rb = if base == a::FP && boff != 0 {
                    self.add_off(rd as u8, base, boff);
                    rd
                } else {
                    base
                };
                self.emit(a::addsub_ext(true, 0, false, rd, rb, rw, xi, scale.trailing_zeros() as u32));
                self.add_imm_any(rd as u8, ast::pick(rb == base, boff, 0) + off);
                return true;
            }
            let rb = if base == a::SP || base == a::FP && boff != 0 {
                self.add_off(rd as u8, base, boff);
                rd
            } else {
                base
            };
            self.mov_imm(a::IP1 as u8, scale, true);
            self.emit(a::maddl(xi != 2, rd, rw, a::IP1, rb));
            self.add_imm_any(rd as u8, ast::pick(rb == base, boff, 0) + off);
            return true;
        }
        let ity = self.cr.vt(t.b);
        let ib = type_bits(ity, self.cr.ptr);
        let ri = self.reg(t.b) as u32;
        // A frame base with an offset is summed into the result before the index is read; else one
        // instruction reads the base and the index, and the result may take the register of either.
        let rd = if base == a::SP || base == a::FP && boff != 0 {
            self.def(i)
        } else {
            self.def_step(i)
        } as u32;
        // The index sign-extended to 64 bits.
        let mut idx = ri;
        if ib < 64 {
            self.emit(a::sxt(true, a::IP0, ri, ib));
            idx = a::IP0;
        }
        // A frame base takes the extended-register form, which reads sp and shifts by up to 4.
        if (base == a::SP || base == a::FP) && scale != 0 && (scale & scale - 1) == 0 && scale <= 16 {
            self.emit(a::addsub_ext(true, 0, false, rd, base, idx, 3, scale.trailing_zeros() as u32));
            self.add_imm_any(rd as u8, boff + off);
            return true;
        }
        let rb = if base == a::SP || base == a::FP && boff != 0 {
            self.add_off(rd as u8, base, boff);
            rd
        } else {
            base
        };
        let roff = ast::pick(base == a::SP || base == a::FP && boff != 0, 0, boff);
        // The shifted-register form shifts by up to 63.
        if scale != 0 && (scale & scale - 1) == 0 {
            self.emit(a::addsub_reg(true, 0, false, rd, rb, idx, 0, scale.trailing_zeros() as u32));
        } else {
            self.mov_imm(a::IP1 as u8, scale, true);
            self.emit(a::madd(true, false, rd, idx, a::IP1, rb));
        }
        self.add_imm_any(rd as u8, roff + off);
        return true;
    }

    // A matching access within eight instructions: one of the same access kind (`mkind`: an `i64` and a
    // `ptr` pair), the bytes after or before through the same address value. Crossing memory or control
    // flow is forbidden; a store's source must already exist where the pair executes. A load passes the
    // loads it does not pair with (but a volatile one) and never takes one an earlier pair took (`stepped`).
    const fn pair_next(self: &Self, i: u32) u32 {
        let b = self.cr.b();
        let bk = b.blocks[self.cr.lv.def_blk[i as usize] as usize];
        let t = b.insts[i as usize];
        let load = t.op == O_LOAD;
        if !load && t.op != O_STORE || (t.aux & MEM_VOLATILE) != 0 || self.cr.lv.fold[i as usize] || self.cr.lv.pfold[i as usize] {
            return NONE;
        }
        let ty = if load {
            t.ty
        } else {
            self.cr.vt(t.b)
        };
        let m = mkind(ty, load);
        if m != a::M_W && m != a::M_X && m != a::M_VS && m != a::M_VD && m != a::M_VQ || in_mem(ty) && !in_vreg(ty) {
            return NONE;
        }
        let size = type_bytes(ty, self.cr.ptr) as i64;
        let mut sy: u32 = 0;
        let mut add: i64 = 0;
        if self.sym_mem(t.a, t.c as i32, size as u32, &mut sy, &mut add) {
            return NONE;
        }
        for j in i + 1..(i + 9).min(bk.start + bk.len) {
            let u = b.insts[j as usize];
            if u.op == t.op {
                let uy = if load {
                    u.ty
                } else {
                    self.cr.vt(u.b)
                };
                let delta = (u.c as i32) as i64 - (t.c as i32) as i64;
                if u.a != t.a || mkind(uy, load) != m || delta != size && delta != -size || (u.aux & MEM_VOLATILE) != 0 || self.cr.lv.fold[j as usize] || self.cr.lv.pfold[j as usize] || load && self.stepped.contains(
                    &j,
                ) {
                    if load && (u.aux & MEM_VOLATILE) == 0 {
                        continue;
                    }
                    return NONE;
                }
                if load {
                    if self.cr.va[j as usize].home == H_FIXED {
                        return NONE;
                    }
                } else if (u.b & (VPARAM | VFLAG)) == 0 && u.b >= i || self.cr.lv.relay.len() != 0 && self.cr.lv.relay[j as usize] != NONE || self.cr.rstore[j as usize] != 0 {
                    return NONE;
                }
                return j;
            }
            let op = u.op;
            let pure = op == O_ICONST || op == O_FCONST || op == O_PTRADD || op == O_ADD || op == O_SUB || op == O_MUL || op == O_ADDO || op == O_SUBO || op >= O_AND && op <= O_NOT || op == O_ICMP || op == O_ZEXT || op == O_SEXT || op == O_TRUNC;
            if !pure || in_mem(u.ty) {
                return NONE;
            }
        }
        return NONE;
    }

    // Accesses `i` and `j` (`pair_next`) as one `ldp` or `stp` at `base` + the lower offset, when it fits the
    // pair's scaled 7 bits, post-indexed by pointer step `step` (`post_step`) unless NONE; the next one then
    // emits nothing. Whether it did.
    fn pair(self: &mut Self, i: u32, j: u32, base: u32, first_off: i64, step: u32) bool {
        let b = self.cr.b();
        let t = b.insts[i as usize];
        let u = b.insts[j as usize];
        let load = t.op == O_LOAD;
        let ty = if load {
            t.ty
        } else {
            self.cr.vt(t.b)
        };
        let size = type_bytes(ty, self.cr.ptr) as i64;
        let reverse = u.c as i32 < t.c as i32;
        let off = if reverse {
            first_off - size
        } else {
            first_off
        };
        if off % size != 0 {
            return false;
        }
        // Runs of four 8-byte stores of 0 at consecutive offsets: a zeroed q register, stored twice per 32
        // bytes (clang's `movi` and `stp q`). Past the reach of a pair of q registers, from x17 set to the
        // first store's address when one `add` sets it and two runs or more pay for it.
        let quads = if !load && j == i + 1 && !reverse && size == 8 && off % 16 == 0 && step == NONE {
            self.zero_quads(i)
        } else {
            0
        };
        let near = off >= -1024 && off + 32 * (quads as i64 - 1) <= 1008;
        if quads != 0 && (near || quads >= 2 && base != a::IP1 && off >= 0 && off < 4096) {
            self.frame_use(base);
            let (qb, qo) = if near {
                (base, off as i32)
            } else {
                self.emit(a::add_imm(true, a::IP1, base, off as u32));
                (a::IP1, 0)
            };
            // MOVI V31.2D, #0.
            self.emit(0x6F00E41F);
            for q in 0..quads {
                self.emit(a::ldstp(a::M_VQ, false, 2, 31, 31, qb, qo + 32 * q as i32));
            }
            self.paired = i + 4 * quads - 1;
            return true;
        }
        if off < -64 * size || off > 63 * size {
            return false;
        }
        let m = mkind(ty, load);
        let (ra, rb) = if load {
            let first = self.def(i);
            let vr = is_v(ty) || in_vreg(ty);
            let home = self.seg_take(j);
            let second = if home != NOREG {
                home
            } else {
                self.alloc(vr)
            };
            self.cr.bind(j, second);
            (first, second)
        } else if in_vreg(ty) {
            (self.vec_use(t.b, V0 + 30), self.vec_use(u.b, V0 + 31))
        } else {
            (self.store_reg(t.b), self.store_reg(u.b))
        };
        let (r1, r2) = if reverse {
            (rb, ra)
        } else {
            (ra, rb)
        };
        let vr = m >= a::M_VB;
        let n1 = if vr {
            r1 - V0
        } else {
            r1
        };
        let n2 = if vr {
            r2 - V0
        } else {
            r2
        };
        self.frame_use(base);
        if step != NONE {
            self.emit(a::ldstp(m, load, 1, n1, n2, base, self.cr.b().insts[step as usize].c as i32));
            self.took_step(step);
        } else {
            self.emit(a::ldstp(m, load, 2, n1, n2, base, off as i32));
        }
        if load && !vr {
            self.cr.va.index_mut(i as usize).clean = size < 8;
            self.cr.va.index_mut(j as usize).clean = size < 8;
        }
        self.stepped.push(j);
        return true;
    }

    // The pointer step (`ptradd p, VNONE, k`, `k` within `lo` to `hi`, a multiple of `align`) that access
    // `i`, and the next one when `n` is 2, through block parameter `p` at offset 0 takes as its post-index
    // (`lir::loops::pointer_ivs`): the first instruction after them to read `p`, which nothing after reads,
    // that the back edge passes to `p` and `def_step` gives `p`'s register; none when a store writes `p`.
    // NONE for none. Its result's register is then `p`'s (`took_step`), locked until the access ends.
    fn post_step(self: &mut Self, i: u32, n: u32, lo: i64, hi: i64, align: i64) u32 {
        let b = self.cr.b();
        let t = b.insts[i as usize];
        let p = t.a;
        if t.c != 0 || p == VNONE || (p & VPARAM) == 0 || (p & VFLAG) != 0 || self.cr.lv.fold[i as usize] {
            return NONE;
        }
        for q in i..i + n {
            if b.insts[q as usize].op == O_STORE && self.cr.lv.seen(b.insts[q as usize].b) == p {
                return NONE;
            }
        }
        let ni = b.insts.len() as u32;
        let px = ni + (p & ~VPARAM);
        let va = self.cr.va[px as usize];
        if va.home != H_FIXED || va.reg == NOREG || self.cr.owner[va.reg as usize] != px {
            return NONE;
        }
        let k = self.cr.lv.def_blk[i as usize];
        let bk = b.blocks[k as usize];
        let tm = b.insts[(bk.start + bk.len - 1) as usize];
        for j in i + n..bk.start + bk.len {
            let us = self.cr.lv.uses_of(j);
            let mut reads = false;
            for q in 0..us.len() {
                reads = reads || us[q] == p;
            }
            if !reads {
                continue;
            }
            let s = b.insts[j as usize];
            let st = (s.c as i32) as i64;
            // `def_step`'s parameter register for a result that dies in its block.
            if s.op != O_PTRADD || s.a != p || s.b != VNONE || st < lo || st > hi || st % align != 0 || self.cr.lv.end[j as usize] != self.cr.pos || self.cr.lv.pos[k as usize] != self.cr.pos || self.cr.va[j as usize].home != H_NONE || self.step_else(
                j,
                va.reg,
            ) || self.crosses_call(j) || self.cr.lv.back_param(b, tm, j, self.cr.pos) != px || self.cr.lv.end[px as usize] < self.cr.pos || self.cr.lv.reads_after(
                b,
                k,
                j,
                p,
            ) {
                return NONE;
            }
            self.cr.lock |= bit(va.reg);
            return j;
        }
        return NONE;
    }

    // Pointer step `j` (`post_step`), which the access took: its result in its parameter's register, as
    // `def_step` gives it; its instruction emits nothing.
    fn took_step(self: &mut Self, j: u32) {
        let b = self.cr.b();
        let s = b.insts[j as usize];
        let r = self.cr.va[(b.insts.len() as u32 + (s.a & ~VPARAM)) as usize].reg;
        let w = self.cr.va.index_mut(j as usize);
        w.reg = r;
        w.dirty = false;
        w.clean = false;
        self.stepped.push(j);
        // The plan gave the step that register (`step_else`): it holds it from here.
        if self.cr.lv.seg_val(j) {
            self.cr.seg_in(self.cr.lv.seg_of(j, self.cr.pos));
        }
    }

    // Whether pointer step `j` has a register that is not `r`, its parameter's: the plan's for it in this
    // block.
    const fn step_else(self: &Self, j: u32, r: u8) bool {
        if !self.cr.lv.seg_val(j) {
            return false;
        }
        let s = self.cr.lv.seg_of(j, self.cr.pos);
        return s == NONE || self.cr.seg_reg[s as usize] != r;
    }

    // How many runs of four stores from store `i` on in its block (at most ZERO_QUADS) each write 0 to 8
    // bytes, at consecutive offsets of one address, none volatile or through a folded index.
    const fn zero_quads(self: &Self, i: u32) u32 {
        let b = self.cr.b();
        let bk = b.blocks[self.cr.lv.def_blk[i as usize] as usize];
        let t = b.insts[i as usize];
        let mut n: u32 = 0;
        // The block's terminator ends it: a store is never the last instruction.
        while i + n < bk.start + bk.len - 1 && n < 4 * ZERO_QUADS {
            let u = b.insts[(i + n) as usize];
            let mut k: u64 = 1;
            if u.op != O_STORE || u.a != t.a || (u.c as i32) as i64 != (t.c as i32) as i64 + 8 * n as i64 || (u.aux & MEM_VOLATILE) != 0 || self.cr.lv.fold[(i + n) as usize] || is_v(
                self.cr.vt(u.b),
            ) || type_bytes(self.cr.vt(u.b), self.cr.ptr) != 8 || !self.cr.const_of(u.b, &mut k) || k != 0 {
                break;
            }
            n += 1;
        }
        return n / 4;
    }

    // The register a store writes value `v` from: the zero register for 0.
    fn store_reg(self: &mut Self, v: Value) u8 {
        let mut k: u64 = 0;
        return if !is_v(self.cr.vt(v)) && self.cr.const_of(v, &mut k) && k == 0 {
            a::ZR as u8
        } else {
            self.reg(v)
        };
    }

    fn load(self: &mut Self, i: u32, t: Inst) bool {
        if self.cr.lv.pfold[i as usize] {
            return true; // its shuffles load the group (`lv::FOLD_LD3`)
        }
        // The result in the caller's memory already (`ret_load`).
        if i == self.ret_load {
            return true;
        }
        let ty = t.ty;
        // A part of a register-passed aggregate: its register already.
        for q in 0..self.taken.len() {
            if self.taken[q] as u32 == i {
                self.settle(i);
                return true;
            }
        }
        let partner = self.pair_next(i);
        if partner != NONE {
            let (base, off) = self.addr(t.a, t.c as i32);
            let size = type_bytes(ty, self.cr.ptr) as i64;
            let step = if partner == i + 1 && self.cr.b().insts[partner as usize].c as i32 > t.c as i32 {
                self.post_step(i, 2, -64 * size, 63 * size, size)
            } else {
                NONE
            };
            if self.pair(i, partner, base, off, step) {
                return true;
            }
        }
        let step = if in_mem(ty) && !in_vreg(ty) || partner != NONE {
            NONE
        } else {
            self.post_step(i, 1, -256, 255, 1)
        };
        if step != NONE {
            let (base, _) = self.addr(t.a, 0);
            let rd = if in_vreg(ty) {
                self.vec_def(i)
            } else {
                self.def_step(i)
            };
            // A v register's number within its file (v0 is 32).
            let rt = rd & 31;
            self.emit(a::ldst_post(mkind(ty, true), true, rt, base, self.cr.b().insts[step as usize].c as i32));
            self.cr.va.index_mut(i as usize).clean = !is_v(ty) && type_bits(ty, self.cr.ptr) < 64;
            self.took_step(step);
            return true;
        }
        if self.cr.lv.fold[i as usize] {
            let (rn, rm, sc, opt) = self.folded(i);
            let rd = if in_vreg(ty) {
                self.vec_def(i)
            } else {
                self.def_step(i)
            };
            self.mem_ix(mkind(ty, true), true, rd, rn, rm, sc, opt);
            self.cr.va.index_mut(i as usize).clean = !is_v(ty) && type_bits(ty, self.cr.ptr) < 64;
            return true;
        }
        let mut s: u32 = 0;
        let mut add: i64 = 0;
        if !in_mem(ty) && self.sym_mem(t.a, t.c as i32, type_bytes(ty, self.cr.ptr), &mut s, &mut add) {
            let rd = self.def(i);
            self.mem_sym(mkind(ty, true), true, rd, s, add);
            self.cr.va.index_mut(i as usize).clean = !is_v(ty) && type_bits(ty, self.cr.ptr) < 64;
            return true;
        }
        let (base, off) = self.addr(t.a, t.c as i32);
        if in_vreg(ty) {
            let rd = self.vec_def(i);
            self.mem(mkind(ty, true), true, rd, base, off);
            return true;
        }
        if in_mem(ty) {
            // Read in place when nothing writes the bytes while the value lives (`load_in_place`).
            if base == a::SP && self.cr.load_in_place(i, off) {
                return true;
            }
            let d = self.cr.mdef(i);
            self.copy_mem(a::SP, d, base, off, type_bytes(ty, self.cr.ptr));
            return true;
        }
        let rd = self.def_step(i);
        self.mem(mkind(ty, true), true, rd, base, off);
        self.cr.va.index_mut(i as usize).clean = !is_v(ty) && type_bits(ty, self.cr.ptr) < 64;
        return true;
    }

    // `rload`: per call of an aggregate result in registers, the loads right after it that its parts
    // give (`place::result_loads`), else 0.
    fn res_relays(self: &mut Self) {
        let b = self.cr.b();
        fill(&mut self.rload, b.insts.len(), 0);
        if b.slots.len() == 0 {
            return;
        }
        place::slot_uses(b, &self.cr.lv, &mut self.suse);
        for i in 0..b.insts.len() as u32 {
            let t = b.insts[i as usize];
            if (t.op == O_CALL || t.op == O_CALLIND) && (b.pool[t.b as usize + 2] & AGG) != 0 {
                self.call_layout(t);
                self.rload[i as usize] = place::result_loads(b, &self.cr.lv, &self.cr.lay, self.cr.ptr, &self.suse, i);
            }
        }
    }

    // Call `i` (`lay` its layout) of an aggregate result whose parts the loads after it read (`rload`):
    // each load's value in its part's register, which the result's memory never holds; the loads emit
    // nothing (`taken`). A load with a fixed home, or a second load of a part, moves to a register of its
    // own (no home is a part's register).
    fn relay_result(self: &mut Self, i: u32) {
        let b = self.cr.b();
        let rl = self.cr.lay.ret;
        for q in 0..rl.n as u32 {
            let pa = self.cr.lay.parts[(rl.p0 + q) as usize];
            self.cr.lock |= bit(preg(pa));
        }
        // The part registers a load took; a second load of that part takes a register of its own.
        let mut bound: u64 = 0;
        for k in 1..self.rload[i as usize] + 1 {
            let j = i + k;
            let pa = self.cr.lay.parts[(rl.p0 + place::result_part(&self.cr.lay, self.cr.ptr, b.insts[j as usize])) as usize];
            let r = preg(pa);
            self.taken.push(j);
            let x = self.cr.vx(j);
            if !self.cr.live_on(x) {
                continue;
            }
            if self.homed(x) || (bound >> r as u64 & 1) != 0 {
                let rd = self.def(j);
                self.move_reg(self.cr.vt(j), rd, r);
            } else {
                self.cr.bind(x, r);
                bound |= 1u64 << r as u64;
            }
        }
    }

    // `rstore`: when the result (an aggregate in registers) is written only by stores that end blocks
    // which return, each a whole part and only such stores between it and the `ret`, 1 + each one's part:
    // the first of each run moves the run's values into the part registers (`ret_moves`), and the return
    // reads no memory. All 0 when not.
    fn ret_stores(self: &mut Self) {
        let b = self.cr.b();
        let ni = b.insts.len();
        fill(&mut self.cr.rstore, ni, 0);
        self.rparts = 0;
        let rt = b.pool[b.sig as usize + 2];
        if self.cr.self_lay.ret.kind != ab::L_REG || (rt & AGG) == 0 {
            return;
        }
        let pv = VPARAM | b.blocks[0].param_start + b.pool[b.sig as usize];
        for k in 0..b.blocks.len() {
            let bk = b.blocks[k];
            let end = bk.start + bk.len - 1;
            // The run of result stores right before a `ret`.
            let mut run = end;
            if b.insts[end as usize].op == O_RET {
                while run > bk.start && self.part_store(b.insts[run as usize - 1], pv) != NONE {
                    run -= 1;
                }
            }
            for i in bk.start..end + 1 {
                let t = b.insts[i as usize];
                lv::each_use(b, t, &mut self.cr.uses);
                let mut reads = false;
                for q in 0..self.cr.uses.len() {
                    reads = reads || self.cr.lv.seen(self.cr.uses[q]) == pv;
                }
                if !reads {
                    continue;
                }
                // The `ret` reads the result's memory: the stores before it, which become its moves.
                if i == end && t.op == O_RET {
                    continue;
                }
                if i < run || i == end {
                    fill(&mut self.cr.rstore, ni, 0);
                    return;
                }
                self.cr.rstore[i as usize] = self.part_store(t, pv) + 1;
            }
        }
        let rl = self.cr.self_lay.ret;
        for q in 0..rl.n as u32 {
            let pa = self.cr.self_lay.parts[(rl.p0 + q) as usize];
            self.rparts |= bit(preg(pa));
        }
    }

    // The result part store `t` writes whole through the result's address `pv`, else NONE.
    const fn part_store(self: &Self, t: Inst, pv: Value) u32 {
        if t.op != O_STORE || t.a != pv || t.b == pv || (t.aux & MEM_VOLATILE) != 0 {
            return NONE;
        }
        let ty = self.cr.vt(t.b);
        let rl = self.cr.self_lay.ret;
        for q in 0..rl.n as u32 {
            let pa = self.cr.self_lay.parts[(rl.p0 + q) as usize];
            if pa.off == t.c && pa.size as u32 == type_bytes(ty, self.cr.ptr) && pa.v == is_v(ty) && !in_mem(ty) {
                return q;
            }
        }
        return NONE;
    }

    // Result store `i`, the first of its run (`ret_stores`): the values of the run's stores into their
    // parts' registers as one parallel move (the last store of a part wins), constants after.
    fn ret_moves(self: &mut Self, i: u32) {
        let b = self.cr.b();
        let bk = b.blocks[self.cr.lv.def_blk[i as usize] as usize];
        let end = bk.start + bk.len - 1;
        let rl = self.cr.self_lay.ret;
        self.mv.truncate(0);
        let mut seen: u32 = 0;
        let mut vals = Vector::<u64>::new();
        // Each step goes back one store of the run.
        let mut j = end;
        while j > i {
            j -= 1;
            let q = self.cr.rstore[j as usize] - 1;
            if (seen >> q & 1) != 0 {
                continue;
            }
            seen |= 1u32 << q;
            let pa = self.cr.self_lay.parts[(rl.p0 + q) as usize];
            let r = preg(pa);
            let v = b.insts[j as usize].b;
            let src = self.loc_of(self.cr.vx(v));
            if src.kind == LC_VAL {
                vals.push(r as u64 << 32 | v as u64);
                continue;
            }
            self.mv.push(
                Mv {
                    src: src,
                    dst: Lc { kind: LC_REG, reg: r, off: 0, val: NONE },
                    v: pa.v,
                    bytes: pa.size,
                    done: false,
                },
            );
        }
        resolve_moves(self);
        for k in 0..vals.len() {
            self.materialize(vals[k] as u32, (vals[k] >> 32) as u8);
        }
    }

    fn store(self: &mut Self, t: Inst) bool {
        let ty = self.cr.vt(t.b);
        // A store a call takes the value of (`arg_relays`) writes nothing.
        if self.cr.lv.relay.len() != 0 && self.cr.lv.relay[self.cur as usize] != NONE {
            return true;
        }
        // A store of the result's part: its run's first moves the run into the part registers.
        let c = self.cur;
        if self.cr.rstore[c as usize] != 0 {
            if c == self.cr.b().blocks[self.cr.lv.def_blk[c as usize] as usize].start || self.cr.rstore[c as usize - 1] == 0 {
                self.ret_moves(c);
            }
            return true;
        }
        // A call's result store into the slot the call wrote it to (`into_store`) writes nothing.
        if self.cur == self.into_store {
            return true;
        }
        // A parameter's store into the slot whose bytes are its own (`salias`) writes nothing.
        if (t.a & (VPARAM | VFLAG)) == 0 && self.cr.b().insts[t.a as usize].op == O_SLOTADDR {
            let x = self.salias[self.cr.b().insts[t.a as usize].a as usize];
            if x != NONE && x != SLOT_RET && x == self.cr.vx(t.b) {
                return true;
            }
        }
        let partner = self.pair_next(self.cur);
        if partner != NONE {
            let (base, off) = self.addr(t.a, t.c as i32);
            let size = type_bytes(ty, self.cr.ptr) as i64;
            let step = if partner == self.cur + 1 && self.cr.b().insts[partner as usize].c as i32 > t.c as i32 {
                self.post_step(self.cur, 2, -64 * size, 63 * size, size)
            } else {
                NONE
            };
            if self.pair(self.cur, partner, base, off, step) {
                return true;
            }
        }
        let step = if in_mem(ty) && !in_vreg(ty) || partner != NONE {
            NONE
        } else {
            self.post_step(self.cur, 1, -256, 255, 1)
        };
        if step != NONE {
            let (base, _) = self.addr(t.a, 0);
            let mut k: u64 = 0;
            let r = if in_vreg(ty) {
                self.vec_use(t.b, V0 + 30) as u32
            } else if !is_v(ty) && self.cr.const_of(t.b, &mut k) && k == 0 {
                a::ZR
            } else {
                self.reg(t.b) as u32
            };
            // A v register's number within its file.
            let rt = if r >= V0 as u32 {
                r - V0 as u32
            } else {
                r
            };
            self.emit(a::ldst_post(mkind(ty, false), false, rt, base, self.cr.b().insts[step as usize].c as i32));
            self.took_step(step);
            return true;
        }
        if self.cr.lv.fold[self.cur as usize] {
            let (rn, rm, sc, opt) = self.folded(self.cur);
            let mut k: u64 = 0;
            let r = if in_vreg(ty) {
                self.vec_use(t.b, V0 + 30)
            } else if !is_v(ty) && self.cr.const_of(t.b, &mut k) && k == 0 {
                a::ZR as u8
            } else {
                self.reg(t.b)
            };
            self.mem_ix(mkind(ty, false), false, r, rn, rm, sc, opt);
            return true;
        }
        let mut s: u32 = 0;
        let mut add: i64 = 0;
        let sym = !in_mem(ty) && self.sym_mem(t.a, t.c as i32, type_bytes(ty, self.cr.ptr), &mut s, &mut add);
        let mut base: u32 = 0;
        let mut off: i64 = 0;
        if !sym {
            let (b, o) = self.addr(t.a, t.c as i32);
            base = b;
            off = o;
        }
        if in_vreg(ty) {
            let r = self.vec_use(t.b, V0 + 30);
            self.mem(mkind(ty, false), false, r, base, off);
            return true;
        }
        if in_mem(ty) {
            let (sb, so) = self.mloc(t.b);
            self.copy_mem(base, off, sb, so, type_bytes(ty, self.cr.ptr));
            return true;
        }
        let mut k: u64 = 0;
        let r = if !is_v(ty) && self.cr.const_of(t.b, &mut k) && k == 0 {
            a::ZR as u8
        } else {
            self.reg(t.b)
        };
        if sym {
            self.mem_sym(mkind(ty, false), false, r, s, add);
        } else {
            self.mem(mkind(ty, false), false, r, base, off);
        }
        return true;
    }

    // `memcpy` and `memset`: inline for a constant size up to MEM_INLINE bytes (an overlapping copy loads
    // every chunk before storing one), else a call of the C library's routine.
    fn mem_block(self: &mut Self, i: u32, t: Inst) bool {
        let mut n: u64 = 0;
        let known = self.cr.const_of(t.c, &mut n);
        let overlap = t.op == O_MEMCPY && t.aux == MEM_OVERLAP;
        if known && n == 0 {
            return true; // no byte to write
        }
        if known && n <= MEM_INLINE {
            let (db, doff) = self.addr(t.a, 0);
            if t.op == O_MEMSET {
                let mut k: u64 = 0;
                let byte = if self.cr.const_of(t.b, &mut k) {
                    k & 0xFF
                } else {
                    0x100
                };
                let src = if byte == 0 {
                    a::ZR as u8
                } else if byte == 0x100 {
                    let rb = self.reg(t.b) as u32;
                    // Replicate the byte into every byte of x16.
                    self.emit(a::uxt(a::IP0, rb, 8));
                    self.mov_imm(a::IP1 as u8, 0x0101010101010101, true);
                    self.emit(a::mul(true, a::IP0, a::IP0, a::IP1));
                    a::IP0 as u8
                } else {
                    self.mov_imm(a::IP0 as u8, byte * 0x0101010101010101, true);
                    a::IP0 as u8
                };
                let mut at: u32 = 0;
                // 32-byte chunks by one STP of q31 holding the byte in each lane (`movi` of 0, else `dup` of the
                // byte x16 holds), where the pair form reaches every chunk's offset (clang's `movi` and `stp q`).
                if n >= 32 && qpair_fits(doff) && qpair_fits(doff + (n as i64 & ~31) - 32) {
                    if byte == 0 {
                        // MOVI V31.2D, #0.
                        self.emit(0x6F00E41F);
                    } else {
                        // DUP V31.16B, W16.
                        self.emit(0x4E010C00 | a::IP0 << 5 | 31);
                    }
                    self.frame_use(db);
                    while n as u32 - at >= 32 {
                        self.emit(a::ldstp(a::M_VQ, false, 2, 31, 31, db, (doff + at as i64) as i32));
                        at += 32;
                    }
                }
                // Then 16 bytes by one STP of the general register, 8, 4, 2 and 1 bytes.
                if n as u32 - at >= 16 && xpair_fits(doff + at as i64) {
                    self.frame_use(db);
                    self.emit(a::ldstp(a::M_X, false, 2, src, src, db, (doff + at as i64) as i32));
                    at += 16;
                }
                while at as u64 < n {
                    let left = n as u32 - at;
                    let step = chunk(left, 8);
                    self.mem(size_kind(step), false, src, db, doff + at as i64);
                    at += step;
                }
                return true;
            }
            let (sb, soff) = self.addr(t.b, 0);
            if !overlap || n <= 16 && (n & n - 1) == 0 {
                self.copy_mem(db, doff, sb, soff, n as u32);
                return true;
            }
            // Every chunk into a register first; two 16-byte chunks by one LDP and one STP where the pair
            // forms reach both of their offsets.
            let mut regs = Vector::<u8>::new();
            let mut at: u32 = 0;
            while at as u64 < n {
                let left = n as u32 - at;
                let step = chunk(left, 16);
                let r = self.tmp(step == 16);
                if left >= 32 && qpair_fits(soff + at as i64) && qpair_fits(doff + at as i64) {
                    let r2 = self.tmp(true);
                    self.frame_use(sb);
                    self.emit(a::ldstp(a::M_VQ, true, 2, r - V0, r2 - V0, sb, (soff + at as i64) as i32));
                    regs.push(r);
                    regs.push(r2);
                    at += 32;
                    continue;
                }
                self.mem(ast::pick(step == 16, a::M_VQ, size_kind(step)), true, r, sb, soff + at as i64);
                regs.push(r);
                at += step;
            }
            at = 0;
            let mut q: usize = 0;
            while q < regs.len() {
                let left = n as u32 - at;
                let step = chunk(left, 16);
                if left >= 32 && qpair_fits(soff + at as i64) && qpair_fits(doff + at as i64) {
                    self.frame_use(db);
                    self.emit(
                        a::ldstp(a::M_VQ, false, 2, regs[q] - V0, regs[q + 1] - V0, db, (doff + at as i64) as i32),
                    );
                    q += 2;
                    at += 32;
                    continue;
                }
                self.mem(ast::pick(step == 16, a::M_VQ, size_kind(step)), false, regs[q], db, doff + at as i64);
                q += 1;
                at += step;
            }
            return true;
        }
        let name = if t.op == O_MEMSET {
            "memset"
        } else if overlap {
            "memmove"
        } else {
            "memcpy"
        };
        let vs: [Value; 3] = [t.a, t.b, t.c];
        if self.cr.mem_tail(i, t) {
            self.rt_args(vs);
            let os = self.cr.obj().sym(name);
            self.tails.push(self.code.len() as u64 << 32 | os as u64);
            self.emit(a::b(0));
            self.tail_ret = i + 1;
            return true;
        }
        return self.rt_call(i, name, vs, T_NONE);
    }

    // The `y` of 32- or 64-bit select `t` that is `max(y, 0)` on a folded signed comparison of a value `x`
    // with 0 (`x < 0 ? 0 : y`, `x <= 0 ? 0 : y`, `x > 0 ? y : 0`, `x >= 0 ? y : 0`), `y` either `x` or of
    // its sign (`same_sign`); VNONE when not.
    const fn max_zero(self: &Self, t: Inst) Value {
        let bits = type_bits(t.ty, self.cr.ptr);
        if !is_int(t.ty) || bits != 32 && bits != 64 || (t.a & (VPARAM | VFLAG)) != 0 || !self.cr.lv.pfold[t.a as usize] || self.cr.lv.conj[t.a as usize] != 0 {
            return VNONE;
        }
        let c = self.cr.b().insts[t.a as usize];
        let mut z: u64 = 1;
        if c.op != O_ICMP || !self.cr.const_of(c.b, &mut z) || z != 0 || self.cr.vt(c.a) != t.ty {
            return VNONE;
        }
        let mut k: u64 = 1;
        let low = (c.aux == C_SLT || c.aux == C_SLE) && self.cr.const_of(t.b, &mut k) && k == 0;
        let high = (c.aux == C_SGT || c.aux == C_SGE) && self.cr.const_of(t.c, &mut k) && k == 0;
        let y = if low {
            t.c
        } else if high {
            t.b
        } else {
            return VNONE;
        };
        return ast::pick(y == c.a || self.same_sign(y, c.a), y, VNONE);
    }

    // FEAT_CSSC: integer select `t` (instruction `i`) of the two operands of an ordering comparison it
    // tests, `x < y ? x : y` or `x < y ? y : x` and the other orders, as their minimum or maximum (SMIN,
    // SMAX, UMIN, UMAX of the comparison's signedness): no comparison, no flags. A narrower type extends
    // both operands by that signedness first and takes the 32-bit form; a constant operand that fits 8
    // bits is the immediate form's. Whether it did.
    fn min_max(self: &mut Self, i: u32, t: Inst) bool {
        let bits = type_bits(t.ty, self.cr.ptr);
        if !self.cpu().cssc || !is_int(t.ty) || bits > 64 || (t.a & (VPARAM | VFLAG)) != 0 || self.cr.lv.conj[t.a as usize] != 0 {
            return false;
        }
        let c = self.cr.b().insts[t.a as usize];
        if c.op != O_ICMP || c.aux < C_SLT || c.aux > C_UGE || self.cr.vt(c.a) != t.ty {
            return false;
        }
        let direct = t.b == c.a && t.c == c.b;
        if !direct && !(t.b == c.b && t.c == c.a) {
            return false;
        }
        // `x < y ? x : y` is the minimum; a greater-than test or the swapped sides make the maximum.
        let less = c.aux == C_SLT || c.aux == C_SLE || c.aux == C_ULT || c.aux == C_ULE;
        let signed = signed_cond(c.aux);
        let opc = ast::pick(less == direct, 2u32, 0u32) | ast::pick(signed, 0u32, 1u32);
        let sf = bits == 64;
        let rn = if bits < 32 {
            self.ext(c.a, signed, bits)
        } else {
            self.reg(c.a)
        } as u32;
        let mut k: u64 = 0;
        let kv: i64 = if !self.cr.const_of(c.b, &mut k) {
            256
        } else if signed {
            sign_extend(k, bits)
        } else {
            k as i64
        };
        if a::minmax_imm_fits(opc, kv) {
            let rd = self.def_step(i) as u32;
            self.emit(a::minmax_imm(sf, opc, rd, rn, kv));
        } else {
            let rm = if bits < 32 {
                self.ext(c.b, signed, bits)
            } else {
                self.reg(c.b)
            } as u32;
            let rd = self.def_step(i) as u32;
            self.emit(a::dp2(sf, a::DP2_SMAX + opc, rd, rn, rm));
        }
        // A 32-bit operation clears the bits above; a narrower result is clean when zero-extended.
        self.cr.va.index_mut(i as usize).clean = bits == 32 || bits < 32 && !signed;
        return true;
    }

    // FEAT_CSSC: integer select `t` (instruction `i`) of `x` and its negation by the sign of `x`, `x < 0 ?
    // -x : x` (or `<= 0`, or `x > 0 ? x : -x`, `>= 0`), as ABS of `x`: no comparison, no flags. A narrower
    // type sign-extends `x` and takes the 32-bit form. Whether it did.
    fn abs_select(self: &mut Self, i: u32, t: Inst) bool {
        let bits = type_bits(t.ty, self.cr.ptr);
        if !self.cpu().cssc || !is_int(t.ty) || bits > 64 || (t.a & (VPARAM | VFLAG)) != 0 || self.cr.lv.conj[t.a as usize] != 0 {
            return false;
        }
        let c = self.cr.b().insts[t.a as usize];
        let mut z: u64 = 1;
        if c.op != O_ICMP || !self.cr.const_of(c.b, &mut z) || z != 0 || self.cr.vt(c.a) != t.ty {
            return false;
        }
        let below = c.aux == C_SLT || c.aux == C_SLE;
        if !below && c.aux != C_SGT && c.aux != C_SGE {
            return false;
        }
        let (neg, x) = if below {
            (t.b, t.c)
        } else {
            (t.c, t.b)
        };
        let (kind, base) = lv::cs_base(self.cr.b(), neg);
        if x != c.a || kind != lv::CS_NEG || base != x {
            return false;
        }
        let rn = if bits < 32 {
            self.ext(x, true, bits)
        } else {
            self.reg(x)
        } as u32;
        let rd = self.def_step(i) as u32;
        self.emit(a::dp1(bits == 64, a::DP1_ABS, rd, rn));
        self.cr.va.index_mut(i as usize).clean = bits == 32;
        return true;
    }

    // Whether value `y` is negative exactly when `x` is, `x` where so: `y` a select of `x` and a constant
    // at least 0 that it takes only where `x > k` (`k` at least -1) or `x >= k` (`k` at least 0), as a
    // clamp's upper bound.
    const fn same_sign(self: &Self, y: Value, x: Value) bool {
        if (y & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let s = self.cr.b().insts[y as usize];
        if s.op != O_SELECT || s.c != x || (s.a & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let q = self.cr.b().insts[s.a as usize];
        let bits = type_bits(s.ty, self.cr.ptr);
        let mut kv: u64 = 0;
        let mut kq: u64 = 0;
        if q.op != O_ICMP || q.a != x || !self.cr.const_of(s.b, &mut kv) || !self.cr.const_of(q.b, &mut kq) {
            return false;
        }
        let kvs = sign_extend(kv, bits);
        let kqs = sign_extend(kq, bits);
        return kvs >= 0 && (q.aux == C_SGT && kqs >= -1 || q.aux == C_SGE && kqs >= 0);
    }

    // Whether the flags the word `w` at code index `at` set still hold: it is there, and each word after it
    // writes no flags, as it is a move of an immediate, an `add`, `sub` or logical operation that sets no
    // flags, a conditional select, a load or a store.
    const fn flags_kept(self: &Self, at: u32, w: u32) bool {
        let n = self.code.len() as u32;
        if at >= n || self.code[at as usize] != w {
            return false;
        }
        for k in at + 1..n {
            let x = self.code[k as usize];
            let movw = (x & 0x1F800000) == 0x12800000;
            let logi = (x & 0x1F800000) == 0x12000000 && (x >> 29 & 3) != 3;
            let logr = (x & 0x1F000000) == 0x0A000000 && (x >> 29 & 3) != 3;
            let addi = (x & 0x1F000000) == 0x11000000 && (x >> 29 & 1) == 0;
            let addr = (x & 0x1F000000) == 0x0B000000 && (x >> 29 & 1) == 0;
            let csel = (x & 0x1FE00000) == 0x1A800000 && (x >> 29 & 1) == 0;
            let ldst = (x & 0x0A000000) == 0x08000000;
            if !(movw || logi || logr || addi || addr || csel || ldst) {
                return false;
            }
        }
        return true;
    }

    fn select_op(self: &mut Self, i: u32, t: Inst) bool {
        let ty = t.ty;
        // `max(x, 0)`: `bic rd, x, x, asr #(bits - 1)`, no comparison.
        let mz = self.max_zero(t);
        if mz != VNONE {
            let bits = type_bits(ty, self.cr.ptr);
            let rx = self.reg(mz) as u32;
            let rd = self.def_step(i) as u32;
            self.emit(a::logic_reg(bits == 64, 0, true, rd, rx, rx, 2, bits - 1));
            return true;
        }
        if self.min_max(i, t) || self.abs_select(i, t) {
            return true;
        }
        let cx = self.cr.vx(t.a);
        let fc = self.folded_cmp(t.a);
        let cc = if fc != NONE {
            fc
        } else if self.pend.inst == cx && self.pend.inst != NONE {
            self.pend.cc
        } else if self.btest_x == cx && self.flags_kept(self.btest_at, self.btest_w) {
            // An earlier select of the block tested it, and nothing since wrote the flags.
            self.btest_cc
        } else {
            let rc = self.reg(t.a);
            self.emit(a::logic_imm(false, 3, a::ZR, rc, a::logical_imm(0xFF, false)));
            self.tested(cx, a::NE);
            a::NE
        };
        if in_mem(ty) {
            let (b1, o1) = self.mloc(t.b);
            let (b2, o2) = self.mloc(t.c);
            let ra = self.tmp(false);
            let rb = self.tmp(false);
            self.add_off(ra, b1, o1);
            self.add_off(rb, b2, o2);
            self.emit(a::csel(true, 0, 0, ra, ra, rb, cc));
            let d = self.cr.mdef(i);
            self.copy_mem(a::SP, d, ra, 0, type_bytes(ty, self.cr.ptr));
            return true;
        }
        if !is_v(ty) && self.cond_sel(i, t, cc) {
            return true;
        }
        // An integer 0 is the zero register.
        let rb = self.reg_or_zr(t.b, ty);
        let rc = self.reg_or_zr(t.c, ty);
        let rd = self.def_step(i);
        if is_v(ty) {
            self.emit(a::fcsel(ty == T_F64, rd - V0, rb - V0, rc - V0, cc));
        } else {
            self.emit(a::csel(true, 0, 0, rd, rb, rc, cc));
        }
        return true;
    }

    // Integer select `t`, instruction `i`, on condition `cc` as one conditional instruction from one side
    // (`csinc`, `csinv`, `csneg`): a folded side that is a value plus 1, negated or inverted
    // (`lv::FOLD_CSEL`), or a side 1 or all ones, the other no constant 0 (the zero register gives it).
    // Whether it did.
    fn cond_sel(self: &mut Self, i: u32, t: Inst, cc: u32) bool {
        let bits = type_bits(t.ty, self.cr.ptr);
        let sf = bits == 64;
        let m = if sf {
            u64::MAX
        } else {
            (1u64 << bits as u64) - 1
        };
        let b = self.cr.b();
        let fb = (t.b & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.b as usize];
        let fc = (t.c & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.c as usize];
        if fb || fc {
            let (side, x, cond) = if fb {
                (t.b, t.c, a::invert(cc))
            } else {
                (t.c, t.b, cc)
            };
            // The other side (the zero register for 0), and the value the side steps from; `y - x` against
            // `x - y` negates it (`lv::neg_sub`).
            let (kind, base) = if lv::neg_sub(b, side, x) {
                (lv::CS_NEG, x)
            } else {
                lv::cs_base(b, side)
            };
            let rx = self.reg_or_zr(x, t.ty) as u32;
            let rm = if base == x {
                rx
            } else {
                self.reg(base) as u32
            };
            let rd = self.def_step(i) as u32;
            let (op, o2) = if kind == lv::CS_INC {
                (0u32, 1u32)
            } else if kind == lv::CS_NOT {
                (1u32, 0u32)
            } else {
                (1u32, 1u32)
            };
            self.emit(a::csel(sf, op, o2, rd, rx, rm, cond));
            return true;
        }
        let mut kb: u64 = 0;
        let mut kc: u64 = 0;
        let cb = self.cr.const_of(t.b, &mut kb);
        let cc2 = self.cr.const_of(t.c, &mut kc);
        // The other side may be a constant too, but 0, which `csel` with the zero register or `cset` takes.
        let ob = cb && !(cc2 && (kc & m) == 0) && ((kb & m) == 1 || (kb & m) == m);
        let oc = cc2 && !(cb && (kb & m) == 0) && ((kc & m) == 1 || (kc & m) == m);
        if !ob && !oc {
            return false;
        }
        let (x, k, cond) = if ob {
            (t.c, kb & m, a::invert(cc))
        } else {
            (t.b, kc & m, cc)
        };
        let rx = self.reg(x) as u32;
        let rd = self.def_step(i) as u32;
        // `csinc rd, x, zr` gives 1 where the condition fails, `csinv rd, x, zr` all ones.
        self.emit(a::csel(sf, (k != 1) as u32, (k == 1) as u32, rd, rx, a::ZR, cond));
        return true;
    }

    // Whether `v` is a float constant zero of either sign (`fcmp` against #0.0 compares it).
    const fn fzero(self: &Self, v: Value) bool {
        if (v & (VPARAM | VFLAG)) != 0 || v == VNONE || self.cr.b().insts[v as usize].op != O_FCONST {
            return false;
        }
        let k = self.cr.b().insts[v as usize];
        let bits = k.b as u64 << 32 | k.a as u64;
        return if k.ty == T_F64 {
            bits << 1 == 0
        } else {
            (bits & 0x7FFFFFFF) == 0
        };
    }

    // Value `v` of type `ty` in a register: the zero register for an integer constant 0.
    fn reg_or_zr(self: &mut Self, v: Value, ty: u8) u8 {
        let mut k: u64 = 0;
        if !is_v(ty) && self.cr.const_of(v, &mut k) && k == 0 {
            return a::ZR as u8;
        }
        return self.reg(v);
    }

    // `va_arg`: the next variadic argument from the `va_list` at `t.a`. Apple's is a pointer to 8-byte
    // stack slots; the standard one reads the save areas while their registers last, then the stack.
    fn va_arg(self: &mut Self, i: u32, t: Inst) bool {
        let ra = self.reg(t.a) as u32;
        let ty = t.ty;
        let ap = self.tmp(false);
        let sz = type_bytes(ty, self.cr.ptr);
        let al16 = type_align(ty, self.cr.ptr) == 16;
        if self.apple {
            self.mem(a::M_X, true, ap, ra, 0);
            if al16 {
                self.emit(a::add_imm(true, ap, ap, 15));
                self.emit(a::logic_imm(true, 0, ap, ap, a::logical_imm(~15u64, true)));
            }
        } else {
            self.va_std_addr(ty, ra, ap);
        }
        if in_mem(ty) {
            let d = self.cr.mdef(i);
            self.copy_mem(a::SP, d, ap, 0, sz);
        } else {
            let rd = self.def(i);
            self.mem(mkind(ty, true), true, rd, ap, 0);
        }
        if self.apple {
            self.emit(a::add_imm(true, ap, ap, sz + 7 & ~7u32));
            self.mem(a::M_X, false, ap, ra, 0);
        }
        return true;
    }

    // `ap` = the address of the next variadic argument of type `ty` in the standard `va_list` at `ra`
    // ({stack, gr_top, vr_top, gr_offs, vr_offs}), which moves past it.
    fn va_std_addr(self: &mut Self, ty: u8, ra: u32, ap: u8) {
        let sz = type_bytes(ty, self.cr.ptr);
        let (vr, n, es, byref) = cc::va_place(self.cr.b(), ty, self.cr.ptr, self.vregs);
        let off = self.tmp(false);
        let field: u32 = ast::pick(vr, 28, 24);
        let step = if vr {
            16 * n
        } else {
            8 * n
        };
        // From the save area while the offset stays at most 0 past the argument.
        self.mem(a::M_SW, true, off, ra, field);
        let w_stack = self.code.len() as u32;
        self.emit(a::tbz(false, off, 63, 0));
        if !vr && type_align(ty, self.cr.ptr) == 16 {
            self.emit(a::add_imm(true, off, off, 15));
            self.emit(a::logic_imm(true, 0, off, off, a::logical_imm(~15u64, true)));
        }
        self.emit(a::add_imm(true, ap, off, step));
        self.mem(a::M_W, false, ap, ra, field);
        self.emit(a::cmp_imm(true, ap, 0));
        let w_over = self.code.len() as u32;
        self.emit(a::bcond(a::GT, 0));
        self.mem(a::M_X, true, ap, ra, ast::pick(vr, 16i64, 8i64));
        self.emit(a::addsub_reg(true, 0, false, ap, ap, off, 0, 0));
        if vr && n > 1 {
            // One element per 16-byte register slot: gather them into a slot.
            let g = self.cr.slot_alloc(sz, 16);
            for k in 0..n {
                self.copy_mem(a::SP, g + k * es, ap, 16 * k, es);
            }
            self.add_off(ap, a::SP, g);
        }
        let w_done = self.code.len() as u32;
        self.emit(a::b(0));
        // From the stack: 8-byte slots, 16-aligned for a 16-byte alignment.
        self.here(w_stack);
        self.here(w_over);
        self.mem(a::M_X, true, ap, ra, 0);
        if type_align(ty, self.cr.ptr) == 16 && !byref {
            self.emit(a::add_imm(true, ap, ap, 15));
            self.emit(a::logic_imm(true, 0, ap, ap, a::logical_imm(~15u64, true)));
        }
        let used = if byref {
            8
        } else {
            sz + 7 & ~7u32
        };
        self.emit(a::add_imm(true, off, ap, used));
        self.mem(a::M_X, false, off, ra, 0);
        self.here(w_done);
        if byref {
            self.mem(a::M_X, true, ap, ap, 0);
        }
    }

    // Atomic loads, stores, read-modify-writes, compare-and-swaps and fences: an acquire load `ldapr`
    // with FEAT_LRCPC (`Package.rcpc`; a sequentially consistent one `ldar`); with LSE (`Package.lse`)
    // one instruction each, else a loop of exclusive loads and stores (`llsc_rmw`).
    fn atomic(self: &mut Self, i: u32, t: Inst) bool {
        let op = t.op;
        if op == O_FENCE {
            if (t.aux & 7) != MO_RELAXED {
                self.emit(a::DMB_ISH);
            }
            return true;
        }
        let ty = if op == O_ALOAD || op == O_ARMW {
            t.ty
        } else {
            self.cr.vt(t.b)
        };
        assert(!in_mem(ty) && !is_v(ty), "a64gen: an atomic access of a type the verifier rejects");
        let size = type_bytes(ty, self.cr.ptr).trailing_zeros() as u32;
        let ord = t.aux & 7;
        let acq = ord == MO_ACQUIRE || ord == MO_ACQ_REL || ord == MO_SEQ_CST;
        let rel = ord == MO_RELEASE || ord == MO_ACQ_REL || ord == MO_SEQ_CST;
        // The address in a register.
        let (base, off) = self.addr(
            t.a,
            if op == O_ACAS {
                0
            } else {
                t.c as i32
            },
        );
        let rp = if base == a::SP || base == a::FP || off != 0 {
            self.add_off(a::IP1 as u8, base, off);
            a::IP1
        } else {
            base
        };
        if op == O_ALOAD {
            let rd = self.def_step(i) as u32;
            if ord == MO_ACQUIRE && self.cpu().rcpc {
                self.emit(a::ldapr(size, rd, rp));
            } else if acq {
                self.emit(a::ldar(size, true, rd, rp));
            } else {
                self.emit(a::ldst_uimm(size_kind(1u32 << size), true, rd, rp, 0));
            }
            return true;
        }
        if op == O_ASTORE {
            let rv = self.reg(t.b) as u32;
            if rel {
                self.emit(a::ldar(size, false, rv, rp));
            } else {
                self.emit(a::ldst_uimm(size_kind(1u32 << size), false, rv, rp, 0));
            }
            return true;
        }
        if op == O_ARMW {
            let r = t.aux >> 4;
            let rv = self.reg(t.b) as u32;
            // One instruction with LSE, which reads its operands before it writes: a dying one's register.
            let rd = self.def_step(i) as u32;
            if !self.cpu().lse {
                self.llsc_rmw(size, r, acq, rel, rv, rd, rp);
                return true;
            }
            let mut src = rv;
            let opc = if r == RMW_XCHG {
                a::LSE_SWP
            } else if r == RMW_ADD {
                a::LSE_ADD
            } else if r == RMW_SUB {
                self.emit(a::addsub_reg(true, 1, false, a::IP0, a::ZR, rv, 0, 0));
                src = a::IP0;
                a::LSE_ADD
            } else if r == RMW_AND {
                self.emit(a::logic_reg(true, 1, true, a::IP0, a::ZR, rv, 0, 0));
                src = a::IP0;
                a::LSE_CLR
            } else if r == RMW_OR {
                a::LSE_SET
            } else {
                a::LSE_EOR
            };
            self.emit(a::lse(size, opc, acq, rel, src, rd, rp));
            return true;
        }
        // Compare and swap: x16 takes the expected value and receives the old one.
        // A failure order stronger than the success order strengthens it, as C does.
        let fo = t.aux >> 3 & 7;
        let acq2 = acq || fo == MO_ACQUIRE || fo == MO_SEQ_CST;
        let rel2 = rel || fo == MO_SEQ_CST;
        let re = self.reg(t.b) as u32;
        let rn = self.reg(t.c) as u32;
        // Written by the last instruction, after every read: a dying operand's register may take it.
        let rd = if self.takes(i, t.a, rp as u8) {
            rp
        } else if self.takes(i, t.b, re as u8) {
            re
        } else if self.takes(i, t.c, rn as u8) {
            rn
        } else {
            self.def(i) as u32
        };
        if self.cpu().lse {
            self.emit(a::mov_reg(true, a::IP0, re));
            self.emit(a::cas(size, acq2, rel2, a::IP0, rn, rp));
            self.cmp_old(size, re);
        } else {
            // x16 takes the old value; the store runs when it equals the expected one, again while
            // another write broke the exclusive access. The flags hold the last comparison.
            let s = self.tmp(false) as u32;
            let top = self.code.len();
            self.emit(a::ldxr(size, acq2, a::IP0, rp));
            self.cmp_old(size, re);
            let ne = self.code.len() as u32;
            self.emit(a::bcond(a::NE, 0));
            self.emit(a::stxr(size, rel2, s, rn, rp));
            self.emit(a::cbz(false, true, s, (top as i32 - self.code.len() as i32) * 4));
            self.here(ne);
        }
        self.emit(a::cset(false, rd, a::EQ));
        self.cr.va.index_mut(i as usize).clean = true;
        return true;
    }

    // The flags of x16 (an atomic's old value, `1 << size` bytes) against the expected value in `re`, whose
    // bits above them may be any.
    fn cmp_old(self: &mut Self, size: u32, re: u32) {
        let sf = size == 3;
        if size < 2 {
            self.emit(a::addsub_ext(false, 1, true, a::ZR, a::IP0, re, size, 0));
        } else {
            self.emit(a::addsub_reg(sf, 1, true, a::ZR, a::IP0, re, 0, 0));
        }
    }

    // Read-modify-write `r` (RMW_*) of `1 << size` bytes at `rp` with `rv` without LSE: the old value
    // (into `rd`) by an exclusive load, the new one into x16, an exclusive store, again while another
    // write broke the exclusive access. `acq` and `rel` order the load and the store (both for a
    // sequentially consistent one, as GCC's loop).
    fn llsc_rmw(self: &mut Self, size: u32, r: u32, acq: bool, rel: bool, rv: u32, rd: u32, rp: u32) {
        let sf = size == 3;
        // The old value's register, which the loop reads after the load: not one of the operands.
        let o = if rd == rv || rd == rp {
            self.tmp(false) as u32
        } else {
            rd
        };
        let s = self.tmp(false) as u32;
        let top = self.code.len();
        self.emit(a::ldxr(size, acq, o, rp));
        let src = if r == RMW_XCHG {
            rv
        } else {
            if r == RMW_ADD || r == RMW_SUB {
                self.emit(a::addsub_reg(sf, (r == RMW_SUB) as u32, false, a::IP0, o, rv, 0, 0));
            } else {
                let opc = if r == RMW_AND {
                    0u32
                } else if r == RMW_OR {
                    1u32
                } else {
                    2u32
                };
                self.emit(a::logic_reg(sf, opc, false, a::IP0, o, rv, 0, 0));
            }
            a::IP0
        };
        self.emit(a::stxr(size, rel, s, src, rp));
        self.emit(a::cbz(false, true, s, (top as i32 - self.code.len() as i32) * 4));
        if o != rd {
            self.emit(a::mov_reg(true, rd, o));
        }
    }
}

// A branch condition: the flags (`cc`), a register compared with zero (`cbz`, `cbnz`: `cc` 64 for all
// its bits, else the low 32), or one bit of a register (`tbz`, `tbnz`: `cc` the bit).
struct Test {
    pub(package) kind: u8, // T_CC, T_CBZ, T_CBNZ, T_TBZ, T_TBNZ
    pub(package) cc: u32,
    pub(package) reg: u32,
}

extend Test as Copy {}

const T_CC: u8 = 0;
const T_CBZ: u8 = 1;
const T_CBNZ: u8 = 2;
const T_TBZ: u8 = 3;
const T_TBNZ: u8 = 4;

// Whether value `v` of `b` is an `O_HTOF`'s.
const fn half_conv_of(b: &Body, v: Value) bool {
    return (v & (VPARAM | VFLAG)) == 0 && b.insts[v as usize].op == O_HTOF;
}

// The words `adjoin` passes a comparison over.
const ADJOIN_SPAN: u32 = 32;
// Not a word `adjoin` passes over or moves (`move_writes`, `cmp_reads`).
const NOT_MOVE: u64 = u64::MAX;

// The general register `r` as a register bit (`move_writes`, `cmp_reads`); none for 31 (the zero register).
const fn xbit(r: u32) u64 {
    return ast::pick(r == 31, 0u64, 1u64 << r as u64);
}

// The vector register `r` as a register bit (`move_writes`, `cmp_reads`).
const fn vbit(r: u32) u64 {
    return 1u64 << (32 + r) as u64;
}

// The registers word `x` writes (`xbit`, `vbit`) when it is a move, a load or a store that reads and writes
// no flags, no stack pointer and no base register back, and does not read the code's address (`adr`,
// literal loads): a wide immediate move, a logical, sum or bitfield operation that sets no flags, an access
// of one register or a pair at an offset, `fmov`, a vector `mov`, `movi` or `dup`. NOT_MOVE for another word.
const fn move_writes(x: u32) u64 {
    let rd = x & 31;
    let sp = rd == 31;
    if (x & 0x1F800000) == 0x12800000 || (x & 0x1F000000) == 0x0A000000 && (x >> 29 & 3) != 3 || (x & 0x1F800000) == 0x13000000 {
        return xbit(rd);
    }
    if (x & 0x1F800000) == 0x12000000 && (x >> 29 & 3) != 3 || (x & 0x1F000000) == 0x11000000 && (x >> 29 & 1) == 0 {
        return ast::pick(sp, NOT_MOVE, xbit(rd));
    }
    if (x & 0x1F000000) == 0x0B000000 && (x >> 29 & 1) == 0 {
        // The extended register form's register 31 is the stack pointer.
        return ast::pick(sp && (x >> 21 & 1) == 1, NOT_MOVE, xbit(rd));
    }
    let v = (x >> 26 & 1) == 1;
    if (x & 0x3B000000) == 0x39000000 || (x & 0x3B200C00) == 0x38200800 || (x & 0x3B200C00) == 0x38000000 {
        let opc = x >> 22 & 3;
        // Stores, and PRFM (a 64-bit access of opc 2), write no register.
        if opc == 0 || v && opc == 2 || !v && opc == 2 && x >> 30 == 3 {
            return 0;
        }
        return ast::pick(v, vbit(rd), xbit(rd));
    }
    if (x & 0x3B800000) == 0x29000000 {
        if (x >> 22 & 1) == 0 {
            return 0;
        }
        let r2 = x >> 10 & 31;
        return ast::pick(v, vbit(rd) | vbit(r2), xbit(rd) | xbit(r2));
    }
    if (x & 0x7F3FFC00) == 0x1E260000 {
        return xbit(rd);
    }
    if (x & 0x7F3FFC00) == 0x1E270000 || (x & 0xFF3FFC00) == 0x1E204000 || (x & 0xBFE0FC00) == 0x0EA01C00 || (x & 0x9FF80400) == 0x0F000400 || (x & 0xBFE0FC00) == 0x0E000C00 {
        return vbit(rd);
    }
    return NOT_MOVE;
}

// The registers comparison word `x` reads (`xbit`, `vbit`; the stack pointer as none) when it writes the
// flags alone: `cmp`, `cmn` and `tst` of an immediate or a register, `ccmp`, `ccmn`, `fcmp`, `fcmpe`, `fccmp`.
// NOT_MOVE for another word.
const fn cmp_reads(x: u32) u64 {
    let rn = xbit(x >> 5 & 31);
    let rm = xbit(x >> 16 & 31);
    let zd = (x & 31) == 31;
    if zd && (x & 0x1F000000) == 0x11000000 && (x >> 29 & 1) == 1 || zd && (x & 0x1F800000) == 0x12000000 && (x >> 29 & 3) == 3 {
        return rn;
    }
    if zd && (x & 0x1F000000) == 0x0B000000 && (x >> 29 & 1) == 1 || zd && (x & 0x1F000000) == 0x0A000000 && (x >> 29 & 3) == 3 {
        return rn | rm;
    }
    if (x & 0x3FE00410) == 0x3A400000 {
        // Bit 11: the immediate form.
        return rn | ast::pick((x >> 11 & 1) == 0, rm, 0u64);
    }
    let vn = vbit(x >> 5 & 31);
    let vm = vbit(x >> 16 & 31);
    if (x & 0xFF20FC07) == 0x1E202000 {
        // Bit 3: a comparison with zero.
        return vn | ast::pick((x >> 3 & 1) == 0, vm, 0u64);
    }
    if (x & 0xFF200C00) == 0x1E200400 {
        return vn | vm;
    }
    return NOT_MOVE;
}

const fn invert_test(t: Test) Test {
    if t.kind == T_CC {
        return Test { kind: T_CC, cc: a::invert(t.cc), reg: 0 };
    }
    // T_CBZ and T_CBNZ, T_TBZ and T_TBNZ: each pair differs in the low bit of `kind - 1`.
    return Test { kind: (t.kind - 1 ^ 1) + 1, cc: t.cc, reg: t.reg };
}

// ---- Calls and control flow ----

extend Gen {
    // Before a call: every value in a caller-saved register that lives on or that the call reads goes to
    // its home, and those registers hold nothing after.
    fn spill_for_call(self: &mut Self) {
        let none = Vector::<u32>::new();
        self.clob = ~0u64;
        self.spill_around_call(&none, true);
        self.forget_caller_saved();
    }

    // Before a call: every value in a caller-saved register that the call reads, or that lives past a call
    // that comes `back` (not a sibling call, after which no code of the body runs), is in its home, and
    // only the values `keep` (the register arguments' sources) keep their registers, until
    // `forget_caller_saved`.
    fn spill_around_call(self: &mut Self, keep: &Vector<u32>, back: bool) {
        let mut m = self.cr.held & ~(XFIX | vfix() & ~self.vcs_tmp) & self.clob & ~self.lreg;
        // Each step clears one register's bit: at most 64 steps.
        while m != 0 {
            let r = m.trailing_zeros() as u8;
            m &= m - 1;
            let x = self.cr.owner[r as usize];
            if self.cr.va[x as usize].home == H_FIXED {
                continue;
            }
            let mut kept = false;
            for k in 0..keep.len() {
                kept = kept || keep[k] == x;
            }
            let mut used = back && self.cr.live_on(x);
            for k in 0..self.cr.uses.len() {
                used = used || !kept && self.cr.vx(self.cr.uses[k]) == x;
            }
            if used {
                self.spill(x);
            }
            if !kept {
                self.cr.va.index_mut(x as usize).reg = NOREG;
                self.cr.va.index_mut(x as usize).dirty = false;
                self.cr.set_owner(r, NONE);
            }
        }
        self.cr.lock = 0;
        self.cr.tmps = 0;
    }

    // A value the call reads after its argument moves (`late`: the callee, an address passed after them)
    // whose fixed home is a register the argument setup writes (`wr`: the plan holds homes in argument
    // registers across calls, `Live::seg_past`) goes to a free scratch register before the moves, else to
    // a slot, and is read there until `late_back`.
    fn late_away(self: &mut Self, late: &Vector<u32>, wr: u64) {
        for q in 0..late.len() {
            let x = late[q];
            let va = self.cr.va[x as usize];
            if va.home != H_FIXED || va.reg == NOREG || va.reg >= V0 || (wr & bit(va.reg)) == 0 {
                continue;
            }
            self.lwas.push(x);
            self.lva.push(va);
            self.lreg |= bit(va.reg);
            let free = XSCR & ~(self.cr.held | self.cr.lock | self.cr.tmps | self.cr.fixed_busy | self.llock);
            if free != 0 {
                let f = free.trailing_zeros() as u8;
                self.emit(a::mov_reg(true, f, va.reg));
                self.llock |= bit(f);
                self.cr.va.index_mut(x as usize).reg = f;
            } else {
                let off = self.cr.slot_alloc(8, 8);
                self.mem(a::M_X, false, va.reg, a::SP, off);
                let w = self.cr.va.index_mut(x as usize);
                w.reg = NOREG;
                w.home = H_SLOT;
                w.off = off as i32;
            }
        }
    }

    // The values `late_away` moved are in their homes again for the reads after the call: the argument
    // setup is done.
    fn late_back(self: &mut Self) {
        for q in 0..self.lwas.len() {
            let x = self.lwas[q] as usize;
            if self.cr.va[x].home == H_SLOT {
                self.cr.free_slots.push(8u64 << 32 | (self.cr.va[x].off as u32) as u64);
            }
            *self.cr.va.index_mut(x) = self.lva[q];
        }
        self.lwas.truncate(0);
        self.lva.truncate(0);
        self.llock = 0;
        self.lreg = 0;
    }

    // After a call's arguments are in place: the caller-saved registers hold no value.
    fn forget_caller_saved(self: &mut Self) {
        let mut m = self.cr.held & ~(XFIX | vfix() & ~self.vcs_tmp) & self.clob & ~self.lreg;
        // Each step clears one register's bit: at most 64 steps.
        while m != 0 {
            let r = m.trailing_zeros() as u8;
            m &= m - 1;
            let x = self.cr.owner[r as usize];
            if self.cr.va[x as usize].home == H_FIXED {
                continue;
            }
            self.cr.va.index_mut(x as usize).reg = NOREG;
            self.cr.va.index_mut(x as usize).dirty = false;
            self.cr.set_owner(r, NONE);
        }
    }

    fn call(self: &mut Self, i: u32, t: Inst) bool {
        let b = self.cr.b();
        let sig = t.b;
        let np = b.pool[sig as usize];
        let rt = b.pool[sig as usize + 2];
        // A call that does not return, of constant arguments: one call of the object's thunk for them.
        if self.const_call(i, t) {
            return true;
        }
        if self.tick[i as usize] != 0 {
            return self.tick_call(i);
        }
        self.call_layout(t);
        self.clob = ~0u64;
        let tpl = if t.op == O_CALL {
            self.intrinsic(t.a)
        } else {
            ""
        };
        // An intrinsic's instructions, its constant arguments in place.
        let mut text = String::new();
        if tpl.len() != 0 {
            self.cimm.truncate(0);
            self.cknown.truncate(0);
            for k in 0..np {
                let mut u: u64 = 0;
                self.cknown.push(self.cr.const_of(b.pool[(t.c + k) as usize], &mut u));
                self.cimm.push(u as i64);
            }
            if !intrin::expand(tpl, self.cimm[0..self.cimm.len()], self.cknown[0..self.cknown.len()], &mut text) {
                return self.cr.refuse("an intrinsic's immediate argument of no constant value");
            }
        }
        // A `bsl` in the form that writes its result over the operand `select_over` names.
        let sel = if tpl.len() != 0 && np == 3 {
            self.select_over(i, t, &text)
        } else {
            0u32
        };
        if sel != 0 {
            text = select_form(&text, sel);
        }
        // The template register the result arrives in: the result's, or the written operand's of that form.
        let rreg = if sel != 0 {
            self.cr.lay.parts[self.cr.lay.locs[sel as usize].p0 as usize].reg as u32
        } else if self.cr.lay.ret.kind == ab::L_REG {
            self.cr.lay.parts[self.cr.lay.ret.p0 as usize].reg as u32
        } else {
            NONE
        };
        let tx = text.as_str();
        if tpl.len() != 0 {
            // An intrinsic writes the registers it names and its arguments' and result's: the others
            // keep their values.
            // An integer argument whose register the template does not name is an immediate of its
            // instructions (`@k`): its register keeps its value (`imm_arg`).
            self.clob = 0;
            let na = self.cr.lay.nargs();
            for q in 0..self.cr.lay.parts.len() {
                let pa = self.cr.lay.parts[q];
                if pa.v || q >= na {
                    self.clob |= 1u64 << preg(pa) as u64;
                }
            }
            let mut j: usize = 0;
            while j < tx.len() {
                let st = j;
                while j < tx.len() {
                    let ch = tx.byte_at(j);
                    if !(ch >= b'a' && ch <= b'z' || ch >= b'0' && ch <= b'9') {
                        break;
                    }
                    j += 1;
                }
                if j > st {
                    let r = clobber_reg(tx.slice(st, j));
                    if r != NOREG {
                        self.clob |= 1u64 << r as u64;
                    }
                } else {
                    j += 1;
                }
            }
        }
        // A vector argument a register holds whole stays there: the template reads it under that
        // register's name in place of its argument register (`ren`), which it must not write and no part
        // or other name may be. A written one is renamed only when it is the result's and the argument
        // dies here: the result is then in the argument's register (`rres`). An argument in the register
        // another argument's name stands for waits for the others (`wait`): one of them that stays in its
        // own register frees that name, and the argument then stays too.
        fill(&mut self.cren, np as usize, false);
        let mut wait = Vector::<bool>::new();
        fill(&mut wait, np as usize, false);
        let mut from = Vector::<u32>::new();
        let mut to = Vector::<u32>::new();
        let mut rres = NOREG;
        // The result in the register of the parameter the back edge passes it to, which the template reads
        // as the written argument (`step_param`): an accumulator.
        let mut stepped = NONE;
        // An argument a one-instruction template reads and overwrites, which lives on: its sources read it in
        // its register, the destination stays (`intrin::vsplit_dest`).
        let mut src: (u32, u32) = (99, 99);
        for round in 0..2u32 {
            for k in 0..np {
                let loc = self.cr.lay.locs[k as usize];
                let v = b.pool[(t.c + k) as usize];
                let x = self.cr.vx(v);
                let vr = self.cr.va[x as usize].reg;
                let mut ok = tpl.len() != 0 && self.cr.lay.whole_vreg(loc, self.cr.vt(v)) && vr != NOREG && vr >= V0;
                // Free of the template, or already in its own argument register.
                let named = ok && (self.clob & bit(vr)) != 0 && vr != V0 + self.cr.lay.parts[loc.p0 as usize].reg;
                if round == 0 && named {
                    wait[k as usize] = true;
                    continue;
                }
                if round == 1 && !wait[k as usize] {
                    continue;
                }
                ok = ok && !named;
                for j in 0..to.len() {
                    ok = ok && to[j] != (vr - V0) as u32;
                }
                let pr = if ok {
                    self.cr.lay.parts[loc.p0 as usize].reg as u32
                } else {
                    0u32
                };
                ok = ok && !intrin::vlisted(tx, pr);
                let mut split = false;
                if ok && intrin::vwrites(true, tx, pr) {
                    let rl = self.cr.lay.ret;
                    let whole = rres == NOREG && self.cr.lay.whole_vreg(rl, t.ty);
                    let px = if whole && rreg == pr && !self.cr.dies(x) {
                        self.step_param(i)
                    } else {
                        NONE
                    };
                    if whole && rreg == pr && (self.cr.dies(x) || px == x) {
                        rres = vr;
                        if px == x {
                            stepped = px;
                        }
                    } else {
                        split = src.0 == 99 && vr != V0 + pr as u8 && intrin::vsplit_dest(true, tx, pr);
                        ok = split;
                    }
                }
                self.cren[k as usize] = ok;
                if split {
                    src = (pr, (vr - V0) as u32);
                } else if ok {
                    from.push(pr);
                    to.push(vr - V0);
                    self.clob &= ~bit(V0 + pr as u8);
                }
            }
        }
        // A result that lives on gets a register no later template names, when none is renamed yet: the
        // template's result register takes its name, and an argument there moves to it instead.
        let mut rmov = NONE;
        let rl = self.cr.lay.ret;
        if tpl.len() != 0 && rres == NOREG && self.cr.lay.whole_vreg(rl, t.ty) && self.cr.live_on(self.cr.vx(i)) {
            let mut taken = self.clob | self.cr.lock | self.cr.tmps;
            for j in 0..to.len() {
                taken |= bit(V0 + to[j] as u8);
            }
            // A register no value holds: a scratch home may live across the template. The plan's register for
            // the result first (`seg_take`), then one of v16..v29, which no template names, then in a loop a
            // callee-saved one (`alloc`).
            let free = valloc() & ~taken & ~self.cr.held;
            let pr = rreg;
            let csv = (free & vscr()) == 0 && self.loop_csv_free(taken);
            if (free != 0 || csv) && !intrin::vlisted(tx, pr) {
                let x = self.cr.vx(i);
                let mut f = NOREG;
                if self.cr.lv.seg_val(x) {
                    let s = self.cr.lv.seg_of(x, self.cr.lv.pos[self.cr.lv.def_blk[x as usize] as usize]);
                    if s != NONE && src.0 != 99 && self.cr.seg_reg[s as usize] == V0 + src.1 as u8 {
                        // The written argument's register, which the plan gives the result (`Live::cover`):
                        // the one instruction reads it before it writes (`vsplit_dest`); the result binds it
                        // after.
                        f = V0 + src.1 as u8;
                    } else if s != NONE && (free & bit(self.cr.seg_reg[s as usize])) != 0 {
                        f = self.seg_take(x);
                    }
                }
                // The register of the parameter the result's chain ends in (`chain_home`).
                if f == NOREG {
                    let px = self.chain_home(i);
                    if px != NONE && (taken & bit(self.cr.va[px as usize].reg)) == 0 {
                        f = self.cr.va[px as usize].reg;
                        stepped = px;
                    }
                }
                if f == NOREG && csv {
                    f = self.loop_csv(taken);
                } else if f == NOREG {
                    let high = free & vscr();
                    f = ast::pick(high != 0, high, free).trailing_zeros() as u8;
                }
                rmov = pr;
                rres = f;
                from.push(pr);
                to.push(f - V0);
                self.clob &= ~bit(V0 + pr as u8);
                self.clob |= bit(f);
            }
        }
        if from.len() != 0 || src.0 != 99 {
            let mut renamed = String::new();
            intrin::vrename(true, tx, from[0..from.len()], to[0..to.len()], src, &mut renamed);
            text = renamed;
            if rres != NOREG {
                self.clob |= bit(rres);
            }
        }
        // The scalar register arguments in registers stay there: one parallel move takes them to the
        // argument registers. A value the call also reads otherwise (an aggregate's address, the callee,
        // the result's address) is read from its home after the move, which may take its register.
        let mut other = Vector::<u32>::new();
        let nops = np + ((rt & AGG) != 0) as u32;
        for k in 0..nops {
            let v = b.pool[(t.c + k) as usize];
            if k == np || self.cr.lay.locs[k as usize].kind != ab::L_REG || (b.pool[(sig + 3 + k) as usize] & AGG) != 0 {
                other.push(self.cr.vx(v));
            }
        }
        if t.op == O_CALLIND {
            other.push(self.cr.vx(t.a));
        }
        // The values read after the move: an aggregate's address passed by reference, the callee, the
        // result's address.
        let mut late = Vector::<u32>::new();
        for k in 0..nops {
            if k == np || self.cr.lay.locs[k as usize].kind == ab::L_REF_REG {
                late.push(self.cr.vx(b.pool[(t.c + k) as usize]));
            }
        }
        if t.op == O_CALLIND {
            late.push(self.cr.vx(t.a));
        }
        let mut keep = Vector::<u32>::new();
        // An aggregate's address passed by reference, or the result's address, that a register holds and no
        // other operand is moves with the scalars.
        self.crefmv.truncate(0);
        for k in 0..nops {
            let v = b.pool[(t.c + k) as usize];
            let x = self.cr.vx(v);
            let mut n = (t.op == O_CALLIND && self.cr.vx(t.a) == x) as u32;
            for q in 0..nops {
                n += (self.cr.vx(b.pool[(t.c + q) as usize]) == x) as u32;
            }
            let by_ref = if k == np {
                self.cr.lay.ret.kind == ab::L_SRET
            } else {
                self.cr.lay.locs[k as usize].kind == ab::L_REF_REG && (b.pool[(sig + 3 + k) as usize] & AGG) != 0
            };
            self.crefmv.push(tpl.len() == 0 && by_ref && self.cr.va[x as usize].reg != NOREG && n == 1);
        }
        let resmv = nops > np && self.crefmv[np as usize];
        if resmv {
            keep.push(self.cr.vx(b.pool[(t.c + np) as usize]));
        }
        for k in 0..np {
            let v = b.pool[(t.c + k) as usize];
            let x = self.cr.vx(v);
            let mut shared = false;
            for q in 0..other.len() {
                shared = shared || other[q] == x;
            }
            let vty = self.cr.vt(v);
            let loc = self.cr.lay.locs[k as usize];
            // A stack argument reads its register before the move, which may write it (so not when the call
            // reads the value after the move too).
            let mut after = false;
            for q in 0..late.len() {
                after = after || late[q] == x;
            }
            if tpl.len() == 0 && (b.pool[(sig + 3 + k) as usize] & AGG) != 0 && self.parts_moved(v, loc, &late) || self.crefmv[k as usize] || loc.kind == ab::L_STACK && !after && self.cr.va[x as usize].reg != NOREG {
                keep.push(x);
                continue;
            }
            if !shared && loc.kind == ab::L_REG && (b.pool[(sig + 3 + k) as usize] & AGG) == 0 && (!in_mem(vty) || self.cr.lay.whole_vreg(
                loc,
                vty,
            )) && self.cr.va[x as usize].reg != NOREG {
                keep.push(x);
            }
        }
        // The values of the stores this call takes in place of its aggregates' memory (`arg_relays`).
        let (lo, hi) = self.cr.lv.relayed_of(i);
        for q in lo..hi {
            let x = self.cr.vx(b.insts[(self.cr.lv.relayed[q as usize] & 0xFFFFFFFF) as usize].b);
            if self.cr.va[x as usize].reg != NOREG {
                keep.push(x);
            }
        }
        // The registers the argument setup writes: the call's argument registers, x8 and the scratch x16
        // and x17.
        let mut args: u64 = bit(8) | bit(a::IP0 as u8) | bit(a::IP1 as u8);
        for k in 0..np {
            let loc = self.cr.lay.locs[k as usize];
            if loc.kind == ab::L_REG || loc.kind == ab::L_REF_REG {
                for q in 0..loc.n as u32 {
                    let pa = self.cr.lay.parts[(loc.p0 + q) as usize];
                    if !pa.v {
                        args |= bit(pa.reg);
                    }
                }
            }
        }
        // An indirect call's target that no argument is and that dies at the call, in a register the
        // argument setup leaves (none of `args`; else one of x9..x15), for `blr`; not through its slot.
        let mut target = NOREG;
        // The word of the move of the target out of an argument register (`tmov`), which a sibling call
        // turns into a move into x16.
        let mut tmov = NONE;
        if t.op == O_CALLIND {
            let x = self.cr.vx(t.a);
            let r = self.cr.va[x as usize].reg;
            let mut arg = false;
            for k in 0..nops {
                arg = arg || self.cr.vx(b.pool[(t.c + k) as usize]) == x;
            }
            let free = XSCR & ~(self.cr.held | self.cr.lock | self.cr.tmps | self.cr.fixed_busy);
            if r != NOREG && r < V0 && !arg && !self.cr.live_on(x) && self.cr.va[x as usize].home != H_FIXED && ((args & bit(
                r,
            )) == 0 || free != 0) {
                target = if (args & bit(r)) == 0 {
                    r
                } else {
                    free.trailing_zeros() as u8
                };
                if target != r {
                    tmov = self.code.len() as u32;
                    self.emit(a::mov_reg(true, target, r));
                    self.cr.set_owner(r, NONE);
                    self.cr.set_owner(target, x);
                    self.cr.va.index_mut(x as usize).reg = target;
                }
                keep.push(x);
            }
        }
        self.late_away(&late, args);
        // The callee `late_away` put in a scratch register is called there.
        let cr = if t.op == O_CALLIND {
            self.cr.va[self.cr.vx(t.a) as usize].reg
        } else {
            NOREG
        };
        if target == NOREG && cr != NOREG && cr < V0 && (self.llock & bit(cr)) != 0 {
            target = cr;
        }
        // A sibling call's return is not emitted: only its arguments read the values after it.
        let back = !self.sib_shape(i, t);
        self.spill_around_call(&keep, back);
        let mut rvals = Vector::<u64>::new();
        // The registers the template reads in place of its argument registers hold no temporary, nor do the
        // ones `late_away` took.
        self.cr.lock |= self.llock;
        for j in 0..to.len() {
            self.cr.lock |= bit(V0 + to[j] as u8);
        }
        // Stack arguments first: they read registers the register arguments then overwrite.
        let mut paired = false;
        for k in 0..np {
            if paired {
                paired = false;
                continue;
            }
            let loc = self.cr.lay.locs[k as usize];
            let v = b.pool[(t.c + k) as usize];
            let pt = b.pool[(sig + 3 + k) as usize];
            let agg = (pt & AGG) != 0;
            let vty = self.cr.vt(v);
            if loc.kind == ab::L_STACK {
                if agg {
                    let rp = self.tmp(false);
                    self.materialize(v, rp);
                    self.copy_mem(a::SP, loc.off, rp, 0, loc.size);
                } else if in_mem(vty) {
                    let (base, off) = self.mloc(v);
                    self.copy_mem(a::SP, loc.off, base, off, loc.size);
                } else {
                    let r = self.stack_arg_reg(v);
                    // An 8-byte integer stack argument and the next one right above it: one `stp`.
                    let nl = if k + 1 < np {
                        self.cr.lay.locs[k as usize + 1]
                    } else {
                        loc
                    };
                    let w = if k + 1 < np {
                        b.pool[(t.c + k + 1) as usize]
                    } else {
                        v
                    };
                    let both = r < V0 && type_bytes(vty, self.cr.ptr) == 8 && k + 1 < np && nl.kind == ab::L_STACK && (b.pool[(sig + 4 + k) as usize] & AGG) == 0 && !is_v(
                        self.cr.vt(w),
                    ) && !in_mem(self.cr.vt(w)) && type_bytes(self.cr.vt(w), self.cr.ptr) == 8;
                    if both && nl.off == loc.off + 8 && loc.off % 8 == 0 && loc.off < 504 {
                        let r2 = self.stack_arg_reg(w);
                        self.emit(a::ldstp(a::M_X, false, 2, r, r2, a::SP, loc.off as i32));
                        paired = true;
                    } else {
                        self.mem(mkind(vty, false), false, r, a::SP, loc.off);
                    }
                }
            } else if loc.kind == ab::L_REF_STACK {
                let r = self.tmp(false);
                self.ref_arg(v, agg, r);
                self.mem(a::M_X, false, r, a::SP, loc.off);
            }
        }
        // The scalars from registers and homes as one parallel move; a narrow one then extends in place.
        self.mv.truncate(0);
        self.cmoved.truncate(0);
        self.cclean.truncate(0);
        for k in 0..np {
            let loc = self.cr.lay.locs[k as usize];
            let v = b.pool[(t.c + k) as usize];
            let vty = self.cr.vt(v);
            let x = self.cr.vx(v);
            let va = self.cr.va[x as usize];
            let src = self.loc_of(x);
            let mv = loc.kind == ab::L_REG && (b.pool[(sig + 3 + k) as usize] & AGG) == 0 && (!in_mem(vty) || self.cr.lay.whole_vreg(
                loc,
                vty,
            )) && src.kind != LC_VAL;
            if tpl.len() != 0 && self.cr.lay.imm_arg(loc, self.clob) {
                // An immediate of the template's instructions is in no register.
                self.cmoved.push(true);
                self.cclean.push(true);
                continue;
            }
            if self.crefmv[k as usize] && self.arrived_in(x, self.cr.lay.parts[loc.p0 as usize].reg) {
                // The address is still in the register it arrived in.
                self.cmoved.push(true);
                self.cclean.push(true);
                continue;
            }
            if self.crefmv[k as usize] {
                self.mv.push(
                    Mv {
                        src: src,
                        dst: Lc { kind: LC_REG, reg: self.cr.lay.parts[loc.p0 as usize].reg, off: 0, val: NONE },
                        v: false,
                        bytes: 8,
                        done: false,
                    },
                );
                self.cmoved.push(true);
                self.cclean.push(true);
                continue;
            }
            if va.home == H_PASSED {
                // Each part from the register it arrived in (`pass_parts`), whole.
                let pl = self.cr.self_lay.locs[va.off as usize];
                for q in 0..loc.n as u32 {
                    let pa = self.cr.lay.parts[(loc.p0 + q) as usize];
                    let ps = self.cr.self_lay.parts[(pl.p0 + q) as usize];
                    let r0 = ast::pick(pa.v, V0, 0);
                    self.mv.push(
                        Mv {
                            src: Lc { kind: LC_REG, reg: ps.reg + r0, off: 0, val: NONE },
                            dst: Lc { kind: LC_REG, reg: pa.reg + r0, off: 0, val: NONE },
                            v: pa.v,
                            bytes: ast::pick(pa.v && pa.size > 8, 16, 8),
                            done: false,
                        },
                    );
                }
                self.cmoved.push(true);
                self.cclean.push(true);
                continue;
            }
            if loc.kind == ab::L_REG && (b.pool[(sig + 3 + k) as usize] & AGG) != 0 && relay_parts(
                self,
                i,
                v,
                loc,
                &mut rvals,
            ) {
                self.cmoved.push(true);
                self.cclean.push(true);
                continue;
            }
            if tpl.len() == 0 && loc.kind == ab::L_REG && (b.pool[(sig + 3 + k) as usize] & AGG) != 0 && self.parts_moved(
                v,
                loc,
                &late,
            ) {
                // Each part loads through the address's register in the parallel move.
                for q in 0..loc.n as u32 {
                    let pa = self.cr.lay.parts[(loc.p0 + q) as usize];
                    self.mv.push(
                        Mv {
                            src: Lc { kind: LC_MEM, reg: src.reg, off: pa.off as i32, val: NONE },
                            dst: Lc { kind: LC_REG, reg: preg(pa), off: 0, val: NONE },
                            v: pa.v,
                            bytes: pa.size,
                            done: false,
                        },
                    );
                }
                self.cmoved.push(true);
                self.cclean.push(true);
                continue;
            }
            self.cmoved.push(mv);
            if self.cren[k as usize] {
                // Read where it is.
                self.cclean.push(false);
                continue;
            }
            self.cclean.push(
                va.reg != NOREG && va.clean && !self.cr.narrow(v) || va.reg == NOREG && (va.home == H_SLOT || va.home == H_ARG),
            );
            if !mv {
                continue;
            }
            let pa = self.cr.lay.parts[loc.p0 as usize];
            if !pa.v && self.arrived_in(x, pa.reg) {
                continue;
            }
            self.mv.push(
                Mv {
                    src: src,
                    dst: Lc {
                        kind: LC_REG,
                        reg: if pa.v && pa.reg as u32 == rmov {
                            rres
                        } else {
                            preg(pa)
                        },
                        off: 0,
                        val: NONE,
                    },
                    v: pa.v,
                    bytes: type_bytes(vty, self.cr.ptr),
                    done: false,
                },
            );
        }
        if resmv {
            let src = self.loc_of(self.cr.vx(b.pool[(t.c + np) as usize]));
            self.mv.push(
                Mv { src: src, dst: Lc { kind: LC_REG, reg: 8, off: 0, val: NONE }, v: false, bytes: 8, done: false },
            );
        }
        resolve_moves(self);
        // The moved values' registers now hold arguments; the parts passed on are in theirs.
        self.forget_caller_saved();
        self.cr.fixed_busy &= ~self.pin;
        self.pin = 0;
        // The relayed aggregate parts' constants and addresses (`relay_parts`).
        for q in 0..rvals.len() {
            self.materialize(rvals[q] as u32, (rvals[q] >> 32) as u8);
        }
        for k in 0..np {
            let loc = self.cr.lay.locs[k as usize];
            let v = b.pool[(t.c + k) as usize];
            let pt = b.pool[(sig + 3 + k) as usize];
            let agg = (pt & AGG) != 0;
            let vty = self.cr.vt(v);
            if self.cmoved[k as usize] && agg {
                continue;
            }
            if self.cmoved[k as usize] {
                // Moved: only a narrow integer's extension is left.
                let r = self.cr.lay.parts[loc.p0 as usize].reg;
                if loc.ext == 2 {
                    self.emit(a::sxt(false, r, r, type_bits(vty, self.cr.ptr)));
                } else if loc.ext != 0 && !self.cclean[k as usize] {
                    self.emit(a::uxt(r, r, type_bits(vty, self.cr.ptr)));
                }
                continue;
            }
            if loc.kind == ab::L_REF_REG {
                self.ref_arg(v, agg, self.cr.lay.parts[loc.p0 as usize].reg);
            } else if loc.kind == ab::L_REG {
                if agg {
                    // A frame address loads its parts through the frame's register; two 8-byte integer
                    // parts as a pair.
                    let (fr, base, off) = self.frame_addr(v);
                    if !fr {
                        self.materialize(v, a::IP1 as u8);
                    }
                    let p0 = self.cr.lay.parts[loc.p0 as usize];
                    let p1 = self.cr.lay.parts[(loc.p0 + loc.n as u32 - 1) as usize];
                    let at = off + p0.off as i64;
                    if loc.n == 2 && !p0.v && !p1.v && p0.size == 8 && p1.size == 8 && p1.off == p0.off + 8 && at % 8 == 0 && at >= -512 && at < 512 {
                        self.emit(a::ldstp(a::M_X, true, 2, p0.reg, p1.reg, base, at as i32));
                    } else {
                        for q in 0..loc.n as u32 {
                            let pa = self.cr.lay.parts[(loc.p0 + q) as usize];
                            self.load_part(pa, base, off + pa.off as i64);
                        }
                    }
                } else if in_mem(vty) {
                    let (base, off) = self.mloc(v);
                    for q in 0..loc.n as u32 {
                        let mut pa = self.cr.lay.parts[(loc.p0 + q) as usize];
                        // The template's result register renamed (`rmov`): its argument goes to the new name.
                        if pa.v && pa.reg as u32 == rmov {
                            pa.reg = rres - V0;
                        }
                        self.load_part(pa, base, off + pa.off as i64);
                    }
                } else {
                    let pa = self.cr.lay.parts[loc.p0 as usize];
                    let r = if pa.v && pa.reg as u32 == rmov {
                        rres
                    } else {
                        preg(pa)
                    };
                    if loc.ext != 0 {
                        self.materialize_ext(v, r, loc.ext == 2, type_bits(vty, self.cr.ptr));
                    } else {
                        self.materialize(v, r);
                    }
                }
            }
        }
        if self.cr.lay.ret.kind == ab::L_SRET && !resmv {
            if (rt & AGG) != 0 {
                self.materialize(b.pool[(t.c + np) as usize], 8);
            } else {
                // Into the slot the store after the call puts it in (`place::Core::result_into`).
                let (j, s) = self.cr.result_into(i);
                let d = if s != NONE {
                    self.into_store = j;
                    let x = self.cr.vx(i);
                    self.cr.va.index_mut(x as usize).home = H_SLOT;
                    self.cr.va.index_mut(x as usize).off = self.slot_off[s as usize] as i32;
                    self.cr.shared.push(x);
                    self.slot_off[s as usize] as i64
                } else {
                    self.cr.mdef(i)
                };
                self.add_off(8, a::SP, d);
            }
        }
        if t.op == O_CALLIND && target == NOREG {
            self.materialize(t.a, a::IP0 as u8);
            target = a::IP0 as u8;
        }
        self.late_back();
        if t.op == O_CALL {
            if tpl.len() != 0 {
                // An intrinsic: its instructions in place of the call, over the same registers.
                let mut rels = Vector::<asmr::InlRel>::new();
                let mut e = String::new();
                if !asmr::Asm::inline_a64(&text, self.apple, &mut self.code, &mut rels, &mut e) {
                    self.cr.err.format_into("intrinsic: {}", e.as_str());
                    return false;
                }
                assert(rels.len() == 0, "a64: an intrinsic's instructions name no symbol");
            } else if self.elf && unsafe (*self.pkg).no_plt && unsafe (*self.pkg).syms[b.syms[t.a as usize] as usize].ext {
                // Through the address slot (`-fno-plt`): adrp x16, :got:x; ldr x16, [x16, :got_lo12:x];
                // blr x16.
                let os = self.osym_of(t.a);
                self.reloc(a::R_GOT_PAGE21, os, 0);
                self.emit(a::adr(true, a::IP0 as u8, 0));
                self.reloc(a::R_GOT_PAGEOFF12, os, 0);
                self.emit(a::ldst_uimm(a::M_X, true, a::IP0 as u8, a::IP0 as u8, 0));
                self.emit(a::blr(a::IP0));
            } else if self.sibling(i, t) {
                let os = self.osym_of(t.a);
                self.tails.push(self.code.len() as u64 << 32 | os as u64);
                self.emit(a::b(0));
                return true;
            } else {
                let os = self.osym_of(t.a);
                self.reloc(a::R_BRANCH26, os, 0);
                self.emit(a::bl(0));
            }
        } else {
            if self.sibling(i, t) {
                // A sibling call's `br` restores the frame first: through x16, which the epilogue keeps. The
                // callee's load in this block loads into x16 itself when no word after writes x16
                // (`target_load`), else its move out of an argument register does: nothing after the call
                // reads its register.
                let n = self.code.len();
                let blk = self.cr.lv.def_blk[i as usize] as usize;
                let ld = if target != a::IP0 as u8 && self.blk_at[blk] != NONE {
                    self.target_load(target, self.blk_at[blk] as usize, n)
                } else {
                    NONE
                };
                if ld != NONE {
                    self.code[ld as usize] = self.code[ld as usize] & ~0x1Fu32 | a::IP0;
                } else if tmov != NONE && !writes_x16(&self.code, tmov as usize + 1, n) {
                    // The target's move out of an argument register moves it into x16 instead: no word of
                    // the argument setup since writes x16.
                    self.code[tmov as usize] = self.code[tmov as usize] & ~0x1Fu32 | a::IP0;
                } else if target != a::IP0 as u8 {
                    self.emit(a::mov_reg(true, a::IP0 as u8, target));
                }
                self.tails.push(self.code.len() as u64 << 32 | NONE as u64);
                self.emit(a::b(0));
                return true;
            }
            self.emit(a::blr(target));
        }
        if rl.kind != ab::L_REG {
            return true;
        }
        if (rt & AGG) != 0 && self.rload[i as usize] != 0 {
            self.relay_result(i);
            return true;
        }
        if (rt & AGG) != 0 {
            self.materialize(b.pool[(t.c + np) as usize], a::IP1 as u8);
            for q in 0..rl.n as u32 {
                let pa = self.cr.lay.parts[(rl.p0 + q) as usize];
                self.store_part(pa, a::IP1, pa.off);
            }
            return true;
        }
        if self.cr.lay.whole_vreg(rl, t.ty) {
            let x = self.cr.vx(i);
            if stepped != NONE {
                let _ = self.step_into(x, stepped);
            } else if self.cr.live_on(x) {
                self.cr.bind(
                    x,
                    if rres != NOREG {
                        rres
                    } else {
                        V0 + rreg as u8
                    },
                );
            }
            return true;
        }
        if in_mem(t.ty) {
            let d = self.cr.mdef(i);
            for q in 0..rl.n as u32 {
                let pa = self.cr.lay.parts[(rl.p0 + q) as usize];
                self.store_part(pa, a::SP, d + pa.off as i64);
            }
            return true;
        }
        let x = self.cr.vx(i);
        if !self.cr.live_on(x) {
            return true;
        }
        let pa = self.cr.lay.parts[rl.p0 as usize];
        let r = preg(pa);
        if self.homed(x) {
            let rd = self.def(i);
            self.move_reg(t.ty, rd, r);
        } else {
            self.cr.bind(x, r);
        }
        return true;
    }

    // Whether call `t`, instruction `i`, is a sibling call (`Package.tail`, `tail_ok`): its block returns
    // its result (or nothing) right after it, its result's code is the body's (or the body returns nothing
    // and the call's aggregate result goes to memory outside this frame), and it passes every argument in
    // registers: no aggregate but one in the registers it arrived in (`pass_parts`) or one by its address
    // outside this frame (`tail_ok`: no slot's address goes to a call), not a copy in this frame; then its
    // return is not emitted (`tail_ret`). The callee's argument registers are set; its branch follows the
    // epilogue (`finish`).
    fn sibling(self: &mut Self, i: u32, t: Inst) bool {
        if !self.sib_shape(i, t) {
            return false;
        }
        self.tail_ret = i + 1;
        return true;
    }

    // `sibling`'s test, without marking the return: the call's shape, then its layout (`call_layout`).
    fn sib_shape(self: &mut Self, i: u32, t: Inst) bool {
        let b = self.cr.b();
        let bk = b.blocks[self.cr.lv.def_blk[i as usize] as usize];
        if !self.cr.tail_ok || i + 2 != bk.start + bk.len {
            return false;
        }
        let r = b.insts[i as usize + 1];
        let rt = b.pool[t.b as usize + 2];
        // An aggregate result into memory its address operand names, from a body that returns nothing; or
        // into this body's own result memory, of the body's result code (`fwd`), both in memory: the callee
        // writes it and returns as this body would.
        let into0 = (rt & AGG) != 0 && b.pool[b.sig as usize + 2] == T_NONE as u32 && t.ty == T_NONE;
        let own = VPARAM | b.blocks[0].param_start + b.pool[b.sig as usize];
        let fwd = (rt & AGG) != 0 && rt == b.pool[b.sig as usize + 2] && t.ty == T_NONE && b.pool[(t.c + b.pool[t.b as usize]) as usize] == own && self.cr.self_lay.ret.kind == ab::L_SRET;
        let into = into0 || fwd;
        if r.op != O_RET || !(r.a == i && t.ty != T_NONE || r.a == VNONE && t.ty == T_NONE) || (((rt ^ b.pool[b.sig as usize + 2]) & ~SIG_BOOL) != 0 || (rt & AGG) != 0) && !into {
            return false;
        }
        self.call_layout(t);
        if self.cr.lay.ret.kind == ab::L_SRET != into {
            return false;
        }
        let np = b.pool[b.sig as usize];
        let e0 = b.blocks[0].param_start;
        let na = b.pool[t.b as usize];
        for k in 0..na + into as u32 {
            let v = b.pool[(t.c + k) as usize];
            // An aggregate parameter that arrives in registers has its memory in this frame (`entry`).
            let mut mine = false;
            if (v & VPARAM) != 0 && (v & ~VPARAM) >= e0 && (v & ~VPARAM) - e0 < np {
                let p = (v & ~VPARAM) - e0;
                mine = (b.pool[(b.sig + 3 + p) as usize] & AGG) != 0 && self.cr.self_lay.locs[p as usize].kind == ab::L_REG;
            }
            if k == na {
                if mine {
                    return false;
                }
                continue;
            }
            let kd = self.cr.lay.locs[k as usize].kind;
            let ok = if (b.pool[(t.b + 3 + k) as usize] & AGG) != 0 {
                self.cr.va[self.cr.vx(v) as usize].home == H_PASSED || kd == ab::L_REF_REG && !mine
            } else {
                kd == ab::L_REG
            };
            if !ok {
                return false;
            }
        }
        return true;
    }

    fn call_layout(self: &mut Self, t: Inst) {
        let b = self.cr.b();
        if t.op == O_CALL && self.intrinsic(t.a).len() != 0 {
            let gp: [u8; 8] = [0, 1, 2, 3, 4, 5, 6, 7];
            ab::intrinsic_layout(b, t.b, self.cr.ptr, gp[0..8], gp[0..2], &mut self.cr.lay);
            return;
        }
        let q = self.lay_index(t);
        self.cr.lay.copy_from(&self.lays[q]);
    }

    // The index in `lays` of the layout of call `t` (no intrinsic), `self.cr.lay` unchanged: once per
    // signature in the body, which gives the layout.
    fn lay_index(self: &mut Self, t: Inst) usize {
        if self.lay_at[t.b as usize] != NONE {
            return self.lay_at[t.b as usize] as usize;
        }
        let q = self.nlay;
        self.nlay += 1;
        self.lay_at[t.b as usize] = q as u32;
        if q == self.lays.len() {
            self.lays.push(ab::CallLayout::new());
        }
        cc::classify(self.cr.b(), t.b, self.cr.ptr, self.apple, self.vregs, self.lays.index_mut(q));
        return q;
    }

    // The operand (0 the mask, 1 the true one, 2 the false one) that the one `bsl` of template text `tx`
    // of call `i` (`t`, three vectors in v registers, no two the same) writes its result over: `bif` writes
    // the same result over the true operand and `bit` over the false one (`select_form`). The operand that
    // is the parameter the result steps (`step_param`), else one that ends here: first one in that
    // parameter's register (`chain_home` put it there), then the mask, the true one, the false one. 0 for
    // none and for another template.
    fn select_over(self: &mut Self, i: u32, t: Inst, tx: str) u32 {
        if !tx.starts_with("bsl ") || tx.find("\n") >= 0 {
            return 0;
        }
        let b = self.cr.b();
        let mut xs = Vector::<u32>::with_capacity(3);
        for k in 0usize..3 {
            let v = b.pool[t.c as usize + k];
            if (v & VFLAG) != 0 || !self.cr.lay.whole_vreg(self.cr.lay.locs[k], self.cr.vt(v)) {
                return 0;
            }
            xs.push(self.cr.vx(v));
        }
        if xs[0] == xs[1] || xs[0] == xs[2] || xs[1] == xs[2] {
            return 0;
        }
        let px = self.step_param(i);
        let pr = if px != NONE {
            self.cr.va[px as usize].reg
        } else {
            NOREG
        };
        let mut best: u32 = 0;
        let mut top: u32 = 0;
        for k in 0u32..3 {
            let x = xs[k as usize];
            let vr = self.cr.va[x as usize].reg;
            let sc = if vr == NOREG || vr < V0 {
                0u32
            } else if x == px {
                5
            } else if !self.cr.dies(x) {
                0
            } else if vr == pr {
                4
            } else {
                3 - k
            };
            if sc > top {
                top = sc;
                best = k;
            }
        }
        return best;
    }

    // The header parameter whose register intrinsic result `i`, made in a register of its own, takes: `i`
    // starts a chain that ends in the value its block's back edge passes to the parameter. Each value of
    // the chain but the last has one use, an argument the next intrinsic of the chain writes its result
    // over (`Live::cover`; any operand of a `bsl`, `select_over`), no folded one, with no call that returns
    // between; the block's edges alone read the last one. The parameter's register is one no template
    // names (`vscr`), and neither `i` nor an instruction after it reads the parameter (`step_param`: the
    // same for a result written over the parameter itself). NONE for none.
    fn chain_home(self: &mut Self, i: u32) u32 {
        let b = self.cr.b();
        let ni = b.insts.len() as u32;
        let k = self.cr.lv.def_blk[i as usize];
        // Only a value that ends in its block, with no register of the plan.
        if self.cr.lv.end[i as usize] != self.cr.pos || self.cr.lv.pos[k as usize] != self.cr.pos || self.cr.va[i as usize].home != H_NONE || self.cr.lv.seg_val(
            i,
        ) {
            return NONE;
        }
        let bk = b.blocks[k as usize];
        let last = bk.start + bk.len - 1;
        let mut us = Vector::<Value>::with_capacity(4);
        let mut cur = i;
        for u in i + 1..last {
            let t = b.insts[u as usize];
            let tpl = if t.op == O_CALL {
                self.intrinsic(t.a)
            } else {
                ""
            };
            if tpl.len() == 0 && Gen::clobbers(b, t) {
                return NONE;
            }
            lv::each_use(b, t, &mut us);
            let mut n: u32 = 0;
            for q in 0..us.len() {
                n += (self.cr.lv.seen(us[q]) == cur) as u32;
            }
            if n == 0 {
                continue;
            }
            let c = if tpl.len() != 0 {
                self.cr.lv.cover[u as usize]
            } else {
                NONE
            };
            let over = c != NONE && self.cr.lv.seen(b.pool[(t.c + c) as usize]) == cur || tpl.starts_with("bsl ") && b.pool[t.b as usize] == 3;
            if n != 1 || !over || self.cr.lv.uses[cur as usize] != 1 || self.cr.lv.pfold[u as usize] || self.cr.lv.end[u as usize] != self.cr.pos {
                return NONE;
            }
            cur = u;
        }
        let px = self.cr.lv.back_param(b, b.insts[last as usize], cur, self.cr.pos);
        if px == NONE {
            return NONE;
        }
        let va = self.cr.va[px as usize];
        let pv = VPARAM | px - ni;
        if va.home != H_FIXED || va.reg == NOREG || (vscr() & bit(va.reg)) == 0 || self.cr.owner[va.reg as usize] != px || self.cr.lv.end[px as usize] < self.cr.pos || self.cr.lv.reads_after(
            b,
            k,
            i,
            pv,
        ) {
            return NONE;
        }
        let rs = self.cr.lv.uses_of(i);
        for q in 0..rs.len() {
            if rs[q] == self.cr.lv.seen(pv) {
                return NONE;
            }
        }
        return px;
    }

    // The argument of intrinsic call `t` whose register its template writes the result into, both whole
    // vectors in that register, NONE for none (`Live::cover`).
    fn call_over(self: &mut Self, t: Inst) u32 {
        let b = self.cr.b();
        let tpl = self.intrinsic(t.a);
        let np = b.pool[t.b as usize];
        self.call_layout(t);
        let rl = self.cr.lay.ret;
        if !self.cr.lay.whole_vreg(rl, t.ty) {
            return NONE;
        }
        let pr = self.cr.lay.parts[rl.p0 as usize].reg as u32;
        if !intrin::vwrites(true, tpl, pr) {
            return NONE;
        }
        for k in 0..np {
            let loc = self.cr.lay.locs[k as usize];
            let v = b.pool[(t.c + k) as usize];
            if self.cr.lay.whole_vreg(loc, self.cr.vt(v)) && self.cr.lay.parts[loc.p0 as usize].reg as u32 == pr {
                return k;
            }
        }
        return NONE;
    }

    // The instructions of the intrinsic body symbol `s` names (`target::intrin`, `itpl`); empty for another
    // function.
    const fn intrinsic(self: &Self, s: u32) str<'static> {
        return self.itpl[s as usize];
    }

    // A register that holds scalar stack argument `v` for its store: its own (locked), xzr for an integer
    // 0, else a temporary it is put in.
    fn stack_arg_reg(self: &mut Self, v: Value) u8 {
        let r = self.cr.va[self.cr.vx(v) as usize].reg;
        if r != NOREG {
            self.cr.lock |= bit(r);
            return r;
        }
        let mut k: u64 = 0;
        if !is_v(self.cr.vt(v)) && self.cr.const_of(v, &mut k) && k == 0 {
            return a::ZR as u8;
        }
        let rt = self.tmp(is_v(self.cr.vt(v)));
        self.materialize(v, rt);
        return rt;
    }

    // Register `r` = the pointer argument passing value `v` by reference: an aggregate's pointer, or the
    // address of a fresh copy of a memory value.
    fn ref_arg(self: &mut Self, v: Value, agg: bool, r: u8) {
        if agg {
            self.materialize(v, r);
            return;
        }
        // Its own slot when the call is its last use (`place::Core::lends_home`), else a copy.
        let x = self.cr.vx(v);
        if self.cr.lends_home(x, v, self.cur, &self.slot_off) {
            self.add_off(r, a::SP, self.cr.va[x as usize].off);
            return;
        }
        let sz = type_bytes(self.cr.vt(v), self.cr.ptr);
        let (base, off) = self.mloc(v);
        let c = self.cr.slot_alloc(sz, 16);
        self.copy_mem(a::SP, c, base, off, sz);
        self.add_off(r, a::SP, c);
    }

    // A call of C function `name` with the integer or pointer values `vs` in x0.. and no result.
    fn rt_call(self: &mut Self, i: u32, name: str, vs: []Value, rty: u8) bool {
        let _ = i;
        let _ = rty;
        self.rt_args(vs);
        let os = self.cr.obj().sym(name);
        self.reloc(a::R_BRANCH26, os, 0);
        self.emit(a::bl(0));
        return true;
    }

    // The arguments `vs` of a call of a C routine in x0.. (`rt_call`).
    fn rt_args(self: &mut Self, vs: []Value) {
        // The operands in registers stay there for one parallel move into x0.., as a call's arguments do;
        // one that lives on is in its home too. The constants and addresses follow.
        let mut keep = Vector::<u32>::with_capacity(vs.len());
        for k in 0..vs.len() {
            let x = self.cr.vx(vs[k]);
            if self.cr.va[x as usize].reg != NOREG {
                keep.push(x);
            }
        }
        self.clob = ~0u64;
        self.spill_around_call(&keep, true);
        self.mv.truncate(0);
        let mut vals = Vector::<bool>::with_capacity(vs.len());
        for k in 0..vs.len() {
            let src = self.loc_of(self.cr.vx(vs[k]));
            vals.push(src.kind == LC_VAL);
            if src.kind != LC_VAL {
                self.mv.push(
                    Mv {
                        src: src,
                        dst: Lc { kind: LC_REG, reg: k as u8, off: 0, val: NONE },
                        v: false,
                        bytes: type_bytes(self.cr.vt(vs[k]), self.cr.ptr),
                        done: false,
                    },
                );
            }
        }
        resolve_moves(self);
        self.forget_caller_saved();
        for k in 0..vs.len() {
            if vals[k] {
                self.materialize(vs[k], k as u8);
            }
        }
        // A narrow integer (a 32-bit size, a fill byte) extends to the register's width, as C reads it: not a
        // constant whose bits above its width are zero.
        for k in 0..vs.len() {
            let ty = self.cr.vt(vs[k]);
            let mut c: u64 = 0;
            if type_bytes(ty, self.cr.ptr) < 8 && !(self.cr.const_of(vs[k], &mut c) && c >> type_bits(ty, self.cr.ptr) as u64 == 0) {
                self.emit(a::uxt(k as u32, k as u32, type_bits(ty, self.cr.ptr)));
            }
        }
    }

    // A call of compiler-rt routine `name` for instruction `i`: the i128 or float values `x` and `y`
    // (VNONE: none) in x0..x3 or v0; an i128 result from x0 and x1 into its slot, a float one from v0.
    fn rt_call128(self: &mut Self, i: u32, name: str, x: Value, y: Value) bool {
        self.spill_for_call();
        let mut gr: u8 = 0;
        for k in 0..2 {
            let v = ast::pick(k == 0, x, y);
            if v == VNONE {
                continue;
            }
            let ty = self.cr.vt(v);
            if ty == T_I128 {
                let (base, off) = self.mloc(v);
                self.mem(a::M_X, true, gr, base, off);
                self.mem(a::M_X, true, gr + 1, base, off + 8);
                gr += 2;
            } else {
                self.materialize(v, ast::pick(is_v(ty), V0, gr));
                if !is_v(ty) {
                    gr += 1;
                }
            }
        }
        let os = self.cr.obj().sym(name);
        self.reloc(a::R_BRANCH26, os, 0);
        self.emit(a::bl(0));
        let ty = self.cr.b().insts[i as usize].ty;
        if ty == T_I128 {
            let d = self.cr.mdef(i);
            self.mem(a::M_X, false, 0, a::SP, d);
            self.mem(a::M_X, false, 1, a::SP, d + 8);
        } else {
            let x2 = self.cr.vx(i);
            if self.cr.live_on(x2) {
                if self.homed(x2) {
                    let rd = self.def(i);
                    self.move_reg(ty, rd, ast::pick(is_v(ty), V0, 0));
                } else {
                    self.cr.bind(x2, ast::pick(is_v(ty), V0, 0));
                }
            }
        }
        return true;
    }

    // The test of condition value `v` (index `cx`): the flags an instruction left for it, a register
    // with clean upper bits against zero, or its low byte.
    fn cond_test(self: &mut Self, cx: u32, v: Value) Test {
        let zt = self.zero_test(v);
        if zt.kind != T_CC {
            return zt;
        }
        let fc = self.folded_cmp(v);
        if fc != NONE {
            return Test { kind: T_CC, cc: fc, reg: 0 };
        }
        if self.pend.inst == cx && self.pend.inst != NONE {
            return Test { kind: T_CC, cc: self.pend.cc, reg: 0 };
        }
        let r = self.reg(v) as u32;
        if self.cr.va[cx as usize].clean && !self.cr.narrow(v) {
            return Test { kind: T_CBNZ, cc: 0, reg: r };
        }
        // A value that is 0 or 1 (a call's `bool` result): its low bit, whatever the register holds above.
        if zero_one(self.cr.b(), v, ZO_DEPTH) {
            return Test { kind: T_TBNZ, cc: 0, reg: r };
        }
        if self.btest_x == cx && self.flags_kept(self.btest_at, self.btest_w) {
            return Test { kind: T_CC, cc: self.btest_cc, reg: 0 };
        }
        self.emit(a::logic_imm(false, 3, a::ZR, r, a::logical_imm(0xFF, false)));
        return Test { kind: T_CC, cc: a::NE, reg: 0 };
    }

    // The test of folded comparison `v` with zero as one branch: `x == 0` and `x != 0` as `cbz` and
    // `cbnz`, `(x & 2^n) == 0` and `!= 0` as `tbz` and `tbnz`. T_CC when `v` is not one.
    fn zero_test(self: &mut Self, v: Value) Test {
        let none = Test { kind: T_CC, cc: 0, reg: 0 };
        if (v & (VPARAM | VFLAG)) != 0 || !self.cr.lv.pfold[v as usize] {
            return none;
        }
        let t = self.cr.b().insts[v as usize];
        let mut k: u64 = 1;
        if t.op != O_ICMP || t.aux != C_EQ && t.aux != C_NE || !self.cr.const_of(t.b, &mut k) || k != 0 {
            return none;
        }
        let bits = type_bits(self.cr.vt(t.a), self.cr.ptr);
        let eq = t.aux == C_EQ;
        if (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] && self.cr.b().insts[t.a as usize].op != O_TRUNC {
            let n = self.cr.b().insts[t.a as usize];
            if n.op != O_AND {
                return none;
            }
            let mut m: u64 = 0;
            if !self.cr.const_of(n.b, &mut m) || m == 0 || (m & m - 1) != 0 || m.trailing_zeros() as u32 >= bits {
                return none;
            }
            let ra = self.reg(n.a) as u32;
            let kt = ast::pick(eq, T_TBZ, T_TBNZ);
            return Test { kind: kt, cc: m.trailing_zeros() as u32, reg: ra };
        }
        let r = if bits < 32 {
            self.ext(t.a, false, bits)
        } else {
            self.reg(t.a)
        };
        let kz = ast::pick(eq, T_CBZ, T_CBNZ);
        let w: u32 = ast::pick(bits == 64, 64, 32);
        return Test { kind: kz, cc: w, reg: r };
    }

    // A conditional branch on `test` to block `k`.
    fn cbranch(self: &mut Self, test: Test, k: u32) {
        self.cr.join_note(k);
        if test.kind == T_CC {
            self.adjoin();
        }
        // A `cbz` that alone enters a block without parameters leaves its register 0 there (a late edge's
        // stub, past the blocks, is none).
        if test.kind == T_CBZ && k as usize < self.zin.len() && self.cr.lv.npred[k as usize] == 1 && self.cr.b().blocks[k as usize].param_len == 0 {
            self.zin[k as usize] = test.reg + 1 + ast::pick(test.cc == 64, 256u32, 0);
        }
        if self.far {
            let w = self.code.len() as u32;
            self.emit_test(invert_test(test));
            self.fix.push(self.code.len() as u64 << 32 | k as u64);
            self.emit(a::b(0));
            self.here(w);
            return;
        }
        self.fix.push(self.code.len() as u64 << 32 | k as u64);
        self.emit_test(test);
    }

    // The branch word of `test` with no displacement yet.
    fn emit_test(self: &mut Self, test: Test) {
        if test.kind == T_CC {
            self.emit(a::bcond(test.cc, 0));
        } else if test.kind == T_TBZ || test.kind == T_TBNZ {
            self.emit(a::tbz(test.kind == T_TBNZ, test.reg, test.cc, 0));
        } else {
            self.emit(a::cbz(test.cc == 64, test.kind == T_CBNZ, test.reg, 0));
        }
    }

    // Before a branch on the flags: the comparison that set them moves past the words the instruction emitted
    // after it (a block's edge moves, the stores of values that live on) when those are moves, loads and
    // stores (`move_writes`) that write none of its registers and carry no relocation or branch, so that the
    // comparison and the branch are adjacent (cores fuse the two). A branch target between them stops it.
    const fn adjoin(self: &mut Self) {
        let n = self.code.len() as u32;
        let mut s = n;
        let mut wr: u64 = 0;
        let mut found = false;
        // Each step passes one word back: at most ADJOIN_SPAN steps.
        while s > self.ist && n - s <= ADJOIN_SPAN {
            s -= 1;
            let m = move_writes(self.code[s as usize]);
            if m == NOT_MOVE {
                found = true;
                break;
            }
            wr |= m;
        }
        if !found || s + 1 == n || self.landed != NONE && self.landed > s && self.landed <= n {
            return;
        }
        let rd = cmp_reads(self.code[s as usize]);
        let nr = self.rels.len();
        let nf = self.fix.len();
        if rd == NOT_MOVE || (rd & wr) != 0 || nr != 0 && self.rels[nr - 1].at > s || nf != 0 && (self.fix[nf - 1] >> 32) as u32 > s {
            return;
        }
        let w = self.code[s as usize];
        for q in s..n - 1 {
            self.code[q as usize] = self.code[q as usize + 1];
        }
        self.code[n as usize - 1] = w;
        if self.btest_at == s {
            self.btest_at = n - 1;
        }
    }

    // Whether block `k` follows the current one.
    const fn next_is(self: &Self, k: u32) bool {
        let q = self.cr.pos as usize + 1;
        return q < self.cr.lv.order.len() && self.cr.lv.order[q] == k && !self.crosses(k);
    }

    // Whether block `k` is on the other side of the frame's edge from the current one (`shrink`).
    const fn crosses(self: &Self, k: u32) bool {
        return self.shrink && self.cr.lv.after[k as usize] != self.cr.lv.after[self.cr.lv.order[self.cr.pos as usize] as usize];
    }

    // Jump to block `k` (nothing when it follows, unless `force`).
    fn goto(self: &mut Self, k: u32, force: bool) {
        self.cr.join_note(k);
        let q = self.cr.pos as usize + 1;
        if !force && q < self.cr.lv.order.len() && self.cr.lv.order[q] == k && !self.crosses(k) {
            return;
        }
        self.fix.push(self.code.len() as u64 << 32 | k as u64);
        self.emit(a::b(0));
    }

    // Patch the local branch at word `w` to the next word.
    const fn here(self: &mut Self, w: u32) {
        let off = ((self.code.len() as u32 - w) * 4) as i32;
        self.code[w as usize] = a::repatch(self.code[w as usize], off);
        self.landed = self.code.len() as u32;
    }

    // x17 = switch value `r` (`bits` wide, zero-extended below 32 bits) minus `min`, wrapped at its width
    // (when the `span` entries from `min` pass it) and zero-extended.
    fn switch_index(self: &mut Self, r: u32, bits: u32, min: u64, span: u32) {
        let sf = bits == 64;
        if min == 0 {
            self.emit(a::mov_reg(sf, a::IP1, r));
        } else if min < 4096 {
            self.emit(a::sub_imm(sf, a::IP1, r, min as u32));
        } else {
            self.mov_imm(a::IP1 as u8, min, sf);
            self.emit(a::addsub_reg(sf, 1, false, a::IP1, r, a::IP1, 0, 0));
        }
        if bits < 32 && min != 0 && min + span as u64 > 1u64 << bits as u64 {
            // AND w17, w17, #0xFF or #0xFFFF (imms 7 or 15).
            self.emit(a::logic_imm(false, 0, a::IP1, a::IP1, bits - 1));
        }
    }

    // A branch to the default edge `d` of a switch, `word` with a 0 offset: to its block (`T_CC` `cc`), or to
    // its moves past the switch (`stubs`, the words to patch) when it has some.
    fn to_default(self: &mut Self, word: u32, test: Test, d: u32, stubs: &mut Vector<u32>) {
        if self.cr.moves_needed(d) {
            stubs.push(self.code.len() as u32);
            self.emit(word);
        } else {
            self.cbranch(test, self.cr.b().edge_target(d));
        }
    }

    // A switch whose cases all pass constants to one block (`sws::switch_lookup`): the bound and hole tests
    // to the default, then each parameter from its column of a read-only table (x16), indexed by x17;
    // memory homes through v30. Whether it did.
    fn lookup(self: &mut Self, t: Inst, r: u32, bits: u32) bool {
        let b = self.cr.b();
        let mut lk = sws::Lookup::new();
        // Its cases' edges move through the table alone: none may enter a segment.
        if !sws::switch_lookup(b, t, bits, self.cr.ptr, false, &mut lk) || self.cr.seg_enters(b.switch_edge(t, 0)) {
            return false;
        }
        let d = b.switch_edge(t, t.aux);
        let to = b.edge_target(b.switch_edge(t, 0));
        // With no bias and one column, the scrutinee is the index (32 bits of it zero-extended): the
        // column's one load is the last read of it.
        let direct = lk.min == 0 && b.blocks[to as usize].param_len == 1;
        let ix = if direct {
            r
        } else {
            self.switch_index(r, bits, lk.min, lk.span);
            a::IP1
        };
        // The load's index extension: UXTX (LSL) of 64 bits, UXTW of 32.
        let ext: u32 = ast::pick(bits == 64 || !direct, 3, 2);
        let mut stubs = Vector::<u32>::new();
        self.emit(a::cmp_imm(bits == 64, ix, lk.span - 1));
        self.to_default(a::bcond(a::HI, 0), Test { kind: T_CC, cc: a::HI, reg: 0 }, d, &mut stubs);
        if lk.holes != 0 {
            // A hole's bit of the mask, shifted to bit 0.
            self.mov_imm(a::IP0 as u8, lk.holes, true);
            self.emit(a::dp2(true, a::DP2_LSRV, a::IP0, a::IP0, ix));
            self.to_default(a::tbz(true, a::IP0, 0, 0), Test { kind: T_TBNZ, cc: 0, reg: a::IP0 }, d, &mut stubs);
        }
        let k = self.table_sym(&lk);
        self.reloc(a::R_PAGE21, k, 0);
        self.emit(a::adr(true, a::IP0, 0));
        self.reloc(a::R_PAGEOFF12, k, 0);
        self.emit(a::add_imm(true, a::IP0, a::IP0, 0));
        let tb = b.blocks[to as usize];
        let ni = b.insts.len() as u32;
        let mut cur: u32 = 0;
        for q in 0..tb.param_len as u32 {
            let px = ni + tb.param_start + q;
            self.param_home(px);
            let ty = self.cr.xty(px);
            let e = type_bytes(ty, self.cr.ptr);
            let pva = self.cr.pva(px);
            // x16 to the column's start.
            let off = lk.off[q as usize];
            if off != cur {
                self.add_off(a::IP0 as u8, a::IP0, off - cur);
                cur = off;
            }
            if pva.home == H_FIXED {
                let rt = if pva.reg >= V0 {
                    (pva.reg - V0) as u32
                } else {
                    pva.reg as u32
                };
                self.emit(a::ldst_ext(mkind(ty, true), true, rt, a::IP0, ix, true, ext));
            } else {
                let m = a::M_VB + e.trailing_zeros() as u32;
                self.emit(a::ldst_ext(m, true, 30, a::IP0, ix, true, ext));
                self.mem(m, false, V0 + 30, a::SP as u8, pva.off);
            }
        }
        self.goto(to, stubs.len() != 0);
        if stubs.len() != 0 {
            for q in 0..stubs.len() {
                self.here(stubs[q]);
            }
            self.edge_jump(d, false);
        }
        return true;
    }

    // A dense switch (`sws::switch_span`) of at least TABLE_MIN cases that go elsewhere than the default: the
    // bound test to the default, then a branch through a table of branches (`b`), one per entry: to its
    // case's block, or its moves past the table; an entry no case takes to the default's. Whether it did.
    fn jump_table(self: &mut Self, t: Inst, r: u32, bits: u32) bool {
        let b = self.cr.b();
        let n = t.aux as u32;
        let d = b.switch_edge(t, n);
        let mut own: u32 = 0;
        for k in 0..n {
            let e = b.switch_edge(t, k);
            if b.edge_nargs(e) != 0 || b.edge_target(e) != b.edge_target(d) || b.edge_nargs(d) != 0 {
                own += 1;
            }
        }
        let mut min: u64 = 0;
        let mut span: u32 = 0;
        if own < sws::TABLE_MIN || !sws::switch_span(b, t, bits, &mut min, &mut span) {
            return false;
        }
        // A table that holds every value the switched one takes needs no bound test.
        let cover = sws::covering_span(b, t, bits, 8, min, span);
        if cover != 0 {
            span = cover;
        }
        let m = if bits == 64 {
            ~0u64
        } else {
            (1u64 << bits as u64) - 1
        };
        // The edge of each entry.
        let mut es = Vector::<u32>::with_capacity(span as usize);
        for _ in 0..span {
            es.push(d);
        }
        for k in 0..n {
            es[(b.words[(t.b + k) as usize].wrapping_sub(min) & m) as usize] = b.switch_edge(t, k);
        }
        // From 0, the index is the value's register (its bits above 32 zero-extended by the sum).
        let ix = if min == 0 {
            r
        } else {
            self.switch_index(r, bits, min, span);
            a::IP1
        };
        // Per edge with moves (the default first), the branches to patch to them.
        let mut ds = Vector::<u32>::new();
        if cover == 0 {
            self.emit(a::cmp_imm(bits == 64, ix, span - 1));
            self.to_default(a::bcond(a::HI, 0), Test { kind: T_CC, cc: a::HI, reg: 0 }, d, &mut ds);
        }
        // ADR x16 to the table, three words on; x16 += the index * 4 (UXTW or UXTX); BR x16.
        self.emit(a::adr(false, a::IP0, 12));
        self.emit(a::addsub_ext(true, 0, false, a::IP0, a::IP0, ix, 2 | (bits == 64) as u32, 2));
        self.emit(0xD61F0000u32 | a::IP0 << 5);
        let mut cs = Vector::<u64>::new();
        for x in 0..span {
            let e = es[x as usize];
            let w = self.code.len() as u32;
            if !self.cr.moves_needed(e) {
                self.cr.join_note(b.edge_target(e));
                self.fix.push(w as u64 << 32 | b.edge_target(e) as u64);
            } else if e == d {
                ds.push(w);
            } else {
                cs.push(w as u64 << 32 | e as u64);
            }
            self.emit(a::b(0));
        }
        let total = cs.len() + ast::pick(ds.len() != 0, 1usize, 0);
        let mut done: usize = 0;
        if ds.len() != 0 {
            for q in 0..ds.len() {
                self.here(ds[q]);
            }
            done += 1;
            self.edge_jump(d, done < total);
        }
        for q in 0..cs.len() {
            self.here((cs[q] >> 32) as u32);
            let e = cs[q] as u32;
            done += 1;
            self.edge_jump(e, done < total);
        }
        return true;
    }

    // A local read-only symbol of the object holding table `lk`'s bytes.
    fn table_sym(self: &mut Self, lk: &sws::Lookup) u32 {
        let o = self.cr.obj();
        let nm = format("__sc_tab.{}", o.syms.len());
        let k = o.sym(&nm);
        let n = lk.bytes.len() as u64;
        let at = o.define(k, ob::S_RODATA, lk.align_log2, n, 0);
        o.put(ob::S_RODATA, lk.bytes[0..lk.bytes.len()]);
        o.pad_to(ob::S_RODATA, at + n);
        return k;
    }

    // Whether edge `e`'s moves may run before a branch on `test` whose other edge is `o`: they leave the
    // flags as they are and write no register the test reads (`keeps_test`), every parameter of `e`'s
    // target (a loop header, its back edge) ends its range in this block or its register holds no value
    // the path of `o` reads (`home_dead_on`: a loop's back edge whose exit enters a block that jumps back
    // into it), and no argument of `o` is in a register they write, so the other path reads none of the
    // homes they write. One branch then takes the edge.
    fn early_moves(self: &Self, test: Test, e: u32, o: u32) bool {
        if !self.keeps_test(test, e) {
            return false;
        }
        let b = self.cr.b();
        let tb = b.blocks[b.edge_target(e) as usize];
        let ni = b.insts.len() as u32;
        for q in 0..tb.param_len as u32 {
            let px = ni + tb.param_start + q;
            // A segment that ended gave its register up: another value may hold it on `o`'s path.
            if (self.cr.lv.end[px as usize] > self.cr.pos || self.cr.lv.seg_val(px)) && !self.home_dead_on(o, px) {
                return false;
            }
        }
        return self.args_apart(e, o);
    }

    // Whether the fixed register home of parameter value index `px` holds no value the path of edge `o`
    // reads: neither `px`, nor another value of that home, nor the value the register holds now is live into
    // `o`'s target (`lv::Live::live_in`) or an argument of `o`. Such a value's range holds this block and
    // `o`'s target.
    fn home_dead_on(self: &Self, o: u32, px: u32) bool {
        let b = self.cr.b();
        let k = b.edge_target(o);
        let pk = self.cr.lv.pos[k as usize];
        if self.cr.pva(px).home != H_FIXED {
            return false;
        }
        let r = self.cr.pva(px).reg;
        let y = if (self.cr.held & bit(r)) != 0 {
            self.cr.owner[r as usize]
        } else {
            NONE
        };
        for z in 0..self.cr.va.len() as u32 {
            let vz = self.cr.va[z as usize];
            if z != px && z != y && !(vz.home == H_FIXED && vz.reg == r) {
                continue;
            }
            let d = self.cr.lv.def_blk[z as usize];
            if d == NONE || self.cr.lv.pos[d as usize] == NONE || self.cr.lv.pos[d as usize] > self.cr.pos || self.cr.lv.end[z as usize] < self.cr.pos {
                continue;
            }
            for j in 0..b.edge_nargs(o) {
                if self.cr.vx(b.edge_arg(o, j)) == z {
                    return false;
                }
            }
            if pk != NONE && self.cr.lv.end[z as usize] >= pk && self.cr.lv.live_in(b, z, k) {
                return false;
            }
        }
        return true;
    }

    // Whether no argument of edge `o` is in a register home edge `e`'s moves write.
    const fn args_apart(self: &Self, e: u32, o: u32) bool {
        let b = self.cr.b();
        let tb = b.blocks[b.edge_target(e) as usize];
        let ni = b.insts.len() as u32;
        for q in 0..b.edge_nargs(e) {
            let px = ni + tb.param_start + q;
            let ax = self.cr.vx(b.edge_arg(e, q));
            let pva = self.cr.pva(px);
            if ax == px && !self.cr.seg_moved(px) || pva.home != H_FIXED || self.cr.va[ax as usize].reg == pva.reg {
                continue;
            }
            for j in 0..b.edge_nargs(o) {
                let l = self.loc_of(self.cr.vx(b.edge_arg(o, j)));
                if l.kind == LC_REG && l.reg == pva.reg {
                    return false;
                }
            }
        }
        return true;
    }

    // Whether edge `e`'s moves leave `test` as it is: they leave the flags, and a register test's register
    // is no home they write.
    const fn keeps_test(self: &Self, test: Test, e: u32) bool {
        // An edge into a segment loads its value on that edge alone.
        if self.cr.seg_enters(e) {
            return false;
        }
        if test.kind == T_CC {
            return true;
        }
        let b = self.cr.b();
        let tb = b.blocks[b.edge_target(e) as usize];
        let ni = b.insts.len() as u32;
        for q in 0..b.edge_nargs(e) {
            let px = ni + tb.param_start + q;
            let pva = self.cr.pva(px);
            // An argument in its parameter's home moves nothing.
            let ax = self.cr.vx(b.edge_arg(e, q));
            if ax != px && pva.home == H_FIXED && self.cr.va[ax as usize].reg == pva.reg {
                continue;
            }
            if pva.home != H_FIXED || pva.reg as u32 == test.reg {
                return false;
            }
        }
        return true;
    }

    // Whether edge `e`'s moves may run before the branch on `test` whose other edge is `o`: `early_moves`,
    // or they keep the test (`keeps_test`) and each writes a register home that no argument of `o` is in
    // and that holds its parameter of a later block (`edge_homes`), a value that dies in this block, or a
    // copy (its home elsewhere) that `o`'s target does not keep.
    fn early_ok(self: &Self, test: Test, e: u32, o: u32) bool {
        if self.early_moves(test, e, o) {
            return true;
        }
        if !self.keeps_test(test, e) {
            return false;
        }
        return self.homes_free(e, o, false);
    }

    // Whether the register homes edge `e`'s moves write hold no value the path of edge `o` reads: each holds
    // `e`'s parameter of a later block (`edge_homes`), a value that dies in this block, or a copy (its home
    // elsewhere) that `o`'s target does not keep; and, unless `o`'s moves are among `e`'s (`within`: those
    // moves then serve `o` too), no argument of `o` is in one.
    const fn homes_free(self: &Self, e: u32, o: u32, within: bool) bool {
        let b = self.cr.b();
        let sp = self.cr.lv.pos[b.edge_target(o) as usize];
        let kept = sp == self.cr.pos + 1 && self.continues(sp);
        // A later target's parameters are not live yet: their homes are only reserved (`edge_homes`).
        let fwd = self.cr.lv.pos[b.edge_target(e) as usize] > self.cr.pos;
        let tb = b.blocks[b.edge_target(e) as usize];
        let ni = b.insts.len() as u32;
        for q in 0..b.edge_nargs(e) {
            let px = ni + tb.param_start + q;
            let ax = self.cr.vx(b.edge_arg(e, q));
            let pva = self.cr.pva(px);
            if ax == px && !self.cr.seg_moved(px) || ax != px && pva.home == H_FIXED && self.cr.va[ax as usize].reg == pva.reg {
                continue;
            }
            if pva.home != H_FIXED {
                return false;
            }
            let r = pva.reg;
            if (self.cr.held & bit(r)) != 0 {
                let y = self.cr.owner[r as usize];
                if !(fwd && y == px) && self.cr.lv.end[y as usize] > self.cr.pos && (kept || self.cr.va[y as usize].home == H_FIXED) {
                    return false;
                }
            }
            for j in 0..b.edge_nargs(o) {
                let l = self.loc_of(self.cr.vx(b.edge_arg(o, j)));
                if !within && l.kind == LC_REG && l.reg == r {
                    return false;
                }
            }
        }
        return true;
    }

    // Whether edges `e` and `o` need the same moves: each argument either passes into a register home
    // the other edge fills with the same value (a loop's parameter and the one after the loop that shares
    // its register, `lv::Live::share`); and each such register holds no other value that lives on. The
    // moves then run once, before the branch.
    const fn same_moves(self: &Self, e: u32, o: u32) bool {
        return self.cr.moves_within(e, o) && self.cr.moves_within(o, e);
    }

    // A two-way branch: `test` takes edge `et`, else `ef`; each edge's moves on its own path, or before the
    // branch (`early_moves`).
    fn branch2(self: &mut Self, test: Test, et: u32, ef: u32) {
        let b = self.cr.b();
        // A late edge goes to its stub past the blocks, which moves (`lv::Live::late`); an edge whose moves
        // need the frame, to those moves (`entry_code`).
        let st = self.stub_of(et);
        let sf = self.stub_of(ef);
        let mt = st == NONE && self.cr.moves_needed(et);
        let mf = sf == NONE && self.cr.moves_needed(ef);
        let tt = ast::pick(st != NONE, st, b.edge_target(et));
        let tf = ast::pick(sf != NONE, sf, b.edge_target(ef));
        let q = self.cr.pos as usize + 1;
        let next = if q < self.cr.lv.order.len() && !self.crosses(self.cr.lv.order[q]) {
            self.cr.lv.order[q]
        } else {
            NONE
        };
        // The side a register test takes when the register is 0, which that edge alone enters with no move,
        // starts with it 0 (`zin`), also when it falls through: a constant 0 there needs no move.
        if test.kind == T_CBZ || test.kind == T_CBNZ {
            let (zt, zm) = if test.kind == T_CBZ {
                (tt, mt)
            } else {
                (tf, mf)
            };
            if !zm && zt < b.blocks.len() as u32 && self.cr.lv.npred[zt as usize] == 1 && b.blocks[zt as usize].param_len == 0 {
                self.zin[zt as usize] = test.reg + 1 + ast::pick(test.cc == 64, 256u32, 0);
            }
        }
        if !mt && !mf {
            if tt == next {
                self.cr.join_note(tt);
                self.cbranch(invert_test(test), tf);
            } else if tf != next && self.cr.colder(et, ef) {
                self.cbranch(invert_test(test), tf);
                self.goto(tt, false);
            } else {
                self.cbranch(test, tt);
                self.goto(tf, false);
            }
        } else if mt && mf && test.kind == T_CC && self.same_moves(et, ef) {
            self.edge_moves(et);
            if tt == next {
                self.cr.join_note(tt);
                self.cbranch(invert_test(test), tf);
            } else if tf != next && self.cr.colder(et, ef) {
                self.cbranch(invert_test(test), tf);
                self.goto(tt, false);
            } else {
                self.cbranch(test, tt);
                self.goto(tf, false);
            }
        } else if mt && mf && self.cr.moves_within(et, ef) && self.keeps_test(test, ef) && self.homes_free(ef, et, true) || mt && mf && self.cr.moves_within(
            ef,
            et,
        ) && self.keeps_test(test, et) && self.homes_free(et, ef, true) {
            // One edge's moves are among the other's: those before the branch serve both (a loop's exit that
            // takes a value its back edge also passes on).
            self.moves_before(test, ast::pick(self.cr.moves_within(et, ef), ef, et));
            if tt == next {
                self.cr.join_note(tt);
                self.cbranch(invert_test(test), tf);
            } else if tf != next && self.cr.colder(et, ef) {
                self.cbranch(invert_test(test), tf);
                self.goto(tt, false);
            } else {
                self.cbranch(test, tt);
                self.goto(tf, false);
            }
        } else if mt && !mf && !self.cr.colder(et, ef) && (tt != next && self.early_ok(test, et, ef) || self.early_moves(
            test,
            et,
            ef,
        )) {
            // Into the block that follows, the other edge alone branches.
            self.moves_before(test, et);
            if tt == next {
                self.cr.join_note(tt);
                self.cbranch(invert_test(test), tf);
            } else {
                self.cbranch(test, tt);
                self.goto(tf, false);
            }
        } else if !mt && mf && !self.cr.colder(ef, et) && (tf != next && self.early_ok(test, ef, et) || self.early_moves(
            test,
            ef,
            et,
        )) {
            self.moves_before(test, ef);
            if tf == next {
                self.cr.join_note(tf);
                self.cbranch(test, tt);
            } else {
                self.cbranch(invert_test(test), tf);
                self.goto(tt, false);
            }
        } else if mt && mf && tt != next && !self.cr.colder(et, ef) && self.early_ok(test, et, ef) {
            // The edge to the block that does not follow first: the other's moves fall through.
            self.moves_before(test, et);
            self.branch_over(test, tt, ef);
        } else if mt && mf && tf != next && !self.cr.colder(ef, et) && self.early_ok(test, ef, et) {
            self.moves_before(test, ef);
            self.branch_over(invert_test(test), tf, et);
        } else if mt && !mf {
            self.branch_over(invert_test(test), tf, et);
        } else if !mt && mf {
            self.branch_over(test, tt, ef);
        } else {
            if test.kind == T_CC {
                self.adjoin();
            }
            let w = self.code.len() as u32;
            self.emit_test(test);
            self.edge_moves(ef);
            // No move of `ef` left code (its arguments were in place): its branch alone, inverted.
            if self.code.len() as u32 == w + 1 {
                let _ = self.code.pop();
                self.cbranch(invert_test(test), tf);
            } else {
                self.goto(tf, true);
                self.here(w);
            }
            self.edge_moves(et);
            self.goto(tt, false);
        }
    }

    // Edge `e`'s moves before the branch on `test`: a register test's register stays out of their scratch
    // registers.
    fn moves_before(self: &mut Self, test: Test, e: u32) {
        let saved = self.cr.lock;
        if test.kind != T_CC {
            self.cr.lock |= bit(test.reg as u8);
        }
        self.edge_moves(e);
        self.cr.lock = saved;
    }

    // A branch on `test` to block `k`, then the moves of edge `e` and a jump to its target. When the moves
    // leave no code (their arguments were in place), the branch inverted to that target alone.
    fn branch_over(self: &mut Self, test: Test, k: u32, e: u32) {
        let w = self.code.len() as u32;
        let nf = self.fix.len();
        self.cbranch(test, k);
        self.edge_moves(e);
        let te = self.cr.b().edge_target(e);
        if !self.far && self.code.len() as u32 == w + 1 {
            let _ = self.code.pop();
            self.fix.truncate(nf);
            self.cbranch(invert_test(test), te);
            self.goto(k, false);
        } else {
            self.goto(te, false);
        }
    }

    fn terminator(self: &mut Self, i: u32, t: Inst) bool {
        let op = t.op;
        let b = self.cr.b();
        self.edge_homes(t);
        if op == O_JMP {
            self.spill_live_out();
            let st = self.stub_of(t.a);
            if st != NONE {
                // Its moves wait in its stub past the blocks (`lv::Live::late`), or for the frame.
                self.goto(st, true);
                return true;
            }
            self.edge_moves(t.a);
            self.goto(b.edge_target(t.a), false);
            return true;
        }
        if op == O_BR {
            let cx = self.cr.vx(t.a);
            let test = self.cond_test(cx, t.a);
            self.spill_live_out();
            self.branch2(test, t.b, t.c);
            return true;
        }
        if op == O_SWITCH {
            let ty = self.cr.vt(t.a);
            let bits = type_bits(ty, self.cr.ptr);
            let sf = bits == 64;
            let r = if bits < 32 {
                self.ext(t.a, false, bits)
            } else {
                self.reg(t.a)
            } as u32;
            self.spill_live_out();
            if self.lookup(t, r, bits) || self.jump_table(t, r, bits) {
                return true;
            }
            let n = t.aux as u32;
            let mut stubs = Vector::<u64>::new();
            // A case that goes where the default goes, neither passing arguments, needs no test.
            let d = b.switch_edge(t, n);
            let mut last = NONE;
            // The last test: a case of 0 compares and branches in one instruction (`cbz`).
            let mut zt = Test { kind: T_CC, cc: a::EQ, reg: 0 };
            for k in 0..n {
                let e = b.switch_edge(t, k);
                if b.edge_nargs(e) == 0 && b.edge_nargs(d) == 0 && b.edge_target(e) == b.edge_target(d) {
                    continue;
                }
                last = e;
                let mut c = b.words[(t.b + k) as usize];
                if bits < 64 {
                    c &= (1u64 << bits as u64) - 1;
                }
                zt = Test { kind: T_CC, cc: a::EQ, reg: 0 };
                let plain = b.edge_nargs(e) == 0 && !self.cr.seg_enters(e);
                if c == 0 && plain {
                    zt = Test { kind: T_CBZ, cc: ast::pick(sf, 64, 32), reg: r };
                    self.cbranch(zt, b.edge_target(e));
                    continue;
                }
                if c < 4096 {
                    self.emit(a::cmp_imm(sf, r, c as u32));
                } else {
                    self.mov_imm(a::IP0 as u8, c, sf);
                    self.emit(a::addsub_reg(sf, 1, true, a::ZR, r, a::IP0, 0, 0));
                }
                if plain {
                    self.cbranch(Test { kind: T_CC, cc: a::EQ, reg: 0 }, b.edge_target(e));
                } else {
                    stubs.push(self.code.len() as u64 << 32 | e as u64);
                    self.emit(a::bcond(a::EQ, 0));
                }
            }
            if last != NONE && stubs.len() == 0 && !self.far && self.next_is(b.edge_target(last)) && b.edge_nargs(last) == 0 && !self.cr.moves_needed(
                d,
            ) {
                // The last case's block follows: its branch inverted to the default.
                let _ = self.code.pop();
                let _ = self.fix.pop();
                self.cbranch(invert_test(zt), b.edge_target(d));
                return true;
            }
            self.edge_jump(d, stubs.len() != 0);
            for k in 0..stubs.len() {
                self.here((stubs[k] >> 32) as u32);
                let e = stubs[k] as u32;
                self.edge_jump(e, k + 1 < stubs.len());
            }
            return true;
        }
        if op == O_RET {
            if i != self.tail_ret {
                self.ret(t);
            }
            return true;
        }
        if op == O_PANIC {
            let p = unsafe &*self.pkg;
            let m = p.spell(p.msgs[b.msgs[t.a as usize] as usize]);
            if t.b == VNONE {
                self.panic_text(m);
            } else {
                // The lowest set lane of the mask: its trailing zeros.
                let r = self.reg(t.b) as u32;
                self.ctz64(0, r);
                self.lane_panic_call(m);
            }
            return true;
        }
        if op == O_UNREACHABLE {
            self.emit(a::brk(1));
            return true;
        }
        let _ = i;
        assert(false, "a64gen: a terminator the verifier rejects");
        return false;
    }

    // Return: the result into its registers, then the epilogue.
    fn ret(self: &mut Self, t: Inst) {
        let b = self.cr.b();
        let rl = self.cr.self_lay.ret;
        let rt = b.pool[b.sig as usize + 2];
        if rl.kind == ab::L_REG {
            let i = self.cur;
            if (rt & AGG) != 0 && i > b.blocks[self.cr.lv.def_blk[i as usize] as usize].start && self.cr.rstore[i as usize - 1] != 0 {
                // In the part registers already (`ret_moves`).
            } else if (rt & AGG) != 0 {
                let np = b.pool[b.sig as usize];
                let pv = VPARAM | b.blocks[0].param_start + np;
                let (base, off) = self.addr(pv, 0);
                for q in 0..rl.n as u32 {
                    let pa = self.cr.self_lay.parts[(rl.p0 + q) as usize];
                    self.load_part(pa, base, off + pa.off as i64);
                }
            } else if self.ret_in_vreg(t.a) {
                // A vector a register holds, returned whole in one v register.
                let pa = self.cr.self_lay.parts[rl.p0 as usize];
                let ra = self.cr.va[self.cr.vx(t.a) as usize].reg;
                if ra != V0 + pa.reg {
                    self.emit(a::vmov(pa.size == 16, pa.reg, ra - V0));
                }
            } else if in_mem(self.cr.vt(t.a)) {
                let (base, off) = self.mloc(t.a);
                for q in 0..rl.n as u32 {
                    let pa = self.cr.self_lay.parts[(rl.p0 + q) as usize];
                    self.load_part(pa, base, off + pa.off as i64);
                }
            } else {
                let pa = self.cr.self_lay.parts[rl.p0 as usize];
                let r = preg(pa);
                let ty = self.cr.vt(t.a);
                if ty == T_I8 || ty == T_I16 {
                    self.materialize_ext(t.a, r, (rt & SIG_SEXT) != 0, type_bits(ty, self.cr.ptr));
                } else {
                    self.materialize(t.a, r);
                }
            }
        } else if self.sret_off >= 0 && t.a != self.ret_load {
            let p = self.tmp(false);
            self.mem(a::M_X, true, p, a::SP, self.sret_off);
            let (base, off) = self.mloc(t.a);
            self.copy_mem(p, 0, base, off, type_bytes(self.cr.vt(t.a), self.cr.ptr));
        }
        self.epi.push(self.code.len() as u32);
        self.emit(a::b(0));
    }

    // Whether the body returns vector `v` whole in one v register and a v register holds it.
    const fn ret_in_vreg(self: &Self, v: Value) bool {
        return self.cr.va[self.cr.vx(v) as usize].reg != NOREG && self.cr.self_lay.whole_vreg(
            self.cr.self_lay.ret,
            self.cr.vt(v),
        );
    }

    // The object symbol of C string `text`, one per text.
    fn cstr(self: &mut Self, text: str) u32 {
        return self.cs.sym(self.cr.obj(), text);
    }

    // Whether the body turns PSTATE.DIT on while it runs: a constant-time body (`Body.ct`, not naked) on a
    // target whose CPUs may have FEAT_DIT (`Package.dit`).
    const fn dit_on(self: &Self) bool {
        let b = self.cr.b();
        return unsafe (*self.pkg).dit != tgt::DIT_NONE && b.ct && !b.naked;
    }

    // Where only some CPUs have FEAT_DIT (`tgt::DIT_HWCAP`), the start-up's byte `__sc_dit` into IP0 and a
    // branch past the DIT code when it is 0, whose word `dit_patch` sets; NONE elsewhere.
    fn dit_supported(self: &mut Self) u32 {
        if unsafe (*self.pkg).dit != tgt::DIT_HWCAP {
            return NONE;
        }
        let os = self.cr.obj().sym("__sc_dit");
        self.reloc(a::R_GOT_PAGE21, os, 0);
        self.emit(a::adr(true, a::IP0, 0));
        self.reloc(a::R_GOT_PAGEOFF12, os, 0);
        self.emit(a::ldst_uimm(a::M_X, true, a::IP0, a::IP0, 0));
        self.emit(a::ldst_uimm(a::M_B, true, a::IP0, a::IP0, 0));
        self.emit(0);
        return self.code.len() as u32 - 1;
    }

    // The branch of `dit_supported` at word `at` (NONE: none) to the code's end.
    const fn dit_patch(self: &mut Self, at: u32) {
        if at != NONE {
            self.code[at as usize] = a::cbz(false, false, a::IP0, 4 * (self.code.len() as u32 - at) as i32);
        }
    }

    // The stack guard's value into `r`: `__stack_chk_guard`, through its address slot.
    fn guard(self: &mut Self, r: u8) {
        let os = self.cr.obj().sym("__stack_chk_guard");
        self.reloc(a::R_GOT_PAGE21, os, 0);
        self.emit(a::adr(true, r, 0));
        self.reloc(a::R_GOT_PAGEOFF12, os, 0);
        self.emit(a::ldst_uimm(a::M_X, true, r, r, 0));
        self.emit(a::ldst_uimm(a::M_X, true, r, r, 0));
    }

    // A call of `__sc_panic` with C string `text`.
    fn panic_text(self: &mut Self, text: str) {
        let th = self.panic_thunk(text);
        self.reloc(a::R_BRANCH26, th, 0);
        self.emit(a::bl(0));
    }

    // Call `i` (`t`) of no result in a rare block (a failure path), of 1 to 8 32- or 64-bit integer or
    // pointer arguments each a constant or the address of a symbol `sym_addr` reaches by ADRP and ADD (the
    // arguments `panic_parts` and `panic` pass `__sc_panic_str2` and `__sc_panic_str`): one BL of the
    // object's thunk of the callee and those arguments (`const_thunk`), as `panic_text`; the callee
    // returns, if it does, to the site. Whether it did.
    fn const_call(self: &mut Self, i: u32, t: Inst) bool {
        let b = self.cr.b();
        let bk = b.blocks[self.cr.lv.def_blk[i as usize] as usize];
        let np = b.pool[t.b as usize];
        if t.op != O_CALL || b.pool[t.b as usize + 2] != T_NONE as u32 || (bk.flags & BLOCK_RARE) == 0 || np == 0 || np > 8 || (b.pool[t.b as usize + 1] & SIG_VARIADIC) != 0 {
            return false;
        }
        let p = unsafe &*self.pkg;
        let mut key = format("__sc_ct.{}", self.osym_of(t.a));
        for k in 0..np {
            let pt = b.pool[(t.b + 3 + k) as usize];
            let v = b.pool[(t.c + k) as usize];
            let mut u: u64 = 0;
            // 32- and 64-bit values: a narrower one takes the ABI's extension.
            if (pt & AGG) != 0 || pt as u8 != T_I32 && pt as u8 != T_I64 && pt as u8 != T_PTR {
                return false;
            }
            if self.cr.const_of(v, &mut u) {
                key.format_into(".k{}", u & mask_of(type_bits(pt as u8, 8)));
                continue;
            }
            if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || b.insts[v as usize].op != O_SYMADDR {
                return false;
            }
            let st = b.insts[v as usize];
            let ps = p.syms[b.syms[st.a as usize] as usize];
            if ps.kind == SK_TLS || ps.ext || self.got_global(ps) {
                return false;
            }
            key.format_into(".s{}+{}", self.osym_of(st.a), (st.b as i32) as i64);
        }
        let th = self.const_thunk(t, &key);
        self.call_layout(t);
        self.spill_for_call();
        self.reloc(a::R_BRANCH26, th, 0);
        self.emit(a::bl(0));
        return true;
    }

    // The object's thunk `nm` of call `t` (`const_call`), local, in the cold text, made on its first use:
    // each argument register its constant (MOVZ and MOVK) or its symbol's address (ADRP, ADD), then a
    // branch to the callee, which keeps the site's return address in x30.
    fn const_thunk(self: &mut Self, t: Inst, nm: &String) u32 {
        let have = self.cr.obj().sym(nm.as_str());
        if self.cr.obj().syms[have as usize].sec != ob::NOSEC {
            return have;
        }
        let b = self.cr.b();
        let np = b.pool[t.b as usize];
        let callee = self.osym_of(t.a);
        let mut ws = Vector::<u32>::new();
        let mut rl = Vector::<CRel>::new();
        for k in 0..np {
            let pt = b.pool[(t.b + 3 + k) as usize] as u8;
            let v = b.pool[(t.c + k) as usize];
            let mut u: u64 = 0;
            if self.cr.const_of(v, &mut u) {
                let x = u & mask_of(type_bits(pt, 8));
                ws.push(a::movw(true, 2, k, (x & 0xFFFF) as u32, 0));
                for h in 1..4u32 {
                    let part = x >> (16 * h) as u64 & 0xFFFF;
                    if part != 0 {
                        ws.push(a::movw(true, 3, k, part as u32, h));
                    }
                }
                continue;
            }
            let st = b.insts[v as usize];
            let os = self.osym_of(st.a);
            let add = (st.b as i32) as i64;
            rl.push(CRel { at: ws.len() as u32, kind: a::R_PAGE21, sym: os, addend: add });
            ws.push(a::adr(true, k as u8, 0));
            rl.push(CRel { at: ws.len() as u32, kind: a::R_PAGEOFF12, sym: os, addend: add });
            ws.push(a::add_imm(true, k as u8, k as u8, 0));
        }
        rl.push(CRel { at: ws.len() as u32, kind: a::R_BRANCH26, sym: callee, addend: 0 });
        ws.push(a::b(0));
        let cold = self.cold_text();
        let o = self.cr.obj();
        let th = have;
        let named = o.named(cold, true);
        let sec = ast::pick(named == ob::NOSEC, ob::S_TEXT, named);
        let size = 4 * ws.len() as u32;
        let at = o.define(th, sec, 2, size, ob::SF_FUNC);
        o.put_words(sec, &ws);
        for q in 0..rl.len() {
            o.reloc(sec, rl[q].kind, at as u32 + 4 * rl[q].at, rl[q].sym, rl[q].addend);
        }
        // No frame: the return address stays in x30.
        if self.elf {
            let none = Vector::<u32>::new();
            leaf_rules(o, th, size, &none, &none, 0, 0);
        } else {
            o.frames.push(ob::OFrame { sym: th, size: size, cfi_at: 0, cfi_len: 0, compact: 0x02000000, off: 0 });
        }
        return th;
    }

    // Tick call `i` (`tick`, `place::tick_calls`): one BL of its thunk, which keeps every register but x16,
    // x17 and x30 and returns the result (of the second call for a pair, which emits nothing) in w16.
    fn tick_call(self: &mut Self, i: u32) bool {
        let both = self.tick[i as usize] == place::TK_BOTH;
        let th = self.cr.obj().sym(ast::pick(both, place::TK_BOTH_SYM, place::TK_PRE_SYM));
        self.reloc(a::R_BRANCH26, th, 0);
        self.emit(a::bl(0));
        if both {
            self.stepped.push(i + 1);
        }
        let r = ast::pick(both, i + 1, i);
        if self.cr.lv.uses[r as usize] == 0 {
            return true;
        }
        let rd = if both {
            let home = self.seg_take(r);
            let rd = if home != NOREG {
                home
            } else {
                self.alloc(false)
            };
            self.cr.bind(r, rd);
            rd
        } else {
            self.def(i)
        };
        self.emit(a::mov_reg(false, rd, a::IP0));
        return true;
    }

    /// The tick thunks (`place::TK_PRE_SYM`, `TK_BOTH_SYM`) in the object that defines `__sc_preempt_check`.
    pub(package) fn tick_thunks(self: &mut Self) {
        let elf = self.elf;
        let cold = self.cold_text();
        let pre: []str<'static> = ["__sc_preempt_check"];
        let both: []str<'static> = ["__sc_preempt_check", "__sc_cancel_tick"];
        tick_thunk(self.cr.obj(), elf, cold, place::TK_PRE_SYM, pre);
        tick_thunk(self.cr.obj(), elf, cold, place::TK_BOTH_SYM, both);
    }

    // The object's thunk of the panic with `text` (`__sc_pk.<the message's symbol>`, local, in the cold
    // text), made on its first use: `x0` = the message, then a jump to `__sc_panic`. Its sites call it, one
    // instruction each: the jump keeps their return address in x30, so `__sc_panic`'s caller is the
    // panicking site itself, as with a direct call.
    fn panic_thunk(self: &mut Self, text: str) u32 {
        let os = self.cstr(text);
        let nm = format("__sc_pk.{}", os);
        let cold = self.cold_text();
        let o = self.cr.obj();
        let k = o.sym(&nm);
        if o.syms[k as usize].sec != ob::NOSEC {
            return k;
        }
        let named = o.named(cold, true);
        let sec = ast::pick(named == ob::NOSEC, ob::S_TEXT, named);
        let at = o.define(k, sec, 2, 12, ob::SF_FUNC);
        let ps = o.sym("__sc_panic");
        let ws: [u32; 3] = [a::adr(true, 0, 0), a::add_imm(true, 0, 0, 0), a::b(0)];
        o.put_words(sec, ws);
        o.reloc(sec, a::R_PAGE21, at as u32, os, 0);
        o.reloc(sec, a::R_PAGEOFF12, at as u32 + 4, os, 0);
        o.reloc(sec, a::R_BRANCH26, at as u32 + 8, ps, 0);
        // No frame: the return address stays in x30.
        if self.elf {
            let none = Vector::<u32>::new();
            leaf_rules(o, k, 12, &none, &none, 0, 0);
        } else {
            o.frames.push(ob::OFrame { sym: k, size: 12, cfi_at: 0, cfi_len: 0, compact: 0x02000000, off: 0 });
        }
        return k;
    }

    // ---- Prologue, epilogue and output ----

    // Frame the body's code and define function symbol `s` with it.
    // The stub under function name `nm` (flags `fl`) in section `sec`: from the highest level of
    // `stub_levels` down, a branch to that level's copy (`<nm>.l<k>`) when the byte `__sc_simd_lv` (in
    // x16, free at a call) is at least the level, else to the body without them (`<nm>.base`, object
    // symbol `base`; the writer may give each function its own section, so branches and not the next
    // bytes).
    fn level_entry(self: &mut Self, o: &mut ob::Obj, sec: u8, nm: str, fl: u8, base: u32) {
        let p = unsafe &*self.pkg;
        let lv = o.sym("__sc_simd_lv");
        let mut w = Vector::<u32>::new();
        let mut rl = Vector::<CRel>::new();
        // Through its GOT slot where another object may interpose it (`got_global`).
        if self.elf && p.pic {
            rl.push(CRel { at: 0, kind: a::R_GOT_PAGE21, sym: lv, addend: 0 });
            w.push(a::adr(true, a::IP0, 0));
            rl.push(CRel { at: 1, kind: a::R_GOT_PAGEOFF12, sym: lv, addend: 0 });
            w.push(a::ldst_uimm(a::M_X, true, a::IP0, a::IP0, 0));
        } else {
            rl.push(CRel { at: 0, kind: a::R_PAGE21, sym: lv, addend: 0 });
            w.push(a::adr(true, a::IP0, 0));
            rl.push(CRel { at: 1, kind: a::R_PAGEOFF12, sym: lv, addend: 0 });
            w.push(a::add_imm(true, a::IP0, a::IP0, 0));
        }
        w.push(a::ldst_uimm(a::M_B, true, a::IP0, a::IP0, 0));
        let mut q = self.stub_levels.len();
        while q > 0 {
            q -= 1;
            let k = self.stub_levels[q];
            let cp = o.sym(format("{}.l{}", nm, k).as_str());
            w.push(a::cmp_imm(false, a::IP0, k));
            w.push(a::bcond(a::LO, 8));
            rl.push(CRel { at: w.len() as u32, kind: a::R_BRANCH26, sym: cp, addend: 0 });
            w.push(a::b(0));
        }
        rl.push(CRel { at: w.len() as u32, kind: a::R_BRANCH26, sym: base, addend: 0 });
        w.push(a::b(0));
        let at = o.define(o.sym(nm), sec, 2, w.len() as u64 * 4, fl);
        o.put_words(sec, &w);
        for r in 0..rl.len() {
            o.reloc(sec, rl[r].kind, at as u32 + rl[r].at * 4, rl[r].sym, rl[r].addend);
        }
    }

    fn finish(self: &mut Self, s: u32) bool {
        // A last branch to the epilogue falls through instead, and so does the one before it when the
        // block between held only that branch: one step per branch.
        let mut popped = false;
        while self.epi.len() != 0 && self.epi[self.epi.len() - 1] + 1 == self.code.len() as u32 {
            let _ = self.epi.pop();
            let _ = self.code.pop();
            popped = true;
        }
        let mut local = self.cr.spill_base + self.cr.spill_top + 15 & ~15u32;
        if self.max_align > 16 {
            local = local + self.max_align - 1 & ~(self.max_align - 1);
        }
        let mut pro = Vector::<u32>::new();
        // A leaf body keeps its return address in x30: no frame record, and its frame from sp. The
        // compact unwind encoding's frameless form holds frames up to 65520 bytes.
        let leaf = self.frameless && local <= 32768 && self.canary < 0 && !self.calls_before(self.code.len() as u32);
        // The callee-saved registers in the pairs compact unwind names (x19/x20 to x27/x28, d8/d9 to
        // d14/d15), both of a pair when the body uses one: each pair below the last, its lower register 8
        // bytes higher (x19 at x29 - 8), as libunwind reads a frame. `xs` and `vs` hold each pair's lower
        // register.
        let mut xs = Vector::<u32>::new();
        let mut vs = Vector::<u32>::new();
        let mut enc: u32 = ast::pick(leaf, 0x02000000, 0x04000000);
        for q in 0..5u32 {
            if (self.csr >> (19 + 2 * q) as u64 & 3) != 0 {
                xs.push(19 + 2 * q);
                enc |= 1u32 << q;
            }
        }
        for q in 0..4u32 {
            if (self.csr >> (40 + 2 * q) as u64 & 3) != 0 {
                vs.push(8 + 2 * q);
                enc |= 0x100u32 << q;
            }
        }
        // One `sp` update for the frame record and the pairs: the lowest pair stored pre-indexed by all of
        // them, the others and the record above it at offsets (`pair_at`).
        let np = (xs.len() + vs.len()) as u32;
        let csr_bytes = 16 * np;
        let top = if leaf {
            csr_bytes
        } else {
            csr_bytes + 16
        };
        let mut j = np;
        while j > 0 {
            j -= 1;
            let (m, r) = pair_at(&xs, &vs, j);
            let (mode, off) = if j + 1 == np {
                (3u32, -(top as i32))
            } else {
                (2u32, (csr_bytes - 16 * (j + 1)) as i32)
            };
            pro.push(a::ldstp(m, false, mode, r + 1, r, a::SP, off));
        }
        if !leaf && np == 0 {
            pro.push(a::ldstp(a::M_X, false, 3, a::FP, a::LR, a::SP, -16));
        } else if !leaf {
            pro.push(a::ldstp(a::M_X, false, 2, a::FP, a::LR, a::SP, csr_bytes as i32));
        }
        if !leaf {
            pro.push(a::add_imm(true, a::FP, a::SP, csr_bytes));
        }
        if leaf {
            enc |= (csr_bytes + local) / 16 << 12;
        }
        // The locals, a page at a time past 4 KiB so each guard page is touched.
        let mut left = local;
        while left >= 4096 {
            pro.push(a::sub_imm(true, a::SP, a::SP, 4095));
            pro.push(a::sub_imm(true, a::SP, a::SP, 1));
            pro.push(a::ldst_uimm(a::M_X, false, a::ZR, a::SP, 0));
            left -= 4096;
        }
        if left != 0 {
            pro.push(a::sub_imm(true, a::SP, a::SP, left));
        }
        if self.max_align > 16 {
            pro.push(a::mov_sp(a::IP1, a::SP));
            pro.push(a::logic_imm(true, 0, a::SP, a::IP1, a::logical_imm(~(self.max_align as u64 - 1), true)));
        }
        // Shrink-wrapped (`shrink`), the prologue runs on each edge into the framed code (its words before the
        // warm code's end, `ra`), the epilogue but its `ret` on each edge out; a return from the warm code is a
        // `ret` alone.
        let sw = self.shrink;
        let ra = if sw {
            self.rare_at()
        } else {
            0u32
        };
        let pl = if sw {
            0u32
        } else {
            pro.len() as u32
        };
        let body_n = self.code.len() as u32;
        // DIT back to its value at the entry: off unless it was on.
        if self.dit >= 0 {
            let skip = self.dit_supported();
            self.mem(a::M_X, true, a::IP0 as u8, a::SP, self.dit);
            self.emit(a::tbz(true, a::IP0, 24, 8));
            self.emit(MSR_DIT_0);
            self.dit_patch(skip);
        }
        // The canary's check: on a mismatch `__stack_chk_fail`, which does not return.
        if self.canary >= 0 {
            self.mem(a::M_X, true, a::IP0 as u8, a::SP, self.canary);
            self.guard((a::IP0 + 1) as u8);
            self.emit(a::addsub_reg(true, 1, true, 31, a::IP0, a::IP0 + 1, 0, 0));
            self.emit(a::bcond(a::EQ, 8));
            let fs = self.cr.obj().sym("__stack_chk_fail");
            self.reloc(a::R_BRANCH26, fs, 0);
            self.emit(a::bl(0));
        }
        // The epilogue.
        let mut epi = Vector::<u32>::new();
        if leaf {
            let mut back = local;
            while back > 4095 {
                epi.push(a::add_imm(true, a::SP, a::SP, 4095));
                back -= 4095;
            }
            if back != 0 {
                epi.push(a::add_imm(true, a::SP, a::SP, back));
            }
        } else if local != 0 || self.max_align > 16 || (self.opf & lv::OP_ASM) != 0 {
            // `sp` back from x29: past the locals, an over-aligned frame or inline assembly's own moves.
            epi.push(a::sub_imm(true, a::SP, a::FP, csr_bytes));
        }
        // The frame record and the pairs at their offsets, the lowest pair post-indexed past them all.
        if !leaf && np == 0 {
            epi.push(a::ldstp(a::M_X, true, 1, a::FP, a::LR, a::SP, 16));
        } else if !leaf {
            epi.push(a::ldstp(a::M_X, true, 2, a::FP, a::LR, a::SP, csr_bytes as i32));
        }
        for j in 0..np {
            let (m, r) = pair_at(&xs, &vs, j);
            let (mode, off) = if j + 1 == np {
                (1u32, top as i32)
            } else {
                (2u32, (csr_bytes - 16 * (j + 1)) as i32)
            };
            epi.push(a::ldstp(m, true, mode, r + 1, r, a::SP, off));
        }
        epi.push(a::RET);
        // Branches: through a block that is one `b` alone, to that branch's target (at most 8 steps; one
        // to the epilogue's start).
        let mut thru = Map::<u32, u32>::new();
        for q in 0..self.fix.len() {
            let w = (self.fix[q] >> 32) as u32;
            if (self.code[w as usize] & 0xFC000000) == 0x14000000 {
                thru.insert(w, self.blk_at[(self.fix[q] as u32) as usize]);
            }
        }
        for q in 0..self.epi.len() {
            thru.insert(self.epi[q], body_n);
        }
        // An epilogue of `ret` alone (no frame, no canary check) takes each branch's place.
        let lone = epi.len() == 1 && self.code.len() as u32 == body_n;
        // Shrink-wrapped, the epilogue is in the code when the framed code returns (it falls into it, or
        // branches); its words `elen`.
        let mut used = !sw || popped;
        for q in 0..self.epi.len() {
            used = used || self.epi[q] >= ra;
        }
        let elen = if used {
            epi.len() as u32
        } else {
            0u32
        };
        let mut stubs = Vector::<u32>::new();
        // Shrink-wrapped: per target word, its entry or exit stub (NONE: none yet); the warm code's `ret`, and
        // the framed code's copy of the epilogue when the code holds none.
        let mut enter = Map::<u32, u32>::new();
        let mut leave = Map::<u32, u32>::new();
        let mut wret = NONE;
        let mut fret = NONE;
        for q in 0..self.fix.len() {
            let w = (self.fix[q] >> 32) as u32;
            let mut to = self.blk_at[(self.fix[q] as u32) as usize];
            for _ in 0..8 {
                switch thru.get(&to) {
                    Some(x) => {
                        to = *x;
                    },
                    None => {
                        break;
                    },
                }
            }
            // A block past the end held only branches to the epilogue, which the start of `finish` dropped:
            // the epilogue.
            if to > body_n {
                to = body_n;
            }
            if lone && to == body_n && (self.code[w as usize] & 0xFC000000) == 0x14000000 {
                self.code[w as usize] = a::RET;
                continue;
            }
            if !sw && (self.code[w as usize] & 0xFC000000) == 0x14000000 && to as usize < self.code.len() && self.code[to as usize] == a::RET {
                // A branch to a `ret`: that `ret`.
                self.code[w as usize] = a::RET;
                continue;
            }
            if sw && w < ra && to >= ra {
                // From the warm code into the framed code: through the prologue, or to a `ret` for the
                // epilogue.
                let base = body_n + elen;
                to = if to >= body_n {
                    if wret == NONE {
                        wret = base + stubs.len() as u32;
                        stubs.push(a::RET);
                    }
                    wret
                } else {
                    switch enter.get(&to) {
                        Some(x) => *x,
                        None => {
                            let at = base + stubs.len() as u32;
                            stubs.extend_copy(&pro);
                            let bw = base + stubs.len() as u32;
                            stubs.push(a::b(((to as i64 - bw as i64) * 4) as i32));
                            enter.insert(to, at);
                            at
                        },
                    }
                };
            } else if sw && w >= ra && to >= body_n && !used {
                // From the framed code to the epilogue, which is not in the code: a copy of it.
                if fret == NONE {
                    fret = body_n + elen + stubs.len() as u32;
                    stubs.extend_copy(&epi);
                }
                to = fret;
            } else if sw && w >= ra && to < ra {
                // From the framed code into the warm code: through the epilogue but its `ret`.
                let base = body_n + elen;
                to = (switch leave.get(&to) {
                    Some(x) => *x,
                    None => {
                        let at = base + stubs.len() as u32;
                        for e in 0..epi.len() - 1 {
                            stubs.push(epi[e]);
                        }
                        let bw = base + stubs.len() as u32;
                        stubs.push(a::b(((to as i64 - bw as i64) * 4) as i32));
                        leave.insert(to, at);
                        at
                    },
                });
            }
            let off = (to as i64 - w as i64) * 4;
            if !a::reaches(self.code[w as usize], off) {
                // A conditional one makes `func` try again with every one over a `B`.
                return self.far && self.cr.refuse("a branch out of range");
            }
            self.code[w as usize] = a::repatch(self.code[w as usize], off as i32);
        }
        for q in 0..self.epi.len() {
            let w = self.epi[q];
            self.code[w as usize] = if lone || sw && w < ra {
                a::RET
            } else {
                a::repatch(self.code[w as usize], ((body_n - w) * 4) as i32)
            };
        }
        // Each sibling call: the epilogue but its `ret`, then the branch to the callee (`b`, or `br x16`).
        // With no epilogue but the `ret` (or from shrink-wrapped warm code, which has no frame), the branch is
        // the call's own; else the call branches to a copy past the epilogue.
        // The body's last word a sibling call's branch, and no branch to the epilogue nor to a block at the
        // body's end (one whose branch to the epilogue went): nothing reaches the epilogue but that call, so
        // the branch goes and its copy of the epilogue takes the epilogue's place.
        let nt = self.tails.len();
        let mut reached = false;
        for q in 0..self.fix.len() {
            reached = reached || self.blk_at[(self.fix[q] as u32) as usize] >= body_n;
        }
        if !sw && nt != 0 && !reached && self.epi.len() == 0 && self.code.len() as u32 == body_n && (self.tails[nt - 1] >> 32) as u32 + 1 == body_n {
            let os = self.tails[nt - 1] as u32;
            let _ = self.tails.pop();
            let _ = self.code.pop();
            let _ = epi.pop();
            if os == NONE {
                epi.push(0xD61F0000u32 | a::IP0 << 5);
            } else {
                self.rels.push(
                    CRel { at: self.code.len() as u32 + epi.len() as u32, kind: a::R_BRANCH26, sym: os, addend: 0 },
                );
                epi.push(a::b(0));
            }
        }
        for q in 0..self.tails.len() {
            let w = (self.tails[q] >> 32) as u32;
            let os = self.tails[q] as u32;
            let mut at = w;
            if epi.len() > 1 && !(sw && w < ra) {
                at = self.code.len() as u32 + elen + stubs.len() as u32;
                self.code[w as usize] = a::repatch(self.code[w as usize], ((at - w) * 4) as i32);
                for k in 0..epi.len() - 1 {
                    stubs.push(epi[k]);
                }
                at += epi.len() as u32 - 1;
            }
            let word = if os == NONE {
                0xD61F0000u32 | a::IP0 << 5
            } else {
                self.rels.push(CRel { at: at, kind: a::R_BRANCH26, sym: os, addend: 0 });
                a::b(0)
            };
            if at == w {
                self.code[w as usize] = word;
            } else {
                stubs.push(word);
            }
        }
        // Into the object.
        let p = unsafe &*self.pkg;
        let ps = p.syms[s as usize];
        let o = self.cr.obj();
        let nm = p.spell(ps.name);
        let k2 = if self.copy_k != 0 {
            o.sym(format("{}.l{}", nm, self.copy_k).as_str())
        } else if self.stub {
            o.sym(format("{}.base", nm).as_str())
        } else {
            o.sym(nm)
        };
        let size = (pl + self.code.len() as u32 + elen + stubs.len() as u32) * 4;
        let sec = place::text_section(o, p, ps, self.cold_text());
        if sec == ob::NOSEC {
            return self.cr.refuse("too many sections");
        }
        let fl = place::func_flags(ps, !self.local && self.copy_k == 0 && !self.stub, true);
        if self.stub {
            self.level_entry(o, sec, nm, place::func_flags(ps, !self.local, true), k2);
        }
        let at = o.define(k2, sec, 2, size, fl);
        if !sw {
            o.put_words(sec, &pro);
        }
        o.put_words(sec, &self.code);
        if used {
            o.put_words(sec, &epi);
        }
        o.put_words(sec, &stubs);
        for q in 0..self.rels.len() {
            let r = self.rels[q];
            o.reloc(sec, r.kind, at as u32 + (pl + r.at) * 4, r.sym, r.addend);
        }
        if (p.split & ob::SPLIT_FUNCS) != 0 {
            place::calls_of(
                &mut o.calls,
                &self.cr.lv,
                &self.blk_at,
                &self.rels,
                a::R_BRANCH26,
                body_n,
                k2,
                &mut self.ctmp,
            );
        }
        if sw && self.elf {
            shrink_rules(o, k2, size, ra, &xs, &vs);
        } else if sw {
            // The warm code: no frame, the return address in x30. The rest: the frame record.
            o.frames.push(ob::OFrame { sym: k2, size: ra * 4, cfi_at: 0, cfi_len: 0, compact: 0x02000000, off: 0 });
            o.frames.push(ob::OFrame { sym: k2, size: size - ra * 4, cfi_at: 0, cfi_len: 0, compact: enc, off: ra * 4 });
        } else if self.elf && leaf {
            leaf_rules(o, k2, size, &xs, &vs, pl, local);
        } else if self.elf {
            frame_rules(o, k2, size, &xs, &vs);
        } else {
            o.frames.push(ob::OFrame { sym: k2, size: size, cfi_at: 0, cfi_len: 0, compact: enc, off: 0 });
        }
        if p.debug {
            dw::rows(o, self.cr.b(), k2, size, pl * 4, &self.rows, body_n, 4);
        }
        return true;
    }

    // The word of `code[from..to]` that loads register `r` (`ldr x`, unsigned offset) last, when no later
    // word writes `r` or x16 (`writes_x16`, which counts `r`'s reads too): a sibling call's callee, which
    // that load can put in x16 itself. NONE else.
    const fn target_load(self: &Self, r: u8, from: usize, to: usize) u32 {
        let mut k = to;
        // Each step looks one word back: at most the block's words.
        while k > from {
            k -= 1;
            let w = self.code[k];
            if (w & 0xFFC0001F) == (0xF9400000 | r as u32) {
                return ast::pick(writes_x16(&self.code, k + 1, to), NONE, k as u32);
            }
            if (w & 0x1F) == r as u32 || (w >> 10 & 0x1F) == r as u32 {
                return NONE;
            }
        }
        return NONE;
    }

    // A naked function: its templates' code alone.
    fn naked(self: &mut Self, s: u32) bool {
        let b = self.cr.b();
        for i in 0..b.insts.len() {
            if b.insts[i].op != O_ASM {
                continue;
            }
            let mut rels = Vector::<asmr::InlRel>::new();
            let mut e = String::new();
            let tpl = String::from_str(self.msg_text(asm_template(b, b.insts[i].c)));
            if !asmr::Asm::inline_a64(&tpl, self.apple, &mut self.code, &mut rels, &mut e) {
                self.cr.err.format_into("inline assembly: {}", e.as_str());
                return false;
            }
            for k in 0..rels.len() {
                let sym = self.cr.obj().sym(&rels[k].name);
                self.rels.push(CRel { at: rels[k].at, kind: rels[k].kind, sym: sym, addend: rels[k].addend });
            }
        }
        let p = unsafe &*self.pkg;
        let ps = p.syms[s as usize];
        let o = self.cr.obj();
        let k2 = o.sym(p.spell(ps.name));
        let sec = place::text_section(o, p, ps, self.cold_text());
        if sec == ob::NOSEC {
            return self.cr.refuse("too many sections");
        }
        let fl = place::func_flags(ps, !self.local, true);
        let at = o.define(k2, sec, 2, self.code.len() as u64 * 4, fl);
        o.put_words(sec, &self.code);
        for q in 0..self.rels.len() {
            let r = self.rels[q];
            o.reloc(sec, r.kind, at as u32 + r.at * 4, r.sym, r.addend);
        }
        return true;
    }

    /// Define package data symbol `s` in the object.
    pub(package) fn data(self: &mut Self, s: u32, local: bool) bool {
        return self.cr.data(unsafe &*self.pkg, s, local, false, a::R_ABS64);
    }
}

// The MOVI (Q and Rd 0) that sets each 8-byte word of a vector to `w`, NONE when none does: a repeated byte
// (MOVI .16B, cmode 1110), bytes each 0 or all ones (MOVI .2D, op 1), a repeated 2- or 4-byte lane of one
// nonzero byte (MOVI .8H, .4S with LSL).
const fn movi_of(w: u64) u32 {
    let lo = w & 0xFF;
    if w == lo * 0x0101010101010101 {
        return 0x0F00E400 | movi_imm(lo);
    }
    let mut m: u64 = 0;
    let mut mask = true;
    for k in 0..8u64 {
        let x = w >> 8 * k & 0xFF;
        mask = mask && (x == 0 || x == 0xFF);
        m |= (x & 1) << k;
    }
    if mask {
        return 0x2F00E400 | movi_imm(m);
    }
    let w32 = w & 0xFFFFFFFF;
    if w == (w32 << 32 | w32) {
        for p in 0..4u64 {
            if (w32 & ~(0xFFu64 << 8 * p)) == 0 {
                return 0x0F000400 | p as u32 * 2 << 12 | movi_imm(w32 >> 8 * p);
            }
        }
    }
    let w16 = w & 0xFFFF;
    if w == w16 * 0x0001000100010001 {
        for p in 0..2u64 {
            if (w16 & ~(0xFFu64 << 8 * p)) == 0 {
                return 0x0F008400 | p as u32 * 2 << 12 | movi_imm(w16 >> 8 * p);
            }
        }
    }
    return NONE;
}

// MOVI's imm8 `k` in its fields: abc (bits 18..16) and defgh (bits 9..5).
const fn movi_imm(k: u64) u32 {
    return (k as u32 >> 5 & 7) << 16 | (k as u32 & 31) << 5;
}

// Whether reduction `c` of a vector of type `vt` into type `ty` has a form in v registers (`Gen::reduce_reg`):
// a vector of 8 or 16 bytes of integer lanes, the result of the lanes' width; an `and`, `or`, `xor`, a
// sum, or a minimum or maximum of lanes below 8 bytes (of 8-byte ones, a sum of two).
const fn reduce_in_reg(c: u8, vt: u8, ty: u8) bool {
    let lt = lane_type(vt);
    if in_vreg(vt) && is_float(lt) && ty == lt && c == core::SIMD_REDUCE_ADD_TREE {
        return type_bytes(vt, 8) / type_bytes(lt, 8) <= 4;
    }
    if !in_vreg(vt) || is_float(lt) || type_bytes(ty, 8) != type_bytes(lt, 8) {
        return false;
    }
    let eb = type_bytes(lt, 8);
    let n = type_bytes(vt, 8) / eb;
    return c == core::SIMD_REDUCE_AND || c == core::SIMD_REDUCE_OR || c == core::SIMD_REDUCE_XOR || (c == core::SIMD_REDUCE_ADD || c == core::SIMD_REDUCE_MIN || c == core::SIMD_REDUCE_MAX) && !(eb == 8 && (c != core::SIMD_REDUCE_ADD || n != 2));
}

// Whether an LDP or STP of two q registers reaches offset `off`: a multiple of 16 within its signed 7-bit
// immediate.
const fn qpair_fits(off: i64) bool {
    return off % 16 == 0 && off >= -1024 && off <= 1008;
}

// Whether an LDP or STP of two x registers reaches offset `off`: a multiple of 8 within its signed 7-bit
// immediate.
const fn xpair_fits(off: i64) bool {
    return off % 8 == 0 && off >= -512 && off <= 504;
}

// Pair `j` of the callee-saved pairs whose lower registers are `xs` then `vs`: its access size and lower
// register.
const fn pair_at(xs: &Vector<u32>, vs: &Vector<u32>, j: u32) (u32, u32) {
    let nx = xs.len() as u32;
    return if j < nx {
        (a::M_X, xs[j as usize])
    } else {
        (a::M_VD, vs[(j - nx) as usize])
    };
}

// Tick thunk `nm` (`place::tick_calls`), global and hidden, in the cold text: under a frame record it saves
// x0..x15 and q0..q31 (640 bytes), calls `callees` in turn, puts the last result in w16 and restores them,
// so its callers lose x16, x17 and x30 alone.
fn tick_thunk(o: &mut ob::Obj, elf: bool, cold: str, nm: str, callees: []str<'static>) {
    let k = o.sym(nm);
    let mut ws = Vector::<u32>::new();
    let mut rl = Vector::<CRel>::new();
    ws.push(a::ldstp(a::M_X, false, 3, a::FP, a::LR, a::SP, -16));
    ws.push(a::mov_sp(a::FP, a::SP));
    ws.push(a::sub_imm(true, a::SP, a::SP, 640));
    for q in 0..8u32 {
        ws.push(a::ldstp(a::M_X, false, 2, 2 * q, 2 * q + 1, a::SP, 16 * q as i32));
    }
    for q in 0..16u32 {
        ws.push(a::ldstp(a::M_VQ, false, 2, 2 * q, 2 * q + 1, a::SP, 128 + 32 * q as i32));
    }
    for c in 0..callees.len() {
        rl.push(CRel { at: ws.len() as u32, kind: a::R_BRANCH26, sym: o.sym(callees[c]), addend: 0 });
        ws.push(a::bl(0));
    }
    ws.push(a::mov_reg(false, a::IP0, 0));
    for q in 0..16u32 {
        ws.push(a::ldstp(a::M_VQ, true, 2, 2 * q, 2 * q + 1, a::SP, 128 + 32 * q as i32));
    }
    for q in 0..8u32 {
        ws.push(a::ldstp(a::M_X, true, 2, 2 * q, 2 * q + 1, a::SP, 16 * q as i32));
    }
    ws.push(a::mov_sp(a::SP, a::FP));
    ws.push(a::ldstp(a::M_X, true, 1, a::FP, a::LR, a::SP, 16));
    ws.push(a::RET);
    let named = o.named(cold, true);
    let sec = ast::pick(named == ob::NOSEC, ob::S_TEXT, named);
    let size = 4 * ws.len() as u32;
    let at = o.define(k, sec, 2, size, ob::SF_FUNC | ob::SF_GLOBAL | ob::SF_HIDDEN);
    o.put_words(sec, &ws);
    for q in 0..rl.len() {
        o.reloc(sec, rl[q].kind, at as u32 + 4 * rl[q].at, rl[q].sym, rl[q].addend);
    }
    if elf {
        let none = Vector::<u32>::new();
        frame_rules(o, k, size, &none, &none);
    } else {
        o.frames.push(ob::OFrame { sym: k, size: size, cfi_at: 0, cfi_len: 0, compact: 0x04000000, off: 0 });
    }
}

// The unwind rules of function `sym` (`size` bytes) for `.eh_frame`. The prologue stores the callee-saved
// pairs whose lower registers are `xs` and `vs` (16 bytes each below x29, the lower register 8 bytes
// higher) and the frame record above them (x29 at CFA - 16, x30 at CFA - 8): its first store moves sp
// past all of them (the CFA is sp + their bytes), the record's store is the last, then `add x29` (the CFA
// is x29 + 16). The common entry's code alignment is 4 bytes and its data alignment -8.
fn frame_rules(o: &mut ob::Obj, sym: u32, size: u32, xs: &Vector<u32>, vs: &Vector<u32>) {
    let c0 = o.cfi.len() as u32;
    let nx = xs.len() as u32;
    let npush = nx + vs.len() as u32;
    o.cfi.push(0x40 | 1);
    o.cfi.push(0x0E);
    ob::uleb(&mut o.cfi, 16 + 16 * npush);
    if npush != 0 {
        o.cfi.push(0x40 | npush as u8);
    }
    o.cfi.push(0x80 | a::FP as u8);
    o.cfi.push(2);
    o.cfi.push(0x80 | a::LR as u8);
    o.cfi.push(1);
    pair_rules(o, xs, vs);
    // DW_CFA_def_cfa x29, 16.
    o.cfi.push(0x40 | 1);
    o.cfi.push(0x0C);
    o.cfi.push(a::FP as u8);
    o.cfi.push(16);
    o.frames.push(ob::OFrame { sym: sym, size: size, cfi_at: c0, cfi_len: o.cfi.len() as u32 - c0, compact: 0 });
}

// The rules of the callee-saved pairs below the frame record (their lower registers `xs` and `vs`): pair q
// stores its lower register at CFA - 24 - 16 q, its upper one 8 bytes below; the DWARF numbers of v0..v31
// are 64..95 (DW_CFA_offset_extended).
fn pair_rules(o: &mut ob::Obj, xs: &Vector<u32>, vs: &Vector<u32>) {
    let nx = xs.len() as u32;
    for k in 0..nx + vs.len() as u32 {
        let lo = if k < nx {
            xs[k as usize]
        } else {
            64 + vs[(k - nx) as usize]
        };
        o.cfi.push(0x05);
        ob::uleb(&mut o.cfi, lo);
        ob::uleb(&mut o.cfi, 3 + 2 * k);
        o.cfi.push(0x05);
        ob::uleb(&mut o.cfi, lo + 1);
        ob::uleb(&mut o.cfi, 4 + 2 * k);
    }
}

// The unwind rules of shrink-wrapped function `sym` (`size` bytes) for `.eh_frame`: the common entry's
// (no frame, the return address in x30) to its framed code's first word `ra`; from there the frame record (CFA
// = x29 + 16, x29 and x30 saved below it) and the callee-saved pairs below it (`pair_rules`).
fn shrink_rules(o: &mut ob::Obj, sym: u32, size: u32, ra: u32, xs: &Vector<u32>, vs: &Vector<u32>) {
    let c0 = o.cfi.len() as u32;
    if ra < 64 {
        o.cfi.push((0x40 | ra) as u8);
    } else {
        // DW_CFA_advance_loc4.
        o.cfi.push(0x04);
        ob::w32(&mut o.cfi, ra);
    }
    // DW_CFA_def_cfa x29, 16; x29 at CFA - 16, x30 at CFA - 8.
    o.cfi.push(0x0C);
    o.cfi.push(a::FP as u8);
    o.cfi.push(16);
    o.cfi.push(0x80 | a::FP as u8);
    o.cfi.push(2);
    o.cfi.push(0x80 | a::LR as u8);
    o.cfi.push(1);
    pair_rules(o, xs, vs);
    o.frames.push(ob::OFrame { sym: sym, size: size, cfi_at: c0, cfi_len: o.cfi.len() as u32 - c0, compact: 0, off: 0 });
}

// The unwind rules of leaf function `sym` (`size` bytes, a prologue of `pl` words) for `.eh_frame`: the
// return address stays in x30; the CFA is sp plus the bytes of the callee-saved pairs whose lower
// registers are `xs` and `vs` (the lower register at the pair's top, its upper one 8 bytes below) after the
// first store, which moves sp past all of them, then plus the `local` bytes the prologue's end has
// allocated.
// Whether a word of `code[from..to]` may write x16: one whose register field at bit 0 or at bit 10 is 16
// (each destination field; a store or a source there counts too, which only keeps the move).
const fn writes_x16(code: &Vector<u32>, from: usize, to: usize) bool {
    for k in from..to {
        let w = code[k];
        if (w & 0x1F) == a::IP0 || (w >> 10 & 0x1F) == a::IP0 {
            return true;
        }
    }
    return false;
}

fn leaf_rules(o: &mut ob::Obj, sym: u32, size: u32, xs: &Vector<u32>, vs: &Vector<u32>, pl: u32, local: u32) {
    let c0 = o.cfi.len() as u32;
    let nx = xs.len() as u32;
    let npush = nx + vs.len() as u32;
    if npush != 0 {
        // The first store moves sp past every pair; the others follow, one word each.
        o.cfi.push(0x40 | 1);
        o.cfi.push(0x0E);
        ob::uleb(&mut o.cfi, 16 * npush);
        if npush > 1 {
            o.cfi.push((0x40 | npush - 1) as u8);
        }
    }
    for k in 0..npush {
        // The pairs' DWARF numbers: x registers as they are, v0..v31 at 64..95.
        let lo = if k < nx {
            xs[k as usize]
        } else {
            64 + vs[(k - nx) as usize]
        };
        o.cfi.push(0x05);
        ob::uleb(&mut o.cfi, lo);
        ob::uleb(&mut o.cfi, 2 * k + 1);
        o.cfi.push(0x05);
        ob::uleb(&mut o.cfi, lo + 1);
        ob::uleb(&mut o.cfi, 2 * k + 2);
    }
    if local != 0 {
        let d = pl - npush;
        if d < 64 {
            o.cfi.push((0x40 | d) as u8);
        } else {
            o.cfi.push(0x02);
            o.cfi.push(d as u8);
        }
        o.cfi.push(0x0E);
        ob::uleb(&mut o.cfi, 16 * npush + local);
    }
    o.frames.push(ob::OFrame { sym: sym, size: size, cfi_at: c0, cfi_len: o.cfi.len() as u32 - c0, compact: 0 });
}

// ---- Vectors ----
//
// A vector lives in its slot. An element-wise operation NEON has runs 16 bytes at a time (8 for a vector
// of 8 bytes) in v30 and v31; any other runs lane by lane on temporaries: an integer lane zero-extended,
// or sign-extended for a signed rule, to 64 bits, a float lane in a v register. Mask results gather one
// bit per lane; a lane that traps sets a failure register tested after the lanes.

// The load kind of a lane of `lt`: a float into a v register; an integer zero-extended, or sign-extended
// (`sg`), to 64 bits; with `raw` any lane's bits into an x register.
const fn lane_ld(lt: u8, sg: bool, raw: bool) u32 {
    let n = type_bytes(lt, 8);
    if is_float(lt) && !raw {
        return mkind(lt, true);
    }
    if n == 8 {
        return a::M_X;
    }
    if sg && n == 1 {
        return a::M_SB;
    }
    if sg && n == 2 {
        return a::M_SH;
    }
    if sg {
        return a::M_SW;
    }
    return size_kind(n);
}

// The store kind of a lane of `lt`: from a v register for a float, else (or with `raw`) the low bytes of
// an x register.
const fn lane_st(lt: u8, raw: bool) u32 {
    if is_float(lt) && !raw {
        return mkind(lt, false);
    }
    return size_kind(type_bytes(lt, 8));
}

// The NEON size field of integer lanes of `eb` bytes.
// The long form `opc` (bits 12 to 15: SMULL 0xC000, SMLAL 0x8000, SMLSL 0xA000) of widening product `t`
// (`O_VMULW`): its operands' lane size, U for unsigned, Q (the `2` form) for their high lanes.
const fn mull_word(t: Inst, opc: u32) u32 {
    return 0x0E200000u32 | opc | a::on((t.aux & MULW_SIGNED) == 0, 1u32 << 29) | a::on(
        (t.aux & MULW_HIGH) != 0,
        1u32 << 30,
    ) | vsize(type_bytes(lane_type(t.ty), 8) / 2) << 22;
}

const fn vsize(eb: u32) u32 {
    return eb.trailing_zeros() as u32;
}

// The NEON instruction (registers 0) of conversion `op` of lanes of `fl` into lanes of `tl`, NONE without
// one: an integer to a float of its width (SCVTF, UCVTF) and back (FCVTZS, FCVTZU: toward zero, saturating,
// NaN to 0, as the scalar conversions), an integer to twice its width (SSHLL, USHLL by 0) or half (XTN), a
// float to twice its width (FCVTL) or half (FCVTN).
const fn neon_conv(op: u8, fl: u8, tl: u8) u32 {
    let fb = type_bytes(fl, 8);
    let tb = type_bytes(tl, 8);
    let fi = !is_float(fl);
    let ti = !is_float(tl);
    if (op == O_SEXT || op == O_ZEXT) && fi && ti && tb == 2 * fb {
        return 0x0F00A400 | a::on(op == O_ZEXT, 1u32 << 29) | fb * 8 << 16;
    }
    if op == O_TRUNC && fi && ti && fb == 2 * tb {
        return a::v2op(false, 0x12, vsize(tb), 0, 0);
    }
    if (op == O_SITOFP || op == O_UITOFP) && fi && !ti && fb == tb {
        return a::v2op(false, 0x1D | a::on(op == O_UITOFP, 0x20), (tb == 8) as u32, 0, 0);
    }
    if (op == O_FPTOSI || op == O_FPTOUI) && !fi && ti && fb == tb {
        return a::v2op(false, 0x1B | a::on(op == O_FPTOUI, 0x20), 2 | (fb == 8) as u32, 0, 0);
    }
    if op == O_FPEXT && fl == T_F32 && tl == T_F64 {
        return a::v2op(false, 0x17, 1, 0, 0);
    }
    if op == O_FPTRUNC && fl == T_F64 && tl == T_F32 {
        return a::v2op(false, 0x16, 1, 0, 0);
    }
    return NONE;
}

// The NEON instruction (8 bytes, registers 0) of element-wise LIR operation `op` on lanes of `lt`, NONE
// without one; `un` set for one operand.
const fn neon_of_op(op: u8, lt: u8, un: &mut bool) u32 {
    let eb = type_bytes(lt, 8);
    let s = vsize(eb);
    let sz = (lt == T_F64) as u32;
    *un = op == O_NOT || op == O_NEG || op == O_FNEG || op == O_FSQRT;
    if op == O_ADD {
        return a::v3op(false, a::V3_ADD, s, 0, 0, 0);
    }
    if op == O_SUB {
        return a::v3op(false, a::V3_SUB, s, 0, 0, 0);
    }
    if op == O_MUL && eb < 8 {
        return a::v3op(false, a::V3_MUL, s, 0, 0, 0);
    }
    if op == O_SHL {
        // USHL: each lane by its amount's low byte.
        return 0x2E204400 | s << 22;
    }
    if op == O_AND {
        return a::v3op(false, a::V3_AND, 0, 0, 0, 0);
    }
    if op == O_OR {
        return a::v3op(false, a::V3_AND, 2, 0, 0, 0);
    }
    if op == O_XOR {
        return a::v3op(false, a::V3_EOR, 0, 0, 0, 0);
    }
    if op == O_NOT {
        return a::v2op(false, a::V2_NOT, 0, 0, 0);
    }
    if op == O_NEG {
        return a::v2op(false, a::V2_NEG, s, 0, 0);
    }
    if op == O_FADD {
        return a::v3op(false, a::V3_FADD, sz, 0, 0, 0);
    }
    if op == O_FSUB {
        return a::v3op(false, a::V3_FSUB, 2 | sz, 0, 0, 0);
    }
    if op == O_FMUL {
        return a::v3op(false, a::V3_FMUL, sz, 0, 0, 0);
    }
    if op == O_FDIV {
        return a::v3op(false, a::V3_FDIV, sz, 0, 0, 0);
    }
    if op == O_FNEG {
        return a::v2op(false, a::V2_FNEG, 2 | sz, 0, 0);
    }
    if op == O_FSQRT {
        return a::v2op(false, a::V2_FSQRT, 2 | sz, 0, 0);
    }
    return NONE;
}

// The NEON compare (as `neon_of_op`) of `O_VCMP` condition `c` on lanes of `lt`, and whether it takes the
// operands swapped (the less-than conditions); `ne` and `une` are `eq`'s and `oeq`'s, NOT after.
const fn neon_cmp(c: u16, lt: u8) (u32, bool) {
    if is_float(lt) {
        let sz = (lt == T_F64) as u32;
        if c == C_OEQ || c == C_UNE {
            return (a::v3op(false, 0x1C, sz, 0, 0, 0), false);
        }
        // FCMGE size 0|sz, FCMGT size 2|sz.
        let size = if c == C_OGE || c == C_OLE {
            sz
        } else {
            2 | sz
        };
        return (a::v3op(false, 0x3C, size, 0, 0, 0), c == C_OLT || c == C_OLE);
    }
    let s = vsize(type_bytes(lt, 8));
    if c == C_EQ || c == C_NE {
        return (a::v3op(false, 0x31, s, 0, 0, 0), false);
    }
    // CMGT 0x06, CMGE 0x07, CMHI 0x26, CMHS 0x27.
    let u = c >= C_ULT;
    let ge = c == C_SGE || c == C_SLE || c == C_UGE || c == C_ULE;
    let op = a::on(u, 0x20) | 0x06 | ge as u32;
    return (a::v3op(false, op, s, 0, 0, 0), c == C_SLT || c == C_SLE || c == C_ULT || c == C_ULE);
}

// The NEON instruction (as `neon_of_op`) of lane rule `c` (a `SIMD_*` code) on lanes of `lt`, signed `sg`,
// a float min or max as C's (`num`: VOP_NUM); `un` set for one operand, `fma` for an accumulation into
// operand 2.
const fn neon_of_simd(c: u8, lt: u8, sg: bool, num: bool, un: &mut bool, fma: &mut bool) u32 {
    let eb = type_bytes(lt, 8);
    let s = vsize(eb);
    let sz = (lt == T_F64) as u32;
    *un = false;
    *fma = false;
    if is_float(lt) {
        // min and max keep a signaling NaN's bits, which the vector instructions quiet: lanes; C's (`num`)
        // are the instructions, as the scalar call.
        if num && (c == core::SIMD_MIN || c == core::SIMD_MAX) {
            return a::v3op(false, a::V3_FMAXNM, (c == core::SIMD_MIN) as u32 * 2 | sz, 0, 0, 0);
        }
        if c == core::SIMD_FMA {
            *fma = true;
            return a::v3op(false, a::V3_FMLA, sz, 0, 0, 0);
        }
        *un = true;
        if c == core::SIMD_ABS {
            return a::v2op(false, a::V2_FABS, 2 | sz, 0, 0);
        }
        if c == core::SIMD_SQRT {
            return a::v2op(false, a::V2_FSQRT, 2 | sz, 0, 0);
        }
        if c == core::SIMD_CEIL {
            return a::v2op(false, a::V2_FRINTP, 2 | sz, 0, 0);
        }
        if c == core::SIMD_FLOOR {
            return a::v2op(false, a::V2_FRINTM, sz, 0, 0);
        }
        if c == core::SIMD_TRUNC {
            return a::v2op(false, a::V2_FRINTZ, 2 | sz, 0, 0);
        }
        if c == core::SIMD_ROUND_EVEN {
            // C's `round` (`num`): halfway away from zero.
            return a::v2op(false, ast::pick(num, a::V2_FRINTA, a::V2_FRINTN), sz, 0, 0);
        }
        return NONE;
    }
    if c == core::SIMD_WRAP_ADD {
        return a::v3op(false, a::V3_ADD, s, 0, 0, 0);
    }
    if c == core::SIMD_WRAP_SUB {
        return a::v3op(false, a::V3_SUB, s, 0, 0, 0);
    }
    if c == core::SIMD_WRAP_MUL && eb < 8 {
        return a::v3op(false, a::V3_MUL, s, 0, 0, 0);
    }
    if (c == core::SIMD_SAT_ADD || c == core::SIMD_SAT_SUB) && eb < 8 {
        // UQADD, SQADD, UQSUB or SQSUB.
        let opc: u32 = ast::pick(c == core::SIMD_SAT_ADD, 0x01, 0x05);
        return a::v3(false, !sg, s, opc, 0, 0, 0);
    }
    if c == core::SIMD_MIN && eb < 8 {
        return a::v3op(false, ast::pick(sg, a::V3_SMIN, a::V3_UMIN), s, 0, 0, 0);
    }
    if c == core::SIMD_MAX && eb < 8 {
        return a::v3op(false, ast::pick(sg, a::V3_SMAX, a::V3_UMAX), s, 0, 0, 0);
    }
    *un = true;
    if c == core::SIMD_WRAP_NEG {
        return a::v2op(false, a::V2_NEG, s, 0, 0);
    }
    if c == core::SIMD_WRAP_ABS && sg {
        return a::v2op(false, a::V2_ABS, s, 0, 0);
    }
    if c == core::SIMD_POPCNT && eb == 1 {
        return a::v2op(false, a::V2_CNT, 0, 0, 0);
    }
    return NONE;
}

// Whether the lanes of `eb` bytes of bit operation `c` (`SIMD_POPCNT`, `SIMD_CLZ`, `SIMD_BSWAP`) compute
// in v registers (`target::table::Isa.vector_bits`): CNT and UADDLP, CLZ below 8 bytes, REV16, REV32 and
// REV64.
const fn bits_in_reg(c: u8, eb: u32) bool {
    return c == core::SIMD_POPCNT || c == core::SIMD_CLZ && eb < 8 || c == core::SIMD_BSWAP && eb > 1;
}

extend Gen {
    // Vector value `v`'s lane `k` of `eb` bytes: its base register and offset.
    fn lane(self: &mut Self, v: Value, k: u32, eb: u32) (u32, i64) {
        let (b, o) = self.mloc(v);
        return (b, o + (k * eb) as i64);
    }

    // Load lane `k` of vector `v` (lanes of `lt`) into `r` (`lane_ld`'s kinds).
    fn ld_lane(self: &mut Self, r: u8, v: Value, k: u32, lt: u8, sg: bool, raw: bool) {
        let (b, o) = self.lane(v, k, type_bytes(lt, 8));
        self.mem(lane_ld(lt, sg, raw), true, r, b, o);
    }

    // Store `r` as lane `k` (lanes of `lt`) of the vector in the slot at sp + `d`.
    fn st_lane(self: &mut Self, r: u8, d: i64, k: u32, lt: u8, raw: bool) {
        self.mem(lane_st(lt, raw), false, r, a::SP, d + (k * type_bytes(lt, 8)) as i64);
    }

    // NEON instruction `w` (8 bytes, registers 0) over the `nb` bytes (8, or a multiple of 16) of vectors `x`
    // and `y` (VNONE for one operand) into the slot at sp + `d`; with `acc` (not VNONE) the result
    // accumulates into vector `acc`'s lanes.
    fn neon(self: &mut Self, w: u32, d: i64, x: Value, y: Value, acc: Value, nb: u32) {
        let q = nb >= 16;
        let step: u32 = ast::pick(q, 16, 8);
        let m = ast::pick(q, a::M_VQ, a::M_VD);
        let wq = w | a::on(q, 1u32 << 30);
        let r30 = V0 + 30;
        let r31 = V0 + 31;
        let rc = if acc != VNONE {
            self.tmp(true)
        } else {
            r30
        };
        let mut at: u32 = 0;
        while at < nb {
            let (bx, ox) = self.lane(x, at, 1);
            self.mem(m, true, r30, bx, ox);
            if y != VNONE {
                let (by, oy) = self.lane(y, at, 1);
                self.mem(m, true, r31, by, oy);
            }
            if acc != VNONE {
                let (ba, oa) = self.lane(acc, at, 1);
                self.mem(m, true, rc, ba, oa);
            }
            let rm: u32 = if y != VNONE {
                31u32 << 16
            } else {
                0u32
            };
            self.emit(wq | (rc - V0) as u32 | 30u32 << 5 | rm);
            self.mem(m, false, rc, a::SP, d + at as i64);
            at += step;
        }
    }

    // NEON instruction `w` of vector `x` and register v`m` into vector `i`'s register.
    fn neon_reg_m(self: &mut Self, w: u32, i: u32, x: Value, m: u32, nb: u32) {
        let rx = self.vec_use(x, V0 + 30);
        let rd = self.def_step(i);
        self.emit(w | a::on(nb == 16, 1u32 << 30) | (rd - V0) as u32 | (rx - V0) as u32 << 5 | m << 16);
    }

    // Neon instruction `w` (its register fields 0) of one register's width (`nb`, 8 or 16 bytes) on `x`
    // and `y` (VNONE: none), accumulating into a copy of `acc` (VNONE: none), into a register that holds
    // result `i`.
    fn neon_reg(self: &mut Self, w: u32, i: u32, x: Value, y: Value, acc: Value, nb: u32) {
        let wq = w | a::on(nb == 16, 1u32 << 30);
        let rx = self.vec_use(x, V0 + 30);
        let ry = if y != VNONE {
            self.vec_use(y, V0 + 31)
        } else {
            0u8
        };
        // A result written over no operand may take a back edge's parameter register (`def_step`).
        let rd = if acc == VNONE {
            self.def_step(i)
        } else {
            self.vec_def(i)
        };
        if acc != VNONE {
            // The accumulator's copy, which the instruction updates.
            let xa = self.cr.vx(acc);
            let ra = self.cr.va[xa as usize].reg;
            if ra != NOREG {
                self.emit(a::vmov(nb == 16, rd - V0, ra - V0));
            } else {
                let (base, off) = self.mloc(acc);
                self.mem(mkind(self.cr.vt(acc), true), true, rd, base, off);
            }
        }
        let rm: u32 = if y != VNONE {
            (ry - V0) as u32 << 16
        } else {
            0u32
        };
        self.emit(wq | (rd - V0) as u32 | (rx - V0) as u32 << 5 | rm);
    }

    // Lane-wise comparison `t` into mask `i`: one NEON compare (`neon_cmp`), then NOT for `ne` and `une`; a
    // vector outside a v register compares each lane, CSETM giving its mask.
    fn vcmp(self: &mut Self, i: u32, t: Inst) {
        let vt = self.cr.vt(t.a);
        let lt = lane_type(vt);
        let nb = type_bytes(vt, 8);
        if in_vreg(vt) {
            let (w, swap) = neon_cmp(t.aux, lt);
            if swap {
                self.neon_reg(w, i, t.b, t.a, VNONE, nb);
            } else {
                self.neon_reg(w, i, t.a, t.b, VNONE, nb);
            }
            if t.aux == C_NE || t.aux == C_UNE {
                let rd = self.cr.va[self.cr.vx(i) as usize].reg;
                self.emit(a::v2op(nb == 16, a::V2_NOT, 0, rd - V0, rd - V0));
            }
            return;
        }
        self.sync(t.a);
        self.sync(t.b);
        let d = self.cr.mdef(i);
        let ml = lane_type(mask_type(vt));
        let x = self.tmp(false);
        if is_float(lt) {
            let dd = lt == T_F64;
            let fa = self.tmp(true);
            let fb = self.tmp(true);
            let mut c2: u32 = NONE;
            let cond = fcond(t.aux, &mut c2);
            for k in 0..lanes(vt) {
                self.ld_lane(fa, t.a, k, lt, false, false);
                self.ld_lane(fb, t.b, k, lt, false, false);
                self.emit(a::fcmp(dd, fa - V0, fb - V0));
                self.emit(a::csel(true, 1, 0, x, a::ZR, a::ZR, a::invert(cond)));
                self.st_lane(x, d, k, ml, false);
            }
            return;
        }
        let y = self.tmp(false);
        let sg = signed_cond(t.aux);
        for k in 0..lanes(vt) {
            self.ld_lane(x, t.a, k, lt, sg, false);
            self.ld_lane(y, t.b, k, lt, sg, false);
            self.emit(a::addsub_reg(true, 1, true, a::ZR, x, y, 0, 0));
            self.emit(a::csel(true, 1, 0, x, a::ZR, a::ZR, a::invert(icond(t.aux))));
            self.st_lane(x, d, k, ml, false);
        }
    }

    // Vector constant `t` into a v register for `i`: by one MOVI when a byte repeats, every byte is 0 or all
    // ones, or each 2- or 4-byte lane holds one byte (`movi_of`); by DUP of the narrowest element that
    // repeats through ip0 when one word repeats; else 16 bytes by ADRP and LDR of read-only data
    // (`const_sym`), as clang's constant pool, and 8 through ip0 and FMOV.
    fn wconst_reg(self: &mut Self, i: u32, t: Inst) {
        let b = self.cr.b();
        let q = type_bytes(t.ty, 8) == 16;
        let w0 = b.words[t.a as usize];
        let w1 = if q {
            b.words[t.a as usize + 1]
        } else {
            w0
        };
        let rd = self.vec_def(i) - V0;
        let mv = if w0 == w1 {
            movi_of(w0)
        } else {
            NONE
        };
        if mv != NONE {
            self.emit(mv | a::on(q, 1u32 << 30) | rd as u32);
            return;
        }
        // The narrowest element that repeats through the words: DUP Vd.8H, 4S or 2D (2S, 4H of 8 bytes).
        let e: u32 = if w0 != w1 || w0 >> 32 != (w0 & 0xFFFFFFFF) {
            8
        } else if (w0 >> 16 & 0xFFFF) != (w0 & 0xFFFF) {
            4
        } else {
            2
        };
        if w0 == w1 && (q || e < 8) {
            // A 32-bit move builds the low 4 bytes; DUP reads the element's bytes alone.
            self.mov_imm(a::IP0 as u8, w0 & ast::pick(e == 2, 0xFFFF, u64::MAX), e == 8);
            self.emit(0x0E000C00 | a::on(q, 1u32 << 30) | e << 16 | a::IP0 << 5 | rd as u32);
            return;
        }
        if q {
            let k = self.const_sym(w0, w1);
            self.reloc(a::R_PAGE21, k, 0);
            self.emit(a::adr(true, a::IP1, 0));
            self.reloc(a::R_PAGEOFF12, k, 0);
            self.emit(a::ldst_uimm(a::M_VQ, true, rd, a::IP1, 0));
            return;
        }
        self.mov_imm(a::IP0 as u8, w0, true);
        self.emit(a::fmov_gv(true, true, rd, a::IP0 as u8));
    }

    // Whether `vop` `t` is a `shuffle` of two or three vectors of its own type of 8 or 16 bytes by a constant
    // index list (`tbl_lanes`).
    const fn tbl_shuffle(self: &Self, t: Inst) bool {
        if t.op != O_VOP || (t.aux & VOP_CODE) as u32 != core::OP_SIMD + core::SIMD_SHUFFLE as u32 || t.b < 2 || t.b > 3 || t.c == VNONE || !in_vreg(
            t.ty,
        ) {
            return false;
        }
        let b = self.cr.b();
        let nb = type_bytes(t.ty, 8);
        if nb != 8 && nb != 16 || b.pool[t.c as usize] != lanes(t.ty) {
            return false;
        }
        for o in 0..t.b {
            if self.cr.vt(b.pool[(t.a + o) as usize]) != t.ty {
                return false;
            }
        }
        return true;
    }

    // Whether `vop` `t` is a `swizzle_or_zero` of a vector of 8 or 16 bytes by run-time byte indices of its
    // type: TBL of the vector as a one-register table.
    const fn tbl_swizzle(self: &Self, t: Inst) bool {
        let b = self.cr.b();
        let nb = type_bytes(t.ty, 8);
        return t.op == O_VOP && (t.aux & VOP_CODE) as u32 == core::OP_SIMD + core::SIMD_SWIZZLE_ZERO as u32 && t.b == 2 && t.c == VNONE && lane_type(
            t.ty,
        ) == T_I8 && (nb == 8 || nb == 16) && in_vreg(t.ty) && self.cr.vt(b.pool[t.a as usize]) == t.ty && self.cr.vt(
            b.pool[(t.a + 1) as usize],
        ) == t.ty;
    }

    // Vector `v` in a register: a load folded into its reader (`lv::FOLD_LD3`) loads into `scratch`.
    fn operand_in(self: &mut Self, v: Value, scratch: u8) u8 {
        if (v & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[v as usize] && self.cr.b().insts[v as usize].op == O_LOAD {
            let l = self.cr.b().insts[v as usize];
            let (base, off) = self.addr(l.a, l.c as i32);
            self.mem(mkind(l.ty, true), true, scratch, base, off);
            return scratch;
        }
        return self.vec_use(v, scratch);
    }

    // Whether vector register `r` may take a part of `ld3`'s group: scratch v30 and v31, or an allocatable
    // one the instruction does not use whose value, if any, may move to its home.
    const fn ld3_free(self: &Self, r: u8) bool {
        if r == V0 + 30 || r == V0 + 31 {
            return true;
        }
        let x = self.cr.owner[r as usize];
        return (valloc() & ~(self.cr.lock | self.cr.tmps | self.cr.fixed_busy) & bit(r)) != 0 && (x == NONE || self.cr.va[x as usize].home != H_FIXED);
    }

    // Shuffle `i` (`t`) of a group of three (`lv::Live::ld3_field`): LD3 of the group into v29 to v31, or
    // v30, v31, v0 (a list wraps past v31), then its field into the result; with neither free, `tbl_lanes`
    // (its folded loads loaded one at a time). The shuffle reads the memory: no write since the loads.
    fn ld3(self: &mut Self, i: u32, t: Inst) {
        let f = self.cr.lv.ld3_field(self.cr.b(), i);
        let lo = if self.ld3_free(V0 + 29) {
            29u32
        } else if self.ld3_free(V0) {
            30u32
        } else {
            NONE
        };
        let b = self.cr.b();
        if lo == NONE {
            let ops: [Value; 4] = [b.pool[t.a as usize], b.pool[(t.a + 1) as usize], b.pool[(t.a + 2) as usize], VNONE];
            self.tbl_lanes(i, t, &ops);
            return;
        }
        let other = ast::pick(lo == 29, V0 + 29, V0);
        self.evict(other);
        self.cr.tmps |= bit(other);
        let l0 = b.insts[b.pool[t.a as usize] as usize];
        let (base, off) = self.addr(l0.a, l0.c as i32);
        let rp = if base == a::SP || base == a::FP || off != 0 {
            self.add_off(a::IP1 as u8, base, off);
            a::IP1
        } else {
            base
        };
        let nb = type_bytes(t.ty, 8);
        let q = nb == 16;
        let size = (nb / lanes(t.ty)).trailing_zeros() as u32;
        self.emit(0x0C404000 | a::on(q, 1u32 << 30) | size << 10 | rp << 5 | lo);
        let rd = (self.def_step(i) - V0) as u32;
        let rf = (lo + f) % 32;
        if rd != rf {
            self.emit(0x0EA01C00 | a::on(q, 1u32 << 30) | rf << 16 | rf << 5 | rd);
        }
    }

    // Shuffle `t` of vectors `ops` into vector `i` (`tbl_shuffle`): per operand a table of the bytes it gives,
    // 0xFF where another gives them, into v30; TBL of the first, TBX of each other into a temporary (no
    // operand's register), which then moves into the result.
    fn tbl_lanes(self: &mut Self, i: u32, t: Inst, ops: &[Value; 4]) {
        let nb = type_bytes(t.ty, 8);
        let q = nb == 16;
        let n = lanes(t.ty);
        let eb = nb / n;
        let acc = self.tmp(true) - V0;
        for o in 0..t.b {
            let mut w: [u64; 2] = [0, 0];
            for m in 0..n {
                let j = self.cr.b().pool[(t.c + 1 + m) as usize];
                for y in 0..eb {
                    let byte = if j / n == o {
                        (j % n * eb + y) as u64
                    } else {
                        0xFF
                    };
                    let at = m * eb + y;
                    w[(at / 8) as usize] = w[(at / 8) as usize] | byte << (at % 8 * 8) as u64;
                }
            }
            let ro = self.operand_in(ops[o as usize], V0 + 31) - V0;
            if q {
                let k = self.const_sym(w[0], w[1]);
                self.reloc(a::R_PAGE21, k, 0);
                self.emit(a::adr(true, a::IP1, 0));
                self.reloc(a::R_PAGEOFF12, k, 0);
                self.emit(a::ldst_uimm(a::M_VQ, true, 30, a::IP1, 0));
            } else {
                self.mov_imm(a::IP0 as u8, w[0], true);
                self.emit(a::fmov_gv(true, true, 30, a::IP0 as u8));
            }
            // TBL (TBX past the first) of a one-register table: an index past it gives 0 (keeps the lane).
            self.emit(
                0x0E000000 | a::on(q, 1u32 << 30) | 30u32 << 16 | a::on(o != 0, 1u32 << 12) | ro as u32 << 5 | acc as u32,
            );
        }
        let rd = (self.def_step(i) - V0) as u32;
        self.emit(0x0EA01C00 | a::on(q, 1u32 << 30) | acc as u32 << 16 | acc as u32 << 5 | rd);
    }

    // The local read-only symbol of the object holding words `w0` and `w1` (little-endian), 16-byte aligned:
    // one per contents in a body (`kcon`).
    fn const_sym(self: &mut Self, w0: u64, w1: u64) u32 {
        for q in 0..self.kcon.len() {
            let (x0, x1, k) = self.kcon[q];
            if x0 == w0 && x1 == w1 {
                return k;
            }
        }
        let mut bs: [u8; 16] = [0; 16];
        for k in 0..8u64 {
            bs[k as usize] = (w0 >> 8 * k) as u8;
            bs[8 + k as usize] = (w1 >> 8 * k) as u8;
        }
        let o = self.cr.obj();
        let nm = format("__sc_k.{}", o.syms.len());
        let k = o.sym(&nm);
        let at = o.define(k, ob::S_RODATA, 4, 16, 0);
        o.put(ob::S_RODATA, bs[0..16]);
        o.pad_to(ob::S_RODATA, at + 16);
        self.kcon.push((w0, w1, k));
        return k;
    }

    // The even lanes of `t.a ++ t.b` into vector `i`: UZP1 (the odd ones, `aux` 1: UZP2); a vector outside a v
    // register moves each lane.
    fn vunzip(self: &mut Self, i: u32, t: Inst) {
        let nb = type_bytes(t.ty, 8);
        let lt = lane_type(t.ty);
        if in_vreg(t.ty) {
            self.neon_reg(0x0E001800 | t.aux as u32 << 14 | vsize(type_bytes(lt, 8)) << 22, i, t.a, t.b, VNONE, nb);
            return;
        }
        self.sync(t.a);
        self.sync(t.b);
        let d = self.cr.mdef(i);
        let n = lanes(t.ty);
        let x = self.tmp(false);
        for k in 0..n {
            let j = 2 * k + t.aux as u32;
            if j < n {
                self.ld_lane(x, t.a, j, lt, false, true);
            } else {
                self.ld_lane(x, t.b, j - n, lt, false, true);
            }
            self.st_lane(x, d, k, lt, true);
        }
    }

    // Widening product `t` (`O_VMULW`, a register's) into `i`: SMULL or UMULL of the operands' low lanes, the
    // `2` form of their high ones (`MULW_HIGH`).
    fn vmulw(self: &mut Self, i: u32, t: Inst) {
        assert(in_vreg(t.ty), "a64gen: a widening product wider than a register (lir::wide splits it)");
        let rn = self.vec_use(t.a, V0 + 30);
        let rm = self.vec_use(t.b, V0 + 31);
        let rd = self.vec_def(i);
        self.emit(mull_word(t, 0xC000) | (rm - V0) as u32 << 16 | (rn - V0) as u32 << 5 | (rd - V0) as u32);
    }

    // Widening sum `t` (`O_VSUMW`) into vector `i`: UADDLP of the narrow lanes until twice as wide as the
    // accumulator's halves, then UADALP over the accumulator, or one more UADDLP into the result when the
    // accumulator is zero (`zero_vec`, which the sum does not read); a vector outside a v register sums
    // each lane.
    fn vsumw(self: &mut Self, i: u32, t: Inst) {
        let nt = self.cr.vt(t.b);
        let nb = type_bytes(t.ty, 8);
        let lt = lane_type(t.ty);
        let ab = type_bytes(lt, 8);
        let mut eb = type_bytes(lane_type(nt), 8);
        let zero = zero_vec(self.cr.b(), t.a);
        if in_vreg(t.ty) {
            let q = a::on(nb == 16, 1u32 << 30);
            let mut rn = self.vec_use(t.b, V0 + 31);
            // Each step doubles the lanes' width.
            while 2 * eb < ab {
                self.emit(0x2E202800u32 | q | vsize(eb) << 22 | (rn - V0) as u32 << 5 | 31);
                rn = V0 + 31;
                eb *= 2;
            }
            if zero {
                let rd = self.vec_def(i);
                self.emit(0x2E202800u32 | q | vsize(eb) << 22 | (rn - V0) as u32 << 5 | (rd - V0) as u32);
                return;
            }
            self.accumulate(0x2E206800u32 | q | vsize(eb) << 22, i, t.a, rn, NOREG);
            return;
        }
        if !zero {
            self.sync(t.a);
        }
        self.sync(t.b);
        let d = self.cr.mdef(i);
        let n = lanes(t.ty);
        let g = lanes(nt) / n;
        let x = self.tmp(false);
        let y = self.tmp(false);
        for k in 0..n {
            if zero {
                self.mov_imm(x, 0, true);
            } else {
                self.ld_lane(x, t.a, k, lt, false, true);
            }
            for j in 0..g {
                self.ld_lane(y, t.b, k * g + j, lane_type(nt), false, false);
                self.emit(a::addsub_reg(true, 0, false, x, x, y, 0, 0));
            }
            self.st_lane(x, d, k, lt, true);
        }
    }

    // Whether `O_VDOT` `t` sums bytes' products into 4-byte lanes of a vector in a v register where the
    // processor has FEAT_DotProd (`Cpu.vec_dot`), which `vdot` computes there.
    const fn dot_reg(self: &Self, t: Inst) bool {
        let sh = ast::pick((t.aux & DOT_SIGNED) != 0, 8u32, 0u32);
        return t.op == O_VDOT && in_vreg(t.ty) && type_bytes(lane_type(t.ty), 8) == 4 && type_bytes(
            lane_type(self.cr.vt(t.b)),
            8,
        ) == 1 && (self.cpu().vec_dot >> sh & 1) != 0;
    }

    // Dot product `t` (`O_VDOT`) into vector `i`: SDOT or UDOT over the accumulator (`dot_reg`); else each
    // lane's products, extended by their signedness.
    fn vdot(self: &mut Self, i: u32, t: Inst) {
        let nt = self.cr.vt(t.b);
        let sg = (t.aux & DOT_SIGNED) != 0;
        if self.dot_reg(t) {
            let q = a::on(type_bytes(t.ty, 8) == 16, 1u32 << 30);
            let rn = self.vec_use(t.b, V0 + 30);
            let rm = self.vec_use(t.c, V0 + 31);
            self.accumulate(0x0E809400u32 | q | a::on(!sg, 1u32 << 29), i, t.a, rn, rm);
            return;
        }
        self.sync(t.a);
        self.sync(t.b);
        self.sync(t.c);
        let d = self.cr.mdef(i);
        let lt = lane_type(t.ty);
        let n = lanes(t.ty);
        let g = lanes(nt) / n;
        let x = self.tmp(false);
        let y = self.tmp(false);
        let z = self.tmp(false);
        for k in 0..n {
            self.ld_lane(x, t.a, k, lt, false, true);
            for j in 0..g {
                self.ld_lane(y, t.b, k * g + j, lane_type(nt), sg, false);
                self.ld_lane(z, t.c, k * g + j, lane_type(nt), sg, false);
                self.emit(a::madd(true, false, x, y, z, x));
            }
            self.st_lane(x, d, k, lt, true);
        }
    }

    // Lane interleave `t` (`O_VZIPLO`, `O_VZIPHI`) into vector `i`: ZIP1 or ZIP2; a vector outside a v
    // register moves each lane.
    fn vzip(self: &mut Self, i: u32, t: Inst) {
        let nb = type_bytes(t.ty, 8);
        let lt = lane_type(t.ty);
        if in_vreg(t.ty) {
            let w = ast::pick(t.op == O_VZIPLO, 0x0E003800u32, 0x0E007800u32);
            self.neon_reg(w | vsize(type_bytes(lt, 8)) << 22, i, t.a, t.b, VNONE, nb);
            return;
        }
        self.sync(t.a);
        self.sync(t.b);
        let d = self.cr.mdef(i);
        let n = lanes(t.ty);
        let h = if t.op == O_VZIPHI {
            n / 2
        } else {
            0
        };
        let x = self.tmp(false);
        for k in 0..n / 2 {
            self.ld_lane(x, t.a, h + k, lt, false, true);
            self.st_lane(x, d, 2 * k, lt, true);
            self.ld_lane(x, t.b, h + k, lt, false, true);
            self.st_lane(x, d, 2 * k + 1, lt, true);
        }
    }

    // Whether vector `v` holds zeros in every lane: a wide constant of zero words, or the splat of a
    // constant of zero bits.
    const fn zero_lanes(self: &Self, v: Value) bool {
        if (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
            return false;
        }
        let b = self.cr.b();
        let t = b.insts[v as usize];
        if t.op == O_SPLAT && (t.a & (VPARAM | VFLAG)) == 0 {
            let x = b.insts[t.a as usize];
            return (x.op == O_ICONST || x.op == O_FCONST) && x.a == 0 && x.b == 0;
        }
        if t.op != O_WCONST {
            return false;
        }
        for q in 0..t.b {
            if b.words[(t.a + q) as usize] != 0 {
                return false;
            }
        }
        return true;
    }

    // Lane access `t` (`O_VEXTRACT`, `O_VINSERT`, lane `t.aux`) into `i`: DUP (a float) or UMOV (an
    // integer) of the lane, or INS of the scalar into the vector's register when it dies here, else into a
    // copy (FMOV of the scalar alone for lane 0 of a vector of zeros); a vector outside a v register
    // loads the lane, or copies its bytes and stores the lane.
    fn vlane(self: &mut Self, i: u32, t: Inst) {
        let k = t.aux as u32;
        if t.op == O_VEXTRACT {
            let eb = type_bytes(t.ty, 8);
            if in_vreg(self.cr.vt(t.a)) {
                let rv = self.vec_use(t.a, V0 + 31) as u32 - V0 as u32;
                if is_float(t.ty) && k == 0 {
                    // Lane 0 of a float vector is its register's scalar view.
                    let _ = self.def_from(i, t.a, (rv + V0 as u32) as u8);
                    return;
                }
                let rd = self.def(i) as u32;
                // imm5: the index above the lane size's bit.
                let imm5 = (k << 1 | 1) << eb.trailing_zeros() as u32;
                if is_float(t.ty) {
                    self.emit(0x5E000400 | imm5 << 16 | rv << 5 | rd - V0 as u32);
                } else {
                    self.emit(0x0E003C00 | a::on(eb == 8, 1u32 << 30) | imm5 << 16 | rv << 5 | rd);
                }
                return;
            }
            let rd = self.def(i);
            self.ld_lane(rd, t.a, k, t.ty, false, false);
            return;
        }
        let lt = lane_type(t.ty);
        let eb = type_bytes(lt, 8);
        let nb = type_bytes(t.ty, 8);
        if !in_vreg(t.ty) {
            let (sb, so) = self.mloc(t.a);
            let rs = self.reg(t.b);
            let d = self.cr.mdef(i);
            self.copy_mem(a::SP, d, sb, so, nb);
            self.st_lane(rs, d, k, lt, false);
            return;
        }
        if k == 0 && eb >= 4 && self.zero_lanes(t.a) {
            // Into a vector of zeros: FMOV of the scalar (from its v or general register) clears the
            // lanes above it.
            let rs = self.reg(t.b) as u32;
            let rd = self.vec_def(i) as u32 - V0 as u32;
            if is_float(lt) {
                self.emit(ast::pick(eb == 8, 0x1E604000u32, 0x1E204000) | rs - V0 as u32 << 5 | rd);
            } else {
                self.emit(ast::pick(eb == 8, 0x9E670000u32, 0x1E270000) | rs << 5 | rd);
            }
            return;
        }
        let mut rs = self.reg(t.b) as u32;
        let ra = self.vec_use(t.a, V0 + 30);
        // A vector that dies here takes the lane in place.
        let rd = if self.takes(i, t.a, ra) {
            ra
        } else {
            self.vec_def(i)
        };
        if is_float(lt) && rs == rd as u32 {
            // The scalar shares the result's register: kept in v31 across the vector's copy.
            self.emit(a::vmov(true, 31, rd - V0));
            rs = V0 as u32 + 31;
        }
        if ra != rd {
            self.emit(a::vmov(nb == 16, rd - V0, ra - V0));
        }
        let imm5 = (k << 1 | 1) << eb.trailing_zeros() as u32;
        if is_float(lt) {
            // INS Vd.T[k], Vn.T[0].
            self.emit(0x6E000400 | imm5 << 16 | rs - V0 as u32 << 5 | (rd - V0) as u32);
        } else {
            // INS Vd.T[k], Wn or Xn.
            self.emit(0x4E001C00 | imm5 << 16 | rs << 5 | (rd - V0) as u32);
        }
    }

    // Lane select `t` into vector `i`: BSL over a copy of the mask; a vector outside a v register selects
    // each lane's bits.
    fn vsel(self: &mut Self, i: u32, t: Inst) {
        let nb = type_bytes(t.ty, 8);
        let sz = type_bytes(lane_type(t.ty), 8).trailing_zeros() as u32;
        let folded = (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize];
        if folded || in_vreg(t.ty) && self.holds_pred(t.a, sz) {
            // The lanes p0 holds since a masked access of the block (`masked_pred`; for a folded lane
            // comparison, `lv::Live::pred_sels`, made again after a call): SVE's SEL.
            if folded && !self.holds_pred(t.a, sz) {
                let c = self.cr.b().insts[t.a as usize];
                self.set_pred(c.aux, c.a, c.b, sz, lanes(t.ty));
            }
            let rn = self.vec_use(t.b, V0 + 30) as u32 - V0 as u32;
            let rm = self.vec_use(t.c, V0 + 31) as u32 - V0 as u32;
            let rd = self.def_step(i) as u32 - V0 as u32;
            self.emit(a::sve_sel(sz, rd, 0, rn, rm));
            return;
        }
        if in_vreg(t.ty) {
            self.neon_reg(a::v3op(false, a::V3_EOR, 1, 0, 0, 0), i, t.b, t.c, t.a, nb);
            return;
        }
        self.sync(t.a);
        self.sync(t.b);
        self.sync(t.c);
        let d = self.cr.mdef(i);
        let lt = lane_type(t.ty);
        let m = self.tmp(false);
        let x = self.tmp(false);
        let y = self.tmp(false);
        for k in 0..lanes(t.ty) {
            self.ld_lane(m, t.a, k, lt, false, true);
            self.ld_lane(x, t.b, k, lt, false, true);
            self.ld_lane(y, t.c, k, lt, false, true);
            self.emit(a::logic_reg(true, 0, false, x, x, m, 0, 0));
            self.emit(a::logic_reg(true, 0, true, y, y, m, 0, 0));
            self.emit(a::logic_reg(true, 1, false, x, x, y, 0, 0));
            self.st_lane(x, d, k, lt, true);
        }
    }

    // A binary16 conversion (`O_HTOF`, `O_FTOH`): the encoding in the low 16 bits of a v register, which
    // FMOV moves to and from a general register's low 32 bits, and FCVT widens or rounds.
    // In binary16 form (`hform`), the encoding stays in the H register: a move alone.
    fn half_conv(self: &mut Self, i: u32, t: Inst) {
        let h = self.hform[i as usize];
        if t.op == O_HTOF {
            let ra = self.reg(t.a) as u32;
            let rd = self.def(i) as u32 - V0 as u32;
            self.emit(a::fmov_gv(false, true, rd, ra));
            if !h {
                self.emit(a::fcvt_h(true, rd, rd));
            }
            return;
        }
        let ra = self.reg(t.a) as u32 - V0 as u32;
        let rd = self.def(i) as u32;
        if h {
            self.emit(a::fmov_gv(false, false, rd, ra));
            return;
        }
        let s = 31u32;
        self.emit(a::fcvt_h(false, s, ra));
        self.emit(a::fmov_gv(false, false, rd, s));
    }

    // `dup` of scalar `t.a` into every lane of vector `i`: from a general register, or lane 0 of a float's v
    // register; a vector wider than a v register stores each lane.
    fn splat(self: &mut Self, i: u32, t: Inst) {
        let lt = lane_type(t.ty);
        let eb = type_bytes(lt, 8);
        if !in_vreg(t.ty) {
            let r = self.reg(t.a);
            let d = self.cr.mdef(i);
            for k in 0..lanes(t.ty) {
                self.st_lane(r, d, k, lt, false);
            }
            return;
        }
        if (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] {
            // A lane of a vector in a register (`lv::FOLD_LANE`): DUP (element), imm5 the lane size's bit
            // and the index above it.
            let x = self.cr.b().insts[t.a as usize];
            let rv = self.vec_use(x.a, V0 + 30);
            let rd = self.vec_def(i);
            let imm5 = eb | x.aux as u32 << eb.trailing_zeros() as u32 + 1;
            self.emit(
                0x0E000400 | a::on(type_bytes(t.ty, 8) == 16, 1u32 << 30) | imm5 << 16 | (rv - V0) as u32 << 5 | (rd - V0) as u32,
            );
            return;
        }
        let rs = self.reg(t.a);
        let rd = self.vec_def(i);
        // imm5: the lane size's bit, index 0.
        let w = a::on(type_bytes(t.ty, 8) == 16, 1u32 << 30) | eb << 16 | (rd - V0) as u32;
        if is_float(lt) {
            self.emit(0x0E000400 | w | (rs - V0) as u32 << 5);
        } else {
            self.emit(0x0E000C00 | w | rs as u32 << 5);
        }
    }

    // A v register for vector result `i`, which holds it: its home register (`plan_homes`), else a free
    // one (its home, a slot, comes when it spills).
    fn vec_def(self: &mut Self, i: u32) u8 {
        return self.def(i);
    }

    // Vector `v` in a v register: its own, else loaded into `scratch`.
    fn vec_use(self: &mut Self, v: Value, scratch: u8) u8 {
        let x = self.cr.vx(v);
        let r = self.cr.va[x as usize].reg;
        if r != NOREG {
            self.cr.lock |= bit(r);
            return r;
        }
        let (base, off) = self.mloc(v);
        self.mem(mkind(self.cr.vt(v), true), true, scratch, base, off);
        return scratch;
    }

    // Lane test `c` (a comparison, or a float class test: NaN, infinite, finite, sign) of the vectors `ops`
    // in v registers (`nb` bytes of lanes of `lt`, signed `sg`) into bitmask `i`: the NEON compare's lane
    // masks (`neon_cmp`, NOT for `ne`; `nan` as `x != x`, the magnitude against infinity by FACGT or FACGE,
    // the sign by CMLT #0), then `mask_bits`.
    fn mask_reg(self: &mut Self, i: u32, c: u8, sg: bool, lt: u8, nb: u32, ops: &[Value; 4]) {
        let q = nb == 16;
        let fl = is_float(lt);
        let sz = (lt == T_F64) as u32;
        let rx = self.vec_use(ops[0], V0 + 30) - V0;
        let m = self.tmp(true);
        let mv = (m - V0) as u32;
        if c >= core::SIMD_CMP_EQ && c <= core::SIMD_CMP_GE {
            let ry = self.vec_use(ops[1], V0 + 31) - V0;
            let (w, swap) = neon_cmp(simd_cond(c, sg, fl), lt);
            let (p, r) = if swap {
                (ry, rx)
            } else {
                (rx, ry)
            };
            self.emit(w | a::on(q, 1u32 << 30) | mv | p as u32 << 5 | r as u32 << 16);
            if c == core::SIMD_CMP_NE {
                self.emit(a::v2op(q, a::V2_NOT, 0, mv, mv));
            }
        } else if c == core::SIMD_IS_NAN {
            self.emit(a::v3op(q, 0x1C, sz, mv, rx, rx));
            self.emit(a::v2op(q, a::V2_NOT, 0, mv, mv));
        } else if c == core::SIMD_IS_SIGN_NEG {
            // CMLT #0 of the lanes' bits.
            self.emit(0x0E20A800 | a::on(q, 1u32 << 30) | vsize(type_bytes(lt, 8)) << 22 | rx as u32 << 5 | mv);
        } else {
            let inf = self.tmp(true);
            let ib = ast::pick(sz != 0, 0x7FF0000000000000u64, 0x7F8000007F800000u64);
            self.vwords(inf, ib, ib, q);
            if c == core::SIMD_IS_FINITE {
                // FACGT: |inf| > |x|.
                self.emit(a::v3op(q, 0x3D, 2 | sz, mv, inf - V0, rx));
            } else {
                // FACGE: |x| >= |inf|.
                self.emit(a::v3op(q, 0x3D, sz, mv, rx, inf - V0));
            }
        }
        let mk = self.def(i);
        self.mask_bits(mk, m, type_bytes(lt, 8), nb);
    }

    // The bitmask of lane masks `m` (`nb` bytes of `eb`-byte lanes, each all ones or 0) into general
    // register `mk`, bit k for lane k: each lane ANDed with its bit, then summed across the lanes (ADDV;
    // ADDP for two lanes; each half of sixteen bytes on its own). `m` is clobbered.
    fn mask_bits(self: &mut Self, mk: u8, m: u8, eb: u32, nb: u32) {
        let q = nb == 16;
        let n = nb / eb;
        let mv = (m - V0) as u32;
        let w = self.tmp(true);
        let wv = (w - V0) as u32;
        self.lane_bits(w, eb, q);
        self.emit(a::v3op(q, a::V3_AND, 0, mv, mv, wv));
        if n == 16 {
            // EXT w, m, m, #8; ADDV of each half's bytes.
            self.emit(0x6E004000 | mv << 16 | mv << 5 | wv);
            self.emit(0x0E31B800 | mv << 5 | mv);
            self.emit(0x0E31B800 | wv << 5 | wv);
            let hi = self.tmp(false);
            self.emit(a::fmov_gv(false, false, mk, mv));
            self.emit(a::fmov_gv(false, false, hi, wv));
            self.emit(a::logic_reg(true, 1, false, mk, mk, hi, 0, 8));
            return;
        }
        if n == 2 && eb == 8 {
            // ADDP Dd, Vn.2D.
            self.emit(0x5EF1B800 | mv << 5 | mv);
            self.emit(a::fmov_gv(true, false, mk, mv));
            return;
        }
        if n == 2 {
            // ADDP Vd.2S.
            self.emit(0x0E20BC00 | 2u32 << 22 | mv << 16 | mv << 5 | mv);
        } else {
            self.emit(0x0E31B800 | a::on(q, 1u32 << 30) | vsize(eb) << 22 | mv << 5 | mv);
        }
        self.emit(a::fmov_gv(false, false, mk, mv));
    }

    // Each lane k of v register `w` (`eb`-byte lanes, 16 bytes when `q`, else 8) set to 1 << k, counted
    // from 0 again in each 8-byte half of byte lanes.
    fn lane_bits(self: &mut Self, w: u8, eb: u32, q: bool) {
        let (w0, w1) = if eb == 8 {
            (1u64, 2u64)
        } else if eb == 4 {
            (0x0000000200000001u64, 0x0000000800000004u64)
        } else if eb == 2 {
            (0x0008000400020001u64, 0x0080004000200010u64)
        } else {
            (0x8040201008040201u64, 0x8040201008040201u64)
        };
        self.vwords(w, w0, w1, q);
    }

    // v register `w` = 8-byte words `w0`, then `w1` when `q`, through ip0 (DUP when they are equal).
    fn vwords(self: &mut Self, w: u8, w0: u64, w1: u64, q: bool) {
        let wv = (w - V0) as u32;
        self.mov_imm(a::IP0 as u8, w0, true);
        if q && w0 == w1 {
            // DUP Vd.2D, ip0.
            self.emit(0x4E080C00 | a::IP0 << 5 | wv);
            return;
        }
        self.emit(a::fmov_gv(true, true, wv, a::IP0));
        if q {
            self.mov_imm(a::IP0 as u8, w1, true);
            // INS Vd.D[1], ip0.
            self.emit(0x4E181C00 | a::IP0 << 5 | wv);
        }
    }

    // Lane choice `ops[1]` where bitmask `ops[0]` has the lane's bit, else `ops[2]` (vectors in v
    // registers, `nb` bytes of lanes of `lt`): the bitmask in every lane (bytes: its low byte in the low
    // half, its high byte in the high one), CMTST against each lane's bit, then BSL.
    fn choose_reg(self: &mut Self, i: u32, ops: &[Value; 4], lt: u8, nb: u32) {
        let q = nb == 16;
        let eb = type_bytes(lt, 8);
        let rx = self.vec_use(ops[1], V0 + 30) - V0;
        let ry = self.vec_use(ops[2], V0 + 31) - V0;
        let rm = self.reg(ops[0]) as u32;
        let m = self.tmp(true);
        let mv = (m - V0) as u32;
        let w = self.tmp(true);
        let wv = (w - V0) as u32;
        if eb == 1 && q {
            // DUP m.8H; UZP1 w.16B (the low bytes); UZP2 m.16B (the high ones); ZIP1 m.2D, w, m.
            self.emit(0x4E020C00 | rm << 5 | mv);
            self.emit(0x4E001800 | mv << 16 | mv << 5 | wv);
            self.emit(0x4E005800 | mv << 16 | mv << 5 | mv);
            self.emit(0x4EC03800 | mv << 16 | wv << 5 | mv);
        } else {
            // DUP m.T, the bitmask.
            self.emit(0x0E000C00 | a::on(q, 1u32 << 30) | eb << 16 | rm << 5 | mv);
        }
        self.lane_bits(w, eb, q);
        // CMTST m, m, w.
        self.emit(a::v3op(q, 0x11, vsize(eb), mv, mv, wv));
        let rd = self.vec_def(i);
        self.emit(a::vmov(q, rd - V0, mv));
        // BSL rd, x, y.
        self.emit(a::v3op(q, a::V3_EOR, 1, rd - V0, rx, ry));
    }

    // `mk` |= 1 << `k` when condition `cond` holds (`tr` a temporary).
    fn mask_bit(self: &mut Self, mk: u8, cond: u32, k: u32, tr: u8) {
        self.emit(a::cset(true, tr, cond));
        self.emit(a::logic_reg(true, 1, false, mk, mk, tr, 0, k));
    }

    // The call of `__sc_lane_panic(x0, msg)`: `lane <x0>: <msg>`.
    fn lane_panic_call(self: &mut Self, msg: str) {
        let os = self.cstr(msg);
        self.reloc(a::R_PAGE21, os, 0);
        self.emit(a::adr(true, 1, 0));
        self.reloc(a::R_PAGEOFF12, os, 0);
        self.emit(a::add_imm(true, 1, 1, 0));
        self.call_rt("__sc_lane_panic");
    }

    // Accumulating vector instruction `w0` (MLA, MLS, USRA, SSRA, UADALP, SMLAL, UMLAL, SMLSL, UMLSL: Vd plus a
    // function of Vn and Vm, or of Vn alone when `rm` is NOREG; its Q bit set) of result `i` over accumulator
    // `acc`, its other operands in `rn` and `rm`:
    // in `acc`'s register when `acc`, an instruction's value in no other operand's register, dies here
    // (`def_from`); else `acc` copied into the result's register (`def_step`), or into a temporary moved
    // there after when that register holds `rn` or `rm`.
    fn accumulate(self: &mut Self, w0: u32, i: u32, acc: Value, rn: u8, rm: u8) {
        let nb = type_bytes(self.cr.vt(acc), 8);
        let w = w0 | (rn - V0) as u32 << 5 | if rm == NOREG {
            0
        } else {
            (rm - V0) as u32 << 16
        };
        let xa = self.cr.vx(acc);
        let ra = self.cr.va[xa as usize].reg;
        if (acc & (VPARAM | VFLAG)) == 0 && ra != NOREG && ra != rn && ra != rm && self.cr.owner[ra as usize] == xa && self.cr.lv.uses[xa as usize] == 0 && self.cr.lv.end[xa as usize] == self.cr.pos {
            let rd = self.def_from(i, acc, ra);
            self.emit(w | (rd - V0) as u32);
            return;
        }
        let rd = self.def_step(i);
        let r = if rd == rn || rd == rm {
            self.tmp(true)
        } else {
            rd
        };
        if ra == NOREG {
            let (base, off) = self.mloc(acc);
            self.mem(mkind(self.cr.vt(acc), true), true, r, base, off);
        } else if ra != r {
            self.emit(a::vmov(nb == 16, r - V0, ra - V0));
        }
        self.emit(w | (r - V0) as u32);
        if r != rd {
            self.emit(a::vmov(nb == 16, rd - V0, r - V0));
        }
    }

    // Vector arithmetic: O_ADD .. O_NOT, O_FADD .. O_FNEG and O_FSQRT on vectors.
    fn vec_arith(self: &mut Self, i: u32, t: Inst) bool {
        if self.cr.lv.pfold[i as usize] {
            return true; // its sum or difference multiplies or shifts and accumulates (`lv::FOLD_VMLA`)
        }
        let op = t.op;
        if op == O_ADD {
            let p = self.cr.lv.vwadd_ext(self.cr.b(), t);
            if p != VNONE && self.cr.lv.pfold[p as usize] {
                // UADDW or UADDW2 Vd, Vn, Vm: the other operand plus the low or high half of the zipped
                // vector, widened.
                let b = self.cr.b();
                let z = b.insts[b.insts[p as usize].a as usize];
                let acc = ast::pick(t.b == p, t.a, t.b);
                let rn = self.vec_use(acc, V0 + 30);
                let rm = self.vec_use(z.a, V0 + 31);
                let rd = self.def_step(i);
                self.emit(
                    0x2E201000u32 | a::on(z.op == O_VZIPHI, 1u32 << 30) | vsize(type_bytes(lane_type(z.ty), 8)) << 22 | (rd - V0) as u32 | (rn - V0) as u32 << 5 | (rm - V0) as u32 << 16,
                );
                return true;
            }
        }
        if op == O_FMUL && is_vec(t.ty) && (t.b & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.b as usize] {
            // FMUL (by element) Vd, Vn, Vm[k]: the first operand by the lane its splat reads
            // (`lv::FOLD_LANE_MUL`); the index in H:L for 4-byte lanes, in H for 8-byte ones.
            let x = self.cr.b().insts[self.cr.b().insts[t.b as usize].a as usize];
            let rn = self.vec_use(t.a, V0 + 30);
            let rm = self.vec_use(x.a, V0 + 31);
            let rd = self.def_step(i);
            let k = x.aux as u32;
            let dbl = lane_type(t.ty) == T_F64;
            let (h, l) = if dbl {
                (k, 0u32)
            } else {
                (k >> 1, k & 1)
            };
            self.emit(
                0x0F809000u32 | a::on(type_bytes(t.ty, 8) == 16, 1u32 << 30) | a::on(dbl, 1u32 << 22) | l << 21 | (rm - V0) as u32 << 16 | h << 11 | (rn - V0) as u32 << 5 | (rd - V0) as u32,
            );
            return true;
        }
        if (op == O_ADD || op == O_SUB) && is_vec(t.ty) {
            let p = self.cr.lv.vmla_mul(self.cr.b(), t);
            if p != VNONE && self.cr.lv.pfold[p as usize] {
                // MLA or MLS Vd, Vn, Vm over the accumulator, the other operand; of a widening product SMLAL,
                // UMLAL, SMLSL or UMLSL.
                let m = self.cr.b().insts[p as usize];
                let acc = ast::pick(t.b == p, t.a, t.b);
                let w = if m.op == O_VMULW {
                    mull_word(m, ast::pick(op == O_SUB, 0xA000u32, 0x8000u32))
                } else {
                    ast::pick(op == O_SUB, 0x2E209400u32, 0x0E209400u32) | vsize(type_bytes(lane_type(t.ty), 8)) << 22 | a::on(
                        type_bytes(t.ty, 8) == 16,
                        1u32 << 30,
                    )
                };
                let rn = self.vec_use(m.a, V0 + 30);
                let rm = self.vec_use(m.b, V0 + 31);
                self.accumulate(w, i, acc, rn, rm);
                return true;
            }
            let s = if op == O_ADD {
                self.cr.lv.vsra_shift(self.cr.b(), t)
            } else {
                VNONE
            };
            if s != VNONE && self.cr.lv.pfold[s as usize] {
                // USRA or SSRA Vd, Vn, #k (immh:immb twice the lanes' bits less k) over the other operand.
                let sh = self.cr.b().insts[s as usize];
                let k = self.cr.lv.vshimm(self.cr.b(), sh);
                let acc = ast::pick(t.b == s, t.a, t.b);
                let bits = 8 * type_bytes(lane_type(t.ty), 8);
                let w = ast::pick(sh.op == O_ASHR, 0x0F001400u32, 0x2F001400u32) | 2 * bits - k << 16 | a::on(
                    type_bytes(t.ty, 8) == 16,
                    1u32 << 30,
                );
                let rn = self.vec_use(sh.a, V0 + 31);
                self.accumulate(w, i, acc, rn, NOREG);
                return true;
            }
        }
        let lt = lane_type(t.ty);
        let n = lanes(t.ty);
        let nb = type_bytes(t.ty, 8);
        let mut un = false;
        let w = neon_of_op(op, lt, &mut un);
        let y = ast::pick(un, VNONE, t.b);
        let k = self.cr.lv.vshimm(self.cr.b(), t);
        if k != NONE {
            // Every lane by one constant: SHL, USHR or SSHR by an immediate (immh:immb the lanes' bits plus
            // the amount, or twice them less it); by 0, a copy.
            let bits = 8 * type_bytes(lt, 8);
            let rx = (self.vec_use(t.a, V0 + 30) - V0) as u32;
            let rd = (self.vec_def(i) - V0) as u32;
            let q = a::on(nb == 16, 1u32 << 30);
            if k == 0 {
                if rd != rx {
                    self.emit(a::vmov(nb == 16, rd, rx));
                }
            } else if op == O_SHL {
                self.emit(0x0F005400 | q | bits + k << 16 | rx << 5 | rd);
            } else {
                let base: u32 = ast::pick(op == O_ASHR, 0x0F000400, 0x2F000400);
                self.emit(base | q | 2 * bits - k << 16 | rx << 5 | rd);
            }
            return true;
        }
        if w != NONE && in_vreg(t.ty) {
            self.neon_reg(w, i, t.a, y, VNONE, nb);
            return true;
        }
        if (op == O_LSHR || op == O_ASHR) && in_vreg(t.ty) {
            // USHL or SSHL by the negated amounts.
            let s = vsize(type_bytes(lt, 8));
            let rx = self.vec_use(t.a, V0 + 30);
            let ry = self.vec_use(t.b, V0 + 31);
            let rd = self.vec_def(i);
            let m = self.tmp(true);
            self.emit(a::v2op(nb == 16, a::V2_NEG, s, m - V0, ry - V0));
            let sh = ast::pick(op == O_ASHR, 0x0E204400u32, 0x2E204400u32);
            self.emit(
                sh | a::on(nb == 16, 1u32 << 30) | s << 22 | (m - V0) as u32 << 16 | (rx - V0) as u32 << 5 | (rd - V0) as u32,
            );
            return true;
        }
        self.sync(t.a);
        if y != VNONE {
            self.sync(y);
        }
        let d = self.cr.mdef(i);
        if w != NONE && nb >= 8 {
            self.neon(w, d, t.a, y, VNONE, nb);
            return true;
        }
        if is_float(lt) {
            let dd = lt == T_F64;
            let fa = self.tmp(true);
            let fb = self.tmp(true);
            let f = if op == O_FADD {
                a::FP_ADD
            } else if op == O_FSUB {
                a::FP_SUB
            } else if op == O_FMUL {
                a::FP_MUL
            } else {
                a::FP_DIV
            };
            for k in 0..n {
                self.ld_lane(fa, t.a, k, lt, false, false);
                if op == O_FNEG || op == O_FSQRT {
                    self.emit(
                        a::fp1(dd, a::on(op == O_FNEG, a::FP_NEG) | a::on(op == O_FSQRT, a::FP_SQRT), fa - V0, fa - V0),
                    );
                } else {
                    self.ld_lane(fb, t.b, k, lt, false, false);
                    self.emit(a::fp2(dd, f, fa - V0, fa - V0, fb - V0));
                }
                self.st_lane(fa, d, k, lt, false);
            }
            return true;
        }
        let sg = op == O_ASHR || op == O_SDIV || op == O_SREM;
        let x = self.tmp(false);
        let yr = self.tmp(false);
        let z = self.tmp(false);
        for k in 0..n {
            self.ld_lane(x, t.a, k, lt, sg, false);
            if !un {
                self.ld_lane(yr, t.b, k, lt, sg, false);
            }
            self.int_lane(op, x, yr, z);
            self.st_lane(x, d, k, lt, false);
        }
        return true;
    }

    // The high halves of the lanes' products of vectors `t.a` and `t.b` (`O_MULHS`, `O_MULHU`, lanes up to
    // 32 bits) into `i`: SMULL or UMULL of the low lanes and of the high lanes (the `2` form) into lanes
    // twice as wide, then UZP2 of their odd halves; of 8 bytes, the one product's halves by SHRN. A vector
    // in memory 16 bytes at a time through v30 and v31.
    fn vec_mulh(self: &mut Self, i: u32, t: Inst) {
        let lt = lane_type(t.ty);
        let lb = type_bits(lt, 8);
        let s = vsize(type_bytes(lt, 8));
        let nb = type_bytes(t.ty, 8);
        let mull = 0x0E20C000u32 | a::on(t.op == O_MULHU, 1u32 << 29) | s << 22;
        let uzp2 = 0x4E005800u32 | s << 22;
        if in_vreg(t.ty) {
            let rx = (self.vec_use(t.a, V0 + 30) - V0) as u32;
            let ry = (self.vec_use(t.b, V0 + 31) - V0) as u32;
            let rd = (self.vec_def(i) - V0) as u32;
            let lo = (self.tmp(true) - V0) as u32;
            self.emit(mull | ry << 16 | rx << 5 | lo);
            if nb == 8 {
                // SHRN by the lane width: the high half of each double-width lane.
                self.emit(0x0F008400u32 | lb << 16 | lo << 5 | rd);
                return;
            }
            let hi = (self.tmp(true) - V0) as u32;
            self.emit(mull | 1u32 << 30 | ry << 16 | rx << 5 | hi);
            self.emit(uzp2 | hi << 16 | lo << 5 | rd);
            return;
        }
        self.sync(t.a);
        self.sync(t.b);
        let d = self.cr.mdef(i);
        let lo = (self.tmp(true) - V0) as u32;
        let hi = (self.tmp(true) - V0) as u32;
        let mut at: u32 = 0;
        while at < nb {
            let (bx, ox) = self.lane(t.a, at, 1);
            self.mem(a::M_VQ, true, V0 + 30, bx, ox);
            let (by, oy) = self.lane(t.b, at, 1);
            self.mem(a::M_VQ, true, V0 + 31, by, oy);
            self.emit(mull | 31u32 << 16 | 30u32 << 5 | lo);
            self.emit(mull | 1u32 << 30 | 31u32 << 16 | 30u32 << 5 | hi);
            self.emit(uzp2 | hi << 16 | lo << 5 | 30);
            self.mem(a::M_VQ, false, V0 + 30, a::SP, d + at as i64);
            at += 16;
        }
    }

    // `x` = `x` op `y` on 64-bit registers (integer LIR operation `op`; `z` a temporary).
    fn int_lane(self: &mut Self, op: u8, x: u8, y: u8, z: u8) {
        if op == O_ADD || op == O_SUB {
            self.emit(a::addsub_reg(true, (op == O_SUB) as u32, false, x, x, y, 0, 0));
        } else if op == O_MUL {
            self.emit(a::mul(true, x, x, y));
        } else if op == O_SDIV || op == O_UDIV {
            self.emit(a::dp2(true, ast::pick(op == O_SDIV, a::DP2_SDIV, a::DP2_UDIV), x, x, y));
        } else if op == O_SREM || op == O_UREM {
            self.emit(a::dp2(true, ast::pick(op == O_SREM, a::DP2_SDIV, a::DP2_UDIV), z, x, y));
            self.emit(a::madd(true, true, x, z, y, x));
        } else if op == O_AND || op == O_OR || op == O_XOR {
            self.emit(a::logic_reg(true, op - O_AND, false, x, x, y, 0, 0));
        } else if op == O_SHL || op == O_LSHR || op == O_ASHR {
            self.emit(a::dp2(true, a::DP2_LSLV + (op - O_SHL) as u32, x, x, y));
        } else if op == O_NEG {
            self.emit(a::addsub_reg(true, 1, false, x, a::ZR, x, 0, 0));
        } else {
            self.emit(a::logic_reg(true, 1, true, x, a::ZR, x, 0, 0));
        }
    }

    // A lane-wise conversion of vector `v` (lanes of `fl`, signed `fs`) to the lanes of `tl` (signed `ts`)
    // into the slot of instruction `i`; a float to an integer saturates unless `unchecked`.
    fn vec_conv(self: &mut Self, i: u32, v: Value, fl: u8, fs: bool, tl: u8, ts: bool, unchecked: bool) {
        let n = lanes(self.cr.vt(v));
        let d = self.cr.mdef(i);
        let fa = self.tmp(true);
        let x = self.tmp(false);
        let tb = type_bits(tl, 8);
        for k in 0..n {
            if is_float(fl) {
                self.ld_lane(fa, v, k, fl, false, false);
            } else {
                self.ld_lane(x, v, k, fl, fs, false);
            }
            if is_float(fl) && is_float(tl) {
                if fl != tl {
                    self.emit(a::fcvt(tl == T_F64, fa - V0, fa - V0));
                }
                self.st_lane(fa, d, k, tl, false);
            } else if is_float(tl) {
                self.emit(a::cvtf(true, tl == T_F64, fs, fa - V0, x));
                self.st_lane(fa, d, k, tl, false);
            } else if is_float(fl) {
                self.emit(a::fcvtz(tb == 64, fl == T_F64, ts, x, fa - V0));
                if tb < 32 && !unchecked {
                    self.clamp_lane(x, tb, ts);
                }
                self.st_lane(x, d, k, tl, false);
            } else {
                self.st_lane(x, d, k, tl, false);
            }
        }
    }

    // Clamp the 32-bit `r` to the range of a `tb`-bit (below 32) integer, signed `signed`.
    fn clamp_lane(self: &mut Self, r: u8, tb: u32, signed: bool) {
        let hi: u64 = if signed {
            (1u64 << (tb - 1) as u64) - 1
        } else {
            (1u64 << tb as u64) - 1
        };
        self.mov_imm(a::IP0 as u8, hi, false);
        self.emit(a::addsub_reg(false, 1, true, a::ZR, r, a::IP0, 0, 0));
        self.emit(a::csel(false, 0, 0, r, a::IP0, r, ast::pick(signed, a::GT, a::HI)));
        if signed {
            self.mov_imm(a::IP0 as u8, ~hi & 0xFFFFFFFF, false);
            self.emit(a::addsub_reg(false, 1, true, a::ZR, r, a::IP0, 0, 0));
            self.emit(a::csel(false, 0, 0, r, a::IP0, r, a::LT));
        }
    }

    // Whether vector conversion `t` has one NEON form (`neon_conv`) and both its vectors are in v registers.
    const fn conv_reg(self: &Self, t: Inst) bool {
        return is_vec(t.ty) && t.op >= O_SEXT && t.op <= O_UITOFP && in_vreg(t.ty) && in_vreg(self.cr.vt(t.a)) && neon_conv(
            t.op,
            lane_type(self.cr.vt(t.a)),
            lane_type(t.ty),
        ) != NONE;
    }

    // A vector conversion of LIR (O_SEXT .. O_UITOFP on vectors): one NEON instruction in v registers
    // (`neon_conv`), else lane by lane.
    fn vec_convert(self: &mut Self, i: u32, t: Inst) {
        let op = t.op;
        let fl = lane_type(self.cr.vt(t.a));
        let tl = lane_type(t.ty);
        if self.conv_reg(t) {
            // The forms between widths read or write the low 8 bytes (Q = 0).
            let same = type_bytes(fl, 8) == type_bytes(tl, 8);
            let nb = if same {
                type_bytes(t.ty, 8)
            } else {
                8
            };
            self.neon_reg(neon_conv(op, fl, tl), i, t.a, VNONE, VNONE, nb);
            return;
        }
        let fs = op == O_SEXT || op == O_SITOFP;
        let ts = op == O_FPTOSI;
        self.vec_conv(i, t.a, fl, fs, tl, ts, t.aux == CV_UNCHECKED);
    }

    // A portable vector operation (`O_VOP`).
    fn vop(self: &mut Self, i: u32, t: Inst) bool {
        if self.cr.lv.pfold[i as usize] {
            return true; // the sum of a lane mask's bits its masked accesses read (`lv::FOLD_PRED`)
        }
        let code = (t.aux & VOP_CODE) as u32;
        let sg = (t.aux & VOP_SIGNED) != 0;
        let dsg = (t.aux & VOP_DSIGNED) != 0;
        let mut ops: [Value; 4] = [VNONE, VNONE, VNONE, VNONE];
        let mut tys: [u8; 4] = [T_NONE, T_NONE, T_NONE, T_NONE];
        for k in 0..ast_min(t.b, 4) {
            let v = self.cr.b().pool[(t.a + k) as usize];
            unsafe ops[k as usize] = v;
            unsafe tys[k as usize] = self.cr.vt(v);
        }
        // `vlanes` and `vmem` sync their operands past their register forms; every other form here first.
        let simd = code >= core::OP_SIMD && code < core::OP_CMP_LANES;
        let rule = if simd {
            core::simd_op((code - core::OP_SIMD) as u8).rule
        } else {
            0u8
        };
        let sc = if simd {
            (code - core::OP_SIMD) as u8
        } else {
            0u8
        };
        let mreg = (sc == core::SIMD_LOAD_MASKED_PTR || sc == core::SIMD_STORE_MASKED_PTR) && Gen::masked_reg(
            self.cr.b(),
            t,
        );
        if mreg {
            self.masked_in_reg(i, sc == core::SIMD_STORE_MASKED_PTR, &ops, &tys);
            return true;
        }
        let slide = lv::lane_slide(self.cr.b(), t);
        if slide != 0 && self.vop_reg(t) {
            // The lanes of the two in a row from byte `slide` of the first (`lv::lane_slide`): EXT.
            let nb = type_bytes(t.ty, 8);
            let rx = self.vec_use(ops[0], V0 + 30);
            let ry = self.vec_use(ops[1], V0 + 31);
            let rd = self.def_step(i);
            self.emit(
                0x2E000000 | a::on(nb == 16, 1u32 << 30) | (ry - V0) as u32 << 16 | slide << 11 | (rx - V0) as u32 << 5 | (rd - V0) as u32,
            );
            return true;
        }
        if self.cr.lv.ld3_field(self.cr.b(), i) != NONE {
            self.ld3(i, t);
            return true;
        }
        if self.tbl_shuffle(t) {
            self.tbl_lanes(i, t, &ops);
            return true;
        }
        if self.tbl_swizzle(t) {
            // TBL of a one-register table: an index past its 16 bytes gives 0.
            let rv = self.vec_use(ops[0], V0 + 30);
            let rx = self.vec_use(ops[1], V0 + 31);
            let rd = self.def_step(i);
            self.emit(
                0x0E000000 | a::on(type_bytes(t.ty, 8) == 16, 1u32 << 30) | (rx - V0) as u32 << 16 | (rv - V0) as u32 << 5 | (rd - V0) as u32,
            );
            return true;
        }
        let perm = lv::lane_perm(self.cr.b(), t);
        if self.vop_reg(t) && perm != 0 {
            // The lanes moved (`lv::lane_perm`): REV64 reverses them within each 8 bytes, then EXT #8 swaps the
            // halves of a 16-byte vector.
            let nb = type_bytes(t.ty, 8);
            let rx = self.vec_use(ops[0], V0 + 30);
            let rd = self.def_step(i);
            let eb = type_bytes(lane_type(t.ty), 8);
            let mut src = rx;
            if (perm & lv::PERM_REV8) != 0 {
                self.emit(
                    0x0E200800 | a::on(nb == 16, 1u32 << 30) | vsize(eb) << 22 | (src - V0) as u32 << 5 | (rd - V0) as u32,
                );
                src = rd;
            }
            if (perm & lv::PERM_SWAP8) != 0 {
                self.emit(0x6E000000 | (src - V0) as u32 << 16 | 8 << 11 | (src - V0) as u32 << 5 | (rd - V0) as u32);
            }
            return true;
        }
        if rule == core::SR_REDUCE && in_vreg(tys[0]) && self.reduce_reg(i, t, sc, sg, ops[0], tys[0]) {
            return true;
        }
        let greg = sc == core::SIMD_GATHER_UNCHECKED && Gen::gather_reg(self.cr.b(), t);
        if !greg && (!simd || rule == core::SR_MLOAD || rule == core::SR_MSTORE || rule == core::SR_REDUCE || rule == core::SR_DOT || rule == core::SR_INDEX || rule == core::SR_RT_INDEX || rule == core::SR_MASKED) {
            self.sync_ops(&ops);
        }
        if greg {
            self.gather_in_reg(i, &ops, &tys);
            return true;
        }
        if code == core::OP_CAST {
            let fl = lane_type(tys[0]);
            let tl = lane_type(t.ty);
            let fb = type_bits(fl, 8);
            let tb = type_bits(tl, 8);
            // An integer widens by its source's sign; every other integer change keeps the low bits.
            let ext = is_float(fl) || is_float(tl) || fb < tb && sg;
            self.vec_conv(i, ops[0], fl, sg && ext, tl, dsg, (t.aux & VOP_UNCHECKED) != 0);
            return true;
        }
        if code == core::OP_REM {
            self.vec_fmod(i, ops[0], ops[1]);
            return true;
        }
        if code == core::OP_SHL_SCALAR || code == core::OP_SHR_SCALAR {
            let lt = lane_type(tys[0]);
            let n = lanes(tys[0]);
            let lb = type_bits(lt, 8);
            let cnt = self.reg(ops[1]);
            let kr = self.tmp(false);
            self.emit(a::logic_imm(true, 0, kr, cnt, a::logical_imm(lb - 1, true)));
            if in_vreg(t.ty) {
                // The count in each lane of v31 (negated for a right shift), then USHL or SSHL.
                let nb = type_bytes(t.ty, 8);
                let eb = type_bytes(lt, 8);
                if code == core::OP_SHR_SCALAR {
                    self.emit(a::addsub_reg(true, 1, false, kr, a::ZR, kr, 0, 0));
                }
                self.emit(0x0E000C00 | a::on(nb == 16, 1u32 << 30) | eb << 16 | kr as u32 << 5 | 31);
                let u = code == core::OP_SHL_SCALAR || !sg;
                let w = a::on(u, 0x20000000) | 0x0E204400 | vsize(eb) << 22;
                self.neon_reg_m(w, i, ops[0], 31, nb);
                return true;
            }
            let x = self.tmp(false);
            let d = self.cr.mdef(i);
            let sop = if code == core::OP_SHL_SCALAR {
                a::DP2_LSLV
            } else if sg {
                a::DP2_ASRV
            } else {
                a::DP2_LSRV
            };
            for k in 0..n {
                self.ld_lane(x, ops[0], k, lt, sg, false);
                self.emit(a::dp2(true, sop, x, x, kr));
                self.st_lane(x, d, k, lt, false);
            }
            return true;
        }
        assert(code >= core::OP_SIMD && code < core::OP_CMP_LANES, "a64gen: a vector operation the verifier rejects");
        let c = (code - core::OP_SIMD) as u8;
        if rule == core::SR_LOAD || rule == core::SR_STORE {
            self.vmem(i, t, c, &ops, &tys);
            return true;
        }
        if rule == core::SR_MLOAD || rule == core::SR_MSTORE {
            self.vmem_masked(i, t, c, &ops, &tys);
            return true;
        }
        if rule == core::SR_REDUCE || rule == core::SR_DOT {
            self.vreduce(i, t, c, sg, &ops, &tys);
            return true;
        }
        if rule == core::SR_INDEX || rule == core::SR_RT_INDEX || rule == core::SR_MASKED {
            self.vrearrange(i, t, c, &ops, &tys);
            return true;
        }
        self.vlanes(i, t, c, sg, dsg, &ops, &tys);
        return true;
    }

    // `sync` of each operand in `ops` (VNONE: none).
    fn sync_ops(self: &mut Self, ops: &[Value; 4]) {
        for k in 0..4 {
            let v = unsafe ops[k];
            if v != VNONE {
                self.sync(v);
            }
        }
    }

    // Float vectors `x` % `y` lane by lane through C's `fmod` (`fmodf`).
    fn vec_fmod(self: &mut Self, i: u32, x: Value, y: Value) {
        let lt = lane_type(self.cr.vt(x));
        let n = lanes(self.cr.vt(x));
        let d = self.cr.mdef(i);
        self.spill_for_call();
        let fs = self.cr.obj().sym(
            if lt == T_F32 {
                "fmodf"
            } else {
                "fmod"
            },
        );
        for k in 0..n {
            self.ld_lane(V0, x, k, lt, false, false);
            self.ld_lane(V0 + 1, y, k, lt, false, false);
            self.reloc(a::R_BRANCH26, fs, 0);
            self.emit(a::bl(0));
            self.st_lane(V0, d, k, lt, false);
        }
    }
}

const fn ast_min(x: u32, y: u32) u32 {
    return ast::pick(x < y, x, y);
}

extend Gen {
    // The lane rules (`SR_VEC`, `SR_MASK`, `SR_CHOOSE`, `SR_LANES`, `SR_CHANGED`, `SR_BITCAST`, `SR_HALF`,
    // `SR_CONCAT`, `SR_ANY`) of `SIMD_*` code `c`, as the evaluator's `vlanes`.
    fn vlanes(self: &mut Self, i: u32, t: Inst, c: u8, sg: bool, dsg: bool, ops: &[Value; 4], tys: &[u8; 4]) {
        let rule = core::simd_op(c).rule;
        let vt = if rule == core::SR_CHOOSE {
            tys[1]
        } else if rule == core::SR_ANY {
            t.ty
        } else {
            tys[0]
        };
        let lt = lane_type(vt);
        let eb = type_bytes(lt, 8);
        let lb = eb * 8;
        let n = lanes(vt);
        let nb = n * eb;
        let fl = is_float(lt);
        // A mask (`Mask<N>`, one bit per lane) of vectors in v registers, and a choice by one: lane masks.
        let lane_test = c >= core::SIMD_CMP_EQ && c <= core::SIMD_CMP_GE || fl && (c == core::SIMD_IS_NAN || c == core::SIMD_IS_INF || c == core::SIMD_IS_FINITE || c == core::SIMD_IS_SIGN_NEG);
        if n >= 2 && in_vreg(vt) && (rule == core::SR_MASK && lane_test || rule == core::SR_CHOOSE) {
            if rule == core::SR_CHOOSE {
                self.choose_reg(i, ops, lt, nb);
            } else {
                self.mask_reg(i, c, sg, lt, nb, ops);
            }
            return;
        }
        if c == core::SIMD_ABS_DIFF && in_vreg(t.ty) && in_vreg(vt) && eb < 8 {
            // UABD or SABD.
            self.neon_reg(a::on(!sg, 0x20000000) | 0x0E207400 | vsize(eb) << 22, i, ops[0], ops[1], VNONE, nb);
            return;
        }
        if (c == core::SIMD_POPCNT || c == core::SIMD_CLZ || c == core::SIMD_BSWAP) && in_vreg(t.ty) && vt == t.ty && bits_in_reg(
            c,
            eb,
        ) {
            let q = nb == 16;
            let rx = self.vec_use(ops[0], V0 + 30);
            let rd = self.def_step(i);
            let (d, x) = ((rd - V0) as u32, (rx - V0) as u32);
            if c == core::SIMD_CLZ {
                self.emit(a::v2op(q, a::V2_CLZ, vsize(eb), d, x));
            } else if c == core::SIMD_BSWAP {
                // REV16, REV32 or REV64 of the bytes.
                self.emit(
                    a::v2op(q, ast::pick(eb == 2, a::V2_REV16, ast::pick(eb == 4, a::V2_REV32, a::V2_REV64)), 0, d, x),
                );
            } else {
                // The bytes' counts, summed in pairs (UADDLP) up to the lane's width.
                self.emit(a::v2op(q, a::V2_CNT, 0, d, x));
                let mut s: u32 = 0;
                // Each step doubles the width: at most 3 steps.
                while 1u32 << s < eb {
                    self.emit(a::v2op(q, a::V2_UADDLP, s, d, d));
                    s += 1;
                }
            }
            return;
        }
        if rule == core::SR_BITCAST && in_vreg(t.ty) && in_vreg(vt) && type_bytes(t.ty, 8) == nb {
            // The same bits in a register: a copy.
            let rx = self.vec_use(ops[0], V0 + 30);
            let rd = self.def_step(i);
            if rd != rx {
                self.emit(a::vmov(nb == 16, rd - V0, rx - V0));
            }
            return;
        }
        if rule == core::SR_HALF && nb == 16 && type_bytes(t.ty, 8) == 8 {
            // A half of a register: the low one its D view (`def_from` copies it when the vector lives on),
            // the high one moved down (EXT #8).
            let rx = self.vec_use(ops[0], V0 + 30);
            if c == core::SIMD_HIGH_HALF {
                let rd = self.def_step(i);
                self.emit(0x6E000000 | (rx - V0) as u32 << 16 | 8 << 11 | (rx - V0) as u32 << 5 | (rd - V0) as u32);
                return;
            }
            let _ = self.def_from(i, ops[0], rx);
            return;
        }
        if rule == core::SR_BITCAST || rule == core::SR_HALF || rule == core::SR_CONCAT {
            let d = self.cr.mdef(i);
            let rb = type_bytes(t.ty, 8);
            let (b0, o0) = self.mloc(ops[0]);
            if rule == core::SR_CONCAT {
                let (b1, o1) = self.mloc(ops[1]);
                self.copy_mem(a::SP, d, b0, o0, nb);
                self.copy_mem(a::SP, d + nb as i64, b1, o1, nb);
            } else if c == core::SIMD_HIGH_HALF {
                self.copy_mem(a::SP, d, b0, o0 + rb as i64, rb);
            } else {
                self.copy_mem(a::SP, d, b0, o0, rb);
            }
            return;
        }
        let mask = rule == core::SR_MASK || rule == core::SR_CHANGED;
        let mut un = false;
        let mut fma = false;
        let w = if mask || rule != core::SR_VEC || nb < 8 {
            NONE
        } else {
            neon_of_simd(c, lt, sg, (t.aux & VOP_NUM) != 0, &mut un, &mut fma)
        };
        if w != NONE && in_vreg(t.ty) {
            if fma {
                self.neon_reg(w, i, ops[0], ops[1], ops[2], nb);
            } else if un {
                self.neon_reg(w, i, ops[0], VNONE, VNONE, nb);
            } else {
                self.neon_reg(w, i, ops[0], ops[1], VNONE, nb);
            }
            return;
        }
        self.sync_ops(ops);
        if w != NONE {
            let d = self.cr.mdef(i);
            if fma {
                self.neon(w, d, ops[0], ops[1], ops[2], nb);
            } else if un {
                self.neon(w, d, ops[0], VNONE, VNONE, nb);
            } else {
                self.neon(w, d, ops[0], ops[1], VNONE, nb);
            }
            return;
        }
        if !mask && rule == core::SR_VEC && !fl && !sg && (c == core::SIMD_ABS || c == core::SIMD_WRAP_ABS) {
            // The absolute value of an unsigned lane is the lane.
            let d = self.cr.mdef(i);
            let (b0, o0) = self.mloc(ops[0]);
            self.copy_mem(a::SP, d, b0, o0, nb);
            return;
        }
        let rlt = if mask || !is_vec(t.ty) {
            lt
        } else {
            lane_type(t.ty)
        };
        // Results: the mask register, or the vector's slot.
        let mut mk: u8 = NOREG;
        let mut d: i64 = 0;
        if mask {
            mk = self.def(i);
            self.emit(a::mov_reg(true, mk, a::ZR));
        } else {
            d = self.cr.mdef(i);
        }
        // Operand 1 as one scalar for every lane: a register read once.
        let scalar1 = rule != core::SR_CHOOSE && tys[1] != T_NONE && !is_vec(tys[1]);
        let s1 = if scalar1 {
            self.reg(ops[1])
        } else {
            NOREG
        };
        let cm = if rule == core::SR_CHOOSE {
            self.reg(ops[0])
        } else {
            NOREG
        };
        let x = self.tmp(false);
        let y = self.tmp(false);
        let z = self.tmp(false);
        let wr = self.tmp(false);
        let traps = !fl && sg && c == core::SIMD_ABS || c == core::SIMD_NARROW_CHECKED;
        // The bit rules read a lane's own bits: zero-extended whatever its sign.
        let bitop = c >= core::SIMD_CLZ && c <= core::SIMD_BSWAP;
        let fr = if traps {
            self.tmp(false)
        } else {
            NOREG
        };
        if traps {
            self.emit(a::mov_reg(true, fr, a::ZR));
        }
        let mut fails = Vector::<u64>::new();
        let (fa, fb, fc) = if fl {
            (self.tmp(true), self.tmp(true), self.tmp(true))
        } else {
            (NOREG, NOREG, NOREG)
        };
        for k in 0..n {
            if c == core::SIMD_IOTA {
                if fl {
                    self.fconst(fa, lt == T_F64, float_bits(lt, k));
                    self.st_lane(fa, d, k, lt, false);
                } else {
                    self.mov_imm(x, k, true);
                    self.st_lane(x, d, k, lt, false);
                }
                continue;
            }
            if rule == core::SR_CHOOSE {
                self.ld_lane(x, ops[1], k, lt, false, true);
                self.ld_lane(y, ops[2], k, lt, false, true);
                self.emit(a::logic_imm(true, 3, a::ZR, cm, a::logical_imm(1u64 << k as u64, true)));
                self.emit(a::csel(true, 0, 0, x, x, y, a::NE));
                self.st_lane(x, d, k, lt, true);
                continue;
            }
            if c == core::SIMD_CAST_CHANGED {
                self.lane_changed(mk, k, ops, tys, sg, dsg, x, y, z, wr, fa, fb);
                continue;
            }
            if fl {
                self.float_rule(c, (t.aux & VOP_NUM) != 0, k, ops, tys, lt, mk, d, x, y, wr, fa, fb, fc);
                continue;
            }
            self.ld_lane(x, ops[0], k, lt, sg && !bitop, false);
            if scalar1 {
                self.emit(a::mov_reg(true, y, s1));
            } else if tys[1] != T_NONE {
                self.ld_lane(y, ops[1], k, lane_type(tys[1]), sg && !bitop, false);
            }
            if c >= core::SIMD_CMP_EQ && c <= core::SIMD_CMP_GE {
                self.emit(a::addsub_reg(true, 1, true, a::ZR, x, y, 0, 0));
                self.mask_bit(mk, icond(simd_cond(c, sg, false)), k, wr);
                continue;
            }
            if c >= core::SIMD_OVF_ADD && c <= core::SIMD_OVF_MUL {
                let cond = self.ovf_lane(c, lb, sg, x, y, z, wr);
                self.mask_bit(mk, cond, k, wr);
                continue;
            }
            self.int_rule(c, lb, sg, rlt, dsg, x, y, z, wr, fr);
            if traps {
                // The first failing lane leaves for its stub.
                fails.push(self.code.len() as u64 << 32 | k as u64);
                self.emit(a::cbz(true, true, fr, 0));
            }
            self.st_lane(x, d, k, rlt, false);
        }
        if traps {
            // Past the stubs: each sets its lane and joins the trap.
            let wb = self.code.len() as u32;
            self.emit(a::b(0));
            let mut joins = Vector::<u32>::with_capacity(fails.len());
            for q in 0..fails.len() {
                self.here((fails[q] >> 32) as u32);
                self.mov_imm(0, fails[q] & 0xFFFFFFFF, true);
                joins.push(self.code.len() as u32);
                self.emit(a::b(0));
            }
            for q in 0..joins.len() {
                self.here(joins[q]);
            }
            self.lane_panic_call(core::lane_trap_msg(core::RV_SIMD, c, false));
            self.here(wb);
        }
    }

    // Lane `x` op `y` of rule `c` (OVF_ADD .. OVF_MUL) of `lb`-bit lanes (signed `sg`, extended to 64 bits):
    // the condition that holds when the exact result does not fit the lane; `x` keeps the wrapped result.
    fn ovf_lane(self: &mut Self, c: u8, lb: u32, sg: bool, x: u8, y: u8, z: u8, wr: u8) u32 {
        let add = c == core::SIMD_OVF_ADD || c == core::SIMD_SAT_ADD;
        let sub = c == core::SIMD_OVF_SUB || c == core::SIMD_SAT_SUB;
        if lb == 64 {
            if add || sub {
                self.emit(a::addsub_reg(true, sub as u32, true, x, x, y, 0, 0));
                if sg {
                    return a::VS;
                }
                return ast::pick(add, a::HS, a::LO);
            }
            self.emit(a::mulh(sg, z, x, y));
            self.emit(a::mul(true, x, x, y));
            if sg {
                self.emit(a::addsub_reg(true, 1, true, a::ZR, z, x, 2, 63));
            } else {
                self.emit(a::cmp_imm(true, z, 0));
            }
            return a::NE;
        }
        // Narrower lanes: the exact result in 64 bits, compared with its lane's extension.
        if add || sub {
            self.emit(a::addsub_reg(true, sub as u32, false, x, x, y, 0, 0));
        } else {
            self.emit(a::mul(true, x, x, y));
        }
        if sg {
            self.emit(a::sxt(true, wr, x, lb));
            self.emit(a::addsub_reg(true, 1, true, a::ZR, wr, x, 0, 0));
        } else {
            self.emit(a::lsr_imm(true, wr, x, lb));
            self.emit(a::cmp_imm(true, wr, 0));
        }
        return a::NE;
    }

    // Integer lane rule `c` on `x` (and `y`) of `lb`-bit lanes (signed `sg`, extended to 64 bits): the
    // result lane (of `rlt`, signed `rsg`) in `x`; a lane that traps sets `fr`.
    fn int_rule(self: &mut Self, c: u8, lb: u32, sg: bool, rlt: u8, rsg: bool, x: u8, y: u8, z: u8, wr: u8, fr: u8) {
        let lt_c = ast::pick(sg, a::LT, a::LO);
        let cssc = self.cpu().cssc;
        if c == core::SIMD_WRAP_ADD || c == core::SIMD_WRAP_SUB || c == core::SIMD_WRAP_MUL {
            let op = if c == core::SIMD_WRAP_ADD {
                O_ADD
            } else if c == core::SIMD_WRAP_SUB {
                O_SUB
            } else {
                O_MUL
            };
            self.int_lane(op, x, y, z);
        } else if c == core::SIMD_WRAP_NEG {
            self.int_lane(O_NEG, x, y, z);
        } else if c == core::SIMD_WRAP_SHL || c == core::SIMD_WRAP_SHR {
            self.emit(a::logic_imm(true, 0, y, y, a::logical_imm(lb - 1, true)));
            let s = if c == core::SIMD_WRAP_SHL {
                a::DP2_LSLV
            } else if sg {
                a::DP2_ASRV
            } else {
                a::DP2_LSRV
            };
            self.emit(a::dp2(true, s, x, x, y));
        } else if c == core::SIMD_SAT_ADD || c == core::SIMD_SAT_SUB {
            let add = c == core::SIMD_SAT_ADD;
            // The limit: a signed overflow goes the way of the operand's sign, an unsigned one up for a sum.
            let max = if sg {
                (1u64 << (lb - 1) as u64) - 1
            } else {
                trunc_bits(~0u64, lb)
            };
            let min = if sg {
                (1u64 << (lb - 1) as u64).wrapping_neg()
            } else {
                0u64
            };
            let cond = self.ovf_lane(c, lb, sg, x, y, z, wr);
            self.emit(a::cset(true, wr, cond));
            if sg {
                self.mov_imm(z, ast::pick(add, max, min), true);
                self.mov_imm(a::IP0 as u8, ast::pick(add, min, max), true);
                self.emit(a::cmp_imm(true, y, 0));
                self.emit(a::csel(true, 0, 0, z, a::IP0, z, a::LT));
            } else {
                self.mov_imm(z, ast::pick(add, max, min), true);
            }
            self.emit(a::cmp_imm(true, wr, 0));
            self.emit(a::csel(true, 0, 0, x, z, x, a::NE));
        } else if (c == core::SIMD_MIN || c == core::SIMD_MAX) && cssc {
            // The lanes are extended to 64 bits by their signedness.
            let op = ast::pick(c == core::SIMD_MIN, a::DP2_SMIN, a::DP2_SMAX) + ast::pick(sg, 0u32, 1u32);
            self.emit(a::dp2(true, op, x, x, y));
        } else if c == core::SIMD_MIN {
            self.emit(a::addsub_reg(true, 1, true, a::ZR, x, y, 0, 0));
            self.emit(a::csel(true, 0, 0, x, x, y, lt_c));
        } else if c == core::SIMD_MAX {
            self.emit(a::addsub_reg(true, 1, true, a::ZR, x, y, 0, 0));
            self.emit(a::csel(true, 0, 0, x, y, x, lt_c));
        } else if c == core::SIMD_ABS || c == core::SIMD_WRAP_ABS {
            if c == core::SIMD_ABS {
                // The lowest value has no absolute value in its lane.
                self.mov_imm(z, (1u64 << (lb - 1) as u64).wrapping_neg(), true);
                self.emit(a::addsub_reg(true, 1, true, a::ZR, x, z, 0, 0));
                self.emit(a::csel(true, 0, 1, fr, fr, fr, a::NE));
            }
            if cssc {
                self.emit(a::dp1(true, a::DP1_ABS, x, x));
            } else {
                self.emit(a::cmp_imm(true, x, 0));
                self.emit(a::csel(true, 1, 1, x, x, x, a::GE));
            }
        } else if c == core::SIMD_ABS_DIFF {
            self.emit(a::addsub_reg(true, 1, false, z, x, y, 0, 0));
            self.emit(a::addsub_reg(true, 1, false, wr, y, x, 0, 0));
            self.emit(a::addsub_reg(true, 1, true, a::ZR, x, y, 0, 0));
            self.emit(a::csel(true, 0, 0, x, z, wr, ast::pick(sg, a::GT, a::HI)));
        } else if c == core::SIMD_CLZ {
            self.emit(a::dp1(true, a::DP1_CLZ, x, x));
            if lb < 64 {
                self.emit(a::sub_imm(true, x, x, 64 - lb));
            }
        } else if c == core::SIMD_CTZ {
            if lb < 64 {
                self.emit(a::logic_imm(true, 1, x, x, a::logical_imm(1u64 << lb as u64, true)));
            }
            self.ctz64(x, x);
        } else if c == core::SIMD_POPCNT {
            self.popcnt64(x, x);
        } else if c == core::SIMD_ROTL || c == core::SIMD_ROTR {
            // (u << k | u >> (lb - k) % lb), or the reverse: the store keeps the lane's bits.
            self.emit(a::logic_imm(true, 0, y, y, a::logical_imm(lb - 1, true)));
            self.emit(a::addsub_reg(true, 1, false, z, a::ZR, y, 0, 0));
            self.emit(a::logic_imm(true, 0, z, z, a::logical_imm(lb - 1, true)));
            let (s0, s1) = if c == core::SIMD_ROTL {
                (a::DP2_LSLV, a::DP2_LSRV)
            } else {
                (a::DP2_LSRV, a::DP2_LSLV)
            };
            self.emit(a::dp2(true, s0, wr, x, y));
            self.emit(a::dp2(true, s1, x, x, z));
            self.emit(a::logic_reg(true, 1, false, x, x, wr, 0, 0));
        } else if c == core::SIMD_BITREV {
            self.emit(a::dp1(true, a::DP1_RBIT, x, x));
            if lb < 64 {
                self.emit(a::lsr_imm(true, x, x, 64 - lb));
            }
        } else if c == core::SIMD_BSWAP {
            if lb > 8 {
                self.emit(a::dp1(true, a::DP1_REV64, x, x));
                self.emit(a::lsr_imm(true, x, x, 64 - lb));
            }
        } else if c == core::SIMD_NARROW_CHECKED || c == core::SIMD_NARROW_SAT {
            self.narrow_lane(c == core::SIMD_NARROW_SAT, lb, sg, type_bits(rlt, 8), rsg, x, z, wr, fr);
        }
    }

    // A lane `x` of `lb` bits (signed `sg`, extended) to `rw` bits (signed `rsg`): saturated (`sat`), else
    // kept when it fits and failing `fr` when not.
    fn narrow_lane(self: &mut Self, sat: bool, lb: u32, sg: bool, rw: u32, rsg: bool, x: u8, z: u8, wr: u8, fr: u8) {
        let rmax = if rsg {
            (1u64 << (rw - 1) as u64) - 1
        } else {
            trunc_bits(~0u64, rw)
        };
        let rmin = if rsg {
            (1u64 << (rw - 1) as u64).wrapping_neg()
        } else {
            0u64
        };
        // `x` above 2^63 only for an unsigned 64-bit lane: its top bit, taken as a value, is positive.
        let huge_u = !sg && lb == 64;
        if !sat {
            // Fits: the range test in 64 bits, a value above 2^63 only into an unsigned 64-bit lane.
            // `csinc` counts a failure where the fitting condition is false.
            if rsg {
                if rw < 64 {
                    self.emit(a::sxt(true, wr, x, rw));
                    self.emit(a::addsub_reg(true, 1, true, a::ZR, wr, x, 0, 0));
                    self.emit(a::csel(true, 0, 1, fr, fr, fr, a::EQ));
                }
                if huge_u {
                    self.emit(a::cmp_imm(true, x, 0));
                    self.emit(a::csel(true, 0, 1, fr, fr, fr, a::GE));
                }
            } else {
                if sg {
                    self.emit(a::cmp_imm(true, x, 0));
                    self.emit(a::csel(true, 0, 1, fr, fr, fr, a::GE));
                }
                if rw < 64 {
                    self.emit(a::lsr_imm(true, wr, x, rw));
                    self.emit(a::cmp_imm(true, wr, 0));
                    self.emit(a::csel(true, 0, 1, fr, fr, fr, a::EQ));
                }
            }
            return;
        }
        // Saturate: a negative signed value into an unsigned lane is 0, then the range clamps.
        if sg && !rsg {
            self.emit(a::cmp_imm(true, x, 0));
            self.emit(a::csel(true, 0, 0, x, x, a::ZR, a::GE));
        }
        self.mov_imm(z, rmax, true);
        self.emit(a::addsub_reg(true, 1, true, a::ZR, x, z, 0, 0));
        self.emit(a::csel(true, 0, 0, x, z, x, ast::pick(sg, a::GT, a::HI)));
        if sg && rsg {
            self.mov_imm(z, rmin, true);
            self.emit(a::addsub_reg(true, 1, true, a::ZR, x, z, 0, 0));
            self.emit(a::csel(true, 0, 0, x, z, x, a::LT));
        }
    }

    // Float lane rule `c` (C's form: `num`, VOP_NUM) on lane `k` (lanes of `lt`): the result lane stored at
    // sp + `d`, or a mask bit into `mk`.
    fn float_rule(
        self: &mut Self,
        c: u8,
        num: bool,
        k: u32,
        ops: &[Value; 4],
        tys: &[u8; 4],
        lt: u8,
        mk: u8,
        d: i64,
        x: u8,
        y: u8,
        wr: u8,
        fa: u8,
        fb: u8,
        fc: u8,
    ) {
        let dd = lt == T_F64;
        let lb = type_bits(lt, 8);
        let sb = 1u64 << (lb - 1) as u64;
        if c == core::SIMD_COPYSIGN || c == core::SIMD_IS_SIGN_NEG {
            self.ld_lane(x, ops[0], k, lt, false, true);
            if c == core::SIMD_IS_SIGN_NEG {
                self.emit(a::logic_imm(true, 3, a::ZR, x, a::logical_imm(sb, true)));
                self.mask_bit(mk, a::NE, k, wr);
                return;
            }
            self.ld_lane(y, ops[1], k, lt, false, true);
            self.emit(a::logic_imm(true, 0, x, x, a::logical_imm(sb - 1, true)));
            self.emit(a::logic_imm(true, 0, y, y, a::logical_imm(sb, true)));
            self.emit(a::logic_reg(true, 1, false, x, x, y, 0, 0));
            self.st_lane(x, d, k, lt, true);
            return;
        }
        self.ld_lane(fa, ops[0], k, lt, false, false);
        if c >= core::SIMD_CMP_EQ && c <= core::SIMD_CMP_GE {
            self.ld_lane(fb, ops[1], k, lt, false, false);
            self.emit(a::fcmp(dd, fa - V0, fb - V0));
            self.mask_bit(mk, float_cond(c), k, wr);
            return;
        }
        if c >= core::SIMD_IS_NAN && c <= core::SIMD_IS_SUBNORMAL {
            let minn = ast::pick(dd, 0x0010000000000000u64, 0x00800000u64);
            let maxf = ast::pick(dd, 0x7FEFFFFFFFFFFFFFu64, 0x7F7FFFFFu64);
            if c == core::SIMD_IS_NAN {
                self.emit(a::fcmp(dd, fa - V0, fa - V0));
                self.mask_bit(mk, a::VS, k, wr);
                return;
            }
            self.emit(a::fp1(dd, a::FP_ABS, fa - V0, fa - V0));
            if c == core::SIMD_IS_SUBNORMAL {
                // Not 0 and below the least normal (a NaN compares unordered: neither).
                self.fconst(fb, dd, minn);
                self.emit(a::fcmp(dd, fa - V0, fb - V0));
                self.emit(a::cset(true, y, a::MI));
                self.emit(a::fmov_gv(dd, true, fb - V0, a::ZR));
                self.emit(a::fcmp(dd, fa - V0, fb - V0));
                self.emit(a::csel(true, 0, 0, y, y, a::ZR, a::NE));
                self.emit(a::logic_reg(true, 1, false, mk, mk, y, 0, k));
                return;
            }
            self.fconst(fb, dd, maxf);
            self.emit(a::fcmp(dd, fa - V0, fb - V0));
            if c == core::SIMD_IS_INF {
                self.mask_bit(mk, a::GT, k, wr);
                return;
            }
            if c == core::SIMD_IS_FINITE {
                self.mask_bit(mk, a::LS, k, wr);
                return;
            }
            // Normal: at most the greatest finite and at least the least normal.
            self.emit(a::cset(true, y, a::LS));
            self.fconst(fb, dd, minn);
            self.emit(a::fcmp(dd, fa - V0, fb - V0));
            self.emit(a::csel(true, 0, 0, y, y, a::ZR, a::GE));
            self.emit(a::logic_reg(true, 1, false, mk, mk, y, 0, k));
            return;
        }
        if c == core::SIMD_FMA {
            self.ld_lane(fb, ops[1], k, lt, false, false);
            self.ld_lane(fc, ops[2], k, lt, false, false);
            self.emit(a::fmadd(dd, false, fa - V0, fa - V0, fb - V0, fc - V0));
        } else if c == core::SIMD_MIN || c == core::SIMD_MAX || c == core::SIMD_MINIMUM || c == core::SIMD_MAXIMUM {
            self.ld_lane(fb, ops[1], k, lt, false, false);
            let lo = c == core::SIMD_MIN || c == core::SIMD_MINIMUM;
            self.fminmax(dd, lo, c >= core::SIMD_MINIMUM, true, fa, fa, fb, fc);
        } else {
            let f = if c == core::SIMD_ABS {
                a::FP_ABS
            } else if c == core::SIMD_SQRT {
                a::FP_SQRT
            } else if c == core::SIMD_CEIL {
                a::FP_RINTP
            } else if c == core::SIMD_FLOOR {
                a::FP_RINTM
            } else if c == core::SIMD_TRUNC {
                a::FP_RINTZ
            } else if c == core::SIMD_ROUND_EVEN && num {
                a::FP_RINTA
            } else if c == core::SIMD_ROUND_EVEN {
                a::FP_RINTN
            } else {
                a::FP_NEG
            };
            self.emit(a::fp1(dd, f, fa - V0, fa - V0));
        }
        let _ = tys;
        self.st_lane(fa, d, k, lt, false);
    }

    // The float min (`lo`) or max of registers `a` and `b` into `d` (which may be `a`), by the evaluator's
    // `fminmax`, the operands' bits kept: with `nan` a NaN operand is the result (`a` first); else a NaN
    // gives the other operand, and two give `a`, quieted when `quiet`. `t` is a scratch register.
    fn fminmax(self: &mut Self, dd: bool, lo: bool, nan: bool, quiet: bool, d: u8, a: u8, b: u8, t: u8) {
        let (dv, av, bv, tv) = ((d - V0) as u32, (a - V0) as u32, (b - V0) as u32, (t - V0) as u32);
        if nan {
            self.emit(a::fp2(dd, ast::pick(lo, a::FP_MIN, a::FP_MAX), tv, av, bv));
            self.emit(a::fcmp(dd, bv, bv));
            self.emit(a::fcsel(dd, tv, bv, tv, a::VS));
            self.emit(a::fcmp(dd, av, av));
            self.emit(a::fcsel(dd, dv, av, tv, a::VS));
            return;
        }
        // y = b, or a when b is a NaN; x = a, or y when a is a NaN: one NaN leaves the other operand twice.
        let f = ast::pick(lo, a::FP_MINNM, a::FP_MAXNM);
        self.emit(a::fcmp(dd, bv, bv));
        self.emit(a::fcsel(dd, tv, av, bv, a::VS));
        self.emit(a::fcmp(dd, av, av));
        self.emit(a::fcsel(dd, dv, tv, av, a::VS));
        if quiet {
            self.emit(a::fp2(dd, f, dv, dv, tv));
            return;
        }
        // Two NaNs leave x = a: kept as it is.
        self.emit(a::fp2(dd, f, tv, dv, tv));
        self.emit(a::fcmp(dd, dv, dv));
        self.emit(a::fcsel(dd, dv, dv, tv, a::VS));
    }

    // `cast_changed` lane `k`: whether casting lane `a` of operand 0 (signed `bs`) to lane `d` of operand 1
    // (signed `rs`) changed its value, or `a` is a NaN, as a bit of `mk` (the evaluator's `lane_changed`).
    fn lane_changed(
        self: &mut Self,
        mk: u8,
        k: u32,
        ops: &[Value; 4],
        tys: &[u8; 4],
        bs: bool,
        rs: bool,
        x: u8,
        y: u8,
        z: u8,
        wr: u8,
        fa: u8,
        fb: u8,
    ) {
        let bt = lane_type(tys[0]);
        let rt = lane_type(tys[1]);
        let ff = is_float(bt);
        let tf = is_float(rt);
        // The float registers: the lanes need them even for integer lanes.
        let va = if fa == NOREG {
            V0 + 30
        } else {
            fa
        };
        let vb = if fb == NOREG {
            V0 + 31
        } else {
            fb
        };
        if ff && tf {
            // Both in f64: unordered or not equal.
            self.ld_lane(va, ops[0], k, bt, false, false);
            self.ld_lane(vb, ops[1], k, rt, false, false);
            if bt == T_F32 {
                self.emit(a::fcvt(true, va - V0, va - V0));
            }
            if rt == T_F32 {
                self.emit(a::fcvt(true, vb - V0, vb - V0));
            }
            self.emit(a::fcmp(true, va - V0, vb - V0));
            self.mask_bit(mk, a::NE, k, wr);
            return;
        }
        if !ff && !tf {
            // Integers: the source value does not fit the result lane.
            self.ld_lane(x, ops[0], k, bt, bs, false);
            self.mov_imm(wr, 0, true);
            self.narrow_lane(false, type_bits(bt, 8), bs, type_bits(rt, 8), rs, x, z, y, wr);
            self.emit(a::cmp_imm(true, wr, 0));
            self.mask_bit(mk, a::NE, k, wr);
            return;
        }
        // A float and an integer: the integer side's range [lo, hi) as f64 bounds.
        let ib = ast::pick(ff, rt, bt);
        let isg = ast::pick(ff, rs, bs);
        let iw = type_bits(ib, 8) - isg as u32;
        let hi = 1023u64 + iw as u64 << 52;
        let lo = if isg {
            hi | 1u64 << 63
        } else {
            0u64
        };
        // `y` = 1 when out of range or not integral.
        if ff {
            self.ld_lane(va, ops[0], k, bt, false, false);
            if bt == T_F32 {
                self.emit(a::fcvt(true, va - V0, va - V0));
            }
        } else {
            self.ld_lane(vb, ops[1], k, rt, false, false);
            if rt == T_F32 {
                self.emit(a::fcvt(true, vb - V0, vb - V0));
            }
            self.emit(a::fmov(true, va - V0, vb - V0));
        }
        // va >= lo && va < hi (false for a NaN).
        self.fconst(vb, true, lo);
        self.emit(a::fcmp(true, va - V0, vb - V0));
        self.emit(a::cset(true, y, a::GE));
        self.fconst(vb, true, hi);
        self.emit(a::fcmp(true, va - V0, vb - V0));
        self.emit(a::csel(true, 0, 0, y, y, a::ZR, a::MI));
        if ff {
            // And integral: trunc(x) == x.
            self.emit(a::fp1(true, a::FP_RINTZ, vb - V0, va - V0));
            self.emit(a::fcmp(true, va - V0, vb - V0));
        } else {
            // And the integer back equals the source.
            self.ld_lane(x, ops[0], k, bt, bs, false);
            self.emit(a::fcvtz(true, true, bs, z, va - V0));
            self.emit(a::addsub_reg(true, 1, true, a::ZR, z, x, 0, 0));
        }
        self.emit(a::csel(true, 0, 0, y, y, a::ZR, a::EQ));
        // Changed when not (in range and exact).
        self.emit(a::logic_imm(true, 2, y, y, a::logical_imm(1, true)));
        self.emit(a::logic_reg(true, 1, false, mk, mk, y, 0, k));
    }

    // `load`, `store` and their raw forms: the vector's bytes from or to the slice's pointer at the
    // checked start, or the pointer.
    fn vmem(self: &mut Self, i: u32, t: Inst, c: u8, ops: &[Value; 4], tys: &[u8; 4]) {
        let raw = c == core::SIMD_LOAD_RAW || c == core::SIMD_STORE_RAW;
        let load = c == core::SIMD_LOAD || c == core::SIMD_LOAD_RAW;
        let vt = if load {
            t.ty
        } else if raw {
            tys[1]
        } else {
            tys[2]
        };
        let eb = type_bytes(lane_type(vt), 8);
        let nb = type_bytes(vt, 8);
        let p = self.tmp(false);
        if raw {
            let r0 = self.reg(ops[0]);
            self.emit(a::mov_reg(true, p, r0));
        } else {
            let (base, off) = self.addr(ops[0], 0);
            self.mem(a::M_X, true, p, base, off);
            let st = self.reg(ops[1]);
            self.emit(a::addsub_reg(true, 0, false, p, p, st, 0, eb.trailing_zeros() as u32));
        }
        let vv = if raw {
            ops[1]
        } else {
            ops[2]
        };
        if load && in_vreg(vt) {
            let rd = self.vec_def(i);
            self.mem(mkind(vt, true), true, rd, p, 0);
        } else if load {
            let d = self.cr.mdef(i);
            self.copy_mem(a::SP, d, p, 0, nb);
        } else if in_vreg(vt) {
            let r = self.vec_use(vv, V0 + 30);
            self.mem(mkind(vt, false), false, r, p, 0);
        } else {
            let (bv, ov) = self.mloc(vv);
            self.copy_mem(p, 0, bv, ov, nb);
        }
    }

    // The masked, partial and gather forms (the evaluator's `vmem_masked`): every active lane is checked
    // before the first access, the lowest failing one traps; an inactive lane never touches its element.
    // Whether unchecked gather `t` of `b` (place, indexes, mask, fallback) runs in v registers: its
    // indexes and result each one register of integer indexes of 4 or 8 bytes.
    const fn gather_reg(b: &Body, t: Inst) bool {
        if t.b != 4 {
            return false;
        }
        let it = b.type_of(b.pool[(t.a + 1) as usize]);
        return in_vreg(t.ty) && in_vreg(it) && lanes(it) == lanes(t.ty) && type_bytes(lane_type(it), 8) >= 4;
    }

    // Whether masked access `t` of `b` through a pointer (pointer, mask, vector) runs in a v register.
    const fn masked_reg(b: &Body, t: Inst) bool {
        return t.b == 3 && in_vreg(b.type_of(b.pool[(t.a + 2) as usize]));
    }

    // Whether vector operation `t` of `b` is a masked access `vmem_masked` runs in general registers: five
    // temporaries and up to three operands.
    const fn masked_gp(b: &Body, t: Inst) bool {
        let code = (t.aux & VOP_CODE) as u32;
        if t.op != O_VOP || code < core::OP_SIMD || code >= core::OP_CMP_LANES {
            return false;
        }
        let c = (code - core::OP_SIMD) as u8;
        let rule = core::simd_op(c).rule;
        if rule != core::SR_MLOAD && rule != core::SR_MSTORE {
            return false;
        }
        let ptr = c == core::SIMD_LOAD_MASKED_PTR || c == core::SIMD_STORE_MASKED_PTR;
        return !(ptr && Gen::masked_reg(b, t) || c == core::SIMD_GATHER_UNCHECKED && Gen::gather_reg(b, t));
    }

    // Masked load (into vector `i`, from the fallback's copy) or `store` through a pointer (`masked_reg`):
    // per lane the mask sets (each without a test for a constant mask), the lane's bytes through a
    // general register and INS or UMOV; lane 0 by LD1 or ST1 of one lane at the pointer.
    fn masked_in_reg(self: &mut Self, i: u32, store: bool, ops: &[Value; 4], tys: &[u8; 4]) {
        if (ops[1] & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[ops[1] as usize] {
            self.masked_pred(i, store, ops, tys);
            return;
        }
        let vt = tys[2];
        let lt = lane_type(vt);
        let eb = type_bytes(lt, 8);
        let n = lanes(vt);
        let nb = type_bytes(vt, 8);
        let mut mc: u64 = 0;
        let known = self.cr.const_of(ops[1], &mut mc);
        let act = if known {
            NOREG
        } else {
            self.reg(ops[1])
        };
        let p = self.reg(ops[0]);
        let x = self.tmp(false);
        let rv = self.vec_use(ops[2], V0 + 31);
        let rd = if store {
            rv
        } else {
            let r = self.vec_def(i);
            if r != rv {
                self.emit(a::vmov(nb == 16, r - V0, rv - V0));
            }
            r
        };
        for k in 0..n {
            if known && (mc >> k as u64 & 1) == 0 {
                continue;
            }
            let w0 = self.code.len() as u32;
            if !known {
                self.emit(a::tbz(false, act, k, 0));
            }
            let im = (k << 1 | 1) << eb.trailing_zeros() as u32;
            if k == 0 {
                // Lane 0 is at the pointer itself: LD1 or ST1 of the one lane (0D40 or 0D00, the lane's size
                // in its opcode and size fields), no general register between.
                let sz: [u32; 4] = [0x0000, 0x4000, 0x8000, 0x8400];
                self.emit(
                    0x0D000000 | a::on(!store, 1u32 << 22) | unsafe sz[eb.trailing_zeros()] | p as u32 << 5 | (rd - V0) as u32,
                );
            } else if store {
                // UMOV x, rd.T[k]; its bytes at p + k * eb.
                self.emit(0x0E003C00 | a::on(eb == 8, 1u32 << 30) | im << 16 | (rd - V0) as u32 << 5 | x as u32);
                self.mem(lane_st(lt, true), false, x, p, k * eb);
            } else {
                self.mem(lane_ld(lt, false, true), true, x, p, k * eb);
                self.emit(0x4E001C00 | im << 16 | x as u32 << 5 | (rd - V0) as u32);
            }
            if !known {
                self.here(w0);
            }
        }
    }

    // Masked load (into vector `i`) or `store` through a pointer whose mask an SVE predicate governs
    // (`lv::FOLD_PRED`, `pred_mask`): PTRUE of the vector's lanes into p7, then into p0 the lane comparison
    // whose bits the mask is (`SVE_CMP`), or CMPNE of the lane mask's lanes, unless p0 holds them already
    // (`pv`); then LD1 (a lane mask's fallback lanes where it is 0, by BIF) or ST1.
    fn masked_pred(self: &mut Self, i: u32, store: bool, ops: &[Value; 4], tys: &[u8; 4]) {
        let vt = tys[2];
        let nb = type_bytes(vt, 8);
        let sz = type_bytes(lane_type(vt), 8).trailing_zeros() as u32;
        let n = lanes(vt);
        let (c, v, w) = pred_mask(self.cr.b(), self.cr.b().insts[i as usize]);
        let rm = self.vec_use(v, V0 + 30) as u32 - V0 as u32;
        let p = self.reg(ops[0]) as u32;
        if self.pv != ops[1] || self.psz != sz || self.calls_in(self.pat, self.code.len() as u32) {
            self.set_pred(c, v, w, sz, n);
            self.pv = ops[1];
        }
        if store {
            let rv = self.vec_use(ops[2], V0 + 31);
            self.emit(a::sve_st1(sz, rv - V0, 0, p));
            return;
        }
        if zero_vec(self.cr.b(), ops[2]) {
            let rd = self.vec_def(i);
            self.emit(a::sve_ld1(sz, rd - V0, 0, p));
            return;
        }
        let rf = self.vec_use(ops[2], V0 + 31);
        let x = self.tmp(true);
        self.emit(a::sve_ld1(sz, x - V0, 0, p));
        // BIF x, rf, rm: rf's lanes where rm's are 0.
        self.emit(0x2EE01C00 | a::on(nb == 16, 1u32 << 30) | rm << 16 | (rf - V0) as u32 << 5 | (x - V0) as u32);
        let rd = self.vec_def(i);
        if rd != x {
            self.emit(a::vmov(nb == 16, rd - V0, x - V0));
        }
    }

    // Unchecked gather `ops` (`gather_reg`) into vector `i`: the fallback's copy, then per lane the mask
    // allows (every lane for a constant mask of all of them) the index by UMOV, the element's load and
    // INS into its lane.
    fn gather_in_reg(self: &mut Self, i: u32, ops: &[Value; 4], tys: &[u8; 4]) {
        let vt = tys[3];
        let lt = lane_type(vt);
        let eb = type_bytes(lt, 8);
        let ib = type_bytes(lane_type(tys[1]), 8);
        let n = lanes(vt);
        let nb = type_bytes(vt, 8);
        let mut mc: u64 = 0;
        let all = trunc_bits(~0u64, n);
        let act = if self.cr.const_of(ops[2], &mut mc) && (mc & all) == all {
            NOREG
        } else {
            self.reg(ops[2])
        };
        let r0 = self.reg(ops[0]);
        let p = self.tmp(false);
        self.mem(a::M_X, true, p, r0, 0);
        let ix = self.tmp(false);
        let x = self.tmp(false);
        let ri = self.vec_use(ops[1], V0 + 30) as u32 - V0 as u32;
        let rf = self.vec_use(ops[3], V0 + 31);
        let rd = self.vec_def(i);
        if rd != rf {
            self.emit(a::vmov(nb == 16, rd - V0, rf - V0));
        }
        let s = eb.trailing_zeros() as u32;
        for k in 0..n {
            let w0 = self.code.len() as u32;
            if act != NOREG {
                self.emit(a::tbz(false, act, k, 0));
            }
            // UMOV ix, ri.T[k]; the element at p + (ix << s); INS rd.T[k] from it.
            let im = (k << 1 | 1) << ib.trailing_zeros() as u32;
            self.emit(0x0E003C00 | a::on(ib == 8, 1u32 << 30) | im << 16 | ri << 5 | ix as u32);
            self.emit(a::addsub_reg(true, 0, false, x, p, ix, 0, s));
            self.mem(lane_ld(lt, false, true), true, x, x, 0);
            let em = (k << 1 | 1) << eb.trailing_zeros() as u32;
            self.emit(0x4E001C00 | em << 16 | x as u32 << 5 | (rd - V0) as u32);
            if act != NOREG {
                self.here(w0);
            }
        }
    }

    fn vmem_masked(self: &mut Self, i: u32, t: Inst, c: u8, ops: &[Value; 4], tys: &[u8; 4]) {
        let op = core::simd_op(c);
        let ar = op.arity as usize;
        let store = op.rule == core::SR_MSTORE;
        let vt = unsafe tys[ar - 1];
        let vv = unsafe ops[ar - 1];
        let lt = lane_type(vt);
        let eb = type_bytes(lt, 8);
        let n = lanes(vt);
        let ptrs = c == core::SIMD_GATHER_PTR || c == core::SIMD_SCATTER_PTR;
        let gat = c == core::SIMD_GATHER || c == core::SIMD_SCATTER || c == core::SIMD_GATHER_UNCHECKED;
        let sl = c < core::SIMD_GATHER_PTR;
        let cs = c == core::SIMD_COMPRESS_STORE;
        let p = self.tmp(false);
        let len = self.tmp(false);
        let act = self.tmp(false);
        let x = self.tmp(false);
        let ix = self.tmp(false);
        let r0 = self.reg(ops[0]);
        if sl {
            self.mem(a::M_X, true, p, r0, 0);
            self.mem(a::M_X, true, len, r0, 8);
        } else {
            self.emit(a::mov_reg(true, p, r0));
        }
        let st = if sl && !gat {
            self.reg(ops[1])
        } else {
            NOREG
        };
        let all = trunc_bits(~0u64, n);
        if c == core::SIMD_LOAD_OR {
            // The lanes below len - start, none when start is past len.
            self.emit(a::addsub_reg(true, 1, true, x, len, st, 0, 0));
            self.mov_imm(act, 1, true);
            self.emit(a::dp2(true, a::DP2_LSLV, act, act, x));
            self.emit(a::sub_imm(true, act, act, 1));
            self.mov_imm(ix, all, true);
            self.emit(a::cmp_imm(true, x, n));
            self.emit(a::csel(true, 0, 0, act, ix, act, a::HS));
            self.emit(a::addsub_reg(true, 1, true, a::ZR, len, st, 0, 0));
            self.emit(a::csel(true, 0, 0, act, act, a::ZR, a::HS));
        } else {
            let m = self.reg(unsafe ops[ar - 2]);
            if n < 64 {
                self.emit(a::logic_imm(true, 0, act, m, a::logical_imm(all, true)));
            } else {
                self.emit(a::mov_reg(true, act, m));
            }
        }
        if cs && (t.aux & VOP_UNCHECKED) == 0 {
            // The packed lanes must fit from start.
            self.popcnt64(x, act);
            let w0 = self.code.len() as u32;
            self.emit(a::addsub_reg(true, 1, true, ix, len, st, 0, 0));
            self.emit(a::bcond(a::LO, 0));
            self.emit(a::addsub_reg(true, 1, true, a::ZR, ix, x, 0, 0));
            let w1 = self.code.len() as u32;
            self.emit(a::bcond(a::HS, 0));
            self.here(w0 + 1);
            self.emit(a::mov_reg(true, a::IP0, x));
            self.emit(a::mov_reg(true, a::IP1, st));
            self.emit(a::mov_reg(true, 2, len));
            self.emit(a::mov_reg(true, 0, a::IP0));
            self.emit(a::mov_reg(true, 1, a::IP1));
            self.call_rt("__sc_vec_bounds");
            self.here(w1);
        }
        let unchecked = c == core::SIMD_GATHER_UNCHECKED;
        if sl && !cs && !unchecked {
            for k in 0..n {
                let w0 = self.code.len() as u32;
                self.emit(a::tbz(false, act, k, 0));
                if gat {
                    self.ld_lane(ix, ops[1], k, lane_type(tys[1]), false, false);
                    self.emit(a::addsub_reg(true, 1, true, a::ZR, ix, len, 0, 0));
                    let w1 = self.code.len() as u32;
                    self.emit(a::bcond(a::LO, 0));
                    self.lane_oob(k, ix, len, false);
                    self.here(w1);
                } else {
                    // start + k < len, without overflow: start <= len and k < len - start.
                    self.emit(a::addsub_reg(true, 1, true, ix, len, st, 0, 0));
                    let w1 = self.code.len() as u32;
                    self.emit(a::bcond(a::LO, 0));
                    self.emit(a::cmp_imm(true, ix, k));
                    let w2 = self.code.len() as u32;
                    self.emit(a::bcond(a::HI, 0));
                    self.here(w1);
                    self.lane_oob(k, st, len, true);
                    self.here(w2);
                }
                self.here(w0);
            }
        }
        // A load starts from the fallback lanes.
        let mut d: i64 = 0;
        if !store {
            d = self.cr.mdef(i);
            let (bf, of) = self.mloc(vv);
            self.copy_mem(a::SP, d, bf, of, type_bytes(vt, 8));
        }
        let lk = lane_ld(lt, false, true);
        let sk = lane_st(lt, true);
        let s = eb.trailing_zeros() as u32;
        if cs {
            self.emit(a::mov_reg(true, ix, st));
        }
        for k in 0..n {
            let w0 = self.code.len() as u32;
            self.emit(a::tbz(false, act, k, 0));
            // The element's address into `ix` (with `p`), or for the pointer forms lane k's pointer.
            let base = if ptrs {
                self.mem(a::M_X, true, ix, p, k * 8);
                ix
            } else {
                p
            };
            if !ptrs {
                if gat {
                    self.ld_lane(ix, ops[1], k, lane_type(tys[1]), false, false);
                } else if !cs {
                    if sl {
                        self.emit(a::add_imm(true, ix, st, k));
                    } else {
                        self.mov_imm(ix, k, true);
                    }
                }
            }
            if store {
                self.ld_lane(x, vv, k, lt, false, true);
                if ptrs {
                    self.emit(a::ldst_uimm(sk, false, x, base, 0));
                } else {
                    self.emit(a::ldst_reg(sk, false, x, base, ix, s != 0));
                }
            } else {
                if ptrs {
                    self.emit(a::ldst_uimm(lk, true, x, base, 0));
                } else {
                    self.emit(a::ldst_reg(lk, true, x, base, ix, s != 0));
                }
                self.st_lane(x, d, k, lt, true);
            }
            if cs {
                self.emit(a::add_imm(true, ix, ix, 1));
            }
            self.here(w0);
        }
        if cs && t.ty != T_NONE {
            // The active lane count. The length's temporary is free again (the bounds check read it last):
            // with it the five temporaries, the three operands and the count would be nine registers, one
            // more than an instruction takes (`need`).
            self.cr.tmps &= ~bit(len);
            let rd = self.def(i);
            self.emit(a::addsub_reg(true, 1, false, rd, ix, st, 0, 0));
        }
    }

    // The bounds trap of lane `k`: element `x` (+ k from start when `start`) of `len`.
    fn lane_oob(self: &mut Self, k: u32, x: u8, len: u8, start: bool) {
        self.emit(a::mov_reg(true, a::IP0, x));
        self.emit(a::mov_reg(true, a::IP1, len));
        self.mov_imm(0, k, true);
        self.emit(a::mov_reg(true, 1, a::IP0));
        self.emit(a::mov_reg(true, 2, a::IP1));
        self.mov_imm(3, start as u64, true);
        self.call_rt("__sc_lane_bounds");
    }

    // A direct call of runtime function `name` (its arguments placed).
    fn call_rt(self: &mut Self, name: str) {
        let s = self.cr.obj().sym(name);
        self.reloc(a::R_BRANCH26, s, 0);
        self.emit(a::bl(0));
    }
}

// The condition of integer comparison rule `c` (SIMD_CMP_EQ .. SIMD_CMP_GE) after `cmp`.

// The condition of float comparison rule `c` after `fcmp`: ordered, but `!=` holds for a NaN.
// The LIR condition (`C_*`) of lane comparison `c` (`SIMD_CMP_*`) of lanes signed `sg` or of floats `fl`:
// the float ones ordered but `ne`.

const fn float_cond(c: u8) u32 {
    if c == core::SIMD_CMP_EQ {
        return a::EQ;
    }
    if c == core::SIMD_CMP_NE {
        return a::NE;
    }
    if c == core::SIMD_CMP_LT {
        return a::MI;
    }
    if c == core::SIMD_CMP_LE {
        return a::LS;
    }
    return ast::pick(c == core::SIMD_CMP_GT, a::GT, a::GE);
}

extend Gen {
    // The reductions and `dot` (the evaluator's `vreduce`): a left-to-right fold, the halving tree, the
    // lowest extreme lane, or the exact-result test; the result into instruction `i`'s register.
    fn vreduce(self: &mut Self, i: u32, t: Inst, c: u8, sg: bool, ops: &[Value; 4], tys: &[u8; 4]) {
        let vt = tys[0];
        let lt = lane_type(vt);
        let n = lanes(vt);
        let x = self.tmp(false);
        let y = self.tmp(false);
        let z = self.tmp(false);
        if c == core::SIMD_REDUCE_ADD_OVF || c == core::SIMD_REDUCE_MUL_OVF {
            self.reduce_ovf(i, c == core::SIMD_REDUCE_ADD_OVF, ops[0], lt, sg, x, y, z);
            return;
        }
        if c >= core::SIMD_ARG_MIN && c <= core::SIMD_ARG_MAX_NUM {
            self.reduce_arg(i, c == core::SIMD_ARG_MIN || c == core::SIMD_ARG_MIN_NUM, ops[0], lt, sg, x, y, z);
            return;
        }
        // The accumulator's type: the result's (`dot` widens each product to it).
        let at = t.ty;
        let add = c == core::SIMD_REDUCE_ADD || c == core::SIMD_REDUCE_ADD_ORD || c == core::SIMD_REDUCE_ADD_TREE || c == core::SIMD_DOT;
        let mul = c == core::SIMD_REDUCE_MUL || c == core::SIMD_REDUCE_MUL_ORD || c == core::SIMD_REDUCE_MUL_TREE;
        let dot = c == core::SIMD_DOT;
        if is_float(lt) {
            self.reduce_float(i, c, add, mul, dot, at, ops, lt, n);
            return;
        }
        let acc = self.tmp(false);
        if dot {
            self.emit(a::mov_reg(true, acc, a::ZR));
        } else {
            self.ld_lane(acc, ops[0], 0, lt, sg, false);
        }
        let from: u32 = ast::pick(dot, 0, 1);
        let lt_c = ast::pick(sg, a::LT, a::LO);
        for k in from..n {
            self.ld_lane(x, ops[0], k, lt, sg, false);
            if dot {
                self.ld_lane(y, ops[1], k, lt, sg, false);
                self.emit(a::madd(true, false, acc, x, y, acc));
            } else if c == core::SIMD_REDUCE_AND || c == core::SIMD_REDUCE_OR || c == core::SIMD_REDUCE_XOR {
                self.emit(a::logic_reg(true, c - core::SIMD_REDUCE_AND, false, acc, acc, x, 0, 0));
            } else if add {
                self.emit(a::addsub_reg(true, 0, false, acc, acc, x, 0, 0));
            } else if mul {
                self.emit(a::mul(true, acc, acc, x));
            } else if self.cpu().cssc {
                // FEAT_CSSC: the lanes are extended to 64 bits by their signedness.
                let op = ast::pick(c == core::SIMD_REDUCE_MIN, a::DP2_SMIN, a::DP2_SMAX) + ast::pick(sg, 0u32, 1u32);
                self.emit(a::dp2(true, op, acc, acc, x));
            } else {
                // min takes a lane below the accumulator, max one not below: both stay extended.
                self.emit(a::addsub_reg(true, 1, true, a::ZR, x, acc, 0, 0));
                if c == core::SIMD_REDUCE_MIN {
                    self.emit(a::csel(true, 0, 0, acc, x, acc, lt_c));
                } else {
                    self.emit(a::csel(true, 0, 0, acc, acc, x, lt_c));
                }
            }
        }
        let rd = self.def(i);
        self.emit(a::mov_reg(true, rd, acc));
    }

    // Integer reduction `c` (`reduce_add`, `reduce_min`, `reduce_max`, signed `sg`) `t` (instruction `i`) of
    // vector `v` of type `vt` (8 or 16 bytes) into a result of its lane type, in v registers: ADDV, SMAXV,
    // UMAXV, SMINV or UMINV across the lanes (the pairwise ADDP, SMAXP and the like for two), then UMOV of
    // lane 0, which zero-extends it; an `and`, `or` or `xor` in `reduce_bits`; a float `reduce_add_tree` of
    // up to four lanes by halves. Whether it did: not for other float reductions, nor for a minimum or
    // maximum of 8-byte lanes.
    fn reduce_reg(self: &mut Self, i: u32, t: Inst, c: u8, sg: bool, v: Value, vt: u8) bool {
        let lt = lane_type(vt);
        let eb = type_bytes(lt, 8);
        let nb = type_bytes(vt, 8);
        let n = nb / eb;
        if !reduce_in_reg(c, vt, t.ty) {
            return false;
        }
        if c == core::SIMD_REDUCE_AND || c == core::SIMD_REDUCE_OR || c == core::SIMD_REDUCE_XOR {
            self.reduce_bits(i, c, v, eb, nb);
            return true;
        }
        let s = (self.vec_use(v, V0 + 31) - V0) as u32;
        if is_float(lt) {
            // The sum by halves: of four lanes the high pair (EXT into v30) plus the low one (FADD .2S),
            // then the two lanes' pairwise sum (FADDP), as of two.
            let mut p = s;
            if n == 4 {
                self.emit(0x6E000000 | s << 16 | 8 << 11 | s << 5 | 30);
                self.emit(0x0E20D400 | 30 << 16 | s << 5 | 30);
                p = 30;
            }
            let rd = (self.def(i) - V0) as u32;
            self.emit(0x7E30D800 | (eb == 8) as u32 << 22 | p << 5 | rd);
            return true;
        }
        if n == 2 && eb == 8 {
            self.emit(0x5EF1B800 | s << 5 | 31); // ADDP Dd, Vn.2D
        } else if n == 2 {
            // ADDP, SMAXP, UMAXP, SMINP or UMINP Vd.2S of the vector with itself.
            let pw: u32 = if c == core::SIMD_REDUCE_ADD {
                0x0E20BC00
            } else if c == core::SIMD_REDUCE_MAX {
                a::on(!sg, 0x20000000) | 0x0E20A400
            } else {
                a::on(!sg, 0x20000000) | 0x0E20AC00
            };
            self.emit(pw | vsize(eb) << 22 | s << 16 | s << 5 | 31);
        } else {
            let base: u32 = if c == core::SIMD_REDUCE_ADD {
                0x0E31B800
            } else if c == core::SIMD_REDUCE_MAX {
                a::on(!sg, 0x20000000) | 0x0E30A800
            } else {
                a::on(!sg, 0x20000000) | 0x0E31A800
            };
            self.emit(base | a::on(nb == 16, 1u32 << 30) | vsize(eb) << 22 | s << 5 | 31);
        }
        let rd = self.def(i) as u32;
        // UMOV Wd or Xd, V31.<lane>[0].
        self.emit(a::on(eb == 8, 0x40000000) | 0x0E003C00 | eb << 16 | 31 << 5 | rd);
        self.cr.va.index_mut(i as usize).clean = true;
        return true;
    }

    // Bitwise reduction `c` (`and`, `or`, `xor`) of instruction `i` over vector `v` of `nb` bytes (8 or 16)
    // with lanes of `eb` bytes: a 16-byte vector's high half (EXT) combined with its low one in v31 (v30), those 8
    // bytes moved to the result's x register (FMOV), whose halves combine (the shifted-register form) down to
    // a lane. The bits above the lane are not cleared.
    // An `or` of lane masks (every lane all zeros or all ones) of up to 4-byte lanes, but two of them (UMAXV
    // has no 2S form), is their unsigned maximum: one UMAXV into v31 (v30), then FMOV.
    fn reduce_bits(self: &mut Self, i: u32, c: u8, v: Value, eb: u32, nb: u32) {
        let s = (self.vec_use(v, V0 + 31) - V0) as u32;
        if c == core::SIMD_REDUCE_OR && eb <= 4 && nb / eb > 2 && lane_mask(self.cr.b(), v, lv::MASK_DEPTH) {
            let tv: u32 = ast::pick(s == 31, 30, 31);
            self.emit(0x2E30A800 | (nb == 16) as u32 << 30 | eb.trailing_zeros() as u32 << 22 | s << 5 | tv);
            let rd = self.def(i) as u32;
            self.emit(a::fmov_gv(false, false, rd, tv));
            // FMOV from the lane's S register clears the bits above it.
            self.cr.va.index_mut(i as usize).clean = true;
            return;
        }
        let mut lo = s;
        if nb == 16 {
            // EXT Vt.16B, Vs.16B, Vs.16B, #8, then AND, ORR or EOR Vt.8B, Vt.8B, Vs.8B: t is v31, or v30 when
            // the vector came into v31 from memory.
            let tv: u32 = ast::pick(s == 31, 30, 31);
            self.emit(0x6E000000 | s << 16 | 8 << 11 | s << 5 | tv);
            let vop: u32 = if c == core::SIMD_REDUCE_AND {
                0x0E201C00
            } else if c == core::SIMD_REDUCE_OR {
                0x0EA01C00
            } else {
                0x2E201C00
            };
            self.emit(vop | s << 16 | tv << 5 | tv);
            lo = tv;
        }
        let rd = self.def(i) as u32;
        self.emit(a::fmov_gv(true, false, rd, lo));
        let opc: u32 = if c == core::SIMD_REDUCE_AND {
            0
        } else if c == core::SIMD_REDUCE_OR {
            1
        } else {
            2
        };
        // Halves of 32, 16 and 8 bits down to the lane: at most 3 steps.
        let mut w: u32 = 32;
        while w >= eb * 8 {
            self.emit(a::logic_reg(true, opc, false, rd, rd, rd, 1, w));
            w = w / 2;
        }
    }

    // A float reduction (`vreduce`) of rule `c` into an `at` result over the `n` lanes (of `lt`) of operand 0
    // (and 1 for `dot`).
    fn reduce_float(
        self: &mut Self,
        i: u32,
        c: u8,
        add: bool,
        mul: bool,
        dot: bool,
        at: u8,
        ops: &[Value; 4],
        lt: u8,
        n: u32,
    ) {
        let dd = at == T_F64;
        let acc = self.tmp(true);
        let fa = self.tmp(true);
        let fb = self.tmp(true);
        let fop = ast::pick(add, a::FP_ADD, a::FP_MUL);
        if c == core::SIMD_REDUCE_ADD_TREE || c == core::SIMD_REDUCE_MUL_TREE {
            // Halves in a scratch copy: lane j of the lower half with lane j of the upper, to one lane.
            let eb = type_bytes(lt, 8);
            let s = self.cr.slot_alloc(n * eb, 16) as i64;
            let (b0, o0) = self.mloc(ops[0]);
            self.copy_mem(a::SP, s, b0, o0, n * eb);
            let mut h = n / 2;
            while h != 0 {
                for j in 0..h {
                    self.mem(mkind(lt, true), true, fa, a::SP, s + (j * eb) as i64);
                    self.mem(mkind(lt, true), true, fb, a::SP, s + ((j + h) * eb) as i64);
                    self.emit(a::fp2(dd, fop, fa - V0, fa - V0, fb - V0));
                    self.mem(mkind(lt, false), false, fa, a::SP, s + (j * eb) as i64);
                }
                h = h / 2;
            }
            let rd = self.def(i);
            self.mem(mkind(lt, true), true, rd, a::SP, s);
            self.cr.free_slots.push((n * eb) as u64 << 32 | (s as u32) as u64);
            return;
        }
        // A sum folds from -0.0, a product from 1.0; the extremes from lane 0.
        let fold = add || mul;
        let neg0 = ast::pick(dd, 0x8000000000000000u64, 0x80000000u64);
        if fold {
            self.fconst(
                acc,
                dd,
                if add {
                    neg0
                } else {
                    float_bits(at, 1)
                },
            );
        } else {
            self.ld_lane(acc, ops[0], 0, lt, false, false);
        }
        let from: u32 = ast::pick(fold, 0, 1);
        let lo = c == core::SIMD_REDUCE_MIN_NUM || c == core::SIMD_REDUCE_MINIMUM;
        for k in from..n {
            self.ld_lane(fa, ops[0], k, lt, false, false);
            if dot {
                // The product in the result's type.
                self.ld_lane(fb, ops[1], k, lt, false, false);
                if at != lt {
                    self.emit(a::fcvt(true, fa - V0, fa - V0));
                    self.emit(a::fcvt(true, fb - V0, fb - V0));
                }
                self.emit(a::fp2(dd, a::FP_MUL, fa - V0, fa - V0, fb - V0));
            }
            if fold {
                self.emit(a::fp2(dd, fop, acc - V0, acc - V0, fa - V0));
            } else {
                // The kept operand itself, as the lane rule's.
                self.fminmax(dd, lo, c >= core::SIMD_REDUCE_MINIMUM, false, acc, acc, fa, fb);
            }
        }
        let rd = self.def(i);
        self.emit(a::fmov(dd, rd - V0, acc - V0));
    }

    // `reduce_add_ovf` (`add`) or `reduce_mul_ovf` of vector `v` (lanes of `lt`, signed `sg`): 1 when the
    // exact sum or product does not fit the lane type (the evaluator's `exact_fits`).
    fn reduce_ovf(self: &mut Self, i: u32, add: bool, v: Value, lt: u8, sg: bool, x: u8, y: u8, z: u8) {
        let lb = type_bits(lt, 8);
        let n = lanes(self.cr.vt(v));
        let lo = self.tmp(false);
        let hi = self.tmp(false);
        let rd = self.def(i);
        let ip0 = a::IP0 as u8;
        if add {
            // The sum in 128 bits: lo, and hi taking each lane's sign and carry.
            self.emit(a::mov_reg(true, lo, a::ZR));
            self.emit(a::mov_reg(true, hi, a::ZR));
            for k in 0..n {
                self.ld_lane(x, v, k, lt, sg, false);
                if sg {
                    self.emit(a::asr_imm(true, y, x, 63));
                } else {
                    self.emit(a::mov_reg(true, y, a::ZR));
                }
                self.emit(a::addsub_reg(true, 0, true, lo, lo, x, 0, 0));
                self.emit(a::adc(true, 0, false, hi, hi, y));
            }
            // Not fitting: signed, hi is not lo's sign or lo leaves the lane; unsigned, hi is not 0 or lo
            // leaves the lane.
            if sg {
                self.emit(a::addsub_reg(true, 1, true, a::ZR, hi, lo, 2, 63));
                self.emit(a::cset(true, rd, a::NE));
                if lb < 64 {
                    self.emit(a::sxt(true, z, lo, lb));
                    self.emit(a::addsub_reg(true, 1, true, a::ZR, z, lo, 0, 0));
                    self.emit(a::cset(true, ip0, a::NE));
                    self.emit(a::logic_reg(true, 1, false, rd, rd, ip0, 0, 0));
                }
            } else {
                self.emit(a::cmp_imm(true, hi, 0));
                self.emit(a::cset(true, rd, a::NE));
                if lb < 64 {
                    self.emit(a::lsr_imm(true, z, lo, lb));
                    self.emit(a::cmp_imm(true, z, 0));
                    self.emit(a::cset(true, ip0, a::NE));
                    self.emit(a::logic_reg(true, 1, false, rd, rd, ip0, 0, 0));
                }
            }
            return;
        }
        // The product of the magnitudes: `hi` gathers the bits past 64, `y` the sign, `z` the zero lanes.
        self.mov_imm(lo, 1, true);
        self.emit(a::mov_reg(true, hi, a::ZR));
        self.emit(a::mov_reg(true, y, a::ZR));
        self.emit(a::mov_reg(true, z, a::ZR));
        for k in 0..n {
            self.ld_lane(x, v, k, lt, sg, false);
            if sg {
                self.emit(a::logic_reg(true, 2, false, y, y, x, 1, 63));
                self.emit(a::cmp_imm(true, x, 0));
                self.emit(a::csel(true, 1, 1, x, x, x, a::GE));
            }
            self.emit(a::cmp_imm(true, x, 0));
            self.emit(a::csel(true, 0, 1, z, z, z, a::NE));
            self.emit(a::mulh(false, ip0, lo, x));
            self.emit(a::logic_reg(true, 1, false, hi, hi, ip0, 0, 0));
            self.emit(a::mul(true, lo, lo, x));
        }
        // Not fitting: past 64 bits, or the magnitude past the limit (the negative limit one more).
        let lim = if sg {
            1u64 << (lb - 1) as u64
        } else {
            trunc_bits(~0u64, lb)
        };
        self.mov_imm(ip0, lim, true);
        self.emit(a::addsub_reg(true, 1, true, a::ZR, lo, ip0, 0, 0));
        self.emit(a::cset(true, rd, a::HI));
        if sg {
            // lo == lim fits only negative.
            self.emit(a::cset(true, ip0, a::EQ));
            self.emit(a::logic_reg(true, 0, true, ip0, ip0, y, 0, 0));
            self.emit(a::logic_reg(true, 1, false, rd, rd, ip0, 0, 0));
        }
        self.emit(a::cmp_imm(true, hi, 0));
        self.emit(a::cset(true, ip0, a::NE));
        self.emit(a::logic_reg(true, 1, false, rd, rd, ip0, 0, 0));
        // A zero lane: the product is 0, which fits.
        self.emit(a::cmp_imm(true, z, 0));
        self.emit(a::csel(true, 0, 0, rd, a::ZR, rd, a::NE));
    }

    // `arg_min` (`min`) or `arg_max` and their `_num` forms of vector `v`: the lowest lane whose value beats
    // every lane before it; a NaN lane never does, -0.0 is below +0.0; the lane count when none.
    fn reduce_arg(self: &mut Self, i: u32, min: bool, v: Value, lt: u8, sg: bool, x: u8, y: u8, z: u8) {
        let n = lanes(self.cr.vt(v));
        let lb = type_bits(lt, 8);
        let rd = self.def(i);
        if !is_float(lt) {
            // The best value in `y`; a strictly better lane takes over.
            let c = if min && sg {
                a::LT
            } else if min {
                a::LO
            } else if sg {
                a::GT
            } else {
                a::HI
            };
            self.mov_imm(rd, 0, true);
            self.ld_lane(y, v, 0, lt, sg, false);
            for k in 1..n {
                self.ld_lane(x, v, k, lt, sg, false);
                self.emit(a::addsub_reg(true, 1, true, a::ZR, x, y, 0, 0));
                self.emit(a::csel(true, 0, 0, y, x, y, c));
                self.mov_imm(z, k, true);
                self.emit(a::csel(true, 0, 0, rd, z, rd, c));
            }
            return;
        }
        let dd = lt == T_F64;
        let fa = self.tmp(true);
        let fb = self.tmp(true);
        self.mov_imm(rd, n, true);
        let mut skips = Vector::<u32>::new();
        let mut takes = Vector::<u32>::new();
        for k in 0..n {
            skips.truncate(0);
            takes.truncate(0);
            self.ld_lane(fa, v, k, lt, false, false);
            self.emit(a::fcmp(dd, fa - V0, fa - V0));
            skips.push(self.code.len() as u32);
            self.emit(a::bcond(a::VS, 0));
            if k != 0 {
                // No best yet, or strictly beyond the best: take; equal with the lane's sign on the min
                // side: take; else skip.
                self.emit(a::cmp_imm(true, rd, n));
                takes.push(self.code.len() as u32);
                self.emit(a::bcond(a::EQ, 0));
                self.emit(a::fcmp(dd, fa - V0, fb - V0));
                takes.push(self.code.len() as u32);
                self.emit(a::bcond(ast::pick(min, a::MI, a::GT), 0));
                skips.push(self.code.len() as u32);
                self.emit(a::bcond(a::NE, 0));
                self.emit(a::fmov_gv(dd, false, x, fa - V0));
                self.emit(a::fmov_gv(dd, false, y, fb - V0));
                self.emit(a::logic_reg(true, 2, false, z, x, y, 0, 0));
                skips.push(self.code.len() as u32);
                self.emit(a::tbz(false, z, lb - 1, 0));
                skips.push(self.code.len() as u32);
                self.emit(a::tbz(!min, x, lb - 1, 0));
            }
            for q in 0..takes.len() {
                self.here(takes[q]);
            }
            self.emit(a::fmov(dd, fb - V0, fa - V0));
            self.mov_imm(rd, k, true);
            for q in 0..skips.len() {
                self.here(skips[q]);
            }
        }
    }

    // The index forms (`swizzle`, `shuffle`, `swizzle_or_zero`, `swizzle_oob`) and `compress`, `expand`
    // (the evaluator's `vrearrange`): lane bits move as they are.
    fn vrearrange(self: &mut Self, i: u32, t: Inst, c: u8, ops: &[Value; 4], tys: &[u8; 4]) {
        let rule = core::simd_op(c).rule;
        let vt = if rule == core::SR_MASKED {
            tys[1]
        } else {
            tys[0]
        };
        let lt = lane_type(vt);
        let eb = type_bytes(lt, 8);
        let n = lanes(vt);
        let s = eb.trailing_zeros() as u32;
        let x = self.tmp(false);
        let ix = self.tmp(false);
        let ad = self.tmp(false);
        if rule == core::SR_MASKED {
            // From `fill`, then compress: the active lanes of v from position 0; expand: active lane j takes
            // the next packed lane.
            let d = self.cr.mdef(i);
            let (bf, of) = self.mloc(ops[2]);
            self.copy_mem(a::SP, d, bf, of, n * eb);
            let m = self.reg(ops[0]);
            self.emit(a::mov_reg(true, ix, a::ZR));
            // The packed side's base address: the result for compress, v for expand.
            if c == core::SIMD_COMPRESS {
                self.add_off(ad, a::SP, d);
            } else {
                let (bv, ov) = self.mloc(ops[1]);
                self.add_off(ad, bv, ov);
            }
            for k in 0..n {
                let w0 = self.code.len() as u32;
                self.emit(a::tbz(false, m, k, 0));
                if c == core::SIMD_COMPRESS {
                    self.ld_lane(x, ops[1], k, lt, false, true);
                    self.emit(a::ldst_reg(lane_st(lt, true), false, x, ad, ix, s != 0));
                } else {
                    self.emit(a::ldst_reg(lane_ld(lt, false, true), true, x, ad, ix, s != 0));
                    self.st_lane(x, d, k, lt, true);
                }
                self.emit(a::add_imm(true, ix, ix, 1));
                self.here(w0);
            }
            return;
        }
        let cnt = if rule == core::SR_INDEX {
            self.cr.b().pool[t.c as usize]
        } else {
            lanes(tys[1])
        };
        if c == core::SIMD_SWIZZLE_OOB {
            // The mask of the lanes whose index is past the lanes.
            let mk = self.def(i);
            self.emit(a::mov_reg(true, mk, a::ZR));
            let ilt = lane_type(tys[1]);
            for k in 0..cnt {
                self.ld_lane(ix, ops[1], k, ilt, false, false);
                self.emit(a::cmp_imm(true, ix, n));
                self.mask_bit(mk, a::HS, k, x);
            }
            return;
        }
        let d = self.cr.mdef(i);
        if rule == core::SR_INDEX {
            for k in 0..cnt {
                let j = self.cr.b().pool[(t.c + 1 + k) as usize];
                if j < n {
                    self.ld_lane(x, ops[0], j, lt, false, true);
                } else if c == core::SIMD_SHUFFLE {
                    // Of the operand `j / n` (a shuffle of two or three vectors).
                    self.ld_lane(x, ops[(j / n) as usize], j % n, lt, false, true);
                } else {
                    self.emit(a::mov_reg(true, x, a::ZR));
                }
                self.st_lane(x, d, k, lt, true);
            }
            return;
        }
        // `swizzle_or_zero`: lane k is v[idx[k]], or 0 past the lanes (the index clamped before the load).
        let ilt = lane_type(tys[1]);
        let (bv, ov) = self.mloc(ops[0]);
        self.add_off(ad, bv, ov);
        for k in 0..cnt {
            self.ld_lane(ix, ops[1], k, ilt, false, false);
            self.emit(a::cmp_imm(true, ix, n));
            self.emit(a::csel(true, 0, 0, ix, ix, a::ZR, a::LO));
            self.emit(a::ldst_reg(lane_ld(lt, false, true), true, x, ad, ix, s != 0));
            self.emit(a::csel(true, 0, 0, x, x, a::ZR, a::LO));
            self.st_lane(x, d, k, lt, true);
        }
    }
}

extend Gen {
    // The text of body message `m`.
    const fn msg_text(self: &Self, m: u32) str {
        let p = unsafe &*self.pkg;
        return p.spell(p.msgs[self.cr.b().msgs[m as usize] as usize]);
    }

    // System operation `t` (`i`, `O_SYS`): the instructions the inline assembly it replaces held.
    fn sys(self: &mut Self, i: u32, t: Inst) bool {
        let s = t.aux;
        if s == SYS_BARRIER || s == SYS_KEEP {
            return true;
        }
        if s == SYS_SPIN {
            self.emit(a::ISB);
            return true;
        }
        if s == SYS_SVE {
            // The start-up's byte `__sc_sve`: through its address slot where another object may interpose
            // it (`got_global`), else at its page offset.
            let rd = self.def(i) as u32;
            let os = self.cr.obj().sym("__sc_sve");
            let got = self.elf && unsafe (*self.pkg).pic;
            self.reloc(ast::pick(got, a::R_GOT_PAGE21, a::R_PAGE21), os, 0);
            self.emit(a::adr(true, rd, 0));
            if got {
                self.reloc(a::R_GOT_PAGEOFF12, os, 0);
                self.emit(a::ldst_uimm(a::M_X, true, rd, rd, 0));
            } else {
                self.reloc(a::R_PAGEOFF12, os, 0);
            }
            // LDRB zero-extends.
            self.emit(a::ldst_uimm(a::M_B, true, rd, rd, 0));
            self.cr.va.index_mut(i as usize).clean = true;
            return true;
        }
        if s == SYS_CYCLES || s == SYS_SVL {
            let rd = self.def(i);
            self.emit(
                if s == SYS_CYCLES {
                    a::mrs_cntvct(rd)
                } else {
                    a::rdsvl1(rd)
                },
            );
            return true;
        }
        if s == SYS_FPSAVE {
            let ra = self.reg(t.a);
            self.emit(a::mrs_fpcr(a::IP0));
            self.mem(a::M_X, false, a::IP0 as u8, ra, 0);
            return true;
        }
        return self.cr.refuse("a system operation of another processor");
    }

    // Inline assembly (`O_ASM`), as GCC compiles it: the operands take the free ones of x0..x15 and
    // v0..v7, v16..v29 in order, past the clobbered ones (a memory operand the register of its address,
    // a matching input its output's); a value in one of those or in a clobbered register goes to its
    // home first, the others stay. The template's operand references name the registers, and each
    // output register goes to its address after. A clobbered callee-saved register is saved by the
    // prologue and, when it holds a value, around the statement.
    fn asm_inst(self: &mut Self, i: u32, t: Inst) bool {
        let b = self.cr.b();
        let r = t.c;
        let no = asm_nout(b, r);
        let ni = asm_nin(b, r);
        let n = no + ni;
        // Per operand: its class (`AK_*`), register, type and immediate.
        let mut cls = Vector::<u8>::new();
        let mut reg = Vector::<u8>::new();
        let mut tys = Vector::<u8>::new();
        let mut imm = Vector::<i64>::new();
        let mut plus = Vector::<bool>::new();
        let mut clob: u64 = 0;
        for k in 0..asm_nclob(b, r) {
            let cr = clobber_reg(self.msg_text(asm_clob(b, r, k)));
            if cr != NOREG {
                clob |= bit(cr);
            }
        }
        let mut taken = clob;
        for k in 0..n {
            let con = if k < no {
                self.msg_text(asm_out_con(b, r, k))
            } else {
                self.msg_text(asm_in_con(b, r, k - no))
            };
            let v = b.pool[(t.a + k) as usize];
            let ty = if k < no {
                asm_out_ty(b, r, k)
            } else {
                self.cr.vt(v)
            };
            let mut c: u8 = 0xFF;
            let mut pl = false;
            let mut tie: u32 = NONE;
            for j in 0..con.len() {
                let ch = con.byte_at(j);
                if ch == b'+' {
                    pl = true;
                } else if ch == b'r' {
                    c = AK_GP;
                } else if ch == b'w' {
                    c = AK_FP;
                } else if ch == b'm' || ch == b'Q' {
                    c = AK_MEM;
                } else if ch == b'i' || ch == b'n' || ch >= b'I' && ch <= b'N' {
                    c = AK_IMM;
                } else if ch >= b'0' && ch <= b'9' && k >= no {
                    tie = ch - b'0';
                }
            }
            if tie != NONE {
                if tie >= no || cls[tie as usize] == AK_MEM {
                    return self.cr.refuse("an asm input matches no register output");
                }
                c = cls[tie as usize];
            }
            if c == 0xFF {
                return self.cr.refuse("an asm constraint this generator does not take");
            }
            if c == AK_FP && !is_float(ty) || k < no && c == AK_IMM {
                return self.cr.refuse("an asm operand of the wrong class for its type");
            }
            let mut rg: u8 = NOREG;
            if tie != NONE {
                rg = reg[tie as usize];
            } else if c != AK_IMM {
                let free = if c == AK_FP {
                    valloc()
                } else {
                    XALLOC
                } & ~taken;
                if free == 0 {
                    return self.cr.refuse("an asm with more register operands than the free registers");
                }
                rg = free.trailing_zeros() as u8;
                taken |= bit(rg);
            }
            let mut kv: u64 = 0;
            if c == AK_IMM && !self.cr.const_of(v, &mut kv) {
                return self.cr.refuse("an asm immediate operand of no constant value");
            }
            cls.push(c);
            reg.push(rg);
            tys.push(ty);
            imm.push(kv as i64);
            plus.push(pl);
        }
        // The registers the statement writes: the caller-saved ones free, the callee-saved ones kept.
        let mut ev = taken & (XALLOC | valloc());
        // Each step clears one register's bit: at most 64 steps.
        while ev != 0 {
            let er = ev.trailing_zeros() as u8;
            ev &= ev - 1;
            self.evict(er);
        }
        let keep = taken & (XFIX | vfix());
        self.csr |= keep;
        // A callee-saved register that holds a value is saved to a slot of its own around the statement.
        let mut saved = Vector::<(u8, i64)>::new();
        let mut m = keep & self.cr.held;
        // Each step clears one register's bit: at most 64 steps.
        while m != 0 {
            let cr = m.trailing_zeros() as u8;
            m &= m - 1;
            let off = self.cr.slot_alloc(16, 16) as i64;
            self.mem(ast::pick(cr >= V0, a::M_VQ, a::M_X), false, cr, a::SP, off);
            saved.push((cr, off));
        }
        // The operands into their registers: inputs, a `+` output's value, a memory operand's address.
        let mut mem_slots = Vector::<i64>::new();
        for k in 0..n {
            let v = b.pool[(t.a + k) as usize];
            let c = cls[k as usize];
            let rg = reg[k as usize];
            if k < no {
                if c == AK_MEM {
                    self.materialize(v, rg);
                } else if plus[k as usize] {
                    self.materialize(v, a::IP0 as u8);
                    self.mem(mkind(tys[k as usize], true), true, rg, a::IP0, 0);
                }
                continue;
            }
            if c == AK_MEM {
                let off = self.cr.slot_alloc(16, 16) as i64;
                let tr = if is_float(tys[k as usize]) {
                    V0 + 31
                } else {
                    a::IP0 as u8
                };
                self.materialize(v, tr);
                self.mem(mkind(tys[k as usize], false), false, tr, a::SP, off);
                self.add_off(rg, a::SP, off);
                mem_slots.push(off);
            } else if c != AK_IMM {
                self.materialize(v, rg);
            }
        }
        // The template with its operand references named.
        let tpl = self.msg_text(asm_template(b, r));
        let mut text = String::new();
        let mut j: usize = 0;
        while j < tpl.len() {
            let ch = tpl.byte_at(j);
            j += 1;
            if ch != b'%' || j >= tpl.len() {
                text.push_byte(ch);
                continue;
            }
            let c2 = tpl.byte_at(j);
            if c2 == b'%' {
                text.push_byte(b'%');
                j += 1;
                continue;
            }
            if c2 == b'=' {
                text.push_u64(i);
                j += 1;
                continue;
            }
            let mut md: u8 = 0;
            if c2 >= b'a' && c2 <= b'z' {
                md = c2;
                j += 1;
            }
            let st = j;
            let mut k: u32 = 0;
            while j < tpl.len() && tpl.byte_at(j) >= b'0' && tpl.byte_at(j) <= b'9' {
                k = k * 10 + (tpl.byte_at(j) - b'0') as u32;
                j += 1;
            }
            if j == st || k >= n {
                return self.cr.refuse("an asm template names an operand it does not have");
            }
            if !asm_operand_text(&mut text, cls[k as usize], reg[k as usize], tys[k as usize], imm[k as usize], md) {
                return self.cr.refuse("an asm operand modifier this generator does not take");
            }
        }
        let mut rels = Vector::<asmr::InlRel>::new();
        let mut e = String::new();
        if !asmr::Asm::inline_a64(&text, self.apple, &mut self.code, &mut rels, &mut e) {
            self.cr.err.format_into("inline assembly: {}", e.as_str());
            return false;
        }
        for k in 0..rels.len() {
            let s = self.cr.obj().sym(&rels[k].name);
            self.rels.push(CRel { at: rels[k].at, kind: rels[k].kind, sym: s, addend: rels[k].addend });
        }
        for k in 0..saved.len() {
            let (cr, off) = saved[k];
            self.mem(ast::pick(cr >= V0, a::M_VQ, a::M_X), true, cr, a::SP, off);
            self.cr.free_slots.push(16u64 << 32 | (off as u32) as u64);
        }
        for k in 0..mem_slots.len() {
            self.cr.free_slots.push(16u64 << 32 | (mem_slots[k] as u32) as u64);
        }
        // The outputs to their addresses.
        for k in 0..no {
            if cls[k as usize] == AK_MEM {
                continue;
            }
            self.materialize(b.pool[(t.a + k) as usize], a::IP0 as u8);
            self.mem(mkind(tys[k as usize], false), false, reg[k as usize], a::IP0, 0);
        }
        return true;
    }
}

// Inline assembly operand classes.
const AK_GP: u8 = 0; // an x or w register
const AK_FP: u8 = 1; // a v register as a float scalar
const AK_MEM: u8 = 2; // memory at the address an x register holds
const AK_IMM: u8 = 3; // an immediate

// Name operand register `rg` of class `c` and type `ty` into `o`, under modifier `md` (0: none; `w`,
// `x`, `b`, `h`, `s`, `d`, `q`); false for a modifier the class does not take.
fn asm_operand_text(o: &mut String, c: u8, rg: u8, ty: u8, k: i64, md: u8) bool {
    if c == AK_IMM {
        if md != 0 && md != b'c' {
            return false;
        }
        o.push_i64(k);
        return true;
    }
    if c == AK_MEM {
        o.format_into("[x{}]", rg);
        return md == 0;
    }
    if c == AK_GP {
        let wide = if md == 0 {
            ty == T_I64 || ty == T_PTR
        } else {
            md == b'x'
        };
        if md != 0 && md != b'w' && md != b'x' {
            return false;
        }
        o.format_into(
            "{}{}",
            if wide {
                "x"
            } else {
                "w"
            },
            rg,
        );
        return true;
    }
    let l = if md != 0 {
        md
    } else if ty == T_F64 {
        b'd'
    } else {
        b's'
    };
    if l != b'b' && l != b'h' && l != b's' && l != b'd' && l != b'q' && l != b'v' {
        return false;
    }
    o.push_byte(l);
    o.push_u64(rg - V0);
    return true;
}

// The register a clobber names (`x19`, `w19`, `d8`, `v8`, `q8`, `lr`), NOREG for none (`memory`, `cc`).
const fn clobber_reg(s: str) u8 {
    if s.len() < 2 {
        return NOREG;
    }
    if s == "lr" {
        return 30;
    }
    if s == "fp" {
        return 29;
    }
    let n = switch s.slice(1, s.len()).parse_u32() {
        Some(x) => x,
        None => 99u32,
    };
    if n > 31 {
        return NOREG;
    }
    let c = s.byte_at(0);
    if c == b'x' || c == b'w' {
        return n as u8;
    }
    if c == b'v' || c == b'd' || c == b's' || c == b'q' || c == b'b' || c == b'h' || c == b'z' {
        return V0 + n as u8;
    }
    return NOREG;
}
